(* ------------------------------------------------------------------------- *)
(* Socket balance by soup charges: each socket posts +1 at itself and -1 at  *)
(* its swap (tr_tensor_diagonal_pulse); a multiset of records balances iff   *)
(* all total charges are at most zero                                        *)
(* (TR_TENSOR_DIAGONAL_SOCKET_CHARGE_LE_IFF). Emission cost of socket        *)
(* charges (TR_TENSOR_DIAGONAL_EMITS_SOCKET_CHARGE) and sparsity of the      *)
(* charges across groups of a realized soup                                  *)
(* (TR_TENSOR_DIAGONAL_SOCKET_CHARGE_SPARSE).                                *)
(*                                                                           *)
(* Encoding (conventions of the other files Tensor/tr_tensor_diagonal_*.ml): *)
(* - Charge vectors are functions K#K->int on the sockets over K; sums over  *)
(*   multisets are tr_tensor_diagonal_misum, pointwise.                      *)
(*   TR_TENSOR_DIAGONAL_SUM_FILTER_POST is stated for integer values (its    *)
(*   uses are pointwise).                                                    *)
(* - No finiteness of K is needed (supports are finite).                     *)
(* - TR_TENSOR_DIAGONAL_SCHG_SUM_ZERO_OF_FLIP is a proof device.             *)
(* Arithmetic priority: prioritize_num.                                      *)
(* ------------------------------------------------------------------------- *)

type_invention_error := false;;
needs "Library/isum.ml";;
needs "Tensor/tr_tensor_diagonal_dsl_logic.ml";;
needs "Tensor/tr_tensor_diagonal_grammar_socket.ml";;
needs "Tensor/tr_tensor_diagonal_soup_fast.ml";;
prioritize_real();;
prioritize_complex();;
prioritize_num();;
type_invention_error := true;;

let tr_tensor_diagonal_pulse = new_definition
 `tr_tensor_diagonal_pulse (k:K#K) =
    \a. tr_tensor_diagonal_post_at k (&1) a + tr_tensor_diagonal_post_at (tr_tensor_diagonal_swap k) (--(&1)) a`;;

let tr_tensor_diagonal_socket_charge = new_definition
 `tr_tensor_diagonal_socket_charge (sock:X->num->K#K) x =
    \a. isum tr_tensor_diagonal_port (\p. tr_tensor_diagonal_pulse (sock x p) a)`;;

let TR_TENSOR_DIAGONAL_SCHG_SWAP_ARITH = prove
 (`!P Q. (if Q then &1 else &0) + (if P then --(&1) else &0):int =
         --((if P then &1 else &0) + (if Q then --(&1) else &0))`,
  ASM_SMT_TAC[]);;

let TR_TENSOR_DIAGONAL_PULSE_SWAP = prove
 (`!k:K#K. tr_tensor_diagonal_pulse (tr_tensor_diagonal_swap k) = \a. --(tr_tensor_diagonal_pulse k a)`,
  REWRITE_TAC[FUN_EQ_THM; tr_tensor_diagonal_pulse; tr_tensor_diagonal_post_at;
              TR_TENSOR_DIAGONAL_GSOCK_SWAP_SWAP] THEN
  REPEAT GEN_TAC THEN MATCH_ACCEPT_TAC TR_TENSOR_DIAGONAL_SCHG_SWAP_ARITH);;

let TR_TENSOR_DIAGONAL_SCHG_ISUM_DELTA_SYM = prove
 (`!s (f:A->int) a. isum s (\x. if a = x then f x else &0) = if a IN s then f a else &0`,
  REPEAT GEN_TAC THEN
  GEN_REWRITE_TAC (LAND_CONV o RAND_CONV o ABS_CONV o RATOR_CONV o RATOR_CONV o RAND_CONV) [EQ_SYM_EQ] THEN
  REWRITE_TAC[ISUM_DELTA_GEN]);;

let TR_TENSOR_DIAGONAL_SUM_PULSE = prove
 (`!(s:K#K->num) k.
     tr_tensor_diagonal_multiset (:K#K) s
     ==> tr_tensor_diagonal_misum s (\j. tr_tensor_diagonal_pulse j k) = &(s k) - &(s (tr_tensor_diagonal_swap k))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `FINITE (tr_tensor_diagonal_msupp (s:K#K->num))` ASSUME_TAC THENL
   [ASM_MESON_TAC[tr_tensor_diagonal_multiset]; ALL_TAC] THEN
  ASM_SIMP_TAC[tr_tensor_diagonal_misum; tr_tensor_diagonal_pulse; tr_tensor_diagonal_post_at;
    INT_ADD_LDISTRIB; ISUM_ADD] THEN
  REWRITE_TAC[COND_RAND; INT_MUL_RZERO; INT_MUL_RID; INT_MUL_RNEG] THEN
  SUBGOAL_THEN `!j:K#K. (k = tr_tensor_diagonal_swap j) <=> (j = tr_tensor_diagonal_swap k)`
    (fun th -> REWRITE_TAC[th]) THENL
   [MESON_TAC[TR_TENSOR_DIAGONAL_GSOCK_SWAP_SWAP]; ALL_TAC] THEN
  REWRITE_TAC[ISUM_DELTA_GEN; TR_TENSOR_DIAGONAL_SCHG_ISUM_DELTA_SYM; tr_tensor_diagonal_msupp;
    IN_ELIM_THM] THEN
  REPEAT COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN INT_ARITH_TAC);;

let TR_TENSOR_DIAGONAL_SCHG_ISUM_CROSS = prove
 (`!(s:A->bool) (t:B->bool) g.
     FINITE s /\ FINITE t ==> isum (s CROSS t) g = isum s (\x. isum t (\y. g (x,y)))`,
  MATCH_ACCEPT_TAC TR_TENSOR_DIAGONAL_HOST_ISUM_CROSS);;

let TR_TENSOR_DIAGONAL_SUM_SOCKET_CHARGE = prove
 (`!(sock:X->num->K#K) m.
     tr_tensor_diagonal_multiset (:X) m
     ==> (\a. tr_tensor_diagonal_misum m (\x. tr_tensor_diagonal_socket_charge sock x a)) =
         (\a. tr_tensor_diagonal_misum (tr_tensor_diagonal_sockets sock m) (\j. tr_tensor_diagonal_pulse j a))`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP TR_TENSOR_DIAGONAL_MULTISET_EXISTS_TAB) THEN
  REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN REPEAT GEN_TAC THEN
  STRIP_TAC THEN FIRST_X_ASSUM(SUBST_ALL_TAC o SYM) THEN
  ASM_SIMP_TAC[TR_TENSOR_DIAGONAL_SOCKETS_TAB; TR_TENSOR_DIAGONAL_MULTISET_SUM_TAB;
               TR_TENSOR_DIAGONAL_GSOCK_FINITE_DART] THEN
  REWRITE_TAC[FUN_EQ_THM; tr_tensor_diagonal_socket_charge; tr_tensor_diagonal_dart;
              tr_tensor_diagonal_on_ports] THEN
  ASM_SIMP_TAC[TR_TENSOR_DIAGONAL_SCHG_ISUM_CROSS; tr_tensor_diagonal_port; FINITE_NUMSEG_LT]);;

let TR_TENSOR_DIAGONAL_SCHG_SOCKETS_MULTISET = prove
 (`!(sock:X->num->K#K) m.
     tr_tensor_diagonal_multiset (:X) m ==> tr_tensor_diagonal_multiset (:K#K) (tr_tensor_diagonal_sockets sock m)`,
  ASM_SMT_TAC[TR_TENSOR_DIAGONAL_MULTISET_EXISTS_TAB; TR_TENSOR_DIAGONAL_SOCKETS_TAB;
    TR_TENSOR_DIAGONAL_MULTISET_TAB_MULTISET;
    TR_TENSOR_DIAGONAL_GSOCK_FINITE_DART]);;

let TR_TENSOR_DIAGONAL_SOCKET_CHARGE_LE_IFF = prove
 (`!(sock:X->num->K#K) m.
     tr_tensor_diagonal_multiset (:X) m
     ==> ((!k. tr_tensor_diagonal_misum m (\x. tr_tensor_diagonal_socket_charge sock x k) <= &0) <=>
          tr_tensor_diagonal_bal sock m)`,
  ASM_SMT_TAC[TR_TENSOR_DIAGONAL_SUM_SOCKET_CHARGE; TR_TENSOR_DIAGONAL_SCHG_SOCKETS_MULTISET;
    TR_TENSOR_DIAGONAL_SUM_PULSE; tr_tensor_diagonal_bal; tr_tensor_diagonal_in_bal; INT_OF_NUM_LE;
      TR_TENSOR_DIAGONAL_GSOCK_SWAP_SWAP]);;

let TR_TENSOR_DIAGONAL_SCHG_EASY_SWAP = prove
 (`!(c:(K->bool)#(B->bool)#(K->B->bool)) w (U:X->bool) S k f.
     tr_tensor_diagonal_codec_easy (tr_tensor_diagonal_codec_prod c c) w U S k f
     ==> tr_tensor_diagonal_codec_easy (tr_tensor_diagonal_codec_prod c c) w U S k
           (\s. tr_tensor_diagonal_swap (f s))`,
  SIMP_TAC[tr_tensor_diagonal_codec_easy; tr_tensor_diagonal_codec_prod;
    TR_TENSOR_DIAGONAL_CODEC_COMPONENTS; FORALL_IN_UNION; FORALL_IN_IMAGE;
    tr_tensor_diagonal_sum_elim; tr_tensor_diagonal_swap]);;

let TR_TENSOR_DIAGONAL_SCHG_SWAP_DOM = prove
 (`!(c:(K->bool)#(B->bool)#(K->B->bool)) p.
     p IN tr_tensor_diagonal_codec_dom (tr_tensor_diagonal_codec_prod c c)
     ==> tr_tensor_diagonal_swap p IN tr_tensor_diagonal_codec_dom (tr_tensor_diagonal_codec_prod c c)`,
  REWRITE_TAC[TR_TENSOR_DIAGONAL_SFAST_CODEC_PROD_PARTS; FORALL_PAIR_THM; tr_tensor_diagonal_swap;
              IN_CROSS] THEN MESON_TAC[]);;

let TR_TENSOR_DIAGONAL_EMITS_PULSE = prove
 (`!(c:(K->bool)#(B->bool)#(K->B->bool)) w (U:X->bool) S k f.
     tr_tensor_diagonal_codec_easy (tr_tensor_diagonal_codec_prod c c) w U S k f /\
     (!s. s IN U ==> f s IN tr_tensor_diagonal_codec_dom (tr_tensor_diagonal_codec_prod c c)) /\ 1 <= k
     ==> tr_tensor_diagonal_codec_emits (tr_tensor_diagonal_codec_prod c c) w U S (k + k) (\x. tr_tensor_diagonal_pulse (f x))`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC TR_TENSOR_DIAGONAL_CODEC_EMITS_CONGR THEN
  EXISTS_TAC `\s b. tr_tensor_diagonal_post_at ((f:X->K#K) s) (&1) b +
                    tr_tensor_diagonal_post_at (tr_tensor_diagonal_swap (f s)) (--(&1)) b` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC TR_TENSOR_DIAGONAL_CODEC_EMITS_ADD THEN REWRITE_TAC[ETA_AX] THEN CONJ_TAC THENL
     [MP_TAC(ISPECL [`tr_tensor_diagonal_codec_prod (c:(K->bool)#(B->bool)#(K->B->bool)) c`;
                     `w:num`; `U:X->bool`; `S:(X->bool)->bool`; `k:num`; `f:X->K#K`; `\s:X. &1:int`]
        TR_TENSOR_DIAGONAL_CODEC_EMITS_SINGLE);
      MP_TAC(ISPECL [`tr_tensor_diagonal_codec_prod (c:(K->bool)#(B->bool)#(K->B->bool)) c`;
                     `w:num`; `U:X->bool`; `S:(X->bool)->bool`; `k:num`;
                     `\s:X. tr_tensor_diagonal_swap ((f:X->K#K) s)`; `\s:X. --(&1):int`]
        TR_TENSOR_DIAGONAL_CODEC_EMITS_SINGLE)] THEN
    ASM_SIMP_TAC[TR_TENSOR_DIAGONAL_DIGITS_CONST; TR_TENSOR_DIAGONAL_SCHG_EASY_SWAP;
      TR_TENSOR_DIAGONAL_SCHG_SWAP_DOM] THEN
    ASM_SMT_TAC[INT_POW_LE_1];
    REWRITE_TAC[tr_tensor_diagonal_pulse]]);;

let TR_TENSOR_DIAGONAL_EMITS_SOCKET_CHARGE = prove
 (`!(c:(K->bool)#(B->bool)#(K->B->bool)) w (U:X->bool) S k sock.
     (!p. p < 4 ==> tr_tensor_diagonal_codec_easy (tr_tensor_diagonal_codec_prod c c) w U S k (\x. sock x p)) /\
     (!x p. x IN U /\ p < 4 ==> sock x p IN tr_tensor_diagonal_codec_dom (tr_tensor_diagonal_codec_prod c c)) /\
     1 <= k
     ==> tr_tensor_diagonal_codec_emits (tr_tensor_diagonal_codec_prod c c) w U S (4 * (k + k))
           (tr_tensor_diagonal_socket_charge sock)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`tr_tensor_diagonal_codec_prod (c:(K->bool)#(B->bool)#(K->B->bool)) c`;
                 `w:num`; `U:X->bool`; `S:(X->bool)->bool`; `k + k:num`; `tr_tensor_diagonal_port`;
                 `\p:num x:X. tr_tensor_diagonal_pulse ((sock:X->num->K#K) x p)`]
    TR_TENSOR_DIAGONAL_CODEC_EMITS_SUM) THEN
  REWRITE_TAC[tr_tensor_diagonal_port; FINITE_NUMSEG_LT; CARD_NUMSEG_LT; IN_ELIM_THM] THEN
  ANTS_TAC THENL
   [ASM_SMT_TAC[TR_TENSOR_DIAGONAL_EMITS_PULSE];
    MATCH_MP_TAC EQ_IMP THEN AP_TERM_TAC THEN
    REWRITE_TAC[FUN_EQ_THM; tr_tensor_diagonal_socket_charge; tr_tensor_diagonal_port]]);;

let TR_TENSOR_DIAGONAL_SUM_FILTER_POST = prove
 (`!(m:Y->num) p (f:Y->int).
     tr_tensor_diagonal_misum (tr_tensor_diagonal_mfilter p m) f = tr_tensor_diagonal_misum m (\y. if p y then f y else &0)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[tr_tensor_diagonal_misum; COND_RAND; INT_MUL_RZERO;
    GSYM ISUM_RESTRICT_SET] THEN
  SUBGOAL_THEN `tr_tensor_diagonal_msupp (tr_tensor_diagonal_mfilter p (m:Y->num)) =
                {y | y IN tr_tensor_diagonal_msupp m /\ p y}` SUBST1_TAC THENL
   [REWRITE_TAC[tr_tensor_diagonal_msupp; tr_tensor_diagonal_mfilter; EXTENSION; IN_ELIM_THM] THEN
    GEN_TAC THEN COND_CASES_TAC THEN ASM_REWRITE_TAC[];
    MATCH_MP_TAC ISUM_EQ THEN SIMP_TAC[IN_ELIM_THM; tr_tensor_diagonal_mfilter]]);;

let TR_TENSOR_DIAGONAL_LOAD_PULSE = prove
 (`!a:K#K. tr_tensor_diagonal_load (tr_tensor_diagonal_pulse a) <= 2`,
  GEN_TAC THEN REWRITE_TAC[tr_tensor_diagonal_pulse] THEN
  TRANS_TAC LE_TRANS `tr_tensor_diagonal_load (tr_tensor_diagonal_post_at (a:K#K) (&1)) +
    tr_tensor_diagonal_load (tr_tensor_diagonal_post_at (tr_tensor_diagonal_swap a) (--(&1)))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC TR_TENSOR_DIAGONAL_LOAD_ADD_LE THEN CONJ_TAC THEN MATCH_MP_TAC FINITE_SUBSET THENL
     [EXISTS_TAC `{a:K#K}`; EXISTS_TAC `{tr_tensor_diagonal_swap (a:K#K)}`] THEN
    REWRITE_TAC[FINITE_SING; SUBSET; IN_ELIM_THM; IN_SING; tr_tensor_diagonal_post_at] THEN
    MESON_TAC[];
    MATCH_MP_TAC(ARITH_RULE `a <= 1 /\ b <= 1 ==> a + b <= 2`) THEN
    REWRITE_TAC[TR_TENSOR_DIAGONAL_LOAD_POST_AT_LE]]);;

let TR_TENSOR_DIAGONAL_SCHG_SUM_ZERO_OF_FLIP = prove
 (`!(D:A->bool) g (h:A->int).
     FINITE D /\ (!d. d IN D ==> g d IN D /\ g (g d) = d) /\ (!d. d IN D ==> h (g d) = --(h d))
     ==> isum D h = &0`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `isum D (h:A->int) = isum D (\d. --(h d))` MP_TAC THENL
   [SUBGOAL_THEN `D = IMAGE (g:A->A) D` (fun th -> GEN_REWRITE_TAC (LAND_CONV o LAND_CONV) [th]) THENL
     [REWRITE_TAC[EXTENSION; IN_IMAGE] THEN ASM_MESON_TAC[]; ALL_TAC] THEN
    ASM_SMT_TAC[ISUM_IMAGE; ISUM_EQ; o_THM];
    REWRITE_TAC[ISUM_NEG] THEN INT_ARITH_TAC]);;

let TR_TENSOR_DIAGONAL_SCHG_GROUP_CHARGE = prove
 (`!(V:A->bool) (sock:X->num->K#K) (f:A->X) (key:X->Y) y.
     FINITE V
     ==> (\a. tr_tensor_diagonal_misum (tr_tensor_diagonal_mfilter (\x. key x = y)
                                         (tr_tensor_diagonal_multiset_tab V f))
                (\x. tr_tensor_diagonal_socket_charge sock x a)) =
         (\a. isum (tr_tensor_diagonal_dart V)
                (\d. if key (f (FST d)) = y
                     then tr_tensor_diagonal_pulse (tr_tensor_diagonal_on_ports sock f d) a else &0))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[FUN_EQ_THM; TR_TENSOR_DIAGONAL_SUM_FILTER_POST] THEN
  X_GEN_TAC `a:K#K` THEN ASM_SIMP_TAC[TR_TENSOR_DIAGONAL_MULTISET_SUM_TAB; tr_tensor_diagonal_dart;
    TR_TENSOR_DIAGONAL_SCHG_ISUM_CROSS; tr_tensor_diagonal_port; FINITE_NUMSEG_LT] THEN
  MATCH_MP_TAC ISUM_EQ THEN X_GEN_TAC `v:A` THEN DISCH_TAC THEN
  REWRITE_TAC[tr_tensor_diagonal_socket_charge; tr_tensor_diagonal_on_ports; tr_tensor_diagonal_port] THEN
  COND_CASES_TAC THEN REWRITE_TAC[ISUM_0]);;

let TR_TENSOR_DIAGONAL_SCHG_FLIP_CANCEL = prove
 (`!(V:A->bool) G (sock:X->num->K#K) (f:A->X) (key:X->Y) y a.
     FINITE V /\ tr_tensor_diagonal_map V G /\ tr_tensor_diagonal_map_match V G (tr_tensor_diagonal_on_ports sock f)
     ==> isum (tr_tensor_diagonal_dart V)
           (\d. if key (f (FST d)) = y then tr_tensor_diagonal_pulse (tr_tensor_diagonal_on_ports sock f d) a
                else &0) =
         isum (tr_tensor_diagonal_dart V)
           (\d. if key (f (FST d)) = y /\ ~(key (f (FST d)) = key (f (FST (G d))))
                then tr_tensor_diagonal_pulse (tr_tensor_diagonal_on_ports sock f d) a else &0)`,
  REPEAT STRIP_TAC THEN
  ONCE_REWRITE_TAC[GSYM INT_SUB_0] THEN ASM_SIMP_TAC[GSYM ISUM_SUB;
    TR_TENSOR_DIAGONAL_GSOCK_FINITE_DART] THEN
  TRANS_TAC EQ_TRANS
   `isum (tr_tensor_diagonal_dart (V:A->bool))
      (\d. if (key:X->Y) ((f:A->X) (FST d)) = y /\ key (f (FST d)) = key (f (FST ((G:A#num->A#num) d)))
           then tr_tensor_diagonal_pulse (tr_tensor_diagonal_on_ports (sock:X->num->K#K) f d) a else &0)` THEN
  CONJ_TAC THENL
   [ASM_SMT_TAC[ISUM_EQ];
    ALL_TAC] THEN
  MATCH_MP_TAC TR_TENSOR_DIAGONAL_SCHG_SUM_ZERO_OF_FLIP THEN
  EXISTS_TAC `G:A#num->A#num` THEN ASM_SMT_TAC[tr_tensor_diagonal_map; tr_tensor_diagonal_map_match;
    TR_TENSOR_DIAGONAL_PULSE_SWAP; TR_TENSOR_DIAGONAL_GSOCK_FINITE_DART]);;

let TR_TENSOR_DIAGONAL_SCHG_LOAD_COND = prove
 (`!P (g:C->int). tr_tensor_diagonal_load (\a. if P then g a else &0) =
                  if P then tr_tensor_diagonal_load g else 0`,
  REPEAT GEN_TAC THEN COND_CASES_TAC THEN REWRITE_TAC[ETA_AX; TR_TENSOR_DIAGONAL_LOAD_ZERO]);;

let TR_TENSOR_DIAGONAL_SCHG_NSUM_DELTA_SYM = prove
 (`!s a (b:num). nsum s (\x:A. if a = x then b else 0) = if a IN s then b else 0`,
  REPEAT GEN_TAC THEN
  GEN_REWRITE_TAC (LAND_CONV o RAND_CONV o ABS_CONV o RATOR_CONV o RATOR_CONV o RAND_CONV) [EQ_SYM_EQ] THEN
  REWRITE_TAC[NSUM_DELTA]);;

let TR_TENSOR_DIAGONAL_SOCKET_CHARGE_SPARSE = prove
 (`!(V:A->bool) G (sock:X->num->K#K) (f:A->X) (key:X->Y) Yk.
     FINITE V /\ FINITE Yk /\ tr_tensor_diagonal_map V G /\
     tr_tensor_diagonal_map_match V G (tr_tensor_diagonal_on_ports sock f) /\
     (!v. v IN V ==> key (f v) IN Yk)
     ==> nsum Yk (\y. tr_tensor_diagonal_load
                       (\a. tr_tensor_diagonal_misum (tr_tensor_diagonal_mfilter (\x. key x = y)
                                                 (tr_tensor_diagonal_multiset_tab V f))
                                     (\x. tr_tensor_diagonal_socket_charge sock x a)))
         <= CARD {d | d IN tr_tensor_diagonal_dart V /\ ~(key (f (FST d)) = key (f (FST (G d))))} * 2`,
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[TR_TENSOR_DIAGONAL_SCHG_GROUP_CHARGE;
    TR_TENSOR_DIAGONAL_SCHG_FLIP_CANCEL] THEN
  SUBGOAL_THEN `FINITE (tr_tensor_diagonal_dart (V:A->bool))` ASSUME_TAC THENL
   [ASM_SIMP_TAC[TR_TENSOR_DIAGONAL_GSOCK_FINITE_DART]; ALL_TAC] THEN
  TRANS_TAC LE_TRANS `nsum Yk (\y. nsum (tr_tensor_diagonal_dart (V:A->bool)) (\d.
    tr_tensor_diagonal_load (\a. if (key:X->Y) ((f:A->X) (FST d)) = y /\ ~(key (f (FST d)) = key (f
    (FST ((G:A#num->A#num) d)))) then tr_tensor_diagonal_pulse (tr_tensor_diagonal_on_ports
    (sock:X->num->K#K) f d) a else &0)))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC NSUM_LE THEN ASM_REWRITE_TAC[] THEN X_GEN_TAC `y:Y` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`tr_tensor_diagonal_dart (V:A->bool)`;
                   `\d:A#num a:K#K. if (key:X->Y) ((f:A->X) (FST d)) = y /\
                                       ~(key (f (FST d)) = key (f (FST ((G:A#num->A#num) d))))
                                    then tr_tensor_diagonal_pulse (tr_tensor_diagonal_on_ports (sock:X->num->K#K) f d) a
                                    else &0`] TR_TENSOR_DIAGONAL_LOAD_FINSET_SUM_LE) THEN
    REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
    (X_GEN_TAC `d:A#num` THEN DISCH_TAC THEN MATCH_MP_TAC FINITE_SUBSET THEN
      EXISTS_TAC `{tr_tensor_diagonal_on_ports (sock:X->num->K#K) (f:A->X) d,
                   tr_tensor_diagonal_swap (tr_tensor_diagonal_on_ports sock f d)}` THEN
      REWRITE_TAC[FINITE_INSERT; FINITE_SING; SUBSET; IN_ELIM_THM; IN_INSERT; NOT_IN_EMPTY;
        tr_tensor_diagonal_pulse; tr_tensor_diagonal_post_at] THEN
      X_GEN_TAC `b:K#K` THEN REPEAT COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN INT_ARITH_TAC);
    ALL_TAC] THEN
  W(MP_TAC o PART_MATCH (lhand o rand) NSUM_SWAP o lhand o snd) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[TR_TENSOR_DIAGONAL_SCHG_LOAD_COND] THEN
  TRANS_TAC LE_TRANS `nsum (tr_tensor_diagonal_dart (V:A->bool)) (\d. if ~((key:X->Y) ((f:A->X) (FST
    d)) = key (f (FST ((G:A#num->A#num) d)))) then 2 else 0)` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC NSUM_LE THEN ASM_SMT_TAC[NSUM_0;
     TR_TENSOR_DIAGONAL_SCHG_NSUM_DELTA_SYM; ETA_AX; TR_TENSOR_DIAGONAL_LOAD_PULSE];
    ASM_SIMP_TAC[GSYM NSUM_RESTRICT_SET; NSUM_CONST; FINITE_RESTRICT; LE_REFL]]);;
