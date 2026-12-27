(* ========================================================================= *)
(* Masking and field change. Mask restrictions (pure integer zero-one        *)
(* kernels), alphabets receiving enough mask outputs, the mask normal form   *)
(* of a purchase, base change of raw tensors, short entries, dual tickets,   *)
(* masks, packets, words, spans and transactions along a field embedding,    *)
(* extension of prices to a larger field (first on finite supports, then     *)
(* glued by an ultralimit over finite site sets), and the transfer of the    *)
(* complex wire laws back to the arithmetic field                            *)
(* (TR_SCHANUEL_TENSOR_PRICE_WIRELAWS, the wire laws of the price laws).     *)
(*                                                                           *)
(*   tr_schanuel_tensor_price_mask k r s          s is a mask restriction    *)
(*                                                of r                       *)
(*   tr_schanuel_tensor_price_receives k Al V     the alphabet Al receives   *)
(*                                                the mask outputs of V      *)
(*   tr_schanuel_tensor_price_base_pkt l sg p     the base change of the     *)
(*                                                packet p                   *)
(*                                                                           *)
(* Encoding (Tensor/tr_schanuel_tensor_price_basic.ml;                       *)
(* Tensor/tr_schanuel_tensor_height_signs.ml for                             *)
(* TR_SCHANUEL_TENSOR_HEIGHT_MASK_POW).                                      *)
(* - Fields k:A ring and l:B ring; a field embedding of k into l is          *)
(*   sg:A->B (sigma is a HOL constant) with ring_homomorphism (k,l) sg. The  *)
(*   base changes of objects and of raw tensors are                          *)
(*   tr_schanuel_tensor_price_obj_base l sg and _raw_base sg                 *)
(*   (Tensor/tr_schanuel_tensor_price_tensor.ml).                            *)
(* - tr_schanuel_tensor_price_mask: the integer kernel is m:idx->int on the  *)
(*   format of the product layout, pure over integer_ring, zero-one on the   *)
(*   format; the sum is a ring sum over the format of FST r, the cast of an  *)
(*   integer into k is ring_of_int k.                                        *)
(* - TR_SCHANUEL_TENSOR_PRICE_RATE_MASK, _ASYMPTOTIC_SPAN_MASK and           *)
(*   _ASYMPTOTIC_SPAN_UNBASE hold for any site type: the mask expansion      *)
(*   TR_SCHANUEL_TENSOR_HEIGHT_MASK_POW uses a finite site set containing    *)
(*   the supports, which always exists.                                      *)
(* - The base change of a menu is IMAGE (tr_schanuel_tensor_price_obj_base   *)
(*   l sg) (no constant; TR_SCHANUEL_TENSOR_PRICE_MENU_BASE);                *)
(*   _MENU_BASE_COIN says that the base change of                            *)
(*   tr_schanuel_tensor_price_coin k s is tr_schanuel_tensor_price_coin l s. *)
(* - TR_SCHANUEL_TENSOR_PRICE_EXTEND_FINITE is stated for objects supported  *)
(*   in a finite nonempty site set s. In TR_SCHANUEL_TENSOR_PRICE_GLUE the   *)
(*   closed sets of prices indexed by the finite site sets are               *)
(*   C:(S->bool)->price set, closed in the price topology for finite s,      *)
(*   antitone on finite sets; the prices with the given distances are        *)
(*   assumed for finite nonempty s.                                          *)
(* - TR_SCHANUEL_TENSOR_PRICE_WIRELAWS: the proof cites                      *)
(*   TR_SCHANUEL_TENSOR_PRICE_PRICE_COMPLEX_LAWS of                          *)
(*   Tensor/tr_schanuel_tensor_price_labels.ml for the complex wire laws.    *)
(* Arithmetic priority: real.                                                *)
(* ========================================================================= *)
(* Pruned for this repository: 39 of the 40 theorems of this file are kept.  *)

type_invention_error := false;;
needs "Tensor/tr_schanuel_tensor_height_signs.ml";;
needs "Tensor/tr_schanuel_tensor_price_labels.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* Masks and receiving alphabets.                                            *)
(* ------------------------------------------------------------------------- *)

let tr_schanuel_tensor_price_mask = new_definition
 `tr_schanuel_tensor_price_mask (k:A ring) (r:(S)layout#(idx->A))
                                (s:(S)layout#(idx->A)) <=>
    ?m:idx->int.
       tr_tensor_layout_pure integer_ring
         (tr_tensor_layout_prod (FST r) (FST s)) m /\
       (!p. p IN tr_tensor_layout_fmt (tr_tensor_layout_prod (FST r) (FST s))
            ==> m p = &0 \/ m p = &1) /\
       (!j. j IN tr_tensor_layout_fmt (FST s)
            ==> SND s j =
                ring_sum k (tr_tensor_layout_fmt (FST r))
                  (\i. ring_mul k (SND r i) (ring_of_int k (m (ixpair i j)))))`;;

let TR_SCHANUEL_TENSOR_PRICE_MASK_RES = prove
 (`!(k:A ring) (r:(S)layout#(idx->A)) s.
        field k /\ tr_schanuel_tensor_price_raw k r /\
        tr_schanuel_tensor_price_raw k s /\ tr_schanuel_tensor_price_mask k r s
        ==> tr_schanuel_tensor_price_obj_res k
              (tr_schanuel_tensor_price_raw_obj k r)
              (tr_schanuel_tensor_price_raw_obj k s)`,
  ASM_SMT_TAC[tr_schanuel_tensor_price_mask; TR_SCHANUEL_TENSOR_PRICE_OBJ_RES_OBJ;
    tr_tensor_layout_res; TR_TENSOR_LAYOUT_PURE_HOM; RING_HOMOMORPHISM_INTEGER_RING_OF_INT]);;

let TR_SCHANUEL_TENSOR_PRICE_MASK_BASIS = prove
 (`!(k:A ring) (r:(S)layout#(idx->A)) (L:(S)layout) i.
        field k /\ tr_schanuel_tensor_price_raw k r /\
        ~(tr_schanuel_tensor_price_raw_obj k r = tr_schanuel_tensor_price_obj_zero k) /\
        i IN tr_tensor_layout_fmt L
        ==> ?d. d IN ring_carrier k /\ ~(d = ring_0 k) /\
                tr_schanuel_tensor_price_mask k r
                  (L,(\j. if j = i then d else ring_0 k))`,
  REPEAT STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [TR_SCHANUEL_TENSOR_PRICE_RAW_OBJ_NE]) THEN
  DISCH_THEN(X_CHOOSE_THEN `x:idx` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `!y. y IN tr_tensor_layout_fmt (FST (r:(S)layout#(idx->A)))
                    ==> SND r y IN ring_carrier (k:A ring)` ASSUME_TAC THENL
   [ASM_MESON_TAC[tr_schanuel_tensor_price_raw]; ALL_TAC] THEN
  EXISTS_TAC `SND (r:(S)layout#(idx->A)) x` THEN ASM_SIMP_TAC[tr_schanuel_tensor_price_mask] THEN
  EXISTS_TAC `\p:idx. if p = ixpair x i then &1:int else &0` THEN
  REPEAT CONJ_TAC THENL
   [MP_TAC(ISPECL [`integer_ring`;
                   `tr_tensor_layout_prod (FST (r:(S)layout#(idx->A))) (L:(S)layout)`;
                   `tr_tensor_layout_prod (FST (r:(S)layout#(idx->A))) (L:(S)layout)`;
                   `\p:idx. p`; `\p:idx. ixpair x i`] TR_TENSOR_LAYOUT_PURE_EQ) THEN
    ASM_SIMP_TAC[TR_TENSOR_LAYOUT_LOCAL_ID; INTEGER_RING; TR_TENSOR_LAYOUT_REL_PROD;
                 TR_BASIC_IXPAIR_IN_IXPROD; TR_TENSOR_LAYOUT_LOCAL_CONST];
    GEN_TAC THEN DISCH_TAC THEN BETA_TAC THEN COND_CASES_TAC THEN REWRITE_TAC[];
    X_GEN_TAC `j:idx` THEN DISCH_TAC THEN
    REWRITE_TAC[TR_BASIC_IXPAIR] THEN
    ASM_CASES_TAC `j:idx = i` THEN ASM_REWRITE_TAC[] THENL
     [TRANS_TAC EQ_TRANS
       `ring_sum (k:A ring) (tr_tensor_layout_fmt (FST (r:(S)layout#(idx->A))))
          (\y. if y = x then SND r x else ring_0 k)` THEN
      CONJ_TAC THENL
       [ASM_SIMP_TAC[RING_SUM_DELTA];
        ASM_SMT_TAC[RING_OF_INT_1; RING_OF_INT_0; RING_MUL_RID; RING_MUL_RZERO; RING_SUM_EQ]];
      ASM_SIMP_TAC[RING_OF_INT_0; RING_MUL_RZERO; RING_SUM_EQ_0]]]);;

let tr_schanuel_tensor_price_receives = new_definition
 `tr_schanuel_tensor_price_receives (k:A ring)
    (Al:num#((S)layout#(idx->A))->bool) V <=>
    !m x. 0 < m /\ x IN tr_schanuel_tensor_price_set_pow k V m
          ==> ?r. tr_schanuel_tensor_price_raw k r /\
                  tr_schanuel_tensor_price_raw_obj k r = x /\
                  !n s. 0 < n /\ tr_schanuel_tensor_price_raw k s /\
                        tr_schanuel_tensor_price_mask k
                          (tr_schanuel_tensor_price_raw_power k r n) s
                        ==> (m * n,tr_schanuel_tensor_price_raw_obj k s) IN Al`;;

let TR_SCHANUEL_TENSOR_PRICE_MASK_OBJ_POW_1 = prove
 (`!(k:A ring) (x:(S)layout#(idx->A)).
        x IN tr_schanuel_tensor_price_obj k
        ==> tr_schanuel_tensor_price_obj_pow k x 1 = x`,
  ASM_SMT_TAC[TR_SCHANUEL_TENSOR_PRICE_OBJ_POW_SUC; TR_SCHANUEL_TENSOR_PRICE_OBJ_POW_0;
              TR_SCHANUEL_TENSOR_PRICE_OBJ_MUL_LID]);;

let TR_SCHANUEL_TENSOR_PRICE_MASK_RAW_POWER_RAW = prove
 (`!(k:A ring) (r:(S)layout#(idx->A)) n.
        tr_schanuel_tensor_price_raw k (tr_schanuel_tensor_price_raw_power k r n)`,
  SIMP_TAC[tr_schanuel_tensor_price_raw_power; TR_SCHANUEL_TENSOR_PRICE_RAW_PI_RAW;
    FINITE_NUMSEG_LT]);;

let TR_SCHANUEL_TENSOR_PRICE_RECEIVES_COMPLETE = prove
 (`!(k:A ring) (Al:num#((S)layout#(idx->A))->bool) V.
        field k /\ V SUBSET tr_schanuel_tensor_price_obj k /\
        tr_schanuel_tensor_price_receives k Al V /\
        tr_schanuel_tensor_price_live k V
        ==> tr_schanuel_tensor_price_complete k Al`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC TR_SCHANUEL_TENSOR_PRICE_COMPLETE_OF_BASIS THEN
  ASM_REWRITE_TAC[] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `V:(S)layout#(idx->A)->bool`; `m:num`]
    TR_SCHANUEL_TENSOR_PRICE_LIVE_POW) THEN
  ASM_REWRITE_TAC[tr_schanuel_tensor_price_live] THEN
  DISCH_THEN(X_CHOOSE_THEN `x:(S)layout#(idx->A)` STRIP_ASSUME_TAC) THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`m:num`; `x:(S)layout#(idx->A)`] o
    REWRITE_RULE[tr_schanuel_tensor_price_receives]) THEN
  ASM_SIMP_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `r:(S)layout#(idx->A)` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL [`k:A ring`;
                 `tr_schanuel_tensor_price_raw_power (k:A ring) (r:(S)layout#(idx->A)) 1`;
                 `L:(S)layout`; `i:idx`] TR_SCHANUEL_TENSOR_PRICE_MASK_BASIS) THEN
  ASM_SMT_TAC[TR_SCHANUEL_TENSOR_PRICE_MASK_RAW_POWER_RAW; TR_SCHANUEL_TENSOR_PRICE_RAW_POWER_OBJ;
    TR_SCHANUEL_TENSOR_PRICE_MASK_OBJ_POW_1; tr_schanuel_tensor_price_raw; RING_0;
      TR_SCHANUEL_TENSOR_PRICE_SET_POW_SUBSET]);;

let TR_SCHANUEL_TENSOR_PRICE_MASK_POW_SUM = prove
 (`!(k:A ring) (R:(S)layout) (S0:(S)layout) (a:idx->A) (b:idx->A) (kk:idx->A) n
    (Bs:idx->bool) (c:idx->A) (mask:idx->idx->int).
        (!x. x IN tr_tensor_layout_fmt R ==> a x IN ring_carrier k) /\
        (!p. p IN tr_tensor_layout_fmt (tr_tensor_layout_prod R S0)
             ==> kk p IN ring_carrier k) /\
        (!y. y IN tr_tensor_layout_fmt S0
             ==> b y = ring_sum k (tr_tensor_layout_fmt R)
                         (\x. ring_mul k (a x) (kk (ixpair x y)))) /\
        FINITE Bs /\ (!d. d IN Bs ==> c d IN ring_carrier k) /\
        (!z. z IN tr_tensor_layout_fmt
                    (tr_tensor_layout_pow (tr_tensor_layout_prod R S0) n)
             ==> tr_tensor_tpow k kk n z =
                 ring_sum k Bs (\d. ring_mul k (c d) (ring_of_int k (mask d z))))
        ==> !y. y IN tr_tensor_layout_fmt (tr_tensor_layout_pow S0 n)
                ==> tr_tensor_tpow k b n y =
                    ring_sum k Bs
                      (\d. ring_mul k (c d)
                             (ring_sum k (tr_tensor_layout_fmt (tr_tensor_layout_pow R n))
                                (\x. ring_mul k (tr_tensor_tpow k a n x)
                                       (ring_of_int k (mask d
                                          (ixfun {j | j < n}
                                             (\j. ixpair (ixapp {j | j < n} x j)
                                                         (ixapp {j | j < n} y j))))))))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[TR_TENSOR_LAYOUT_REL_POW] THEN
  X_GEN_TAC `y:idx` THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o check (is_forall o concl)) THEN
  REWRITE_TAC[TR_TENSOR_LAYOUT_REL_POW; TR_TENSOR_LAYOUT_REL_PROD] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `!xv. xv IN ixpow (tr_tensor_layout_fmt (R:(S)layout)) n
         ==> ixfun {j:num | j < n}
               (\j. ixpair (ixapp {j | j < n} xv j) (ixapp {j | j < n} y j)) IN
             ixpow (ixprod (tr_tensor_layout_fmt R) (tr_tensor_layout_fmt (S0:(S)layout))) n /\
             (!j. j < n
                  ==> ixapp {j:num | j < n}
                        (ixfun {j | j < n}
                          (\j. ixpair (ixapp {j | j < n} xv j) (ixapp {j | j < n} y j))) j =
                      ixpair (ixapp {j | j < n} xv j) (ixapp {j | j < n} y j))`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[ixpow; TR_BASIC_IXFUN_IN_IXPI; FINITE_NUMSEG_LT; IN_ELIM_THM;
      TR_BASIC_IXPAIR_IN_IXPROD; TR_TENSOR_PRICE_POWER_IXPOW_APP; TR_BASIC_IXAPP_IXFUN];
    ALL_TAC] THEN
  GEN_REWRITE_TAC LAND_CONV [TR_TENSOR_TPOW_APPLY] THEN
  TRANS_TAC EQ_TRANS
   `ring_product (k:A ring) {i:num | i < n}
      (\i. ring_sum k (tr_tensor_layout_fmt (R:(S)layout))
             (\x. ring_mul k ((a:idx->A) x)
                    ((kk:idx->A) (ixpair x (ixapp {i:num | i < n} y i)))))` THEN
  CONJ_TAC THENL
   [ASM_SMT_TAC[RING_PRODUCT_EQ; TR_TENSOR_PRICE_POWER_IXPOW_APP];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `{i:num | i < n}`;
                 `\i:num. tr_tensor_layout_fmt (R:(S)layout)`;
                 `\(i:num) (x:idx). ring_mul (k:A ring) ((a:idx->A) x)
                       ((kk:idx->A) (ixpair x (ixapp {i:num | i < n} y i)))`]
         TR_TENSOR_LAYOUT_PRODUCT_SUM_IXPI) THEN
  REWRITE_TAC[FINITE_NUMSEG_LT; GSYM ixpow; IN_ELIM_THM; TR_TENSOR_LAYOUT_FINITE] THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[TR_TENSOR_LAYOUT_REL_PROD; TR_BASIC_IXPAIR_IN_IXPROD; RING_MUL;
      TR_TENSOR_PRICE_POWER_IXPOW_APP];
    DISCH_THEN SUBST1_TAC] THEN
  TRANS_TAC EQ_TRANS
   `ring_sum (k:A ring) (ixpow (tr_tensor_layout_fmt (R:(S)layout)) n)
      (\x. ring_sum k Bs
             (\d. ring_mul k ((c:idx->A) d)
                    (ring_mul k (tr_tensor_tpow k (a:idx->A) n x)
                       (ring_of_int k ((mask:idx->idx->int) d
                          (ixfun {j | j < n}
                             (\j. ixpair (ixapp {j | j < n} x j)
                                         (ixapp {j | j < n} y j))))))))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `x:idx` THEN DISCH_TAC THEN BETA_TAC THEN
    TRANS_TAC EQ_TRANS
     `ring_mul (k:A ring) (tr_tensor_tpow k (a:idx->A) n x)
        (tr_tensor_tpow k (kk:idx->A) n
           (ixfun {j | j < n}
              (\j. ixpair (ixapp {j | j < n} x j) (ixapp {j | j < n} y j))))` THEN
    CONJ_TAC THENL
     [REWRITE_TAC[TR_TENSOR_TPOW_APPLY] THEN
      ASM_SIMP_TAC[RING_PRODUCT_MUL; FINITE_NUMSEG_LT; IN_ELIM_THM; TR_TENSOR_LAYOUT_REL_PROD;
        TR_BASIC_IXPAIR_IN_IXPROD; TR_TENSOR_PRICE_POWER_IXPOW_APP] THEN
      AP_TERM_TAC THEN ASM_SMT_TAC[RING_PRODUCT_EQ];
      ALL_TAC] THEN
    ASM_SMT_TAC[RING_SUM_LMUL; RING_MUL; RING_OF_INT; RING_SUM_EQ; RING_MUL_AC;
      TR_TENSOR_TPOW_APPLY; RING_PRODUCT];
    ALL_TAC] THEN
  W(MP_TAC o PART_MATCH (lhand o rand) RING_SUM_SWAP o lhand o snd) THEN
  ASM_SMT_TAC[TR_BASIC_FINITE_IXPOW; TR_TENSOR_LAYOUT_FINITE; RING_MUL; RING_OF_INT; RING_SUM_EQ;
    RING_SUM_LMUL; TR_TENSOR_TPOW_APPLY; RING_PRODUCT]);;

let TR_SCHANUEL_TENSOR_PRICE_RATE_MASK = prove
 (`!(k:A ring) (Al:num#((S)layout#(idx->A))->bool) m r s.
        field k /\
        (!l z. (l,z) IN Al ==> z IN tr_schanuel_tensor_price_obj k) /\
        tr_schanuel_tensor_price_complete k Al /\ 0 < m /\
        tr_schanuel_tensor_price_raw k r /\ tr_schanuel_tensor_price_raw k s /\
        tr_schanuel_tensor_price_obj_res k (tr_schanuel_tensor_price_raw_obj k r)
          (tr_schanuel_tensor_price_raw_obj k s) /\
        (!n z. 0 < n /\ tr_schanuel_tensor_price_raw k z /\
               tr_schanuel_tensor_price_mask k
                 (tr_schanuel_tensor_price_raw_power k r n) z
               ==> (m * n,tr_schanuel_tensor_price_raw_obj k z) IN Al)
        ==> tr_schanuel_tensor_price_rate k Al m
              (tr_schanuel_tensor_price_raw_obj k s) (&0)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `tr_tensor_layout_res (k:A ring) (FST (r:(S)layout#(idx->A))) (SND r)
                  (FST (s:(S)layout#(idx->A))) (SND s)` MP_TAC THENL
   [ASM_MESON_TAC[TR_SCHANUEL_TENSOR_PRICE_OBJ_RES_OBJ]; ALL_TAC] THEN
  REWRITE_TAC[tr_tensor_layout_res] THEN
  DISCH_THEN(X_CHOOSE_THEN `kk:idx->A` STRIP_ASSUME_TAC) THEN
  MATCH_MP_TAC TR_SCHANUEL_TENSOR_PRICE_RATE_OF_EXACT THEN
  ASM_SIMP_TAC[TR_SCHANUEL_TENSOR_PRICE_RAW_OBJ_IN] THEN
  X_GEN_TAC `e:real` THEN DISCH_TAC THEN
  MP_TAC(SPECL [`CARD (tr_tensor_layout_fmt (tr_tensor_layout_prod
                   (FST (r:(S)layout#(idx->A))) (FST (s:(S)layout#(idx->A)))))`;
                `e * &m`] TR_TENSOR_EVENTUALLY_POLY_LE) THEN
  ASM_SIMP_TAC[REAL_LT_MUL; REAL_OF_NUM_LT] THEN
  DISCH_THEN(X_CHOOSE_TAC `N:num`) THEN
  EXISTS_TAC `N + 1` THEN REWRITE_TAC[ARITH_RULE `0 < N + 1`] THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `N + 1`) THEN REWRITE_TAC[ARITH_RULE `N <= N + 1`] THEN
  SUBGOAL_THEN `0 < N + 1` MP_TAC THENL [ARITH_TAC; ALL_TAC] THEN
  SPEC_TAC(`N + 1`,`n:num`) THEN X_GEN_TAC `n:num` THEN REPEAT DISCH_TAC THEN
  MP_TAC(ISPECL [`k:A ring`;
                 `tr_tensor_layout_supp (tr_tensor_layout_prod
                    (FST (r:(S)layout#(idx->A))) (FST (s:(S)layout#(idx->A))))`;
                 `tr_tensor_layout_prod (FST (r:(S)layout#(idx->A))) (FST (s:(S)layout#(idx->A)))`;
                 `kk:idx->A`; `n:num`] TR_SCHANUEL_TENSOR_HEIGHT_MASK_POW) THEN
  ASM_REWRITE_TAC[TR_TENSOR_LAYOUT_FINITE_SUPP; SUBSET_REFL] THEN
  DISCH_THEN(X_CHOOSE_THEN `Bs:idx->bool` (X_CHOOSE_THEN `c:idx->A`
    (X_CHOOSE_THEN `mask:idx->idx->int` STRIP_ASSUME_TAC))) THEN
  ASM_SIMP_TAC[GSYM TR_SCHANUEL_TENSOR_PRICE_RAW_POWER_OBJ; tr_schanuel_tensor_price_raw_power;
    tr_schanuel_tensor_price_raw_pi; GSYM tr_tensor_layout_pow; GSYM tr_tensor_tpow] THEN
  MATCH_MP_TAC TR_SCHANUEL_TENSOR_PRICE_SINGLE_MONO THEN
  EXISTS_TAC `Al:num#((S)layout#(idx->A))->bool` THEN
  EXISTS_TAC `tr_tensor_bits (Bs:idx->bool) + &0` THEN
  REWRITE_TAC[SUBSET_REFL] THEN CONJ_TAC THENL
   [MATCH_MP_TAC TR_SCHANUEL_TENSOR_PRICE_SINGLE_OF_SUM THEN
    EXISTS_TAC
     `\d y. ring_sum (k:A ring)
              (tr_tensor_layout_fmt (tr_tensor_layout_pow (FST (r:(S)layout#(idx->A))) n))
              (\x. ring_mul k (tr_tensor_tpow k (SND r) n x)
                     (ring_of_int k ((mask:idx->idx->int) d
                        (ixfun {j | j < n}
                           (\j. ixpair (ixapp {j | j < n} x j)
                                       (ixapp {j | j < n} y j))))))` THEN
    EXISTS_TAC `c:idx->A` THEN
    ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [X_GEN_TAC `d:idx` THEN DISCH_TAC THEN ASM_SIMP_TAC[] THEN
      MATCH_MP_TAC(TAUT `p /\ (p ==> q) ==> p /\ q`) THEN CONJ_TAC THENL
       [REWRITE_TAC[tr_schanuel_tensor_price_raw; RING_SUM]; DISCH_TAC] THEN
      MATCH_MP_TAC TR_SCHANUEL_TENSOR_PRICE_SINGLE_ATOM THEN
      ASM_SIMP_TAC[TR_SCHANUEL_TENSOR_PRICE_RAW_OBJ_IN; LT_MULT] THEN
      FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[tr_schanuel_tensor_price_mask;
        tr_schanuel_tensor_price_raw_power; tr_schanuel_tensor_price_raw_pi;
        GSYM tr_tensor_layout_pow; GSYM tr_tensor_tpow] THEN
      EXISTS_TAC `\p. (mask:idx->idx->int) d
                        (ixfun {j:num | j < n}
                           (\j. ixpair (ixapp {j | j < n} (ixfst p) j)
                                       (ixapp {j | j < n} (ixsnd p) j)))` THEN
      ASM_SIMP_TAC[TR_BASIC_IXPAIR] THEN
      MP_TAC(ISPECL [`integer_ring`;
                     `tr_tensor_layout_pow (tr_tensor_layout_prod
                        (FST (r:(S)layout#(idx->A))) (FST (s:(S)layout#(idx->A)))) n`;
                     `tr_tensor_layout_prod
                        (tr_tensor_layout_pow (FST (r:(S)layout#(idx->A))) n)
                        (tr_tensor_layout_pow (FST (s:(S)layout#(idx->A))) n)`;
                     `(mask:idx->idx->int) d`;
                     `\z. ixfun {j:num | j < n}
                            (\j. ixpair (ixapp {j | j < n} (ixfst z) j)
                                        (ixapp {j | j < n} (ixsnd z) j))`]
             TR_TENSOR_LAYOUT_PURE_PULL) THEN
      ASM_SIMP_TAC[TR_SCHANUEL_TENSOR_HEIGHT_SIGNS_LOCAL_ZIP_LEMMA];
      MATCH_MP_TAC TR_SCHANUEL_TENSOR_PRICE_MASK_POW_SUM THEN
      EXISTS_TAC `kk:idx->A` THEN ASM_SMT_TAC[tr_schanuel_tensor_price_raw;
        TR_TENSOR_LAYOUT_PURE_IN_CARRIER]];
    ASM_SMT_TAC[REAL_ADD_RID; tr_tensor_bits; REAL_LE_MUL;
      TR_TENSOR_BITS_LE_IFF; REAL_OF_NUM_POW; REAL_OF_NUM_MUL; REAL_MUL_ASSOC]]);;

let TR_SCHANUEL_TENSOR_PRICE_ASYMPTOTIC_SPAN_MASK = prove
 (`!(k:A ring) (Al:num#((S)layout#(idx->A))->bool) x V.
        field k /\
        (!l z. (l,z) IN Al ==> z IN tr_schanuel_tensor_price_obj k) /\
        x IN tr_schanuel_tensor_price_obj k /\
        V SUBSET tr_schanuel_tensor_price_obj k /\
        tr_schanuel_tensor_price_asymptotic_span k x V /\
        tr_schanuel_tensor_price_live k V /\
        tr_schanuel_tensor_price_receives k Al V
        ==> tr_schanuel_tensor_price_rate k Al 1 x (&0)`,
  REPEAT STRIP_TAC THEN
  MATCH_MP_TAC TR_SCHANUEL_TENSOR_PRICE_RATE_SUBSTITUTE THEN
  EXISTS_TAC `tr_schanuel_tensor_price_packets (k:A ring) (V:(S)layout#(idx->A)->bool)` THEN
  ASM_SIMP_TAC[ARITH_RULE `0 < 1`; GSYM TR_SCHANUEL_TENSOR_PRICE_BUY_IFF;
    tr_schanuel_tensor_price_packets; IN_ELIM_THM; TR_SCHANUEL_TENSOR_PRICE_RECEIVES_COMPLETE] THEN
  ASM_SMT_TAC[tr_schanuel_tensor_price_receives; TR_SCHANUEL_TENSOR_PRICE_OBJ_EXISTS_REP;
    TR_SCHANUEL_TENSOR_PRICE_RATE_MASK; TR_SCHANUEL_TENSOR_PRICE_RECEIVES_COMPLETE]);;

(* ------------------------------------------------------------------------- *)
(* Base change.                                                              *)
(* ------------------------------------------------------------------------- *)

let TR_SCHANUEL_TENSOR_PRICE_RAW_UNBASE = prove
 (`!(k:A ring) (l:B ring) (sg:A->B) (L:(S)layout) t x.
        field k /\ field l /\ ring_homomorphism (k,l) sg /\
        tr_schanuel_tensor_price_raw l (L,t) /\
        x IN tr_schanuel_tensor_price_obj k /\
        tr_schanuel_tensor_price_raw_obj l (L,t) =
        tr_schanuel_tensor_price_obj_base l sg x
        ==> ?u. tr_schanuel_tensor_price_raw k (L,u) /\
                tr_schanuel_tensor_price_raw_obj k (L,u) = x /\
                !i. i IN tr_tensor_layout_fmt L ==> sg (u i) = t i`,
  REPEAT STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o REWRITE_RULE[tr_schanuel_tensor_price_obj_base] o
    check (is_eq o concl)) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP TR_SCHANUEL_TENSOR_PRICE_OBJ_REP) THEN
  REWRITE_TAC[TR_SCHANUEL_TENSOR_PRICE_RAW_OBJ_EQ; tr_schanuel_tensor_price_raw_rel;
    tr_schanuel_tensor_price_raw_base] THEN
  STRIP_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o MATCH_MP TR_SCHANUEL_TENSOR_PRICE_RAW_ISO_ELIM) THEN
    REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `e:idx->idx` (X_CHOOSE_THEN `e':idx->idx`
      STRIP_ASSUME_TAC)) THEN
    EXISTS_TAC `\i. SND (x:(S)layout#(idx->A)) ((e:idx->idx) i)` THEN
    ASM_SMT_TAC[tr_schanuel_tensor_price_raw; TR_SCHANUEL_TENSOR_PRICE_RAW_OBJ_EQ;
      tr_schanuel_tensor_price_raw_rel; TR_SCHANUEL_TENSOR_PRICE_RAW_ISO_INTRO];
    EXISTS_TAC `\i:idx. ring_0 (k:A ring)` THEN
    ASM_SIMP_TAC[RING_HOMOMORPHISM_0; tr_schanuel_tensor_price_raw; RING_0] THEN
    ASM_SMT_TAC[TR_SCHANUEL_TENSOR_PRICE_RAW_BASE_OBJ_ZERO;
      TR_SCHANUEL_TENSOR_PRICE_RAW_OBJ_ZERO_IFF; tr_schanuel_tensor_price_raw_base]]);;

let TR_SCHANUEL_TENSOR_PRICE_SHORT_ENTRY_BASE = prove
 (`!(k:A ring) (l:B ring) (sg:A->B) c x.
        field k /\ field l /\ ring_homomorphism (k,l) sg /\
        x IN ring_carrier k /\ tr_schanuel_tensor_price_short_entry k c x
        ==> tr_schanuel_tensor_price_short_entry l c (sg x)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[tr_schanuel_tensor_price_short_entry] THEN
  STRIP_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN `number_field (k:A ring)` (fun th -> FIRST_X_ASSUM(MP_TAC o C MP th)) THENL
   [ASM_SIMP_TAC[NUMBER_FIELD_HOMOMORPHIC_PREIMAGE];
    ALL_TAC] THEN
  STRIP_TAC THEN CONJ_TAC THENL
   [MP_TAC(ISPECL [`integer_ring`; `k:A ring`; `l:B ring`; `ring_of_int (k:A ring)`;
                   `sg:A->B`; `x:A`] INTEGRAL_ELEMENT_HOMOMORPHIC_IMAGE) THEN
    ASM_SMT_TAC[RING_HOMOMORPHISM_INTEGER_RING_OF_INT; FUN_EQ_THM; o_THM;
      RING_HOMOMORPHISM_RING_OF_INT];
    ASM_SMT_TAC[o_THM; RING_HOMOMORPHISM_COMPOSE]]);;

(* As is a set of objects (As SUBSET tr_schanuel_tensor_price_obj k) *)
let TR_SCHANUEL_TENSOR_PRICE_DUAL_BOUND_UNBASE = prove
 (`!(k:A ring) (l:B ring) (sg:A->B) (As:(S)layout#(idx->A)->bool) Bs c b x.
        field k /\ field l /\ ring_homomorphism (k,l) sg /\
        x IN tr_schanuel_tensor_price_obj k /\
        As SUBSET tr_schanuel_tensor_price_obj k /\
        tr_schanuel_tensor_price_dual_bound l Bs c b
          (tr_schanuel_tensor_price_obj_base l sg x) /\
        Bs SUBSET IMAGE (tr_schanuel_tensor_price_obj_base l sg) As
        ==> tr_schanuel_tensor_price_dual_bound k As c b x`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[tr_schanuel_tensor_price_dual_bound] THEN
  MAP_EVERY X_GEN_TAC [`L:(S)layout`; `v:idx->A`] THEN STRIP_TAC THEN
  SUBGOAL_THEN `ring_monomorphism (k:A ring,l:B ring) sg` ASSUME_TAC THENL
   [ASM_MESON_TAC[TR_SCHANUEL_TENSOR_PRICE_FIELD_HOM_MONO]; ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`L:(S)layout`; `\i. (sg:A->B) ((v:idx->A) i)`] o
    REWRITE_RULE[tr_schanuel_tensor_price_dual_bound]) THEN
  ANTS_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `sg:A->B`; `(L:(S)layout,(v:idx->A))`]
      TR_SCHANUEL_TENSOR_PRICE_RAW_BASE_RAW) THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `sg:A->B`; `(L:(S)layout,(v:idx->A))`]
      TR_SCHANUEL_TENSOR_PRICE_RAW_BASE_OBJ) THEN
    ASM_REWRITE_TAC[tr_schanuel_tensor_price_raw_base] THEN MESON_TAC[];
    ALL_TAC] THEN
  DISCH_THEN(MP_TAC o REWRITE_RULE[tr_schanuel_tensor_price_tests]) THEN
  DISCH_THEN(X_CHOOSE_THEN `W:(idx->B)->bool` (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "Wmem") (LABEL_TAC "Wtest"))))) THEN
  SUBGOAL_THEN
   `!w. w IN W
        ==> ?u. tr_schanuel_tensor_price_raw k ((L:(S)layout),(u:idx->A)) /\
                tr_schanuel_tensor_price_raw_obj k (L,u) IN As /\
                !i. i IN tr_tensor_layout_fmt L ==> (sg:A->B) (u i) = w i`
  MP_TAC THENL
   [ASM_SMT_TAC[IN_IMAGE; TR_SCHANUEL_TENSOR_PRICE_RAW_UNBASE];
    ALL_TAC] THEN
  GEN_REWRITE_TAC (LAND_CONV o BINDER_CONV) [RIGHT_IMP_EXISTS_THM] THEN
  REWRITE_TAC[SKOLEM_THM] THEN
  DISCH_THEN(X_CHOOSE_THEN `u:(idx->B)->idx->A` (LABEL_TAC "u")) THEN
  MATCH_MP_TAC(ISPECL [`k:A ring`; `As:(S)layout#(idx->A)->bool`; `c:real`; `b:real`;
                       `L:(S)layout`; `v:idx->A`; `W:(idx->B)->bool`;
                       `u:(idx->B)->idx->A`] TR_SCHANUEL_TENSOR_PRICE_TESTS_OF_FAMILY) THEN
  ASM_SIMP_TAC[] THEN
  X_GEN_TAC `f:idx->A` THEN STRIP_TAC THEN
  FIRST_ASSUM(MATCH_MP_TAC o CONJUNCT2 o REWRITE_RULE[ring_monomorphism]) THEN
  ASM_SIMP_TAC[RING_SUM; RING_0; RING_HOMOMORPHISM_0] THEN
  SUBGOAL_THEN `!x. x IN tr_tensor_layout_fmt (L:(S)layout) ==> (v:idx->A) x IN ring_carrier k`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[tr_schanuel_tensor_price_raw]; ALL_TAC] THEN
  ASM_SIMP_TAC[RING_HOMOMORPHISM_SUM_MUL; TR_TENSOR_LAYOUT_FINITE] THEN
  USE_THEN "Wtest" MATCH_MP_TAC THEN CONJ_TAC THENL
   [ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER; TR_SCHANUEL_TENSOR_PRICE_SHORT_ENTRY_BASE];
    X_GEN_TAC `w:idx->B` THEN DISCH_TAC THEN
    USE_THEN "u" (STRIP_ASSUME_TAC o C MATCH_MP (ASSUME `(w:idx->B) IN W`)) THEN
    TRANS_TAC EQ_TRANS
     `ring_sum (l:B ring) (tr_tensor_layout_fmt (L:(S)layout))
        (\x. ring_mul l ((sg:A->B) ((f:idx->A) x))
                        (sg ((u:(idx->B)->idx->A) w x)))` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC RING_SUM_EQ THEN ASM_SIMP_TAC[];
      ALL_TAC] THEN
    TRANS_TAC EQ_TRANS
     `(sg:A->B) (ring_sum (k:A ring) (tr_tensor_layout_fmt (L:(S)layout))
                   (\x. ring_mul k ((f:idx->A) x) ((u:(idx->B)->idx->A) w x)))` THEN
    CONJ_TAC THENL
     [CONV_TAC SYM_CONV THEN MATCH_MP_TAC RING_HOMOMORPHISM_SUM_MUL THEN
      ASM_SMT_TAC[TR_TENSOR_LAYOUT_FINITE; tr_schanuel_tensor_price_raw];
      ASM_SIMP_TAC[RING_HOMOMORPHISM_0]]]);;

let TR_SCHANUEL_TENSOR_PRICE_MASK_UNBASE = prove
 (`!(k:A ring) (l:B ring) (sg:A->B) (r:(S)layout#(idx->A)) s.
        field k /\ field l /\ ring_homomorphism (k,l) sg /\
        tr_schanuel_tensor_price_raw k r /\ tr_schanuel_tensor_price_raw l s /\
        tr_schanuel_tensor_price_mask l (tr_schanuel_tensor_price_raw_base sg r) s
        ==> ?x. x IN tr_schanuel_tensor_price_obj k /\
                tr_schanuel_tensor_price_obj_res k
                  (tr_schanuel_tensor_price_raw_obj k r) x /\
                tr_schanuel_tensor_price_obj_base l sg x =
                tr_schanuel_tensor_price_raw_obj l s`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[tr_schanuel_tensor_price_mask; tr_schanuel_tensor_price_raw_base] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 ASSUME_TAC (X_CHOOSE_THEN `m:idx->int` STRIP_ASSUME_TAC)))))) THEN
  SUBGOAL_THEN `!i. i IN tr_tensor_layout_fmt (FST (r:(S)layout#(idx->A)))
                    ==> SND r i IN ring_carrier (k:A ring)` ASSUME_TAC THENL
   [ASM_SMT_TAC[tr_schanuel_tensor_price_raw]; ALL_TAC] THEN
  EXISTS_TAC
   `tr_schanuel_tensor_price_raw_obj (k:A ring)
      (FST (s:(S)layout#(idx->B)),
       (\j. ring_sum k (tr_tensor_layout_fmt (FST (r:(S)layout#(idx->A))))
              (\i. ring_mul k (SND r i) (ring_of_int k ((m:idx->int) (ixpair i j))))))` THEN
  REPEAT CONJ_TAC THENL
   [ASM_SIMP_TAC[TR_SCHANUEL_TENSOR_PRICE_RAW_OBJ_IN; tr_schanuel_tensor_price_raw; RING_SUM];
    ASM_SMT_TAC[TR_SCHANUEL_TENSOR_PRICE_MASK_RES; tr_schanuel_tensor_price_raw; RING_SUM;
      tr_schanuel_tensor_price_mask];
    ASM_SIMP_TAC[GSYM TR_SCHANUEL_TENSOR_PRICE_RAW_BASE_OBJ; tr_schanuel_tensor_price_raw; RING_SUM;
      tr_schanuel_tensor_price_raw_base] THEN
    GEN_REWRITE_TAC (RAND_CONV o RAND_CONV) [GSYM PAIR] THEN
    MATCH_MP_TAC TR_SCHANUEL_TENSOR_PRICE_BASIC_RAW_OBJ_CONGR THEN
    X_GEN_TAC `j:idx` THEN DISCH_TAC THEN ASM_SIMP_TAC[TR_TENSOR_LAYOUT_FINITE; RING_OF_INT;
      RING_HOMOMORPHISM_RING_OF_INT;
      RING_HOMOMORPHISM_SUM_MUL]]);;

let tr_schanuel_tensor_price_base_pkt = new_definition
 `tr_schanuel_tensor_price_base_pkt (l:B ring) (sg:A->B)
    (p:num#((S)layout#(idx->A))) =
    (FST p,tr_schanuel_tensor_price_obj_base l sg (SND p))`;;

let TR_SCHANUEL_TENSOR_PRICE_MASK_SET_MUL_BASE = prove
 (`!(k:A ring) (l:B ring) (sg:A->B) (U:(S)layout#(idx->A)->bool) V.
        ring_homomorphism (k,l) sg /\
        U SUBSET tr_schanuel_tensor_price_obj k /\
        V SUBSET tr_schanuel_tensor_price_obj k
        ==> IMAGE (tr_schanuel_tensor_price_obj_base l sg)
                  (tr_schanuel_tensor_price_set_mul k U V) =
            tr_schanuel_tensor_price_set_mul l
              (IMAGE (tr_schanuel_tensor_price_obj_base l sg) U)
              (IMAGE (tr_schanuel_tensor_price_obj_base l sg) V)`,
  REWRITE_TAC[SUBSET] THEN REPEAT STRIP_TAC THEN
  REWRITE_TAC[EXTENSION; IN_IMAGE; TR_SCHANUEL_TENSOR_PRICE_IN_SET_MUL] THEN
  ASM_SMT_TAC[TR_SCHANUEL_TENSOR_PRICE_OBJ_BASE_MUL]);;

let TR_SCHANUEL_TENSOR_PRICE_MASK_SET_POW_BASE = prove
 (`!(k:A ring) (l:B ring) (sg:A->B) (U:(S)layout#(idx->A)->bool) n.
        ring_homomorphism (k,l) sg /\ U SUBSET tr_schanuel_tensor_price_obj k
        ==> IMAGE (tr_schanuel_tensor_price_obj_base l sg)
                  (tr_schanuel_tensor_price_set_pow k U n) =
            tr_schanuel_tensor_price_set_pow l
              (IMAGE (tr_schanuel_tensor_price_obj_base l sg) U) n`,
  GEN_TAC THEN GEN_TAC THEN GEN_TAC THEN GEN_TAC THEN
  REWRITE_TAC[RIGHT_FORALL_IMP_THM] THEN STRIP_TAC THEN INDUCT_TAC THEN
  ASM_SIMP_TAC[tr_schanuel_tensor_price_set_pow; IMAGE_CLAUSES;
               TR_SCHANUEL_TENSOR_PRICE_OBJ_BASE_ONE;
               TR_SCHANUEL_TENSOR_PRICE_MASK_SET_MUL_BASE;
               TR_SCHANUEL_TENSOR_PRICE_SET_POW_SUBSET]);;

let TR_SCHANUEL_TENSOR_PRICE_MASK_MASK_CONGR = prove
 (`!(k:A ring) (r:(S)layout#(idx->A)) r' s.
        FST r' = FST r /\
        (!x. x IN tr_tensor_layout_fmt (FST r) ==> SND r' x = SND r x) /\
        tr_schanuel_tensor_price_mask k r s
        ==> tr_schanuel_tensor_price_mask k r' s`,
  ASM_SMT_TAC[tr_schanuel_tensor_price_mask; RING_SUM_EQ]);;

let TR_SCHANUEL_TENSOR_PRICE_MASK_BASE_POWER_RAW = prove
 (`!(k:A ring) (l:B ring) (sg:A->B) (r:(S)layout#(idx->A)) n.
        ring_homomorphism (k,l) sg /\ tr_schanuel_tensor_price_raw k r
        ==> FST (tr_schanuel_tensor_price_raw_base sg
                   (tr_schanuel_tensor_price_raw_power k r n)) =
            FST (tr_schanuel_tensor_price_raw_power l
                   (tr_schanuel_tensor_price_raw_base sg r) n) /\
            !x. x IN tr_tensor_layout_fmt
                       (FST (tr_schanuel_tensor_price_raw_power l
                              (tr_schanuel_tensor_price_raw_base sg r) n))
                ==> SND (tr_schanuel_tensor_price_raw_base sg
                           (tr_schanuel_tensor_price_raw_power k r n)) x =
                    SND (tr_schanuel_tensor_price_raw_power l
                           (tr_schanuel_tensor_price_raw_base sg r) n) x`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[tr_schanuel_tensor_price_raw_power; tr_schanuel_tensor_price_raw_pi;
    tr_schanuel_tensor_price_raw_base; GSYM tr_tensor_layout_pow; TR_TENSOR_LAYOUT_REL_POW;
    TR_TENSOR_TPI_APPLY] THEN
  X_GEN_TAC `x:idx` THEN DISCH_TAC THEN
  MP_TAC(ISPECL
    [`\i. SND (r:(S)layout#(idx->A)) (ixapp {i:num | i < n} x i)`; `{i:num | i < n}`]
    (UNDISCH(ISPECL [`k:A ring`; `l:B ring`; `sg:A->B`] RING_HOMOMORPHISM_PRODUCT))) THEN
  REWRITE_TAC[FINITE_NUMSEG_LT; IN_ELIM_THM; o_DEF] THEN
  ASM_SMT_TAC[tr_schanuel_tensor_price_raw; TR_TENSOR_PRICE_POWER_IXPOW_APP]);;

let TR_SCHANUEL_TENSOR_PRICE_RECEIVES_BASE = prove
 (`!(k:A ring) (l:B ring) (sg:A->B) (V:(S)layout#(idx->A)->bool).
        field k /\ field l /\ ring_homomorphism (k,l) sg /\
        V SUBSET tr_schanuel_tensor_price_obj k
        ==> tr_schanuel_tensor_price_receives l
              (IMAGE (tr_schanuel_tensor_price_base_pkt l sg)
                 (tr_schanuel_tensor_price_packets k V))
              (IMAGE (tr_schanuel_tensor_price_obj_base l sg) V)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[tr_schanuel_tensor_price_receives] THEN
  REPEAT GEN_TAC THEN
  ASM_SIMP_TAC[GSYM TR_SCHANUEL_TENSOR_PRICE_MASK_SET_POW_BASE; IN_IMAGE] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (X_CHOOSE_THEN `y:(S)layout#(idx->A)`
    (CONJUNCTS_THEN2 SUBST1_TAC ASSUME_TAC))) THEN
  SUBGOAL_THEN `(y:(S)layout#(idx->A)) IN tr_schanuel_tensor_price_obj k` ASSUME_TAC THENL
   [ASM_MESON_TAC[TR_SCHANUEL_TENSOR_PRICE_SET_POW_SUBSET; SUBSET]; ALL_TAC] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP TR_SCHANUEL_TENSOR_PRICE_OBJ_REP) THEN
  EXISTS_TAC `tr_schanuel_tensor_price_raw_base (sg:A->B) (y:(S)layout#(idx->A))` THEN
  ASM_SIMP_TAC[TR_SCHANUEL_TENSOR_PRICE_RAW_BASE_RAW] THEN
  CONJ_TAC THENL [ASM_SMT_TAC[TR_SCHANUEL_TENSOR_PRICE_RAW_BASE_OBJ]; ALL_TAC] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `sg:A->B`;
                 `tr_schanuel_tensor_price_raw_power (k:A ring) (y:(S)layout#(idx->A)) n`;
                 `s:(S)layout#(idx->B)`] TR_SCHANUEL_TENSOR_PRICE_MASK_UNBASE) THEN
  ANTS_TAC THENL
   [ASM_SMT_TAC[TR_SCHANUEL_TENSOR_PRICE_MASK_RAW_POWER_RAW;
      TR_SCHANUEL_TENSOR_PRICE_MASK_MASK_CONGR; TR_SCHANUEL_TENSOR_PRICE_MASK_BASE_POWER_RAW];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `z:(S)layout#(idx->A)` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `((m:num) * n, z:(S)layout#(idx->A))` THEN
  ASM_REWRITE_TAC[tr_schanuel_tensor_price_base_pkt; tr_schanuel_tensor_price_packets;
    IN_ELIM_THM] THEN
  ASM_SMT_TAC[TR_SCHANUEL_TENSOR_PRICE_RAW_POWER_OBJ;
    TR_SCHANUEL_TENSOR_PRICE_DUALITY_SET_POW_POW_MEM]);;

let TR_SCHANUEL_TENSOR_PRICE_MASK_OBJ_BASE_PRODUCT = prove
 (`!(k:A ring) (l:B ring) (sg:A->B) (J:C->bool) (w:C->(S)layout#(idx->A)).
        ring_homomorphism (k,l) sg /\ FINITE J /\
        (!i. i IN J ==> w i IN tr_schanuel_tensor_price_obj k)
        ==> tr_schanuel_tensor_price_obj_base l sg
              (tr_schanuel_tensor_price_obj_product k J w) =
            tr_schanuel_tensor_price_obj_product l J
              (\i. tr_schanuel_tensor_price_obj_base l sg (w i))`,
  ASM_SMT_TAC[FINITE_INDUCT_STRONG; TR_SCHANUEL_TENSOR_PRICE_OBJ_PRODUCT_EMPTY;
    TR_SCHANUEL_TENSOR_PRICE_OBJ_BASE_ONE; TR_SCHANUEL_TENSOR_PRICE_OBJ_PRODUCT_INSERT;
    TR_SCHANUEL_TENSOR_PRICE_OBJ_BASE_MUL; TR_SCHANUEL_TENSOR_PRICE_OBJ_PRODUCT_IN;
    TR_SCHANUEL_TENSOR_PRICE_OBJ_BASE_IN]);;

let TR_SCHANUEL_TENSOR_PRICE_MASK_OBJ_BASE_POW = prove
 (`!(k:A ring) (l:B ring) (sg:A->B) (x:(S)layout#(idx->A)) n.
        ring_homomorphism (k,l) sg /\ x IN tr_schanuel_tensor_price_obj k
        ==> tr_schanuel_tensor_price_obj_base l sg
              (tr_schanuel_tensor_price_obj_pow k x n) =
            tr_schanuel_tensor_price_obj_pow l
              (tr_schanuel_tensor_price_obj_base l sg x) n`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SPEC_TAC(`n:num`,`n:num`) THEN INDUCT_TAC THEN
  ASM_SIMP_TAC[TR_SCHANUEL_TENSOR_PRICE_OBJ_POW_0; TR_SCHANUEL_TENSOR_PRICE_OBJ_POW_SUC;
               TR_SCHANUEL_TENSOR_PRICE_OBJ_BASE_ONE; TR_SCHANUEL_TENSOR_PRICE_OBJ_BASE_IN;
               TR_SCHANUEL_TENSOR_PRICE_OBJ_BASE_MUL; TR_SCHANUEL_TENSOR_PRICE_OBJ_POW_IN]);;

let TR_SCHANUEL_TENSOR_PRICE_MASK_OBJ_SUPP_BASE = prove
 (`!(k:A ring) (l:B ring) (sg:A->B) (x:(S)layout#(idx->A)).
        field k /\ field l /\ ring_homomorphism (k,l) sg /\
        x IN tr_schanuel_tensor_price_obj k
        ==> tr_schanuel_tensor_price_obj_supp l
              (tr_schanuel_tensor_price_obj_base l sg x) =
            tr_schanuel_tensor_price_obj_supp k x`,
  ASM_SMT_TAC[TR_SCHANUEL_TENSOR_PRICE_OBJ_BASE_EQ_ZERO; tr_schanuel_tensor_price_obj_base;
    TR_SCHANUEL_TENSOR_PRICE_OBJ_SUPP_OBJ; tr_schanuel_tensor_price_obj_supp;
    tr_schanuel_tensor_price_raw_base]);;

let TR_SCHANUEL_TENSOR_PRICE_WORDS_BASE = prove
 (`!(k:A ring) (l:B ring) (sg:A->B) (Al:num#((S)layout#(idx->A))->bool) Bl n.
        field k /\ field l /\ ring_homomorphism (k,l) sg /\
        (!m z. (m,z) IN Al ==> z IN tr_schanuel_tensor_price_obj k) /\
        Bl SUBSET IMAGE (tr_schanuel_tensor_price_base_pkt l sg) Al
        ==> tr_schanuel_tensor_price_words l Bl n SUBSET
            IMAGE (tr_schanuel_tensor_price_obj_base l sg)
              (tr_schanuel_tensor_price_words k Al n)`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[SUBSET; tr_schanuel_tensor_price_words; IN_ELIM_THM; IN_IMAGE] THEN
  X_GEN_TAC `x:(S)layout#(idx->B)` THEN
  DISCH_THEN(X_CHOOSE_THEN `J:idx->bool` (X_CHOOSE_THEN `lf:idx->num`
    (X_CHOOSE_THEN `w:idx->(S)layout#(idx->B)` STRIP_ASSUME_TAC))) THEN
  SUBGOAL_THEN
   `!i. i IN J ==> ?y. ((lf:idx->num) i,y) IN (Al:num#((S)layout#(idx->A))->bool) /\
                       tr_schanuel_tensor_price_obj_base (l:B ring) (sg:A->B) y =
                       (w:idx->(S)layout#(idx->B)) i`
  MP_TAC THENL
   [ASM_SMT_TAC[IN_IMAGE; tr_schanuel_tensor_price_base_pkt];
    ALL_TAC] THEN
  ASM_SMT_TAC[TR_SCHANUEL_TENSOR_PRICE_MASK_OBJ_BASE_PRODUCT;
    TR_SCHANUEL_TENSOR_PRICE_BASIC_OBJ_PRODUCT_EQ]);;

let TR_SCHANUEL_TENSOR_PRICE_LIVE_BASE = prove
 (`!(k:A ring) (l:B ring) (sg:A->B) (V:(S)layout#(idx->A)->bool).
        field k /\ field l /\ ring_homomorphism (k,l) sg /\
        V SUBSET tr_schanuel_tensor_price_obj k /\
        tr_schanuel_tensor_price_live k V
        ==> tr_schanuel_tensor_price_live l
              (IMAGE (tr_schanuel_tensor_price_obj_base l sg) V)`,
  ASM_SMT_TAC[tr_schanuel_tensor_price_live; FUN_IN_IMAGE;
    TR_SCHANUEL_TENSOR_PRICE_OBJ_BASE_EQ_ZERO]);;

let TR_SCHANUEL_TENSOR_PRICE_ASYMPTOTIC_SPAN_UNBASE = prove
 (`!(k:A ring) (l:B ring) (sg:A->B) (x:(S)layout#(idx->A)) V.
        field k /\ field l /\ ring_homomorphism (k,l) sg /\
        x IN tr_schanuel_tensor_price_obj k /\
        V SUBSET tr_schanuel_tensor_price_obj k /\
        tr_schanuel_tensor_price_asymptotic_span l
          (tr_schanuel_tensor_price_obj_base l sg x)
          (IMAGE (tr_schanuel_tensor_price_obj_base l sg) V) /\
        tr_schanuel_tensor_price_live k V
        ==> tr_schanuel_tensor_price_asymptotic_span k x V`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `!l' z. (l',z) IN tr_schanuel_tensor_price_packets (k:A ring)
                                   (V:(S)layout#(idx->A)->bool)
                       ==> z IN tr_schanuel_tensor_price_obj k` ASSUME_TAC THENL
   [SIMP_TAC[tr_schanuel_tensor_price_packets; IN_ELIM_THM]; ALL_TAC] THEN
  REWRITE_TAC[TR_SCHANUEL_TENSOR_PRICE_BUY_IFF] THEN
  MP_TAC(ISPECL [`l:B ring`;
                 `IMAGE (tr_schanuel_tensor_price_base_pkt (l:B ring) (sg:A->B))
                    (tr_schanuel_tensor_price_packets (k:A ring)
                       (V:(S)layout#(idx->A)->bool))`;
                 `tr_schanuel_tensor_price_obj_base (l:B ring) (sg:A->B)
                    (x:(S)layout#(idx->A))`;
                 `IMAGE (tr_schanuel_tensor_price_obj_base (l:B ring) (sg:A->B))
                    (V:(S)layout#(idx->A)->bool)`]
    TR_SCHANUEL_TENSOR_PRICE_ASYMPTOTIC_SPAN_MASK) THEN
  ANTS_TAC THENL
   [ASM_SMT_TAC[TR_SCHANUEL_TENSOR_PRICE_OBJ_BASE_IN; TR_SCHANUEL_TENSOR_PRICE_LIVE_BASE;
      TR_SCHANUEL_TENSOR_PRICE_RECEIVES_BASE; IN_IMAGE; tr_schanuel_tensor_price_base_pkt];
    ALL_TAC] THEN
  REWRITE_TAC[tr_schanuel_tensor_price_rate] THEN
  DISCH_TAC THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`c:real`; `e:real`]) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `D':num#((S)layout#(idx->B))->bool`
    (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
      (X_CHOOSE_THEN `N:num` (LABEL_TAC "N"))))) THEN
  SUBGOAL_THEN
   `!d. d IN D'
        ==> ?p. p IN tr_schanuel_tensor_price_packets (k:A ring)
                       (V:(S)layout#(idx->A)->bool) /\
                tr_schanuel_tensor_price_base_pkt (l:B ring) (sg:A->B) p = d`
  MP_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
  DISCH_THEN(MP_TAC o REWRITE_RULE[RIGHT_IMP_EXISTS_THM; SKOLEM_THM]) THEN
  DISCH_THEN(X_CHOOSE_THEN `pre:num#((S)layout#(idx->B))->num#((S)layout#(idx->A))`
    (LABEL_TAC "pre")) THEN
  EXISTS_TAC `IMAGE (pre:num#((S)layout#(idx->B))->num#((S)layout#(idx->A))) D'` THEN
  ASM_SIMP_TAC[FINITE_IMAGE] THEN
  CONJ_TAC THENL
   [REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN ASM_MESON_TAC[]; ALL_TAC] THEN
  EXISTS_TAC `N:num` THEN X_GEN_TAC `n:num` THEN DISCH_TAC THEN
  USE_THEN "N" (ASSUME_TAC o C MP (ASSUME `(N:num) <= n`) o SPEC `n:num`) THEN
  MATCH_MP_TAC TR_SCHANUEL_TENSOR_PRICE_DUAL_BOUND_UNBASE THEN
  MAP_EVERY EXISTS_TAC
   [`l:B ring`; `sg:A->B`;
    `tr_schanuel_tensor_price_words (l:B ring)
       (D':num#((S)layout#(idx->B))->bool) (1 * n)`] THEN
  ASM_SMT_TAC[TR_SCHANUEL_TENSOR_PRICE_OBJ_POW_IN; TR_SCHANUEL_TENSOR_PRICE_MASK_OBJ_BASE_POW;
    TR_SCHANUEL_TENSOR_PRICE_WORDS_SUBSET; TR_SCHANUEL_TENSOR_PRICE_WORDS_BASE; IN_IMAGE]);;

let TR_SCHANUEL_TENSOR_PRICE_MASK_IMAGE_MAP_BASE = prove
 (`!(k:A ring) (l:B ring) (sg:A->B) (f:S->S') (V:(S)layout#(idx->A)->bool).
        ring_homomorphism (k,l) sg /\ V SUBSET tr_schanuel_tensor_price_obj k
        ==> IMAGE (tr_schanuel_tensor_price_obj_base l sg)
                  (IMAGE (tr_schanuel_tensor_price_obj_map k f) V) =
            IMAGE (tr_schanuel_tensor_price_obj_map l f)
                  (IMAGE (tr_schanuel_tensor_price_obj_base l sg) V)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[GSYM IMAGE_o] THEN
  MATCH_MP_TAC(SET_RULE
   `(!x. x IN (s:(S)layout#(idx->A)->bool)
         ==> (f:(S)layout#(idx->A)->(S')layout#(idx->B)) x = g x)
    ==> IMAGE f s = IMAGE g s`) THEN
  ASM_SMT_TAC[o_THM; TR_SCHANUEL_TENSOR_PRICE_OBJ_MAP_BASE]);;

let TR_SCHANUEL_TENSOR_PRICE_ASYMPTOTIC_ORDER_UNBASE = prove
 (`!(k:A ring) (l:B ring) (sg:A->B) (U:(S)layout#(idx->A)->bool) V.
        field k /\ field l /\ ring_homomorphism (k,l) sg /\
        U SUBSET tr_schanuel_tensor_price_obj k /\
        V SUBSET tr_schanuel_tensor_price_obj k /\
        tr_schanuel_tensor_price_asymptotic_order l
          (IMAGE (tr_schanuel_tensor_price_obj_base l sg) U)
          (IMAGE (tr_schanuel_tensor_price_obj_base l sg) V) /\
        tr_schanuel_tensor_price_live k V
        ==> tr_schanuel_tensor_price_asymptotic_order k U V`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[tr_schanuel_tensor_price_asymptotic_order] THEN
  REPEAT GEN_TAC THEN
  STRIP_TAC THEN
  ASM_CASES_TAC `z = tr_schanuel_tensor_price_obj_zero (k:A ring):(idx)layout#(idx->A)` THENL
   [ASM_REWRITE_TAC[TR_SCHANUEL_TENSOR_PRICE_ASYMPTOTIC_SPAN_ZERO]; ALL_TAC] THEN
  SUBGOAL_THEN
   `IMAGE (tr_schanuel_tensor_price_obj_map (k:A ring) (f:S->idx)) U SUBSET
    tr_schanuel_tensor_price_obj k /\
    IMAGE (tr_schanuel_tensor_price_obj_map (k:A ring) (f:S->idx)) V SUBSET
    tr_schanuel_tensor_price_obj k`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN
    ASM_SMT_TAC[TR_SCHANUEL_TENSOR_PRICE_OBJ_MAP_IN];
    ALL_TAC] THEN
  SUBGOAL_THEN `(x:(idx)layout#(idx->A)) IN tr_schanuel_tensor_price_obj k` ASSUME_TAC THENL
   [ASM_SMT_TAC[TR_SCHANUEL_TENSOR_PRICE_SET_POW_SUBSET]; ALL_TAC] THEN
  SUBGOAL_THEN `~(s = tr_schanuel_tensor_price_obj_zero (k:A ring):(idx)layout#(idx->A))`
  ASSUME_TAC THENL
   [ASM_MESON_TAC[TR_SCHANUEL_TENSOR_PRICE_OBJ_MUL_IN; TR_SCHANUEL_TENSOR_PRICE_OBJ_MUL_EQ_ZERO;
                  TR_SCHANUEL_TENSOR_PRICE_OBJ_RES_NE];
    ALL_TAC] THEN
  MATCH_MP_TAC TR_SCHANUEL_TENSOR_PRICE_ASYMPTOTIC_SPAN_UNBASE THEN
  MAP_EVERY EXISTS_TAC [`l:B ring`; `sg:A->B`] THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `tr_schanuel_tensor_price_set_pow (k:A ring)
      (IMAGE (tr_schanuel_tensor_price_obj_map k (f:S->idx)) V) m SUBSET
    tr_schanuel_tensor_price_obj k` ASSUME_TAC THENL
   [ASM_SIMP_TAC[TR_SCHANUEL_TENSOR_PRICE_SET_POW_SUBSET]; ALL_TAC] THEN
  SUBGOAL_THEN `{s:(idx)layout#(idx->A)} SUBSET tr_schanuel_tensor_price_obj (k:A ring)`
  ASSUME_TAC THENL [ASM_REWRITE_TAC[SING_SUBSET]; ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [ASM_SIMP_TAC[TR_SCHANUEL_TENSOR_PRICE_SET_MUL_SUBSET];
    ALL_TAC;
    ASM_SIMP_TAC[TR_SCHANUEL_TENSOR_PRICE_LIVE_SINGLETON; TR_SCHANUEL_TENSOR_PRICE_LIVE_MAP;
                 TR_SCHANUEL_TENSOR_PRICE_LIVE_MUL; TR_SCHANUEL_TENSOR_PRICE_LIVE_POW]] THEN
  ASM_SIMP_TAC[TR_SCHANUEL_TENSOR_PRICE_MASK_SET_MUL_BASE; IMAGE_CLAUSES;
               TR_SCHANUEL_TENSOR_PRICE_MASK_SET_POW_BASE;
               TR_SCHANUEL_TENSOR_PRICE_MASK_IMAGE_MAP_BASE] THEN
  FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [tr_schanuel_tensor_price_asymptotic_order]) THEN
  DISCH_THEN(MP_TAC o SPECL
   [`t:idx->bool`; `f:S->idx`; `m:num`;
    `tr_schanuel_tensor_price_obj_base (l:B ring) (sg:A->B) (x:(idx)layout#(idx->A))`;
    `tr_schanuel_tensor_price_obj_base (l:B ring) (sg:A->B) (s:(idx)layout#(idx->A))`;
    `tr_schanuel_tensor_price_obj_base (l:B ring) (sg:A->B) (z:(idx)layout#(idx->A))`]) THEN
  ASM_SIMP_TAC[TR_SCHANUEL_TENSOR_PRICE_OBJ_BASE_IN; TR_SCHANUEL_TENSOR_PRICE_MASK_OBJ_SUPP_BASE] THEN
  DISCH_THEN MATCH_MP_TAC THEN CONJ_TAC THENL
   [ASM_SIMP_TAC[GSYM TR_SCHANUEL_TENSOR_PRICE_MASK_IMAGE_MAP_BASE;
                 GSYM TR_SCHANUEL_TENSOR_PRICE_MASK_SET_POW_BASE] THEN
    ASM SET_TAC[];
    ASM_SMT_TAC[TR_SCHANUEL_TENSOR_PRICE_OBJ_BASE_MUL; TR_SCHANUEL_TENSOR_PRICE_OBJ_RES_BASE;
      TR_SCHANUEL_TENSOR_PRICE_OBJ_MUL_IN]]);;

let TR_SCHANUEL_TENSOR_PRICE_MENU_BASE = prove
 (`!(k:A ring) (l:B ring) (sg:A->B) (s:S->bool) m.
        field k /\ field l /\ ring_homomorphism (k,l) sg /\
        m IN tr_schanuel_tensor_price_menu_on k s
        ==> IMAGE (tr_schanuel_tensor_price_obj_base l sg) m IN
            tr_schanuel_tensor_price_menu_on l s`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[tr_schanuel_tensor_price_menu_on; tr_schanuel_tensor_price_menu; IN_ELIM_THM] THEN
  STRIP_TAC THEN ASM_SIMP_TAC[FINITE_IMAGE] THEN REPEAT CONJ_TAC THENL
   [REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN
    ASM_SMT_TAC[TR_SCHANUEL_TENSOR_PRICE_OBJ_BASE_IN];
    ASM_SIMP_TAC[TR_SCHANUEL_TENSOR_PRICE_LIVE_BASE];
    REWRITE_TAC[FORALL_IN_IMAGE] THEN
    ASM_SMT_TAC[TR_SCHANUEL_TENSOR_PRICE_MASK_OBJ_SUPP_BASE]]);;

let TR_SCHANUEL_TENSOR_PRICE_RAW_BASE_LABEL = prove
 (`!(k:A ring) (l:B ring) (sg:A->B) (Is:C->bool) (g:C->S) (X:idx->bool).
        ring_homomorphism (k,l) sg
        ==> tr_schanuel_tensor_price_raw_base sg
              (tr_schanuel_tensor_price_raw_label k Is g X) =
            tr_schanuel_tensor_price_raw_label l Is g X`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[tr_schanuel_tensor_price_raw_base; tr_schanuel_tensor_price_raw_label;
              PAIR_EQ; tr_tensor_shared; FUN_EQ_THM] THEN
  GEN_TAC THEN COND_CASES_TAC THEN ASM_SIMP_TAC[RING_HOMOMORPHISM_0; RING_HOMOMORPHISM_1]);;

let TR_SCHANUEL_TENSOR_PRICE_RAW_BASE_EDGE = prove
 (`!(k:A ring) (l:B ring) (sg:A->B) (a:S) b (X:idx->bool).
        ring_homomorphism (k,l) sg
        ==> tr_schanuel_tensor_price_raw_base sg
              (tr_schanuel_tensor_price_raw_edge k a b X) =
            tr_schanuel_tensor_price_raw_edge l a b X`,
  ASM_SMT_TAC[tr_schanuel_tensor_price_raw_base; tr_schanuel_tensor_price_raw_edge; PAIR_EQ;
    tr_tensor_wire; RING_HOMOMORPHISM_0; RING_HOMOMORPHISM_1]);;

let TR_SCHANUEL_TENSOR_PRICE_MENU_BASE_COIN = prove
 (`!(k:A ring) (l:B ring) (sg:A->B) (s:S->bool).
        field k /\ field l /\ ring_homomorphism (k,l) sg /\ FINITE s
        ==> tr_schanuel_tensor_price_obj_base l sg
              (tr_schanuel_tensor_price_coin k s) =
            tr_schanuel_tensor_price_coin l s`,
  MESON_TAC[tr_schanuel_tensor_price_coin; TR_SCHANUEL_TENSOR_PRICE_RAW_BASE_OBJ;
            TR_SCHANUEL_TENSOR_PRICE_RAW_LABEL_RAW; TR_SCHANUEL_TENSOR_PRICE_RAW_BASE_LABEL]);;

(* ------------------------------------------------------------------------- *)
(* Price extension along a field embedding.                                  *)
(* ------------------------------------------------------------------------- *)

let TR_SCHANUEL_TENSOR_PRICE_EXTEND_FINITE = prove
 (`!(k:A ring) (l:B ring) (sg:A->B) (p:(S)layout#(idx->A)->real) s.
        field l /\ ring_homomorphism (k,l) sg /\
        tr_schanuel_tensor_price_is_price k p /\ FINITE s /\ ~(s = {})
        ==> ?q. tr_schanuel_tensor_price_is_price l q /\
                !x. x IN tr_schanuel_tensor_price_obj k /\
                    tr_schanuel_tensor_price_obj_supp k x SUBSET s
                    ==> q (tr_schanuel_tensor_price_obj_base l sg x) = p x`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `field (k:A ring)` ASSUME_TAC THENL
   [ASM_MESON_TAC[TR_SCHANUEL_TENSOR_PRICE_BASIC_IS_PRICE_FIELD]; ALL_TAC] THEN
  MP_TAC(ISPECL
   [`tr_schanuel_tensor_price_menu_on (l:B ring) (s:S->bool)`;
    `{tr_schanuel_tensor_price_obj_one (l:B ring):(S)layout#(idx->B)}`;
    `tr_schanuel_tensor_price_set_mul (l:B ring):((S)layout#(idx->B)->bool)->
        ((S)layout#(idx->B)->bool)->((S)layout#(idx->B)->bool)`;
    `(UNION):((S)layout#(idx->B)->bool)->((S)layout#(idx->B)->bool)->
        ((S)layout#(idx->B)->bool)`;
    `tr_schanuel_tensor_price_menu_r (l:B ring):((S)layout#(idx->B)->bool)->
        ((S)layout#(idx->B)->bool)->bool`;
    `tr_schanuel_tensor_price_menu_on (k:A ring) (s:S->bool)`;
    `{tr_schanuel_tensor_price_obj_one (k:A ring):(S)layout#(idx->A)}`;
    `tr_schanuel_tensor_price_set_mul (k:A ring):((S)layout#(idx->A)->bool)->
        ((S)layout#(idx->A)->bool)->((S)layout#(idx->A)->bool)`;
    `(UNION):((S)layout#(idx->A)->bool)->((S)layout#(idx->A)->bool)->
        ((S)layout#(idx->A)->bool)`;
    `tr_schanuel_tensor_price_menu_r (k:A ring):((S)layout#(idx->A)->bool)->
        ((S)layout#(idx->A)->bool)->bool`;
    `\m. tr_schanuel_tensor_price_price_pay (p:(S)layout#(idx->A)->real) m`;
    `IMAGE (tr_schanuel_tensor_price_obj_base (l:B ring) (sg:A->B)
             :(S)layout#(idx->A)->(S)layout#(idx->B))`;
    `{tr_schanuel_tensor_price_coin (k:A ring) (s:S->bool)}`]
   TR_TENSOR_TROPICAL_COMPATIBLE_EXTEND_IMAGE) THEN
  ANTS_TAC THENL
   [SUBGOAL_THEN
     `tr_tensor_tropical_structure
        (tr_schanuel_tensor_price_menu_on (k:A ring) (s:S->bool),
         {tr_schanuel_tensor_price_obj_one k:(S)layout#(idx->A)},
         tr_schanuel_tensor_price_set_mul k,(UNION))`
    ASSUME_TAC THENL
     [MP_TAC(SPEC_ALL TR_SCHANUEL_TENSOR_PRICE_MENU_SUP_DISTRIB) THEN
      ASM_SIMP_TAC[tr_schanuel_tensor_price_menu_ops; tr_tensor_tropical_sup_distrib];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`l:B ring`; `s:S->bool`] TR_SCHANUEL_TENSOR_PRICE_MENU_SUP_DISTRIB) THEN
    MP_TAC(ISPECL [`l:B ring`; `s:S->bool`] TR_SCHANUEL_TENSOR_PRICE_MENU_COMPATIBLE) THEN
    MP_TAC(SPEC_ALL TR_SCHANUEL_TENSOR_PRICE_PRICE_TROPICAL) THEN
    MP_TAC(ISPECL [`l:B ring`; `s:S->bool`] TR_SCHANUEL_TENSOR_PRICE_COIN_UNIT) THEN
    ASM_REWRITE_TAC[tr_schanuel_tensor_price_menu_ops] THEN
    REPEAT DISCH_TAC THEN ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `!m. m IN tr_schanuel_tensor_price_menu_on (k:A ring) (s:S->bool)
                      ==> m SUBSET tr_schanuel_tensor_price_obj k /\
                          tr_schanuel_tensor_price_live k m` ASSUME_TAC THENL
     [ASM_SIMP_TAC[tr_schanuel_tensor_price_menu_on; tr_schanuel_tensor_price_menu; IN_ELIM_THM];
      ALL_TAC] THEN
    ASM_SIMP_TAC[TR_SCHANUEL_TENSOR_PRICE_MENU_BASE; IMAGE_CLAUSES;
      TR_SCHANUEL_TENSOR_PRICE_OBJ_BASE_ONE; TR_SCHANUEL_TENSOR_PRICE_MASK_SET_MUL_BASE;
      IMAGE_UNION; tr_schanuel_tensor_price_menu_r;
      TR_SCHANUEL_TENSOR_PRICE_ASYMPTOTIC_ORDER_UNBASE; TR_SCHANUEL_TENSOR_PRICE_COIN_NE;
      TR_SCHANUEL_TENSOR_PRICE_MENU_SINGLE; TR_SCHANUEL_TENSOR_PRICE_MENU_BASE_COIN];
    ALL_TAC] THEN
  ASM_SMT_TAC[TR_SCHANUEL_TENSOR_PRICE_PRICE_OF_TROPICAL; tr_schanuel_tensor_price_menu_ops;
    TR_SCHANUEL_TENSOR_PRICE_OBJ_BASE_ZERO; TR_SCHANUEL_TENSOR_PRICE_PRICE_ZERO;
    TR_SCHANUEL_TENSOR_PRICE_MENU_SINGLE; TR_SCHANUEL_TENSOR_PRICE_MENU_BASE; IMAGE_CLAUSES;
    TR_SCHANUEL_TENSOR_PRICE_PRICE_PAY_SINGLE]);;

let TR_SCHANUEL_TENSOR_PRICE_MASK_FINSET_NET = prove
 (`?u:(S->bool) net.
        lib_ultrafilter u /\
        !s. FINITE s ==> eventually (\t. FINITE t /\ s SUBSET t) u`,
  SUBGOAL_THEN
   `!s t. s IN {{t:S->bool | FINITE t /\ s SUBSET t} | s | FINITE s} /\
          t IN {{t:S->bool | FINITE t /\ s SUBSET t} | s | FINITE s}
          ==> s INTER t IN {{t:S->bool | FINITE t /\ s SUBSET t} | s | FINITE s}`
  ASSUME_TAC THENL
   [REWRITE_TAC[IN_ELIM_THM] THEN REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    EXISTS_TAC `s' UNION (s'':S->bool)` THEN ASM_REWRITE_TAC[FINITE_UNION] THEN SET_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPEC `lib_net_of {{t:S->bool | FINITE t /\ s SUBSET t} | s | FINITE s}`
    LIB_ULTRAFILTER_EXISTS) THEN
  ASM_SIMP_TAC[trivial_limit; LIB_EVENTUALLY_NET_OF] THEN ANTS_TAC THENL
   [REWRITE_TAC[DE_MORGAN_THM] THEN CONJ_TAC THENL
     [ASM_SMT_TAC[MEMBER_NOT_EMPTY; FINITE_EMPTY];
      REWRITE_TAC[NOT_EXISTS_THM] THEN X_GEN_TAC `w:(S->bool)->bool` THEN
      REWRITE_TAC[IN_ELIM_THM] THEN
      DISCH_THEN(CONJUNCTS_THEN2 (X_CHOOSE_THEN `s:S->bool` STRIP_ASSUME_TAC)
        (MP_TAC o SPEC `s:S->bool`)) THEN
      ASM_REWRITE_TAC[IN_ELIM_THM; SUBSET_REFL]];
    ALL_TAC] THEN
  ASM_SMT_TAC[lib_tendsto; LIB_EVENTUALLY_NET_OF]);;

let TR_SCHANUEL_TENSOR_PRICE_GLUE = prove
 (`!(k:A ring) (D:S->S->real) (C:(S->bool)->((S)layout#(idx->A)->real)->bool).
        field k /\
        (!s. FINITE s ==> closed_in (tr_schanuel_tensor_price_price_topology k) (C s)) /\
        (!s t. FINITE s /\ FINITE t /\ s SUBSET t ==> C t SUBSET C s) /\
        (!s. FINITE s /\ ~(s = {})
             ==> ?p. p IN C s /\
                     !a b. a IN s /\ b IN s
                           ==> tr_schanuel_tensor_price_price_d k p a b = D a b)
        ==> ?p. p IN tr_schanuel_tensor_price_price k /\
                (!a b. tr_schanuel_tensor_price_price_d k p a b = D a b) /\
                (!s. FINITE s ==> p IN C s)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `!s:S->bool. ?q. FINITE s
                    ==> q IN (C:(S->bool)->((S)layout#(idx->A)->real)->bool)
                               ((ARB:S) INSERT s) /\
                        !a b. a IN ARB INSERT s /\ b IN ARB INSERT s
                              ==> tr_schanuel_tensor_price_price_d (k:A ring) q a b =
                                  (D:S->S->real) a b`
  MP_TAC THENL
   [GEN_TAC THEN ASM_CASES_TAC `FINITE (s:S->bool)` THEN ASM_REWRITE_TAC[] THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[FINITE_INSERT; NOT_INSERT_EMPTY];
    REWRITE_TAC[SKOLEM_THM]] THEN
  DISCH_THEN(X_CHOOSE_THEN `ff:(S->bool)->(S)layout#(idx->A)->real` (LABEL_TAC "ff")) THEN
  X_CHOOSE_THEN `u:(S->bool) net` (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "net"))
    (INST_TYPE [`:S`,`:S`] TR_SCHANUEL_TENSOR_PRICE_MASK_FINSET_NET) THEN
  ABBREV_TAC `fu = \t:S->bool. if FINITE t then (ff:(S->bool)->(S)layout#(idx->A)->real) t
                               else tr_schanuel_tensor_price_zero_price (k:A ring)` THEN
  SUBGOAL_THEN `!t:S->bool. FINITE t ==> (fu:(S->bool)->(S)layout#(idx->A)->real) t = ff t`
  ASSUME_TAC THENL [EXPAND_TAC "fu" THEN SIMP_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `!t:S->bool. (fu:(S->bool)->(S)layout#(idx->A)->real) t IN
                            tr_schanuel_tensor_price_price (k:A ring)`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[FINITE_INSERT; TR_SCHANUEL_TENSOR_PRICE_PRICE_SPEC;
     TR_SCHANUEL_TENSOR_PRICE_ZERO_PRICE; TR_SCHANUEL_TENSOR_PRICE_LABELS_TOPSPACE_PRICE;
       CLOSED_IN_SUBSET];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!a b. eventually
            (\t:S->bool. FINITE t /\ {a,b} SUBSET t /\
                         tr_schanuel_tensor_price_price_d (k:A ring)
                           ((fu:(S->bool)->(S)layout#(idx->A)->real) t) a b =
                         (D:S->S->real) a b) u`
  ASSUME_TAC THENL
   [REPEAT GEN_TAC THEN
    REMOVE_THEN "net" (MP_TAC o SPEC `{a:S,b}`) THEN
    REWRITE_TAC[FINITE_INSERT; FINITE_EMPTY] THEN
    MATCH_MP_TAC(REWRITE_RULE[IMP_CONJ] EVENTUALLY_MONO) THEN
    X_GEN_TAC `t:S->bool` THEN BETA_TAC THEN STRIP_TAC THEN ASM_SIMP_TAC[] THEN
    USE_THEN "ff" (MP_TAC o C MP (ASSUME `FINITE (t:S->bool)`) o SPEC `t:S->bool`) THEN
    DISCH_THEN(MATCH_MP_TAC o CONJUNCT2) THEN
    UNDISCH_TAC `{a:S,b} SUBSET t` THEN SET_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `D:S->S->real`; `fu:(S->bool)->(S)layout#(idx->A)->real`;
                 `u:(S->bool) net`] TR_SCHANUEL_TENSOR_PRICE_PRICE_ULTRALIMIT) THEN
  ANTS_TAC THENL
   [ASM_SMT_TAC[EVENTUALLY_MONO];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_TAC `q:(S)layout#(idx->A)->real`) THEN
  EXISTS_TAC `q:(S)layout#(idx->A)->real` THEN
  SUBGOAL_THEN `~trivial_limit (u:(S->bool) net)` ASSUME_TAC THENL
   [ASM_SMT_TAC[lib_ultrafilter]; ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [ASM_SMT_TAC[LIMIT_IN_TOPSPACE; TR_SCHANUEL_TENSOR_PRICE_LABELS_TOPSPACE_PRICE];
    REPEAT GEN_TAC THEN
    MP_TAC(ISPECL
     [`u:(S->bool) net`;
      `tr_schanuel_tensor_price_price_topology (k:A ring)
         :((S)layout#(idx->A)->real)topology`;
      `{p | p IN topspace (tr_schanuel_tensor_price_price_topology (k:A ring)) /\
            tr_schanuel_tensor_price_price_d k (p:(S)layout#(idx->A)->real) a b IN
            {(D:S->S->real) a b}}`;
      `fu:(S->bool)->(S)layout#(idx->A)->real`; `q:(S)layout#(idx->A)->real`]
     LIMIT_IN_CLOSED_IN) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
       [MATCH_MP_TAC TR_SCHANUEL_TENSOR_PRICE_BASIC_CLOSED_IN_PREIMAGE THEN
        REWRITE_TAC[TR_SCHANUEL_TENSOR_PRICE_PRICE_CONTINUOUS_D; REAL_CLOSED_SING];
        ASM_SMT_TAC[EVENTUALLY_MONO; TR_SCHANUEL_TENSOR_PRICE_LABELS_TOPSPACE_PRICE]];
      SIMP_TAC[IN_ELIM_THM; IN_SING]];
    X_GEN_TAC `s:S->bool` THEN DISCH_TAC THEN
    MP_TAC(ISPECL
     [`u:(S->bool) net`;
      `tr_schanuel_tensor_price_price_topology (k:A ring)
         :((S)layout#(idx->A)->real)topology`;
      `(C:(S->bool)->((S)layout#(idx->A)->real)->bool) s`;
      `fu:(S->bool)->(S)layout#(idx->A)->real`; `q:(S)layout#(idx->A)->real`]
     LIMIT_IN_CLOSED_IN) THEN
    ASM_SIMP_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
    REMOVE_THEN "net" (MP_TAC o SPEC `s:S->bool`) THEN
    ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC(REWRITE_RULE[IMP_CONJ] EVENTUALLY_MONO) THEN
    X_GEN_TAC `t:S->bool` THEN BETA_TAC THEN STRIP_TAC THEN ASM_SIMP_TAC[] THEN
    USE_THEN "ff" (MP_TAC o C MP (ASSUME `FINITE (t:S->bool)`) o SPEC `t:S->bool`) THEN
    DISCH_THEN(MP_TAC o CONJUNCT1) THEN
    MATCH_MP_TAC(SET_RULE `(s:((S)layout#(idx->A)->real)->bool) SUBSET t
                           ==> x IN s ==> x IN t`) THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_SMT_TAC[FINITE_INSERT]]);;

let TR_SCHANUEL_TENSOR_PRICE_EXTENDED_D = prove
 (`!(k:A ring) (l:B ring) (sg:A->B) (p:(S)layout#(idx->A)->real) q.
        field k /\ field l /\ ring_homomorphism (k,l) sg /\
        (!x. x IN tr_schanuel_tensor_price_obj k
             ==> q (tr_schanuel_tensor_price_obj_base l sg x) = p x)
        ==> !a b. tr_schanuel_tensor_price_price_d l q a b =
                  tr_schanuel_tensor_price_price_d k p a b`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[tr_schanuel_tensor_price_price_d] THEN
  FIRST_X_ASSUM(MP_TAC o SPEC
    `tr_schanuel_tensor_price_raw_obj (k:A ring)
       (tr_schanuel_tensor_price_raw_edge k (a:S) b (ixnums 2))`) THEN
  ASM_SIMP_TAC[TR_SCHANUEL_TENSOR_PRICE_BASIC_EDGE_OBJ_IN;
    GSYM TR_SCHANUEL_TENSOR_PRICE_RAW_BASE_OBJ; TR_SCHANUEL_TENSOR_PRICE_RAW_EDGE_RAW;
    TR_SCHANUEL_TENSOR_PRICE_RAW_BASE_EDGE]);;

let TR_SCHANUEL_TENSOR_PRICE_MASK_EDGE_BASE = prove
 (`!(k:A ring) (l:B ring) (sg:A->B) (a:S) b X.
        ring_homomorphism (k,l) sg
        ==> tr_schanuel_tensor_price_obj_base l sg
              (tr_schanuel_tensor_price_raw_obj k
                 (tr_schanuel_tensor_price_raw_edge k a b X)) =
            tr_schanuel_tensor_price_raw_obj l
              (tr_schanuel_tensor_price_raw_edge l a b X)`,
  SIMP_TAC[GSYM TR_SCHANUEL_TENSOR_PRICE_RAW_BASE_OBJ;
           TR_SCHANUEL_TENSOR_PRICE_RAW_EDGE_RAW;
           TR_SCHANUEL_TENSOR_PRICE_RAW_BASE_EDGE]);;

let TR_SCHANUEL_TENSOR_PRICE_EXTEND_FIELD = prove
 (`!(k:A ring) (l:B ring) (sg:A->B) (p:(S)layout#(idx->A)->real).
        field l /\ ring_homomorphism (k,l) sg /\
        tr_schanuel_tensor_price_is_price k p
        ==> ?q. tr_schanuel_tensor_price_is_price l q /\
                !x. x IN tr_schanuel_tensor_price_obj k
                    ==> q (tr_schanuel_tensor_price_obj_base l sg x) = p x`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`l:B ring`;
    `tr_schanuel_tensor_price_price_d (k:A ring) (p:(S)layout#(idx->A)->real)`;
    `\s:S->bool. {q:(S)layout#(idx->B)->real |
                    q IN tr_schanuel_tensor_price_price (l:B ring) /\
                    !x. x IN tr_schanuel_tensor_price_obj (k:A ring) /\
                        tr_schanuel_tensor_price_obj_supp k x SUBSET s
                        ==> q (tr_schanuel_tensor_price_obj_base l (sg:A->B) x) =
                            (p:(S)layout#(idx->A)->real) x}`]
   TR_SCHANUEL_TENSOR_PRICE_GLUE) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
     [X_GEN_TAC `s:S->bool` THEN DISCH_TAC THEN
      REWRITE_TAC[GSYM(ISPEC `l:B ring` TR_SCHANUEL_TENSOR_PRICE_LABELS_TOPSPACE_PRICE)] THEN
      MATCH_MP_TAC TR_SCHANUEL_TENSOR_PRICE_BASIC_CLOSED_IN_FORALL THEN
      X_GEN_TAC `x:(S)layout#(idx->A)` THEN
      MATCH_MP_TAC TR_SCHANUEL_TENSOR_PRICE_BASIC_CLOSED_IN_IMP THEN DISCH_TAC THEN
      REWRITE_TAC[GSYM IN_SING] THEN
      MATCH_MP_TAC TR_SCHANUEL_TENSOR_PRICE_BASIC_CLOSED_IN_PREIMAGE THEN
      REWRITE_TAC[TR_SCHANUEL_TENSOR_PRICE_PRICE_CONTINUOUS_EVAL; REAL_CLOSED_SING];
      REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN MESON_TAC[SUBSET_TRANS];
      X_GEN_TAC `s:S->bool` THEN STRIP_TAC THEN
      MP_TAC(SPEC_ALL TR_SCHANUEL_TENSOR_PRICE_EXTEND_FINITE) THEN
      ASM_REWRITE_TAC[] THEN
      DISCH_THEN(X_CHOOSE_THEN `q:(S)layout#(idx->B)->real` STRIP_ASSUME_TAC) THEN
      EXISTS_TAC `q:(S)layout#(idx->B)->real` THEN
      ASM_REWRITE_TAC[IN_ELIM_THM; TR_SCHANUEL_TENSOR_PRICE_PRICE_SPEC] THEN
      REPEAT GEN_TAC THEN STRIP_TAC THEN
      ASM_SIMP_TAC[tr_schanuel_tensor_price_price_d;
        GSYM TR_SCHANUEL_TENSOR_PRICE_MASK_EDGE_BASE] THEN
      FIRST_X_ASSUM MATCH_MP_TAC THEN
      ASM_SMT_TAC[TR_SCHANUEL_TENSOR_PRICE_BASIC_EDGE_OBJ_IN;
        TR_SCHANUEL_TENSOR_PRICE_MASK_EDGE_SUPP; TR_BASIC_FINITE_IXNUMS]];
    ALL_TAC] THEN
  ASM_SMT_TAC[TR_SCHANUEL_TENSOR_PRICE_PRICE_SPEC; TR_SCHANUEL_TENSOR_PRICE_OBJ_FINITE_SUPP]);;

let TR_SCHANUEL_TENSOR_PRICE_WIRELAWS = prove
 (`!(k:A ring) (f:A->complex) (p:(S)layout#(idx->A)->real).
        ring_homomorphism (k,complex_ring) f /\
        tr_schanuel_tensor_price_is_price k p
        ==> tr_tensor_wire_geometry_wire_laws (:S)
              (tr_schanuel_tensor_price_price_d k p)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `complex_ring`; `f:A->complex`;
                 `p:(S)layout#(idx->A)->real`] TR_SCHANUEL_TENSOR_PRICE_EXTEND_FIELD) THEN
  ASM_SIMP_TAC[FIELD_COMPLEX_RING] THEN
  DISCH_THEN(X_CHOOSE_THEN `q:(S)layout#(idx->complex)->real` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL [`k:A ring`; `complex_ring`; `f:A->complex`;
                 `p:(S)layout#(idx->A)->real`; `q:(S)layout#(idx->complex)->real`]
    TR_SCHANUEL_TENSOR_PRICE_EXTENDED_D) THEN
  ASM_SMT_TAC[FUN_EQ_THM; TR_SCHANUEL_TENSOR_PRICE_PRICE_COMPLEX_LAWS;
    TR_SCHANUEL_TENSOR_PRICE_BASIC_IS_PRICE_FIELD]);;
