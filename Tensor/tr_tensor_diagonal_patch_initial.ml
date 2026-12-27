(* ------------------------------------------------------------------------- *)
(* The initial polygon of a patch: vertices are placed at distinct sites of  *)
(* a polygon of 4K sites, the state space is the family of vertex states,    *)
(* strands of width 2w impose the edge matches (one per non-leg dart) and    *)
(* the leg signals (one per leg, to the terminal site of the leg); the       *)
(* kernel is the product of the vertex weights. Its value is the open        *)
(* partition function, it is small, and each site carries load at most 32w   *)
(* (TR_TENSOR_DIAGONAL_PATCH_INITIAL).                                       *)
(*                                                                           *)
(* Encoding (conventions of Tensor/tr_tensor_diagonal_patch_polygon.ml and   *)
(* Tensor/tr_tensor_diagonal_patch_local.ml):                                *)
(* - TR_TENSOR_DIAGONAL_PATCH_WEB_LINK, _WEB_LINKS: the readouts a, b have   *)
(*   values in tr_tensor_diagonal_patch_msg w on the carrier of X            *)
(*   (tr_tensor_diagonal_patch_space_el X; a hypothesis); the equivalences   *)
(*   for tr_tensor_diagonal_patch_web_ok are stated on the carrier.          *)
(*   tr_tensor_diagonal_patch_send is the identity on number pairs. In       *)
(*   TR_TENSOR_DIAGONAL_PATCH_WEB_LINKS the index set is a finite set        *)
(*   s : I->bool, the dart maps f, g : I->num#num need only be injective on  *)
(*   s, and their ports are below 4 on s.                                    *)
(* - TR_TENSOR_DIAGONAL_PATCH_FEW_HITS: injectivity on s and ports below 4   *)
(*   on s, s finite.                                                         *)
(* - TR_TENSOR_DIAGONAL_PATCH_LEG_BOUND, TR_TENSOR_DIAGONAL_PATCH_INITIAL:   *)
(*   the vertices are a finite set V, their number is CARD V; the legs are   *)
(*   functions on the numbers below s with values in                         *)
(*   tr_tensor_diagonal_dart V, injective there. The map G is valid          *)
(*   (tr_tensor_diagonal_map V G), rules are small on V.                     *)
(* - TR_TENSOR_DIAGONAL_PATCH_INITIAL: the polygon is given at state type    *)
(*   num (any polygon transports to num by                                   *)
(*   TR_TENSOR_DIAGONAL_PATCH_POLYGON_TO_NUM); its value equals the          *)
(*   partition function on the boundary inputs (the carrier                  *)
(*   tr_tensor_diagonal_patch_bdy w s).                                      *)
(* Arithmetic priority: prioritize_num.                                      *)
(* ------------------------------------------------------------------------- *)

type_invention_error := false;;
needs "Tensor/tr_tensor_diagonal_patch_polygon.ml";;
prioritize_real();;
prioritize_complex();;
prioritize_num();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* Linking two readouts by a strand.                                         *)
(* ------------------------------------------------------------------------- *)

let tr_tensor_diagonal_patch_hit = new_definition
 `tr_tensor_diagonal_patch_hit (i:num) (p:num) = if i = p then 1 else 0`;;

let TR_TENSOR_DIAGONAL_PATCH_INITIAL_PACK_MSG = prove
 (`!w m. m IN tr_tensor_diagonal_patch_msg w
         ==> tr_tensor_diagonal_patch_pack w m IN tr_tensor_diagonal_crossing_label (w + w)`,
  ASM_SMT_TAC[tr_tensor_diagonal_patch_msg; TR_TENSOR_DIAGONAL_PATCH_PACK; BIJ; INJ]);;

let TR_TENSOR_DIAGONAL_PATCH_INITIAL_PACK_INJ = prove
 (`!w m m'. m IN tr_tensor_diagonal_patch_msg w /\ m' IN tr_tensor_diagonal_patch_msg w
            ==> (tr_tensor_diagonal_patch_pack w m = tr_tensor_diagonal_patch_pack w m' <=> m = m')`,
  ASM_SMT_TAC[tr_tensor_diagonal_patch_msg; TR_TENSOR_DIAGONAL_PATCH_PACK; BIJ; INJ]);;

let TR_TENSOR_DIAGONAL_PATCH_WEB_LINK = prove
 (`!N (X:(A)tr_tensor_diagonal_patch_space) W i j w (a:A->num#num) b.
     tr_tensor_diagonal_patch_web N X W /\ i < N /\ j < N /\
     (!z. z IN tr_tensor_diagonal_patch_space_el X
          ==> a z IN tr_tensor_diagonal_patch_msg w /\ b z IN tr_tensor_diagonal_patch_msg w) /\
     tr_tensor_diagonal_patch_local X i a /\ tr_tensor_diagonal_patch_local X j b
     ==> ?V. tr_tensor_diagonal_patch_web N X V /\
             (!z. z IN tr_tensor_diagonal_patch_space_el X
                  ==> (tr_tensor_diagonal_patch_web_ok N V z <=>
                       tr_tensor_diagonal_patch_web_ok N W z /\
                       tr_tensor_diagonal_patch_send (a z) = tr_tensor_diagonal_patch_send (b z))) /\
             (!p. tr_tensor_diagonal_patch_web_cost N V (tr_tensor_diagonal_patch_inc p) =
                  tr_tensor_diagonal_patch_web_cost N W (tr_tensor_diagonal_patch_inc p) +
                  (w + w) * (tr_tensor_diagonal_patch_hit p i + tr_tensor_diagonal_patch_hit p j))`,
  REPEAT STRIP_TAC THEN
  DISJ_CASES_TAC(ARITH_RULE `i:num <= j \/ j < i`) THENL
   [MP_TAC(ISPECL [`N:num`; `X:(A)tr_tensor_diagonal_patch_space`; `W:num#num->(A)tr_tensor_diagonal_patch_strand`;
                   `(i:num,j:num)`;
                   `tr_tensor_diagonal_patch_mk_strand (w + w) (\z:A. tr_tensor_diagonal_patch_pack w ((a:A->num#num) z))
                      (\z. tr_tensor_diagonal_patch_pack w ((b:A->num#num) z))`] TR_TENSOR_DIAGONAL_PATCH_WEB_ADD);
    MP_TAC(ISPECL [`N:num`; `X:(A)tr_tensor_diagonal_patch_space`; `W:num#num->(A)tr_tensor_diagonal_patch_strand`;
                   `(j:num,i:num)`;
                   `tr_tensor_diagonal_patch_mk_strand (w + w) (\z:A. tr_tensor_diagonal_patch_pack w ((b:A->num#num) z))
                      (\z. tr_tensor_diagonal_patch_pack w ((a:A->num#num) z))`] TR_TENSOR_DIAGONAL_PATCH_WEB_ADD)] THEN
  ASM_REWRITE_TAC[tr_tensor_diagonal_patch_strand; tr_tensor_diagonal_patch_strand_ok; tr_tensor_diagonal_patch_strand_a;
    tr_tensor_diagonal_patch_strand_b; tr_tensor_diagonal_patch_strand_d; tr_tensor_diagonal_patch_edge; IN_ELIM_THM;
    PAIR_EQ; tr_tensor_diagonal_patch_send; tr_tensor_diagonal_patch_hit] THEN
  (ANTS_TAC THENL
    [REPEAT CONJ_TAC THENL
      [ASM_SMT_TAC[];
       ASM_SIMP_TAC[TR_TENSOR_DIAGONAL_PATCH_INITIAL_PACK_MSG];
       MATCH_MP_TAC TR_TENSOR_DIAGONAL_PATCH_LOCAL_POST THEN ASM_REWRITE_TAC[];
       MATCH_MP_TAC TR_TENSOR_DIAGONAL_PATCH_LOCAL_POST THEN ASM_REWRITE_TAC[]];
     ASM_SMT_TAC[TR_TENSOR_DIAGONAL_PATCH_INITIAL_PACK_INJ;
       tr_tensor_diagonal_patch_inc]]));;

let TR_TENSOR_DIAGONAL_PATCH_FEW_HITS = prove
 (`!(f:I->num#num) s p.
     FINITE s /\ (!x y. x IN s /\ y IN s /\ f x = f y ==> x = y) /\
     (!i. i IN s ==> SND (f i) < 4)
     ==> nsum s (\i. tr_tensor_diagonal_patch_hit p (FST (f i))) <= 4`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[tr_tensor_diagonal_patch_hit; GSYM NSUM_RESTRICT_SET] THEN
  ASM_SIMP_TAC[GSYM CARD_EQ_NSUM; FINITE_RESTRICT] THEN
  TRANS_TAC LE_TRANS `CARD (IMAGE (\i:I. SND ((f:I->num#num) i)) {i | i IN s /\ p = FST (f i)})` THEN CONJ_TAC THENL
   [MATCH_MP_TAC EQ_IMP_LE THEN CONV_TAC SYM_CONV THEN MATCH_MP_TAC CARD_IMAGE_INJ THEN
    ASM_SIMP_TAC[FINITE_RESTRICT; IN_ELIM_THM] THEN
    ASM_SMT_TAC[];
    TRANS_TAC LE_TRANS `CARD {j:num | j < 4}` THEN ASM_SIMP_TAC[CARD_SUBSET; FINITE_NUMSEG_LT;
      SUBSET; FORALL_IN_IMAGE; IN_ELIM_THM; CARD_NUMSEG_LT; LE_REFL]]);;

let TR_TENSOR_DIAGONAL_PATCH_INITIAL_LINKS_EQ = prove
 (`!N (X:(A)tr_tensor_diagonal_patch_space) W (f:I->num#num) (g:I->num#num) w (a:I->A->num#num) b s.
     FINITE s
     ==> tr_tensor_diagonal_patch_web N X W /\
         (!i. i IN s ==> FST (f i) < N /\ FST (g i) < N) /\
         (!i z. i IN s /\ z IN tr_tensor_diagonal_patch_space_el X
                ==> a i z IN tr_tensor_diagonal_patch_msg w /\ b i z IN tr_tensor_diagonal_patch_msg w) /\
         (!i. i IN s
              ==> tr_tensor_diagonal_patch_local X (FST (f i)) (a i) /\
                  tr_tensor_diagonal_patch_local X (FST (g i)) (b i))
         ==> ?V. tr_tensor_diagonal_patch_web N X V /\
                 (!z. z IN tr_tensor_diagonal_patch_space_el X
                      ==> (tr_tensor_diagonal_patch_web_ok N V z <=>
                           tr_tensor_diagonal_patch_web_ok N W z /\
                           !i. i IN s
                               ==> tr_tensor_diagonal_patch_send (a i z) =
                                   tr_tensor_diagonal_patch_send (b i z))) /\
                 (!p. tr_tensor_diagonal_patch_web_cost N V (tr_tensor_diagonal_patch_inc p) =
                      tr_tensor_diagonal_patch_web_cost N W (tr_tensor_diagonal_patch_inc p) +
                      (w + w) * nsum s (\i. tr_tensor_diagonal_patch_hit p (FST (f i)) +
                                            tr_tensor_diagonal_patch_hit p (FST (g i))))`,
  REPLICATE_TAC 8 GEN_TAC THEN MATCH_MP_TAC FINITE_INDUCT_STRONG THEN CONJ_TAC THENL
   [ASM_SMT_TAC[NSUM_CLAUSES];
    ALL_TAC] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o check (is_imp o concl)) THEN ANTS_TAC THENL
   [ASM_MESON_TAC[IN_INSERT]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `V:num#num->(A)tr_tensor_diagonal_patch_strand` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL [`N:num`; `X:(A)tr_tensor_diagonal_patch_space`; `V:num#num->(A)tr_tensor_diagonal_patch_strand`;
                 `FST ((f:I->num#num) x)`; `FST ((g:I->num#num) x)`; `w:num`; `(a:I->A->num#num) x`; `(b:I->A->num#num) x`]
    TR_TENSOR_DIAGONAL_PATCH_WEB_LINK) THEN
  ASM_SMT_TAC[NSUM_CLAUSES]);;

let TR_TENSOR_DIAGONAL_PATCH_WEB_LINKS = prove
 (`!N (X:(A)tr_tensor_diagonal_patch_space) W (s:I->bool) (f:I->num#num) g w
     (a:I->A->num#num) b.
     tr_tensor_diagonal_patch_web N X W /\ FINITE s /\
     (!x y. x IN s /\ y IN s /\ f x = f y ==> x = y) /\
     (!x y. x IN s /\ y IN s /\ g x = g y ==> x = y) /\
     (!i. i IN s ==> SND (f i) < 4 /\ SND (g i) < 4) /\
     (!i. i IN s ==> FST (f i) < N /\ FST (g i) < N) /\
     (!i z. i IN s /\ z IN tr_tensor_diagonal_patch_space_el X
            ==> a i z IN tr_tensor_diagonal_patch_msg w /\ b i z IN tr_tensor_diagonal_patch_msg w) /\
     (!i. i IN s
          ==> tr_tensor_diagonal_patch_local X (FST (f i)) (a i) /\
              tr_tensor_diagonal_patch_local X (FST (g i)) (b i))
     ==> ?V. tr_tensor_diagonal_patch_web N X V /\
             (!z. z IN tr_tensor_diagonal_patch_space_el X
                  ==> (tr_tensor_diagonal_patch_web_ok N V z <=>
                       tr_tensor_diagonal_patch_web_ok N W z /\
                       !i. i IN s
                           ==> tr_tensor_diagonal_patch_send (a i z) =
                               tr_tensor_diagonal_patch_send (b i z))) /\
             (!p. tr_tensor_diagonal_patch_web_cost N V (tr_tensor_diagonal_patch_inc p) <=
                  tr_tensor_diagonal_patch_web_cost N W (tr_tensor_diagonal_patch_inc p) + 16 * w)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPEC_ALL TR_TENSOR_DIAGONAL_PATCH_INITIAL_LINKS_EQ) THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC MONO_EXISTS THEN GEN_TAC THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[LE_ADD_LCANCEL] THEN GEN_TAC THEN ASM_SIMP_TAC[NSUM_ADD;
    ARITH_RULE `16 * w = (w + w) * 8`; LE_MULT_LCANCEL] THEN
  ASM_SMT_TAC[TR_TENSOR_DIAGONAL_PATCH_FEW_HITS]);;

(* ------------------------------------------------------------------------- *)
(* The initial polygon.                                                      *)
(* ------------------------------------------------------------------------- *)

let TR_TENSOR_DIAGONAL_PATCH_LEG_BOUND = prove
 (`!(V:A->bool) K s (leg:num->A#num).
     FINITE V /\ CARD V <= K /\
     (!i. i < s ==> leg i IN tr_tensor_diagonal_dart V) /\
     (!i j. i < s /\ j < s /\ leg i = leg j ==> i = j)
     ==> s <= 4 * K`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `FINITE (tr_tensor_diagonal_dart (V:A->bool)) /\ CARD (tr_tensor_diagonal_dart V) = CARD V * 4`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[tr_tensor_diagonal_dart; tr_tensor_diagonal_port] THEN
    ASM_SIMP_TAC[FINITE_CROSS; FINITE_NUMSEG_LT; CARD_CROSS; CARD_NUMSEG_LT];
    ALL_TAC] THEN
  TRANS_TAC LE_TRANS `CARD (IMAGE (leg:num->A#num) {i:num | i < s})` THEN CONJ_TAC THENL
   [ASM_SMT_TAC[CARD_NUMSEG_LT; CARD_IMAGE_INJ; FINITE_NUMSEG_LT];
    TRANS_TAC LE_TRANS `CARD (tr_tensor_diagonal_dart (V:A->bool))` THEN CONJ_TAC THENL
     [MATCH_MP_TAC CARD_SUBSET THEN ASM_REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; IN_ELIM_THM]; ASM_ARITH_TAC]]);;

let TR_TENSOR_DIAGONAL_PATCH_INITIAL_LOCAL_STATE = prove
 (`!w s (V:A->bool) pos (al:A->S->bool) v.
     tr_tensor_diagonal_patch_local (tr_tensor_diagonal_patch_joint w s (tr_tensor_diagonal_patch_space_family V pos al))
       (pos v) (\z. SND z v)`,
  REWRITE_TAC[tr_tensor_diagonal_patch_local; tr_tensor_diagonal_patch_joint; tr_tensor_diagonal_patch_space_prod;
    tr_tensor_diagonal_patch_space_family; tr_tensor_diagonal_patch_space_mix] THEN
  REPEAT STRIP_TAC THEN REWRITE_TAC[]);;

let TR_TENSOR_DIAGONAL_PATCH_INITIAL_LOCAL_TERMINAL = prove
 (`!w s (X:(A)tr_tensor_diagonal_patch_space) i.
     tr_tensor_diagonal_patch_local (tr_tensor_diagonal_patch_joint w s X) i (\z. FST z i)`,
  REWRITE_TAC[tr_tensor_diagonal_patch_local; tr_tensor_diagonal_patch_joint; tr_tensor_diagonal_patch_space_prod;
    tr_tensor_diagonal_patch_terminal; tr_tensor_diagonal_patch_space_family; tr_tensor_diagonal_patch_space_mix] THEN
  REPEAT STRIP_TAC THEN REWRITE_TAC[]);;

let TR_TENSOR_DIAGONAL_PATCH_INITIAL_SEP = prove
 (`!w s (V:A->bool) pos (r:A->(S)tr_tensor_diagonal_local_rule).
     FINITE V
     ==> tr_tensor_diagonal_patch_separable
           (tr_tensor_diagonal_patch_joint w s
              (tr_tensor_diagonal_patch_space_family V pos (\v. tr_tensor_diagonal_local_rule_state (r v))))
           (\z. iproduct V (\v. tr_tensor_diagonal_local_rule_wt (r v) (SND z v)))`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[tr_tensor_diagonal_patch_separable; tr_tensor_diagonal_patch_separable_at; tr_tensor_diagonal_patch_joint;
    tr_tensor_diagonal_patch_space_prod; tr_tensor_diagonal_patch_space_family; tr_tensor_diagonal_patch_space_mix] THEN
  ASM_SMT_TAC[IPRODUCT_MUL; IPRODUCT_EQ]);;

let TR_TENSOR_DIAGONAL_PATCH_INITIAL_TO_NUM = prove
 (`!N w s (Q0:(B)tr_tensor_diagonal_patch_polygon) C (F0:(num->num#num)->int).
     tr_tensor_diagonal_patch_polygon N w s Q0 /\ tr_tensor_diagonal_patch_polygon_small N w s Q0 C /\
     (!x. x IN tr_tensor_diagonal_patch_bdy w s ==> tr_tensor_diagonal_patch_polygon_eval N Q0 x = F0 x)
     ==> ?Q:(num)tr_tensor_diagonal_patch_polygon.
           tr_tensor_diagonal_patch_polygon N w s Q /\ tr_tensor_diagonal_patch_polygon_small N w s Q C /\
           (!x. x IN tr_tensor_diagonal_patch_bdy w s ==> tr_tensor_diagonal_patch_polygon_eval N Q x = F0 x)`,
  ASM_SMT_TAC[TR_TENSOR_DIAGONAL_PATCH_POLYGON_TO_NUM]);;

let TR_TENSOR_DIAGONAL_PATCH_INITIAL_SWAP_MSG = prove
 (`!w m. tr_tensor_diagonal_swap m IN tr_tensor_diagonal_patch_msg w <=> m IN tr_tensor_diagonal_patch_msg w`,
  ASM_SMT_TAC[tr_tensor_diagonal_patch_msg; IN_CROSS_FST_SND; tr_tensor_diagonal_swap]);;

let TR_TENSOR_DIAGONAL_PATCH_INITIAL = prove
 (`!K w s (V:A->bool) G (r:A->(S)tr_tensor_diagonal_local_rule) (leg:num->A#num).
     FINITE V /\ CARD V <= K /\ tr_tensor_diagonal_map V G /\
     (!v. v IN V ==> tr_tensor_diagonal_local_rule_small (r v) w) /\
     (!i. i < s ==> leg i IN tr_tensor_diagonal_dart V) /\
     (!i j. i < s /\ j < s /\ leg i = leg j ==> i = j)
     ==> ?P:(num)tr_tensor_diagonal_patch_polygon.
           tr_tensor_diagonal_patch_polygon (4 * K) w s P /\
           tr_tensor_diagonal_patch_polygon_small (4 * K) w s P K /\
           !x. x IN tr_tensor_diagonal_patch_bdy w s
               ==> tr_tensor_diagonal_patch_polygon_eval (4 * K) P x =
                   tr_tensor_diagonal_map_partition V G r {i:num | i < s} leg
                     (tr_tensor_diagonal_patch_encode x)`,
  (REPEAT STRIP_TAC THEN
  MP_TAC(SPEC_ALL TR_TENSOR_DIAGONAL_PATCH_LEG_BOUND) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  FIRST_ASSUM(X_CHOOSE_THEN `pos:A->num` STRIP_ASSUME_TAC o MATCH_MP
              HJ_FINITE_INDEX) THEN
  ABBREV_TAC `Om = tr_tensor_diagonal_patch_space_family (V:A->bool) pos (\v. tr_tensor_diagonal_local_rule_state ((r:A->(S)tr_tensor_diagonal_local_rule) v))` THEN
  ABBREV_TAC `mg = \(d:A#num) (z:(num->num#num)#(A->S)).
                     tr_tensor_diagonal_local_rule_msg ((r:A->(S)tr_tensor_diagonal_local_rule) (FST d)) (SND z (FST d)) (SND d)`) THEN
  (SUBGOAL_THEN `!(x:num->num#num) (y:A->S). (x,y) IN tr_tensor_diagonal_patch_space_el (tr_tensor_diagonal_patch_joint w s Om) <=>
                  x IN tr_tensor_diagonal_patch_bdy w s /\ y IN cartesian_product V (\v. tr_tensor_diagonal_local_rule_state (r v))`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[tr_tensor_diagonal_patch_joint; tr_tensor_diagonal_patch_space_prod;
     tr_tensor_diagonal_patch_space_el;
     tr_tensor_diagonal_patch_space_family; IN_CROSS; TR_TENSOR_DIAGONAL_PATCH_TERMINAL];
    ALL_TAC] THEN
  SUBGOAL_THEN `!d z. d IN tr_tensor_diagonal_dart (V:A->bool) /\ z IN tr_tensor_diagonal_patch_space_el (tr_tensor_diagonal_patch_joint w s Om)
                      ==> (mg:A#num->(num->num#num)#(A->S)->num#num) d z IN tr_tensor_diagonal_patch_msg w`
  ASSUME_TAC THENL
   [REWRITE_TAC[FORALL_PAIR_THM] THEN MAP_EVERY X_GEN_TAC [`v:A`; `p:num`; `x:num->num#num`; `y:A->S`] THEN
    ASM_REWRITE_TAC[tr_tensor_diagonal_dart; IN_CROSS; tr_tensor_diagonal_port; IN_ELIM_THM] THEN STRIP_TAC THEN
    EXPAND_TAC "mg" THEN
    REWRITE_TAC[tr_tensor_diagonal_patch_msg; IN_CROSS_FST_SND;
                tr_tensor_diagonal_crossing_label; IN_ELIM_THM] THEN
    ASM_SMT_TAC[IN_CARTESIAN_PRODUCT; tr_tensor_diagonal_local_rule_small];
    ALL_TAC] THEN
  SUBGOAL_THEN `!d:A#num. tr_tensor_diagonal_patch_local (tr_tensor_diagonal_patch_joint w s Om) (pos (FST d))
                            ((mg:A#num->(num->num#num)#(A->S)->num#num) d)`
  ASSUME_TAC THENL
   [GEN_TAC THEN EXPAND_TAC "mg" THEN EXPAND_TAC "Om" THEN
    MP_TAC(ISPEC `\st:S. tr_tensor_diagonal_local_rule_msg ((r:A->(S)tr_tensor_diagonal_local_rule) (FST (d:A#num))) st (SND d)`
      (MATCH_MP TR_TENSOR_DIAGONAL_PATCH_LOCAL_POST
        (ISPECL [`w:num`; `s:num`; `V:A->bool`; `pos:A->num`; `\v:A. tr_tensor_diagonal_local_rule_state ((r:A->(S)tr_tensor_diagonal_local_rule) v)`;
                 `FST (d:A#num)`] TR_TENSOR_DIAGONAL_PATCH_INITIAL_LOCAL_STATE))) THEN
    REWRITE_TAC[];
    ALL_TAC]) THEN
  (MP_TAC(ISPECL [`4 * K`; `tr_tensor_diagonal_patch_joint w s (Om:(A->S)tr_tensor_diagonal_patch_space)`]
    TR_TENSOR_DIAGONAL_PATCH_WEB_ZERO) THEN
  DISCH_THEN(X_CHOOSE_THEN `W0:num#num->((num->num#num)#(A->S))tr_tensor_diagonal_patch_strand` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL [`4 * K`; `tr_tensor_diagonal_patch_joint w s (Om:(A->S)tr_tensor_diagonal_patch_space)`;
    `W0:num#num->((num->num#num)#(A->S))tr_tensor_diagonal_patch_strand`;
    `{d:A#num | d IN tr_tensor_diagonal_dart V /\ ~(?i. i IN {i:num | i < s} /\ (leg:num->A#num) i = d)}`;
    `\d:A#num. (pos:A->num) (FST ((G:A#num->A#num) d)),SND (G d)`;
    `\d:A#num. (pos:A->num) (FST d),SND d`; `w:num`;
    `\d:A#num. (mg:A#num->(num->num#num)#(A->S)->num#num) ((G:A#num->A#num) d)`;
    `\(d:A#num) z. tr_tensor_diagonal_swap ((mg:A#num->(num->num#num)#(A->S)->num#num) d z)`]
    TR_TENSOR_DIAGONAL_PATCH_WEB_LINKS) THEN
  ANTS_TAC) THENL
  [(ASM_REWRITE_TAC[IN_ELIM_THM] THEN
    RULE_ASSUM_TAC(REWRITE_RULE[tr_tensor_diagonal_map]) THEN
    SUBGOAL_THEN `FINITE (tr_tensor_diagonal_dart (V:A->bool))` ASSUME_TAC THENL
     [ASM_SMT_TAC[tr_tensor_diagonal_dart; tr_tensor_diagonal_port; FINITE_CROSS; FINITE_NUMSEG_LT];
      ALL_TAC] THEN
    REPEAT CONJ_TAC) THENL
    [(ASM_SIMP_TAC[FINITE_RESTRICT]);
     (ASM_SMT_TAC[TR_TENSOR_DIAGONAL_MAP_IN_DART]);
     (ASM_SMT_TAC[TR_TENSOR_DIAGONAL_MAP_IN_DART]);
     (ASM_SMT_TAC[TR_TENSOR_DIAGONAL_MAP_IN_DART]);
     (ASM_SMT_TAC[TR_TENSOR_DIAGONAL_MAP_IN_DART]);
     (ASM_SMT_TAC[TR_TENSOR_DIAGONAL_PATCH_INITIAL_SWAP_MSG]);
     (X_GEN_TAC `d:A#num` THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o ISPEC `tr_tensor_diagonal_swap:num#num->num#num` o MATCH_MP TR_TENSOR_DIAGONAL_PATCH_LOCAL_POST o
    SPEC `d:A#num`) THEN
  REWRITE_TAC[])];
   (DISCH_THEN(X_CHOOSE_THEN `W1:num#num->((num->num#num)#(A->S))tr_tensor_diagonal_patch_strand` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL [`4 * K`; `tr_tensor_diagonal_patch_joint w s (Om:(A->S)tr_tensor_diagonal_patch_space)`;
    `W1:num#num->((num->num#num)#(A->S))tr_tensor_diagonal_patch_strand`;
    `{i:num | i < s}`;
    `\i:num. (pos:A->num) (FST ((leg:num->A#num) i)),SND (leg i)`;
    `\i:num. i,0`; `w:num`;
    `\i:num. (mg:A#num->(num->num#num)#(A->S)->num#num) ((leg:num->A#num) i)`;
    `\(i:num) (z:(num->num#num)#(A->S)). FST z i`]
    TR_TENSOR_DIAGONAL_PATCH_WEB_LINKS) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[IN_ELIM_THM; FINITE_NUMSEG_LT] THEN REPEAT CONJ_TAC THENL
     [ASM_SMT_TAC[TR_TENSOR_DIAGONAL_MAP_IN_DART];
      SIMP_TAC[PAIR_EQ];
      ASM_SMT_TAC[TR_TENSOR_DIAGONAL_MAP_IN_DART];
      ASM_SMT_TAC[TR_TENSOR_DIAGONAL_MAP_IN_DART];
      REPEAT GEN_TAC THEN STRIP_TAC THEN CONJ_TAC THENL
       [ASM_SMT_TAC[];
        UNDISCH_TAC `z IN tr_tensor_diagonal_patch_space_el (tr_tensor_diagonal_patch_joint w s (Om:(A->S)tr_tensor_diagonal_patch_space))` THEN
        SUBST1_TAC(ISPEC `z:(num->num#num)#(A->S)` (GSYM PAIR)) THEN ASM_REWRITE_TAC[] THEN
        REWRITE_TAC[tr_tensor_diagonal_patch_bdy; IN_CARTESIAN_PRODUCT; IN_ELIM_THM] THEN ASM_SIMP_TAC[]];
      X_GEN_TAC `i:num` THEN DISCH_TAC THEN ASM_REWRITE_TAC[TR_TENSOR_DIAGONAL_PATCH_INITIAL_LOCAL_TERMINAL]];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `W:num#num->((num->num#num)#(A->S))tr_tensor_diagonal_patch_strand` STRIP_ASSUME_TAC)) THEN
   (MATCH_MP_TAC(INST_TYPE [`:A->S`,`:B`] TR_TENSOR_DIAGONAL_PATCH_INITIAL_TO_NUM) THEN
  EXISTS_TAC `tr_tensor_diagonal_patch_mk_polygon (Om:(A->S)tr_tensor_diagonal_patch_space)
     (W:num#num->((num->num#num)#(A->S))tr_tensor_diagonal_patch_strand)
     (\z. iproduct V (\v. tr_tensor_diagonal_local_rule_wt ((r:A->(S)tr_tensor_diagonal_local_rule) v) (SND z v)))` THEN
  REWRITE_TAC[tr_tensor_diagonal_patch_polygon; tr_tensor_diagonal_patch_polygon_small;
    tr_tensor_diagonal_patch_polygon_eval; tr_tensor_diagonal_patch_polygon_omega; tr_tensor_diagonal_patch_polygon_web;
    tr_tensor_diagonal_patch_polygon_g] THEN
  SUBGOAL_THEN `tr_tensor_diagonal_patch_space_el (Om:(A->S)tr_tensor_diagonal_patch_space) =
                tr_tensor_diagonal_local_rule_states V (r:A->(S)tr_tensor_diagonal_local_rule)` ASSUME_TAC THENL
   [EXPAND_TAC "Om" THEN REWRITE_TAC[tr_tensor_diagonal_patch_space_family; tr_tensor_diagonal_patch_space_el;
      tr_tensor_diagonal_local_rule_states];
    ALL_TAC] THEN
  REPEAT CONJ_TAC) THENL
    [(EXPAND_TAC "Om" THEN MATCH_MP_TAC TR_TENSOR_DIAGONAL_PATCH_SPACE_FAMILY THEN
  ASM_SMT_TAC[tr_tensor_diagonal_local_rule_small]);
     (ASM_REWRITE_TAC[]);
     (EXPAND_TAC "Om" THEN MATCH_MP_TAC TR_TENSOR_DIAGONAL_PATCH_INITIAL_SEP THEN ASM_REWRITE_TAC[]);
     (ASM_REWRITE_TAC[] THEN
  MP_TAC(SPEC_ALL TR_TENSOR_DIAGONAL_LOCAL_RULE_CARD_STATES) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN TRANS_TAC LE_TRANS `2 EXP (w * CARD (V:A->bool))` THEN
  ASM_REWRITE_TAC[LE_EXP] THEN CONV_TAC NUM_REDUCE_CONV THEN
  SUBGOAL_THEN `w * CARD (V:A->bool) <= w * K` MP_TAC THENL [ASM_REWRITE_TAC[LE_MULT_LCANCEL]; ARITH_TAC]);
     (REWRITE_TAC[FORALL_PAIR_THM] THEN MAP_EVERY X_GEN_TAC [`x:num->num#num`; `y:A->S`] THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN TRANS_TAC INT_LE_TRANS `&1:int` THEN CONJ_TAC THENL
   [MATCH_MP_TAC TR_TENSOR_DIAGONAL_LOCAL_RULE_ABS_PROD_WT THEN EXISTS_TAC `w:num` THEN
    ASM_SMT_TAC[IN_CARTESIAN_PRODUCT];
    MATCH_MP_TAC INT_POW_LE_1 THEN INT_ARITH_TAC]);
     (X_GEN_TAC `i:num` THEN
  TRANS_TAC LE_TRANS `tr_tensor_diagonal_patch_web_cost (4 * K) (W1:num#num->((num->num#num)#(A->S))tr_tensor_diagonal_patch_strand) (tr_tensor_diagonal_patch_inc i) + 16 * w` THEN
  ASM_REWRITE_TAC[] THEN
  TRANS_TAC LE_TRANS `(tr_tensor_diagonal_patch_web_cost (4 * K) (W0:num#num->((num->num#num)#(A->S))tr_tensor_diagonal_patch_strand) (tr_tensor_diagonal_patch_inc i) + 16 * w) + 16 * w` THEN
  ASM_REWRITE_TAC[LE_ADD_RCANCEL] THEN ARITH_TAC);
     (X_GEN_TAC `x:num->num#num` THEN DISCH_TAC THEN
  ASM_REWRITE_TAC[tr_tensor_diagonal_map_partition] THEN
  MATCH_MP_TAC ISUM_EQ THEN X_GEN_TAC `y:A->S` THEN DISCH_TAC THEN REWRITE_TAC[] THEN
  SUBGOAL_THEN `(x:num->num#num,y:A->S) IN tr_tensor_diagonal_patch_space_el (tr_tensor_diagonal_patch_joint w s Om)`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[tr_tensor_diagonal_local_rule_states]; ALL_TAC] THEN
  UNDISCH_THEN
   `!u v:A. u IN V /\ v IN V /\ (pos:A->num) u = pos v ==> u = v`
   (K ALL_TAC) THEN
  UNDISCH_THEN
   `!i j. i < s /\ j < s /\ (leg:num->A#num) i = leg j ==> i = j`
   (K ALL_TAC) THEN
  ASM_SIMP_TAC[] THEN AP_THM_TAC THEN AP_THM_TAC THEN AP_TERM_TAC THEN
  EXPAND_TAC "mg" THEN
  REWRITE_TAC[tr_tensor_diagonal_map_matched; tr_tensor_diagonal_patch_send; tr_tensor_diagonal_patch_encode;
    tr_tensor_diagonal_local_rule_messages; IN_ELIM_THM])]]);;
