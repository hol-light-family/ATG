(* ========================================================================= *)
(* The patched obstruction. T has price h and two cheaper tensors F (for     *)
(* the finite places) and A (for the infinite places) save g, the            *)
(* differences T - F and T - A obeying the rates a at the places             *)
(* (abc_height_price_patched). Amplifying in a power by the cut, then        *)
(* rescaling to an integral tensor with slack at infinity, contradicts the   *)
(* purely archimedean obstruction rh_price_height_arch_only when the gap is  *)
(* large and the blended rates have negative mean                            *)
(* (ABC_HEIGHT_PRICE_PATCHED_OBSTRUCTION). No assumption on the archimedean  *)
(* growth of F.                                                              *)
(*                                                                           *)
(*   abc_height_price_patched k H L TT h g a FF AA                           *)
(*                                       the patched tensors                 *)
(*   ABC_HEIGHT_PRICE_PATCHED_OBSTRUCTION  the patched obstruction           *)
(*                                                                           *)
(* Encoding (conventions of ABC/abc_height_price_offers.ml).                 *)
(* - abc_height_price_patched is a predicate whose conjuncts are the typing  *)
(*   of FF and AA (values in ring_carrier k on the format of L), then the    *)
(*   price of T (H L TT = SOME h), the prices of F and A                     *)
(*   (rh_bot_le ... (SOME(h - g))), the bound abc_height_price_bound of      *)
(*   T - F at every INR P with P IN tr_arith_fin_place k, with the rate      *)
(*   a (INR P), and the bound of T - A at every INL w with                   *)
(*   w IN infinite_places k, with the rate a (INL w). The format of the      *)
(*   bound is tr_tensor_layout_fmt L. The tensors T, F and A are the         *)
(*   variables TT, FF and AA (T and F are HOL constants).                    *)
(* - ABC_HEIGHT_PRICE_PATCHED_OBSTRUCTION: the purely archimedean            *)
(*   obstruction is rh_price_height_arch_only k H; theta in the open         *)
(*   interval from 0 to 1 is &0 < theta /\ theta < &1;                       *)
(*   the places are the v IN tr_arith_place k;                               *)
(*   that f has the mean mu is tr_arith_gauge_has_mean k f mu; the           *)
(*   conclusion is F. The typing of TT (values in ring_carrier k on the      *)
(*   format) is a hypothesis.                                                *)
(* - The two steps of the proof are the internal lemmas                      *)
(*   ABC_HEIGHT_PRICE_PATCHED_AMPLIFY and ABC_HEIGHT_PRICE_PATCHED_ENDGAME.  *)
(*   The endgame is RH_PRICE_HEIGHT_OBSTRUCTION_ENDGAME of                   *)
(*   Tensor/rh_price_height_obstruction.ml for the pair T - A, F - A (the    *)
(*   cost of the rescaling is rh_price_height_obstruction_cost k of that     *)
(*   file), hence its needs line.                                            *)
(* Arithmetic priority: real.                                                *)
(* ========================================================================= *)

type_invention_error := false;;
needs "ABC/abc_height_price_offers.ml";;
needs "Tensor/rh_price_height_arch_only.ml";;
needs "Tensor/rh_price_height_arithmetic.ml";;
needs "Tensor/rh_price_sum.ml";;
needs "Tensor/rh_price_height_obstruction.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* Patched tensors.                                                          *)
(* ------------------------------------------------------------------------- *)

let abc_height_price_patched = new_definition
 `abc_height_price_patched (k:A ring)
      (H:plane_price) (L:(real^2)layout)
      (TT:idx->A) (h:real) (g:real) (a:(A->real)+(A->bool)->real)
      (FF:idx->A) (AA:idx->A) <=>
    (!x. x IN tr_tensor_layout_fmt L ==> FF x IN ring_carrier k) /\
    (!x. x IN tr_tensor_layout_fmt L ==> AA x IN ring_carrier k) /\
    H L TT = SOME h /\
    rh_bot_le (H L FF) (SOME(h - g)) /\
    rh_bot_le (H L AA) (SOME(h - g)) /\
    (!P. P IN tr_arith_fin_place k
         ==> abc_height_price_bound k (INR P) (tr_tensor_layout_fmt L)
               (\x. ring_sub k (TT x) (FF x)) (a (INR P))) /\
    (!w. w IN infinite_places k
         ==> abc_height_price_bound k (INL w) (tr_tensor_layout_fmt L)
               (\x. ring_sub k (TT x) (AA x)) (a (INL w)))`;;

(* ------------------------------------------------------------------------- *)
(* The patched obstruction.                                                  *)
(* ------------------------------------------------------------------------- *)

(* ------------------------------------------------------------------------- *)
(* Internal steps: amplification and endgame.                                *)
(* ------------------------------------------------------------------------- *)

let ABC_HEIGHT_PRICE_PATCHED_AMPLIFY = prove
 (`!(k:A ring) (H:plane_price) s L TT h g a b
    FF AA theta n.
        number_field k /\ rh_cold_price k H /\
        abc_height_price_patched k H L TT h g a FF AA /\
        FINITE s /\ ~(s = {}) /\ tr_tensor_layout_supp L SUBSET s /\
        (!x. x IN tr_tensor_layout_fmt L ==> TT x IN ring_carrier k) /\
        &0 < theta /\ theta < &1 /\
        &2 * rh_price_height_toll s + &1 <= theta * g /\
        (!v. v IN tr_arith_place k
             ==> abc_height_price_bound k v (tr_tensor_layout_fmt L) TT (b v)) /\
        (!v. v IN tr_arith_place k ==> a v <= b v)
        ==> abc_height_price_patched k H (tr_tensor_layout_pow L n)
              (tr_tensor_tpow k TT n) (&n * h) (&n)
              (\v. &n * abc_height_price_blend v theta (a v) (b v))
              (abc_height_price_cut k TT FF n theta)
              (abc_height_price_cut k TT AA n theta)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[abc_height_price_patched] THEN STRIP_TAC THEN
  REWRITE_TAC[TR_TENSOR_LAYOUT_REL_POW] THEN
  SUBGOAL_THEN `FINITE(tr_tensor_layout_fmt (L:(real^2)layout))` ASSUME_TAC
  THENL [REWRITE_TAC[TR_TENSOR_LAYOUT_FINITE]; ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [REWRITE_TAC[abc_height_price_cut;
                RH_PRICE_HEIGHT_OBSTRUCTION_LOW_HIGH_CARRIER];
    REWRITE_TAC[abc_height_price_cut;
                RH_PRICE_HEIGHT_OBSTRUCTION_LOW_HIGH_CARRIER];
    MATCH_MP_TAC ABC_HEIGHT_PRICE_FEE_POW THEN ASM_REWRITE_TAC[];
    ASM_SIMP_TAC[ABC_HEIGHT_PRICE_CUT_FEE; RH_BOT_LE_REFL];
    ASM_SIMP_TAC[ABC_HEIGHT_PRICE_CUT_FEE; RH_BOT_LE_REFL];
    X_GEN_TAC `P:A->bool` THEN DISCH_TAC THEN
    MATCH_MP_TAC ABC_HEIGHT_PRICE_CUT_BOUND THEN
    ASM_SMT_TAC[ABC_HEIGHT_PRICE_PLACE_LEMMA];
    X_GEN_TAC `w:A->real` THEN DISCH_TAC THEN
    MATCH_MP_TAC ABC_HEIGHT_PRICE_CUT_BOUND THEN
    ASM_SMT_TAC[ABC_HEIGHT_PRICE_PLACE_LEMMA]]);;

let ABC_HEIGHT_PRICE_PATCHED_ENDGAME = prove
 (`!(k:A ring) (H:plane_price) s L TT h g a FF AA
    theta D mu.
        number_field k /\ rh_cold_price k H /\ rh_price_height_arch_only k H /\
        abc_height_price_patched k H L TT h g a FF AA /\
        FINITE s /\ ~(s = {}) /\ tr_tensor_layout_supp L SUBSET s /\
        (!x. x IN tr_tensor_layout_fmt L ==> TT x IN ring_carrier k) /\
        &0 < theta /\ theta < &1 /\
        &2 * rh_price_height_toll s + &1 <=
        theta * (g - &2 * rh_price_height_toll s) /\
        &0 <= D /\
        (!w. w IN infinite_places k
             ==> abc_height_price_bound k (INL w) (tr_tensor_layout_fmt L)
                   (\x. ring_sub k (TT x) (FF x)) (a (INL w) + D)) /\
        tr_arith_gauge_has_mean k a mu /\
        mu + (theta * D + &3) < --(rh_price_height_obstruction_cost k)
        ==> F`,
  REPEAT GEN_TAC THEN REWRITE_TAC[abc_height_price_patched] THEN STRIP_TAC THEN
  SUBGOAL_THEN `&0 <= rh_price_height_toll s` ASSUME_TAC THENL
   [ASM_SMT_TAC[RH_PRICE_HEIGHT_OBSTRUCTION_TOLL_NONNEG]; ALL_TAC] THEN
  SUBGOAL_THEN `&0 < g - &2 * rh_price_height_toll s` ASSUME_TAC THENL
   [MATCH_MP_TAC(REAL_ARITH `~(x <= &0) ==> &0 < x`) THEN DISCH_TAC THEN
    SUBGOAL_THEN `theta * (g - &2 * rh_price_height_toll s) <= &0` MP_TAC THENL
     [MATCH_MP_TAC(REAL_ARITH `&0 <= theta * --x ==> theta * x <= &0`) THEN
      MATCH_MP_TAC REAL_LE_MUL THEN ASM_REAL_ARITH_TAC;
      ASM_REAL_ARITH_TAC];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `H:plane_price`;
                 `s:real^2->bool`; `L:(real^2)layout`; `FF:idx->A`;
                 `AA:idx->A`; `h - g:real`] ABC_HEIGHT_PRICE_FEE_SUB) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `H:plane_price`;
                 `s:real^2->bool`; `L:(real^2)layout`; `TT:idx->A`;
                 `AA:idx->A`; `h:real`; `g:real`]
         ABC_HEIGHT_PRICE_FEE_LOWER) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[] THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `h':real` STRIP_ASSUME_TAC o MATCH_MP (prove
   (`!c q. rh_bot_le (SOME c) q ==> ?h'. q = SOME h' /\ c <= h'`,
    REWRITE_TAC[FORALL_OPTION_THM; RH_BOT_LE] THEN MESON_TAC[]))) THEN
  MATCH_MP_TAC(ISPECL [`k:A ring`; `H:plane_price`;
    `L:(real^2)layout`; `\x. ring_sub k ((TT:idx->A) x) (AA x)`;
    `\x. ring_sub k ((FF:idx->A) x) (AA x)`;
    `a:(A->real)+(A->bool)->real`; `h':real`;
    `g - &2 * rh_price_height_toll s`; `s:real^2->bool`; `theta:real`;
    `D + &1`; `mu:real`] RH_PRICE_HEIGHT_OBSTRUCTION_ENDGAME) THEN
  ASM_REWRITE_TAC[rh_price_height_obstruction_pair;
    GSYM(ISPEC `k:A ring` (CONJUNCT1 abc_height_price_bound))] THEN
  REPEAT CONJ_TAC THENL
   [ASM_SIMP_TAC[RING_SUB];
    ASM_SMT_TAC[RH_BOT_LE_TRANS; RH_BOT_LE];
    REPEAT STRIP_TAC THEN FIRST_X_ASSUM(MP_TAC o SPEC `P:A->bool`) THEN
    ASM_REWRITE_TAC[abc_height_price_bound] THEN
    DISCH_THEN(MP_TAC o SPEC `x:idx`) THEN
    ASM_SIMP_TAC[RING_RULE
     `ring_sub r (ring_sub r x z) (ring_sub r y z) = ring_sub r x y:A`];
    ASM_REAL_ARITH_TAC;
    X_GEN_TAC `w:A->real` THEN DISCH_TAC THEN
    MP_TAC(ISPECL
     [`k:A ring`; `INL w:(A->real)+(A->bool)`;
      `tr_tensor_layout_fmt (L:(real^2)layout)`;
      `\x. ring_sub k ((TT:idx->A) x) (AA x)`;
      `\x. ring_neg k (ring_sub k ((TT:idx->A) x) (FF x))`;
      `(a:(A->real)+(A->bool)->real) (INL w) + D`]
     ABC_HEIGHT_PRICE_BOUND_ADD) THEN
    ASM_SIMP_TAC[ABC_HEIGHT_PRICE_PLACE_LEMMA; TR_TENSOR_LAYOUT_FINITE;
      RING_SUB; RING_NEG; ABC_HEIGHT_PRICE_BOUND_NEG;
      ABC_HEIGHT_PRICE_GA_INF; REAL_ADD_ASSOC] THEN
    ANTS_TAC THENL
     [ASM_SMT_TAC[ABC_HEIGHT_PRICE_BOUND_MONO];
      MATCH_MP_TAC EQ_IMP THEN MATCH_MP_TAC ABC_HEIGHT_PRICE_BOUND_CONGR THEN
      ASM_SIMP_TAC[RING_RULE
       `ring_add r (ring_sub r t a) (ring_neg r (ring_sub r t f)) =
        ring_sub r f a:A`]];
    MP_TAC ABC_HEIGHT_PRICE_LOG2_LEMMA THEN ASM_REAL_ARITH_TAC]);;

let ABC_HEIGHT_PRICE_PATCHED_OBSTRUCTION = prove
 (`!(k:A ring) (H:plane_price) s L TT h g a b
    FF AA theta mu.
        number_field k /\ rh_cold_price k H /\
        rh_price_height_arch_only k H /\
        abc_height_price_patched k H L TT h g a FF AA /\
        FINITE s /\ ~(s = {}) /\ tr_tensor_layout_supp L SUBSET s /\
        (!x. x IN tr_tensor_layout_fmt L ==> TT x IN ring_carrier k) /\
        &0 < theta /\ theta < &1 /\
        &2 * rh_price_height_toll s + &1 <= theta * g /\
        (!v. v IN tr_arith_place k
             ==> abc_height_price_bound k v (tr_tensor_layout_fmt L) TT (b v)) /\
        (!v. v IN tr_arith_place k ==> a v <= b v) /\
        tr_arith_gauge_has_mean k
          (\v. abc_height_price_blend v theta (a v) (b v)) mu /\
        mu < &0
        ==> F`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `tr_tensor_layout_fmt (L:(real^2)layout)`;
                 `\x. ring_sub k ((TT:idx->A) x) (FF x)`;
                 `\w. (a:(A->real)+(A->bool)->real) (INL w)`]
         ABC_HEIGHT_PRICE_BOUND_INF) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_THEN `D:real` STRIP_ASSUME_TAC) THEN
  MP_TAC(SPECL [`mu:real`; `D:real`] RH_PRICE_HEIGHT_OBSTRUCTION_SMALL) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_THEN `t:real` STRIP_ASSUME_TAC) THEN
  MP_TAC(SPECL [`--(mu + t * D)`;
                `rh_price_height_obstruction_cost (k:A ring) + &3`]
         RH_PRICE_HEIGHT_OBSTRUCTION_LARGE) THEN
  ANTS_TAC THENL [ASM_REAL_ARITH_TAC; DISCH_THEN(X_CHOOSE_TAC `N1:num`)] THEN
  MP_TAC(SPECL [`t:real`;
                `&2 * rh_price_height_toll s + &1 +
                 t * (&2 * rh_price_height_toll s)`]
         RH_PRICE_HEIGHT_OBSTRUCTION_LARGE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_TAC `N2:num`) THEN
  SUBGOAL_THEN `?n:num. N1 <= n /\ N2 <= n`
   (X_CHOOSE_THEN `n:num` STRIP_ASSUME_TAC) THENL
   [EXISTS_TAC `N1 + N2:num` THEN ARITH_TAC; ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `n:num`) THEN ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `n:num`) THEN ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(SPEC_ALL ABC_HEIGHT_PRICE_PATCHED_AMPLIFY) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SPECL [`s:real^2->bool`; `t:real`; `&n * D`; `&n * mu`] o
    MATCH_MP (ONCE_REWRITE_RULE[TAUT
     `a /\ b /\ c /\ d /\ e ==> f <=> d ==> a /\ b /\ c /\ e ==> f`]
     ABC_HEIGHT_PRICE_PATCHED_ENDGAME)) THEN
  ASM_SIMP_TAC[RH_PRICE_HEIGHT_OBSTRUCTION_TPOW_CARRIER] THEN
  REPEAT CONJ_TAC THENL
   [ASM_SMT_TAC[TR_TENSOR_LAYOUT_SUPP_POW];
    ASM_REAL_ARITH_TAC;
    MATCH_MP_TAC REAL_LE_MUL THEN ASM_REWRITE_TAC[REAL_POS];
    X_GEN_TAC `w:A->real` THEN DISCH_TAC THEN
    REWRITE_TAC[TR_TENSOR_LAYOUT_REL_POW] THEN
    MATCH_MP_TAC ABC_HEIGHT_PRICE_BOUND_MONO THEN
    EXISTS_TAC `&n * abc_height_price_blend (INL w) theta
                  ((a:(A->real)+(A->bool)->real) (INL w) + D)
                  ((b:(A->real)+(A->bool)->real) (INL w) + D)` THEN
    CONJ_TAC THENL
     [ALL_TAC;
      REWRITE_TAC[abc_height_price_blend; ABC_HEIGHT_PRICE_GA_INF] THEN
      REAL_ARITH_TAC] THEN
    MATCH_MP_TAC ABC_HEIGHT_PRICE_CUT_BOUND THEN
    ASM_SMT_TAC[abc_height_price_patched; ABC_HEIGHT_PRICE_PLACE_LEMMA;
      TR_TENSOR_LAYOUT_FINITE; ABC_HEIGHT_PRICE_BOUND_MONO];
    ASM_SIMP_TAC[TR_ARITH_GAUGE_HAS_MEAN_CONST_MUL];
    ASM_REAL_ARITH_TAC]);;
