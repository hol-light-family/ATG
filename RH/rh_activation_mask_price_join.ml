(* ========================================================================= *)
(* Accumulating cost estimates on views. A price inequality for joining one  *)
(* view, valid above V, iterates over a finite join.                         *)
(*                                                                           *)
(* Encoding. Views are those of Tensor/rh_price_view_defs.ml and             *)
(* Tensor/rh_price_view_basic.ml, here with one carrier D: V and the u i     *)
(* have the carrier D. The join of V with the join of the u i is             *)
(* rh_view_sup V (rh_view_join D J u), with the index set J FINITE of any    *)
(* type; W above V is rh_view_le V W (with carrier D); the sum of the costs  *)
(* is sum J cost. The price f takes real values.                             *)
(*                                                                           *)
(* Overload priority: prioritize_real (stated in the preamble).              *)
(* ========================================================================= *)

type_invention_error := false;;
needs "Tensor/rh_price_view_basic.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

let RH_VIEW_PRICE_JOIN_SUP_BOT_LEMMA = prove
 (`!(V:(S)view) D.
        rh_view_carrier V = D ==> rh_view_sup V (rh_view_bot D) = V`,
  ASM_SMT_TAC[RH_VIEW_EXT; RH_VIEW_REL_SUP; RH_VIEW_REL_BOT; RH_VIEW_REL_IN]);;

let RH_VIEW_PRICE_JOIN_SUP_ASSOC_LEMMA = prove
 (`!U V W:(S)view.
        rh_view_sup U (rh_view_sup V W) = rh_view_sup (rh_view_sup U W) V`,
  REWRITE_TAC[RH_VIEW_EXT; RH_VIEW_REL_SUP] THEN MESON_TAC[]);;

let RH_VIEW_PRICE_JOIN_LE_ADD = prove
 (`!D (J:I->bool) (f:(S)view->real) (V:(S)view) (u:I->(S)view)
    (cost:I->real).
        FINITE J /\ rh_view_carrier V = D /\
        (!i. i IN J ==> rh_view_carrier (u i) = D) /\
        (!W i. rh_view_le V W /\ rh_view_carrier W = D /\ i IN J
               ==> f (rh_view_sup W (u i)) <= f W + cost i)
        ==> f (rh_view_sup V (rh_view_join D J u)) <= f V + sum J cost`,
  REPEAT GEN_TAC THEN REWRITE_TAC[IMP_CONJ] THEN DISCH_TAC THEN DISCH_TAC THEN
  UNDISCH_TAC `FINITE(J:I->bool)` THEN SPEC_TAC(`J:I->bool`,`J:I->bool`) THEN
  MATCH_MP_TAC FINITE_INDUCT_STRONG THEN CONJ_TAC THENL
   [ASM_SMT_TAC[RH_VIEW_JOIN_EQ_SUP; RH_VIEW_PRICE_JOIN_SUP_BOT_LEMMA;
                SUM_CLAUSES];
    ALL_TAC] THEN
  REPEAT GEN_TAC THEN
  REWRITE_TAC[IN_INSERT] THEN STRIP_TAC THEN DISCH_TAC THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o check (is_imp o concl)) THEN
  ASM_SIMP_TAC[RH_VIEW_JOIN_EQ_SUP; SUM_CLAUSES;
               RH_VIEW_PRICE_JOIN_SUP_ASSOC_LEMMA] THEN
  FIRST_X_ASSUM(MP_TAC o SPECL
   [`rh_view_sup V (rh_view_join D (J:I->bool) (u:I->(S)view))`; `x:I`]) THEN
  REWRITE_TAC[RH_VIEW_LE_SUP] THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[RH_VIEW_REL_SUP; RH_VIEW_REL_JOIN] THEN ASM SET_TAC[];
    ASM_REAL_ARITH_TAC]);;
