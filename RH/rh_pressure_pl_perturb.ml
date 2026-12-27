(* ========================================================================= *)
(* Tiny downward perturbations of a finite family of affine pairs, after     *)
(* which all intercepts are pairwise distinct                                *)
(* (RH_PAIR_EXISTS_B_INJECTIVE_APPROX).                                      *)
(*                                                                           *)
(* Encoding (RH/rh_pressure_pl_pair.ml): pairs are real^(2,1)finite_sum      *)
(* with intercept rh_pair_b and evaluation rh_pair_eval. The index set is a  *)
(* FINITE set s:I->bool of any type; injectivity of the intercepts is        *)
(* injectivity on s, and the bounds are for i IN s (the values of g off s    *)
(* are irrelevant).                                                          *)
(*                                                                           *)
(* Overload priority: prioritize_real (stated in the preamble).              *)
(* ========================================================================= *)

type_invention_error := false;;
needs "RH/rh_pressure_pl_basic.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

let RH_PAIR_PERTURB_AVOID_LEMMA = prove
 (`!(A:real->bool) e. FINITE A /\ &0 < e ==> ?d. &0 < d /\ d < e /\ ~(d IN A)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `~({x:real | &0 < x /\ x < e} SUBSET A)` MP_TAC THENL
   [ASM_SMT_TAC[FINITE_SUBSET; FINITE_REAL_INTERVAL];
    REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN MESON_TAC[]]);;

let RH_PAIR_EXISTS_B_INJECTIVE_APPROX = prove
 (`!(s:I->bool) (f:I->real^(2,1)finite_sum) e.
        FINITE s /\ &0 < e
        ==> ?g:I->real^(2,1)finite_sum.
               (!i j. i IN s /\ j IN s /\ rh_pair_b (g i) = rh_pair_b (g j)
                      ==> i = j) /\
               (!i P. i IN s
                      ==> rh_pair_eval (f i) P - e < rh_pair_eval (g i) P /\
                          rh_pair_eval (g i) P < rh_pair_eval (f i) P)`,
  GEN_TAC THEN GEN_TAC THEN GEN_TAC THEN REWRITE_TAC[IMP_CONJ] THEN
  DISCH_THEN(fun th -> DISCH_TAC THEN MP_TAC th) THEN
  SPEC_TAC(`s:I->bool`,`s:I->bool`) THEN
  MATCH_MP_TAC FINITE_INDUCT_STRONG THEN CONJ_TAC THENL
   [EXISTS_TAC `f:I->real^(2,1)finite_sum` THEN REWRITE_TAC[NOT_IN_EMPTY];
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`x:I`; `t:I->bool`] THEN
  DISCH_THEN(CONJUNCTS_THEN2 MP_TAC STRIP_ASSUME_TAC) THEN
  DISCH_THEN(X_CHOOSE_THEN `g:I->real^(2,1)finite_sum` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL
   [`IMAGE (\j:I. rh_pair_b((f:I->real^(2,1)finite_sum) x) -
                  rh_pair_b((g:I->real^(2,1)finite_sum) j)) t`;
    `e:real`] RH_PAIR_PERTURB_AVOID_LEMMA) THEN
  ASM_SIMP_TAC[FINITE_IMAGE; IN_IMAGE; NOT_EXISTS_THM] THEN
  DISCH_THEN(X_CHOOSE_THEN `d:real` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC
   `\i:I. if i = x
          then rh_pair_mk (rh_pair_site((f:I->real^(2,1)finite_sum) x))
                          (rh_pair_b(f x) - d)
          else (g:I->real^(2,1)finite_sum) i` THEN
  ASM_SMT_TAC[RH_PAIR_MK_PROJ; RH_PAIR_APPLY_DEF]);;
