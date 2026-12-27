(* ========================================================================= *)
(* Continuity of the price of moving sites: summing the relocation costs of  *)
(* the individual sites (one wire each) bounds the change of price, even     *)
(* when sites collide.                                                       *)
(*                                                                           *)
(* Encoding (the plane, real^2).                                             *)
(*   - The sites are x y:I->real^2 on a finite index set k:I->bool.          *)
(*   - OAI_LINEAR_ALGEBRA_SPECTRAL_BOOKS_CONTINUOUS_ON_PRICE_IMAGE: the      *)
(*     parameter space is the real line, the only case used (dilations t s   *)
(*     for t in [0,1]); continuity of a real^2 valued map on a set i of      *)
(*     reals is the limit form (f --> f t) (atreal t within i) at each       *)
(*     t IN i, and the conclusion is real_continuous_on.                     *)
(*                                                                           *)
(* Priority: real (prioritize_real).                                         *)
(* ========================================================================= *)

type_invention_error := false;;
needs "RH/oai_linear_algebra_spectral_books_spine_conditioning.ml";;
needs "RH/oai_linear_algebra_spectral_books_patch_increment.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* The change of price is at most the sum of the distances by which the      *)
(* sites move.                                                               *)
(* ------------------------------------------------------------------------- *)

(* ------------------------------------------------------------------------- *)
(* One-sided transport bound (internal).                                     *)
(* ------------------------------------------------------------------------- *)

let OAI_LINEAR_ALGEBRA_SPECTRAL_BOOKS_PATCH_CONTINUITY_SUB_LE = prove
 (`!c delta k (x:I->real^2) y.
        (!s t. FINITE t /\ ~(s = {}) /\ s SUBSET t ==> delta s <= delta t) /\
        oai_linear_algebra_spectral_books_intersecting_submodular delta /\
        (!a b. a IN c /\ b IN c ==> delta {a,b} = dist(a,b)) /\
        FINITE k /\ ~(k = {}) /\
        (!i. i IN k ==> x i IN c) /\ (!i. i IN k ==> y i IN c)
        ==> delta (IMAGE y k) - delta (IMAGE x k) <= sum k (\i. dist(x i,y i))`,
   REPEAT STRIP_TAC THEN
   MP_TAC(ISPECL [`delta:(real^2->bool)->real`; `IMAGE (x:I->real^2) k`;
                  `k:I->bool`; `y:I->real^2`]
     OAI_LINEAR_ALGEBRA_SPECTRAL_BOOKS_CONDITIONING_UNION_IMAGE_LE_OF_NONEMPTY) THEN
   ASM_SIMP_TAC[FINITE_IMAGE; IMAGE_EQ_EMPTY] THEN
   MATCH_MP_TAC(REAL_ARITH
    `a <= b /\ c <= d ==> b <= x + c ==> a - x <= d`) THEN
   CONJ_TAC THENL
    [ASM_SIMP_TAC[FINITE_UNION; FINITE_IMAGE; IMAGE_EQ_EMPTY; SUBSET_UNION];
     MATCH_MP_TAC SUM_LE THEN ASM_REWRITE_TAC[] THEN
     X_GEN_TAC `i:I` THEN DISCH_TAC] THEN
   MP_TAC(ISPECL [`delta:(real^2->bool)->real`; `{(x:I->real^2) i}`;
                    `IMAGE (x:I->real^2) k`; `(y:I->real^2) i`]
       OAI_LINEAR_ALGEBRA_SPECTRAL_BOOKS_PRICE_INCREMENT_LE_OF_SUBSET) THEN
     ASM_SIMP_TAC[FINITE_IMAGE; NOT_INSERT_EMPTY; SING_SUBSET; FUN_IN_IMAGE] THEN
   SUBGOAL_THEN `(delta:(real^2->bool)->real) {(x:I->real^2) i} = &0` SUBST1_TAC THENL
    [SUBGOAL_THEN `{(x:I->real^2) i} = {x i, x i}` SUBST1_TAC THENL
      [SET_TAC[]; ASM_SIMP_TAC[DIST_REFL]];
     REWRITE_TAC[DIST_SYM; REAL_SUB_RZERO]]
);;

let OAI_LINEAR_ALGEBRA_SPECTRAL_BOOKS_PATCH_PRICE_DIST_LE = prove
 (`!c delta k (x:I->real^2) y.
        (!s t. FINITE t /\ ~(s = {}) /\ s SUBSET t ==> delta s <= delta t) /\
        oai_linear_algebra_spectral_books_intersecting_submodular delta /\
        (!a b. a IN c /\ b IN c ==> delta {a,b} = dist(a,b)) /\
        FINITE k /\ ~(k = {}) /\
        (!i. i IN k ==> x i IN c) /\ (!i. i IN k ==> y i IN c)
        ==> abs(delta (IMAGE x k) - delta (IMAGE y k)) <=
            sum k (\i. dist(x i,y i))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPEC_ALL OAI_LINEAR_ALGEBRA_SPECTRAL_BOOKS_PATCH_CONTINUITY_SUB_LE) THEN
  MP_TAC(ISPECL [`c:real^2->bool`; `delta:(real^2->bool)->real`; `k:I->bool`;
                 `y:I->real^2`; `x:I->real^2`] OAI_LINEAR_ALGEBRA_SPECTRAL_BOOKS_PATCH_CONTINUITY_SUB_LE) THEN
  ASM_REWRITE_TAC[DIST_SYM] THEN REAL_ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* The price of sites that move continuously with a real parameter is        *)
(* continuous.                                                               *)
(* ------------------------------------------------------------------------- *)

let OAI_LINEAR_ALGEBRA_SPECTRAL_BOOKS_CONTINUOUS_ON_PRICE_IMAGE = prove
 (`!c delta k (f:I->real->real^2) i.
        (!s t. FINITE t /\ ~(s = {}) /\ s SUBSET t ==> delta s <= delta t) /\
        oai_linear_algebra_spectral_books_intersecting_submodular delta /\
        (!a b. a IN c /\ b IN c ==> delta {a,b} = dist(a,b)) /\
        FINITE k /\ ~(k = {}) /\
        (!j t. j IN k /\ t IN i ==> f j t IN c) /\
        (!j t. j IN k /\ t IN i ==> ((f j) --> f j t) (atreal t within i))
        ==> (\t. delta (IMAGE (\j. f j t) k)) real_continuous_on i`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[REAL_CONTINUOUS_ON_EQ_CONTINUOUS_WITHIN; REAL_CONTINUOUS_WITHINREAL] THEN
  X_GEN_TAC `t:real` THEN DISCH_TAC THEN ONCE_REWRITE_TAC[REALLIM_NULL] THEN
  MATCH_MP_TAC REALLIM_NULL_COMPARISON THEN
  EXISTS_TAC `\s. sum k (\j. dist((f:I->real->real^2) j s, f j t))` THEN
  CONJ_TAC THENL
   [REWRITE_TAC[EVENTUALLY_WITHINREAL] THEN EXISTS_TAC `&1` THEN
    ASM_SMT_TAC[OAI_LINEAR_ALGEBRA_SPECTRAL_BOOKS_PATCH_PRICE_DIST_LE];
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 = sum k (\j:I. &0)` SUBST1_TAC THENL
   [REWRITE_TAC[SUM_0]; ALL_TAC] THEN
  MATCH_MP_TAC REALLIM_SUM THEN ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `j:I` THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`j:I`; `t:real`]) THEN
  ASM_REWRITE_TAC[] THEN ONCE_REWRITE_TAC[LIM_NULL] THEN
  ONCE_REWRITE_TAC[LIM_NULL_NORM] THEN
  REWRITE_TAC[TENDSTO_REAL; o_DEF; dist; LIFT_NUM]);;
