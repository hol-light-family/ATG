(* ========================================================================= *)
(* Prices on a Euclidean patch and their infinitesimal limits: joint         *)
(* convexity of placed prices inside a patch, the dilation profile of such a *)
(* price is convex, and at an interior point the rescaled prices of all      *)
(* finite configurations converge.                                           *)
(*                                                                           *)
(* The statements are for the plane, real^2.                                 *)
(*                                                                           *)
(* Encoding: the limit as h tends to 0 from above is taken along the net     *)
(* atreal (&0) within the positive reals; the eventual inclusion is an       *)
(* explicit d > 0; convexity on an interval i is is_realinterval i and       *)
(* real_convex_on.                                                           *)
(*                                                                           *)
(* Priority: real (prioritize_real).                                         *)
(* ========================================================================= *)

type_invention_error := false;;
needs "Multivariate/convex.ml";;
needs "RH/oai_linear_algebra_spectral_books_placement_convexity.ml";;
needs "RH/oai_linear_algebra_spectral_books_tangent_price.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* Jointly convex prices on a patch; the tangent price at a point.           *)
(* ------------------------------------------------------------------------- *)

let oai_linear_algebra_spectral_books_jointly_convex_price_on = new_definition
 `oai_linear_algebra_spectral_books_jointly_convex_price_on
    (c:real^2->bool) (delta:(real^2->bool)->real) <=>
    !p a b. FINITE p /\ ~(p = {}) /\
            (!q. q IN p ==> FST q IN c /\ SND q IN c) /\
            &0 <= a /\ &0 <= b /\ a + b = &1
            ==> delta (IMAGE (\q:real^2#real^2. a % FST q + b % SND q) p) <=
                a * delta (IMAGE FST p) + b * delta (IMAGE SND p)`;;

let oai_linear_algebra_spectral_books_is_tangent_price_at = new_definition
 `oai_linear_algebra_spectral_books_is_tangent_price_at
    (delta:(real^2->bool)->real) (y:real^2) (d:(real^2->bool)->real) <=>
    !s. FINITE s /\ ~(s = {})
        ==> ((\h. delta (IMAGE (\w. y + h % w) s) / h) ---> d s)
            (atreal (&0) within {h | &0 < h})`;;

(* ------------------------------------------------------------------------- *)
(* For an interior point y and a finite set s the sets y + h s, h > 0 small, *)
(* lie in the patch.                                                         *)
(* ------------------------------------------------------------------------- *)

let OAI_LINEAR_ALGEBRA_SPECTRAL_BOOKS_EVENTUALLY_PATCH_IMAGE_SUBSET = prove
 (`!c y:real^2 s.
        y IN interior c /\ FINITE s
        ==> ?d. &0 < d /\
                !h. &0 < h /\ h < d ==> IMAGE (\w. y + h % w) s SUBSET c`,
  REPEAT STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [IN_INTERIOR]) THEN
  DISCH_THEN(X_CHOOSE_THEN `e:real` STRIP_ASSUME_TAC) THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP FINITE_IMP_BOUNDED) THEN
  REWRITE_TAC[BOUNDED_POS] THEN
  DISCH_THEN(X_CHOOSE_THEN `b:real` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `e / b:real` THEN ASM_SIMP_TAC[REAL_LT_DIV] THEN
  X_GEN_TAC `h:real` THEN STRIP_TAC THEN
  REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN X_GEN_TAC `w:real^2` THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MATCH_MP_TAC o REWRITE_RULE[SUBSET]) THEN
  REWRITE_TAC[IN_BALL; NORM_ARITH `dist(y:real^N,y + x) = norm x`; NORM_MUL] THEN
  ASM_SMT_TAC[REAL_LT_IMP_LE; REAL_LT_RDIV_EQ]);;

(* ------------------------------------------------------------------------- *)
(* The dilation profile of a jointly convex price is convex.                 *)
(* ------------------------------------------------------------------------- *)

let OAI_LINEAR_ALGEBRA_SPECTRAL_BOOKS_JOINTLY_CONVEX_PRICE_ON_CONVEX_ON_DILATION =
 prove
 (`!c delta s (y:real^2) i.
        oai_linear_algebra_spectral_books_jointly_convex_price_on c delta /\
        FINITE s /\ ~(s = {}) /\ is_realinterval i /\
        (!t x. t IN i /\ x IN s ==> y + t % x IN c)
        ==> (\t. delta (IMAGE (\x. y + t % x) s)) real_convex_on i`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[real_convex_on] THEN
  MAP_EVERY X_GEN_TAC [`t1:real`; `t2:real`; `u:real`; `v:real`] THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPECL
   [`IMAGE (\w:real^2. (y + t1 % w, y + t2 % w)) s`; `u:real`; `v:real`] o
   REWRITE_RULE[oai_linear_algebra_spectral_books_jointly_convex_price_on]) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[FINITE_IMAGE; IMAGE_EQ_EMPTY; FORALL_IN_IMAGE];
    ALL_TAC] THEN
  SUBGOAL_THEN `v = &1 - u` SUBST_ALL_TAC THENL
   [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  REWRITE_TAC[GSYM IMAGE_o; o_DEF; VECTOR_ARITH
   `u % (y + t1 % x) + (&1 - u) % (y + t2 % x):real^N =
    y + (u * t1 + (&1 - u) * t2) % x`]);;

(* ------------------------------------------------------------------------- *)
(* A tangent price exists at an interior point of the patch.                 *)
(* ------------------------------------------------------------------------- *)

let OAI_LINEAR_ALGEBRA_SPECTRAL_BOOKS_EXISTS_TANGENT_PRICE_AT = prove
 (`!c delta (y:real^2).
        oai_linear_algebra_spectral_books_jointly_convex_price_on c delta /\
        y IN interior c /\ delta {y} = &0 /\
        (!s. FINITE s /\ ~(s = {}) /\ s SUBSET c ==> &0 <= delta s)
        ==> ?d. oai_linear_algebra_spectral_books_is_tangent_price_at
                  delta y d`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[oai_linear_algebra_spectral_books_is_tangent_price_at] THEN
  ONCE_REWRITE_TAC[GSYM SKOLEM_THM] THEN X_GEN_TAC `s:real^2->bool` THEN
  REWRITE_TAC[RIGHT_EXISTS_IMP_THM] THEN STRIP_TAC THEN
  MP_TAC(SPEC_ALL OAI_LINEAR_ALGEBRA_SPECTRAL_BOOKS_EVENTUALLY_PATCH_IMAGE_SUBSET) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_THEN `d:real` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN
   `!t. t IN real_interval[&0,d / &2]
        ==> IMAGE (\w. (y:real^2) + t % w) s SUBSET c`
  ASSUME_TAC THENL
   [X_GEN_TAC `t:real` THEN REWRITE_TAC[IN_REAL_INTERVAL] THEN STRIP_TAC THEN
    ASM_CASES_TAC `t = &0` THENL
     [ASM_REWRITE_TAC[VECTOR_MUL_LZERO; VECTOR_ADD_RID; SUBSET; FORALL_IN_IMAGE] THEN
      ASM_MESON_TAC[INTERIOR_SUBSET; SUBSET];
      FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REAL_ARITH_TAC];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`\t. (delta:(real^2->bool)->real) (IMAGE (\w. y + t % w) s)`;
                 `d / &2`] OAI_LINEAR_ALGEBRA_SPECTRAL_BOOKS_EXISTS_TANGENT_PRICE) THEN
  REWRITE_TAC[] THEN ANTS_TAC THENL
   [ASM_SIMP_TAC[REAL_HALF] THEN REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC
        OAI_LINEAR_ALGEBRA_SPECTRAL_BOOKS_JOINTLY_CONVEX_PRICE_ON_CONVEX_ON_DILATION THEN
      EXISTS_TAC `c:real^2->bool` THEN
      ASM_REWRITE_TAC[IS_REALINTERVAL_INTERVAL] THEN
      REPEAT STRIP_TAC THEN FIRST_X_ASSUM(MP_TAC o SPEC `t:real`) THEN
      ASM_REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN ASM_MESON_TAC[];
      REWRITE_TAC[VECTOR_MUL_LZERO; VECTOR_ADD_RID] THEN
      SUBGOAL_THEN `IMAGE (\w:real^2. (y:real^2)) s = {y}` SUBST1_TAC THENL
       [ASM SET_TAC[]; ASM_REWRITE_TAC[]];
      ASM_SMT_TAC[FINITE_IMAGE; IMAGE_EQ_EMPTY]];
    MESON_TAC[]]);;
