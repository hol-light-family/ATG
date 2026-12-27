(* ========================================================================= *)
(* Structural properties of tangent diagonal prices: blowing up a patch at   *)
(* an interior point preserves monotonicity, intersecting submodularity and  *)
(* joint convexity, and the limit price is positively homogeneous.           *)
(*                                                                           *)
(* The statements are for the plane, real^2. The hypothesis of               *)
(* intersecting submodularity (for subsets of the patch) is written out.     *)
(*                                                                           *)
(* Priority: real (prioritize_real).                                         *)
(* ========================================================================= *)

type_invention_error := false;;
needs "RH/oai_linear_algebra_spectral_books_increment.ml";;
needs "RH/oai_linear_algebra_spectral_books_patch_price.ml";;
needs "RH/oai_linear_algebra_spectral_books_placement_convexity.ml";;
needs "RH/oai_linear_algebra_spectral_books_tangent_price.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* Monotonicity passes to the tangent price.                                 *)
(* ------------------------------------------------------------------------- *)

let OAI_LINEAR_ALGEBRA_SPECTRAL_BOOKS_IS_TANGENT_PRICE_AT_MONOTONE = prove
 (`!c delta d (y:real^2).
        oai_linear_algebra_spectral_books_is_tangent_price_at delta y d /\
        y IN interior c /\
        (!s t. ~(s = {}) /\ s SUBSET t /\ FINITE t /\ t SUBSET c
               ==> delta s <= delta t)
        ==> !s t. ~(s = {}) /\ s SUBSET t /\ FINITE t ==> d s <= d t`,
  REWRITE_TAC[oai_linear_algebra_spectral_books_is_tangent_price_at] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MATCH_MP_TAC(ISPEC `atreal (&0) within {h | &0 < h}` REALLIM_LE) THEN
  MAP_EVERY EXISTS_TAC
   [`\h. (delta:(real^2->bool)->real) (IMAGE (\w. y + h % w) s) / h`;
    `\h. (delta:(real^2->bool)->real) (IMAGE (\w. y + h % w) t) / h`] THEN
  ASM_SIMP_TAC[TRIVIAL_LIMIT_ATREAL_RIGHT; FINITE_SUBSET] THEN
  MP_TAC(ISPECL [`c:real^2->bool`; `y:real^2`; `t:real^2->bool`]
    OAI_LINEAR_ALGEBRA_SPECTRAL_BOOKS_EVENTUALLY_PATCH_IMAGE_SUBSET) THEN
  ASM_SIMP_TAC[EVENTUALLY_WITHINREAL; IN_ELIM_THM; REAL_SUB_RZERO] THEN
  ASM_SMT_TAC[REAL_LE_DIV2_EQ; FINITE_IMAGE; IMAGE_EQ_EMPTY; IMAGE_SUBSET]);;

(* ------------------------------------------------------------------------- *)
(* Intersecting submodularity passes to the tangent price.                   *)
(* ------------------------------------------------------------------------- *)

let OAI_LINEAR_ALGEBRA_SPECTRAL_BOOKS_IS_TANGENT_PRICE_AT_INTERSECTING_SUBMODULAR =
 prove
 (`!c delta d (y:real^2).
        oai_linear_algebra_spectral_books_is_tangent_price_at delta y d /\
        y IN interior c /\
        (!a b. FINITE a /\ FINITE b /\ a SUBSET c /\ b SUBSET c /\
               ~(a INTER b = {})
               ==> delta (a UNION b) + delta (a INTER b) <= delta a + delta b)
        ==> oai_linear_algebra_spectral_books_intersecting_submodular d`,
  REWRITE_TAC[oai_linear_algebra_spectral_books_is_tangent_price_at;
              oai_linear_algebra_spectral_books_intersecting_submodular] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MATCH_MP_TAC(ISPEC `atreal (&0) within {h | &0 < h}` REALLIM_LE) THEN
  MAP_EVERY EXISTS_TAC
   [`\h. (delta:(real^2->bool)->real) (IMAGE (\w. y + h % w) (a UNION b)) / h +
         delta (IMAGE (\w. y + h % w) (a INTER b)) / h`;
    `\h. (delta:(real^2->bool)->real) (IMAGE (\w. y + h % w) a) / h +
         delta (IMAGE (\w. y + h % w) b) / h`] THEN
  REWRITE_TAC[TRIVIAL_LIMIT_ATREAL_RIGHT] THEN REPEAT CONJ_TAC THENL
   [ASM_SMT_TAC[REALLIM_ADD; FINITE_UNION; FINITE_INTER];
    ASM_SMT_TAC[REALLIM_ADD];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`c:real^2->bool`; `y:real^2`; `a UNION b:real^2->bool`]
    OAI_LINEAR_ALGEBRA_SPECTRAL_BOOKS_EVENTUALLY_PATCH_IMAGE_SUBSET) THEN
  ASM_REWRITE_TAC[FINITE_UNION; EVENTUALLY_WITHINREAL; IN_ELIM_THM;
                  REAL_SUB_RZERO] THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `d:real` THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN X_GEN_TAC `h:real` THEN STRIP_TAC THEN
  REWRITE_TAC[real_div; GSYM REAL_ADD_RDISTRIB] THEN
  MATCH_MP_TAC REAL_LE_RMUL THEN
  ASM_SIMP_TAC[REAL_LE_INV_EQ; REAL_LT_IMP_LE] THEN
  SUBGOAL_THEN `!x x':real^2. y + h % x = y + h % x' ==> x = x'` ASSUME_TAC THENL
   [ASM_SIMP_TAC[VECTOR_ARITH `y + h % x:real^N = y + h % x' <=> h % (x - x') = vec 0`;
      VECTOR_MUL_EQ_0; REAL_LT_IMP_NZ; VECTOR_SUB_EQ];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`\w:real^2. y + h % w`; `a:real^2->bool`; `b:real^2->bool`]
    IMAGE_INTER_INJ) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
  REWRITE_TAC[IMAGE_UNION] THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
  ASM_SIMP_TAC[FINITE_IMAGE] THEN
  SUBGOAL_THEN `IMAGE (\w:real^2. y + h % w) (a UNION b) SUBSET c` MP_TAC THENL
   [FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SIMP_TAC[IMAGE_UNION; UNION_SUBSET] THEN
  DISCH_TAC THEN ASM SET_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Joint convexity passes to the tangent price.                              *)
(* ------------------------------------------------------------------------- *)

let OAI_LINEAR_ALGEBRA_SPECTRAL_BOOKS_IS_TANGENT_PRICE_AT_JOINTLY_CONVEX =
 prove
 (`!c delta d (y:real^2).
        oai_linear_algebra_spectral_books_is_tangent_price_at delta y d /\
        y IN interior c /\
        oai_linear_algebra_spectral_books_jointly_convex_price_on c delta
        ==> oai_linear_algebra_spectral_books_jointly_convex_price d`,
  REWRITE_TAC[oai_linear_algebra_spectral_books_is_tangent_price_at;
              oai_linear_algebra_spectral_books_jointly_convex_price] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MAP_EVERY X_GEN_TAC [`p:real^2#real^2->bool`; `u:real`; `v:real`] THEN STRIP_TAC THEN
  MATCH_MP_TAC(ISPEC `atreal (&0) within {h | &0 < h}` REALLIM_LE) THEN
  MAP_EVERY EXISTS_TAC
   [`\h. (delta:(real^2->bool)->real)
           (IMAGE (\w. y + h % w) (IMAGE (\q:real^2#real^2. u % FST q + v % SND q) p)) / h`;
    `\h. u * ((delta:(real^2->bool)->real) (IMAGE (\w. y + h % w) (IMAGE FST p)) / h) +
         v * (delta (IMAGE (\w. y + h % w) (IMAGE (SND:real^2#real^2->real^2) p)) / h)`] THEN
  REWRITE_TAC[TRIVIAL_LIMIT_ATREAL_RIGHT] THEN REPEAT CONJ_TAC THENL
   [FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_SIMP_TAC[FINITE_IMAGE; IMAGE_EQ_EMPTY];
    MATCH_MP_TAC REALLIM_ADD THEN ASM_SIMP_TAC[REALLIM_LMUL; FINITE_IMAGE; IMAGE_EQ_EMPTY];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`c:real^2->bool`; `y:real^2`;
                 `IMAGE FST (p:real^2#real^2->bool) UNION IMAGE SND p`]
    OAI_LINEAR_ALGEBRA_SPECTRAL_BOOKS_EVENTUALLY_PATCH_IMAGE_SUBSET) THEN
  ASM_SIMP_TAC[FINITE_UNION; FINITE_IMAGE; EVENTUALLY_WITHINREAL; IN_ELIM_THM;
               REAL_SUB_RZERO] THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `d:real` THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN X_GEN_TAC `h:real` THEN STRIP_TAC THEN
  REWRITE_TAC[real_div; REAL_MUL_ASSOC; GSYM REAL_ADD_RDISTRIB] THEN
  MATCH_MP_TAC REAL_LE_RMUL THEN ASM_SIMP_TAC[REAL_LE_INV_EQ; REAL_LT_IMP_LE] THEN
  FIRST_X_ASSUM(MP_TAC o SPECL
   [`IMAGE (\q:real^2#real^2. (y + h % FST q, y + h % SND q)) p`; `u:real`; `v:real`] o
   REWRITE_RULE[oai_linear_algebra_spectral_books_jointly_convex_price_on]) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[FINITE_IMAGE; IMAGE_EQ_EMPTY; FORALL_IN_IMAGE] THEN
    ASM_SMT_TAC[IN_IMAGE];
    ALL_TAC] THEN
  SUBGOAL_THEN `v = &1 - u` SUBST_ALL_TAC THENL
   [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  REWRITE_TAC[GSYM IMAGE_o; o_DEF; VECTOR_ARITH
   `u % (y + h % a) + (&1 - u) % (y + h % b):real^N =
    y + h % (u % a + (&1 - u) % b)`]);;

(* ------------------------------------------------------------------------- *)
(* The tangent price is positively homogeneous.                              *)
(* ------------------------------------------------------------------------- *)

let OAI_LINEAR_ALGEBRA_SPECTRAL_BOOKS_IS_TANGENT_PRICE_AT_HOMOGENEOUS = prove
 (`!delta d (y:real^2) s t.
        oai_linear_algebra_spectral_books_is_tangent_price_at delta y d /\
        FINITE s /\ ~(s = {}) /\ &0 < t
        ==> d (IMAGE (\x. t % x) s) = t * d s`,
  REWRITE_TAC[oai_linear_algebra_spectral_books_is_tangent_price_at] THEN
  REPEAT STRIP_TAC THEN
  MATCH_MP_TAC(ISPEC `atreal (&0) within {h | &0 < h}` REALLIM_UNIQUE) THEN
  EXISTS_TAC `\h. (delta:(real^2->bool)->real)
                    (IMAGE (\w. y + h % w) (IMAGE (\x. t % x) s)) / h` THEN
  REWRITE_TAC[TRIVIAL_LIMIT_ATREAL_RIGHT] THEN CONJ_TAC THENL
   [FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_SIMP_TAC[FINITE_IMAGE; IMAGE_EQ_EMPTY];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`\h. (delta:(real^2->bool)->real) (IMAGE (\w. y + h % w) s)`;
                 `(d:(real^2->bool)->real) s`; `t:real`]
    OAI_LINEAR_ALGEBRA_SPECTRAL_BOOKS_TANGENT_PRICE_RESCALE) THEN
  ASM_SIMP_TAC[GSYM IMAGE_o; o_DEF; VECTOR_MUL_ASSOC; REAL_MUL_SYM]);;
