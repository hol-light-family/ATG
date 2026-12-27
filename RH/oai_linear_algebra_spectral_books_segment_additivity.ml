(* ========================================================================= *)
(* Adding a segment to a polytope: for a translation invariant, monotone,    *)
(* intersecting submodular price which is subadditive for Minkowski          *)
(* addition and agrees with distance on pairs, adding the segment from 0 to  *)
(* v increases the price by exactly norm v (successive translates of the     *)
(* configuration along v and submodularity).                                 *)
(*                                                                           *)
(* The statements are for the plane, real^2. The sum of s and a singleton    *)
(* {v} is the image of s under translation by v; the lemmas on the           *)
(* translates of a configuration along v are internal.                       *)
(*                                                                           *)
(* Priority: real (prioritize_real).                                         *)
(* ========================================================================= *)

type_invention_error := false;;
needs "Multivariate/vectors.ml";;
needs "RH/oai_linear_algebra_spectral_books_increment.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* Adding the segment from 0 to v increases the price by norm v.             *)
(* ------------------------------------------------------------------------- *)

(* ------------------------------------------------------------------------- *)
(* The translates of a configuration along v (internal).                     *)
(* ------------------------------------------------------------------------- *)

let OAI_LINEAR_ALGEBRA_SPECTRAL_BOOKS_SEGMENT_ADDITIVITY_TRANSLATES_STEP = prove
 (`!s (v:real^2) n.
     {x + &k % v | x IN s /\ k <= SUC n} =
     s UNION IMAGE (\y. y + v) {x + &k % v | x IN s /\ k <= n}`,
  REPEAT GEN_TAC THEN REWRITE_TAC[EXTENSION; IN_UNION; IN_IMAGE; IN_ELIM_THM] THEN
  X_GEN_TAC `z:real^2` THEN EQ_TAC THENL
   [DISCH_THEN(X_CHOOSE_THEN `x:real^2` (X_CHOOSE_THEN `k:num` STRIP_ASSUME_TAC)) THEN
    ASM_CASES_TAC `k = 0` THENL
     [DISJ1_TAC THEN ASM_REWRITE_TAC[VECTOR_MUL_LZERO; VECTOR_ADD_RID];
      DISJ2_TAC THEN EXISTS_TAC `x + &(k - 1) % v:real^2` THEN CONJ_TAC THENL
       [ASM_REWRITE_TAC[GSYM VECTOR_ADD_ASSOC] THEN AP_TERM_TAC THEN
        REWRITE_TAC[VECTOR_ARITH `a % v + v:real^N = (a + &1) % v`] THEN
        ASM_SMT_TAC[];
        ASM_SMT_TAC[]]];
    STRIP_TAC THENL
     [MAP_EVERY EXISTS_TAC [`z:real^2`; `0`] THEN
      ASM_REWRITE_TAC[VECTOR_MUL_LZERO; VECTOR_ADD_RID; LE_0];
      MAP_EVERY EXISTS_TAC [`x:real^2`; `k + 1`] THEN
      ASM_REWRITE_TAC[GSYM REAL_OF_NUM_ADD] THEN
      CONJ_TAC THENL [ASM_ARITH_TAC; VECTOR_ARITH_TAC]]]);;

let OAI_LINEAR_ALGEBRA_SPECTRAL_BOOKS_SEGMENT_ADDITIVITY_TRANSLATES_ZERO = prove
 (`!s (v:real^2). {x + &k % v | x IN s /\ k <= 0} = s`,
  REWRITE_TAC[LE; EXTENSION; IN_ELIM_THM] THEN
  MESON_TAC[VECTOR_MUL_LZERO; VECTOR_ADD_RID]);;

let OAI_LINEAR_ALGEBRA_SPECTRAL_BOOKS_SEGMENT_ADDITIVITY_TRANSLATES_BASIC = prove
 (`!s (v:real^2) n.
     FINITE s
     ==> FINITE {x + &k % v | x IN s /\ k <= n} /\
         s SUBSET {x + &k % v | x IN s /\ k <= n}`,
  GEN_TAC THEN GEN_TAC THEN REWRITE_TAC[RIGHT_FORALL_IMP_THM] THEN
  DISCH_TAC THEN INDUCT_TAC THEN
  ASM_REWRITE_TAC[OAI_LINEAR_ALGEBRA_SPECTRAL_BOOKS_SEGMENT_ADDITIVITY_TRANSLATES_ZERO; OAI_LINEAR_ALGEBRA_SPECTRAL_BOOKS_SEGMENT_ADDITIVITY_TRANSLATES_STEP; SUBSET_REFL] THEN
  ASM_SIMP_TAC[FINITE_UNION; FINITE_IMAGE; SUBSET_UNION]);;

let OAI_LINEAR_ALGEBRA_SPECTRAL_BOOKS_SEGMENT_ADDITIVITY_TRANSLATES_LE = prove
 (`!delta s (v:real^2).
        (!s t. FINITE t /\ ~(s = {}) /\ s SUBSET t ==> delta s <= delta t) /\
        (!s v. FINITE s /\ ~(s = {})
               ==> delta (IMAGE (\x. x + v) s) = delta s) /\
        oai_linear_algebra_spectral_books_intersecting_submodular delta /\
        FINITE s /\ ~(s = {})
        ==> !n. delta {x + &k % v | x IN s /\ k <= n} <=
                delta s + &n * (delta (s UNION IMAGE (\x. x + v) s) - delta s)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN INDUCT_TAC THEN
  REWRITE_TAC[OAI_LINEAR_ALGEBRA_SPECTRAL_BOOKS_SEGMENT_ADDITIVITY_TRANSLATES_ZERO; REAL_MUL_LZERO; REAL_ADD_RID; REAL_LE_REFL] THEN
  REWRITE_TAC[OAI_LINEAR_ALGEBRA_SPECTRAL_BOOKS_SEGMENT_ADDITIVITY_TRANSLATES_STEP; GSYM REAL_OF_NUM_SUC] THEN
  MP_TAC(SPEC_ALL OAI_LINEAR_ALGEBRA_SPECTRAL_BOOKS_SEGMENT_ADDITIVITY_TRANSLATES_BASIC) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  ABBREV_TAC `t = {x + &k % v:real^2 | x IN s /\ k <= n}` THEN
  SUBGOAL_THEN `s UNION IMAGE (\y. y + v) t =
                IMAGE (\y:real^2. y + v) t UNION (s UNION IMAGE (\x. x + v) s)`
  SUBST1_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
  FIRST_ASSUM(MP_TAC o SPECL [`IMAGE (\y:real^2. y + v) t`;
                              `s UNION IMAGE (\x:real^2. x + v) s`] o
    REWRITE_RULE[oai_linear_algebra_spectral_books_intersecting_submodular]) THEN
  ASM_SIMP_TAC[FINITE_IMAGE; FINITE_UNION] THEN
  ANTS_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `(delta:(real^2->bool)->real) (IMAGE (\y. y + v) t) = delta t`
  SUBST1_TAC THENL
   [FIRST_X_ASSUM MATCH_MP_TAC THEN ASM SET_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `(delta:(real^2->bool)->real) s <=
                delta (IMAGE (\y. y + v) t INTER (s UNION IMAGE (\x. x + v) s))`
  MP_TAC THENL
   [TRANS_TAC REAL_LE_TRANS `(delta:(real^2->bool)->real) (IMAGE (\x. x + v) s)` THEN
    CONJ_TAC THENL
     [ASM_SIMP_TAC[REAL_EQ_IMP_LE];
      FIRST_X_ASSUM MATCH_MP_TAC THEN
      ASM_SIMP_TAC[FINITE_INTER; FINITE_IMAGE; IMAGE_EQ_EMPTY] THEN ASM SET_TAC[]];
    ASM_REAL_ARITH_TAC]);;

let OAI_LINEAR_ALGEBRA_SPECTRAL_BOOKS_PRICE_ADD_SEGMENT = prove
 (`!delta s (v:real^2).
        (!s t. FINITE t /\ ~(s = {}) /\ s SUBSET t ==> delta s <= delta t) /\
        (!s v. FINITE s /\ ~(s = {})
               ==> delta (IMAGE (\x. x + v) s) = delta s) /\
        oai_linear_algebra_spectral_books_intersecting_submodular delta /\
        (!s t. FINITE s /\ ~(s = {}) /\ FINITE t /\ ~(t = {})
               ==> delta {x + y:real^2 | x IN s /\ y IN t} <=
                   delta s + delta t) /\
        (!x y. delta {x,y} = dist(x,y)) /\
        FINITE s /\ ~(s = {})
        ==> delta {x + y | x IN s /\ y IN {vec 0, v}} = delta s + norm v`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `{x + y:real^2 | x IN s /\ y IN {vec 0, v}} =
                s UNION IMAGE (\x. x + v) s` ASSUME_TAC THENL
   [REWRITE_TAC[EXTENSION; IN_ELIM_THM; IN_UNION; IN_IMAGE; IN_INSERT;
                NOT_IN_EMPTY] THEN
    MESON_TAC[VECTOR_ADD_RID];
    ALL_TAC] THEN
  REWRITE_TAC[GSYM REAL_LE_ANTISYM] THEN CONJ_TAC THENL
   [ASM_SMT_TAC[FINITE_INSERT; FINITE_EMPTY; DIST_0];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[GSYM REAL_NOT_LT] THEN DISCH_TAC THEN
  MP_TAC(SPEC `(delta:(real^2->bool)->real) s /
               (norm(v:real^2) - (delta (s UNION IMAGE (\x. x + v) s) - delta s))`
    REAL_ARCH_SIMPLE) THEN
  DISCH_THEN(X_CHOOSE_TAC `n:num`) THEN
  FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [GSYM MEMBER_NOT_EMPTY]) THEN
  DISCH_THEN(X_CHOOSE_TAC `x0:real^2`) THEN
  MP_TAC(SPEC_ALL OAI_LINEAR_ALGEBRA_SPECTRAL_BOOKS_SEGMENT_ADDITIVITY_TRANSLATES_LE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o SPEC `n + 1`) THEN
  SUBGOAL_THEN `(delta:(real^2->bool)->real) {x0, x0 + &(n + 1) % v} <=
                delta {x + &k % v | x IN s /\ k <= n + 1}` MP_TAC THENL
   [FIRST_X_ASSUM MATCH_MP_TAC THEN
    ASM_SIMP_TAC[OAI_LINEAR_ALGEBRA_SPECTRAL_BOOKS_SEGMENT_ADDITIVITY_TRANSLATES_BASIC;
      NOT_INSERT_EMPTY; INSERT_SUBSET; EMPTY_SUBSET; IN_ELIM_THM] THEN ASM_SMT_TAC[LE_0;
      VECTOR_MUL_LZERO; VECTOR_ADD_RID; LE_REFL];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[NORM_ARITH `dist(x:real^N,x + y) = norm y`; NORM_MUL; REAL_ABS_NUM] THEN
  ASM_SMT_TAC[REAL_LE_LDIV_EQ]);;
