(* ========================================================================= *)
(* Support functions of Minkowski sums and convex hulls; additivity of mean  *)
(* width.                                                                    *)
(*                                                                           *)
(* Encoding (the plane, real^2).                                             *)
(*   - The Minkowski sum of s and t is the set of all x + y with x IN s      *)
(*     and y IN t.                                                           *)
(*   - The support function is                                               *)
(*     oai_linear_algebra_spectral_books_support s; its additivity is the    *)
(*     theorem OAI_LINEAR_ALGEBRA_SPECTRAL_BOOKS_SUPPORT_ADD.                *)
(*                                                                           *)
(* A finite set lies in the convex hull of another finite set when its       *)
(* support function is pointwise smaller                                     *)
(* (_SUPPORT_LE_IMP_SUBSET_CONVEX_HULL); hence equal support functions       *)
(* give equal convex hulls (_SUPPORT_EQ_IMP_CONVEX_HULL_EQ).                 *)
(*                                                                           *)
(* Priority: real (prioritize_real).                                         *)
(* ========================================================================= *)
(* Pruned for this repository: 7 of the 17 theorems of this file are kept.   *)

type_invention_error := false;;
needs "Tensor/oai_linear_algebra_spectral_books_width.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* Support functions of Minkowski sums.                                      *)
(* ------------------------------------------------------------------------- *)

let OAI_LINEAR_ALGEBRA_SPECTRAL_BOOKS_MINKOWSKI_SUPPORT_SUMS = prove
 (`!s t:real^2->bool.
        FINITE s /\ ~(s = {}) /\ FINITE t /\ ~(t = {})
        ==> FINITE {x + y | x IN s /\ y IN t} /\
            ~({x + y | x IN s /\ y IN t} = {})`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN CONJ_TAC THENL
   [ASM_SIMP_TAC[FINITE_PRODUCT_DEPENDENT];
    FIRST_X_ASSUM(X_CHOOSE_TAC `y:real^2` o
      REWRITE_RULE[GSYM MEMBER_NOT_EMPTY]) THEN
    FIRST_X_ASSUM(X_CHOOSE_TAC `x:real^2` o
      REWRITE_RULE[GSYM MEMBER_NOT_EMPTY]) THEN
    ASM_SMT_TAC[MEMBER_NOT_EMPTY]]);;

let OAI_LINEAR_ALGEBRA_SPECTRAL_BOOKS_SUPPORT_ADD = prove
 (`!s t:real^2->bool u.
        FINITE s /\ ~(s = {}) /\ FINITE t /\ ~(t = {})
        ==> oai_linear_algebra_spectral_books_support
              {x + y | x IN s /\ y IN t} u =
            oai_linear_algebra_spectral_books_support s u +
            oai_linear_algebra_spectral_books_support t u`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPEC_ALL OAI_LINEAR_ALGEBRA_SPECTRAL_BOOKS_SUPPORT_MAX) THEN
  MP_TAC(ISPECL [`t:real^2->bool`; `u:real^2`]
    OAI_LINEAR_ALGEBRA_SPECTRAL_BOOKS_SUPPORT_MAX) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (X_CHOOSE_THEN `y0:real^2` STRIP_ASSUME_TAC)
    ASSUME_TAC) THEN
  DISCH_THEN(CONJUNCTS_THEN2 (X_CHOOSE_THEN `x0:real^2` STRIP_ASSUME_TAC)
    ASSUME_TAC) THEN
  MATCH_MP_TAC OAI_LINEAR_ALGEBRA_SPECTRAL_BOOKS_WIDTH_SUPPORT_UNIQUE THEN
  ASM_SIMP_TAC[OAI_LINEAR_ALGEBRA_SPECTRAL_BOOKS_MINKOWSKI_SUPPORT_SUMS;
    EXISTS_IN_GSPEC; FORALL_IN_GSPEC; DOT_RADD] THEN
  ASM_SMT_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Adding points of the convex hull does not change the support function.    *)
(* ------------------------------------------------------------------------- *)

let OAI_LINEAR_ALGEBRA_SPECTRAL_BOOKS_SUPPORT_UNION_OF_SUBSET_CONVEX_HULL =
 prove
 (`!s t:real^2->bool u.
        FINITE s /\ ~(s = {}) /\ FINITE t /\ t SUBSET convex hull s
        ==> oai_linear_algebra_spectral_books_support (s UNION t) u =
            oai_linear_algebra_spectral_books_support s u`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `convex hull s SUBSET
                {x:real^2 | u dot x <= oai_linear_algebra_spectral_books_support s u}`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[HULL_MINIMAL; CONVEX_HALFSPACE_LE;
     OAI_LINEAR_ALGEBRA_SPECTRAL_BOOKS_SUPPORT_MAX];
    ALL_TAC] THEN
  ASM_SMT_TAC[FINITE_UNION;
    OAI_LINEAR_ALGEBRA_SPECTRAL_BOOKS_SUPPORT_MAX]);;

(* ------------------------------------------------------------------------- *)
(* Mean width: adding points of the convex hull does not change it; it is    *)
(* additive on Minkowski sums.                                               *)
(* ------------------------------------------------------------------------- *)

let OAI_LINEAR_ALGEBRA_SPECTRAL_BOOKS_MEAN_WIDTH_UNION_OF_SUBSET_CONVEX_HULL =
 prove
 (`!s t:real^2->bool.
        FINITE s /\ ~(s = {}) /\ FINITE t /\ t SUBSET convex hull s
        ==> oai_linear_algebra_spectral_books_mean_width (s UNION t) =
            oai_linear_algebra_spectral_books_mean_width s`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[oai_linear_algebra_spectral_books_mean_width] THEN
  AP_TERM_TAC THEN AP_TERM_TAC THEN ASM_SIMP_TAC[FUN_EQ_THM;
    OAI_LINEAR_ALGEBRA_SPECTRAL_BOOKS_SUPPORT_UNION_OF_SUBSET_CONVEX_HULL]);;

let OAI_LINEAR_ALGEBRA_SPECTRAL_BOOKS_MEAN_WIDTH_ADD = prove
 (`!s t:real^2->bool.
        FINITE s /\ ~(s = {}) /\ FINITE t /\ ~(t = {})
        ==> oai_linear_algebra_spectral_books_mean_width
              {x + y | x IN s /\ y IN t} =
            oai_linear_algebra_spectral_books_mean_width s +
            oai_linear_algebra_spectral_books_mean_width t`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[oai_linear_algebra_spectral_books_mean_width;
              GSYM REAL_ADD_LDISTRIB] THEN
  AP_TERM_TAC THEN
  SUBGOAL_THEN
   `oai_linear_algebra_spectral_books_support {x + y | x IN s /\ y IN t} =
    (\u. oai_linear_algebra_spectral_books_support s u +
         oai_linear_algebra_spectral_books_support t u)` SUBST1_TAC THENL
   [ASM_SIMP_TAC[FUN_EQ_THM; OAI_LINEAR_ALGEBRA_SPECTRAL_BOOKS_SUPPORT_ADD];
    MATCH_MP_TAC OAI_LINEAR_ALGEBRA_SPECTRAL_BOOKS_STD_GAUSSIAN_INTEGRAL_ADD THEN
    ASM_SIMP_TAC[OAI_LINEAR_ALGEBRA_SPECTRAL_BOOKS_INTEGRABLE_SUPPORT]]);;

(* ------------------------------------------------------------------------- *)
(* Support functions determine convex hulls.                                 *)
(* ------------------------------------------------------------------------- *)

let OAI_LINEAR_ALGEBRA_SPECTRAL_BOOKS_SUPPORT_LE_IMP_SUBSET_CONVEX_HULL = prove
 (`!s t:real^2->bool.
        FINITE s /\ FINITE t /\ ~(t = {}) /\
        (!u. oai_linear_algebra_spectral_books_support s u <=
             oai_linear_algebra_spectral_books_support t u)
        ==> s SUBSET convex hull t`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[SUBSET] THEN
  X_GEN_TAC `z:real^2` THEN DISCH_TAC THEN
  MATCH_MP_TAC(TAUT `(~p ==> F) ==> p`) THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`convex hull t:real^2->bool`; `z:real^2`]
    SEPARATING_HYPERPLANE_CLOSED_POINT) THEN
  ASM_SIMP_TAC[CONVEX_CONVEX_HULL; COMPACT_IMP_CLOSED; COMPACT_CONVEX_HULL;
               FINITE_IMP_COMPACT; NOT_EXISTS_THM] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `oai_linear_algebra_spectral_books_support s (--a:real^2) <=
    oai_linear_algebra_spectral_books_support t (--a)` MP_TAC THENL
   [ASM_REWRITE_TAC[]; REWRITE_TAC[GSYM REAL_NOT_LT]] THEN
  ASM_SMT_TAC[OAI_LINEAR_ALGEBRA_SPECTRAL_BOOKS_SUPPORT_MAX; HULL_SUBSET;
    DOT_LNEG]);;

let OAI_LINEAR_ALGEBRA_SPECTRAL_BOOKS_SUPPORT_EQ_IMP_CONVEX_HULL_EQ = prove
 (`!s t:real^2->bool.
        FINITE s /\ ~(s = {}) /\ FINITE t /\ ~(t = {}) /\
        (!u. oai_linear_algebra_spectral_books_support s u =
             oai_linear_algebra_spectral_books_support t u)
        ==> convex hull s = convex hull t`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC SUBSET_ANTISYM THEN ASM_SMT_TAC[HULL_MINIMAL;
    CONVEX_CONVEX_HULL;
    OAI_LINEAR_ALGEBRA_SPECTRAL_BOOKS_SUPPORT_LE_IMP_SUBSET_CONVEX_HULL]);;
