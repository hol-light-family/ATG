(* ========================================================================= *)
(* The invariance of mean width in the plane (real^2) under translations:    *)
(* for a finite nonempty set t and a vector a, the mean width                *)
(* oai_linear_algebra_spectral_books_mean_width of the translate of t by a   *)
(* is that of t.                                                             *)
(*                                                                           *)
(* Priority: real (prioritize_real).                                         *)
(* ========================================================================= *)
(* Pruned for this repository: 1 of the 5 theorems of this file is kept.     *)

type_invention_error := false;;
needs "RH/oai_linear_algebra_spectral_books_triangle_width.ml";;
needs "RH/oai_linear_algebra_spectral_books_minkowski_support.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* Mean width is invariant under translations.                               *)
(* ------------------------------------------------------------------------- *)

let OAI_LINEAR_ALGEBRA_SPECTRAL_BOOKS_MEAN_WIDTH_TRANSLATE = prove
 (`!t (a:real^2).
        FINITE t /\ ~(t = {})
        ==> oai_linear_algebra_spectral_books_mean_width (IMAGE (\x. x + a) t) =
            oai_linear_algebra_spectral_books_mean_width t`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[oai_linear_algebra_spectral_books_mean_width] THEN AP_TERM_TAC THEN
  SUBGOAL_THEN
   `oai_linear_algebra_spectral_books_support (IMAGE (\x:real^2. x + a) t) =
    (\u. oai_linear_algebra_spectral_books_support t u + u dot a)`
  SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM] THEN X_GEN_TAC `u:real^2` THEN
    MATCH_MP_TAC OAI_LINEAR_ALGEBRA_SPECTRAL_BOOKS_WIDTH_SUPPORT_UNIQUE THEN
    ASM_SIMP_TAC[FINITE_IMAGE; IMAGE_EQ_EMPTY; EXISTS_IN_IMAGE; FORALL_IN_IMAGE;
                 DOT_RADD] THEN
    ASM_SMT_TAC[OAI_LINEAR_ALGEBRA_SPECTRAL_BOOKS_SUPPORT_MAX];
    ASM_SMT_TAC[OAI_LINEAR_ALGEBRA_SPECTRAL_BOOKS_STD_GAUSSIAN_INTEGRAL_ADD;
      OAI_LINEAR_ALGEBRA_SPECTRAL_BOOKS_INTEGRABLE_SUPPORT;
      OAI_LINEAR_ALGEBRA_SPECTRAL_BOOKS_STD_GAUSSIAN_INTEGRABLE_INNER;
      OAI_LINEAR_ALGEBRA_SPECTRAL_BOOKS_STD_GAUSSIAN_INTEGRAL_INNER]]);;
