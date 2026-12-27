(* ========================================================================= *)
(* Almost every direction separates the projections of a finite point set    *)
(* of the plane real^2.                                                      *)
(*                                                                           *)
(* The statements are in the measure free form: the set of ties is Lebesgue  *)
(* negligible. For the standard Gaussian this is the same as measure zero,   *)
(* because the Gaussian density is positive; Gaussian integrals ignore       *)
(* negligible sets, see the theorem                                          *)
(*   OAI_LINEAR_ALGEBRA_SPECTRAL_BOOKS_STD_GAUSSIAN_INTEGRAL_EQ_AE           *)
(* of Tensor/oai_linear_algebra_spectral_books_gaussian_absolute.ml.         *)
(*                                                                           *)
(* Priority: real (prioritize_real).                                         *)
(* ========================================================================= *)

type_invention_error := false;;
needs "Tensor/lib_prelude.ml";;
needs "Multivariate/measure.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* The directions in which two distinct points tie are negligible.           *)
(* ------------------------------------------------------------------------- *)

let OAI_LINEAR_ALGEBRA_SPECTRAL_BOOKS_MEASURE_PROJECTION_TIE_EQ_ZERO = prove
 (`!x y:real^2. ~(x = y) ==> negligible {u:real^2 | u dot x = u dot y}`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`x - y:real^2`; `&0`] NEGLIGIBLE_HYPERPLANE) THEN
  ASM_REWRITE_TAC[VECTOR_SUB_EQ] THEN
  MATCH_MP_TAC EQ_IMP THEN AP_TERM_TAC THEN
  ASM_SMT_TAC[DOT_LSUB; DOT_SYM]);;

(* ------------------------------------------------------------------------- *)
(* The directions with a tie in a finite set are negligible.                 *)
(* ------------------------------------------------------------------------- *)

let OAI_LINEAR_ALGEBRA_SPECTRAL_BOOKS_AE_NO_TIES = prove
 (`!s:real^2->bool.
        FINITE s
        ==> negligible {u:real^2 | ?x y. x IN s /\ y IN s /\
                                         u dot x = u dot y /\ ~(x = y)}`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC NEGLIGIBLE_SUBSET THEN
  EXISTS_TAC
   `UNIONS (IMAGE (\p. {u:real^2 | u dot FST p = u dot SND p})
                  {p:real^2#real^2 | p IN s CROSS s /\ ~(FST p = SND p)})` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC NEGLIGIBLE_UNIONS THEN
    ASM_SIMP_TAC[FINITE_IMAGE; FINITE_RESTRICT; FINITE_CROSS; FORALL_IN_IMAGE;
      IN_ELIM_THM;
      OAI_LINEAR_ALGEBRA_SPECTRAL_BOOKS_MEASURE_PROJECTION_TIE_EQ_ZERO];
    REWRITE_TAC[SUBSET; IN_UNIONS; EXISTS_IN_IMAGE; IN_ELIM_THM;
                EXISTS_PAIR_THM; IN_CROSS] THEN
    MESON_TAC[]]);;
