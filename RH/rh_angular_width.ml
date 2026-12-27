(* ========================================================================= *)
(* The spherical formula for the Gaussian mean width of a finite set of the  *)
(* plane (the angular integral of its support function,                      *)
(* RH_WIDTH_EQ_ANGULAR), and the angular integral of the positive part of a  *)
(* linear form (the norm, RH_INTEGRAL_POS_PART_INNER_ANGULAR).               *)
(*                                                                           *)
(* Encoding. The Gaussian mean width of s is tr_tensor_flat_width s of       *)
(* Tensor/tr_tensor_flat_defs.ml (s a finite nonempty set of points); the    *)
(* angular integral is rh_angular_integral of RH/rh_angular_defs.ml (0 for   *)
(* non-integrable functions); the support function of s at x is              *)
(* sup (IMAGE (\v. v dot x) s); the inner product is dot.                    *)
(* Arithmetic priority: real.                                                *)
(* ========================================================================= *)

type_invention_error := false;;
needs "RH/rh_angular_basic.ml";;
needs "RH/rh_angular_gaussian.ml";;
needs "Tensor/tr_tensor_flat_defs.ml";;
needs "Tensor/tr_tensor_flat_geometry.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* Spherical formula for the Gaussian width.                                 *)
(* ------------------------------------------------------------------------- *)

let RH_WIDTH_EQ_ANGULAR = prove
 (`!s:real^2->bool.
        FINITE s /\ ~(s = {})
        ==> tr_tensor_flat_width s =
            rh_angular_integral (\x. sup (IMAGE (\v. v dot x) s))`,
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[TR_TENSOR_FLAT_CAP_WIDTH_EQ;
    TR_TENSOR_FLAT_GEOMETRY_SUPPORT_EQ] THEN
  SUBGOAL_THEN
   `(\x:real^2. sup (IMAGE (\v. v dot x) s)) =
    oai_linear_algebra_spectral_books_support s`
  SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM; oai_linear_algebra_spectral_books_support] THEN
    ASM_SMT_TAC[FUN_EQ_THM; DOT_SYM];
    ALL_TAC] THEN
  MP_TAC(ISPEC `oai_linear_algebra_spectral_books_support (s:real^2->bool)`
    RH_GAUSSIAN_MUL_INTEGRAL_EQ_ANGULAR) THEN
  ANTS_TAC THENL
   [CONJ_TAC THENL
     [ASM_SMT_TAC[CONTINUOUS_IMP_MEASURABLE_ON;
       CONTINUOUS_AT_IMP_CONTINUOUS_ON; REAL_CONTINUOUS_CONTINUOUS1;
       OAI_LINEAR_ALGEBRA_SPECTRAL_BOOKS_SUPPORT_CONTINUOUS];
      ASM_SIMP_TAC[GSYM OAI_LINEAR_ALGEBRA_SPECTRAL_BOOKS_SUPPORT_SMUL;
        REAL_LT_IMP_LE; oai_linear_algebra_spectral_books_support;
        GSYM IMAGE_o; o_DEF; DOT_LMUL; DOT_RMUL]];
    ALL_TAC] THEN
  ASM_SIMP_TAC[OAI_LINEAR_ALGEBRA_SPECTRAL_BOOKS_INTEGRABLE_SUPPORT]);;

let RH_INTEGRAL_POS_PART_INNER_ANGULAR = prove
 (`!v:real^2. rh_angular_integral (\x. max (v dot x) (&0)) = norm v`,
  GEN_TAC THEN
  MP_TAC(ISPEC `{v:real^2, vec 0}` RH_WIDTH_EQ_ANGULAR) THEN
  ASM_SIMP_TAC[FINITE_INSERT; NOT_INSERT_EMPTY;
    TR_TENSOR_FLAT_CAP_WIDTH_PAIR; DIST_0; IMAGE_CLAUSES; DOT_LZERO;
    SUP_INSERT_FINITE; FINITE_SING; SUP_SING]);;
