(* ========================================================================= *)
(* The mean width W of arbitrary finite sets (rh_tensor_rate_w; zero on the  *)
(* empty set, RH_TENSOR_RATE_W_EMPTY): it is the spectral mean width on      *)
(* nonempty sets (RH_TENSOR_RATE_W_EQ).                                      *)
(*                                                                           *)
(* Encoding.                                                                 *)
(*  - Planar: the space is the plane real^2, through the planar spectral     *)
(*    mean width oai_linear_algebra_spectral_books_mean_width and the        *)
(*    support function oai_linear_algebra_spectral_books_support             *)
(*    (Tensor/oai_linear_algebra_spectral_books_width.ml). W is              *)
(*    rh_tensor_rate_w of RH/rh_tensor_rate_width.ml (defined on real^N);    *)
(*    RH_TENSOR_RATE_W_EMPTY is stated for every N.                          *)
(*  - A finite set is a set with FINITE (in every theorem whose value        *)
(*    depends on it).                                                        *)
(*                                                                           *)
(* Overload priority: prioritize_real (stated in the preamble).              *)
(* ========================================================================= *)
(* Pruned for this repository: 2 of the 12 theorems of this file are kept.   *)

type_invention_error := false;;
needs "RH/rh_tensor_rate_width.ml";;
needs "RH/oai_linear_algebra_spectral_books_triangle_width.ml";;
needs "RH/oai_linear_algebra_spectral_books_minkowski_support.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

let RH_TENSOR_RATE_W_EQ = prove
 (`!s:real^2->bool.
        FINITE s /\ ~(s = {})
        ==> rh_tensor_rate_w s =
            oai_linear_algebra_spectral_books_mean_width s`,
  REPEAT STRIP_TAC THEN
  ASM_REWRITE_TAC[rh_tensor_rate_w;
    oai_linear_algebra_spectral_books_mean_width;
    oai_linear_algebra_spectral_books_std_gaussian_integral] THEN
  AP_TERM_TAC THEN
  MP_TAC OAI_LINEAR_ALGEBRA_SPECTRAL_BOOKS_STD_GAUSSIAN_NORMALIZER THEN
  DISCH_THEN(SUBST1_TAC o MATCH_MP INTEGRAL_UNIQUE o CONJUNCT2) THEN
  REWRITE_TAC[LIFT_DROP] THEN
  MP_TAC(SPEC_ALL OAI_LINEAR_ALGEBRA_SPECTRAL_BOOKS_INTEGRABLE_SUPPORT) THEN
  ASM_REWRITE_TAC[oai_linear_algebra_spectral_books_std_gaussian_integrable;
                  oai_linear_algebra_spectral_books_support] THEN
  DISCH_THEN(MP_TAC o MATCH_MP ABSOLUTELY_INTEGRABLE_IMP_INTEGRABLE) THEN
  DISCH_THEN(MP_TAC o SPEC `inv(&2 * pi)` o MATCH_MP INTEGRAL_CMUL) THEN
  REWRITE_TAC[GSYM LIFT_CMUL; REAL_ARITH `!a b. inv(&2 * pi) * (a * b) = a / (&2 *
    pi) * b`] THEN
  ASM_SMT_TAC[DROP_CMUL]);;

let RH_TENSOR_RATE_W_EMPTY = prove
 (`rh_tensor_rate_w ({}:real^N->bool) = &0`,
  REWRITE_TAC[rh_tensor_rate_w]);;
