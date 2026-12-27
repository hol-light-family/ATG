(* ========================================================================= *)
(* Library prelude of the files of Tensor/, RH/ and ABC/: the library files  *)
(* that are loaded before them (Multivariate with complex analysis, the      *)
(* zeta functional equation, Sieve/zeta_window, the ANT number-field files,  *)
(* matrices, completions, places, Minkowski, Bertrand, binomials, integer    *)
(* sums, permutations). Every file of these directories that needs no other  *)
(* file of them needs this file, so that a fresh session (plain hol.ml)      *)
(* loads the same libraries first.                                           *)
(* In a session that already has them, every line below is a no-op.          *)
(* type_invention_error is cleared before each library: some library files   *)
(* need type invention.                                                      *)
(* Arithmetic priority: real.                                                *)
(* ========================================================================= *)

type_invention_error := false;;
needs "Multivariate/make_complex.ml";;
type_invention_error := false;;
needs "Multivariate/zeta_functional_equation.ml";;
type_invention_error := false;;
needs "Sieve/zeta_window.ml";;
type_invention_error := false;;
needs "ANT/numfield.ml";;
type_invention_error := false;;
needs "ANT/algebraic_numbers.ml";;
type_invention_error := false;;
needs "Library/rmatrix.ml";;
type_invention_error := false;;
needs "Library/rmatrix_cauchy_binet.ml";;
type_invention_error := false;;
needs "FLT/abvcompletion.ml";;
type_invention_error := false;;
needs "Algebra/field_modules.ml";;
needs "Algebra/pidmodules.ml";;
needs "Algebra/linear_groups.ml";;
needs "Algebra/matrix_modules.ml";;
needs "Algebra/linear_algebra.ml";;
needs "Algebra/algebras.ml";;
needs "Library/ringtheory.ml";;
needs "Library/grouptheory.ml";;
needs "Algebra/modules.ml";;
needs "Algebra/tensor.ml";;
needs "Algebra/localization.ml";;
needs "ANT/integral_primes.ml";;
needs "Algebra/integral_extensions.ml";;
type_invention_error := false;;
needs "ANT/prime_split.ml";;
type_invention_error := false;;
needs "ANT/number_field_places.ml";;
type_invention_error := false;;
needs "ANT/minkowski_theory.ml";;
type_invention_error := false;;
needs "ANT/dedekind_absolute.ml";;
type_invention_error := false;;
needs "Multivariate/measure.ml";;
type_invention_error := false;;
needs "100/bertrand.ml";;
type_invention_error := false;;
needs "Library/binomial.ml";;
type_invention_error := false;;
needs "Library/isum.ml";;
type_invention_error := false;;
needs "Library/permutations.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;
