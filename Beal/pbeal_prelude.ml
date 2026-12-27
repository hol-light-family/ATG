(* ========================================================================= *)
(* Beal's conjecture: common prerequisites.                                  *)
(*                                                                           *)
(* Purpose: the files of Beal/ start with needs "Beal/pbeal_prelude.ml", so  *)
(* that all of them parse and prove against the same context.                *)
(*                                                                           *)
(* Contents: Tensor/lib_prelude.ml (the context of the files of Tensor/, on  *)
(* which the analytic stages of this development build); the number theory   *)
(* used by the elementary stage: Library/integer.ml, Library/primitive.ml,   *)
(* Library/pythagorean.ml (FERMAT_QUARTIC, FLT4), Baker/flt3.ml (Eisenstein  *)
(* integers as imag_quadratic_integers 3, FLT3_INT) and Baker/lebesgue.ml    *)
(* (Gaussian integers as imag_quadratic_integers 1).                         *)
(*                                                                           *)
(* The paper cited in the files Beal/pbeal_*.ml: "Beal's conjecture and      *)
(* primes of order three" (github.com/openai/math, preprint of 14 December   *)
(* 2026), with "Absolute spectral height inequalities on the projective      *)
(* line" for the height inequality it uses.                                  *)
(* ========================================================================= *)

(* type_invention_error is cleared before each file, as in Tensor/lib_prelude.ml: *)
(* some library files set it and others need it clear.                        *)

type_invention_error := false;;
needs "Tensor/lib_prelude.ml";;
type_invention_error := false;;
needs "Library/integer.ml";;
type_invention_error := false;;
needs "Library/primitive.ml";;
type_invention_error := false;;
needs "Library/pythagorean.ml";;
type_invention_error := false;;
needs "Baker/flt3.ml";;
type_invention_error := false;;
needs "Baker/lebesgue.ml";;
prioritize_real();;
prioritize_num();;
type_invention_error := true;;
