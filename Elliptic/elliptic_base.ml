(* ========================================================================= *)
(* The base of the Elliptic development.                                     *)
(*                                                                           *)
(* Each file's first code line loads this file. Its needs lines are the      *)
(* files that the development stands on, loaded with type_invention_error    *)
(* off and the flag restored: first Library/fieldtheory.ml, EC/misc.ml,      *)
(* Library/floor.ml and ANT/make.ml, then files of ANT/, Algebra/, FLT/ and  *)
(* Library/, and, as explicit needs lines, files which the closure above     *)
(* already holds: Multivariate/transcendentals.ml, Library/integer.ml,       *)
(* Library/primitive.ml, Library/multiplicative.ml, ANT/classgroup_group.ml, *)
(* ANT/infinite_places.ml, ANT/minkowski_theory.ml and                       *)
(* ANT/valuation_rank_one.ml.                                                *)
(*                                                                           *)
(* Each file's body runs under prioritize_real() and type_invention_error := *)
(* true, set after the file's top block of loads and restored at its end     *)
(* with the caller's interface and flag saved before, with prioritize_num()  *)
(* just before prioritize_real(), so that symbols without a real instance    *)
(* (divides, coprime, gcd) take num whatever the caller's priority.          *)
(* ========================================================================= *)

let elliptic_base_tie = !type_invention_error;;
type_invention_error := false;;
needs "Library/fieldtheory.ml";;
needs "EC/misc.ml";;

needs "Library/floor.ml";;
needs "ANT/make.ml";;
needs "ANT/valuation_residue.ml";;
needs "FLT/infgalois.ml";;
needs "ANT/ideal_norm.ml";;
needs "Algebra/linear_groups.ml";;
needs "Algebra/completion.ml";;
needs "FLT/profinite.ml";;
needs "Library/ringtheory.ml";;
needs "Library/grouptheory.ml";;
needs "Library/ring_groups.ml";;
needs "Algebra/modules.ml";;
needs "ANT/ideal_arith.ml";;
needs "Algebra/localization.ml";;
needs "Algebra/tensor.ml";;
needs "Algebra/vectorspaces.ml";;
needs "Library/ring_det.ml";;
needs "Algebra/algebras.ml";;
needs "Algebra/cup_products.ml";;
needs "FLT/contcohomology.ml";;
needs "Algebra/matrix_modules.ml";;
needs "FLT/localfield.ml";;
needs "ANT/cyclotomic_galois.ml";;
needs "ANT/cyclotomic_frobenius.ml";;
needs "ANT/cyclotomic_character.ml";;
needs "Library/galois.ml";;
needs "Algebra/linear_algebra.ml";;
needs "ANT/unramified_outside.ml";;
needs "ANT/cyclotomic_split.ml";;
needs "Algebra/cup_products.ml";;
needs "Algebra/tate_cohomology.ml";;
needs "Multivariate/transcendentals.ml";;
needs "Library/integer.ml";;
needs "Library/primitive.ml";;
needs "Library/multiplicative.ml";;
needs "ANT/classgroup_group.ml";;
needs "ANT/infinite_places.ml";;
needs "ANT/minkowski_theory.ml";;
needs "ANT/valuation_rank_one.ml";;
type_invention_error := elliptic_base_tie;;
