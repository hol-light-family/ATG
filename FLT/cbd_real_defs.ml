(* Pruned for this repository: none of the 9 theorems of this file is kept;  *)
(* the file stays for what it loads and for the parser state that it sets.   *)

let cbd_real_defs_saved_tie = !type_invention_error;;
type_invention_error := false;;
needs "FLT/archorbsplit.ml";;
type_invention_error := false;;
needs "FLT/archsplitmatch.ml";;
type_invention_error := false;;
needs "Multivariate/measure.ml";;
needs "Multivariate/realanalysis.ml";;
needs "Multivariate/transcendentals.ml";;
needs "Multivariate/cauchy.ml";;
needs "Multivariate/gamma.ml";;
needs "Multivariate/complex_ring.ml";;
needs "Algebra/linear_groups.ml";;
needs "FLT/mf_newform_level.ml";;
needs "Library/integer.ml";;
needs "Multivariate/moretop.ml";;
needs "Multivariate/lpspaces.ml";;
needs "FLT/archwhitney.ml";;

type_invention_error := cbd_real_defs_saved_tie;;

let cbd_real_defs_saved_interface = !the_interface;;
prioritize_int();;
prioritize_complex();;
prioritize_num();;
prioritize_real();;

the_interface := cbd_real_defs_saved_interface;;
