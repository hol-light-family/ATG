(* Pruned for this repository: none of the 5 theorems of this file is kept;  *)
(* the file stays for what it loads and for the parser state that it sets.   *)

let cbd_hs_defs_saved_tie = !type_invention_error;;
type_invention_error := false;;
needs "FLT/measurespace.ml";;
type_invention_error := false;;
needs "Multivariate/complexes.ml";;
type_invention_error := true;;

let cbd_hs_defs_saved_interface = !the_interface;;
prioritize_int();;
prioritize_complex();;
prioritize_num();;
prioritize_real();;

the_interface := cbd_hs_defs_saved_interface;;
type_invention_error := cbd_hs_defs_saved_tie;;
