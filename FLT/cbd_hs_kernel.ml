(* Pruned for this repository: none of the 38 theorems of this file is kept; *)
(* the file stays for what it loads and for the parser state that it sets.   *)

let cbd_hs_kernel_saved_tie = !type_invention_error;;
type_invention_error := false;;
needs "FLT/cbd_hs_defs.ml";;
type_invention_error := false;;
needs "FLT/haarmeasure.ml";;
needs "Multivariate/complexes.ml";;
type_invention_error := false;;
needs "Multivariate/family_sums.ml";;
type_invention_error := false;;
needs "FLT/measureproduct.ml";;
type_invention_error := false;;
needs "FLT/measurel2operator.ml";;
type_invention_error := false;;
needs "FLT/haarquotient.ml";;
type_invention_error := true;;

let cbd_hs_kernel_saved_interface = !the_interface;;
prioritize_int();;
prioritize_complex();;
prioritize_num();;
prioritize_real();;

the_interface := cbd_hs_kernel_saved_interface;;
type_invention_error := cbd_hs_kernel_saved_tie;;
