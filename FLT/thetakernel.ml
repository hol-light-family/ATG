(* Pruned for this repository: none of the 22 theorems of this file is kept; *)
(* the file stays for what it loads and for the parser state that it sets.   *)

let thetakernel_saved_tie = !type_invention_error;;
type_invention_error := false;;
needs "FLT/thetadatum.ml";;
type_invention_error := false;;
needs "FLT/weildatum.ml";;
type_invention_error := false;;
needs "FLT/infinite_adele_mixed.ml";;
type_invention_error := false;;
needs "FLT/heckechar.ml";;
needs "FLT/adele_galois.ml";;
type_invention_error := false;;
needs "FLT/adelic_height.ml";;
type_invention_error := false;;
needs "FLT/adelicfourier.ml";;
type_invention_error := thetakernel_saved_tie;;

let thetakernel_saved_interface = !the_interface;;
prioritize_int();;
prioritize_complex();;
prioritize_num();;
prioritize_real();;

the_interface := thetakernel_saved_interface;;
