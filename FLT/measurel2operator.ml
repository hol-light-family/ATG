(* Pruned for this repository: none of the 31 theorems of this file is kept; *)
(* the file stays for what it loads and for the parser state that it sets.   *)

needs "FLT/measurel2hilbert.ml";;

let measurel2operator_saved_interface = !the_interface;;
prioritize_real();;

the_interface := measurel2operator_saved_interface;;
