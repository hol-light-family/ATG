(* Pruned for this repository: none of the 46 theorems of this file is kept; *)
(* the file stays for what it loads and for the parser state that it sets.   *)

needs "FLT/mf_lseries.ml";;
let mf_lfunction_saved_interface = !the_interface;;
prioritize_num();;
prioritize_real();;
prioritize_complex();;

the_interface := mf_lfunction_saved_interface;;
