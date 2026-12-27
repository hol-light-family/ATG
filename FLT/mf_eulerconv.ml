(* Pruned for this repository: none of the 10 theorems of this file is kept; *)
(* the file stays for what it loads and for the parser state that it sets.   *)

needs "FLT/mf_weil.ml";;
let mf_eulerconv_saved_interface = !the_interface;;
prioritize_num();;
prioritize_real();;
prioritize_complex();;

the_interface := mf_eulerconv_saved_interface;;
