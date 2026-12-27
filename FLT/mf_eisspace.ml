(* Pruned for this repository: none of the 26 theorems of this file is kept; *)
(* the file stays for what it loads and for the parser state that it sets.   *)

needs "FLT/mf_eischar.ml";;
let mf_eisspace_saved_interface = !the_interface;;
prioritize_num();;
prioritize_real();;
prioritize_complex();;

the_interface := mf_eisspace_saved_interface;;
