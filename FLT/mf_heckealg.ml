(* Pruned for this repository: none of the 28 theorems of this file is kept; *)
(* the file stays for what it loads and for the parser state that it sets.   *)

needs "FLT/mf_ramanujan.ml";;
needs "FLT/mf_level.ml";;
let mf_heckealg_saved_interface = !the_interface;;
prioritize_num();;
prioritize_real();;
prioritize_complex();;

the_interface := mf_heckealg_saved_interface;;
