(* Pruned for this repository: none of the 54 theorems of this file is kept; *)
(* the file stays for what it loads and for the parser state that it sets.   *)

needs "FLT/mf_character.ml";;
needs "FLT/mf_heckealg.ml";;
let mf_heckechar_saved_interface = !the_interface;;
prioritize_num();;
prioritize_real();;
prioritize_complex();;

the_interface := mf_heckechar_saved_interface;;
