(* Pruned for this repository: none of the 8 theorems of this file is kept;  *)
(* the file stays for what it loads and for the parser state that it sets.   *)

needs "FLT/mf_gamma02.ml";;
needs "FLT/mf_newform_late.ml";;

let mf_newform_level_saved_interface = !the_interface;;
prioritize_num();;
prioritize_real();;
prioritize_complex();;

the_interface := mf_newform_level_saved_interface;;
