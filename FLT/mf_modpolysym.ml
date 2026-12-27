(* Pruned for this repository: none of the 18 theorems of this file is kept; *)
(* the file stays for what it loads and for the parser state that it sets.   *)

needs "FLT/mf_cpolyfun.ml";;
needs "FLT/mf_modpolymin.ml";;
let mf_modpolysym_saved_interface = !the_interface;;
prioritize_num();;
prioritize_real();;
prioritize_complex();;

the_interface := mf_modpolysym_saved_interface;;
