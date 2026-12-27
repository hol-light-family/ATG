(* Pruned for this repository: none of the 23 theorems of this file is kept; *)
(* the file stays for what it loads and for the parser state that it sets.   *)

needs "FLT/mf_eis2basis.ml";;
let mf_eishecke_saved_interface = !the_interface;;
prioritize_num();;
prioritize_real();;
prioritize_complex();;

the_interface := mf_eishecke_saved_interface;;
