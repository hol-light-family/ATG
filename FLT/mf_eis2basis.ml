(* Pruned for this repository: none of the 82 theorems of this file is kept; *)
(* the file stays for what it loads and for the parser state that it sets.   *)

needs "FLT/mf_eis2char.ml";;
let mf_eis2basis_saved_interface = !the_interface;;
prioritize_num();;
prioritize_real();;
prioritize_complex();;

the_interface := mf_eis2basis_saved_interface;;
