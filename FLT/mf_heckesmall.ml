(* Pruned for this repository: none of the 3 theorems of this file is kept;  *)
(* the file stays for what it loads and for the parser state that it sets.   *)

needs "FLT/mf_eulerconv.ml";;
let mf_heckesmall_saved_interface = !the_interface;;
prioritize_num();;
prioritize_real();;
prioritize_complex();;

the_interface := mf_heckesmall_saved_interface;;
