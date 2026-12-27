(* Pruned for this repository: none of 136 theorems of this file is kept;    *)
(* the file stays for what it loads and for the parser state that it sets.   *)

needs "FLT/mf_level.ml";;
let mf_theta_saved_interface = !the_interface;;
prioritize_real();;
needs "100/fourier.ml";;
prioritize_num();;
prioritize_real();;
prioritize_complex();;

the_interface := mf_theta_saved_interface;;
