(* ========================================================================= *)
(* A link in the chain of loads: this file loads FLT/mf_structure.ml.        *)
(* ========================================================================= *)
(* Pruned for this repository: none of the 27 theorems of this file is kept. *)

needs "FLT/mf_structure.ml";;
let mf_gamma0_saved_interface = !the_interface;;
prioritize_num();;
prioritize_real();;
prioritize_complex();;

the_interface := mf_gamma0_saved_interface;;
