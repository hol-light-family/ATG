(* ========================================================================= *)
(* A link in the chain of loads: this file loads FLT/mf_newform_level.ml and *)
(* Algebra/tate_cohomology.ml.                                               *)
(* ========================================================================= *)
(* Pruned for this repository: none of the 30 theorems of this file is kept. *)

needs "FLT/mf_newform_level.ml";;
needs "Algebra/tate_cohomology.ml";;
let mf_poincare_saved_interface = !the_interface;;
prioritize_num();;
prioritize_real();;
prioritize_complex();;

the_interface := mf_poincare_saved_interface;;
