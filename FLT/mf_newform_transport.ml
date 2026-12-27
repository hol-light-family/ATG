(* Pruned for this repository: none of the 77 theorems of this file is kept; *)
(* the file stays for what it loads and for the parser state that it sets.   *)

needs "FLT/mf_newform_tools.ml";;
needs "Modular/newform_basis.ml";;
needs "FLT/mf_bridge_base.ml";;

let mf_newform_transport_saved_interface = !the_interface;;
prioritize_num();;
prioritize_real();;
prioritize_complex();;

the_interface := mf_newform_transport_saved_interface;;
