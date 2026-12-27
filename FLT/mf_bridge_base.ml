(* Pruned for this repository: none of the 32 theorems of this file is kept; *)
(* the file stays for what it loads and for the parser state that it sets.   *)

needs "FLT/mf_heckechar.ml";;
needs "Modular/congruence_forms.ml";;
needs "Modular/hecke_level.ml";;
needs "FLT/mf_dictionary.ml";;

let mf_bridge_base_saved_interface = !the_interface;;
prioritize_num();;
prioritize_real();;
prioritize_complex();;

the_interface := mf_bridge_base_saved_interface;;
