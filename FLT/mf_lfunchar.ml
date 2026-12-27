(* Pruned for this repository: none of the 19 theorems of this file is kept; *)
(* the file stays for what it loads and for the parser state that it sets.   *)

needs "FLT/mf_newform_transport.ml";;
needs "FLT/mf_lfunlevel.ml";;
let mf_lfunchar_saved_interface = !the_interface;;
prioritize_num();;
prioritize_real();;
prioritize_complex();;

the_interface := mf_lfunchar_saved_interface;;
