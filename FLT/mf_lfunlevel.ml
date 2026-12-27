(* Pruned for this repository: none of the 55 theorems of this file is kept; *)
(* the file stays for what it loads and for the parser state that it sets.   *)

needs "FLT/mf_eulerlevel.ml";;
needs "FLT/mf_lfunction.ml";;
let mf_lfunlevel_saved_interface = !the_interface;;
prioritize_num();;
prioritize_real();;
prioritize_complex();;

the_interface := mf_lfunlevel_saved_interface;;
