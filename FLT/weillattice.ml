(* Pruned for this repository: none of the 62 theorems of this file is kept; *)
(* the file stays for what it loads and for the parser state that it sets.   *)

(* The needs line runs with type_invention_error off: many files switch it   *)
(* on for their own text and leave it on, and some library files below do    *)
(* not load with it. The value on entry is put back.                         *)
let weillattice_saved_tie = !type_invention_error;;
type_invention_error := false;;
needs "FLT/weildatum.ml";;
type_invention_error := weillattice_saved_tie;;

let weillattice_saved_interface = !the_interface;;
prioritize_int();;
prioritize_complex();;
prioritize_num();;
prioritize_real();;

the_interface := weillattice_saved_interface;;
