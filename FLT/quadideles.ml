(* Pruned for this repository: none of the 44 theorems of this file is kept; *)
(* the file stays for what it loads and for the parser state that it sets.   *)

(* The needs lines run with type_invention_error off: many files switch it   *)
(* on for their own text and leave it on, and some library files below do    *)
(* not load with it. The value on entry is put back.                         *)
let quadideles_saved_tie = !type_invention_error;;
type_invention_error := false;;
needs "FLT/cft_descent.ml";;
type_invention_error := false;;
needs "FLT/thetadatum.ml";;
type_invention_error := false;;
needs "FLT/idelenormone.ml";;
type_invention_error := quadideles_saved_tie;;

let quadideles_saved_interface = !the_interface;;
prioritize_int();;
prioritize_complex();;
prioritize_num();;
prioritize_real();;

the_interface := quadideles_saved_interface;;
