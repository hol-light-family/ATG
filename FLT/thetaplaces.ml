(* Pruned for this repository: none of the 41 theorems of this file is kept; *)
(* the file stays for what it loads and for the parser state that it sets.   *)

(* The needs lines run with type_invention_error off: many files switch it   *)
(* on for their own text and leave it on, and some library files below do    *)
(* not load with it. The value on entry is put back.                         *)
let thetaplaces_saved_tie = !type_invention_error;;
type_invention_error := false;;
needs "FLT/thetakernel.ml";;
type_invention_error := false;;
needs "FLT/weilfibre.ml";;
type_invention_error := false;;
needs "FLT/weilplaces.ml";;
type_invention_error := thetaplaces_saved_tie;;

let thetaplaces_saved_interface = !the_interface;;
prioritize_int();;
prioritize_complex();;
prioritize_num();;
prioritize_real();;

the_interface := thetaplaces_saved_interface;;
