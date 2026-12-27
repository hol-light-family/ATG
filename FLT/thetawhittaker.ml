(* Pruned for this repository: none of the 72 theorems of this file is kept; *)
(* the file stays for what it loads and for the parser state that it sets.   *)

(* The needs line runs with type_invention_error off: many files switch it   *)
(* on for their own text and leave it on, and some library files below do    *)
(* not load with it. The value on entry is put back. thetalift.ml brings     *)
(* thetasum.ml (first in its chain), thetaaverage.ml and quadideles.ml.      *)
let thetawhittaker_saved_tie = !type_invention_error;;
type_invention_error := false;;
needs "FLT/thetalift.ml";;
type_invention_error := thetawhittaker_saved_tie;;

let thetawhittaker_saved_interface = !the_interface;;
prioritize_int();;
prioritize_complex();;
prioritize_num();;
prioritize_real();;

the_interface := thetawhittaker_saved_interface;;
