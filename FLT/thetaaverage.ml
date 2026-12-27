(* Pruned for this repository: none of the 58 theorems of this file is kept; *)
(* the file stays for what it loads and for the parser state that it sets.   *)

(* The needs lines run with type_invention_error off: many files switch it   *)
(* on for their own text and leave it on, and some library files below do    *)
(* not load with it. The value on entry is put back.                         *)
let thetaaverage_saved_tie = !type_invention_error;;
type_invention_error := false;;
needs "FLT/idelefundomain.ml";;
type_invention_error := false;;
needs "FLT/haarquotient.ml";;
type_invention_error := false;;
needs "FLT/thetadatum.ml";;
type_invention_error := false;;
needs "FLT/measureconv.ml";;
type_invention_error := false;;
needs "FLT/quadideles.ml";;
type_invention_error := thetaaverage_saved_tie;;

let thetaaverage_saved_interface = !the_interface;;
prioritize_int();;
prioritize_complex();;
prioritize_num();;
prioritize_real();;

(* ------------------------------------------------------------------------- *)
(* Dominated convergence for the average: class functions with a common      *)
(* bound that converge pointwise on the ideles of norm 1                     *)
(* (MEASURE_DOMINATED_CONVERGENCE, FLT/measureconv.ml).                      *)
(* ------------------------------------------------------------------------- *)

the_interface := thetaaverage_saved_interface;;
