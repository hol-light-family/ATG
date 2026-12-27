(* Pruned for this repository: none of the 14 theorems of this file is kept; *)
(* the file stays for what it loads and for the parser state that it sets.   *)

(* The needs lines run with type_invention_error off: many files switch it   *)
(* on for their own text and leave it on, and some library files below do    *)
(* not load with it. The value on entry is put back.                         *)
let thetadatum_saved_tie = !type_invention_error;;
type_invention_error := false;;
needs "FLT/heckechar.ml";;
type_invention_error := false;;
needs "FLT/adelicfourier.ml";;
type_invention_error := false;;
needs "FLT/adelicgl2.ml";;
type_invention_error := false;;
needs "FLT/tatelocal_fourier.ml";;
type_invention_error := false;;
needs "FLT/mf_analysis.ml";;
type_invention_error := false;;
needs "Algebra/linear_groups.ml";;
needs "Multivariate/profinite_groups.ml";;
type_invention_error := thetadatum_saved_tie;;

let thetadatum_saved_interface = !the_interface;;
prioritize_int();;
prioritize_complex();;
prioritize_num();;
prioritize_real();;

the_interface := thetadatum_saved_interface;;
