(* Pruned for this repository: none of the 64 theorems of this file is kept; *)
(* the file stays for what it loads and for the parser state that it sets.   *)

(* The needs lines run with type_invention_error off: many files switch it   *)
(* on for their own text and leave it on, and some library files below do    *)
(* not load with it. The value on entry is put back. thetasum.ml comes       *)
(* first (100/fourier.ml in its chain loads only early).                     *)
let thetaweylfinite_saved_tie = !type_invention_error;;
type_invention_error := false;;
needs "FLT/thetasum.ml";;
type_invention_error := false;;
needs "FLT/thetakernel.ml";;
type_invention_error := false;;
needs "FLT/weillattice.ml";;
type_invention_error := false;;
needs "FLT/weilfourier.ml";;
type_invention_error := false;;
needs "FLT/weilconst.ml";;
type_invention_error := false;;
needs "FLT/weilrep.ml";;
type_invention_error := false;;
needs "FLT/thetaplaces.ml";;
type_invention_error := false;;
needs "FLT/thetabounds.ml";;
type_invention_error := thetaweylfinite_saved_tie;;

let thetaweylfinite_saved_interface = !the_interface;;
prioritize_int();;
prioritize_complex();;
prioritize_num();;
prioritize_real();;

the_interface := thetaweylfinite_saved_interface;;
