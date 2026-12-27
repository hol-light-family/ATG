(* Pruned for this repository: none of the 83 theorems of this file is kept; *)
(* the file stays for what it loads and for the parser state that it sets.   *)

(* type_invention_error is switched off before every needs line (many files  *)
(* switch it on for their own text and leave it on, and some library files   *)
(* below them do not load with it) and on after them; the value on entry is  *)
(* put back at the end. FLT/adelicpoissonsb.ml comes first (100/fourier.ml   *)
(* is in its chain and loads only early).                                    *)
let cbd_rs_parseval_saved_tie = !type_invention_error;;
type_invention_error := false;;
needs "FLT/adelicpoissonsb.ml";;
type_invention_error := false;;
needs "FLT/measureproduct.ml";;
type_invention_error := false;;
needs "Multivariate/family_sums.ml";;
type_invention_error := true;;

let cbd_rs_parseval_saved_interface = !the_interface;;
prioritize_int();;
prioritize_complex();;
prioritize_num();;
prioritize_real();;

(* ------------------------------------------------------------------------- *)
(* The end: the type abbreviation is removed, the interface and the value of *)
(* type_invention_error on entry are put back.                               *)
(* ------------------------------------------------------------------------- *)

the_interface := cbd_rs_parseval_saved_interface;;
type_invention_error := cbd_rs_parseval_saved_tie;;
