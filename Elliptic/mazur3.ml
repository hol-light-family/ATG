(* Pruned for this repository: none of the 22 theorems of this file is kept; *)
(* the file stays for what it loads and for the parser state that it sets.   *)

(* The common needs lines of the files on elliptic curves, and the priority  *)
(* wrapper below; see Elliptic/elliptic_base.ml.                             *)
needs "Elliptic/elliptic_base.ml";;

needs "Elliptic/mazur2.ml";;
needs "Elliptic/ecweil.ml";;

(* The caller's interface and flag are saved here and restored at the end of *)
(* the file. In between, real has priority and type_invention_error is on;   *)
(* prioritize_num() comes first, so that a symbol without a real instance    *)
(* (divides, coprime, gcd) takes num whatever the caller's priority.         *)
let ellport_mazur3_iface = !the_interface;;
let ellport_mazur3_tie = !type_invention_error;;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* The caller's interface and type_invention_error again.                    *)
the_interface := ellport_mazur3_iface;;
type_invention_error := ellport_mazur3_tie;;
