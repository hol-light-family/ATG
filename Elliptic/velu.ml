(* ========================================================================= *)
(* The coordinates of an affine point of an elliptic curve: ec_coords takes  *)
(* SOME(x,y) to (x,y).                                                       *)
(* ========================================================================= *)
(* Pruned for this repository: 1 of the 111 theorems of this file is kept.   *)

(* The common needs lines of the files on elliptic curves, and the priority  *)
(* wrapper below; see Elliptic/elliptic_base.ml.                             *)
needs "Elliptic/elliptic_base.ml";;

needs "Elliptic/ecdivisor.ml";;

(* This file's body runs under prioritize_real() and type_invention_error := *)
(* true, with the caller's interface and flag saved here and restored at the *)
(* end of the file. prioritize_num() comes first, so that num has priority   *)
(* under real: a symbol without a real instance (divides, coprime, gcd)      *)
(* takes num whatever the caller's priority.                                 *)
let ellport_velu_iface = !the_interface;;
let ellport_velu_tie = !type_invention_error;;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* The coordinates of an affine point.                                       *)

let ec_coords = define
 `ec_coords (SOME(p:A#A)) = p`;;

(* The caller's interface and type_invention_error again.                    *)
the_interface := ellport_velu_iface;;
type_invention_error := ellport_velu_tie;;
