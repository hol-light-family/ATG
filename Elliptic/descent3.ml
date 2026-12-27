(* ========================================================================= *)
(* Membership in the set of points of an elliptic curve: x IN ec_curve E is  *)
(* ec_curve E x (IN_EC_CURVE).                                               *)
(* ========================================================================= *)
(* Pruned for this repository: 1 of the 43 theorems of this file is kept.    *)

(* The common needs lines of the files on elliptic curves, and the priority  *)
(* wrapper below; see Elliptic/elliptic_base.ml.                             *)
needs "Elliptic/elliptic_base.ml";;

needs "Elliptic/posdef.ml";;
needs "ANT/fingen_group.ml";;

(* This file's body runs under prioritize_real() and type_invention_error := *)
(* true, with the caller's interface and flag saved here and restored at the *)
(* end of the file. prioritize_num() comes first, so that num has priority   *)
(* under real: a symbol without a real instance (divides, coprime, gcd)      *)
(* takes num whatever the caller's priority.                                 *)
let ellport_descent3_iface = !the_interface;;
let ellport_descent3_tie = !type_invention_error;;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

let IN_EC_CURVE = prove
 (`!E (x:(A#A)option). x IN ec_curve E <=> ec_curve E x`,
  REWRITE_TAC[IN]);;

(* The caller's interface and type_invention_error again.                    *)
the_interface := ellport_descent3_iface;;
type_invention_error := ellport_descent3_tie;;
