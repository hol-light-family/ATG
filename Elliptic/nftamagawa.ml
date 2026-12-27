(* Pruned for this repository: none of the 90 theorems of this file is kept; *)
(* the file stays for what it loads.                                         *)

(* The common needs lines of the files on elliptic curves, and the priority  *)
(* wrapper below; see Elliptic/elliptic_base.ml.                             *)
needs "Elliptic/elliptic_base.ml";;

needs "Elliptic/nftate.ml";;

(* This file's body runs under prioritize_real() and type_invention_error := *)
(* true, with the caller's interface and flag saved here and restored at the *)
(* end of the file. prioritize_num() comes first, so that num has priority   *)
(* under real: a symbol without a real instance (divides, coprime, gcd)      *)
(* takes num whatever the caller's priority.                                 *)
let ellport_nftamagawa_iface = !the_interface;;
let ellport_nftamagawa_tie = !type_invention_error;;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* The caller's interface and type_invention_error again.                    *)
the_interface := ellport_nftamagawa_iface;;
type_invention_error := ellport_nftamagawa_tie;;
