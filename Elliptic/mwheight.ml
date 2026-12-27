(* ========================================================================= *)
(* A cancellation law in an abelian group: (x * y) * x^-1 = y.               *)
(* ========================================================================= *)
(* Pruned for this repository: 1 of the 2 theorems of this file is kept.     *)

(* The common needs lines of the files on elliptic curves, and the priority  *)
(* wrapper below; see Elliptic/elliptic_base.ml.                             *)
needs "Elliptic/elliptic_base.ml";;

needs "Elliptic/eds.ml";;

(* This file's body runs under prioritize_real() and type_invention_error := *)
(* true, with the caller's interface and flag saved here and restored at the *)
(* end of the file. prioritize_num() comes first, so that num has priority   *)
(* under real: a symbol without a real instance (divides, coprime, gcd)      *)
(* takes num whatever the caller's priority.                                 *)
let ellport_mwheight_iface = !the_interface;;
let ellport_mwheight_tie = !type_invention_error;;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

let ABELIAN_GROUP_MUL_INV_CANCEL = prove
 (`!G x y:A.
        abelian_group G /\ x IN group_carrier G /\ y IN group_carrier G
        ==> group_mul G (group_mul G x y) (group_inv G x) = y`,
  ASM_SMT_TAC[abelian_group; GROUP_MUL_ASSOC; GROUP_INV; GROUP_MUL_RINV;
    GROUP_MUL_RID]);;

(* The caller's interface and type_invention_error again.                    *)
the_interface := ellport_mwheight_iface;;
type_invention_error := ellport_mwheight_tie;;
