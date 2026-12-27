(* ========================================================================= *)
(* A property of the elements of an infinite group that is closed under      *)
(* multiplication and holds for all but finitely many elements holds for     *)
(* every element (DLD_GROUP_COFINITE).                                       *)
(* ========================================================================= *)
(* Pruned for this repository: 1 of the 41 theorems of this file is kept.    *)

(* The common needs lines of the files on elliptic curves, and the priority  *)
(* wrapper below; see Elliptic/elliptic_base.ml.                             *)
needs "Elliptic/elliptic_base.ml";;

needs "Elliptic/kohel.ml";;

(* This file's body runs under prioritize_real() and type_invention_error := *)
(* true, with the caller's interface and flag saved here and restored at the *)
(* end of the file. prioritize_num() comes first, so that num has priority   *)
(* under real: a symbol without a real instance (divides, coprime, gcd)      *)
(* takes num whatever the caller's priority.                                 *)
let ellport_ecdual_iface = !the_interface;;
let ellport_ecdual_tie = !type_invention_error;;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* A property closed under multiplication that holds for all but finitely  *)
(* many elements of an infinite group holds everywhere: x = (x y^-1) y for *)
(* any y such that neither y nor x y^-1 is one of the finitely many bad    *)
(* elements.                                                               *)

let DLD_GROUP_COFINITE = prove
 (`!G (P:A->bool).
        INFINITE(group_carrier G) /\
        FINITE {x | x IN group_carrier G /\ ~P x} /\
        (!x y. x IN group_carrier G /\ y IN group_carrier G /\ P x /\ P y
               ==> P(group_mul G x y))
        ==> !x. x IN group_carrier G ==> P x`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN X_GEN_TAC `x:A` THEN DISCH_TAC THEN
  MP_TAC(ISPECL
   [`group_carrier G:A->bool`;
    `{x | x IN group_carrier G /\ ~(P:A->bool) x} UNION
     IMAGE (\b. group_mul G (group_inv G b) (x:A))
           {x | x IN group_carrier G /\ ~(P:A->bool) x}`]
    INFINITE_AVOID_FINITE) THEN
  ASM_SMT_TAC[FINITE_UNION; FINITE_IMAGE; IN_IMAGE; GROUP_MUL; GROUP_INV;
    GROUP_INV_INV; GROUP_MUL_ASSOC; GROUP_MUL_LINV; GROUP_MUL_RID]);;

(* ------------------------------------------------------------------------- *)
(* Remove the type abbreviation.                                             *)
(* ------------------------------------------------------------------------- *)

(* The caller's interface and type_invention_error again.                    *)
the_interface := ellport_ecdual_iface;;
type_invention_error := ellport_ecdual_tie;;
