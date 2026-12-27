(* ========================================================================= *)
(* Langlands-Tunnell at 3, the dihedral form by a theta series: a general    *)
(* lemma on involutions (no theta notion).                                   *)
(*                                                                           *)
(* TLVL_INVOLUTION_SECTION: a fixed point free involution of a set has a     *)
(* section, a set with exactly one point of each orbit.                      *)
(*                                                                           *)
(* Loading: the nine needs lines below in this order; the file sets its      *)
(* numeral priorities and restores the interface at its end.                 *)
(* ========================================================================= *)
(* Pruned for this repository: 1 of the 45 theorems of this file is kept.    *)

(* ------------------------------------------------------------------------- *)
(* The needs lines run with type_invention_error off: many files switch it   *)
(* on for their own text and leave it on, and some library files below do    *)
(* not load with it. The value on entry is put back.                         *)
(* ------------------------------------------------------------------------- *)

let thetalevel_saved_tie = !type_invention_error;;
type_invention_error := false;;
needs "FLT/thetakernel.ml";;
type_invention_error := false;;
needs "FLT/weilfourier.ml";;
type_invention_error := false;;
needs "FLT/weilconst.ml";;
type_invention_error := false;;
needs "FLT/weilrep.ml";;
type_invention_error := false;;
needs "FLT/weilvectors.ml";;
type_invention_error := false;;
needs "FLT/weilplaces.ml";;
type_invention_error := false;;
needs "FLT/thetaplaces.ml";;
type_invention_error := false;;
needs "FLT/thetainfinite.ml";;
type_invention_error := false;;
needs "FLT/thetaaction.ml";;
type_invention_error := thetalevel_saved_tie;;

let thetalevel_saved_interface = !the_interface;;
prioritize_int();;
prioritize_complex();;
prioritize_num();;
prioritize_real();;

(* ------------------------------------------------------------------------- *)
(* General lemmas.                                                           *)
(* ------------------------------------------------------------------------- *)

(* A fixed point free involution of a set has a section, a set with exactly  *)
(* one point of each orbit (INVOLUTION_SECTION_NOFIXPOINTS, ANT/algmisc.ml). *)
let TLVL_INVOLUTION_SECTION = prove
 (`!(c:A->A) s.
        (!x. x IN s ==> c x IN s /\ c(c x) = x /\ ~(c x = x))
        ==> ?t. !x. x IN s ==> (c x IN t <=> ~(x IN t))`,
  ASM_SMT_TAC[INVOLUTION_SECTION_NOFIXPOINTS]);;

the_interface := thetalevel_saved_interface;;
