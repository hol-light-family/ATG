(* ========================================================================= *)
(* The group E(f) of a nonsingular Weierstrass curve over a field f: its     *)
(* carrier and operations, and it is abelian (VME_EC_GROUP). The curve has   *)
(* infinitely many points over an algebraically closed field                 *)
(* (VME_CURVE_INFINITE).                                                     *)
(* ========================================================================= *)
(* Pruned for this repository: 2 of the 78 theorems of this file are kept.   *)

(* The common needs lines of the files on elliptic curves, and the priority  *)
(* wrapper below; see Elliptic/elliptic_base.ml.                             *)
needs "Elliptic/elliptic_base.ml";;

needs "Elliptic/velu.ml";;

(* This file's body runs under prioritize_real() and type_invention_error := *)
(* true, with the caller's interface and flag saved here and restored at the *)
(* end of the file. prioritize_num() comes first, so that num has priority   *)
(* under real: a symbol without a real instance (divides, coprime, gcd)      *)
(* takes num whatever the caller's priority.                                 *)
let ellport_veluiso_iface = !the_interface;;
let ellport_veluiso_tie = !type_invention_error;;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* The group of E, and E(f) infinite for an algebraically closed f.          *)
(* ------------------------------------------------------------------------- *)

let VME_EC_GROUP = prove
 (`!f a1 a2 a3 a4 a6:A.
        field f /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        ~(ec_disc(f,a1,a2,a3,a4,a6) = ring_0 f)
        ==> group_carrier(ec_group(f,a1,a2,a3,a4,a6)) =
            ec_curve(f,a1,a2,a3,a4,a6) /\
            group_id(ec_group(f,a1,a2,a3,a4,a6)) = NONE /\
            group_inv(ec_group(f,a1,a2,a3,a4,a6)) = ec_neg(f,a1,a2,a3,a4,a6) /\
            group_mul(ec_group(f,a1,a2,a3,a4,a6)) = ec_add(f,a1,a2,a3,a4,a6) /\
            abelian_group(ec_group(f,a1,a2,a3,a4,a6))`,
  SIMP_TAC[EC_GROUP; EC_GROUP_NONSINGULAR; ec_nonsingular;
           ABELIAN_EC_GROUP]);;

let VME_CURVE_INFINITE = prove
 (`!f a1 a2 a3 a4 a6:A.
        algebraically_closed_field f /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f
        ==> INFINITE(ec_curve(f,a1,a2,a3,a4,a6))`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP ALGEBRAICALLY_CLOSED_FIELD_IMP_INFINITE) THEN
  REWRITE_TAC[INFINITE; CONTRAPOS_THM] THEN DISCH_TAC THEN
  MATCH_MP_TAC FINITE_SUBSET THEN
  EXISTS_TAC `IMAGE (\p:(A#A)option. FST(ec_coords p))
                    (ec_curve(f,a1,a2,a3,a4,a6))` THEN
  ASM_SIMP_TAC[FINITE_IMAGE; SUBSET; IN_IMAGE] THEN
  X_GEN_TAC `x:A` THEN DISCH_TAC THEN
  MP_TAC(SPEC_ALL EC_CURVE_ABOVE) THEN
  ASM_SMT_TAC[ec_coords; IN]);;

(* ------------------------------------------------------------------------- *)
(* Remove the type abbreviation.                                             *)
(* ------------------------------------------------------------------------- *)

(* The caller's interface and type_invention_error again.                    *)
the_interface := ellport_veluiso_iface;;
type_invention_error := ellport_veluiso_tie;;
