(* ========================================================================= *)
(* The Weierstrass function of the lattice Z t + Z (t in the upper           *)
(* half-plane): the definition.                                              *)
(*                                                                           *)
(* The lattice points are mf_lat t (m,n) = m t + n, and                      *)
(*   wp t z = sum_{(m,n)} (1/(z - mf_lat t (m,n))^2 - 1/mf_lat t (m,n)^2),   *)
(* as an unordered sum over Z^2. Since inv(0) = 0, the term at (0,0) is      *)
(* 1/z^2. A family that is c at one index and 0 at all others has the sum c  *)
(* (USUMS_DELTA).                                                            *)
(* ========================================================================= *)
(* Pruned for this repository: 5 of the 112 theorems of this file are kept.  *)

needs "FLT/mf_structure.ml";;
let mf_weierstrass_saved_interface = !the_interface;;
prioritize_num();;
prioritize_real();;
prioritize_complex();;

(* ------------------------------------------------------------------------- *)
(* The lattice Z t + Z and the Weierstrass terms.                            *)
(* ------------------------------------------------------------------------- *)

let mf_lat = new_definition
 `mf_lat t (x:int#int) = Cx(real_of_int(FST x)) * t + Cx(real_of_int(SND x))`;;

let lattice = new_definition
 `lattice t = IMAGE (mf_lat t) (:int#int)`;;

let wpterm = new_definition
 `wpterm t z (x:int#int) =
   inv((z - mf_lat t x) pow 2) - inv(mf_lat t x pow 2)`;;

let wp = new_definition
 `wp t z = family_sum (:int#int) (wpterm t z)`;;

(* ------------------------------------------------------------------------- *)
(* The sum of a family with at most one nonzero term.                        *)
(* ------------------------------------------------------------------------- *)

let USUMS_DELTA = prove
 (`!a:A c:real^N. ((\x. if x = a then c else vec 0) family_sums c) (:A)`,
  REPEAT GEN_TAC THEN
  MP_TAC(ISPECL [`(:A)`; `{a:A}`; `\x:A. if x = a then c else vec 0:real^N`;
                 `c:real^N`] FAMILY_SUMS_SUPERSET) THEN
  ASM_SMT_TAC[FAMILY_SUMS_FINITE; FINITE_SING;
    VSUM_SING]);;

the_interface := mf_weierstrass_saved_interface;;
