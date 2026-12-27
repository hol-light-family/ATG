(* ========================================================================= *)
(* The modular invariant j minus 1728 in terms of E_6 and the discriminant.  *)
(*                                                                           *)
(*   KLEIN_J_SUB_1728: on the upper half-plane j - 1728 = E_6^2 / Delta,     *)
(*     where j is klein_j of Modular/klein_j.ml, E_6 is eisenstein_e 6 and   *)
(*     Delta is modular_discriminant.                                        *)
(*                                                                           *)
(* Method. By definition j = E_4^3 / Delta, and 1728 Delta = E_4^3 - E_6^2   *)
(* (MODULAR_DISCRIMINANT_EISENSTEIN_E of Modular/level_one.ml); Delta has no *)
(* zeros in the upper half-plane (MODULAR_DISCRIMINANT_NONZERO).             *)
(* ========================================================================= *)
(* Pruned for this repository: 1 of the 32 theorems of this file is kept.    *)

needs "Modular/klein_j.ml";;
needs "Modular/level_one.ml";;
needs "Algebra/matrix_modules.ml";;

prioritize_num();;
prioritize_real();;
prioritize_complex();;

(* ------------------------------------------------------------------------- *)
(* On the upper half-plane j - 1728 = E_6^2 / Delta.                         *)
(* ------------------------------------------------------------------------- *)

let KLEIN_J_SUB_1728 = prove
 (`!z. z IN upper_halfplane
       ==> klein_j z - Cx(&1728) =
           eisenstein_e 6 z pow 2 / modular_discriminant z`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[klein_j] THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP MODULAR_DISCRIMINANT_EISENSTEIN_E) THEN
  SUBGOAL_THEN `~(modular_discriminant z = Cx(&0))` MP_TAC THENL
   [ASM_SIMP_TAC[MODULAR_DISCRIMINANT_NONZERO];
    CONV_TAC COMPLEX_FIELD]);;
