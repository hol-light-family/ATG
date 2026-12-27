(* ========================================================================= *)
(* The integer splitting theorem (A partition into angular sectors, ERH      *)
(* paper), from the binary splits (RH/rh_reflection_fan_binary.ml)           *)
(* composed along the search tree of a fan                                   *)
(* (RH/rh_reflection_fan_compose.ml).                                        *)
(*                                                                           *)
(*   RH_FAN_SPLITTING        the splitting theorem                           *)
(*                                                                           *)
(* Encoding: as in RH/rh_reflection_fan_splitting.ml. With K = Q the         *)
(* splitting theorem is the statement of the theorem itself (no constant     *)
(* names it): for all Q beyond a constant, rh_fan_splitting Q kty lty. It    *)
(* holds for all phantom cold price types (:K) (:L) of rh_birth_can (the     *)
(* theorems that use it instantiate them, e.g. at (:A) and (:int)).          *)
(* Arithmetic priority: real.                                                *)
(* ========================================================================= *)

type_invention_error := false;;
needs "RH/rh_reflection_fan_splitting.ml";;
needs "RH/rh_reflection_fan_compose.ml";;
needs "RH/rh_reflection_fan_binary.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

let RH_FAN_SPLITTING = prove
 (`!(kty:K->bool) (lty:L->bool).
    ?C. !Q. C <= Q ==> rh_fan_splitting Q kty lty`,
  REPEAT GEN_TAC THEN
  X_CHOOSE_TAC `C:real`
   (SPEC_ALL RH_FAN_BINARY) THEN
  EXISTS_TAC `max (&10000) C` THEN
  ASM_SIMP_TAC[REAL_MAX_LE; RH_FAN_SPLITTING_OF_BINARY]);;
