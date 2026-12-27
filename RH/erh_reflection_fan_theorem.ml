(* ========================================================================= *)
(* The integer splitting theorem (A partition into angular sectors, ERH      *)
(* paper) for every number field, from the binary splits                     *)
(* (RH/erh_reflection_fan_binary.ml) composed along the search tree of a     *)
(* fan (RH/erh_reflection_fan_compose.ml). General version of                *)
(* RH/rh_reflection_fan_theorem.ml (K = Q there).                            *)
(*                                                                           *)
(*   ERH_FAN_SPLITTING        the splitting theorem                          *)
(*                                                                           *)
(* Encoding: as in RH/erh_reflection_fan_splitting.ml. The theorem has the   *)
(* binders (aty:A->bool) (kty:K->bool) (lty:L->bool): for every number field *)
(* k:A ring and all Q beyond a constant, the splitting statement             *)
(* erh_fan_splitting k Q kty lty. The statement does not use aty (it carries *)
(* the type A of the fields). The theorem holds for all types A of the       *)
(* number fields and all phantom cold price types (:K) (:L) of rh_birth_can  *)
(* (the theorems that use it instantiate them).                              *)
(* Arithmetic priority: real.                                                *)
(* ========================================================================= *)

type_invention_error := false;;
needs "RH/erh_reflection_fan_splitting.ml";;
needs "RH/erh_reflection_fan_compose.ml";;
needs "RH/erh_reflection_fan_binary.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

let ERH_FAN_SPLITTING = prove
 (`!(aty:A->bool) (kty:K->bool) (lty:L->bool).
    !k:A ring. number_field k
               ==> ?C. !Q. C <= Q ==> erh_fan_splitting k Q kty lty`,
  REPEAT GEN_TAC THEN
  DISCH_TAC THEN
  MP_TAC(SPEC_ALL ERH_FAN_BINARY) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_TAC `C:real`) THEN
  EXISTS_TAC `max (&10000) C` THEN
  ASM_SMT_TAC[ERH_FAN_SPLITTING_OF_BINARY]);;
