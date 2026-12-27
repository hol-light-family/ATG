(* ========================================================================= *)
(* The phase law and the envelope law, unconditionally: both are theorems    *)
(* of the files loaded here; this file binds no name.                        *)
(*                                                                           *)
(* Encoding (RH/rh_pressure_mask_theorem.ml, RH/rh_pressure_tag_law.ml,      *)
(* RH/rh_pressure_exchange_law.ml).                                          *)
(*  - The phase law is RH_LOCAL_DATA_PHASE_LAW of                            *)
(*    RH/rh_pressure_tag_proof.ml; the envelope law is                       *)
(*    RH_LOCAL_DATA_ENVELOPE of RH/rh_pressure_exchange_envelope.ml. Each    *)
(*    states its law itself (no constant names it). Both have free type      *)
(*    variables A (coefficients) and B (field), so INST_TYPE gives every     *)
(*    instance.                                                              *)
(*                                                                           *)
(* Overload priority: prioritize_real (stated in the preamble).              *)
(* ========================================================================= *)

type_invention_error := false;;
needs "RH/rh_pressure_mask_theorem.ml";;
needs "RH/rh_pressure_tag_law.ml";;
needs "RH/rh_pressure_exchange_law.ml";;
needs "RH/rh_pressure_exchange_paired.ml";;
needs "RH/rh_pressure_tag_proof.ml";;
needs "RH/rh_pressure_exchange_envelope.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;
