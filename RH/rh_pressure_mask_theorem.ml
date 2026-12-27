(* ========================================================================= *)
(* The mask law: the theorem RH_MASK_LAW of RH/rh_pressure_mask_proof.ml     *)
(* (lower and upper mask costs and the tap cost), deduced there from the     *)
(* Bose law at each pricing and scale, RH_BOSE_LAW of                        *)
(* RH/rh_pressure_bose_proof.ml.                                             *)
(*                                                                           *)
(* Encoding (RH/rh_pressure_mask_law.ml).                                    *)
(*  - The mask law has no predicate. The theorem RH_MASK_LAW states its      *)
(*    three conjuncts with free type variables A and B, so INST_TYPE gives   *)
(*    every instance. Its proof in RH/rh_pressure_mask_proof.ml cites the    *)
(*    Bose law; this file binds no name and only loads the three files       *)
(*    named here.                                                            *)
(*                                                                           *)
(* Overload priority: prioritize_real (stated in the preamble).              *)
(* ========================================================================= *)

type_invention_error := false;;
needs "RH/rh_pressure_bose_proof.ml";;
needs "RH/rh_pressure_mask_law.ml";;
needs "RH/rh_pressure_mask_proof.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;
