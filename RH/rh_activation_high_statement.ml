(* ========================================================================= *)
(* High sensor theorem: statement (K = Q). Given an initial sensor family S  *)
(* with an archimedean budget and supplying the required tag certificates    *)
(* for the signals z at the core band, it extends cheaply to a family        *)
(* covering those signals at the auxiliary prime ell; for all large scales   *)
(* with prime excess, uniformly in the labels, the lane count, the signals   *)
(* within the width bound and the auxiliary prime.                           *)
(*                                                                           *)
(* This file binds no name: the statement is that of the theorem             *)
(* RH_ACTIVATION_HIGH_LAW (RH/rh_activation_high_bridge.ml). The file        *)
(* loads the files of its Encoding line for the files that need it, and      *)
(* the notes below are about that statement.                                 *)
(*                                                                           *)
(* Encoding (K = Q; RH/rh_activation_extraction_cover.ml,                    *)
(* RH/rh_activation_high_eligible.ml,                                        *)
(* RH/rh_activation_high_parameters.ml, RH/rh_activation_sensor_law.ml,      *)
(* RH/rh_primes_chebotarev.ml and RH/rh_primes_excess.ml).                   *)
(*  - K = Q: rh_primes_chebotarev is a theorem for Q (RH_PRIMES_CHEBOTAREV   *)
(*    of RH/rh_primes_chebotarev_proof.ml) and not a hypothesis of the       *)
(*    theorem; there is no Galois element, the prime excess is               *)
(*    rh_primes_scale_excess q s, and the degree is 1. The number field of   *)
(*    the cold price comparison is a model k:K ring of Q (number_field k     *)
(*    and extension_degree (subfield_generated k {},k) I = 1, as in          *)
(*    RH/rh_activation_gain_statement.ml); the type variables A and K of     *)
(*    the theorem are the types of the field of the cold price and of k.     *)
(*  - For all large scales is rh_primes_scale_large q P; the height and      *)
(*    the budget are rh_activation_high_height q s d C and                   *)
(*    rh_activation_high_budget s; the auxiliary prime is ell:num with       *)
(*    1 < ell, and its logarithm is log(&ell).                               *)
(*  - The labels are the FINITE nonempty carrier of V:(real^2)view; the      *)
(*    signals are z:num->idx->int, taken at the j < n with ~(n = 0); the     *)
(*    sensors are valid (idx,int)rh_activation_sensors; that a family T      *)
(*    covers a signal is rh_activation_sensors_covers_small T z ell v C.     *)
(*                                                                           *)
(* Overload priority: prioritize_real (stated in the preamble).              *)
(* ========================================================================= *)

type_invention_error := false;;
needs "RH/rh_activation_extraction_cover.ml";;
needs "RH/rh_activation_high_eligible.ml";;
needs "RH/rh_activation_high_parameters.ml";;
needs "RH/rh_activation_sensor_law.ml";;
needs "RH/rh_primes_chebotarev.ml";;
needs "RH/rh_primes_excess.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;
