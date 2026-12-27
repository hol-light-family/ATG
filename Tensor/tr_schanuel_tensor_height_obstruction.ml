(* ========================================================================= *)
(* The tensor height obstruction: a tight conic profile with the height      *)
(* input on every number field inside C containing i.                        *)
(*                                                                           *)
(* No proposition names the tensor height obstruction: it is the statement   *)
(* of RH_PRICE_HEIGHT_HEIGHT_OBSTRUCTION in                                  *)
(* Tensor/rh_price_tensor_height.ml. This file binds no name: it loads the   *)
(* files of the notions of that statement and keeps its encoding notes.      *)
(*                                                                           *)
(* Encoding.                                                                 *)
(* - The number fields inside C containing i are the number fields           *)
(*   subfield_generated complex_ring Kc with ii in the carrier, as in        *)
(*   Tensor/rh_price_height_spec.ml.                                         *)
(* - A profile is rho with tr_tensor_flat_profile rho, and it is tight if    *)
(*   tr_tensor_flat_profile_tight rho (Tensor/tr_tensor_flat_profile.ml);    *)
(*   that it is conic is tr_period_relations_score_conic rho                 *)
(*   (Tensor/tr_period_relations_score_sectors.ml); the height input is      *)
(*   tr_schanuel_thermal_price_height                                        *)
(*   (Tensor/tr_schanuel_thermal_price_height.ml).                           *)
(* Arithmetic priority: real.                                                *)
(* ========================================================================= *)

type_invention_error := false;;
needs "Tensor/tr_schanuel_thermal_price_height.ml";;
needs "Tensor/tr_period_relations_score_sectors.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;
