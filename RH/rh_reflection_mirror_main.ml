(* ========================================================================= *)
(* The mirror bound of the ERH paper, unconditional. This file binds no      *)
(* name; it loads the files of the proof. The mirror bound is the theorem    *)
(* RH_REFLECTION_MIRROR_MIRROR_BOUND of RH/rh_reflection_mirror_bound.ml.    *)
(* Its proof cites the twist statement (RH_REFLECTION_MIRROR_TWIST_STATEMENT *)
(* of RH/rh_reflection_mirror_twist_main.ml); the capacity bound             *)
(* (RH_REFLECTION_MIRROR_CAPACITY_CONTROLLED_VECTORS of                      *)
(* RH/rh_reflection_mirror_capacity_main.ml) is cited in the proof of the    *)
(* twist wire price (RH_REFLECTION_MIRROR_TWIST_WIRE_PRICE of                *)
(* RH/rh_reflection_mirror_twist_wire.ml). The two fitting steps (adding a   *)
(* point, RH_REFLECTION_MIRROR_ADD_POINT of                                  *)
(* RH/rh_reflection_mirror_fit_add_proof.ml; unfolding the pages,            *)
(* RH_REFLECTION_MIRROR_UNFOLD_PAGES of                                      *)
(* RH/rh_reflection_mirror_fit_unfold_proof.ml) are cited inside the proofs  *)
(* of the capacity bound and of the mirror bound. The width law              *)
(* (RH_REFLECTION_MIRROR_MAIN_WIDTH_LAW of                                   *)
(* RH/rh_reflection_mirror_mean_width.ml, at all types) and the hull law     *)
(* (RH_TENSOR_RATE_PRICE_HULL of RH/rh_tensor_rate_convexity.ml, at the      *)
(* hull type of the sites, real^2+real^2 or (real^2)option) are cited by the *)
(* proofs that use them, not by this file.                                   *)
(*                                                                           *)
(* Encoding: RH_REFLECTION_MIRROR_MIRROR_BOUND states the mirror bound       *)
(* itself (no constant names it), with the constants and the encodings of    *)
(* RH/rh_reflection_mirror_spec.ml; no law is a hypothesis of it.            *)
(* Arithmetic priority: real.                                                *)
(* ========================================================================= *)

type_invention_error := false;;
needs "RH/rh_reflection_mirror_spec.ml";;
needs "RH/rh_reflection_mirror_bound.ml";;
needs "RH/rh_reflection_mirror_twist_main.ml";;
needs "RH/rh_reflection_mirror_capacity_main.ml";;
needs "RH/rh_reflection_mirror_fit_unfold_proof.ml";;
needs "RH/rh_reflection_mirror_fit_add_proof.ml";;
needs "RH/rh_reflection_mirror_mean_width.ml";;
needs "Tensor/rh_tensor_rate_price_laws.ml";;
needs "RH/rh_tensor_rate_patch.ml";;
needs "Tensor/rh_tensor_rate_copy_law.ml";;
needs "RH/rh_tensor_rate_space.ml";;
needs "RH/rh_tensor_rate_placement.ml";;
needs "Tensor/rh_tensor_rate_basic.ml";;
needs "Tensor/tr_schanuel_cube_geodesic.ml";;
needs "RH/rh_tensor_rate_convexity.ml";;
needs "RH/rh_tensor_rate_entropy.ml";;
needs "RH/rh_tensor_rate_flat_law.ml";;
needs "Tensor/rh_tensor_rate_price_image.ml";;
needs "Tensor/rh_tensor_rate_triangle.ml";;
needs "RH/rh_tensor_rate_copy_cost.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;
