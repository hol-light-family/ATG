(* ========================================================================= *)
(* The existence of the tensor height obstruction: the cube amplification    *)
(* gives, for each number field inside C containing i, a tight conic profile *)
(* with the height input.                                                    *)
(*                                                                           *)
(* This is the theorem RH_PRICE_HEIGHT_HEIGHT_OBSTRUCTION, proved in         *)
(* Tensor/rh_price_tensor_height.ml. This file has the notes on the encoding *)
(* of that proof and no theorem of its own: the lemma of the proof (the      *)
(* pullback of a price along the identity map of the sites is the price      *)
(* itself) is TR_SCHANUEL_CUBE_GEODESIC_PULL_ID of                           *)
(* Tensor/tr_schanuel_cube_geodesic.ml.                                      *)
(*                                                                           *)
(* Encoding (Tensor/tr_schanuel_cube_basic.ml,                               *)
(* Tensor/tr_schanuel_tensor_height_obstruction.ml).                         *)
(* - The cube amplification is the statement of                              *)
(*   TR_SCHANUEL_CUBE_OF_ESTIMATES (Tensor/rh_price_tensor_height.ml), for   *)
(*   all number fields. The proof uses it at the type complex, at the number *)
(*   fields subfield_generated complex_ring Kc with the identity map as the  *)
(*   embedding. It is not a hypothesis: the proof cites that theorem.        *)
(* - The price laws (the list in the head of                                 *)
(*   Tensor/tr_schanuel_tensor_price_basic.ml) are not a hypothesis either:  *)
(*   those that the proof uses (summation, compare, splice, compact, d width *)
(*   and cost, through Tensor/tr_schanuel_tensor_height_defect.ml,           *)
(*   Tensor/tr_schanuel_tensor_height_boundary.ml,                           *)
(*   Tensor/tr_schanuel_tensor_height_uniform_bounds.ml and                  *)
(*   Tensor/tr_schanuel_tensor_height_comparison.ml) are theorems.           *)
(* Arithmetic priority: real.                                                *)
(* ========================================================================= *)

type_invention_error := false;;
needs "Tensor/tr_schanuel_tensor_height_obstruction.ml";;
needs "Tensor/tr_schanuel_cube_basic.ml";;
needs "Tensor/tr_schanuel_tensor_height_plane.ml";;
needs "Tensor/tr_schanuel_tensor_height_amplification.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;
