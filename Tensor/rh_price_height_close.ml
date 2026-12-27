(* ========================================================================= *)
(* The height input, unconditionally. The height obstruction gives, on       *)
(* every number field inside C containing i, a cold price with the           *)
(* archimedean-only obstruction and the TP upper bound                       *)
(* (RH_PRICE_HEIGHT_EXISTS_OF_HEIGHT_OBSTRUCTION of                          *)
(* Tensor/rh_price_tensor_height.ml), hence with the height property         *)
(* (RH_PRICE_HEIGHT_ARCH_ONLY_HEIGHT of                                      *)
(* Tensor/rh_price_height_obstruction.ml).                                   *)
(*                                                                           *)
(* Encoding (conventions of Tensor/rh_price_height_spec.ml).                 *)
(* - The height input is the statement of RH_PRICE_HEIGHT_EXISTS_PRICE; no   *)
(*   proposition names it (encoding: the head of                             *)
(*   Tensor/rh_price_height_spec.ml). Tensor/rh_price_envelope_close.ml      *)
(*   cites it inside the proof of RH_PRICE_LOCAL_PRODUCT_FORMULA.            *)
(* Arithmetic priority: real.                                                *)
(* ========================================================================= *)

type_invention_error := false;;
needs "Tensor/rh_price_height_spec.ml";;
needs "Tensor/rh_price_height_profile.ml";;
needs "Tensor/rh_price_height_obstruction.ml";;
needs "Tensor/rh_price_tensor_height.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

let RH_PRICE_HEIGHT_EXISTS_PRICE = prove
 (`!Kc:complex->bool.
        number_field (subfield_generated complex_ring Kc) /\
        ii IN ring_carrier (subfield_generated complex_ring Kc)
        ==> ?H:(real^2)layout->(idx->complex)->real option.
              rh_cold_price (subfield_generated complex_ring Kc) H /\
              rh_cold_price_height (subfield_generated complex_ring Kc) H /\
              rh_cold_price_tp_upper (subfield_generated complex_ring Kc) H`,
  ASM_SMT_TAC[RH_PRICE_HEIGHT_EXISTS_OF_HEIGHT_OBSTRUCTION;
              RH_PRICE_HEIGHT_ARCH_ONLY_HEIGHT]);;
