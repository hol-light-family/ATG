(* ========================================================================= *)
(* The height inequality for finite places (the arithmetic obstruction, the  *)
(* non-thermal intermediate claim behind the product-formula price) and the  *)
(* TP upper bound of a cold price over a subfield of C. The input of the     *)
(* thermalization argument (for every number field inside C containing i,    *)
(* a cold price with both properties) is no proposition here: it is the      *)
(* statement of RH_PRICE_HEIGHT_EXISTS_PRICE                                 *)
(* (Tensor/rh_price_height_close.ml).                                        *)
(*                                                                           *)
(*   rh_cold_price_height k H       the height inequality for finite places  *)
(*   rh_cold_price_tp_upper k H     the TP upper bound (k a subfield of C)   *)
(*                                                                           *)
(* Encoding (conventions of Tensor/rh_price_product_formula.ml and           *)
(* Tensor/tr_arith_place_defs.ml).                                           *)
(* - The number field K is a ring k:B ring; the cold price is its value      *)
(*   function H (rh_cold_price k H is a separate hypothesis of the users).   *)
(*   That the tensor TT is integral and not zero is written as in            *)
(*   rh_cold_price_product_formula_at.                                       *)
(* - rh_cold_price_height: the set of finite places is a FINITE subset s of  *)
(*   tr_arith_fin_place k; a is a function a:(B->bool)->real (its values on  *)
(*   s matter); the hypothesis on Z is asked for arbitrarily large n         *)
(*   (!N. ?n. N <= n /\ ...); Z is Z:idx->B with values in ring_carrier k    *)
(*   on the format of tr_tensor_layout_pow L n; the difference of            *)
(*   tr_tensor_tpow k TT n and Z is taken with ring_sub k; the absolute      *)
(*   value of the finite place P is tr_arith_fin_place_abv k P and its       *)
(*   weight is tr_arith_place_weight k (INR P); the archimedean term is      *)
(*   rh_price_arch k (tr_tensor_layout_fmt L) TT.                            *)
(* - rh_cold_price_tp_upper: the field is a ring k:complex ring (a subfield  *)
(*   of complex_ring in the users), so a tensor over k is a complex tensor   *)
(*   as it stands; TP is tr_tensor_tp dist (sites real^2).                   *)
(* - RH_PRICE_HEIGHT_EXISTS_PRICE quantifies over the number fields          *)
(*   subfield_generated complex_ring Kc inside C with ii in the carrier, as  *)
(*   RH_PRICE_LOCAL_PRODUCT_FORMULA of Tensor/rh_price_envelope_close.ml.    *)
(* Arithmetic priority: real.                                                *)
(* ========================================================================= *)

type_invention_error := false;;
needs "Tensor/rh_price_product_formula.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

let rh_cold_price_height = new_definition
 `rh_cold_price_height (k:B ring)
      (H:plane_price_b) <=>
    !L TT.
      (!x. x IN tr_tensor_layout_fmt L
           ==> TT x IN ring_carrier (ring_of_integers k)) /\
      (?x. x IN tr_tensor_layout_fmt L /\ ~(TT x = ring_0 k))
      ==> !s (a:(B->bool)->real) d.
            FINITE s /\ s SUBSET tr_arith_fin_place k /\ &0 < d /\
            (!N. ?n. N <= n /\
                 !P. P IN s
                     ==> ?Z. (!x. x IN tr_tensor_layout_fmt
                                         (tr_tensor_layout_pow L n)
                                  ==> Z x IN ring_carrier k) /\
                             rh_bot_le (H (tr_tensor_layout_pow L n) Z)
                               (SOME(&n * (rh_flex_price_real H L TT - d))) /\
                             (!x. x IN tr_tensor_layout_fmt
                                         (tr_tensor_layout_pow L n)
                                  ==> tr_arith_fin_place_abv k P
                                        (ring_sub k (tr_tensor_tpow k TT n x)
                                                    (Z x))
                                      <= exp(&n * a P)))
            ==> &0 <= sum s (\P. tr_arith_place_weight k (INR P) * a P) +
                      rh_price_arch k (tr_tensor_layout_fmt L) TT`;;

let rh_cold_price_tp_upper = new_definition
 `rh_cold_price_tp_upper (k:complex ring)
      (H:(real^2)layout->(idx->complex)->real option) <=>
    !L TT p.
      (!x. x IN tr_tensor_layout_fmt L ==> TT x IN ring_carrier k) /\
      tr_tensor_tp dist L TT p
      ==> rh_bot_le (H L TT) (SOME(p * log(&2)))`;;
