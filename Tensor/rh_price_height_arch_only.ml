(* ========================================================================= *)
(* The purely archimedean obstruction for a cold price H. No nonzero         *)
(* integral tensor T can, on all powers n, be written as E + Z with E        *)
(* archimedean-small (Euclidean magnitude at most exp(-n) at every infinite  *)
(* place) and Z cheaper by one unit per tensor factor (H-price at most       *)
(* n (real H-price of T - 1)).                                               *)
(*                                                                           *)
(*   rh_price_height_arch_only k H     the obstruction for H over k          *)
(*                                                                           *)
(* Encoding (conventions of Tensor/rh_price_product_formula.ml).             *)
(* - The number field K is a ring k:B ring (number_field k where the         *)
(*   predicate is used); the cold price is the value function                *)
(*   H:(real^2)layout->(idx->B)->real option (rh_cold_price k H is a         *)
(*   separate hypothesis where the predicate is used, not part of it).       *)
(* - That the tensor is not zero is                                          *)
(*   ?x. x IN tr_tensor_layout_fmt L /\ ~(TT x = ring_0 k); that it is       *)
(*   integral is TT x IN ring_carrier (ring_of_integers k) on the format, as *)
(*   in rh_cold_price_product_formula_at.                                    *)
(* - E and Z are tensors on the format of the power layout                   *)
(*   tr_tensor_layout_pow L n with values in ring_carrier k (a conjunct      *)
(*   inside the existential); that the n-th power of the tensor is E + Z is  *)
(*   equality on that format with ring_add k; the infinite places are the    *)
(*   w IN infinite_places k; the Euclidean magnitude of E at w is            *)
(*   rh_price_arch_eu w (format of the power) E; the bound exp(-n) is        *)
(*   exp(--(&n)); the real H-price is rh_flex_price_real H.                  *)
(* Arithmetic priority: real.                                                *)
(* ========================================================================= *)

type_invention_error := false;;
needs "Tensor/rh_price_product_formula.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

let rh_price_height_arch_only = new_definition
 `rh_price_height_arch_only (k:B ring)
      (H:plane_price_b) <=>
    !L TT.
      (!x. x IN tr_tensor_layout_fmt L
           ==> TT x IN ring_carrier (ring_of_integers k)) /\
      (?x. x IN tr_tensor_layout_fmt L /\ ~(TT x = ring_0 k))
      ==> ~(!n. ?E Z.
                (!x. x IN tr_tensor_layout_fmt (tr_tensor_layout_pow L n)
                     ==> E x IN ring_carrier k /\ Z x IN ring_carrier k) /\
                (!x. x IN tr_tensor_layout_fmt (tr_tensor_layout_pow L n)
                     ==> tr_tensor_tpow k TT n x = ring_add k (E x) (Z x)) /\
                (!w. w IN infinite_places k
                     ==> rh_price_arch_eu w
                           (tr_tensor_layout_fmt (tr_tensor_layout_pow L n)) E
                         <= exp(--(&n))) /\
                rh_bot_le (H (tr_tensor_layout_pow L n) Z)
                          (SOME(&n * (rh_flex_price_real H L TT - &1))))`;;
