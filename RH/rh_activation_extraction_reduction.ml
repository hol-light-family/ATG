(* ========================================================================= *)
(* The residue cost comparison assumption                                    *)
(* rh_activation_extraction_is_reduction r pr rho J. Integral tensors do     *)
(* not get more expensive under reduction: the cold price J of the residue   *)
(* field, at the reduced tensor, is at most the price of the pricing pr at   *)
(* the evaluated tensor.                                                     *)
(*                                                                           *)
(* Encoding (RH/rh_pressure_bose_pricing.ml, Tensor/rh_price_defs.ml).       *)
(*  - The coefficient ring is r:B ring; the pricing is the triple pr         *)
(*    (rh_pricing r a pr is a hypothesis of the users); the ring map is      *)
(*    rho:B->C (ring_homomorphism (r,kk) rho, in the users); the cold price  *)
(*    of the residue field kk is its value function                          *)
(*    J:(real^2)layout->(idx->C)->real option (rh_cold_price kk J, in the    *)
(*    users).                                                                *)
(*  - The quantification is over the layouts L:(real^2)layout and the        *)
(*    tensors TT:idx->B with values in ring_carrier r on the format. The     *)
(*    reduced and the evaluated tensor are \x. rho (TT x) and                *)
(*    \x. rh_pricing_map pr (TT x); the order of the prices (real option,    *)
(*    NONE the bottom) is rh_bot_le.                                         *)
(*  - The ring r is an argument (for the carrier of the tensors); the        *)
(*    predicate does not include the typing of pr, rho and J.                *)
(*                                                                           *)
(* Overload priority: prioritize_real (stated in the preamble).              *)
(* ========================================================================= *)

type_invention_error := false;;
needs "RH/rh_pressure_bose_pricing.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

let rh_activation_extraction_is_reduction = new_definition
 `rh_activation_extraction_is_reduction (r:B ring)
     (pr:(A->real)#(plane_price#(B->A)))
     (rho:B->C) (J:(real^2)layout->(idx->C)->real option) <=>
    !(L:(real^2)layout) (TT:idx->B).
        (!x. x IN tr_tensor_layout_fmt L ==> TT x IN ring_carrier r)
        ==> rh_bot_le (J L (\x. rho (TT x)))
                      (rh_pricing_price pr L (\x. rh_pricing_map pr (TT x)))`;;
