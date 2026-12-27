(* ========================================================================= *)
(* The price of a tensor presented by a view (the price of its layout        *)
(* completion) and the central price of a view (the cost of the constant     *)
(* tensor one on the centered view, with the bottom element read as 0).      *)
(*                                                                           *)
(*   rh_price_cost k P V TT        the price of the tensor TT presented by V *)
(*   rh_price_center k P V         the central price of V                    *)
(*                                                                           *)
(* Encoding (conventions of Tensor/rh_price_defs.ml and                      *)
(* Tensor/rh_price_view_expansion.ml).                                       *)
(* - A price enters only through its value function                          *)
(*   P:(S)layout->(idx->A)->real option; the ring k:A ring of the            *)
(*   coefficients is explicit because the expansion of a view needs its      *)
(*   ring sums. The layout of a view and the expansion of a tensor are       *)
(*   rh_view_layout V and rh_view_expand k V TT.                             *)
(* - rh_price_center: the sites are real^N with origin vec 0 (as for         *)
(*   rh_view_center); the constant tensor one is \x. ring_1 k; the bottom    *)
(*   element is read as 0 by rh_bot_unbot (&0).                              *)
(* Arithmetic priority: real.                                                *)
(* ========================================================================= *)

type_invention_error := false;;
needs "Tensor/rh_price_defs.ml";;
needs "Tensor/rh_price_view_expansion.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

let rh_price_cost = new_definition
 `rh_price_cost (k:A ring) (P:flex_price)
                (V:(S)view) (TT:idx->A) =
    P (rh_view_layout V) (rh_view_expand k V TT)`;;

let rh_price_center = new_definition
 `rh_price_center (k:A ring) (P:(real^N)layout->(idx->A)->real option)
                  (V:(real^N)view) =
    rh_bot_unbot (&0) (rh_price_cost k P (rh_view_center V) (\x. ring_1 k))`;;
