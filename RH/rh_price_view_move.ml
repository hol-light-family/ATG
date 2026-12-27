(* ========================================================================= *)
(* Movement with views. For a plane price the cost of a view mapped to the   *)
(* plane by a site map f is, as a function of f, the price of the layout of  *)
(* the view mapped by f at the expanded tensor                               *)
(* (RH_PRICE_VIEW_MOVE_COST_MAP_LEMMA; used for the convexity in the site    *)
(* map of RH/rh_price_view_convex.ml).                                       *)
(*                                                                           *)
(* Encoding (conventions of Tensor/rh_price_view_api.ml).                    *)
(* - The cost of a view V with coefficients TT is rh_price_cost k P V TT;    *)
(*   the views have FINITE (rh_view_carrier V), and TT takes values in       *)
(*   ring_carrier k on the carrier.                                          *)
(* - The plane price is rh_plane_price k v P; the view V mapped by a site    *)
(*   map f:S->real^2 is rh_view_map V f, its layout is                       *)
(*   tr_tensor_layout_map (rh_view_layout V) f and the expanded tensor is    *)
(*   rh_view_expand k V TT.                                                  *)
(* Arithmetic priority: real.                                                *)
(* ========================================================================= *)
(* Pruned for this repository: 1 of the 11 theorems of this file is kept.    *)

type_invention_error := false;;
needs "Tensor/lib_real_log.ml";;
needs "Tensor/rh_price_soft.ml";;
needs "Tensor/rh_price_view_api.ml";;
needs "Tensor/rh_price_movement.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* The cost as a function of the site map (plane prices).                    *)
(* ------------------------------------------------------------------------- *)

let RH_PRICE_VIEW_MOVE_COST_MAP_LEMMA = prove
 (`!(k:A ring) v (P:plane_price) (V:(S)view) TT.
        rh_plane_price k v P /\ FINITE (rh_view_carrier V) /\
        (!x. x IN rh_view_carrier V ==> TT x IN ring_carrier k)
        ==> (\f. rh_price_cost k P (rh_view_map V f) TT) =
            (\f. P (tr_tensor_layout_map (rh_view_layout V) f)
                   (rh_view_expand k V TT))`,
  ASM_SMT_TAC[RH_PRICE_COST_MAP; rh_plane_price; RH_PRICE_FLEX_PRICE]);;
