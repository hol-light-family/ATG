(* ========================================================================= *)
(* Tensors as priced objects, log-price bounds (rh_tensor_rate_copy_fits)    *)
(* and the width of a finite set of sites (binary selector).                 *)
(*                                                                           *)
(*   rh_tensor_rate_copy_lot k L x    the object of the raw tensor (L,x)     *)
(*   rh_tensor_rate_copy_fits k p x c x <> 0 ==> p x <= c                    *)
(*   rh_tensor_rate_copy_wid k p s    width of the inclusion of the finite   *)
(*                                    site set s                             *)
(*                                                                           *)
(* Encoding (Tensor/tr_schanuel_tensor_price_basic.ml): prices are functions *)
(* p with tr_schanuel_tensor_price_is_price k p (a hypothesis of the users,  *)
(* not part of rh_tensor_rate_copy_fits and rh_tensor_rate_copy_wid). The    *)
(* site set is a set s:S->bool (rh_tensor_rate_copy_wid is meaningful for    *)
(* FINITE s) and its inclusion is the identity map on s.                     *)
(* Arithmetic priority: real.                                                *)
(* ========================================================================= *)
(* Pruned for this repository: 3 of the 4 theorems of this file are kept.    *)

type_invention_error := false;;
needs "Tensor/tr_tensor_price.ml";;
needs "Tensor/tr_schanuel_tensor_price_basic.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

let rh_tensor_rate_copy_lot = new_definition
 `rh_tensor_rate_copy_lot (k:A ring) (L:(S)layout) (x:idx->A) =
    tr_schanuel_tensor_price_raw_obj k (L,x)`;;

let rh_tensor_rate_copy_fits = new_definition
 `rh_tensor_rate_copy_fits (k:A ring) (p:(S)layout#(idx->A)->real) x (c:real) <=>
    ~(x = tr_schanuel_tensor_price_obj_zero k) ==> p x <= c`;;

let rh_tensor_rate_copy_wid = new_definition
 `rh_tensor_rate_copy_wid (k:A ring) (p:(S)layout#(idx->A)->real) (s:S->bool) =
    tr_schanuel_tensor_price_price_width k p s (\a. a)`;;
