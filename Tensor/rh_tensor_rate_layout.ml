(* ========================================================================= *)
(* The dictionary between layouts and literal coordinate arrays: local       *)
(* factors (one site-local entry function per site), local matrices (leg     *)
(* maps), applying them, and the cartesian layout of a family of alphabets.  *)
(*                                                                           *)
(*   rh_tensor_rate_factors L f          f is a family of local factors of L *)
(*   rh_tensor_rate_factors_val k J f    the product of the factors over J   *)
(*   rh_tensor_rate_leg_maps L M f       f is a family of local matrices:    *)
(*                                       local factors of                    *)
(*                                       tr_tensor_layout_prod L M           *)
(*   rh_tensor_rate_send k J L f t       the local matrices f applied to t   *)
(*   rh_tensor_rate_cart J A             the cartesian layout of the         *)
(*                                       alphabets A over J                  *)
(*                                                                           *)
(* Encoding (conventions of Tensor/tr_tensor_layout.ml and                   *)
(* Tensor/tr_tensor_layout_basic.ml).                                        *)
(* - Local factors are the bare data f:S->idx->A with the predicate          *)
(*   rh_tensor_rate_factors L f (tr_tensor_layout_at L s (f s) at each site  *)
(*   s). The coefficient type needs no structure.                            *)
(* - The products in rh_tensor_rate_factors_val and rh_tensor_rate_send are  *)
(*   over an explicit finite site set J (J = UNIV for a finite site type),   *)
(*   in the ring k:A ring; rh_tensor_rate_send sums over the format of L.    *)
(* - The alphabets are A:S->idx->bool.                                       *)
(* - rh_tensor_rate_cart J A is tr_tensor_layout_pi over a finite site set J *)
(*   of the layouts tr_tensor_layout_atom s (A s) (FINITE J and FINITE (A s) *)
(*   on J are needed by the lemmas on tr_tensor_layout_pi and                *)
(*   tr_tensor_layout_atom).                                                 *)
(* - The array laws (the laws of this dictionary) are not a HOL constant:    *)
(*   they quantify over site types, format types and coefficient types,      *)
(*   which cannot be written in HOL. They are separate theorems of           *)
(*   Tensor/rh_tensor_rate_coordinates.ml about rh_tensor_rate_factors and   *)
(*   rh_tensor_rate_send (RH_TENSOR_RATE_PURE_FACTORS,                       *)
(*   RH_TENSOR_RATE_RES_LEG_MAPS); that the support of a layout is finite is *)
(*   TR_TENSOR_LAYOUT_FINITE_SUPP.                                           *)
(* Arithmetic priority: num (no arithmetic).                                 *)
(* ========================================================================= *)
(* Pruned for this repository: 5 of the 8 theorems of this file are kept.    *)

type_invention_error := false;;
needs "Library/ringtheory.ml";;
needs "Tensor/tr_tensor_layout_basic.ml";;
prioritize_real();;
prioritize_complex();;
prioritize_num();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* Local factors and their product.                                          *)
(* ------------------------------------------------------------------------- *)

let rh_tensor_rate_factors = new_definition
 `rh_tensor_rate_factors (L:(S)layout) (f:S->idx->A) <=>
    !s. tr_tensor_layout_at L s (f s)`;;

let rh_tensor_rate_factors_val = new_definition
 `rh_tensor_rate_factors_val (k:A ring) (J:S->bool) (f:S->idx->A) =
    \x. ring_product k J (\s. f s x)`;;

(* ------------------------------------------------------------------------- *)
(* Local matrices and their application.                                     *)
(* ------------------------------------------------------------------------- *)

let rh_tensor_rate_leg_maps = new_definition
 `rh_tensor_rate_leg_maps (L:(S)layout) (M:(S)layout) (f:S->idx->A) <=>
    rh_tensor_rate_factors (tr_tensor_layout_prod L M) f`;;

let rh_tensor_rate_send = new_definition
 `rh_tensor_rate_send (k:A ring) (J:S->bool) (L:(S)layout) (f:S->idx->A)
                      (t:idx->A) =
    \y. ring_sum k (tr_tensor_layout_fmt L)
          (\x. ring_mul k (t x) (rh_tensor_rate_factors_val k J f (ixpair x y)))`;;

(* ------------------------------------------------------------------------- *)
(* Cartesian layouts.                                                        *)
(* ------------------------------------------------------------------------- *)

let rh_tensor_rate_cart = new_definition
 `rh_tensor_rate_cart (J:S->bool) (A:S->idx->bool) =
    tr_tensor_layout_pi J (\s. tr_tensor_layout_atom s (A s))`;;
