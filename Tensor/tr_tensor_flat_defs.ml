(* ========================================================================= *)
(* Ordinary flat prices for the arithmetic transfer: the Gaussian mean width *)
(* in the normalization of the paper EP.                                     *)
(*                                                                           *)
(*   tr_tensor_flat_width s          the Gaussian mean width of s            *)
(*                                                                           *)
(* - tr_tensor_flat_width s is 0 on the empty set and                        *)
(*   oai_linear_algebra_spectral_books_mean_width s otherwise                *)
(*   (Tensor/oai_linear_algebra_spectral_books_width.ml: sqrt(2 pi) times    *)
(*   the Gaussian integral of the support function). Its value on infinite   *)
(*   sets is irrelevant.                                                     *)
(* Arithmetic priority: real.                                                *)
(* ========================================================================= *)
(* Pruned for this repository: 1 of the 18 theorems of this file is kept.    *)

type_invention_error := false;;
needs "Library/ringtheory.ml";;
needs "Tensor/tr_arith_place_defs.ml";;
needs "Tensor/tr_arith_adelic_defs.ml";;
needs "Tensor/tr_tensor_price.ml";;
needs "Tensor/tr_tensor_layout_restrictions.ml";;
needs "Tensor/oai_linear_algebra_spectral_books_width.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* The mean width.                                                           *)
(* ------------------------------------------------------------------------- *)

let tr_tensor_flat_width = new_definition
 `tr_tensor_flat_width (s:real^2->bool) =
    if s = {} then &0 else oai_linear_algebra_spectral_books_mean_width s`;;
