(* ========================================================================= *)
(* Finite places and the p-adic numbers. This file binds no name: it loads   *)
(* Tensor/tr_arith_place_value.ml (conventions: the head of                  *)
(* Tensor/tr_arith_place_defs.ml), and Beal/beal_prelude.ml loads it.        *)
(*                                                                           *)
(* The files Tensor/tr_arith_place_*.ml do not embed the completions at the  *)
(* finite places into C_p. The places above a rational prime are counted     *)
(* with ANT/prime_split.ml instead: NUMBER_FIELD_PRIME_IDEALS_ABOVE_Q (cited *)
(* in Tensor/tr_arith_place_below.ml and Tensor/tr_arith_place_product.ml)   *)
(* and the fundamental identity NUMBER_FIELD_FUNDAMENTAL_IDENTITY_Q (cited   *)
(* in Tensor/tr_arith_place_product.ml).                                     *)
(* ========================================================================= *)

type_invention_error := false;;
needs "Tensor/tr_arith_place_value.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;
