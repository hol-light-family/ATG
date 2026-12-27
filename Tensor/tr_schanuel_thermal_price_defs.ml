(* ========================================================================= *)
(* The Euclidean length of a vector over a finite index set.                 *)
(*                                                                           *)
(*   tr_schanuel_thermal_price_eu X x        the Euclidean length of x over  *)
(*                                           the index set X                 *)
(*                                                                           *)
(* Encoding.                                                                 *)
(* - tr_schanuel_thermal_price_eu X x is the Euclidean norm over a finite    *)
(*   index set X of any type: sqrt of the sum of the norm(x i) pow 2.        *)
(* Arithmetic priority: real.                                                *)
(* ========================================================================= *)
(* Pruned for this repository: 1 of the 8 theorems of this file is kept.     *)

type_invention_error := false;;
needs "Tensor/tr_tensor_flat_profile.ml";;
needs "Tensor/tr_tensor_price.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* Euclidean length.                                                         *)
(* ------------------------------------------------------------------------- *)

let tr_schanuel_thermal_price_eu = new_definition
 `tr_schanuel_thermal_price_eu (X:B->bool) (x:B->complex) =
    sqrt(sum X (\i. norm(x i) pow 2))`;;
