(* ========================================================================= *)
(* The horizontal unit vector of the plane: its coordinates, its inner       *)
(* product with a vector of the plane and its norm.                          *)
(*                                                                           *)
(*   rh_axis = vector[&1; &0] : real^2                                       *)
(*                                                                           *)
(* Encoding: the plane is real^2; the coordinates of x are x$1 and x$2       *)
(* (RH_AXIS_ZERO and RH_AXIS_ONE give rh_axis$1 and rh_axis$2: their names   *)
(* count the coordinates from 0); the inner product is dot.                  *)
(* Arithmetic priority: real.                                                *)
(* ========================================================================= *)
(* Pruned for this repository: 5 of the 8 theorems of this file are kept.    *)

type_invention_error := false;;
needs "Multivariate/vectors.ml";;
needs "Tensor/tr_tensor_price.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

let rh_axis = new_definition
 `rh_axis = vector[&1; &0]:real^2`;;

let RH_AXIS_ZERO = prove
 (`rh_axis$1 = &1`,
  REWRITE_TAC[rh_axis; VECTOR_2]);;

let RH_AXIS_ONE = prove
 (`rh_axis$2 = &0`,
  REWRITE_TAC[rh_axis; VECTOR_2]);;

let RH_AXIS_INNER = prove
 (`!x:real^2. rh_axis dot x = x$1`,
  REWRITE_TAC[DOT_2; RH_AXIS_ZERO; RH_AXIS_ONE] THEN REAL_ARITH_TAC);;

let RH_NORM_AXIS = prove
 (`norm rh_axis = &1`,
  REWRITE_TAC[NORM_EQ_1; DOT_2; RH_AXIS_ZERO; RH_AXIS_ONE] THEN REAL_ARITH_TAC);;
