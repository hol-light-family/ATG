(* ========================================================================= *)
(* Width on a convex Euclidean patch. The flat law: in any rate system, on   *)
(* an isometrically embedded convex region the width of a finite             *)
(* configuration is its normalized Gaussian mean width. The flat law is      *)
(* proved for the plane in RH/rh_tensor_rate_flat_law.ml                     *)
(* (RH_TENSOR_RATE_FLAT_LAW_OF_JOINT_CONVEXITY).                             *)
(*                                                                           *)
(*   rh_tensor_rate_flat_law (:A) (:S) (:N)   the flat law                   *)
(*                                                                           *)
(* Encoding (Tensor/rh_tensor_rate_basic.ml, RH/rh_tensor_rate_width.ml).    *)
(* - The predicate is polymorphic in the coefficient type A, the site type S *)
(*   and the dimension N, with phantom arguments (:A), (:S), (:N).           *)
(* - The Euclidean space is real^N; the normalized Gaussian mean width is    *)
(*   rh_tensor_rate_w (RH/rh_tensor_rate_width.ml), taken of IMAGE g J.      *)
(* - The map into the sites is f:real^N->S with its values on the convex     *)
(*   set C; the configuration is g:idx->real^N on a finite index set J of    *)
(*   idx mapping into C, with the sites \i. f (g i).                         *)
(* Arithmetic priority: real.                                                *)
(* ========================================================================= *)
(* Pruned for this repository: 1 of the 3 theorems of this file is kept.     *)

type_invention_error := false;;
needs "Tensor/rh_tensor_rate_basic.ml";;
needs "RH/rh_tensor_rate_width.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

let rh_tensor_rate_flat_law = new_definition
 `rh_tensor_rate_flat_law (aty:A->bool) (sty:S->bool) (nty:N->bool) <=>
    !(k:A ring) (p:(S)layout#(idx->A)->real) (C:real^N->bool) (f:real^N->S)
     (J:idx->bool) (g:idx->real^N).
        field k /\ rh_tensor_rate_is_rates k (:S) p /\ convex C /\
        (!x y. x IN C /\ y IN C ==> rh_tensor_rate_rates_d k p (f x) (f y) = dist(x,y)) /\
        FINITE J /\ (!i. i IN J ==> g i IN C)
        ==> rh_tensor_rate_rates_width k p J (\i. f (g i)) =
            rh_tensor_rate_w (IMAGE g J)`;;
