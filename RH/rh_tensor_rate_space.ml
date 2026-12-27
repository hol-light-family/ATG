(* ========================================================================= *)
(* Spatial geometry of rate systems: joint convexity along metric            *)
(* interpolations.                                                           *)
(*                                                                           *)
(*   rh_tensor_rate_joint_convexity (:A) (:S) (:T)   joint convexity         *)
(*                                                                           *)
(* Joint convexity is proved in RH/rh_tensor_rate_convexity.ml               *)
(* (RH_TENSOR_RATE_JOINT_CONVEXITY).                                         *)
(*                                                                           *)
(* Encoding (Tensor/rh_tensor_rate_basic.ml).                                *)
(* - The predicate is polymorphic in the coefficient type A and the site     *)
(*   types S and T, with phantom arguments.                                  *)
(* - Rates on the site type T are p with rh_tensor_rate_is_rates k (:T) p,   *)
(*   with field k; the rate distance is rh_tensor_rate_rates_d k p; an       *)
(*   object x mapped along a site map f is                                   *)
(*   tr_schanuel_tensor_price_obj_map k f x. That h interpolates between f   *)
(*   and g at t is stated with the rate distances of the sites f i, h i      *)
(*   and g i.                                                                *)
(* Arithmetic priority: real.                                                *)
(* ========================================================================= *)
(* Pruned for this repository: 1 of the 6 theorems of this file is kept.     *)

type_invention_error := false;;
needs "Tensor/rh_tensor_rate_semiring.ml";;
needs "Tensor/tr_schanuel_cat_basic.ml";;
needs "Tensor/lib_nets.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

let rh_tensor_rate_joint_convexity = new_definition
 `rh_tensor_rate_joint_convexity (aty:A->bool) (sty:S->bool) (tty:T->bool) <=>
    !(k:A ring) (p:(T)layout#(idx->A)->real) (x:(S)layout#(idx->A))
     (f:S->T) (g:S->T) (h:S->T) t.
        field k /\ rh_tensor_rate_is_rates k (:T) p /\
        x IN tr_schanuel_tensor_price_obj k /\ &0 <= t /\ t <= &1 /\
        (!i. rh_tensor_rate_rates_d k p (f i) (h i) <=
             t * rh_tensor_rate_rates_d k p (f i) (g i)) /\
        (!i. rh_tensor_rate_rates_d k p (h i) (g i) <=
             (&1 - t) * rh_tensor_rate_rates_d k p (f i) (g i))
        ==> p (tr_schanuel_tensor_price_obj_map k h x) <=
            (&1 - t) * p (tr_schanuel_tensor_price_obj_map k f x) +
            t * p (tr_schanuel_tensor_price_obj_map k g x)`;;
