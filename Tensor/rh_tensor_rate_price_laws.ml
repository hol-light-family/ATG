(* ========================================================================= *)
(* Law predicates for rates: the price hull laws (CAT(0) hull and joint      *)
(* convexity) and the label copy bound (copying readable labels over         *)
(* infinite fields). RH_TENSOR_RATE_PRICE_HULL                               *)
(* (RH/rh_tensor_rate_convexity.ml) proves the first and                     *)
(* RH_TENSOR_RATE_LABEL_COPY_BOUND (RH/rh_tensor_rate_copy_cost.ml) the      *)
(* second.                                                                   *)
(*                                                                           *)
(* The conditions of each law, then the law:                                 *)
(*   rh_tensor_rate_price_hull_hull, _joint; rh_tensor_rate_price_hull       *)
(*   rh_tensor_rate_label_copy_bound_copy; rh_tensor_rate_label_copy_bound   *)
(*                                                                           *)
(* Encoding (Tensor/rh_tensor_rate_basic.ml,                                 *)
(* Tensor/tr_schanuel_tensor_price_basic.ml,                                 *)
(* Tensor/tr_schanuel_cat_basic.ml).                                         *)
(* - Each law is the conjunction of one predicate per condition; these       *)
(*   predicates are polymorphic in the coefficient type A and the site       *)
(*   types S, T, with phantom arguments (:A), (:S), (:T) (otherwise unused). *)
(* - A price is tr_schanuel_tensor_price_is_price k p (it includes field     *)
(*   k).                                                                     *)
(* - Index sets and formats inside the predicates are finite sets of idx;    *)
(*   the joint site map of a and b is ixcase a b on ixsum Ia Ib; that the    *)
(*   field is infinite is INFINITE (ring_carrier k).                         *)
(* - rh_tensor_rate_price_hull_hull: the hull is a metric m:(T)metric on     *)
(*   the phantom type T (points mspace m) with mcomplete m and               *)
(*   tr_schanuel_cat_space m (Tensor/tr_schanuel_cat_basic.ml); q is a price *)
(*   on T whose distance is mdist m on the points; f maps into the points;   *)
(*   tr_schanuel_tensor_price_price_pull k q f = p is equality of prices     *)
(*   (both extensional). The type T is fixed by the theorem that proves the  *)
(*   law: RH_TENSOR_RATE_PRICE_HULL states it at the hull type of            *)
(*   RH_TENSOR_RATE_CROSSING_HULL (RH/rh_tensor_rate_hull.ml).               *)
(* Arithmetic priority: real.                                                *)
(* ========================================================================= *)
(* Pruned for this repository: 5 of the 27 theorems of this file are kept.   *)

type_invention_error := false;;
needs "Tensor/rh_tensor_rate_basic.ml";;
needs "Tensor/tr_schanuel_cat_basic.ml";;
needs "Tensor/tr_period_relations_score_sectors.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* The price hull laws.                                                      *)
(* ------------------------------------------------------------------------- *)

let rh_tensor_rate_price_hull_hull = new_definition
 `rh_tensor_rate_price_hull_hull (aty:A->bool) (sty:S->bool) (tty:T->bool) <=>
    !(k:A ring) (p:(S)layout#(idx->A)->real).
        tr_schanuel_tensor_price_is_price k p
        ==> ?(m:T metric) (q:(T)layout#(idx->A)->real) (f:S->T).
                mcomplete m /\ tr_schanuel_cat_space m /\
                tr_schanuel_tensor_price_is_price k q /\
                (!a. f a IN mspace m) /\
                (!a b. a IN mspace m /\ b IN mspace m
                       ==> tr_schanuel_tensor_price_price_d k q a b = mdist m (a,b)) /\
                tr_schanuel_tensor_price_price_pull k q f = p`;;

let rh_tensor_rate_price_hull_joint = new_definition
 `rh_tensor_rate_price_hull_joint (aty:A->bool) (sty:S->bool) (tty:T->bool) <=>
    !(k:A ring) (p:(T)layout#(idx->A)->real) (x:(S)layout#(idx->A))
     (f:S->T) (g:S->T) (h:S->T) t.
        tr_schanuel_tensor_price_is_price k p /\ x IN tr_schanuel_tensor_price_obj k /\
        &0 <= t /\ t <= &1 /\
        (!i. tr_schanuel_tensor_price_price_d k p (f i) (h i) <=
             t * tr_schanuel_tensor_price_price_d k p (f i) (g i)) /\
        (!i. tr_schanuel_tensor_price_price_d k p (h i) (g i) <=
             (&1 - t) * tr_schanuel_tensor_price_price_d k p (f i) (g i))
        ==> p (tr_schanuel_tensor_price_obj_map k h x) <=
            (&1 - t) * p (tr_schanuel_tensor_price_obj_map k f x) +
            t * p (tr_schanuel_tensor_price_obj_map k g x)`;;

let rh_tensor_rate_price_hull = new_definition
 `rh_tensor_rate_price_hull (aty:A->bool) (sty:S->bool) (tty:T->bool) <=>
    rh_tensor_rate_price_hull_hull aty sty tty /\
    rh_tensor_rate_price_hull_joint aty sty tty`;;

(* ------------------------------------------------------------------------- *)
(* The label copy bound.                                                     *)
(* ------------------------------------------------------------------------- *)

let rh_tensor_rate_label_copy_bound_copy = new_definition
 `rh_tensor_rate_label_copy_bound_copy (aty:A->bool) (sty:S->bool) <=>
    !(k:A ring) (p:(S)layout#(idx->A)->real) (L:(S)layout) (J:idx->bool)
     (t:idx->idx->A) (Ia:idx->bool) (a:idx->S) (Ib:idx->bool) (b:idx->S).
        INFINITE (ring_carrier k) /\ tr_schanuel_tensor_price_is_price k p /\
        FINITE J /\ ~(J = {}) /\ FINITE Ia /\ ~(Ia = {}) /\ FINITE Ib /\
        (!j x. j IN J /\ x IN tr_tensor_layout_fmt L ==> t j x IN ring_carrier k) /\
        (!i. i IN Ia ==> rh_tensor_rate_reads k J L t (a i))
        ==> p (tr_schanuel_tensor_price_raw_obj k (rh_tensor_rate_stamp k L J t Ib b)) <=
            p (tr_schanuel_tensor_price_raw_obj k (L,\x. ring_sum k J (\j. t j x))) +
            (tr_schanuel_tensor_price_price_width k p (ixsum Ia Ib) (ixcase a b) -
             tr_schanuel_tensor_price_price_width k p Ia a) * tr_tensor_bits J`;;

let rh_tensor_rate_label_copy_bound = new_definition
 `rh_tensor_rate_label_copy_bound (aty:A->bool) (sty:S->bool) <=>
    rh_tensor_rate_label_copy_bound_copy aty sty`;;
