(* ========================================================================= *)
(* Exponential rates, tensors deployed at sites, spanning edge sets, the     *)
(* restriction content of wiring and the cost laws of a rate system. The     *)
(* wiring is proved in RH/rh_tensor_rate_restriction.ml                      *)
(* (RH_TENSOR_RATE_WIRING), the cost laws in RH/rh_tensor_rate_distance.ml   *)
(* (RH_TENSOR_RATE_RATES_RULES).                                             *)
(*                                                                           *)
(*   rh_tensor_rate_rates_rho k p x        the exponential rate of x         *)
(*   rh_tensor_rate_deployed k J D t f     the tensor t deployed at the      *)
(*                                         sites f i                         *)
(*   rh_tensor_rate_spans Is f J a b       the edges a j, b j span the       *)
(*                                         sites f i                         *)
(*   rh_tensor_rate_wiring k (:S)          the restriction content of wiring *)
(*   rh_tensor_rate_placement_rules k p    the cost laws of a rate system    *)
(*                                                                           *)
(* Encoding (Tensor/rh_tensor_rate_basic.ml).                                *)
(* - Index sets and alphabets inside the predicates are finite sets of       *)
(*   idx: index sets Is, J:idx->bool, alphabets D:idx->idx->bool, formats    *)
(*   X, Y. The definitions rh_tensor_rate_deployed and rh_tensor_rate_spans  *)
(*   take index sets of any type. A tensor on the product of the alphabets   *)
(*   is a tensor on the format ixpi J D; products of objects over J are      *)
(*   tr_schanuel_tensor_price_obj_product; a tensor on a product of two      *)
(*   formats is a tensor on ixprod X Y.                                      *)
(* - rh_tensor_rate_wiring is a predicate on the ring k with a phantom       *)
(*   site argument (:S); that X is not empty is ~(X = {}).                   *)
(* - rh_tensor_rate_placement_rules is a predicate on a function p (the      *)
(*   users assume rh_tensor_rate_is_rates k (:S) p). The pair of the sites   *)
(*   a, b is the family \x:bool. if x then a else b over (:bool); the        *)
(*   range of f is IMAGE f Is; the soft max law is rh_tensor_rate_soft_eq.   *)
(* Arithmetic priority: real.                                                *)
(* ========================================================================= *)
(* Pruned for this repository: 5 of the 11 theorems of this file are kept.   *)

type_invention_error := false;;
needs "Tensor/rh_tensor_rate_basic.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

let rh_tensor_rate_rates_rho = new_definition
 `rh_tensor_rate_rates_rho (k:A ring) (p:(S)layout#(idx->A)->real) x =
    if x = tr_schanuel_tensor_price_obj_zero k then &0 else &2 rpow p x`;;

let rh_tensor_rate_deployed = new_definition
 `rh_tensor_rate_deployed (k:A ring) (J:B->bool) (D:B->idx->bool) (t:idx->A) (f:B->S) =
    tr_schanuel_tensor_price_raw_obj k
      (tr_tensor_layout_pi J (\i. tr_tensor_layout_atom (f i) (D i)),t)`;;

let rh_tensor_rate_spans = new_definition
 `rh_tensor_rate_spans (Is:B->bool) (f:B->S) (J:C->bool) (a:C->S) (b:C->S) <=>
    !c. (!j. j IN J ==> (a j IN c <=> b j IN c))
        ==> !i i'. i IN Is /\ i' IN Is ==> (f i IN c <=> f i' IN c)`;;

(* ------------------------------------------------------------------------- *)
(* Wiring.                                                                   *)
(* ------------------------------------------------------------------------- *)

let rh_tensor_rate_wiring = new_definition
 `rh_tensor_rate_wiring (k:A ring) (sty:S->bool) <=>
    (!(Is:idx->bool) (f:idx->S) (J:idx->bool) (a:idx->S) (b:idx->S) X.
        FINITE Is /\ FINITE J /\ rh_tensor_rate_spans Is f J a b /\
        FINITE X /\ ~(X = {})
        ==> tr_schanuel_tensor_price_obj_res k
              (tr_schanuel_tensor_price_obj_product k J
                 (\j. tr_schanuel_tensor_price_raw_obj k
                        (tr_schanuel_tensor_price_raw_edge k (a j) (b j) X)))
              (tr_schanuel_tensor_price_raw_obj k
                 (tr_schanuel_tensor_price_raw_label k Is f X))) /\
    (!(Is:idx->bool) (f:idx->S) i j X.
        FINITE Is /\ i IN Is /\ j IN Is /\ FINITE X /\ ~(X = {})
        ==> tr_schanuel_tensor_price_obj_res k
              (tr_schanuel_tensor_price_raw_obj k
                 (tr_schanuel_tensor_price_raw_label k Is f X))
              (tr_schanuel_tensor_price_raw_obj k
                 (tr_schanuel_tensor_price_raw_edge k (f i) (f j) X))) /\
    (!(a:S) b c X.
        FINITE X /\ ~(X = {})
        ==> tr_schanuel_tensor_price_obj_res k
              (tr_schanuel_tensor_price_obj_mul k
                 (tr_schanuel_tensor_price_raw_obj k
                    (tr_schanuel_tensor_price_raw_edge k a b X))
                 (tr_schanuel_tensor_price_raw_obj k
                    (tr_schanuel_tensor_price_raw_edge k b c X)))
              (tr_schanuel_tensor_price_raw_obj k
                 (tr_schanuel_tensor_price_raw_edge k a c X))) /\
    (!(L:(S)layout) (Y:idx->bool) (t:idx->A) (a:S) b.
        FINITE Y /\
        (!x y. x IN tr_tensor_layout_fmt L /\ y IN Y ==> t (ixpair x y) IN ring_carrier k)
        ==> tr_schanuel_tensor_price_obj_res k
              (tr_schanuel_tensor_price_obj_mul k
                 (tr_schanuel_tensor_price_raw_obj k
                    (tr_tensor_layout_prod L (tr_tensor_layout_atom a Y),t))
                 (tr_schanuel_tensor_price_raw_obj k
                    (tr_schanuel_tensor_price_raw_edge k a b Y)))
              (tr_schanuel_tensor_price_raw_obj k
                 (tr_tensor_layout_prod L (tr_tensor_layout_atom b Y),t)))`;;

(* ------------------------------------------------------------------------- *)
(* Cost laws of a rate system.                                               *)
(* ------------------------------------------------------------------------- *)

let rh_tensor_rate_placement_rules = new_definition
 `rh_tensor_rate_placement_rules (k:A ring) (p:(S)layout#(idx->A)->real) <=>
    (!a. rh_tensor_rate_rates_d k p a a = &0) /\
    (!a b. rh_tensor_rate_rates_d k p a b = rh_tensor_rate_rates_d k p b a) /\
    (!a b. &0 <= rh_tensor_rate_rates_d k p a b) /\
    (!a b c. rh_tensor_rate_rates_d k p a c <=
             rh_tensor_rate_rates_d k p a b + rh_tensor_rate_rates_d k p b c) /\
    (!(Is:idx->bool) (f:idx->S) (J:idx->bool) (g:idx->S).
        FINITE Is /\ FINITE J /\ IMAGE f Is SUBSET IMAGE g J
        ==> rh_tensor_rate_rates_width k p Is f <= rh_tensor_rate_rates_width k p J g) /\
    (!(Is:idx->bool) (f:idx->S) X.
        FINITE Is /\ FINITE X /\ ~(X = {})
        ==> p (tr_schanuel_tensor_price_raw_obj k
                 (tr_schanuel_tensor_price_raw_label k Is f X)) =
            rh_tensor_rate_rates_width k p Is f * tr_tensor_bits X) /\
    (!a b X.
        FINITE X /\ ~(X = {})
        ==> p (tr_schanuel_tensor_price_raw_obj k
                 (tr_schanuel_tensor_price_raw_edge k a b X)) =
            rh_tensor_rate_rates_d k p a b * tr_tensor_bits X) /\
    (!a b. rh_tensor_rate_rates_width k p (:bool) (\x. if x then a else b) =
           rh_tensor_rate_rates_d k p a b) /\
    (!(Is:idx->bool) (f:idx->S) i j.
        FINITE Is /\ i IN Is /\ j IN Is
        ==> rh_tensor_rate_rates_d k p (f i) (f j) <= rh_tensor_rate_rates_width k p Is f) /\
    (!(Is:idx->bool) (f:idx->S) (J:idx->bool) (a:idx->S) (b:idx->S).
        FINITE Is /\ FINITE J /\ rh_tensor_rate_spans Is f J a b
        ==> rh_tensor_rate_rates_width k p Is f <=
            sum J (\j. rh_tensor_rate_rates_d k p (a j) (b j))) /\
    (!(Is:idx->bool) (D:idx->idx->bool) (t:idx->A) (f:idx->S) (g:idx->S).
        FINITE Is /\ (!i. i IN Is ==> FINITE (D i)) /\
        (!x. x IN ixpi Is D ==> t x IN ring_carrier k)
        ==> abs(p (rh_tensor_rate_deployed k Is D t f) -
                p (rh_tensor_rate_deployed k Is D t g)) <=
            sum Is (\i. rh_tensor_rate_rates_d k p (f i) (g i) * tr_tensor_bits (D i))) /\
    (!(Is:idx->bool) (f:idx->S) (L:(S)layout) (J:idx->bool) (t:idx->idx->A).
        FINITE Is /\ ~(Is = {}) /\ FINITE J /\
        tr_tensor_layout_supp L SUBSET IMAGE f Is /\
        (!j x. j IN J /\ x IN tr_tensor_layout_fmt L ==> t j x IN ring_carrier k) /\
        (?x. x IN tr_tensor_layout_fmt L /\ ~(ring_sum k J (\j. t j x) = ring_0 k))
        ==> ?j. j IN J /\
                (?x. x IN tr_tensor_layout_fmt L /\ ~(t j x = ring_0 k)) /\
                p (tr_schanuel_tensor_price_raw_obj k (L,\x. ring_sum k J (\j. t j x))) <=
                p (tr_schanuel_tensor_price_raw_obj k (L,t j)) +
                rh_tensor_rate_rates_width k p Is f * tr_tensor_bits J) /\
    (!(Is:idx->bool) (f:idx->S) (L:(S)layout) (J:idx->bool) (t:idx->idx->A).
        FINITE Is /\ ~(Is = {}) /\ FINITE J /\
        tr_tensor_layout_supp L SUBSET IMAGE f Is /\
        (!j x. j IN J /\ x IN tr_tensor_layout_fmt L ==> t j x IN ring_carrier k) /\
        (!i. i IN Is ==> rh_tensor_rate_reads k J L t (f i))
        ==> rh_tensor_rate_soft_eq J (rh_tensor_rate_rates_width k p Is f)
              (rh_tensor_rate_rates_rho k p
                 (tr_schanuel_tensor_price_raw_obj k (L,\x. ring_sum k J (\j. t j x))))
              (\j. rh_tensor_rate_rates_rho k p
                     (tr_schanuel_tensor_price_raw_obj k (L,t j))))`;;
