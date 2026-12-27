(* ========================================================================= *)
(* The copy law (Corollary 4.1: copy cost of readable labels and the         *)
(* entropy lower bound) and the triangle width law (Lemma 4.3: twice the     *)
(* width of a triangle is at most its perimeter), as predicates. They are    *)
(* proved as RH_TENSOR_RATE_ENTROPY_COPY_LAW (RH/rh_tensor_rate_entropy.ml)  *)
(* and RH_TENSOR_RATE_TRIANGLE_WIDTH_LAW                                     *)
(* (Tensor/rh_tensor_rate_triangle.ml).                                      *)
(* (The numbers of statements are those of the preprint "Arithmetic tensor   *)
(* geometry" of OpenAI, edition of 11 December 2026.)                        *)
(*                                                                           *)
(*   rh_tensor_rate_copy_law (:A) (:S)            the copy law               *)
(*   rh_tensor_rate_triangle_width_law (:A) (:S)  the triangle width law     *)
(*                                                                           *)
(* Encoding (Tensor/rh_tensor_rate_basic.ml).                                *)
(* - The predicates are polymorphic in the coefficient type A and the site   *)
(*   types, with phantom arguments used as (:A), (:S) (otherwise unused).    *)
(*   The index sets and formats inside the definitions are finite sets of    *)
(*   idx: the label alphabet J and the index sets Ia, Ib of the site maps    *)
(*   a, b; the two site maps together are ixcase a b on ixsum Ia Ib. That a  *)
(*   tensor t j is not zero is a nonzero value on the format. The logarithm  *)
(*   to base 2 is rh_tensor_rate_logb2 (0 at 0).                             *)
(* - A rate system is p with rh_tensor_rate_is_rates k (:S) p; the three     *)
(*   sites of a triangle are a:num->S with the index set numbers below 3.    *)
(* Arithmetic priority: real.                                                *)
(* ========================================================================= *)

type_invention_error := false;;
needs "Tensor/rh_tensor_rate_basic.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

let rh_tensor_rate_copy_law = new_definition
 `rh_tensor_rate_copy_law (aty:A->bool) (sty:S->bool) <=>
    !(k:A ring) (p:(S)layout#(idx->A)->real) (L:(S)layout) (J:idx->bool)
     (t:idx->idx->A) (Ia:idx->bool) (a:idx->S).
        field k /\ rh_tensor_rate_is_rates k (:S) p /\
        FINITE J /\ ~(J = {}) /\ FINITE Ia /\ ~(Ia = {}) /\
        (!j x. j IN J /\ x IN tr_tensor_layout_fmt L ==> t j x IN ring_carrier k) /\
        (!i. i IN Ia ==> rh_tensor_rate_reads k J L t (a i))
        ==> (!(Ib:idx->bool) (b:idx->S).
                FINITE Ib
                ==> p (tr_schanuel_tensor_price_raw_obj k
                         (rh_tensor_rate_stamp k L J t Ib b)) <=
                    p (tr_schanuel_tensor_price_raw_obj k
                         (L,\x. ring_sum k J (\j. t j x))) +
                    (rh_tensor_rate_rates_width k p (ixsum Ia Ib) (ixcase a b) -
                     rh_tensor_rate_rates_width k p Ia a) * tr_tensor_bits J) /\
            (!w. (!j. j IN J ==> &0 <= w j) /\
                 (!j. j IN J /\ &0 < w j
                      ==> ?x. x IN tr_tensor_layout_fmt L /\ ~(t j x = ring_0 k)) /\
                 sum J w = &1
                 ==> rh_tensor_rate_rates_width k p Ia a *
                     --(sum J (\j. w j * rh_tensor_rate_logb2 (w j))) +
                     sum J (\j. w j * p (tr_schanuel_tensor_price_raw_obj k (L,t j)))
                     <= p (tr_schanuel_tensor_price_raw_obj k
                             (L,\x. ring_sum k J (\j. t j x))))`;;

let rh_tensor_rate_triangle_width_law = new_definition
 `rh_tensor_rate_triangle_width_law (aty:A->bool) (sty:S->bool) <=>
    !(k:A ring) (p:(S)layout#(idx->A)->real) (a:num->S).
        field k /\ rh_tensor_rate_is_rates k (:S) p
        ==> &2 * rh_tensor_rate_rates_width k p {i:num | i < 3} a <=
            rh_tensor_rate_rates_d k p (a 0) (a 1) +
            rh_tensor_rate_rates_d k p (a 1) (a 2) +
            rh_tensor_rate_rates_d k p (a 2) (a 0)`;;

