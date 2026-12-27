(* ========================================================================= *)
(* Local interpolation kernels for the marginal bound: local factors center, *)
(* old and added, depending on a degeneration parameter t, whose product     *)
(* summed over the fresh inputs y is polynomial in t, with the indicator of  *)
(* the desired copies at t = 0.                                              *)
(*                                                                           *)
(* Encoding. A kernel is four bare functions (center, old, added, poly)      *)
(* with the predicate                                                        *)
(*   rh_marginal_kernel k Is Js Xs L M n m center old added poly.            *)
(* The field is k:A ring; the polynomials are the carrier of                 *)
(* poly_ring k (:1) with evaluation poly_eval. The index sets and the label  *)
(* set are finite sets Is:I->bool, Js:J->bool, Xs:X->bool; L:I->X->G and     *)
(* M:J->X->G are the signal families. A tuple of n labels is a function      *)
(* num->X used on the indices l < n; the sum over the tuples y of m labels   *)
(* is ring_sum over cartesian_product of the indices l < m and Xs; the       *)
(* products over Is and Js are ring_product.                                 *)
(*                                                                           *)
(* The typing is explicit: k is a field and Is, Js, Xs are finite            *)
(* (conjuncts of the predicate); the values of center, old, added lie in     *)
(* the carrier of k for t in the carrier, poly is a polynomial; the two      *)
(* identities (the evaluation at t <> 0 and the value at t = 0) are          *)
(* required for x, u with values in Xs on the indices l < n; the equalities  *)
(* L i o u = ob i and M j o x = p j are agreement on the indices l < n.      *)
(*                                                                           *)
(* Priority: prioritize_num; ring elements are typed.                        *)
(* ========================================================================= *)

type_invention_error := false;;
needs "Tensor/lib_prelude.ml";;
needs "Library/ringtheory.ml";;
prioritize_real();;
prioritize_complex();;
prioritize_num();;
type_invention_error := true;;

let rh_marginal_kernel = new_definition
 `rh_marginal_kernel (k:A ring) (Is:I->bool) (Js:J->bool) (Xs:X->bool)
                     (L:I->X->G) (M:J->X->G) (n:num) (m:num)
                     (center:A->(num->X)->(num->X)->(num->X)->A)
                     (old:A->(num->G)->(num->G)->(num->G)->A)
                     (added:A->(num->G)->(num->G)->A)
                     (poly:(num->X)->(num->X)->(I->num->G)->(J->num->G)
                           ->(1->num)->A) <=>
        field k /\ FINITE Is /\ FINITE Js /\ FINITE Xs /\
        (!t x y u. t IN ring_carrier k ==> center t x y u IN ring_carrier k) /\
        (!t lx ly ob. t IN ring_carrier k
                      ==> old t lx ly ob IN ring_carrier k) /\
        (!t my p. t IN ring_carrier k ==> added t my p IN ring_carrier k) /\
        (!x u ob p. poly x u ob p IN ring_carrier (poly_ring k (:1))) /\
        (!x u ob p t.
            (!l. l < n ==> x l IN Xs /\ u l IN Xs) /\
            t IN ring_carrier k /\ ~(t = ring_0 k)
            ==> poly_eval k (poly x u ob p) t =
                ring_sum k (cartesian_product {l | l < m} (\l. Xs))
                  (\y. ring_mul k (center t x y u)
                         (ring_mul k
                           (ring_product k Is
                              (\i. old t (L i o x) (L i o y) (ob i)))
                           (ring_product k Js
                              (\j. added t (M j o y) (p j)))))) /\
        (!x u ob p.
            (!l. l < n ==> x l IN Xs /\ u l IN Xs)
            ==> poly_eval k (poly x u ob p) (ring_0 k) =
                if (!i l. i IN Is /\ l < n ==> L i (u l) = ob i l) /\
                   (!j l. j IN Js /\ l < n ==> M j (x l) = p j l)
                then ring_1 k else ring_0 k)`;;
