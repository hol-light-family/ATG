(* ========================================================================= *)
(* Stack bounds, the abstract specification (section 11 of the abc paper).   *)
(* The stack layout at A, L, M, T, the wire fee and benchmark, the           *)
(* copied-mask condition (upper bound), the block condition (lower bound:    *)
(* balanced masks, full transport and probe ranks) and the mirror condition  *)
(* on the placements.                                                        *)
(*                                                                           *)
(*   abc_cost_stack_bound_shape alpha D V delta R           a format         *)
(*   abc_cost_stack_bound_layout a l m t alpha D V delta R  the stack layout *)
(*   abc_cost_stack_bound_fee a l m t alpha D delta         the wire fee     *)
(*   abc_cost_stack_bound_benchmark a l m t alpha D delta R the benchmark    *)
(*   abc_cost_stack_bound_copied k alpha D V delta R z mask copied mask      *)
(*   abc_cost_stack_bound_balanced alpha D mask             balanced mask    *)
(*   abc_cost_stack_bound_has_left_inv k R D p              left inverse     *)
(*   abc_cost_stack_bound_block k alpha D V delta R E C z mask out e p place *)
(*                                                          block condition  *)
(*   abc_cost_stack_bound_mirror a l m t l' m' l0 m0        mirror condition *)
(*                                                                           *)
(* Encoding (as Tensor/rh_price_defs.ml; matrices as in                      *)
(* ABC/abc_cost_probe_rank.ml).                                              *)
(* - The index sets alpha, D, V, delta, R (and E, C in                       *)
(*   abc_cost_stack_bound_block) are formats (sets of idx), explicit         *)
(*   arguments; abc_cost_stack_bound_shape alpha D V delta R is the format   *)
(*   ixprod (ixprod alpha (ixprod D (ixprod V delta))) R with elements       *)
(*   ixpair (ixpair a (ixpair x (ixpair v b))) i, the format of the stack    *)
(*   layout for finite index sets. The sites A, L, M, T are written a, l,    *)
(*   m, t (T is a HOL constant).                                             *)
(* - abc_cost_stack_bound_fee and abc_cost_stack_bound_benchmark: the        *)
(*   logarithm of the number of elements of X is lib_rlog(&(CARD X))         *)
(*   (lib_rlog of Tensor/lib_real_log.ml, 0 at 0; the definitions have no    *)
(*   hypothesis of nonemptiness).                                            *)
(* - abc_cost_stack_bound_copied and abc_cost_stack_bound_block quantify     *)
(*   over the elements of the formats. That z is not zero at a code is       *)
(*   written with ring_0 k.                                                  *)
(* - abc_cost_stack_bound_balanced: there are a FINITE nonempty set J of idx *)
(*   and a bijection e from D onto alpha CROSS J (HOL pairs) with            *)
(*   FST(e x) = mask x.                                                      *)
(* - abc_cost_stack_bound_has_left_inv k R D p: there is q IN rmatrix k D R  *)
(*   with rmatrix_mul k D R D q p = rmatrix_1 k D; R and D are index sets of *)
(*   any types.                                                              *)
(* - abc_cost_stack_bound_block includes the typing of place (from E and C   *)
(*   into V) and of the entries of e and p (in ring_carrier k).              *)
(* - abc_cost_stack_bound_mirror: the scalar multiple by one half is         *)
(*   written (&1 / &2) % l.                                                  *)
(* - The specification itself is not a constant: it is the statement of      *)
(*   ABC_COST_STACK_BOUND_STACK_BOUND in ABC/abc_cost_stack_bound_proof.ml   *)
(*   (polymorphic in the type of the field; the index sets are formats).     *)
(* Arithmetic priority: real.                                                *)
(* ========================================================================= *)
(* Pruned for this repository: 9 of the 10 theorems of this file are kept.   *)

type_invention_error := false;;
needs "Library/rmatrix.ml";;
needs "Tensor/lib_real_log.ml";;
needs "Tensor/rh_price_defs.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

let abc_cost_stack_bound_shape = new_definition
 `abc_cost_stack_bound_shape (alpha:idx->bool) (D:idx->bool) (V:idx->bool)
                             (delta:idx->bool) (R:idx->bool) =
    ixprod (ixprod alpha (ixprod D (ixprod V delta))) R`;;

let abc_cost_stack_bound_layout = new_definition
 `abc_cost_stack_bound_layout (a:real^2) (l:real^2) (m:real^2) (t:real^2)
       (alpha:idx->bool) (D:idx->bool) (V:idx->bool) (delta:idx->bool)
       (R:idx->bool) =
    tr_tensor_layout_prod
      (tr_tensor_layout_prod (tr_tensor_layout_atom a alpha)
         (tr_tensor_layout_prod (tr_tensor_layout_atom l D)
            (tr_tensor_layout_prod (tr_tensor_layout_atom m V)
               (tr_tensor_layout_atom t delta))))
      (tr_tensor_layout_atom t R)`;;

let abc_cost_stack_bound_fee = new_definition
 `abc_cost_stack_bound_fee (a:real^2) (l:real^2) (m:real^2) (t:real^2)
       (alpha:idx->bool) (D:idx->bool) (delta:idx->bool) =
    dist(a,l) * lib_rlog(&(CARD alpha)) +
    dist(l,m) * lib_rlog(&(CARD D)) +
    dist(m,t) * lib_rlog(&(CARD delta))`;;

let abc_cost_stack_bound_benchmark = new_definition
 `abc_cost_stack_bound_benchmark (a:real^2) (l:real^2) (m:real^2) (t:real^2)
       (alpha:idx->bool) (D:idx->bool) (delta:idx->bool) (R:idx->bool) =
    abc_cost_stack_bound_fee a l m t alpha D delta +
    dist(m,t) * lib_rlog(&(CARD R))`;;

let abc_cost_stack_bound_copied = new_definition
 `abc_cost_stack_bound_copied (k:A ring) (alpha:idx->bool) (D:idx->bool)
       (V:idx->bool) (delta:idx->bool) (R:idx->bool) (z:idx->A)
       (mask:idx->idx) <=>
    !a x v b i.
        a IN alpha /\ x IN D /\ v IN V /\ b IN delta /\ i IN R /\
        ~(z (ixpair (ixpair a (ixpair x (ixpair v b))) i) = ring_0 k)
        ==> a = mask x`;;

let abc_cost_stack_bound_balanced = new_definition
 `abc_cost_stack_bound_balanced (alpha:idx->bool) (D:idx->bool)
                                (mask:idx->idx) <=>
    ?(J:idx->bool) (e:idx->idx#idx).
        FINITE J /\ ~(J = {}) /\ BIJ e D (alpha CROSS J) /\
        !x. x IN D ==> FST(e x) = mask x`;;

let abc_cost_stack_bound_has_left_inv = new_definition
 `abc_cost_stack_bound_has_left_inv (k:A ring) (R:I->bool) (D:J->bool)
                                    (p:I->J->A) <=>
    ?q. q IN rmatrix k D R /\ rmatrix_mul k D R D q p = rmatrix_1 k D`;;

let abc_cost_stack_bound_block = new_definition
 `abc_cost_stack_bound_block (k:A ring) (alpha:idx->bool) (D:idx->bool)
       (V:idx->bool) (delta:idx->bool) (R:idx->bool) (E:idx->bool)
       (C:idx->bool) (z:idx->A) (mask:idx->idx) (out:idx->idx)
       (e:idx->idx->A) (p:idx->idx->A) (place:idx->idx->idx) <=>
    (!y c. y IN E /\ c IN C ==> place y c IN V) /\
    (!y x. y IN E /\ x IN D ==> e y x IN ring_carrier k) /\
    (!i c. i IN R /\ c IN C ==> p i c IN ring_carrier k) /\
    (!a x y c b i.
        a IN alpha /\ x IN D /\ y IN E /\ c IN C /\ b IN delta /\ i IN R
        ==> z (ixpair (ixpair a (ixpair x (ixpair (place y c) b))) i) =
            if a = mask x /\ b = out y then ring_mul k (e y x) (p i c)
            else ring_0 k) /\
    abc_cost_stack_bound_balanced alpha D mask /\
    abc_cost_stack_bound_balanced delta E out /\
    CARD D = CARD E /\
    abc_cost_stack_bound_has_left_inv k E D e /\
    abc_cost_stack_bound_has_left_inv k R C p`;;

let abc_cost_stack_bound_mirror = new_definition
 `abc_cost_stack_bound_mirror (a:real^2) (l:real^2) (m:real^2) (t:real^2)
       (l':real^2) (m':real^2) (l0:real^2) (m0:real^2) <=>
    dist(a,l') = dist(a,l) /\
    dist(l',m') = dist(l,m) /\
    dist(m',t) = dist(m,t) /\
    l0 = (&1 / &2) % l + (&1 / &2) % l' /\
    m0 = (&1 / &2) % m + (&1 / &2) % m' /\
    dist(a,t) = dist(a,l0) + dist(l0,m0) + dist(m0,t)`;;
