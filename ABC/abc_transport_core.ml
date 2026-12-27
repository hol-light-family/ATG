(* ========================================================================= *)
(* Transport primitives (paper, section 7): the discrepancy of a transport   *)
(* matrix on packet coordinates (abc_transport_discrepancy), reduction of    *)
(* an integer matrix modulo p (abc_transport_red), the logarithmic row-sum   *)
(* bound abc_transport_row_cost, the matching relation abc_transport_match   *)
(* (two lists agree after a permutation outside a small exceptional set)     *)
(* and the equal-fibers relation abc_transport_even_fibers.                  *)
(*                                                                           *)
(* Encoding.                                                                 *)
(* - Lists are indexed by sets: a list is x:I->G on a set s:I->bool;         *)
(*   FINITE s is a hypothesis of the theorems that need it. Matrices are     *)
(*   functions a:K->L->A in the style of Library/rmatrix.ml (rows and        *)
(*   columns indexed by sets given separately); the predicates only look at  *)
(*   the entries indexed by those sets.                                      *)
(* - abc_transport_discrepancy r x y R is the discrepancy over the ring r:   *)
(*   x j and y i are matrices V x B, R is a matrix I x I, and the result is  *)
(*   the function on pairs                                                   *)
(*     (i,v) (j,b) |-> (R i j) times (x j v b - y i v b).                    *)
(*   It is a total function (not restricted to index sets).                  *)
(* - abc_transport_red p R reduces an integer matrix modulo p: the entries   *)
(*   are R i j rem &p, the elements of integer_mod_ring p, i.e.              *)
(*   ring_of_int (integer_mod_ring p) applied entrywise.                     *)
(* - abc_transport_row_cost s t R h: for every row i IN s, the sum over the  *)
(*   columns j IN t of abs(real_of_int(R i j)) is at most exp h.             *)
(* - abc_transport_match s x y l: some permutation e of s (e permutes s)     *)
(*   has CARD of i IN s with x i <> y (e i) at most l times CARD s.          *)
(* - abc_transport_even_fibers t s f: f maps t into s and all fibers over    *)
(*   points of s have the same CARD. The theorems assume the domain finite.  *)
(* Priority: real.                                                           *)
(* ========================================================================= *)

type_invention_error := false;;
needs "Tensor/tr_matrix_approx_defs.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* Discrepancy and reduction modulo p.                                       *)
(* ------------------------------------------------------------------------- *)

let abc_transport_discrepancy = new_definition
 `abc_transport_discrepancy (r:A ring) (x:I->V->B->A) (y:I->V->B->A)
                            (R:I->I->A) =
        \(u:I#V) (w:I#B).
           ring_mul r (R (FST u) (FST w))
             (ring_sub r (x (FST w) (SND u) (SND w))
                         (y (FST u) (SND u) (SND w)))`;;

let abc_transport_red = new_definition
 `abc_transport_red (p:num) (R:I->J->int) = \i j. R i j rem &p`;;

(* ------------------------------------------------------------------------- *)
(* Row costs at infinity.                                                    *)
(* ------------------------------------------------------------------------- *)

let abc_transport_row_cost = new_definition
 `abc_transport_row_cost (s:I->bool) (t:J->bool) (R:I->J->int) (h:real) <=>
        !i. i IN s ==> sum t (\j. abs(real_of_int(R i j))) <= exp h`;;

(* ------------------------------------------------------------------------- *)
(* Matching up to permutation, equal fibers.                                 *)
(* ------------------------------------------------------------------------- *)

let abc_transport_match = new_definition
 `abc_transport_match (s:I->bool) (x:I->G) (y:I->G) (l:real) <=>
        ?e. e permutes s /\
            &(CARD {i | i IN s /\ ~(x i = y (e i))}) <= l * &(CARD s)`;;

let abc_transport_even_fibers = new_definition
 `abc_transport_even_fibers (t:J->bool) (s:I->bool) (f:J->I) <=>
        (!j. j IN t ==> f j IN s) /\
        (!a b. a IN s /\ b IN s
               ==> CARD {j | j IN t /\ f j = a} =
                   CARD {j | j IN t /\ f j = b})`;;
