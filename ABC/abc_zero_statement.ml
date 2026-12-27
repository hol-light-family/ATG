(* ========================================================================= *)
(* The statement of the projection of points of high Witt index (section 3   *)
(* of the paper), with integer A, delta = 1 and a perfect field of           *)
(* characteristic p: abc_zero_projection (the bases of the points of high    *)
(* index lie in the zero set of a nonzero polynomial of bounded degree). Its *)
(* univariate consequence (boundedly many bases) is the theorem              *)
(* ABC_ZERO_BAD_BOUND of ABC/abc_zero_main.ml. The costs abc_zero_jump and   *)
(* abc_zero_rise of one elimination step and of one level of descent. Proofs *)
(* in ABC/abc_zero_main.ml.                                                  *)
(*                                                                           *)
(* Encoding.                                                                 *)
(* - Encodings of ABC/abc_witt_defs.ml: the polynomial is f IN               *)
(*   ring_carrier(abc_witt_wp k s) (variables of type V#num), a point is     *)
(*   z:V->num->K with every z i in the carrier of abc_witt_w p s k, the base *)
(*   of z i is z i 0, the weighted degree predicates are abc_witt_deg        *)
(*   (weight at most d) and abc_witt_low (weight at least d), the            *)
(*   translation by z is abc_witt_shift p s k z. The polynomial in the bases *)
(*   is g in poly_ring k (:V), with the degree poly_deg k g and the values   *)
(*   poly_evaluate k g x.                                                    *)
(* - A perfect field of characteristic p is a ring k with perfect_field k    *)
(*   and ring_char k = p.                                                    *)
(* - abc_zero_projection (:V) (:K) has phantom arguments for two types: the  *)
(*   type V of the indices of the Witt vectors, with the hypothesis          *)
(*   FINITE(:V) and their number CARD(:V), and the type K of the fields; the *)
(*   fields are all rings k:K ring on the phantom type, so the threshold P0  *)
(*   is uniform in them. The statement is for all p >= P0 (as the threshold  *)
(*   can be chosen, no hypothesis p distinct from 2 is needed).              *)
(* - No constant names the univariate consequence: it is stated and proved   *)
(*   in one piece as ABC_ZERO_BAD_BOUND in ABC/abc_zero_main.ml (encoding in *)
(*   the header of that file), and that theorem is cited where it is used.   *)
(* Priority: real (weights).                                                 *)
(* ========================================================================= *)

type_invention_error := false;;
needs "Library/fieldtheory.ml";;
needs "ABC/abc_witt_defs.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* Costs of elimination and descent.                                         *)
(* ------------------------------------------------------------------------- *)

let abc_zero_jump = new_definition
 `abc_zero_jump (a:num) = (a + 1) * a`;;

let abc_zero_rise = new_definition
 `abc_zero_rise (b:num) (a:num) = 2 * (b + 1) * ITER b abc_zero_jump a`;;

(* ------------------------------------------------------------------------- *)
(* Projection of the points of high index.                                   *)
(* ------------------------------------------------------------------------- *)

let abc_zero_projection = new_definition
 `abc_zero_projection (vty:V->bool) (kty:K->bool) <=>
    !s A. ~(s = 0) /\ FINITE(:V)
          ==> ?P0. !p. P0 <= p
                 ==> !(k:K ring) (f:(V#num->num)->K).
                       prime p /\ perfect_field k /\ ring_char k = p /\
                       f IN ring_carrier(abc_witt_wp k s) /\
                       ~(f = poly_0 k) /\
                       abc_witt_deg k (abc_witt_wt p) (&A * &p pow (s - 1)) f
                       ==> ?g. g IN ring_carrier(poly_ring k (:V)) /\
                               ~(g = poly_0 k) /\
                               poly_deg k g <=
                               ITER (s - 1) (abc_zero_rise (CARD(:V))) A /\
                               !z. (!i. z i IN
                                        ring_carrier(abc_witt_w p s k)) /\
                                   abc_witt_low k (abc_witt_wt p)
                                     (&p pow (s - 1)) (abc_witt_shift p s k z f)
                                   ==> poly_evaluate k g (\i. z i 0) =
                                       ring_0 k`;;
