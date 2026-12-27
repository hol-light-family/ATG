(* ========================================================================= *)
(* Statement of the linear retraction theorem (a replacement for a lemma of  *)
(* the paper): for a matrix with the moment conditions and q >= 2, for all   *)
(* large primes p the columns of A are independent mod p (a left inverse b)  *)
(* and there is a linear-form retraction mod p through degree                *)
(* (card I q) DIV 10000 with caps q.                                         *)
(*                                                                           *)
(* Encoding.                                                                 *)
(* - The statement is the predicate abc_polar_line_retraction_statement u v  *)
(*   of universe sets u:A->bool, v:B->bool, in the place of a                *)
(*   quantification over the index types: it quantifies over finite          *)
(*   nonempty II SUBSET u and finite JJ SUBSET v. ABC_POLAR_LINE_RETRACTION  *)
(*   (ABC/abc_polar_linear.ml) proves it for all u, v.                       *)
(* - For all large primes p is ?N. !p. N <= p /\ prime p ==> ...; the        *)
(*   integers modulo p are integer_mod_ring p, the matrix A is cast into     *)
(*   them by ring_of_int, and b has values in                                *)
(*   ring_carrier(integer_mod_ring p).                                       *)
(* - The degree is (CARD II * q) DIV 10000 (natural division).               *)
(* Priority: num.                                                            *)
(* ========================================================================= *)

type_invention_error := false;;
needs "ABC/abc_polar_moments.ml";;
needs "ABC/abc_polar_retraction.ml";;
prioritize_real();;
prioritize_complex();;
prioritize_num();;
type_invention_error := true;;

let abc_polar_line_retraction_statement = new_definition
 `abc_polar_line_retraction_statement (u:A->bool) (v:B->bool) <=>
        !II JJ (A:A->B->int) q.
          FINITE II /\ ~(II = {}) /\ II SUBSET u /\
          FINITE JJ /\ JJ SUBSET v /\
          abc_polar_moments II JJ A /\ 2 <= q
          ==> ?N. !p. N <= p /\ prime p
                      ==> (?b:B->A->int.
                             (!j i. j IN JJ /\ i IN II
                                    ==> b j i IN
                                        ring_carrier(integer_mod_ring p)) /\
                             (!j l. j IN JJ /\ l IN JJ
                                    ==> ring_sum (integer_mod_ring p) II
                                          (\i. ring_mul (integer_mod_ring p)
                                                 (b j i)
                                                 (ring_of_int
                                                    (integer_mod_ring p)
                                                    (A i l))) =
                                        (if j = l
                                         then ring_1 (integer_mod_ring p)
                                         else ring_0 (integer_mod_ring p)))) /\
                          (?L. abc_polar_line_retraction (integer_mod_ring p)
                                 II JJ
                                 (\i j. ring_of_int (integer_mod_ring p)
                                                    (A i j))
                                 ((CARD II * q) DIV 10000) q L)`;;
