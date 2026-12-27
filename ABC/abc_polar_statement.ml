(* ========================================================================= *)
(* Equivariant polarization (paper section 5), the interface used by the     *)
(* decoders of section 6: a linear map T from the scalar polynomials on J    *)
(* many Witt variables of length s over the integers modulo p to those on    *)
(* I many, sending 1 to 1, of degree at most d in each channel, carrying     *)
(* jet congruences through weight D at z to jet congruences at the encoded   *)
(* point A z (abc_polar_polarization). The statement that such maps exist    *)
(* for all large primes is the theorem ABC_POLAR_POLAR of                    *)
(* ABC/abc_polar.ml.                                                         *)
(*                                                                           *)
(* Encoding.                                                                 *)
(* - Witt vectors, scalar polynomials, weights and jets are those of         *)
(*   ABC/abc_witt_defs.ml: the Witt vectors are the ring abc_witt_w p s      *)
(*   (integer_mod_ring p) on sequences num->int, the slot weight is          *)
(*   abc_witt_wt p, the bound on the weighted degree is abc_witt_deg, and    *)
(*   the jet congruence is abc_witt_jet p s (integer_mod_ring p) z r f g     *)
(*   with z:B->num->int.                                                     *)
(* - The index sets are finite carrier sets II:A->bool, JJ:B->bool. The      *)
(*   scalar polynomials on JJ are therefore the ring                         *)
(*   poly_ring (integer_mod_ring p) (JJ CROSS {h | h < s}), a subring of     *)
(*   abc_witt_wp (ABC/abc_witt_defs.ml), which is over the whole variable    *)
(*   type; likewise for II.                                                  *)
(* - A polarization is the predicate abc_polar_polarization II JJ A p s D    *)
(*   d Tr (Tr, since T is a HOL constant); Tr is a function, with            *)
(*   abc_polar_poly_linear (ABC/abc_polar_dual_pairing.ml) for its           *)
(*   linearity. The conditions on the degree and on the jets are stated for  *)
(*   polynomials f, g on JJ CROSS {h | h < s}, channels i IN II and tuples   *)
(*   z with z j IN ring_carrier(abc_witt_w p s (integer_mod_ring p)) for     *)
(*   j IN JJ. The encoded point is                                           *)
(*   \i. ring_sum (W) JJ (\j. ring_mul (W) (ring_of_int (W) (A i j)) (z j))  *)
(*   with W for abc_witt_w p s (integer_mod_ring p).                         *)
(* - No constant names the existence statement: it is the theorem            *)
(*   ABC_POLAR_POLAR of ABC/abc_polar.ml, stated for all universe sets       *)
(*   u:A->bool, v:B->bool in the place of a quantification over types,       *)
(*   over finite nonempty II SUBSET u and finite JJ SUBSET v; for all large  *)
(*   primes is ?N. !p. N <= p /\ prime p /\ ~(p = 2) ==> ?Tr. ...            *)
(*   (abc_witt_w is a ring only for odd p: the convention of                 *)
(*   ABC/abc_witt_vec.ml).                                                   *)
(* - The real bounds D and d in it are CARD II * q * P / 10000 and           *)
(*   s * q * P with P = p^(s - 1), where s - 1 is the cut-off subtraction    *)
(*   of natural numbers.                                                     *)
(* Priority: real.                                                           *)
(* ========================================================================= *)

type_invention_error := false;;
needs "ABC/abc_polar_moments.ml";;
needs "ABC/abc_witt_defs.ml";;
needs "ABC/abc_polar_dual_pairing.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* Polarizations.                                                            *)
(* ------------------------------------------------------------------------- *)

let abc_polar_polarization = new_definition
 `abc_polar_polarization (II:A->bool) (JJ:B->bool) (A:A->B->int)
     (p:num) (s:num) (D:real) (d:real)
     (Tr:((B#num->num)->int)->((A#num->num)->int)) <=>
        abc_polar_poly_linear (integer_mod_ring p)
          (JJ CROSS {h | h < s}) (II CROSS {h | h < s}) Tr /\
        Tr (poly_1 (integer_mod_ring p)) = poly_1 (integer_mod_ring p) /\
        (!f i. f IN ring_carrier(poly_ring (integer_mod_ring p)
                                           (JJ CROSS {h | h < s})) /\
               i IN II
               ==> abc_witt_deg (integer_mod_ring p)
                     (\x. if FST x = i then abc_witt_wt p x else &0)
                     d (Tr f)) /\
        (!f g (z:B->num->int) rho.
            f IN ring_carrier(poly_ring (integer_mod_ring p)
                                        (JJ CROSS {h | h < s})) /\
            g IN ring_carrier(poly_ring (integer_mod_ring p)
                                        (JJ CROSS {h | h < s})) /\
            (!j. j IN JJ
                 ==> z j IN
                     ring_carrier(abc_witt_w p s (integer_mod_ring p))) /\
            abc_witt_deg (integer_mod_ring p) (abc_witt_wt p) D f /\
            abc_witt_deg (integer_mod_ring p) (abc_witt_wt p) D g /\
            abc_witt_jet p s (integer_mod_ring p) z rho f g
            ==> abc_witt_jet p s (integer_mod_ring p)
                  (\i. ring_sum (abc_witt_w p s (integer_mod_ring p)) JJ
                         (\j. ring_mul (abc_witt_w p s (integer_mod_ring p))
                                (ring_of_int
                                   (abc_witt_w p s (integer_mod_ring p))
                                   (A i j))
                                (z j)))
                  rho (Tr f) (Tr g))`;;
