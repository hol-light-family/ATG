(* ========================================================================= *)
(* The predicates of the finite obstruction (abc_seed_certified,             *)
(* abc_seed_gives_probes). The obstruction itself says that for no scale,    *)
(* seed and number field are there, for arbitrarily large T, probe data at   *)
(* the heights T H i with polynomially many rows and columns that admit, at  *)
(* arbitrarily large primes p and some reduction of the integers to Z/p,     *)
(* polynomial certificates at every target (abc_seed_certified).             *)
(*                                                                           *)
(* Encoding.                                                                 *)
(* - Scales, seeds, probe data and certificates as in ABC/abc_scale.ml,      *)
(*   ABC/abc_seed.ml, ABC/abc_probes.ml and ABC/abc_certificate.ml; the      *)
(*   labels are the i < abc_scale_big_n sc.                                  *)
(* - Z/p is integer_mod_ring p; a reduction red (a ring map from O_K to      *)
(*   Z/p) is red:A->int with ring_homomorphism(ring_of_integers k,           *)
(*   integer_mod_ring p) red (an explicit conjunct of                        *)
(*   abc_seed_gives_probes, as prime p); the reduced probes are              *)
(*   \i l r c. red (abc_loose_probe_data_probe d i l r c).                   *)
(*   The cast of the seed integers into the Witt ring is ring_of_int of      *)
(*   abc_witt_w p s (integer_mod_ring p).                                    *)
(* - abc_seed_certified sc seed Td d p red has the prime p explicit and the  *)
(*   field implicit in d (T is written Td, T being a HOL constant), and      *)
(*   abc_seed_gives_probes sc seed k is stated for a ring k:A ring. The      *)
(*   quantifiers for arbitrarily large T and p are explicit: for every       *)
(*   bound there is a larger T (resp. p).                                    *)
(* - The arbitrarily large primes p are odd (prime p /\ ~(p = 2), the        *)
(*   convention of the Witt ring, ABC/abc_witt_vec.ml; no restriction for    *)
(*   arbitrarily large primes).                                              *)
(* - The finite obstruction has no constant of its own: it is the theorem    *)
(*   ABC_FINITE_OBSTRUCTION of ABC/abc_assembly_assemble.ml, for all scales  *)
(*   sc, seeds seed and sets Kc of complex numbers.                          *)
(* - That theorem quantifies over the number fields inside C,                *)
(*   k = subfield_generated complex_ring Kc with number_field k (every       *)
(*   number field embeds into C; the abc proof uses K = Q, the model         *)
(*   subfield_generated complex_ring with the empty set).                    *)
(* Priority: real.                                                           *)
(* ========================================================================= *)

type_invention_error := false;;
needs "ABC/abc_seed.ml";;
needs "ABC/abc_probes.ml";;
needs "ABC/abc_certificate.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

let abc_seed_certified = new_definition
 `abc_seed_certified (sc:real#num) (seed:abc_seed) (Td:num)
                     (d:(A,num)abc_loose_probe_data) (p:num) (red:A->int) <=>
    !target. target < abc_scale_big_n sc
             ==> abc_has_cert (integer_mod_ring p) p (abc_seed_s seed)
                   (abc_seed_axis seed) {i | i < abc_scale_big_n sc}
                   (abc_loose_probe_data_alt d) (abc_loose_probe_data_row d)
                   (abc_loose_probe_data_col d)
                   (\i x. ring_of_int
                            (abc_witt_w p (abc_seed_s seed) (integer_mod_ring p))
                            (abc_seed_z seed i x))
                   (\i l r c. red (abc_loose_probe_data_probe d i l r c))
                   (abc_loose_probe_data_first d) target
                   (abc_scale_cstar sc * &Td * &p pow (abc_seed_s seed - 1))
                   (abc_scale_rho sc * &Td * &p pow (abc_seed_s seed - 1))`;;

let abc_seed_gives_probes = new_definition
 `abc_seed_gives_probes (sc:real#num) (seed:abc_seed) (k:A ring) <=>
    ?growth. !N0. ?Td. N0 <= Td /\
      ?d:(A,num)abc_loose_probe_data.
        abc_probe_data k sc d /\
        (!i. i < abc_scale_big_n sc
             ==> abc_loose_probe_data_h d i = &Td * abc_seed_h seed i) /\
        CARD (abc_loose_probe_data_row d) <= Td EXP growth /\
        CARD (abc_loose_probe_data_col d) <= Td EXP growth /\
        !N1. ?p. N1 <= p /\ prime p /\ ~(p = 2) /\
                 ?red:A->int.
                   ring_homomorphism(ring_of_integers k,integer_mod_ring p) red /\
                   abc_seed_certified sc seed Td d p red`;;
