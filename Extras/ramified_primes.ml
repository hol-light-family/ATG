(* ========================================================================= *)
(* The prime ideals of prime norm in a Galois extension of number fields     *)
(* against the exponents of the primes in the discriminant: the prime        *)
(* ideals of the upper field against the prime ideals of the lower field     *)
(* that split completely, and the prime ideals of the lower field that are   *)
(* ramified.                                                                 *)
(*                                                                           *)
(*   RMP_GALOIS_NORM_PRIME_CARD                                              *)
(*     |- !(h:A->B) k l q.                                                   *)
(*            number_field l /\ galois_extension(k,l) h /\ prime q           *)
(*            ==> &(extension_degree(k,l) h) *                               *)
(*                &(CARD {p | prime_ideal (ring_of_integers k) p /\          *)
(*                            ~(p = {ring_0 k}) /\                           *)
(*                            ideal_norm (ring_of_integers k) p = q /\       *)
(*                            totally_split                                  *)
(*                             (ring_of_integers k,ring_of_integers l)       *)
(*                             h p})                                         *)
(*                <= &(CARD {P | prime_ideal (ring_of_integers l) P /\       *)
(*                               ~(P = {ring_0 l}) /\                        *)
(*                               ideal_norm (ring_of_integers l) P = q}) /\  *)
(*                &(CARD {P | prime_ideal (ring_of_integers l) P /\          *)
(*                            ~(P = {ring_0 l}) /\                           *)
(*                            ideal_norm (ring_of_integers l) P = q})        *)
(*                <= &(extension_degree(k,l) h) *                            *)
(*                   &(CARD {p | prime_ideal (ring_of_integers k) p /\       *)
(*                               ~(p = {ring_0 k}) /\                        *)
(*                               ideal_norm (ring_of_integers k) p = q /\    *)
(*                               totally_split                               *)
(*                                (ring_of_integers k,ring_of_integers l)    *)
(*                                h p}) +                                    *)
(*                   &(index q (num_of_int                                   *)
(*                               (abs(number_field_discriminant l))))        *)
(*   RMP_GALOIS_RAMIFIED_CARD                                                *)
(*     |- !(h:A->B) k l q.                                                   *)
(*            number_field l /\ galois_extension(k,l) h /\ prime q           *)
(*            ==> extension_degree(k,l) h *                                  *)
(*                CARD {p | prime_ideal (ring_of_integers k) p /\            *)
(*                          ~(p = {ring_0 k}) /\                             *)
(*                          ideal_norm (ring_of_integers k) p = q /\         *)
(*                          ~unramified                                      *)
(*                            (ring_of_integers k,ring_of_integers l) h p}   *)
(*                <= 2 * index q (num_of_int                                 *)
(*                                 (abs(number_field_discriminant l)))       *)
(*                                                                           *)
(* In the usual notation. Let l be a number field that is Galois over a      *)
(* subfield k, of the degree [l:k], and d_l its discriminant; let q be a     *)
(* prime number and v_q(d_l) the exponent of q in d_l. Write c_l(q) for the  *)
(* number of the nonzero prime ideals of l of norm q, s(q) for the number    *)
(* of the nonzero prime ideals of k of norm q that split completely in l,    *)
(* and u(q) for the number of those that are not unramified in l. Then       *)
(*                                                                           *)
(*   [l:k] s(q) <= c_l(q) <= [l:k] s(q) + v_q(d_l),                          *)
(*   [l:k] u(q) <= 2 v_q(d_l).                                               *)
(*                                                                           *)
(* The exponents v_q(d_l) add up to little: their sum over the primes q of   *)
(* an interval [x,y], times log x, is at most log |d_l| (LPI_LOG_INDEX_SUM   *)
(* of Extras/least_prime_ideal.ml). So, up to that, a count of the prime     *)
(* ideals of degree one of l is [l:k] times a count of the prime ideals of   *)
(* degree one of k that split completely in l, and the prime ideals of       *)
(* degree one of k that are ramified in l do not count. For the prime        *)
(* subfield of l in the place of k the first statement is                    *)
(* LPI_GALOIS_NORM_PRIME_CARD of Extras/least_prime_ideal.ml, which is       *)
(* written with the prime numbers in the place of the prime ideals of the    *)
(* prime subfield. In the statements:                                        *)
(*                                                                           *)
(* - number_field l (ANT/numfield.ml of HOL Light) says that the ring l,     *)
(*   with elements of the type B, is a number field, and                     *)
(*   galois_extension(k,l) h (Library/galois.ml) that the homomorphism       *)
(*   h:A->B makes l a Galois extension of the field k: normal and            *)
(*   separable. Then k is a number field, and extension_degree(k,l) h is     *)
(*   the degree [l:k]. The trivial extension, l = k with the identity, is    *)
(*   allowed.                                                                *)
(* - The p with prime_ideal (ring_of_integers k) p other than {ring_0 k}     *)
(*   are the nonzero prime ideals of the ring of integers of k, and          *)
(*   ideal_norm (ring_of_integers k) p (ANT/ideal_norm.ml) is the norm of    *)
(*   p, the number of the residue classes. The norm of a nonzero prime       *)
(*   ideal is a prime number if and only if its residue degree over Q is     *)
(*   one (NUMBER_FIELD_PRIME_IDEAL_DEGREE_ONE of ANT/prime_split.ml).        *)
(* - totally_split (ring_of_integers k,ring_of_integers l) h p               *)
(*   (ANT/splitting_types.ml) says that every prime ideal of l above p (one  *)
(*   that contains the image of p) has the ramification index 1 and the      *)
(*   residue degree 1 over p. unramified says that each of them has the      *)
(*   ramification index 1 and a separable extension of residue fields; for   *)
(*   the nonzero prime ideals of a ring of integers the first condition is   *)
(*   enough (NUMBER_FIELD_UNRAMIFIED_EQ_WEAKLY_UNRAMIFIED).                  *)
(* - index q (num_of_int(abs(number_field_discriminant l))) is v_q(d_l):     *)
(*   index is the exponent of a prime in a natural number                    *)
(*   (Library/prime.ml), and number_field_discriminant l                     *)
(*   (ANT/discriminant.ml) is the discriminant, an integer that is not 0.    *)
(*   In the first statement & embeds the natural numbers in the real         *)
(*   numbers; the second is a statement on natural numbers.                  *)
(*                                                                           *)
(* The route. Write e(P/p) and f(P/p) for the ramification index and the     *)
(* residue degree of a prime ideal P of l over the prime ideal p of k below  *)
(* it, and e(P/Q), f(P/Q) for those over the rational numbers.               *)
(*                                                                           *)
(* - Dedekind's theorem on the discriminant, in the form                     *)
(*   NUMBER_FIELD_DISCRIMINANT_PRIME_EXPONENT_GE of                          *)
(*   ANT/different_exponent.ml: v_q(d_l) is at least the sum of              *)
(*   f(P/Q) (e(P/Q) - 1) over the prime ideals P of l above q.               *)
(* - If p is a prime ideal of k of norm q, then a prime ideal P above p      *)
(*   lies above q, f(P/Q) = f(P/p) (as p has the residue degree one) and     *)
(*   e(P/Q) >= e(P/p), by the tower laws (RMP_PRIME_ABOVE_TOWER). A prime    *)
(*   ideal of l lies above one prime ideal of k only. So, for every set of   *)
(*   prime ideals p of k of norm q, the sum of f(P/Q) (e(P/Q) - 1) over the  *)
(*   p of the set and the P above p is at most v_q(d_l)                      *)
(*   (RMP_EXPONENT_SUM_ABOVE; RMP_NSUM_DISJOINT_LE is the general fact on    *)
(*   sums over disjoint sets).                                               *)
(* - In a Galois extension, r e f = [l:k] for the number r of the prime      *)
(*   ideals above p and e = e(P/p), f = f(P/p) of any of them                *)
(*   (NUMBER_FIELD_DECOMPOSITION_GROUP of ANT/nf_decomposition.ml). So if    *)
(*   one prime ideal above p has e = f = 1, then r = [l:k] and p splits      *)
(*   completely (RMP_GALOIS_TOTALLY_SPLIT). And the Galois group permutes    *)
(*   the prime ideals above p transitively, without a change of the          *)
(*   ramification index (NUMBER_FIELD_GALOIS_GROUP_TRANSITIVE,               *)
(*   NUMBER_FIELD_RAMIFICATION_INDEX_CONJUGATE). So if p is not unramified,  *)
(*   every prime ideal above p has e >= 2 (RMP_GALOIS_RAMIFIED).             *)
(* - The first statement. c_l(q) is the sum, over the prime ideals p of k    *)
(*   of norm q, of the number of the P above p with f(P/p) = 1               *)
(*   (NUMBER_FIELD_PRIME_NORM_CARD of ANT/relative_split.ml). For a p that   *)
(*   splits completely that number is [l:k]. For another p every such P      *)
(*   has e(P/p) >= 2, so its term f(P/Q) (e(P/Q) - 1) is at least 1, and     *)
(*   the numbers for these p add up to at most v_q(d_l).                     *)
(* - The second statement. If p is not unramified, every P above p has       *)
(*   e(P/p) >= 2, so e(P/p) f(P/p) <= 2 f(P/Q) (e(P/Q) - 1). The sum of the  *)
(*   e(P/p) f(P/p) over the P above p is [l:k], by the fundamental identity  *)
(*   (NUMBER_FIELD_FUNDAMENTAL_IDENTITY of ANT/relative_degree.ml). Summed   *)
(*   over these p: [l:k] u(q) <= 2 v_q(d_l).                                 *)
(*                                                                           *)
(* Dedekind's theorem is from R. Dedekind, "Ueber die Discriminanten         *)
(* endlicher Koerper" (1882), and the action of the Galois group on the      *)
(* prime ideals above p from D. Hilbert, "Grundzuege einer Theorie des       *)
(* Galoisschen Zahlkoerpers" (1894); for both see J. Neukirch, Algebraic     *)
(* Number Theory (Springer, 1999), chapter III, section 2, and chapter I,    *)
(* section 9.                                                                *)
(*                                                                           *)
(* Two more lemmas: RMP_NORM_PRIME_CARD_LE (for a prime number p a number    *)
(* field has finitely many nonzero prime ideals of norm p, at most its       *)
(* degree) and RMP_GALOIS_NUMBER_FIELD (the lower field of a Galois          *)
(* extension of a number field is a number field, and the map is a           *)
(* homomorphism of rings).                                                   *)
(*                                                                           *)
(* Needs: Extras/least_prime_ideal.ml (LPI_NORM_PRIME_ABOVE), which is       *)
(* needed first and whose load reads the proof of the extended Riemann       *)
(* hypothesis; of HOL Light ANT/numfield.ml (number_field,                   *)
(* ring_of_integers), ANT/prime_split.ml                                     *)
(* (NUMBER_FIELD_PRIME_IDEALS_ABOVE_Q,                                       *)
(* NUMBER_FIELD_RAMIFICATION_RESIDUE_BOUNDS_Q), ANT/relative_split.ml        *)
(* (NUMBER_FIELD_HOMOMORPHIC_PREIMAGE, NUMBER_FIELD_PRIME_IDEALS_ABOVE,      *)
(* NUMBER_FIELD_PRIME_NORM_CARD, RING_OF_INTEGERS_PRIME_IDEAL_CONTRACTION,   *)
(* NUMBER_FIELD_RAMIFICATION_INDEX_TOWER_Q,                                  *)
(* NUMBER_FIELD_RESIDUE_DEGREE_TOWER_Q), ANT/relative_degree.ml              *)
(* (NUMBER_FIELD_FUNDAMENTAL_IDENTITY,                                       *)
(* NUMBER_FIELD_RAMIFICATION_RESIDUE_BOUNDS), ANT/splitting_types.ml         *)
(* (totally_split, unramified, weakly_unramified,                            *)
(* NUMBER_FIELD_UNRAMIFIED_EQ_WEAKLY_UNRAMIFIED), ANT/nf_decomposition.ml    *)
(* (NUMBER_FIELD_DECOMPOSITION_GROUP, NUMBER_FIELD_GALOIS_GROUP_TRANSITIVE,  *)
(* NUMBER_FIELD_RAMIFICATION_INDEX_CONJUGATE), ANT/different_exponent.ml     *)
(* (NUMBER_FIELD_DISCRIMINANT_PRIME_EXPONENT_GE), Library/galois.ml          *)
(* (galois_extension, GALOIS_IMP_FIELD_EXTENSION), Library/fieldtheory.ml    *)
(* (field_extension), Library/ringtheory.ml (RING_HOMOMORPHISM_RING_OF_NUM,  *)
(* RING_MONOMORPHISM_IMP_HOMOMORPHISM, PRIME_IMP_RING_IDEAL) and             *)
(* Library/prime.ml (index), with the files below them.                      *)
(* Priority: real.                                                           *)
(* ========================================================================= *)

type_invention_error := false;;
needs "Extras/least_prime_ideal.ml";;
type_invention_error := false;;
needs "Library/prime.ml";;
needs "Library/ringtheory.ml";;
needs "Library/fieldtheory.ml";;
needs "Library/galois.ml";;
needs "ANT/numfield.ml";;
needs "ANT/prime_split.ml";;
needs "ANT/relative_split.ml";;
needs "ANT/relative_degree.ml";;
needs "ANT/splitting_types.ml";;
needs "ANT/nf_decomposition.ml";;
needs "ANT/different_exponent.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* Sums over disjoint sets. If the sets t x, for x in a finite set s, are    *)
(* pairwise disjoint and lie in a finite set u, then the sum over the x in s *)
(* of the sums of g over t x is at most the sum of g over u. By induction on *)
(* s: the sets t x for the other x lie in u without t a.                     *)
(* ------------------------------------------------------------------------- *)

let RMP_NSUM_DISJOINT_LE = prove
 (`!(t:A->B->bool) g s u.
        FINITE s /\ FINITE u /\
        (!x z. x IN s /\ z IN t x ==> z IN u) /\
        (!x y z. x IN s /\ y IN s /\ z IN t x /\ z IN t y ==> x = y)
        ==> nsum s (\x. nsum (t x) g) <= nsum u g`,
  GEN_TAC THEN GEN_TAC THEN ONCE_REWRITE_TAC[IMP_CONJ] THEN
  GEN_REWRITE_TAC BINDER_CONV [RIGHT_FORALL_IMP_THM] THEN
  MATCH_MP_TAC FINITE_INDUCT_STRONG THEN
  REWRITE_TAC[NSUM_CLAUSES; LE_0] THEN
  MAP_EVERY X_GEN_TAC [`a:A`; `s:A->bool`] THEN STRIP_TAC THEN
  X_GEN_TAC `u:B->bool` THEN STRIP_TAC THEN
  ASM_SIMP_TAC[NSUM_CLAUSES] THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `u DIFF (t:A->B->bool) a`) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[FINITE_DIFF] THEN ASM SET_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `nsum u (g:B->num) = nsum (t (a:A)) g + nsum (u DIFF t a) g`
  SUBST1_TAC THENL
   [W(MP_TAC o PART_MATCH (rand o rand) NSUM_UNION o rand o snd) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[FINITE_DIFF] THEN CONJ_TAC THENL
       [MATCH_MP_TAC FINITE_SUBSET THEN EXISTS_TAC `u:B->bool` THEN
        ASM SET_TAC[];
        SET_TAC[]];
      DISCH_THEN(SUBST1_TAC o SYM) THEN AP_THM_TAC THEN AP_TERM_TAC THEN
      ASM SET_TAC[]];
    ARITH_TAC]);;

(* ------------------------------------------------------------------------- *)
(* For a prime number p a number field has finitely many nonzero prime       *)
(* ideals of norm p, at most [k:Q]: they are prime ideals above p            *)
(* (LPI_NORM_PRIME_ABOVE), and there are at most [k:Q] of those              *)
(* (NUMBER_FIELD_PRIME_IDEALS_ABOVE_Q).                                      *)
(* ------------------------------------------------------------------------- *)

let RMP_NORM_PRIME_CARD_LE = prove
 (`!(k:A ring) p.
        number_field k /\ prime p
        ==> FINITE {P | prime_ideal (ring_of_integers k) P /\
                        ~(P = {ring_0 k}) /\
                        ideal_norm (ring_of_integers k) P = p} /\
            CARD {P | prime_ideal (ring_of_integers k) P /\
                      ~(P = {ring_0 k}) /\
                      ideal_norm (ring_of_integers k) P = p}
            <= extension_degree (subfield_generated k {},k) I`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ASM_SIMP_TAC[LPI_NORM_PRIME_ABOVE] THEN
  MP_TAC(ISPECL [`k:A ring`; `p:num`] NUMBER_FIELD_PRIME_IDEALS_ABOVE_Q) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `{P | prime_ideal (ring_of_integers k) P /\ ring_of_num k p IN P /\
         residue_degree (integer_ring,ring_of_integers k)
                        (ring_of_int k) P = 1} SUBSET
    {P:A->bool | prime_ideal (ring_of_integers k) P /\ ring_of_num k p IN P}`
  ASSUME_TAC THENL [SET_TAC[]; ALL_TAC] THEN
  CONJ_TAC THENL
   [ASM_MESON_TAC[FINITE_SUBSET];
    ASM_MESON_TAC[CARD_SUBSET; LE_TRANS]]);;

(* ------------------------------------------------------------------------- *)
(* A prime ideal P of l above a prime ideal p of k of norm q, a prime        *)
(* number: P lies above q; its residue degree over Q is its residue degree   *)
(* over p, as that of p is one; and its ramification index over p, which is  *)
(* at least 1, is at most its ramification index over Q. These are the tower *)
(* laws NUMBER_FIELD_RESIDUE_DEGREE_TOWER_Q and                              *)
(* NUMBER_FIELD_RAMIFICATION_INDEX_TOWER_Q with the bounds                   *)
(* NUMBER_FIELD_RAMIFICATION_RESIDUE_BOUNDS and                              *)
(* NUMBER_FIELD_RAMIFICATION_RESIDUE_BOUNDS_Q.                               *)
(* ------------------------------------------------------------------------- *)

let RMP_PRIME_ABOVE_TOWER = prove
 (`!(h:A->B) k l q p P.
        field k /\ number_field l /\ ring_homomorphism(k,l) h /\ prime q /\
        prime_ideal (ring_of_integers k) p /\ ~(p = {ring_0 k}) /\
        ideal_norm (ring_of_integers k) p = q /\
        prime_ideal (ring_of_integers l) P /\ IMAGE h p SUBSET P
        ==> ring_of_num l q IN P /\
            residue_degree (integer_ring,ring_of_integers l)
                           (ring_of_int l) P =
            residue_degree (ring_of_integers k,ring_of_integers l) h P /\
            1 <= residue_degree (ring_of_integers k,ring_of_integers l) h P /\
            1 <= ramification_index
                  (ring_of_integers k,ring_of_integers l) h P /\
            ramification_index (ring_of_integers k,ring_of_integers l) h P
            <= ramification_index (integer_ring,ring_of_integers l)
                                  (ring_of_int l) P`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `number_field(k:A ring)` ASSUME_TAC THENL
   [ASM_MESON_TAC[NUMBER_FIELD_HOMOMORPHIC_PREIMAGE]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `q:num`] LPI_NORM_PRIME_ABOVE) THEN
  ASM_REWRITE_TAC[] THEN GEN_REWRITE_TAC LAND_CONV [EXTENSION] THEN
  DISCH_THEN(MP_TAC o SPEC `p:A->bool`) THEN
  ASM_REWRITE_TAC[IN_ELIM_THM] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `p:A->bool`; `P:B->bool`]
    NUMBER_FIELD_RAMIFICATION_INDEX_TOWER_Q) THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `p:A->bool`; `P:B->bool`]
    NUMBER_FIELD_RESIDUE_DEGREE_TOWER_Q) THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `p:A->bool`; `P:B->bool`]
    NUMBER_FIELD_RAMIFICATION_RESIDUE_BOUNDS) THEN
  MP_TAC(ISPECL [`k:A ring`; `p:A->bool`; `q:num`]
    NUMBER_FIELD_RAMIFICATION_RESIDUE_BOUNDS_Q) THEN
  ASM_REWRITE_TAC[MULT_CLAUSES] THEN
  STRIP_TAC THEN STRIP_TAC THEN REPEAT(DISCH_THEN SUBST1_TAC) THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [FIRST_ASSUM(fun th ->
      REWRITE_TAC[GSYM(MATCH_MP RING_HOMOMORPHISM_RING_OF_NUM th)]) THEN
    MATCH_MP_TAC(SET_RULE
     `(x:A) IN p /\ IMAGE (h:A->B) p SUBSET P ==> h x IN P`) THEN
    ASM_REWRITE_TAC[];
    GEN_REWRITE_TAC LAND_CONV [ARITH_RULE `a:num = a * 1`] THEN
    ASM_REWRITE_TAC[LE_MULT_LCANCEL]]);;

(* ------------------------------------------------------------------------- *)
(* The exponent of q in the discriminant of l against the prime ideals of k  *)
(* of norm q: for every set s of them, the sum over the p in s of the sums   *)
(* of f (e - 1) over the prime ideals P of l above p, with e and f the       *)
(* ramification index and the residue degree of P over Q, is at most         *)
(* v_q(d_l). The prime ideals above the p of s lie above q, those above      *)
(* different p are different (a prime ideal P of l lies above one p:         *)
(* RING_OF_INTEGERS_PRIME_IDEAL_CONTRACTION), and the sum over all the prime *)
(* ideals above q is at most v_q(d_l)                                        *)
(* (NUMBER_FIELD_DISCRIMINANT_PRIME_EXPONENT_GE).                            *)
(* ------------------------------------------------------------------------- *)

let RMP_EXPONENT_SUM_ABOVE = prove
 (`!(h:A->B) k l q s.
        field k /\ number_field l /\ ring_homomorphism(k,l) h /\ prime q /\
        s SUBSET {p | prime_ideal (ring_of_integers k) p /\
                      ~(p = {ring_0 k}) /\
                      ideal_norm (ring_of_integers k) p = q}
        ==> nsum s
             (\p. nsum {P | prime_ideal (ring_of_integers l) P /\
                            IMAGE h p SUBSET P}
                       (\P. residue_degree (integer_ring,ring_of_integers l)
                                           (ring_of_int l) P *
                            (ramification_index
                              (integer_ring,ring_of_integers l)
                              (ring_of_int l) P - 1)))
            <= index q (num_of_int(abs(number_field_discriminant l)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `number_field(k:A ring)` ASSUME_TAC THENL
   [ASM_MESON_TAC[NUMBER_FIELD_HOMOMORPHIC_PREIMAGE]; ALL_TAC] THEN
  SUBGOAL_THEN `FINITE(s:(A->bool)->bool)` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `q:num`] RMP_NORM_PRIME_CARD_LE) THEN
    ASM_MESON_TAC[FINITE_SUBSET];
    ALL_TAC] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[SUBSET; IN_ELIM_THM]) THEN
  MP_TAC(ISPECL [`l:B ring`; `q:num`]
    NUMBER_FIELD_DISCRIMINANT_PRIME_EXPONENT_GE) THEN
  MP_TAC(ISPECL [`l:B ring`; `q:num`] NUMBER_FIELD_PRIME_IDEALS_ABOVE_Q) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  DISCH_THEN(MP_TAC o CONJUNCT1) THEN
  MATCH_MP_TAC(ARITH_RULE `a:num <= b ==> b <= c ==> a <= c`) THEN
  MATCH_MP_TAC RMP_NSUM_DISJOINT_LE THEN
  ASM_REWRITE_TAC[IN_ELIM_THM] THEN CONJ_TAC THENL
   [MAP_EVERY X_GEN_TAC [`p:A->bool`; `P:B->bool`] THEN STRIP_TAC THEN
    ASM_REWRITE_TAC[] THEN
    FIRST_X_ASSUM(STRIP_ASSUME_TAC o C MATCH_MP
     (ASSUME `(p:A->bool) IN s`)) THEN
    MP_TAC(ISPECL
     [`h:A->B`; `k:A ring`; `l:B ring`; `q:num`; `p:A->bool`; `P:B->bool`]
     RMP_PRIME_ABOVE_TOWER) THEN
    ASM_REWRITE_TAC[] THEN SIMP_TAC[];
    MAP_EVERY X_GEN_TAC [`p:A->bool`; `p':A->bool`; `P:B->bool`] THEN
    STRIP_TAC THEN
    MP_TAC(ISPECL
     [`k:A ring`; `l:B ring`; `h:A->B`; `p:A->bool`; `P:B->bool`]
     RING_OF_INTEGERS_PRIME_IDEAL_CONTRACTION) THEN
    MP_TAC(ISPECL
     [`k:A ring`; `l:B ring`; `h:A->B`; `p':A->bool`; `P:B->bool`]
     RING_OF_INTEGERS_PRIME_IDEAL_CONTRACTION) THEN
    ASM_SIMP_TAC[] THEN REPEAT(DISCH_THEN(SUBST1_TAC o SYM)) THEN
    REFL_TAC]);;

(* ------------------------------------------------------------------------- *)
(* A Galois extension l of k, for a number field l: k is a field, the map h  *)
(* is a homomorphism of rings, and k is a number field                       *)
(* (RMP_GALOIS_NUMBER_FIELD). Let p be a nonzero prime ideal of k. Then      *)
(* r e f = [l:k] for the number r of the prime ideals of l above p and the   *)
(* ramification index e and the residue degree f over p of any of them       *)
(* (NUMBER_FIELD_DECOMPOSITION_GROUP). So if one prime ideal above p has     *)
(* e = 1 and f = 1, there are [l:k] of them, all with e f = 1: p splits      *)
(* completely (RMP_GALOIS_TOTALLY_SPLIT). And if p is not unramified, every  *)
(* prime ideal above p has e >= 2: one of them has, and the Galois group     *)
(* permutes them transitively without a change of the ramification index     *)
(* (NUMBER_FIELD_GALOIS_GROUP_TRANSITIVE,                                    *)
(* NUMBER_FIELD_RAMIFICATION_INDEX_CONJUGATE); for the nonzero prime ideals  *)
(* of a ring of integers unramified is weakly unramified, all e = 1          *)
(* (NUMBER_FIELD_UNRAMIFIED_EQ_WEAKLY_UNRAMIFIED).                           *)
(* ------------------------------------------------------------------------- *)

let RMP_GALOIS_NUMBER_FIELD = prove
 (`!(h:A->B) k l.
        number_field l /\ galois_extension(k,l) h
        ==> field k /\ ring_homomorphism(k,l) h /\ number_field k`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MATCH_MP_TAC(TAUT `(p /\ q) /\ (p /\ q ==> r) ==> p /\ q /\ r`) THEN
  CONJ_TAC THENL
   [FIRST_ASSUM(MP_TAC o MATCH_MP GALOIS_IMP_FIELD_EXTENSION) THEN
    SIMP_TAC[field_extension; RING_MONOMORPHISM_IMP_HOMOMORPHISM];
    ASM_MESON_TAC[NUMBER_FIELD_HOMOMORPHIC_PREIMAGE]]);;

let RMP_GALOIS_TOTALLY_SPLIT = prove
 (`!(h:A->B) k l p P.
        number_field l /\ galois_extension(k,l) h /\
        prime_ideal (ring_of_integers k) p /\ ~(p = {ring_0 k}) /\
        prime_ideal (ring_of_integers l) P /\ IMAGE h p SUBSET P /\
        ramification_index (ring_of_integers k,ring_of_integers l) h P = 1 /\
        residue_degree (ring_of_integers k,ring_of_integers l) h P = 1
        ==> totally_split (ring_of_integers k,ring_of_integers l) h p /\
            CARD {P | prime_ideal (ring_of_integers l) P /\
                      IMAGE h p SUBSET P} =
            extension_degree(k,l) h`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`h:A->B`; `k:A ring`; `l:B ring`]
    RMP_GALOIS_NUMBER_FIELD) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `p:A->bool`]
    NUMBER_FIELD_PRIME_IDEALS_ABOVE) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`h:A->B`; `k:A ring`; `l:B ring`; `p:A->bool`; `P:B->bool`]
    NUMBER_FIELD_DECOMPOSITION_GROUP) THEN
  ASM_REWRITE_TAC[MULT_CLAUSES] THEN
  DISCH_THEN(ASSUME_TAC o CONJUNCT2 o CONJUNCT2) THEN
  SUBGOAL_THEN `~(extension_degree(k,l) (h:A->B) = 0)` ASSUME_TAC THENL
   [ASM_MESON_TAC[CARD_EQ_0]; ALL_TAC] THEN
  ASM_REWRITE_TAC[totally_split] THEN
  X_GEN_TAC `Q:B->bool` THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`h:A->B`; `k:A ring`; `l:B ring`; `p:A->bool`; `Q:B->bool`]
    NUMBER_FIELD_DECOMPOSITION_GROUP) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o CONJUNCT2 o CONJUNCT2) THEN
  GEN_REWRITE_TAC (LAND_CONV o RAND_CONV) [ARITH_RULE `n:num = n * 1`] THEN
  ASM_REWRITE_TAC[EQ_MULT_LCANCEL; MULT_EQ_1]);;

let RMP_GALOIS_RAMIFIED = prove
 (`!(h:A->B) k l p P.
        number_field l /\ galois_extension(k,l) h /\
        prime_ideal (ring_of_integers k) p /\ ~(p = {ring_0 k}) /\
        ~unramified (ring_of_integers k,ring_of_integers l) h p /\
        prime_ideal (ring_of_integers l) P /\ IMAGE h p SUBSET P
        ==> 2 <= ramification_index
                  (ring_of_integers k,ring_of_integers l) h P`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP GALOIS_IMP_FIELD_EXTENSION) THEN
  REWRITE_TAC[field_extension] THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_MONOMORPHISM_IMP_HOMOMORPHISM) THEN
  UNDISCH_TAC
   `~unramified (ring_of_integers k,ring_of_integers l) (h:A->B) p` THEN
  ASM_SIMP_TAC[NUMBER_FIELD_UNRAMIFIED_EQ_WEAKLY_UNRAMIFIED;
               PRIME_IMP_RING_IDEAL] THEN
  REWRITE_TAC[weakly_unramified; NOT_FORALL_THM; NOT_IMP] THEN
  DISCH_THEN(X_CHOOSE_THEN `Q:B->bool` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL
   [`h:A->B`; `k:A ring`; `l:B ring`; `p:A->bool`; `Q:B->bool`; `P:B->bool`]
   NUMBER_FIELD_GALOIS_GROUP_TRANSITIVE) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `f:B->B` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL [`h:A->B`; `k:A ring`; `l:B ring`; `f:B->B`; `Q:B->bool`]
    NUMBER_FIELD_RAMIFICATION_INDEX_CONJUGATE) THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `p:A->bool`; `Q:B->bool`]
    RING_OF_INTEGERS_PRIME_IDEAL_CONTRACTION) THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `p:A->bool`; `Q:B->bool`]
    NUMBER_FIELD_RAMIFICATION_RESIDUE_BOUNDS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN DISCH_THEN SUBST1_TAC THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  MATCH_MP_TAC(ARITH_RULE `1 <= a /\ ~(a = 1) ==> 2 <= a:num`) THEN
  ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The prime ideals of l of norm q against the prime ideals of k of norm q   *)
(* that split completely in l, for a Galois extension l of k and a prime     *)
(* number q. The number of the first is the sum, over the prime ideals p of  *)
(* k of norm q, of the number of the prime ideals above p of residue degree  *)
(* one over p (NUMBER_FIELD_PRIME_NORM_CARD). For a p that splits completely *)
(* that number is [l:k]. For another p such a prime ideal has the            *)
(* ramification index e >= 2 over p (RMP_GALOIS_TOTALLY_SPLIT), so its term  *)
(* f (e - 1) over Q is at least 1, and these terms add up to at most         *)
(* v_q(d_l) for all such p together (RMP_EXPONENT_SUM_ABOVE).                *)
(* ------------------------------------------------------------------------- *)

let RMP_GALOIS_NORM_PRIME_CARD = prove
 (`!(h:A->B) k l q.
        number_field l /\ galois_extension(k,l) h /\ prime q
        ==> &(extension_degree(k,l) h) *
            &(CARD {p | prime_ideal (ring_of_integers k) p /\
                        ~(p = {ring_0 k}) /\
                        ideal_norm (ring_of_integers k) p = q /\
                        totally_split
                         (ring_of_integers k,ring_of_integers l) h p})
            <= &(CARD {P | prime_ideal (ring_of_integers l) P /\
                           ~(P = {ring_0 l}) /\
                           ideal_norm (ring_of_integers l) P = q}) /\
            &(CARD {P | prime_ideal (ring_of_integers l) P /\
                        ~(P = {ring_0 l}) /\
                        ideal_norm (ring_of_integers l) P = q})
            <= &(extension_degree(k,l) h) *
               &(CARD {p | prime_ideal (ring_of_integers k) p /\
                           ~(p = {ring_0 k}) /\
                           ideal_norm (ring_of_integers k) p = q /\
                           totally_split
                            (ring_of_integers k,ring_of_integers l) h p}) +
               &(index q (num_of_int(abs(number_field_discriminant l))))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`h:A->B`; `k:A ring`; `l:B ring`]
    RMP_GALOIS_NUMBER_FIELD) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`h:A->B`; `k:A ring`; `l:B ring`; `q:num`]
    NUMBER_FIELD_PRIME_NORM_CARD) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `q:num`] RMP_NORM_PRIME_CARD_LE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  MP_TAC(ISPECL [`h:A->B`; `k:A ring`; `l:B ring`; `q:num`]
    RMP_EXPONENT_SUM_ABOVE) THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC
   `K = {p | prime_ideal (ring_of_integers k) p /\
             ~(p = {ring_0 (k:A ring)}) /\
             ideal_norm (ring_of_integers k) p = q}` THEN
  DISCH_TAC THEN
  SUBGOAL_THEN
   `!p. p IN K
        ==> prime_ideal (ring_of_integers k) p /\
            ~(p = {ring_0 (k:A ring)}) /\
            ideal_norm (ring_of_integers k) p = q`
  ASSUME_TAC THENL
   [EXPAND_TAC "K" THEN SIMP_TAC[IN_ELIM_THM]; ALL_TAC] THEN
  ABBREV_TAC
   `S = {p | prime_ideal (ring_of_integers k) p /\
             ~(p = {ring_0 (k:A ring)}) /\
             ideal_norm (ring_of_integers k) p = q /\
             totally_split (ring_of_integers k,ring_of_integers l)
                           (h:A->B) p}` THEN
  SUBGOAL_THEN
   `!p. p IN S <=>
        p IN K /\
        totally_split (ring_of_integers k,ring_of_integers l) (h:A->B) p`
  ASSUME_TAC THENL
   [MAP_EVERY EXPAND_TAC ["S"; "K"] THEN
    REWRITE_TAC[IN_ELIM_THM; CONJ_ASSOC];
    ALL_TAC] THEN
  SUBGOAL_THEN `(S:(A->bool)->bool) SUBSET K /\ FINITE S`
  STRIP_ASSUME_TAC THENL
   [MATCH_MP_TAC(TAUT `p /\ (p ==> q) ==> p /\ q`) THEN CONJ_TAC THENL
     [ASM_SIMP_TAC[SUBSET]; ASM_MESON_TAC[FINITE_SUBSET]];
    ALL_TAC] THEN
  ABBREV_TAC
   `c = \p. CARD {P | prime_ideal (ring_of_integers l) P /\
                      IMAGE (h:A->B) p SUBSET P /\
                      residue_degree
                       (ring_of_integers k,ring_of_integers l) h P = 1}` THEN
  SUBGOAL_THEN
   `nsum K (c:(A->bool)->num) =
    extension_degree(k,l) (h:A->B) * CARD(S:(A->bool)->bool) +
    nsum (K DIFF S) c`
  SUBST1_TAC THENL
   [TRANS_TAC EQ_TRANS `nsum S (c:(A->bool)->num) + nsum (K DIFF S) c` THEN
    CONJ_TAC THENL
     [W(MP_TAC o PART_MATCH (rand o rand) NSUM_UNION o rand o snd) THEN
      ASM_SIMP_TAC[FINITE_DIFF] THEN
      ANTS_TAC THENL [SET_TAC[]; DISCH_THEN(SUBST1_TAC o SYM)] THEN
      AP_THM_TAC THEN AP_TERM_TAC THEN
      UNDISCH_TAC `(S:(A->bool)->bool) SUBSET K` THEN SET_TAC[];
      ALL_TAC] THEN
    AP_THM_TAC THEN AP_TERM_TAC THEN
    TRANS_TAC EQ_TRANS
     `nsum S (\p:A->bool. extension_degree(k,l) (h:A->B))` THEN
    CONJ_TAC THENL
     [ALL_TAC; ASM_SIMP_TAC[NSUM_CONST] THEN MATCH_ACCEPT_TAC MULT_SYM] THEN
    MATCH_MP_TAC NSUM_EQ THEN X_GEN_TAC `p:A->bool` THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    FIRST_ASSUM(STRIP_ASSUME_TAC o C MATCH_MP
     (ASSUME `(p:A->bool) IN K`)) THEN
    FIRST_X_ASSUM(ASSUME_TAC o GEN_REWRITE_RULE I [totally_split]) THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `p:A->bool`]
      NUMBER_FIELD_PRIME_IDEALS_ABOVE) THEN
    ASM_REWRITE_TAC[GSYM MEMBER_NOT_EMPTY; IN_ELIM_THM] THEN
    DISCH_THEN(X_CHOOSE_THEN `Q:B->bool` STRIP_ASSUME_TAC o CONJUNCT2) THEN
    MP_TAC(ISPECL
     [`h:A->B`; `k:A ring`; `l:B ring`; `p:A->bool`; `Q:B->bool`]
     RMP_GALOIS_TOTALLY_SPLIT) THEN
    ASM_SIMP_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM o CONJUNCT2) THEN
    EXPAND_TAC "c" THEN REWRITE_TAC[] THEN AP_TERM_TAC THEN
    REWRITE_TAC[EXTENSION; IN_ELIM_THM] THEN ASM_MESON_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `nsum (K DIFF S) (c:(A->bool)->num)
    <= index q (num_of_int(abs(number_field_discriminant (l:B ring))))`
  MP_TAC THENL
   [ALL_TAC;
    REWRITE_TAC[REAL_OF_NUM_MUL; REAL_OF_NUM_ADD; REAL_OF_NUM_LE] THEN
    ARITH_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `(K:(A->bool)->bool) DIFF S`) THEN
  REWRITE_TAC[SUBSET_DIFF] THEN
  MATCH_MP_TAC(ARITH_RULE `a:num <= b ==> b <= c ==> a <= c`) THEN
  MATCH_MP_TAC NSUM_LE THEN ASM_SIMP_TAC[FINITE_DIFF; IN_DIFF] THEN
  X_GEN_TAC `p:A->bool` THEN
  ASM_CASES_TAC `(p:A->bool) IN K` THEN ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o C MATCH_MP
   (ASSUME `(p:A->bool) IN K`)) THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `p:A->bool`]
    NUMBER_FIELD_PRIME_IDEALS_ABOVE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  EXPAND_TAC "c" THEN REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `{P | prime_ideal (ring_of_integers l) P /\ IMAGE (h:A->B) p SUBSET P /\
         residue_degree (ring_of_integers k,ring_of_integers l) h P = 1}
    SUBSET {P | prime_ideal (ring_of_integers l) P /\ IMAGE h p SUBSET P}`
  ASSUME_TAC THENL [SET_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `FINITE {P | prime_ideal (ring_of_integers l) P /\
                IMAGE (h:A->B) p SUBSET P /\
                residue_degree
                 (ring_of_integers k,ring_of_integers l) h P = 1}`
  ASSUME_TAC THENL [ASM_MESON_TAC[FINITE_SUBSET]; ALL_TAC] THEN
  TRANS_TAC LE_TRANS
   `nsum {P | prime_ideal (ring_of_integers l) P /\
              IMAGE (h:A->B) p SUBSET P /\
              residue_degree
               (ring_of_integers k,ring_of_integers l) h P = 1}
         (\P. residue_degree (integer_ring,ring_of_integers l)
                             (ring_of_int l) P *
              (ramification_index (integer_ring,ring_of_integers l)
                                  (ring_of_int l) P - 1))` THEN
  CONJ_TAC THENL
   [ALL_TAC; MATCH_MP_TAC NSUM_SUBSET_SIMPLE THEN ASM_REWRITE_TAC[]] THEN
  ASM_SIMP_TAC[CARD_EQ_NSUM] THEN MATCH_MP_TAC NSUM_LE THEN
  ASM_REWRITE_TAC[IN_ELIM_THM] THEN X_GEN_TAC `P:B->bool` THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`h:A->B`; `k:A ring`; `l:B ring`; `p:A->bool`; `P:B->bool`]
    RMP_GALOIS_TOTALLY_SPLIT) THEN
  MP_TAC(ISPECL
   [`h:A->B`; `k:A ring`; `l:B ring`; `q:num`; `p:A->bool`; `P:B->bool`]
   RMP_PRIME_ABOVE_TOWER) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[MULT_CLAUSES] THEN
  DISCH_TAC THEN
  MATCH_MP_TAC(ARITH_RULE
   `!e:num. 1 <= e /\ ~(e = 1) /\ e <= e' ==> 1 <= e' - 1`) THEN
  EXISTS_TAC
   `ramification_index (ring_of_integers k,ring_of_integers l)
                       (h:A->B) P` THEN
  ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The prime ideals of k of norm q that are not unramified in a Galois       *)
(* extension l, for a prime number q: [l:k] times their number is at most    *)
(* 2 v_q(d_l). Every prime ideal P of l above such a p has the ramification  *)
(* index e >= 2 over p (RMP_GALOIS_RAMIFIED), so e f <= 2 f (e - 1), also    *)
(* with e and f over Q in the place of e and f over p on the right; the sum  *)
(* of the e f over the prime ideals above p is [l:k]                         *)
(* (NUMBER_FIELD_FUNDAMENTAL_IDENTITY), and the terms f (e - 1) over Q add   *)
(* up to at most v_q(d_l) for all such p together (RMP_EXPONENT_SUM_ABOVE).  *)
(* ------------------------------------------------------------------------- *)

let RMP_GALOIS_RAMIFIED_CARD = prove
 (`!(h:A->B) k l q.
        number_field l /\ galois_extension(k,l) h /\ prime q
        ==> extension_degree(k,l) h *
            CARD {p | prime_ideal (ring_of_integers k) p /\
                      ~(p = {ring_0 k}) /\
                      ideal_norm (ring_of_integers k) p = q /\
                      ~unramified
                        (ring_of_integers k,ring_of_integers l) h p}
            <= 2 * index q (num_of_int(abs(number_field_discriminant l)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`h:A->B`; `k:A ring`; `l:B ring`]
    RMP_GALOIS_NUMBER_FIELD) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  ABBREV_TAC
   `U = {p | prime_ideal (ring_of_integers k) p /\
             ~(p = {ring_0 (k:A ring)}) /\
             ideal_norm (ring_of_integers k) p = q /\
             ~unramified (ring_of_integers k,ring_of_integers l)
                         (h:A->B) p}` THEN
  SUBGOAL_THEN
   `!p. p IN U <=>
        prime_ideal (ring_of_integers k) p /\ ~(p = {ring_0 (k:A ring)}) /\
        ideal_norm (ring_of_integers k) p = q /\
        ~unramified (ring_of_integers k,ring_of_integers l) (h:A->B) p`
  ASSUME_TAC THENL
   [EXPAND_TAC "U" THEN REWRITE_TAC[IN_ELIM_THM]; ALL_TAC] THEN
  SUBGOAL_THEN
   `(U:(A->bool)->bool) SUBSET
    {p | prime_ideal (ring_of_integers k) p /\ ~(p = {ring_0 (k:A ring)}) /\
         ideal_norm (ring_of_integers k) p = q}`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[SUBSET; IN_ELIM_THM]; ALL_TAC] THEN
  SUBGOAL_THEN `FINITE(U:(A->bool)->bool)` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `q:num`] RMP_NORM_PRIME_CARD_LE) THEN
    ASM_MESON_TAC[FINITE_SUBSET];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`h:A->B`; `k:A ring`; `l:B ring`; `q:num`; `U:(A->bool)->bool`]
   RMP_EXPONENT_SUM_ABOVE) THEN
  ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC(ARITH_RULE
   `a <= 2 * s ==> s <= i ==> a <= 2 * i:num`) THEN
  REWRITE_TAC[GSYM NSUM_LMUL] THEN
  TRANS_TAC LE_TRANS
   `nsum U (\p:A->bool. extension_degree(k,l) (h:A->B))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC EQ_IMP_LE THEN ASM_SIMP_TAC[NSUM_CONST] THEN
    MATCH_ACCEPT_TAC MULT_SYM;
    ALL_TAC] THEN
  MATCH_MP_TAC NSUM_LE THEN ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `p:A->bool` THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `p:A->bool`]
    NUMBER_FIELD_FUNDAMENTAL_IDENTITY) THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `p:A->bool`]
    NUMBER_FIELD_PRIME_IDEALS_ABOVE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN
  MATCH_MP_TAC NSUM_LE THEN ASM_REWRITE_TAC[IN_ELIM_THM] THEN
  X_GEN_TAC `P:B->bool` THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`h:A->B`; `k:A ring`; `l:B ring`; `p:A->bool`; `P:B->bool`]
    RMP_GALOIS_RAMIFIED) THEN
  MP_TAC(ISPECL
   [`h:A->B`; `k:A ring`; `l:B ring`; `q:num`; `p:A->bool`; `P:B->bool`]
   RMP_PRIME_ABOVE_TOWER) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  GEN_REWRITE_TAC RAND_CONV
   [AC MULT_AC `2 * f * e = (2 * e) * f:num`] THEN
  REWRITE_TAC[LE_MULT_RCANCEL] THEN DISJ1_TAC THEN
  MATCH_MP_TAC(ARITH_RULE
   `2 <= e /\ e <= e' ==> e <= 2 * (e' - 1):num`) THEN
  ASM_REWRITE_TAC[]);;

prioritize_real();;
prioritize_num();;
