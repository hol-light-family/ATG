(* ========================================================================= *)
(* The least prime ideal of a number field, and the primes that split        *)
(* completely in a field that is Galois over Q: their number up to x and the *)
(* least of them, with the bounds of the extended Riemann hypothesis.        *)
(*                                                                           *)
(*   LEAST_PRIME_IDEAL                                                       *)
(*     |- ?C. !k:A ring.                                                     *)
(*            number_field k                                                 *)
(*            ==> ?P. prime_ideal (ring_of_integers k) P /\                  *)
(*                    ~(P = {ring_0 k}) /\                                   *)
(*                    prime(ideal_norm (ring_of_integers k) P) /\            *)
(*                    &(ideal_norm (ring_of_integers k) P)                   *)
(*                    <= C * (log(abs(real_of_int                            *)
(*                                     (number_field_discriminant k))) +     *)
(*                            &(extension_degree                             *)
(*                               (subfield_generated k {},k) I)) pow 2       *)
(*   SPLIT_PRIMES_COUNT                                                      *)
(*     |- ?C. !(k:A ring) x.                                                 *)
(*            number_field k /\                                              *)
(*            galois_extension (subfield_generated k {},k) I /\ &2 <= x      *)
(*            ==> abs(&(extension_degree (subfield_generated k {},k) I) *    *)
(*                    &(CARD {p | prime p /\ &p <= x /\                      *)
(*                                totally_split                              *)
(*                                 (integer_ring,ring_of_integers k)         *)
(*                                 (ring_of_int k)                           *)
(*                                 (ideal_generated integer_ring {&p})}) -   *)
(*                    real_integral (real_interval[&2,x]) (\t. inv(log t)))  *)
(*                <= C * sqrt x *                                            *)
(*                   log(abs(real_of_int(number_field_discriminant k)) *     *)
(*                       x pow (extension_degree                             *)
(*                               (subfield_generated k {},k) I))             *)
(*   LEAST_SPLIT_PRIME                                                       *)
(*     |- ?C. !k:A ring.                                                     *)
(*            number_field k /\                                              *)
(*            galois_extension (subfield_generated k {},k) I                 *)
(*            ==> ?p. prime p /\                                             *)
(*                    totally_split (integer_ring,ring_of_integers k)        *)
(*                                  (ring_of_int k)                          *)
(*                                  (ideal_generated integer_ring {&p}) /\   *)
(*                    &p <= C * (log(abs(real_of_int                         *)
(*                                        (number_field_discriminant k))) +  *)
(*                               &(extension_degree                          *)
(*                                  (subfield_generated k {},k) I)) pow 2    *)
(*                                                                           *)
(* In the usual notation, for a number field k of degree n = [k:Q] with the  *)
(* discriminant d_k, d = |d_k|, and N P the norm of an ideal P of its ring   *)
(* of integers:                                                              *)
(*                                                                           *)
(*   - some nonzero prime ideal P of degree one (N P is a prime number) has  *)
(*       N P <= C (log d + n)^2;                                             *)
(*   - if k is Galois over Q, the number pi_s(x) of the primes p <= x that   *)
(*     split completely in k satisfies, for x >= 2,                          *)
(*       |n pi_s(x) - Li(x)| <= C sqrt(x) log(d x^n);                        *)
(*   - if k is Galois over Q, some prime p <= C (log d + n)^2 splits         *)
(*     completely in k;                                                      *)
(*                                                                           *)
(* each with one constant C for all number fields. These are what the        *)
(* extended Riemann hypothesis for the Dedekind zeta function of k gives;    *)
(* the hypothesis is a theorem of this repository                            *)
(* (ERH_GRH_DEDEKIND_ZETA_ZEROS of RH/grh_strong_erh.ml), so the statements  *)
(* have no hypothesis. The count is the case of the trivial class of the     *)
(* effective form of Chebotarev's density theorem under the hypothesis, due  *)
(* to J. C. Lagarias and A. M. Odlyzko ("Effective versions of the           *)
(* Chebotarev density theorem", in Algebraic number fields, ed. A.           *)
(* Froehlich, Academic Press, 1977), with the error term as J.-P. Serre      *)
(* writes it ("Quelques applications du theoreme de densite de Chebotarev",  *)
(* Publ. Math. IHES, 1981). For the least prime ideal with a given Frobenius *)
(* class and bounds of the size of log(d)^2 under the hypothesis see J. C.   *)
(* Lagarias, H. L. Montgomery and A. M. Odlyzko, "A bound for the least      *)
(* prime ideal in the Chebotarev density theorem", Invent. Math., 1979, and, *)
(* with explicit constants, E. Bach and J. Sorenson, "Explicit bounds for    *)
(* primes in residue classes", Math. Comp. 65 (1996), 1717-1735; the two     *)
(* theorems on the least prime ideal and the least prime here are the case   *)
(* of the trivial class. In the statements:                                  *)
(*                                                                           *)
(* - number_field k (ANT/numfield.ml of HOL Light) says that the ring k,     *)
(*   with elements of the type A, is a field of characteristic 0 of finite   *)
(*   degree over its prime subfield subfield_generated k {}, which is a copy *)
(*   of Q; extension_degree (subfield_generated k {},k) I is the degree      *)
(*   n = [k:Q] (I is the inclusion), and ring_of_integers k is the ring of   *)
(*   integers. C is one constant for all number fields k with elements of    *)
(*   the type A.                                                             *)
(* - prime_ideal (ring_of_integers k) P says that P is a prime ideal of that *)
(*   ring, {ring_0 k} is its zero ideal, and ideal_norm (ring_of_integers k) *)
(*   P (ANT/ideal_norm.ml) is the norm of P, the number of the residue       *)
(*   classes modulo P. A nonzero prime ideal has a prime norm if and only if *)
(*   its residue degree over Q is one (NUMBER_FIELD_PRIME_IDEAL_DEGREE_ONE   *)
(*   of ANT/prime_split.ml). The clause ~(P = {ring_0 k}) is not idle: the   *)
(*   norm of the zero ideal is the cardinality of an infinite set, which HOL *)
(*   Light leaves undetermined.                                              *)
(* - number_field_discriminant k (ANT/discriminant.ml) is the discriminant   *)
(*   d_k, an integer that is not 0, and abs(real_of_int ...) is d = |d_k| as *)
(*   a real number: d >= 1, and log d = 0 for the rational field, where      *)
(*   n = 1. So the bounds for the least prime ideal and the least prime are  *)
(*   written with log d + n. (For every other number field d > 1, and by     *)
(*   Minkowski's bound for the discriminant n is at most a constant times    *)
(*   log d; that bound is not used here.)                                    *)
(* - galois_extension (subfield_generated k {},k) I (Library/galois.ml) says *)
(*   that k is a Galois extension of its prime subfield.                     *)
(* - totally_split (integer_ring,ring_of_integers k) (ring_of_int k)         *)
(*   (ideal_generated integer_ring {&p}) (ANT/splitting_types.ml) says that  *)
(*   the prime number p splits completely in k: every prime ideal of the     *)
(*   ring of integers above p has the ramification index 1 and the residue   *)
(*   degree 1. For a prime p this holds if and only if there are n prime     *)
(*   ideals above p (NUMBER_FIELD_TOTALLY_SPLIT_CARD).                       *)
(* - real_integral (real_interval[&2,x]) (\t. inv(log t)) is Li(x), the      *)
(*   integral of 1 / log t from 2 to x (Multivariate/realanalysis.ml), as in *)
(*   Extras/von_koch.ml; log is the natural logarithm and & embeds the       *)
(*   natural numbers in the real numbers and in the integers.                *)
(*                                                                           *)
(* The route. Write c(m) for the number of the nonzero prime ideals of norm  *)
(* m (in the lemmas it is the cardinality of their set, written out), and    *)
(* L(m) for the von Mangoldt function of k: the sum of log N P over the      *)
(* nonzero prime ideals P with N P^j = m for some j >= 1.                    *)
(*                                                                           *)
(* - The prime ideals of norm p, for a prime number p. A nonzero prime ideal *)
(*   P lies above one prime number q, and N P = q^f with f the residue       *)
(*   degree of P over Q (RING_OF_INTEGERS_PRIME_IDEAL_ABOVE and              *)
(*   RING_OF_INTEGERS_IDEAL_NORM_PRIME_Q of ANT/prime_split.ml). So the      *)
(*   prime ideals of norm p are the prime ideals above p with f = 1          *)
(*   (LPI_NORM_PRIME_ABOVE). If p splits completely there are n prime ideals *)
(*   above p, all with f = 1 (NUMBER_FIELD_TOTALLY_SPLIT_CARD of             *)
(*   ANT/splitting_types.ml): so c(p) = n (LPI_NORM_PRIME_CARD_SPLIT). Those *)
(*   that are ramified over Q (their ramification index e is at least 2) are *)
(*   at most v_p(d) in number, the exponent of p in the discriminant: v_p(d) *)
(*   is at least the sum of f (e - 1) over the prime ideals above p          *)
(*   (NUMBER_FIELD_DISCRIMINANT_PRIME_EXPONENT_GE of                         *)
(*   ANT/different_exponent.ml), and each of them has f = 1                  *)
(*   (LPI_RAMIFIED_NORM_PRIME_CARD). In HOL Light v_p(d) is index p          *)
(*   (num_of_int(abs(number_field_discriminant k))), with index of           *)
(*   Library/prime.ml.                                                       *)
(* - The proper prime powers (LPI_PRIME_POWER_SUM): the sum of log p over    *)
(*   the powers p^j <= x with j >= 2 is at most 36 sqrt(x).                  *)
(*   PRIME_POWER_SUM_SQRT of Extras/primes_in_progressions.ml has sqrt(x)    *)
(*   log(x), and a logarithm here would leave a power of log(log d + n) in   *)
(*   the two bounds for the least prime ideal and the least prime. The pairs *)
(*   (p,j) go one to one to the numbers 2 p^(j DIV 2) + j MOD 2, which lie   *)
(*   between 2 and 2 N + 1 for the integer part N of sqrt(x), and log p is   *)
(*   mangoldt at the half of such a number: the sum is at most twice the sum *)
(*   of mangoldt over 1..N, which is at most 18 N by Chebyshev's bound       *)
(*   PSI_BOUND of Examples/mangoldt.ml.                                      *)
(* - The prime ideals of degree one against all prime ideals. At every       *)
(*   m >= 1, c(m) log m <= L(m), with equality if m is a prime               *)
(*   (PIT_MANGOLDT_PRIME of Extras/prime_ideal_theorem.ml), and              *)
(*   L(m) <= n mangoldt(m) (DEDEKIND_MANGOLDT_BOUND of the same file). So at *)
(*   an m >= 2 that is not a prime, c(m) <= 2 c(m) log m <= 2 n mangoldt(m). *)
(*   Summed over the m <= x, with the bound for the proper prime powers:     *)
(*     the sum of L(m) is at most the sum of c(p) log p over the primes      *)
(*     p <= x, plus 36 n sqrt(x)                       (LPI_PSI_NORM_PRIME); *)
(*     the number of the prime ideals of norm at most x is at least the sum  *)
(*     of c(p) over the primes p <= x, and at most that sum plus             *)
(*     72 n sqrt(x)                                  (LPI_NORM_PRIME_COUNT). *)
(*   (The number of the prime ideals of norm at most x is the sum of c(m)    *)
(*   over the m <= x: PIT_PI_SUM of Extras/prime_ideal_theorem.ml.)          *)
(* - The Cesaro sums. The estimate for the prime ideals up to x has the      *)
(*   error sqrt(x) log(x) log(d x^n) (PRIME_IDEAL_THEOREM_PSI of             *)
(*   Extras/prime_ideal_theorem.ml); with the weights 1 - m/x there is no    *)
(*   logarithm: by PRIME_IDEAL_CESARO the sum of L(m) (1 - m/x) over the     *)
(*   m <= x (PIT_PSI_SUM_WEIGHT) is at least x/2 - C sqrt(x) (log d + n).    *)
(*   The weights lie between 0 and 1, so                                     *)
(*     x/2 <= the sum of c(p) log p over the primes p <= x                   *)
(*            + (C + 36) sqrt(x) (log d + n)        (LPI_CESARO_NORM_PRIME). *)
(* - The least prime ideal. Let C >= 0 be the constant of the last lemma,    *)
(*   L = log d + n >= 1, y = (2 C + 2) L and x = y^2. If c(p) = 0 for all    *)
(*   the primes p <= x, then x/2 <= C y L; but x/2 = (C + 1) y L. So some    *)
(*   nonzero prime ideal has a prime norm p <= (2 C + 2)^2 L^2               *)
(*   (LEAST_PRIME_IDEAL).                                                    *)
(* - The exponents of the primes in logarithms. For a natural number D that  *)
(*   is not 0 the sum of v_p(D) log p over the primes p <= y is at most      *)
(*   log D (LPI_LOG_FACTORIZATION_LE). By induction on D: all v_p(1) are 0;  *)
(*   otherwise D = q E with a prime q, v_q(D) = v_q(E) + 1 and               *)
(*   v_p(D) = v_p(E) for the other primes (INDEX_MUL and INDEX_PRIME of      *)
(*   Library/prime.ml), and log D = log q + log E. So the sum of v_p(D) over *)
(*   the primes p with x <= p <= y, times log x, is at most log D, for       *)
(*   x >= 1 (LPI_LOG_INDEX_SUM). For the discriminant: the sum of v_p(d)     *)
(*   over the primes p <= y is at most 2 log d, as log 2 >= 1/2, and the sum *)
(*   of v_p(d) log p is at most log d (LPI_DISCRIMINANT_INDEX_SUM).          *)
(* - A field that is Galois over Q. The Galois group permutes the prime      *)
(*   ideals above p transitively, so r e f = n for their number r, their     *)
(*   ramification index e and their residue degree f over Q                  *)
(*   (LPI_GALOIS_FUNDAMENTAL_IDENTITY: it is                                 *)
(*   NUMBER_FIELD_DECOMPOSITION_GROUP of ANT/nf_decomposition.ml for k over  *)
(*   its prime subfield, carried over to the prime number p and to e and f   *)
(*   over Z by RING_OF_INTEGERS_PRIME_SUBFIELD_IDEAL,                        *)
(*   RAMIFICATION_INDEX_PRIME_SUBFIELD and RESIDUE_DEGREE_PRIME_SUBFIELD of  *)
(*   ANT/relative_split.ml). A prime ideal of norm p has f = 1; if it had    *)
(*   e = 1 too, then r = n, and p would split completely. So if p does not   *)
(*   split completely, every prime ideal of norm p is ramified over Q        *)
(*   (LPI_GALOIS_NORM_PRIME_RAMIFIED). Hence c(p) = n if p splits            *)
(*   completely, and c(p) <= v_p(d) if it does not                           *)
(*   (LPI_GALOIS_NORM_PRIME_CARD).                                           *)
(* - The count. By the last lemma the sum of c(p) over the primes p <= x     *)
(*   lies between n pi_s(x) and n pi_s(x) plus the sum of v_p(d) over the    *)
(*   primes p <= x, which is at most 2 log d <= 2 sqrt(x) log(d x^n)         *)
(*   (LPI_SUM_PRIMES_CARD turns the sum of a constant over the primes that   *)
(*   split completely into their number). It differs from the number of the  *)
(*   prime ideals of norm at most x by at most 72 n sqrt(x), where           *)
(*   n <= 2 log(d x^n) as x >= 2, and that number is Li(x) with an error of  *)
(*   at most C sqrt(x) log(d x^n) by PRIME_IDEAL_THEOREM of                  *)
(*   Extras/prime_ideal_theorem.ml. So the count needs no term for the       *)
(*   primes that divide the discriminant.                                    *)
(* - The least prime that splits completely. With C, L, y and x as for the   *)
(*   least prime ideal: if no prime p <= x splits completely, then           *)
(*   c(p) <= v_p(d) for all the primes p <= x, and the sum of c(p) log p     *)
(*   over them is at most log d <= L^2. So x/2 <= L^2 + C y L; but           *)
(*   x/2 = (C + 1) y L and y L >= 2 L^2.                                     *)
(*                                                                           *)
(* The small lemmas: LPI_PRIME_ABOVE_NONZERO (a prime ideal that contains a  *)
(* prime number is not the zero ideal), LPI_PRIME_POWER_TERM (mangoldt m -   *)
(* log m at a prime m and mangoldt m at the other m are not negative, and    *)
(* mangoldt p = log p), LPI_SUM_PRIMES (a sum over the primes up to x as a   *)
(* sum over the numbers up to x), LPI_DISCRIMINANT_NUM (the absolute value   *)
(* of the discriminant as a natural number: it is not 0, as a real number it *)
(* is d, and a natural number that divides the discriminant divides it).     *)
(*                                                                           *)
(* Needs: Extras/prime_ideal_theorem.ml (PRIME_IDEAL_THEOREM,                *)
(* PRIME_IDEAL_CESARO, DEDEKIND_MANGOLDT_BOUND, PIT_PSI_SUM_WEIGHT,          *)
(* PIT_MANGOLDT_PRIME, PIT_PI_SUM, PIT_LOG_DISCRIMINANT), which is needed    *)
(* first and whose load reads the proof of the extended Riemann hypothesis   *)
(* and the files of von Koch's theorem, and Extras/von_koch.ml               *)
(* (VK_NUM_LE_REAL); of HOL Light ANT/numfield.ml (number_field,             *)
(* RING_OF_INTEGERS, NUMBER_FIELD_IMP_FIELD), ANT/discriminant.ml            *)
(* (NUMBER_FIELD_DISCRIMINANT_NONZERO), ANT/prime_split.ml                   *)
(* (RING_OF_INTEGERS_PRIME_IDEAL_ABOVE, RING_OF_INTEGERS_IDEAL_NORM_PRIME_Q, *)
(* NUMBER_FIELD_PRIME_IDEALS_ABOVE_Q,                                        *)
(* NUMBER_FIELD_RAMIFICATION_RESIDUE_BOUNDS_Q), ANT/relative_split.ml        *)
(* (RING_OF_INTEGERS_PRIME_SUBFIELD_IDEAL,                                   *)
(* RAMIFICATION_INDEX_PRIME_SUBFIELD, RESIDUE_DEGREE_PRIME_SUBFIELD),        *)
(* ANT/splitting_types.ml (totally_split, SPLITTING_TYPES_INTEGER_RING,      *)
(* NUMBER_FIELD_TOTALLY_SPLIT_CARD), ANT/nf_decomposition.ml                 *)
(* (NUMBER_FIELD_DECOMPOSITION_GROUP), ANT/different_exponent.ml             *)
(* (NUMBER_FIELD_DISCRIMINANT_PRIME_EXPONENT_GE), Library/galois.ml          *)
(* (galois_extension), Library/fieldtheory.ml (SUBFIELD_GENERATED),          *)
(* Library/ringtheory.ml (RING_OF_NUM_EQ_0, PRIME_IMP_RING_IDEAL),           *)
(* Library/prime.ml (PRIME_EXP, EQ_PRIME_EXP, PRIME_GE_2, PRIME_IMP_NZ,      *)
(* PRIME_FACTOR, DIVIDES_ZERO, index, INDEX_1, INDEX_MUL, INDEX_PRIME),      *)
(* Examples/mangoldt.ml (mangoldt, MANGOLDT_PRIMEPOW, MANGOLDT_POS_LE,       *)
(* PSI_BOUND, LOG_2_BOUNDS), Sieve/nt.ml (FINITE_NUM_RANGE_LE),              *)
(* Sieve/primes.ml (FINITE_PRIMES_LE_REAL) and                               *)
(* Multivariate/transcendentals.ml (LOG_POS, LOG_MONO_LE_IMP, LOG_MUL,       *)
(* LOG_1) with the files below them.                                         *)
(* Priority: real.                                                           *)
(* ========================================================================= *)

type_invention_error := false;;
needs "Extras/prime_ideal_theorem.ml";;
type_invention_error := false;;
needs "Extras/von_koch.ml";;
type_invention_error := false;;
needs "Library/prime.ml";;
needs "Library/ringtheory.ml";;
needs "Library/fieldtheory.ml";;
needs "Library/galois.ml";;
needs "Multivariate/transcendentals.ml";;
needs "Examples/mangoldt.ml";;
needs "Sieve/nt.ml";;
needs "Sieve/primes.ml";;
needs "ANT/numfield.ml";;
needs "ANT/discriminant.ml";;
needs "ANT/prime_split.ml";;
needs "ANT/relative_split.ml";;
needs "ANT/splitting_types.ml";;
needs "ANT/nf_decomposition.ml";;
needs "ANT/different_exponent.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* A prime ideal of the ring of integers that contains a prime number p is   *)
(* not the zero ideal: the field has the characteristic 0.                   *)
(* ------------------------------------------------------------------------- *)

let LPI_PRIME_ABOVE_NONZERO = prove
 (`!(k:A ring) p P.
        number_field k /\ prime p /\ ring_of_num k p IN P
        ==> ~(P = {ring_0 k})`,
  REPEAT STRIP_TAC THEN
  UNDISCH_TAC `ring_of_num (k:A ring) p IN P` THEN
  ASM_REWRITE_TAC[IN_SING; RING_OF_NUM_EQ_0] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[number_field]) THEN
  ASM_SIMP_TAC[DIVIDES_ZERO; PRIME_IMP_NZ]);;

(* ------------------------------------------------------------------------- *)
(* The prime ideals of norm p are the prime ideals above p of residue degree *)
(* one: a nonzero prime ideal P lies above one prime number q, and its norm  *)
(* is q^f with f the residue degree (RING_OF_INTEGERS_IDEAL_NORM_PRIME_Q).   *)
(* ------------------------------------------------------------------------- *)

let LPI_NORM_PRIME_ABOVE = prove
 (`!(k:A ring) p.
        number_field k /\ prime p
        ==> {P | prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k}) /\
                 ideal_norm (ring_of_integers k) P = p} =
            {P | prime_ideal (ring_of_integers k) P /\ ring_of_num k p IN P /\
                 residue_degree (integer_ring,ring_of_integers k)
                                (ring_of_int k) P = 1}`,
  REPEAT STRIP_TAC THEN GEN_REWRITE_TAC I [EXTENSION] THEN
  X_GEN_TAC `P:A->bool` THEN REWRITE_TAC[IN_ELIM_THM] THEN
  ASM_CASES_TAC `prime_ideal (ring_of_integers k) (P:A->bool)` THEN
  ASM_REWRITE_TAC[] THEN EQ_TAC THEN STRIP_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `P:A->bool`]
      RING_OF_INTEGERS_PRIME_IDEAL_ABOVE) THEN
    ASM_REWRITE_TAC[EXISTS_UNIQUE_THM] THEN
    DISCH_THEN(X_CHOOSE_THEN `q:num` STRIP_ASSUME_TAC o CONJUNCT1) THEN
    MP_TAC(ISPECL [`k:A ring`; `P:A->bool`; `q:num`]
      RING_OF_INTEGERS_IDEAL_NORM_PRIME_Q) THEN
    ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[PRIME_EXP; EXP_1];
    CONJ_TAC THENL
     [ASM_MESON_TAC[LPI_PRIME_ABOVE_NONZERO];
      MP_TAC(ISPECL [`k:A ring`; `P:A->bool`; `p:num`]
        RING_OF_INTEGERS_IDEAL_NORM_PRIME_Q) THEN
      ASM_REWRITE_TAC[EXP_1]]]);;

(* ------------------------------------------------------------------------- *)
(* So there are exactly [k:Q] prime ideals of norm p if p splits completely: *)
(* then every prime ideal above p has the residue degree one, and there are  *)
(* [k:Q] prime ideals above p (NUMBER_FIELD_TOTALLY_SPLIT_CARD).             *)
(* ------------------------------------------------------------------------- *)

let LPI_NORM_PRIME_CARD_SPLIT = prove
 (`!(k:A ring) p.
        number_field k /\ prime p /\
        totally_split (integer_ring,ring_of_integers k) (ring_of_int k)
                      (ideal_generated integer_ring {&p})
        ==> CARD {P | prime_ideal (ring_of_integers k) P /\
                      ~(P = {ring_0 k}) /\
                      ideal_norm (ring_of_integers k) P = p} =
            extension_degree (subfield_generated k {},k) I`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `p:num`] NUMBER_FIELD_TOTALLY_SPLIT_CARD) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  ASM_SIMP_TAC[LPI_NORM_PRIME_ABOVE] THEN AP_TERM_TAC THEN
  FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I
   [MATCH_MP (REWRITE_RULE[RING_OF_INTEGERS]
     (ISPEC `ring_of_integers k:A ring` SPLITTING_TYPES_INTEGER_RING))
     (ASSUME `prime p`)]) THEN
  SET_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The prime ideals of norm p that are ramified over Q are at most v_p(d_k)  *)
(* in number, the exponent of p in the discriminant. That exponent is at     *)
(* least the sum of f (e - 1) over the prime ideals above p                  *)
(* (NUMBER_FIELD_DISCRIMINANT_PRIME_EXPONENT_GE), and a prime ideal of norm  *)
(* p with e >= 2 is one of them with f = 1, so that its term is at least 1.  *)
(* ------------------------------------------------------------------------- *)

let LPI_RAMIFIED_NORM_PRIME_CARD = prove
 (`!(k:A ring) p.
        number_field k /\ prime p
        ==> CARD {P | prime_ideal (ring_of_integers k) P /\
                      ~(P = {ring_0 k}) /\
                      ideal_norm (ring_of_integers k) P = p /\
                      2 <= ramification_index
                            (integer_ring,ring_of_integers k)
                            (ring_of_int k) P}
            <= index p (num_of_int(abs(number_field_discriminant k)))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `p:num`]
    NUMBER_FIELD_DISCRIMINANT_PRIME_EXPONENT_GE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o CONJUNCT1) THEN
  MATCH_MP_TAC(ARITH_RULE `a:num <= b ==> b <= c ==> a <= c`) THEN
  MP_TAC(ISPECL [`k:A ring`; `p:num`] NUMBER_FIELD_PRIME_IDEALS_ABOVE_Q) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  ABBREV_TAC
   `A = {P | prime_ideal (ring_of_integers k) P /\
             ring_of_num (k:A ring) p IN P}` THEN
  ABBREV_TAC
   `R = {P | prime_ideal (ring_of_integers k) P /\
             ~(P = {ring_0 (k:A ring)}) /\
             ideal_norm (ring_of_integers k) P = p /\
             2 <= ramification_index (integer_ring,ring_of_integers k)
                                     (ring_of_int k) P}` THEN
  SUBGOAL_THEN
   `(R:(A->bool)->bool) SUBSET A /\
    !P. P IN R
        ==> residue_degree (integer_ring,ring_of_integers k)
                           (ring_of_int k) P = 1 /\
            2 <= ramification_index (integer_ring,ring_of_integers k)
                                    (ring_of_int k) P`
  STRIP_ASSUME_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `p:num`] LPI_NORM_PRIME_ABOVE) THEN
    ASM_REWRITE_TAC[] THEN MAP_EVERY EXPAND_TAC ["R"; "A"] THEN
    REWRITE_TAC[EXTENSION; SUBSET; IN_ELIM_THM] THEN MESON_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `FINITE(R:(A->bool)->bool)` ASSUME_TAC THENL
   [ASM_MESON_TAC[FINITE_SUBSET]; ALL_TAC] THEN
  TRANS_TAC LE_TRANS
   `nsum (R:(A->bool)->bool)
         (\P. residue_degree (integer_ring,ring_of_integers k)
                             (ring_of_int k) P *
              (ramification_index (integer_ring,ring_of_integers k)
                                  (ring_of_int k) P - 1))` THEN
  CONJ_TAC THENL
   [ASM_SIMP_TAC[CARD_EQ_NSUM] THEN MATCH_MP_TAC NSUM_LE THEN
    ASM_REWRITE_TAC[] THEN X_GEN_TAC `P:A->bool` THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `P:A->bool`) THEN ASM_REWRITE_TAC[] THEN
    STRIP_TAC THEN ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC;
    MATCH_MP_TAC NSUM_SUBSET_SIMPLE THEN ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* The proper prime powers up to x: psi(x) - theta(x) <= 36 sqrt(x), without *)
(* a logarithm (PRIME_POWER_SUM_SQRT of Extras/primes_in_progressions.ml has *)
(* sqrt(x) log(x)). A number n <= x that is no prime and has mangoldt n > 0  *)
(* is p^k with p prime and k >= 2, and its term is log p. The map that sends *)
(* the pair (p,k) to the number 2 p^(k DIV 2) + k MOD 2 is one to one, and   *)
(* its values lie between 2 and 2 N + 1 for the integer part N of sqrt(x),   *)
(* as p^(k DIV 2) is at least 1 and its square is at most p^k. At such a     *)
(* value m the term log p is mangoldt(m DIV 2). So the sum is at most the    *)
(* sum of mangoldt(m DIV 2) over the m from 2 to 2 N + 1, which is twice the *)
(* sum of mangoldt over 1..N (SUM_PAIR), at most 36 N by Chebyshev's bound   *)
(* PSI_BOUND of Examples/mangoldt.ml.                                        *)
(* ------------------------------------------------------------------------- *)

let LPI_PRIME_POWER_SUM = prove
 (`!x. &1 <= x
       ==> sum {n | 1 <= n /\ &n <= x}
               (\n. mangoldt n - (if prime n then log(&n) else &0))
           <= &36 * sqrt x`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPEC `sqrt x` VK_NUM_LE_REAL) THEN
  ASM_SIMP_TAC[SQRT_POS_LE; REAL_ARITH `&1 <= x ==> &0 <= x`] THEN
  DISCH_THEN(X_CHOOSE_TAC `N:num`) THEN
  ABBREV_TAC
   `Q = {z | prime(FST z) /\ 2 <= SND z /\ &(FST z EXP SND z) <= x}` THEN
  ABBREV_TAC `h = \z. 2 * FST z EXP (SND z DIV 2) + SND z MOD 2` THEN
  SUBGOAL_THEN
   `!p k. (p,k) IN Q
          ==> prime p /\ 2 <= k /\ &(p EXP k) <= x /\ 1 <= k DIV 2 /\
              1 <= p EXP (k DIV 2) /\ p EXP (k DIV 2) <= N`
  ASSUME_TAC THENL
   [EXPAND_TAC "Q" THEN REWRITE_TAC[IN_ELIM_THM] THEN
    REPEAT GEN_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    FIRST_ASSUM(ASSUME_TAC o MATCH_MP PRIME_GE_2) THEN
    REPEAT CONJ_TAC THENL
     [ASM_ARITH_TAC;
      REWRITE_TAC[ARITH_RULE `1 <= n <=> ~(n = 0)`; EXP_EQ_0] THEN
      ASM_ARITH_TAC;
      FIRST_ASSUM(fun th -> GEN_REWRITE_TAC I [GSYM th]) THEN
      MATCH_MP_TAC REAL_LE_RSQRT THEN
      REWRITE_TAC[REAL_OF_NUM_POW; GSYM EXP_MULT] THEN
      TRANS_TAC REAL_LE_TRANS `&(p EXP k)` THEN
      ASM_SIMP_TAC[REAL_OF_NUM_LE; LE_EXP;
                   ARITH_RULE `2 <= p ==> ~(p = 0)`] THEN
      DISJ2_TAC THEN ARITH_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!z w. z IN Q /\ w IN Q /\ (h:num#num->num) z = h w ==> z = w`
  ASSUME_TAC THENL
   [REWRITE_TAC[FORALL_PAIR_THM; PAIR_EQ] THEN
    MAP_EVERY X_GEN_TAC [`p:num`; `k:num`; `q:num`; `l:num`] THEN
    EXPAND_TAC "h" THEN REWRITE_TAC[] THEN STRIP_TAC THEN
    REPEAT(FIRST_X_ASSUM(STRIP_ASSUME_TAC o MATCH_MP (ASSUME
     `!p k. (p,k) IN Q
            ==> prime p /\ 2 <= k /\ &(p EXP k) <= x /\ 1 <= k DIV 2 /\
                1 <= p EXP (k DIV 2) /\ p EXP (k DIV 2) <= N`))) THEN
    MP_TAC(SPECL [`p:num`; `q:num`; `k DIV 2`; `l DIV 2`] EQ_PRIME_EXP) THEN
    ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `IMAGE (h:num#num->num) Q SUBSET 2 * 1..2 * N + 1`
  ASSUME_TAC THENL
   [REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; FORALL_PAIR_THM; IN_NUMSEG] THEN
    MAP_EVERY X_GEN_TAC [`p:num`; `k:num`] THEN
    DISCH_THEN(ANTE_RES_THEN MP_TAC) THEN EXPAND_TAC "h" THEN
    REWRITE_TAC[] THEN ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `FINITE(Q:num#num->bool)` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`h:num#num->num`; `Q:num#num->bool`]
      FINITE_IMAGE_INJ_EQ) THEN
    ANTS_TAC THENL [ASM_MESON_TAC[]; DISCH_THEN(SUBST1_TAC o SYM)] THEN
    ASM_MESON_TAC[FINITE_SUBSET; FINITE_NUMSEG];
    ALL_TAC] THEN
  TRANS_TAC REAL_LE_TRANS `sum Q (\z:num#num. log(&(FST z)))` THEN
  CONJ_TAC THENL
   [TRANS_TAC REAL_LE_TRANS
     `sum {n | n IN {n | 1 <= n /\ &n <= x} /\
               ~(mangoldt n - (if prime n then log(&n) else &0) = &0)}
          (\n. mangoldt n - (if prime n then log(&n) else &0))` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC REAL_EQ_IMP_LE THEN MATCH_MP_TAC SUM_SUPERSET THEN
      SET_TAC[];
      ALL_TAC] THEN
    MATCH_MP_TAC SUM_LE_INCLUDED THEN
    EXISTS_TAC `\z:num#num. FST z EXP SND z` THEN
    ASM_REWRITE_TAC[FORALL_PAIR_THM; EXISTS_PAIR_THM; IN_ELIM_THM] THEN
    REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC FINITE_SUBSET THEN
      EXISTS_TAC `{n | 1 <= n /\ &n <= x}` THEN
      REWRITE_TAC[FINITE_NUM_RANGE_LE] THEN SET_TAC[];
      REPEAT GEN_TAC THEN DISCH_THEN(ANTE_RES_THEN MP_TAC) THEN
      STRIP_TAC THEN MATCH_MP_TAC LOG_POS THEN
      REWRITE_TAC[REAL_OF_NUM_LE] THEN
      FIRST_ASSUM(MP_TAC o MATCH_MP PRIME_GE_2) THEN ARITH_TAC;
      X_GEN_TAC `n:num` THEN ASM_CASES_TAC `prime n` THEN
      ASM_REWRITE_TAC[] THENL
       [MP_TAC(SPECL [`n:num`; `1`] MANGOLDT_PRIMEPOW) THEN
        ASM_REWRITE_TAC[EXP_1; LE_REFL] THEN REAL_ARITH_TAC;
        REWRITE_TAC[REAL_SUB_RZERO] THEN STRIP_TAC THEN
        SUBGOAL_THEN `?p k. 1 <= k /\ prime p /\ n = p EXP k` MP_TAC THENL
         [UNDISCH_TAC `~(mangoldt n = &0)` THEN REWRITE_TAC[mangoldt] THEN
          MESON_TAC[];
          ALL_TAC] THEN
        MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `p:num` THEN
        MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `k:num` THEN
        STRIP_TAC THEN ASM_CASES_TAC `k = 1` THENL
         [ASM_MESON_TAC[EXP_1]; ALL_TAC] THEN
        ASM_SIMP_TAC[MANGOLDT_PRIMEPOW; REAL_LE_REFL] THEN
        EXPAND_TAC "Q" THEN REWRITE_TAC[IN_ELIM_THM] THEN
        ASM_REWRITE_TAC[] THEN
        CONJ_TAC THENL [ASM_ARITH_TAC; ASM_MESON_TAC[]]]];
    ALL_TAC] THEN
  TRANS_TAC REAL_LE_TRANS
   `sum (IMAGE (h:num#num->num) Q) (\m. mangoldt(m DIV 2))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC REAL_EQ_IMP_LE THEN
    W(MP_TAC o PART_MATCH (lhand o rand) SUM_IMAGE o rand o snd) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    MATCH_MP_TAC SUM_EQ THEN REWRITE_TAC[FORALL_PAIR_THM; o_THM] THEN
    MAP_EVERY X_GEN_TAC [`p:num`; `k:num`] THEN
    DISCH_THEN(ANTE_RES_THEN STRIP_ASSUME_TAC) THEN EXPAND_TAC "h" THEN
    REWRITE_TAC[] THEN
    SUBGOAL_THEN
     `(2 * p EXP (k DIV 2) + k MOD 2) DIV 2 = p EXP (k DIV 2)`
    SUBST1_TAC THENL [ARITH_TAC; ASM_SIMP_TAC[MANGOLDT_PRIMEPOW]];
    ALL_TAC] THEN
  TRANS_TAC REAL_LE_TRANS
   `sum (2 * 1..2 * N + 1) (\m. mangoldt(m DIV 2))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC SUM_SUBSET_SIMPLE THEN
    ASM_REWRITE_TAC[FINITE_NUMSEG; MANGOLDT_POS_LE];
    ALL_TAC] THEN
  REWRITE_TAC[SUM_PAIR] THEN
  REWRITE_TAC[ARITH_RULE `(2 * i) DIV 2 = i /\ (2 * i + 1) DIV 2 = i`] THEN
  REWRITE_TAC[GSYM REAL_MUL_2; SUM_LMUL] THEN
  MP_TAC(SPEC `N:num` PSI_BOUND) THEN
  UNDISCH_TAC `!n. &n <= sqrt x <=> n <= N` THEN
  DISCH_THEN(MP_TAC o SPEC `N:num`) THEN
  REWRITE_TAC[LE_REFL; ETA_AX] THEN REAL_ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* Two small facts. A term of the sum above is not negative, and             *)
(* mangoldt p = log p at a prime p. A sum over the primes up to x is a sum   *)
(* over the numbers from a to x, for a = 1 or 2.                             *)
(* ------------------------------------------------------------------------- *)

let LPI_PRIME_POWER_TERM = prove
 (`!m. &0 <= mangoldt m - (if prime m then log(&m) else &0) /\
       (prime m ==> mangoldt m = log(&m))`,
  GEN_TAC THEN ASM_CASES_TAC `prime m` THEN
  ASM_REWRITE_TAC[REAL_SUB_RZERO; MANGOLDT_POS_LE] THEN
  MP_TAC(SPECL [`m:num`; `1`] MANGOLDT_PRIMEPOW) THEN
  ASM_REWRITE_TAC[EXP_1; LE_REFL] THEN REAL_ARITH_TAC);;

let LPI_SUM_PRIMES = prove
 (`!a f x. a <= 2
           ==> sum {p | prime p /\ &p <= x} f =
               sum {n | a <= n /\ &n <= x}
                   (\n. if prime n then f n else &0)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[GSYM SUM_RESTRICT_SET] THEN
  AP_THM_TAC THEN AP_TERM_TAC THEN REWRITE_TAC[EXTENSION; IN_ELIM_THM] THEN
  X_GEN_TAC `p:num` THEN ASM_CASES_TAC `prime p` THEN
  ASM_REWRITE_TAC[] THEN ASM_CASES_TAC `&p <= x` THEN ASM_REWRITE_TAC[] THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP PRIME_GE_2) THEN ASM_ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* The prime ideals of degree one against all prime ideals, for the sums of  *)
(* the von Mangoldt function of the field (at m: the sum of log N P over the *)
(* prime ideals P with N P^j = m for some j >= 1). The sum over the m <= x   *)
(* is at most the sum of log p over the prime ideals of prime norm p <= x,   *)
(* plus 36 [k:Q] sqrt(x). Term by term: at a prime m the function is the     *)
(* number of the prime ideals of norm m times log m (PIT_MANGOLDT_PRIME); at *)
(* the other m it is at most [k:Q] mangoldt m (DEDEKIND_MANGOLDT_BOUND), and *)
(* these m are the proper prime powers of LPI_PRIME_POWER_SUM.               *)
(* ------------------------------------------------------------------------- *)

let LPI_PSI_NORM_PRIME = prove
 (`!(k:A ring) x.
        number_field k /\ &1 <= x
        ==> sum {m | 1 <= m /\ &m <= x}
                (\m. sum {P | prime_ideal (ring_of_integers k) P /\
                              ~(P = {ring_0 k}) /\
                              ?j. 1 <= j /\
                                  ideal_norm (ring_of_integers k) P EXP j = m}
                         (\P. log(&(ideal_norm (ring_of_integers k) P))))
            <= sum {p | prime p /\ &p <= x}
                   (\p. &(CARD {P | prime_ideal (ring_of_integers k) P /\
                                    ~(P = {ring_0 k}) /\
                                    ideal_norm (ring_of_integers k) P = p}) *
                        log(&p)) +
               &36 * &(extension_degree (subfield_generated k {},k) I) *
               sqrt x`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPEC `x:real` LPI_PRIME_POWER_SUM) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o MATCH_MP
   (MATCH_MP (REWRITE_RULE[IMP_CONJ] REAL_LE_LMUL)
     (SPEC `extension_degree (subfield_generated (k:A ring) {},k) I`
           REAL_POS))) THEN
  MATCH_MP_TAC(REAL_ARITH
   `l <= s + a ==> a <= n * &36 * r ==> l <= s + &36 * n * r`) THEN
  REWRITE_TAC[REWRITE_RULE[ARITH] (SPEC `1` LPI_SUM_PRIMES)] THEN
  REWRITE_TAC[GSYM SUM_LMUL] THEN
  SIMP_TAC[GSYM SUM_ADD; FINITE_NUM_RANGE_LE] THEN
  MATCH_MP_TAC SUM_LE THEN REWRITE_TAC[FINITE_NUM_RANGE_LE; IN_ELIM_THM] THEN
  X_GEN_TAC `m:num` THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `m:num`] DEDEKIND_MANGOLDT_BOUND) THEN
  MP_TAC(ISPECL [`k:A ring`; `m:num`] PIT_MANGOLDT_PRIME) THEN
  MP_TAC(SPEC `m:num` LPI_PRIME_POWER_TERM) THEN
  ASM_REWRITE_TAC[] THEN COND_CASES_TAC THEN ASM_REWRITE_TAC[] THENL
   [DISCH_THEN(SUBST1_TAC o CONJUNCT2) THEN REAL_ARITH_TAC;
    REAL_ARITH_TAC]);;

(* ------------------------------------------------------------------------- *)
(* The Cesaro sums and the prime ideals of degree one: by the theorem        *)
(* PRIME_IDEAL_CESARO the sum of the von Mangoldt function of the field with *)
(* the weights 1 - m/x is at least x/2 - C sqrt(x) (log d + [k:Q]). It is a  *)
(* sum over the m <= x (PIT_PSI_SUM_WEIGHT) with weights between 0 and 1, so *)
(* it is at most the sum of LPI_PSI_NORM_PRIME. Hence the sum of log p over  *)
(* the prime ideals of prime norm p <= x is at least                         *)
(* x/2 - (C + 36) sqrt(x) (log d + [k:Q]).                                   *)
(* ------------------------------------------------------------------------- *)

let LPI_CESARO_NORM_PRIME = prove
 (`?C. !(k:A ring) x.
        number_field k /\ &1 <= x
        ==> x / &2
            <= sum {p | prime p /\ &p <= x}
                   (\p. &(CARD {P | prime_ideal (ring_of_integers k) P /\
                                    ~(P = {ring_0 k}) /\
                                    ideal_norm (ring_of_integers k) P = p}) *
                        log(&p)) +
               C * sqrt x *
               (log(abs(real_of_int(number_field_discriminant k))) +
                &(extension_degree (subfield_generated k {},k) I))`,
  X_CHOOSE_TAC `C1:real` PRIME_IDEAL_CESARO THEN
  EXISTS_TAC `abs C1 + &36` THEN REPEAT STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`k:A ring`; `x:real`]) THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`k:A ring`; `\m:num. &1 - &m / x`; `x:real`]
    PIT_PSI_SUM_WEIGHT) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `x:real`] LPI_PSI_NORM_PRIME) THEN
  ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC(REAL_ARITH
   `w <= psi /\ b + c <= d
    ==> psi <= s + b ==> abs(w - h) <= c ==> h <= s + d`) THEN
  SUBGOAL_THEN
   `&0 <= sqrt x /\
    &0 <= log(abs(real_of_int(number_field_discriminant (k:A ring))))`
  STRIP_ASSUME_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `&1`] PIT_LOG_DISCRIMINANT) THEN
    ASM_REWRITE_TAC[REAL_LT_01] THEN
    DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
    ASM_SIMP_TAC[SQRT_POS_LE; REAL_ARITH `&1 <= x ==> &0 <= x`];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC SUM_LE THEN REWRITE_TAC[FINITE_NUM_RANGE_LE; IN_ELIM_THM] THEN
    X_GEN_TAC `m:num` THEN STRIP_TAC THEN
    GEN_REWRITE_TAC RAND_CONV [GSYM REAL_MUL_RID] THEN
    MATCH_MP_TAC REAL_LE_LMUL THEN
    ASM_SIMP_TAC[DEDEKIND_MANGOLDT_BOUND] THEN
    REWRITE_TAC[REAL_ARITH `&1 - y <= &1 <=> &0 <= y`] THEN
    MATCH_MP_TAC REAL_LE_DIV THEN REWRITE_TAC[REAL_POS] THEN
    ASM_REAL_ARITH_TAC;
    REWRITE_TAC[REAL_ARITH
     `(a + &36) * r * l = &36 * r * l + a * r * l`] THEN
    MATCH_MP_TAC REAL_LE_ADD2 THEN CONJ_TAC THENL
     [REWRITE_TAC[REAL_ARITH
       `&36 * n * r <= &36 * r * l <=> r * n <= r * l`] THEN
      MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REAL_ARITH_TAC;
      MATCH_MP_TAC REAL_LE_RMUL THEN CONJ_TAC THENL
       [REAL_ARITH_TAC; ALL_TAC] THEN
      MATCH_MP_TAC REAL_LE_MUL THEN ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC REAL_LE_ADD THEN ASM_REWRITE_TAC[REAL_POS]]]);;

(* ------------------------------------------------------------------------- *)
(* The same for the numbers of the prime ideals: those of norm at most x are *)
(* those of prime norm p <= x and at most 72 [k:Q] sqrt(x) others. The       *)
(* number of all is the sum over the n <= x of the numbers of the prime      *)
(* ideals of norm n (PIT_PI_SUM). For n >= 2 that number is at most twice    *)
(* its product with log n, which is at most the von Mangoldt function of the *)
(* field at n (PIT_MANGOLDT_PRIME): so, for n not a prime, at most           *)
(* 2 [k:Q] mangoldt n.                                                       *)
(* ------------------------------------------------------------------------- *)

let LPI_NORM_PRIME_COUNT = prove
 (`!(k:A ring) x.
        number_field k /\ &1 <= x
        ==> sum {p | prime p /\ &p <= x}
                (\p. &(CARD {P | prime_ideal (ring_of_integers k) P /\
                                 ~(P = {ring_0 k}) /\
                                 ideal_norm (ring_of_integers k) P = p}))
            <= &(CARD {P | prime_ideal (ring_of_integers k) P /\
                           ~(P = {ring_0 k}) /\
                           &(ideal_norm (ring_of_integers k) P) <= x}) /\
            &(CARD {P | prime_ideal (ring_of_integers k) P /\
                        ~(P = {ring_0 k}) /\
                        &(ideal_norm (ring_of_integers k) P) <= x})
            <= sum {p | prime p /\ &p <= x}
                   (\p. &(CARD {P | prime_ideal (ring_of_integers k) P /\
                                    ~(P = {ring_0 k}) /\
                                    ideal_norm (ring_of_integers k) P = p})) +
               &72 * &(extension_degree (subfield_generated k {},k) I) *
               sqrt x`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN ASM_SIMP_TAC[PIT_PI_SUM] THEN
  REWRITE_TAC[REWRITE_RULE[ARITH] (SPEC `2` LPI_SUM_PRIMES)] THEN
  SUBGOAL_THEN
   `FINITE {n | 2 <= n /\ &n <= x} /\
    {n | 2 <= n /\ &n <= x} SUBSET {n | 1 <= n /\ &n <= x}`
  STRIP_ASSUME_TAC THENL
   [MATCH_MP_TAC(TAUT `q /\ (q ==> p) ==> p /\ q`) THEN CONJ_TAC THENL
     [REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN ARITH_TAC;
      MESON_TAC[FINITE_SUBSET; FINITE_NUM_RANGE_LE]];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC SUM_LE THEN ASM_REWRITE_TAC[] THEN GEN_TAC THEN
    DISCH_TAC THEN COND_CASES_TAC THEN REWRITE_TAC[REAL_LE_REFL; REAL_POS];
    ALL_TAC] THEN
  MP_TAC(SPEC `x:real` LPI_PRIME_POWER_SUM) THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `sum {n | 2 <= n /\ &n <= x}
        (\n. mangoldt n - (if prime n then log(&n) else &0))
    <= sum {n | 1 <= n /\ &n <= x}
           (\n. mangoldt n - (if prime n then log(&n) else &0))`
  MP_TAC THENL
   [MATCH_MP_TAC SUM_SUBSET_SIMPLE THEN
    ASM_REWRITE_TAC[FINITE_NUM_RANGE_LE; LPI_PRIME_POWER_TERM];
    ALL_TAC] THEN
  REWRITE_TAC[IMP_IMP] THEN
  DISCH_THEN(MP_TAC o MATCH_MP REAL_LE_TRANS) THEN
  DISCH_THEN(MP_TAC o MATCH_MP
   (MATCH_MP (REWRITE_RULE[IMP_CONJ] REAL_LE_LMUL)
     (SPEC `2 * extension_degree (subfield_generated (k:A ring) {},k) I`
           REAL_POS))) THEN
  REWRITE_TAC[GSYM REAL_OF_NUM_MUL] THEN
  MATCH_MP_TAC(REAL_ARITH
   `l <= s + a ==> a <= (&2 * n) * &36 * r ==> l <= s + &72 * n * r`) THEN
  REWRITE_TAC[GSYM SUM_LMUL] THEN ASM_SIMP_TAC[GSYM SUM_ADD] THEN
  MATCH_MP_TAC SUM_LE THEN ASM_REWRITE_TAC[IN_ELIM_THM] THEN
  X_GEN_TAC `m:num` THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `m:num`] DEDEKIND_MANGOLDT_BOUND) THEN
  MP_TAC(ISPECL [`k:A ring`; `m:num`] PIT_MANGOLDT_PRIME) THEN
  MP_TAC(SPEC `m:num` LPI_PRIME_POWER_TERM) THEN
  ASM_SIMP_TAC[ARITH_RULE `2 <= m ==> 1 <= m`] THEN
  COND_CASES_TAC THEN ASM_REWRITE_TAC[] THENL
   [DISCH_THEN(SUBST1_TAC o CONJUNCT2) THEN REAL_ARITH_TAC; ALL_TAC] THEN
  MATCH_MP_TAC(REAL_ARITH
   `&0 <= c * (&2 * l - &1)
    ==> &0 <= mm - &0
        ==> c * l <= lam /\ lam <= c * l + n * mm
            ==> &0 <= lam /\ lam <= n * mm
                ==> c <= &0 + (&2 * n) * (mm - &0)`) THEN
  MATCH_MP_TAC REAL_LE_MUL THEN REWRITE_TAC[REAL_POS] THEN
  MP_TAC(SPECL [`&2`; `&m`] LOG_MONO_LE_IMP) THEN
  ASM_REWRITE_TAC[REAL_OF_NUM_LE; REAL_OF_NUM_LT; ARITH] THEN
  MP_TAC LOG_2_BOUNDS THEN REAL_ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* The least prime ideal of degree one. Let C be the constant of             *)
(* LPI_CESARO_NORM_PRIME, L = log d + [k:Q] >= 1, y = (2 C + 2) L and        *)
(* x = y^2. If no nonzero prime ideal had a prime norm p <= x, the sum of    *)
(* that lemma would be empty, and x/2 <= C y L: but x/2 = (C + 1) y L.       *)
(* ------------------------------------------------------------------------- *)

let LEAST_PRIME_IDEAL = prove
 (`?C. !(k:A ring).
        number_field k
        ==> ?P. prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k}) /\
                prime(ideal_norm (ring_of_integers k) P) /\
                &(ideal_norm (ring_of_integers k) P)
                <= C * (log(abs(real_of_int(number_field_discriminant k))) +
                        &(extension_degree (subfield_generated k {},k) I))
                       pow 2`,
  X_CHOOSE_TAC `C0:real` LPI_CESARO_NORM_PRIME THEN
  EXISTS_TAC `(&2 * abs C0 + &2) pow 2` THEN
  X_GEN_TAC `k:A ring` THEN DISCH_TAC THEN
  REWRITE_TAC[GSYM REAL_POW_MUL] THEN
  ABBREV_TAC
   `L = log(abs(real_of_int(number_field_discriminant (k:A ring)))) +
        &(extension_degree (subfield_generated k {},k) I)` THEN
  ABBREV_TAC `y = (&2 * abs C0 + &2) * L` THEN
  SUBGOAL_THEN `&1 <= L /\ &2 * L <= y` STRIP_ASSUME_TAC THENL
   [MATCH_MP_TAC(TAUT `p /\ (p ==> q) ==> p /\ q`) THEN CONJ_TAC THENL
     [MP_TAC(ISPECL [`k:A ring`; `&1`] PIT_LOG_DISCRIMINANT) THEN
      ASM_REWRITE_TAC[REAL_LT_01] THEN EXPAND_TAC "L" THEN REAL_ARITH_TAC;
      DISCH_TAC THEN EXPAND_TAC "y" THEN
      MP_TAC(ISPECL [`abs(C0:real)`; `L:real`] REAL_LE_MUL) THEN
      ASM_REAL_ARITH_TAC];
    ALL_TAC] THEN
  MATCH_MP_TAC(TAUT `(~p ==> F) ==> p`) THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`k:A ring`; `y pow 2`]) THEN
  SUBGOAL_THEN `&1 <= y /\ &0 <= y /\ &0 < y * L` STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THENL
     [ASM_REAL_ARITH_TAC; ASM_REAL_ARITH_TAC;
      MATCH_MP_TAC REAL_LT_MUL THEN ASM_REAL_ARITH_TAC];
    ALL_TAC] THEN
  ASM_SIMP_TAC[REAL_POW_LE_1; POW_2_SQRT] THEN
  MATCH_MP_TAC(REAL_ARITH
   `s = &0 /\ c * y * l < y2 / &2 ==> ~(y2 / &2 <= s + c * y * l)`) THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC SUM_EQ_0 THEN REWRITE_TAC[IN_ELIM_THM] THEN
    X_GEN_TAC `p:num` THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `{P | prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k}) /\
           ideal_norm (ring_of_integers (k:A ring)) P = p} = {}`
     (fun th -> REWRITE_TAC[th; CARD_CLAUSES; REAL_MUL_LZERO]) THEN
    GEN_REWRITE_TAC I [EXTENSION] THEN
    REWRITE_TAC[NOT_IN_EMPTY; IN_ELIM_THM] THEN ASM_MESON_TAC[];
    SUBGOAL_THEN `y pow 2 / &2 = (abs C0 + &1) * y * L` SUBST1_TAC THENL
     [EXPAND_TAC "y" THEN REAL_ARITH_TAC; ALL_TAC] THEN
    MATCH_MP_TAC REAL_LT_RMUL THEN ASM_REWRITE_TAC[] THEN REAL_ARITH_TAC]);;

(* ------------------------------------------------------------------------- *)
(* The exponents v_p(D) of the primes in a natural number D that is not 0,   *)
(* in logarithms: the sum of v_p(D) log p over the primes p <= y is at most  *)
(* log D (LPI_LOG_FACTORIZATION_LE). By induction on D: all v_p(1) are 0;    *)
(* otherwise D = q E with a prime q, v_q(D) = v_q(E) + 1 and                 *)
(* v_p(D) = v_p(E) for the other primes (INDEX_MUL, INDEX_PRIME), and        *)
(* log D = log q + log E. On the primes p >= x >= 1 the weight log p is at   *)
(* least log x (LPI_LOG_INDEX_SUM). The absolute value of the discriminant   *)
(* as a natural number, num_of_int(abs(number_field_discriminant k)), is not *)
(* 0, as a real number it is d, and a natural number that divides the        *)
(* discriminant divides it (LPI_DISCRIMINANT_NUM). For D = d: the sum of     *)
(* v_p(d) over the primes p <= y is at most 2 log d, as log 2 >= 1/2, and    *)
(* the sum of v_p(d) log p is at most log d (LPI_DISCRIMINANT_INDEX_SUM).    *)
(* ------------------------------------------------------------------------- *)

let LPI_LOG_FACTORIZATION_LE = prove
 (`!D y. ~(D = 0)
         ==> sum {p | prime p /\ &p <= y} (\p. &(index p D) * log(&p))
             <= log(&D)`,
  MATCH_MP_TAC num_WF THEN X_GEN_TAC `D:num` THEN DISCH_TAC THEN
  X_GEN_TAC `y:real` THEN DISCH_TAC THEN
  ASM_CASES_TAC `D = 1` THENL
   [ASM_REWRITE_TAC[INDEX_1; REAL_MUL_LZERO; SUM_0; LOG_1; REAL_LE_REFL];
    ALL_TAC] THEN
  MP_TAC(SPEC `D:num` PRIME_FACTOR) THEN ASM_REWRITE_TAC[divides] THEN
  DISCH_THEN(X_CHOOSE_THEN `q:num` (CONJUNCTS_THEN2 ASSUME_TAC
   (X_CHOOSE_THEN `E:num` SUBST_ALL_TAC))) THEN
  SUBGOAL_THEN `~(q = 0) /\ ~(E = 0) /\ 2 <= q` STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[MULT_EQ_0; PRIME_GE_2]; ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `E:num`) THEN ANTS_TAC THENL
   [GEN_REWRITE_TAC LAND_CONV [ARITH_RULE `e = 1 * e`] THEN
    ASM_REWRITE_TAC[LT_MULT_RCANCEL] THEN ASM_ARITH_TAC;
    DISCH_THEN(MP_TAC o SPEC `y:real`) THEN ASM_REWRITE_TAC[]] THEN
  SUBGOAL_THEN
   `sum {p | prime p /\ &p <= y} (\p. &(index p (q * E)) * log(&p)) =
    (if q IN {p | prime p /\ &p <= y} then log(&q) else &0) +
    sum {p | prime p /\ &p <= y} (\p. &(index p E) * log(&p))`
  SUBST1_TAC THENL
   [REWRITE_TAC[GSYM SUM_DELTA] THEN
    SIMP_TAC[GSYM SUM_ADD; FINITE_PRIMES_LE_REAL] THEN
    MATCH_MP_TAC SUM_EQ THEN REWRITE_TAC[IN_ELIM_THM] THEN
    X_GEN_TAC `p:num` THEN STRIP_TAC THEN
    ASM_SIMP_TAC[INDEX_MUL; GSYM REAL_OF_NUM_ADD;
      MESON[INDEX_PRIME]
       `!p a. prime p ==> index a p = if a = p then 1 else 0`] THEN
    COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  ASM_SIMP_TAC[GSYM REAL_OF_NUM_MUL; LOG_MUL; REAL_OF_NUM_LT; LT_NZ] THEN
  MATCH_MP_TAC(REAL_ARITH
   `d <= lq ==> s <= le ==> d + s <= lq + le`) THEN
  COND_CASES_TAC THEN REWRITE_TAC[REAL_LE_REFL] THEN
  MATCH_MP_TAC LOG_POS THEN REWRITE_TAC[REAL_OF_NUM_LE] THEN ASM_ARITH_TAC);;

let LPI_LOG_INDEX_SUM = prove
 (`!D x y. ~(D = 0) /\ &1 <= x
           ==> sum {p | prime p /\ x <= &p /\ &p <= y} (\p. &(index p D)) *
               log x
               <= log(&D)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`D:num`; `y:real`] LPI_LOG_FACTORIZATION_LE) THEN
  ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC(REAL_ARITH `a <= b ==> b <= c ==> a <= c`) THEN
  SUBGOAL_THEN
   `{p | prime p /\ x <= &p /\ &p <= y} SUBSET {p | prime p /\ &p <= y}`
  ASSUME_TAC THENL [SET_TAC[]; ALL_TAC] THEN
  TRANS_TAC REAL_LE_TRANS
   `sum {p | prime p /\ x <= &p /\ &p <= y}
        (\p. &(index p D) * log(&p))` THEN
  CONJ_TAC THENL
   [REWRITE_TAC[GSYM SUM_RMUL] THEN MATCH_MP_TAC SUM_LE THEN
    CONJ_TAC THENL
     [ASM_MESON_TAC[FINITE_SUBSET; FINITE_PRIMES_LE_REAL]; ALL_TAC] THEN
    REWRITE_TAC[IN_ELIM_THM] THEN X_GEN_TAC `p:num` THEN STRIP_TAC THEN
    MATCH_MP_TAC REAL_LE_LMUL THEN REWRITE_TAC[REAL_POS] THEN
    MATCH_MP_TAC LOG_MONO_LE_IMP THEN ASM_REAL_ARITH_TAC;
    MATCH_MP_TAC SUM_SUBSET_SIMPLE THEN
    ASM_REWRITE_TAC[FINITE_PRIMES_LE_REAL; IN_DIFF; IN_ELIM_THM] THEN
    X_GEN_TAC `p:num` THEN STRIP_TAC THEN
    MATCH_MP_TAC REAL_LE_MUL THEN REWRITE_TAC[REAL_POS] THEN
    MATCH_MP_TAC LOG_POS THEN REWRITE_TAC[REAL_OF_NUM_LE] THEN
    FIRST_ASSUM(MP_TAC o MATCH_MP PRIME_GE_2) THEN ARITH_TAC]);;

let LPI_DISCRIMINANT_NUM = prove
 (`!k:A ring.
        number_field k
        ==> ~(num_of_int(abs(number_field_discriminant k)) = 0) /\
            &(num_of_int(abs(number_field_discriminant k))) =
            abs(real_of_int(number_field_discriminant k)) /\
            (!q. (&q:int) divides number_field_discriminant k
                 ==> q divides num_of_int(abs(number_field_discriminant k)))`,
  GEN_TAC THEN
  DISCH_THEN(MP_TAC o MATCH_MP NUMBER_FIELD_DISCRIMINANT_NONZERO) THEN
  MP_TAC(SPEC `abs(number_field_discriminant (k:A ring))`
    INT_OF_NUM_OF_INT) THEN
  REWRITE_TAC[INT_ABS_POS; GSYM int_abs_th] THEN
  ONCE_REWRITE_TAC[GSYM INT_DIVIDES_RABS] THEN
  SPEC_TAC(`num_of_int(abs(number_field_discriminant (k:A ring)))`,
           `D:num`) THEN
  GEN_TAC THEN ONCE_REWRITE_TAC[GSYM INT_ABS_ZERO] THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN
  REWRITE_TAC[int_of_num_th; INT_OF_NUM_EQ; GSYM num_divides]);;

let LPI_DISCRIMINANT_INDEX_SUM = prove
 (`!(k:A ring) y.
        number_field k
        ==> sum {p | prime p /\ &p <= y}
                (\p. &(index p (num_of_int
                                 (abs(number_field_discriminant k)))))
            <= &2 * log(abs(real_of_int(number_field_discriminant k))) /\
            sum {p | prime p /\ &p <= y}
                (\p. &(index p (num_of_int
                                 (abs(number_field_discriminant k)))) *
                     log(&p))
            <= log(abs(real_of_int(number_field_discriminant k)))`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP LPI_DISCRIMINANT_NUM) THEN
  ABBREV_TAC `D = num_of_int(abs(number_field_discriminant (k:A ring)))` THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (SUBST1_TAC o SYM o CONJUNCT1)) THEN
  ASM_SIMP_TAC[LPI_LOG_FACTORIZATION_LE] THEN
  MP_TAC(SPECL [`D:num`; `&2`; `y:real`] LPI_LOG_INDEX_SUM) THEN
  ASM_REWRITE_TAC[REAL_OF_NUM_LE; ARITH] THEN
  SUBGOAL_THEN
   `{p | prime p /\ 2 <= p /\ &p <= y} = {p | prime p /\ &p <= y}`
  SUBST1_TAC THENL
   [REWRITE_TAC[EXTENSION; IN_ELIM_THM] THEN MESON_TAC[PRIME_GE_2];
    ALL_TAC] THEN
  MATCH_MP_TAC(REAL_ARITH
   `&0 <= s * (l2 - &1 / &2) ==> s * l2 <= ld ==> s <= &2 * ld`) THEN
  MATCH_MP_TAC REAL_LE_MUL THEN CONJ_TAC THENL
   [MATCH_MP_TAC SUM_POS_LE THEN REWRITE_TAC[REAL_POS];
    MP_TAC LOG_2_BOUNDS THEN REAL_ARITH_TAC]);;

(* ------------------------------------------------------------------------- *)
(* A field that is Galois over Q. The Galois group permutes the prime ideals *)
(* above p transitively, so they all have the same ramification index e and  *)
(* the same residue degree f, and the fundamental identity reads             *)
(* r e f = [k:Q] for their number r. It is NUMBER_FIELD_DECOMPOSITION_GROUP  *)
(* for k over its prime subfield, whose ring of integers is a copy of Z:     *)
(* RING_OF_INTEGERS_PRIME_SUBFIELD_IDEAL, RAMIFICATION_INDEX_PRIME_SUBFIELD  *)
(* and RESIDUE_DEGREE_PRIME_SUBFIELD carry the statement over to the prime   *)
(* number p and to e and f over Z.                                           *)
(* ------------------------------------------------------------------------- *)

let LPI_GALOIS_FUNDAMENTAL_IDENTITY = prove
 (`!(k:A ring) p P.
        number_field k /\ galois_extension (subfield_generated k {},k) I /\
        prime p /\ prime_ideal (ring_of_integers k) P /\ ring_of_num k p IN P
        ==> CARD {Q | prime_ideal (ring_of_integers k) Q /\
                      ring_of_num k p IN Q} *
            ramification_index (integer_ring,ring_of_integers k)
                               (ring_of_int k) P *
            residue_degree (integer_ring,ring_of_integers k)
                           (ring_of_int k) P =
            extension_degree (subfield_generated k {},k) I`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `p:num`]
    RING_OF_INTEGERS_PRIME_SUBFIELD_IDEAL) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`I:A->A`; `subfield_generated (k:A ring) {}`; `k:A ring`;
    `ideal_generated (ring_of_integers(subfield_generated (k:A ring) {}))
                     {ring_of_num k p}`;
    `P:A->bool`] NUMBER_FIELD_DECOMPOSITION_GROUP) THEN
  ASM_SIMP_TAC[PRIME_IMP_RING_IDEAL; CONJUNCT1(CONJUNCT2 SUBFIELD_GENERATED);
               RAMIFICATION_INDEX_PRIME_SUBFIELD; NUMBER_FIELD_IMP_FIELD] THEN
  SUBGOAL_THEN `~(P = {ring_0 (k:A ring)})` ASSUME_TAC THENL
   [ASM_MESON_TAC[LPI_PRIME_ABOVE_NONZERO]; ALL_TAC] THEN
  ASM_SIMP_TAC[RESIDUE_DEGREE_PRIME_SUBFIELD] THEN
  DISCH_THEN(SUBST1_TAC o SYM o CONJUNCT2 o CONJUNCT2) THEN
  AP_THM_TAC THEN AP_TERM_TAC THEN AP_TERM_TAC THEN
  REWRITE_TAC[EXTENSION; IN_ELIM_THM] THEN
  ASM_MESON_TAC[PRIME_IMP_RING_IDEAL]);;

(* ------------------------------------------------------------------------- *)
(* Hence, in a field that is Galois over Q, if p does not split completely   *)
(* then every prime ideal of norm p is ramified over Q: it has f = 1, and    *)
(* e = 1 would give [k:Q] prime ideals above p.                              *)
(* ------------------------------------------------------------------------- *)

let LPI_GALOIS_NORM_PRIME_RAMIFIED = prove
 (`!(k:A ring) p P.
        number_field k /\ galois_extension (subfield_generated k {},k) I /\
        prime p /\
        ~totally_split (integer_ring,ring_of_integers k) (ring_of_int k)
                       (ideal_generated integer_ring {&p}) /\
        prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k}) /\
        ideal_norm (ring_of_integers k) P = p
        ==> 2 <= ramification_index (integer_ring,ring_of_integers k)
                                    (ring_of_int k) P`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `p:num`] LPI_NORM_PRIME_ABOVE) THEN
  ASM_REWRITE_TAC[] THEN GEN_REWRITE_TAC LAND_CONV [EXTENSION] THEN
  DISCH_THEN(MP_TAC o SPEC `P:A->bool`) THEN
  ASM_REWRITE_TAC[IN_ELIM_THM] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `P:A->bool`; `p:num`]
    NUMBER_FIELD_RAMIFICATION_RESIDUE_BOUNDS_Q) THEN
  MP_TAC(ISPECL [`k:A ring`; `p:num`; `P:A->bool`]
    LPI_GALOIS_FUNDAMENTAL_IDENTITY) THEN
  UNDISCH_TAC
   `~totally_split (integer_ring,ring_of_integers (k:A ring)) (ring_of_int k)
                   (ideal_generated integer_ring {&p})` THEN
  ASM_SIMP_TAC[NUMBER_FIELD_TOTALLY_SPLIT_CARD; MULT_CLAUSES] THEN
  ASM_CASES_TAC
   `ramification_index (integer_ring,ring_of_integers k) (ring_of_int k)
                       (P:A->bool) = 1` THEN
  ASM_REWRITE_TAC[MULT_CLAUSES] THENL [MESON_TAC[]; ASM_ARITH_TAC]);;

(* ------------------------------------------------------------------------- *)
(* A field that is Galois over Q: the number of the prime ideals of norm p   *)
(* is [k:Q] if p splits completely (LPI_NORM_PRIME_CARD_SPLIT); if p does    *)
(* not, they are all ramified over Q (LPI_GALOIS_NORM_PRIME_RAMIFIED), and   *)
(* their number is at most v_p(d_k) (LPI_RAMIFIED_NORM_PRIME_CARD).          *)
(* ------------------------------------------------------------------------- *)

let LPI_GALOIS_NORM_PRIME_CARD = prove
 (`!(k:A ring) p.
        number_field k /\ galois_extension (subfield_generated k {},k) I /\
        prime p
        ==> (if totally_split (integer_ring,ring_of_integers k)
                              (ring_of_int k)
                              (ideal_generated integer_ring {&p})
             then &(extension_degree (subfield_generated k {},k) I)
             else &0)
            <= &(CARD {P | prime_ideal (ring_of_integers k) P /\
                           ~(P = {ring_0 k}) /\
                           ideal_norm (ring_of_integers k) P = p}) /\
            &(CARD {P | prime_ideal (ring_of_integers k) P /\
                        ~(P = {ring_0 k}) /\
                        ideal_norm (ring_of_integers k) P = p})
            <= (if totally_split (integer_ring,ring_of_integers k)
                                 (ring_of_int k)
                                 (ideal_generated integer_ring {&p})
                then &(extension_degree (subfield_generated k {},k) I)
                else &0) +
               &(index p (num_of_int(abs(number_field_discriminant k))))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN COND_CASES_TAC THENL
   [ASM_SIMP_TAC[LPI_NORM_PRIME_CARD_SPLIT; REAL_LE_REFL; REAL_LE_ADDR;
                 REAL_POS];
    ALL_TAC] THEN
  REWRITE_TAC[REAL_POS; REAL_ADD_LID; REAL_OF_NUM_LE] THEN
  MP_TAC(ISPECL [`k:A ring`; `p:num`] LPI_RAMIFIED_NORM_PRIME_CARD) THEN
  ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC(ARITH_RULE `a:num = b ==> b <= c ==> a <= c`) THEN
  AP_TERM_TAC THEN GEN_REWRITE_TAC I [EXTENSION] THEN
  X_GEN_TAC `P:A->bool` THEN REWRITE_TAC[IN_ELIM_THM] THEN
  ASM_MESON_TAC[LPI_GALOIS_NORM_PRIME_RAMIFIED]);;

(* ------------------------------------------------------------------------- *)
(* The primes that split completely in a field that is Galois over Q,        *)
(* counted. A sum over the primes p <= x of a constant a for the p with a    *)
(* property Q is a times the number of these p (LPI_SUM_PRIMES_CARD). By     *)
(* LPI_GALOIS_NORM_PRIME_CARD the number of the prime ideals of prime norm   *)
(* p <= x lies between [k:Q] times the number of the p <= x that split       *)
(* completely and that plus the sum of the v_p(d_k) over the p <= x, which   *)
(* is at most 2 log d (LPI_DISCRIMINANT_INDEX_SUM); by LPI_NORM_PRIME_COUNT  *)
(* it differs from the number of all prime ideals of norm at most x by at    *)
(* most 72 [k:Q] sqrt(x). Here [k:Q] <= 2 log(d x^[k:Q]), as                 *)
(* log x >= log 2 >= 1/2, and log d <= sqrt(x) log(d x^[k:Q]). The theorem   *)
(* PRIME_IDEAL_THEOREM does the rest.                                        *)
(* ------------------------------------------------------------------------- *)

let LPI_SUM_PRIMES_CARD = prove
 (`!Q a x. sum {p | prime p /\ &p <= x} (\p. if Q p then a else &0) =
           a * &(CARD {p | prime p /\ &p <= x /\ Q p})`,
  REPEAT GEN_TAC THEN REWRITE_TAC[GSYM SUM_RESTRICT_SET] THEN
  SUBGOAL_THEN
   `{p | p IN {p | prime p /\ &p <= x} /\ Q p} =
    {p | prime p /\ &p <= x /\ Q p}`
  SUBST1_TAC THENL
   [REWRITE_TAC[EXTENSION; IN_ELIM_THM; CONJ_ASSOC]; ALL_TAC] THEN
  SUBGOAL_THEN `FINITE {p | prime p /\ &p <= x /\ Q p}` ASSUME_TAC THENL
   [MATCH_MP_TAC FINITE_SUBSET THEN EXISTS_TAC `{p | prime p /\ &p <= x}` THEN
    REWRITE_TAC[FINITE_PRIMES_LE_REAL] THEN SET_TAC[];
    ASM_SIMP_TAC[SUM_CONST; REAL_MUL_SYM]]);;

let SPLIT_PRIMES_COUNT = prove
 (`?C. !(k:A ring) x.
        number_field k /\ galois_extension (subfield_generated k {},k) I /\
        &2 <= x
        ==> abs(&(extension_degree (subfield_generated k {},k) I) *
                &(CARD {p | prime p /\ &p <= x /\
                            totally_split (integer_ring,ring_of_integers k)
                                          (ring_of_int k)
                                          (ideal_generated integer_ring
                                                           {&p})}) -
                real_integral (real_interval[&2,x]) (\t. inv(log t)))
            <= C * sqrt x *
               log(abs(real_of_int(number_field_discriminant k)) *
                   x pow (extension_degree (subfield_generated k {},k) I))`,
  X_CHOOSE_TAC `C0:real` PRIME_IDEAL_THEOREM THEN
  EXISTS_TAC `abs C0 + &146` THEN REPEAT STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`k:A ring`; `x:real`]) THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`k:A ring`; `x:real`] LPI_NORM_PRIME_COUNT) THEN
  ASM_SIMP_TAC[REAL_ARITH `&2 <= x ==> &1 <= x`] THEN
  MP_TAC(ISPECL [`k:A ring`; `x:real`] LPI_DISCRIMINANT_INDEX_SUM) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o CONJUNCT1) THEN
  REWRITE_TAC[GSYM LPI_SUM_PRIMES_CARD] THEN
  MATCH_MP_TAC(REAL_ARITH
   `(ss <= s1 /\ s1 <= ss + sr) /\ b + c + ld2 <= d
    ==> sr <= ld2
        ==> s1 <= pik /\ pik <= s1 + b
            ==> abs(pik - li) <= c ==> abs(ss - li) <= d`) THEN
  CONJ_TAC THENL
   [SIMP_TAC[GSYM SUM_ADD; FINITE_PRIMES_LE_REAL] THEN CONJ_TAC THEN
    MATCH_MP_TAC SUM_LE THEN
    REWRITE_TAC[FINITE_PRIMES_LE_REAL; IN_ELIM_THM] THEN
    ASM_SIMP_TAC[LPI_GALOIS_NORM_PRIME_CARD];
    ALL_TAC] THEN
  ABBREV_TAC `n = extension_degree (subfield_generated (k:A ring) {},k) I` THEN
  ABBREV_TAC `d = abs(real_of_int(number_field_discriminant (k:A ring)))` THEN
  SUBGOAL_THEN
   `&1 <= sqrt x /\ &0 <= log d /\ log d <= log(d * x pow n) /\
    &n <= &2 * log(d * x pow n)`
  STRIP_ASSUME_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `x:real`] PIT_LOG_DISCRIMINANT) THEN
    ASM_SIMP_TAC[REAL_ARITH `&2 <= x ==> &0 < x`] THEN STRIP_TAC THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC REAL_LE_RSQRT THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    MP_TAC(SPECL [`&2`; `x:real`] LOG_MONO_LE_IMP) THEN
    MP_TAC(ISPECL [`&n:real`; `log x - &1 / &2`] REAL_LE_MUL) THEN
    MP_TAC(ISPECL [`&n:real`; `log x`] REAL_LE_MUL) THEN
    MP_TAC LOG_2_BOUNDS THEN ASM_REWRITE_TAC[REAL_POS] THEN
    ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  REWRITE_TAC[REAL_ARITH
   `(a + &146) * r * l = &144 * r * l + a * r * l + &2 * r * l`] THEN
  MATCH_MP_TAC(REAL_ARITH
   `a <= a' /\ b <= b' /\ c <= c' ==> a + b + c <= a' + b' + c'`) THEN
  REPEAT CONJ_TAC THENL
   [REWRITE_TAC[REAL_ARITH
     `&72 * n * r <= &144 * r * l <=> r * n <= r * &2 * l`] THEN
    MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REAL_ARITH_TAC;
    MATCH_MP_TAC REAL_LE_RMUL THEN CONJ_TAC THENL
     [REAL_ARITH_TAC; ALL_TAC] THEN
    MATCH_MP_TAC REAL_LE_MUL THEN ASM_REAL_ARITH_TAC;
    REWRITE_TAC[REAL_ARITH
     `&2 * a <= &2 * r * l <=> &1 * a <= r * l`] THEN
    MATCH_MP_TAC REAL_LE_MUL2 THEN ASM_REAL_ARITH_TAC]);;

(* ------------------------------------------------------------------------- *)
(* The least prime that splits completely in a field that is Galois over Q.  *)
(* With C, L, y and x as for the least prime ideal: if no prime p <= x       *)
(* splits completely, the number of the prime ideals of norm p is at most    *)
(* v_p(d_k) for every prime p <= x (LPI_GALOIS_NORM_PRIME_CARD), so the sum  *)
(* of LPI_CESARO_NORM_PRIME is at most log d <= L^2                          *)
(* (LPI_DISCRIMINANT_INDEX_SUM), and x/2 <= L^2 + C y L: but                 *)
(* x/2 = (C + 1) y L and y L >= 2 L^2.                                       *)
(* ------------------------------------------------------------------------- *)

let LEAST_SPLIT_PRIME = prove
 (`?C. !(k:A ring).
        number_field k /\ galois_extension (subfield_generated k {},k) I
        ==> ?p. prime p /\
                totally_split (integer_ring,ring_of_integers k)
                              (ring_of_int k)
                              (ideal_generated integer_ring {&p}) /\
                &p <= C * (log(abs(real_of_int(number_field_discriminant k))) +
                           &(extension_degree (subfield_generated k {},k) I))
                          pow 2`,
  X_CHOOSE_TAC `C0:real` LPI_CESARO_NORM_PRIME THEN
  EXISTS_TAC `(&2 * abs C0 + &2) pow 2` THEN
  X_GEN_TAC `k:A ring` THEN STRIP_TAC THEN
  REWRITE_TAC[GSYM REAL_POW_MUL] THEN
  MP_TAC(ISPECL [`k:A ring`; `&1`] PIT_LOG_DISCRIMINANT) THEN
  ASM_REWRITE_TAC[REAL_LT_01] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (ASSUME_TAC o CONJUNCT1)) THEN
  ABBREV_TAC `n = &(extension_degree (subfield_generated (k:A ring) {},k) I)`
  THEN
  ABBREV_TAC
   `l = log(abs(real_of_int(number_field_discriminant (k:A ring))))` THEN
  ABBREV_TAC `L = l + n:real` THEN
  ABBREV_TAC `y = (&2 * abs C0 + &2) * L` THEN
  SUBGOAL_THEN `&1 <= L /\ &2 * L <= y /\ l <= L pow 2`
  STRIP_ASSUME_TAC THENL
   [MATCH_MP_TAC(TAUT `p /\ (p ==> q) ==> p /\ q`) THEN CONJ_TAC THENL
     [ASM_REAL_ARITH_TAC; DISCH_TAC] THEN
    CONJ_TAC THENL
     [EXPAND_TAC "y" THEN
      MP_TAC(ISPECL [`abs(C0:real)`; `L:real`] REAL_LE_MUL) THEN
      ASM_REAL_ARITH_TAC;
      EXPAND_TAC "L" THEN
      MP_TAC(ISPECL [`l:real`; `n - &1`] REAL_LE_MUL) THEN
      MP_TAC(SPEC `n:real` REAL_LE_POW_2) THEN
      MP_TAC(SPEC `l:real` REAL_LE_POW_2) THEN ASM_REAL_ARITH_TAC];
    ALL_TAC] THEN
  MATCH_MP_TAC(TAUT `(~p ==> F) ==> p`) THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`k:A ring`; `y pow 2`]) THEN
  SUBGOAL_THEN `&1 <= y /\ &0 <= y /\ L pow 2 < y * L` STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THENL
     [ASM_REAL_ARITH_TAC; ASM_REAL_ARITH_TAC;
      REWRITE_TAC[REAL_POW_2] THEN MATCH_MP_TAC REAL_LT_RMUL THEN
      ASM_REAL_ARITH_TAC];
    ALL_TAC] THEN
  ASM_SIMP_TAC[REAL_POW_LE_1; POW_2_SQRT] THEN
  SUBGOAL_THEN `y pow 2 / &2 = (abs C0 + &1) * y * L` SUBST1_TAC THENL
   [EXPAND_TAC "y" THEN REAL_ARITH_TAC; ALL_TAC] THEN
  MP_TAC(ISPECL [`C0:real`; `abs(C0:real)`; `y * L:real`] REAL_LE_RMUL) THEN
  ANTS_TAC THENL
   [MP_TAC(SPEC `L:real` REAL_LE_POW_2) THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  MATCH_MP_TAC(REAL_ARITH
   `!b. s <= b /\ b < yl
        ==> c * yl <= a * yl ==> ~((a + &1) * yl <= s + c * yl)`) THEN
  EXISTS_TAC `l:real` THEN
  CONJ_TAC THENL [ALL_TAC; ASM_REAL_ARITH_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `y pow 2`] LPI_DISCRIMINANT_INDEX_SUM) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o CONJUNCT2) THEN
  MATCH_MP_TAC(REAL_ARITH `a <= b ==> b <= c ==> a <= c`) THEN
  MATCH_MP_TAC SUM_LE THEN
  REWRITE_TAC[FINITE_PRIMES_LE_REAL; IN_ELIM_THM] THEN
  X_GEN_TAC `p:num` THEN STRIP_TAC THEN
  MATCH_MP_TAC REAL_LE_RMUL THEN CONJ_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `p:num`] LPI_GALOIS_NORM_PRIME_CARD) THEN
    ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN
     `~totally_split (integer_ring,ring_of_integers (k:A ring))
                     (ring_of_int k) (ideal_generated integer_ring {&p})`
     (fun th -> SIMP_TAC[th; REAL_ADD_LID])
    THEN ASM_MESON_TAC[];
    MATCH_MP_TAC LOG_POS THEN REWRITE_TAC[REAL_OF_NUM_LE] THEN
    FIRST_ASSUM(MP_TAC o MATCH_MP PRIME_GE_2) THEN ARITH_TAC]);;

prioritize_real();;
prioritize_num();;
