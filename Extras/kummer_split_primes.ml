(* ========================================================================= *)
(* The primes that split completely in the Kummer fields                     *)
(* Q(zeta_k, a^(1/k)), counted with the error term of the extended Riemann   *)
(* hypothesis: for every such field in terms of its degree, and with the     *)
(* degree written out and one constant for all squarefree k and all          *)
(* integers a.                                                               *)
(*                                                                           *)
(*   KUMMER_SPLIT_COUNT_FIELD                                                *)
(*     |- ?C. !(K:A ring) z t k a x.                                         *)
(*              number_field K /\ z IN ring_carrier K /\                     *)
(*              ring_order K z = k /\ ~(k = 0) /\ t IN ring_carrier K /\     *)
(*              ring_pow K t k = ring_of_int K a /\ ~(a = &0) /\             *)
(*              subfield_generated K {z,t} = K /\ &2 <= x                    *)
(*              ==> abs(&(CARD {p | prime p /\ &p <= x /\                    *)
(*                                  (p == 1) (mod k) /\                      *)
(*                                  (a pow ((p - 1) DIV k) == &1)            *)
(*                                  (mod &p)}) -                             *)
(*                      real_integral (real_interval[&2,x])                  *)
(*                                    (\u. inv(log u)) /                     *)
(*                      &(extension_degree (subfield_generated K {},K) I))   *)
(*                  <= C * sqrt x * log(abs(real_of_int a) * &k * x)         *)
(*   KUMMER_SPLIT_COUNT                                                      *)
(*     |- ?C. !a h s k x.                                                    *)
(*              (!q. prime q ==> ((?n. a = n pow q) <=> q divides h)) /\     *)
(*              ODD h /\                                                     *)
(*              squarefree(num_of_int(abs s)) /\ (?c. a = s * c pow 2) /\    *)
(*              squarefree k /\ &2 <= x                                      *)
(*              ==> abs(&(CARD {p | prime p /\ &p <= x /\                    *)
(*                                  (p == 1) (mod k) /\                      *)
(*                                  (a pow ((p - 1) DIV k) == &1)            *)
(*                                  (mod &p)}) -                             *)
(*                      &(gcd(h,k) *                                         *)
(*                        (if EVEN k /\ (s == &1) (mod &4) /\ s divides &k   *)
(*                         then 2 else 1)) /                                 *)
(*                      &(k * phi k) *                                       *)
(*                      real_integral (real_interval[&2,x])                  *)
(*                                    (\t. inv(log t)))                      *)
(*                  <= C * sqrt x * log(abs(real_of_int a) * &k * x)         *)
(*   KUMMER_2_SPLIT_COUNT                                                    *)
(*     |- ?C. !k x.                                                          *)
(*              squarefree k /\ &2 <= x                                      *)
(*              ==> abs(&(CARD {p | prime p /\ &p <= x /\                    *)
(*                                  (p == 1) (mod k) /\                      *)
(*                                  (2 EXP ((p - 1) DIV k) == 1) (mod p)}) - *)
(*                      real_integral (real_interval[&2,x])                  *)
(*                                    (\t. inv(log t)) / &(k * phi k))       *)
(*                  <= C * sqrt x * log(&k * x)                              *)
(*   KUMMER_FIELD_EXISTS                                                     *)
(*     |- !a h s k.                                                          *)
(*          (!q. prime q ==> ((?n. a = n pow q) <=> q divides h)) /\         *)
(*          ODD h /\                                                         *)
(*          squarefree(num_of_int(abs s)) /\ (?c. a = s * c pow 2) /\        *)
(*          squarefree k                                                     *)
(*          ==> ?K:complex ring.                                             *)
(*                 number_field K /\                                         *)
(*                 galois_extension (subfield_generated K {},K) I /\         *)
(*                 extension_degree (subfield_generated K {},K) I *          *)
(*                 gcd(h,k) *                                                *)
(*                 (if EVEN k /\ (s == &1) (mod &4) /\ s divides &k          *)
(*                  then 2 else 1) =                                         *)
(*                 k * phi k /\                                              *)
(*                 log(abs(real_of_int(number_field_discriminant K)))        *)
(*                 <= &(extension_degree (subfield_generated K {},K) I) *    *)
(*                    (&2 * log(&k) + log(abs(real_of_int a))) /\            *)
(*                 (!p. prime p /\ ~(&p divides &k * a)                      *)
(*                      ==> (totally_split                                   *)
(*                             (integer_ring,ring_of_integers K)             *)
(*                             (ring_of_int K)                               *)
(*                             (ideal_generated integer_ring {&p}) <=>       *)
(*                           (p == 1) (mod k) /\                             *)
(*                           (a pow ((p - 1) DIV k) == &1) (mod &p)))        *)
(*                                                                           *)
(* In the usual notation. Let k >= 1, let a be an integer that is not 0,     *)
(* and let K be a number field that is generated by a primitive k-th root    *)
(* of unity z and a k-th root t of a, K = Q(zeta_k, a^(1/k)), of degree n    *)
(* over Q. There is a constant C such that for all such K, z, t, k and a     *)
(* and every real x >= 2 the number of the primes p <= x with                *)
(* p == 1 (mod k) and a^((p - 1)/k) == 1 (mod p) differs from Li(x) / n by   *)
(* at most C sqrt(x) log(|a| k x), where Li(x) is the integral of            *)
(* 1 / log t from 2 to x (KUMMER_SPLIT_COUNT_FIELD). For p == 1 (mod k) the  *)
(* second condition says that a is a k-th power modulo p; for a prime p      *)
(* that does not divide a the two conditions together say that k divides     *)
(* the index (p - 1) / ord_p(a) of a modulo p. Apart from the primes that    *)
(* divide k a these are the primes that split completely in K.               *)
(*                                                                           *)
(* For squarefree k the degree is known. Let h be an odd natural number      *)
(* whose prime divisors are exactly the primes q for which a is the q-th     *)
(* power of an integer, and s an integer with |s| squarefree and             *)
(* a = s c^2 for an integer c: the squarefree part of a, with its sign.      *)
(* (Such a is not 0, as 0 is a square and h is odd.) For k >= 1 let          *)
(* e(k) = 2 if k is even, s == 1 (mod 4) and s divides k, and e(k) = 1 if    *)
(* not, and let n(k) = k phi(k) / (gcd(h,k) e(k)), where phi is Euler's      *)
(* function. For squarefree k the degree of Q(zeta_k, a^(1/k)) is n(k)       *)
(* (KUMMER_DEGREE of Extras/kummer_degree.ml), so there is a constant C      *)
(* such that for all such a, h and s, every squarefree k >= 1 and every      *)
(* real x >= 2 the number of the primes p <= x with p == 1 (mod k) and       *)
(* a^((p - 1)/k) == 1 (mod p) differs from Li(x) / n(k) by at most           *)
(* C sqrt(x) log(|a| k x) (KUMMER_SPLIT_COUNT). This is the estimate that    *)
(* C. Hooley's proof of Artin's conjecture on primitive roots takes from     *)
(* the Riemann hypothesis for the Dedekind zeta functions of the fields K    *)
(* ("On Artin's conjecture", Journal fuer die reine und angewandte           *)
(* Mathematik 225 (1967), 209-220). The extended Riemann hypothesis for      *)
(* Dedekind zeta functions is a theorem of this repository; it enters        *)
(* through SPLIT_PRIMES_COUNT of Extras/least_prime_ideal.ml, so the         *)
(* statements have no hypothesis, and KUMMER_SPLIT_COUNT and                 *)
(* KUMMER_2_SPLIT_COUNT name no field. KUMMER_2_SPLIT_COUNT is the case      *)
(* a = 2, h = 1, s = 2 of KUMMER_SPLIT_COUNT, where n(k) = k phi(k).         *)
(* KUMMER_FIELD_EXISTS gives the field for squarefree k. The count in        *)
(* terms of the degree serves for the other k for which the degree is        *)
(* known (Extras/kummer_prime_power.ml has degrees for prime powers k).      *)
(* In the statements:                                                        *)
(*                                                                           *)
(* - a and s are integers: a pow is the power of an integer,                 *)
(*   (x == &1) (mod &p) with an integer x is a congruence of integers, and   *)
(*   &p, &k, &1 and &4 are integers where they stand beside a or s;          *)
(*   num_of_int(abs s) is the natural number |s|, and real_of_int a is the   *)
(*   integer a as a real number. In KUMMER_2_SPLIT_COUNT EXP is the power    *)
(*   of natural numbers and both congruences are of natural numbers.         *)
(* - In KUMMER_SPLIT_COUNT_FIELD K is any number field with such z and t,    *)
(*   as in the theorems of Extras/kummer_fields.ml: number_field K says      *)
(*   that K is a field of characteristic 0 of finite degree over its         *)
(*   prime field subfield_generated K {}, which is Q; ring_order K z = k     *)
(*   that z has the multiplicative order k; ring_of_int K a is the image     *)
(*   of the integer a in K; the last hypothesis on K that z and t            *)
(*   generate K as a field; and extension_degree                             *)
(*   (subfield_generated K {},K) I is the degree n = [K:Q]. C is one         *)
(*   constant for all fields whose elements have the type A.                 *)
(* - squarefree k (Library/pocklington.ml) excludes k = 0. In the counts &   *)
(*   embeds the natural numbers in the real numbers where it does not        *)
(*   stand beside a or s, CARD is the number of elements of a finite set,    *)
(*   DIV the division of natural numbers; real_integral over                 *)
(*   real_interval[&2,x] is the integral from 2 to x and log the natural     *)
(*   logarithm.                                                              *)
(* - The coefficient of Li(x) in KUMMER_SPLIT_COUNT is 1 / n(k).             *)
(* - C is one constant for all a, k and x (and h, s): the base enters the    *)
(*   error term through the factor log(|a| k x) only.                        *)
(* - For k = 1 the set is the set of the primes up to x that do not divide   *)
(*   a, and the statement is the prime number theorem with the error term    *)
(*   sqrt(x) log(|a| x). No prime that divides k a is in the set.            *)
(*                                                                           *)
(* The route.                                                                *)
(* - The count for a field K = Q(z,t) as above, of degree n and              *)
(*   discriminant d (KUMMER_SPLIT_COUNT_FIELD). K is Galois over Q           *)
(*   (KUMMER_GALOIS of Extras/kummer_fields.ml),                             *)
(*   log |d| <= n (2 log k + log |a|) (KUMMER_DISCRIMINANT of                *)
(*   Extras/kummer_discriminant.ml), and a prime p that does not divide      *)
(*   k a splits completely in K if and only if it satisfies the two          *)
(*   congruences (KUMMER_SPLIT of Extras/kummer_fields.ml).                  *)
(*   SPLIT_PRIMES_COUNT for K: the number v of the primes p <= x that        *)
(*   split completely in K has |n v - Li(x)| <= C1 sqrt(x) log(|d| x^n),     *)
(*   and log(|d| x^n) = log |d| + n log x (PIT_LOG_DISCRIMINANT of           *)
(*   Extras/prime_ideal_theorem.ml) <= 2 n log(|a| k x). Divided by n:       *)
(*   |v - Li(x) / n| <= 2 |C1| sqrt(x) log(|a| k x). The primes of the       *)
(*   count do not divide k a (KUMMER_SPLIT_COPRIME of                        *)
(*   Extras/kummer_fields.ml), so they split completely in K, and a prime    *)
(*   that splits completely in K is in the count or divides k a. So the      *)
(*   count differs from v by at most the number of the primes that divide    *)
(*   k |a|, which is at most log(k |a|) / log 2 (OMEGA_LE_LOG of             *)
(*   Sieve/nt.ml) <= 2 sqrt(x) log(|a| k x). So C = 2 |C1| + 2 serves.       *)
(* - A field inside the complex numbers (KUMMER_COMPLEX_FIELD_EXISTS). For   *)
(*   k >= 1 and a not 0, t = exp(log(a) / k) is a complex number with        *)
(*   t^k = a, and the subfield K of the complex numbers generated by         *)
(*   exp(2 pi i / k) and t is a number field with the hypotheses of the      *)
(*   theorems on Kummer fields (KUMMER_COMPLEX_FIELD of                      *)
(*   Extras/kummer_fields.ml).                                               *)
(* - Squarefree k (KUMMER_SPLIT_COUNT, KUMMER_FIELD_EXISTS). a is not 0      *)
(*   (KUMMER_BASE_NONZERO of Extras/kummer_degree.ml), and the degree n of   *)
(*   the field K before has n gcd(h,k) e(k) = k phi(k) (KUMMER_DEGREE of     *)
(*   Extras/kummer_degree.ml). So Li(x) / n is the main term of              *)
(*   KUMMER_SPLIT_COUNT, which is the count for K; and K with the facts      *)
(*   named above is the field of KUMMER_FIELD_EXISTS.                        *)
(* - The case a = 2 (KUMMER_2_SPLIT_COUNT). 2 is not the q-th power of an    *)
(*   integer for a prime q (PRIME_EXP of Library/prime.ml), so h = 1 and     *)
(*   s = 2 are as required; gcd(1,k) = 1, and e(k) = 1 as 2 is not 1 modulo  *)
(*   4; and log(2 k x) <= 2 log(k x).                                        *)
(*                                                                           *)
(* Needs Extras/kummer_fields.ml, Extras/kummer_discriminant.ml and          *)
(* Extras/kummer_degree.ml, for the theorems named above, and                *)
(* Extras/least_prime_ideal.ml with Extras/prime_ideal_theorem.ml. From HOL  *)
(* Light the proofs cite Sieve/nt.ml (OMEGA_LE_LOG, FINITE_PRIME_DIVISORS,   *)
(* LOG_2_LOWER), Sieve/primes.ml (FINITE_PRIMES_LE_REAL),                    *)
(* Library/pocklington.ml (SQUAREFREE_0, PRIME_IMP_SQUAREFREE, PHI_EQ_0),    *)
(* Library/prime.ml (PRIME_2, PRIME_1, PRIME_EXP, GCD_1) and                 *)
(* Multivariate/transcendentals.ml (CEXP_N, CEXP_CLOG, LOG_MUL, LOG_POS,     *)
(* LOG_MONO_LE_IMP).                                                         *)
(* Priority: real.                                                           *)
(* ========================================================================= *)

(* The files on the prime ideal theorem come first: they read the proof of   *)
(* the extended Riemann hypothesis and with it Multivariate/make_complex.ml  *)
(* of HOL Light, which must be read before the files that need parts of it.  *)

type_invention_error := false;;
needs "Extras/prime_ideal_theorem.ml";;
type_invention_error := false;;
needs "Extras/least_prime_ideal.ml";;
type_invention_error := false;;
needs "Extras/kummer_fields.ml";;
type_invention_error := false;;
needs "Extras/kummer_discriminant.ml";;
type_invention_error := false;;
needs "Extras/kummer_degree.ml";;
type_invention_error := false;;
needs "Library/prime.ml";;
needs "Library/pocklington.ml";;
needs "Multivariate/transcendentals.ml";;
needs "Sieve/nt.ml";;
needs "Sieve/primes.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* KUMMER_COMPLEX_FIELD_EXISTS: for k >= 1 and an integer a that is not 0    *)
(* there are a subfield K of the complex numbers and z, t in K with the      *)
(* hypotheses of the theorems on Kummer fields: z of order k, t^k = a and    *)
(* K = Q(z,t). t = exp(log(a) / k) has t^k = exp(log a) = a as a is not 0    *)
(* (CEXP_N, CEXP_CLOG), and KUMMER_COMPLEX_FIELD gives the rest for          *)
(* z = exp(2 pi i / k) and the subfield generated by z and t.                *)
(* ------------------------------------------------------------------------- *)

let KUMMER_COMPLEX_FIELD_EXISTS = prove
 (`!k a. ~(k = 0) /\ ~(a = &0)
         ==> ?(K:complex ring) z t.
                number_field K /\ z IN ring_carrier K /\
                ring_order K z = k /\ t IN ring_carrier K /\
                ring_pow K t k = ring_of_int K a /\
                subfield_generated K {z,t} = K`,
  REPEAT STRIP_TAC THEN
  ABBREV_TAC `t = cexp(clog(Cx(real_of_int a)) / Cx(&k))` THEN
  SUBGOAL_THEN `t pow k = Cx(real_of_int a)` ASSUME_TAC THENL
   [EXPAND_TAC "t" THEN REWRITE_TAC[GSYM CEXP_N] THEN
    ASM_SIMP_TAC[CX_INJ; REAL_OF_NUM_EQ; COMPLEX_FIELD
     `~(k = Cx(&0)) ==> k * l / k = l`] THEN
    MATCH_MP_TAC CEXP_CLOG THEN
    ASM_REWRITE_TAC[CX_INJ; GSYM int_of_num_th; GSYM int_eq];
    ALL_TAC] THEN
  MAP_EVERY EXISTS_TAC
   [`subfield_generated complex_ring
       {cexp(Cx(&2) * Cx pi * ii / Cx(&k)), t}`;
    `cexp(Cx(&2) * Cx pi * ii / Cx(&k))`; `t:complex`] THEN
  MATCH_MP_TAC KUMMER_COMPLEX_FIELD THEN ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* KUMMER_FIELD_EXISTS: the facts on the Kummer fields together, with no z   *)
(* and t in the statement. For a, h and s as in the head of this file and    *)
(* squarefree k, hence k not 0, there is a number field K that is Galois     *)
(* over Q, whose degree n has n gcd(h,k) e(k) = k phi(k), whose              *)
(* discriminant d has log |d| <= n (2 log k + log |a|), and in which a       *)
(* prime p that does not divide k a splits completely if and only if         *)
(* p == 1 (mod k) and a^((p - 1)/k) == 1 (mod p): the field of               *)
(* KUMMER_COMPLEX_FIELD_EXISTS, as a is not 0 (KUMMER_BASE_NONZERO), by      *)
(* KUMMER_GALOIS, KUMMER_DEGREE, KUMMER_DISCRIMINANT and KUMMER_SPLIT.       *)
(* ------------------------------------------------------------------------- *)

let KUMMER_FIELD_EXISTS = prove
 (`!a h s k.
         (!q. prime q ==> ((?n. a = n pow q) <=> q divides h)) /\ ODD h /\
         squarefree(num_of_int(abs s)) /\ (?c. a = s * c pow 2) /\
         squarefree k
         ==> ?K:complex ring.
                number_field K /\
                galois_extension (subfield_generated K {},K) I /\
                extension_degree (subfield_generated K {},K) I * gcd(h,k) *
                (if EVEN k /\ (s == &1) (mod &4) /\ s divides &k
                 then 2 else 1) =
                k * phi k /\
                log(abs(real_of_int(number_field_discriminant K)))
                <= &(extension_degree (subfield_generated K {},K) I) *
                   (&2 * log(&k) + log(abs(real_of_int a))) /\
                (!p. prime p /\ ~(&p divides &k * a)
                     ==> (totally_split (integer_ring,ring_of_integers K)
                                        (ring_of_int K)
                                        (ideal_generated integer_ring {&p}) <=>
                          (p == 1) (mod k) /\
                          (a pow ((p - 1) DIV k) == &1) (mod &p)))`,
  REPEAT GEN_TAC THEN DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  SUBGOAL_THEN `~(k = 0) /\ ~(a:int = &0)` STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[SQUAREFREE_0; KUMMER_BASE_NONZERO]; ALL_TAC] THEN
  MP_TAC(SPECL [`k:num`; `a:int`] KUMMER_COMPLEX_FIELD_EXISTS) THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC MONO_EXISTS THEN
  X_GEN_TAC `K:complex ring` THEN
  DISCH_THEN(X_CHOOSE_THEN `z:complex` (X_CHOOSE_THEN `t:complex`
    STRIP_ASSUME_TAC)) THEN
  MP_TAC(ISPECL [`K:complex ring`; `z:complex`; `t:complex`; `k:num`;
                 `a:int`] KUMMER_DISCRIMINANT) THEN
  MP_TAC(ISPECL [`K:complex ring`; `z:complex`; `t:complex`; `k:num`;
                 `a:int`; `h:num`; `s:int`] KUMMER_DEGREE) THEN
  MP_TAC(ISPECL [`K:complex ring`; `z:complex`; `t:complex`; `k:num`;
                 `a:int`] KUMMER_GALOIS) THEN
  ASM_REWRITE_TAC[] THEN REPEAT DISCH_TAC THEN ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `p:num` THEN STRIP_TAC THEN
  MATCH_MP_TAC KUMMER_SPLIT THEN
  MAP_EVERY EXISTS_TAC [`z:complex`; `t:complex`] THEN ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* KUMMER_SPLIT_COUNT_FIELD: the count for any Kummer field K = Q(z,t), z    *)
(* of order k >= 1 and t^k = a with a not 0, with its degree n; with C1 a    *)
(* constant of SPLIT_PRIMES_COUNT, C = 2 |C1| + 2 serves. Let m = |a|, a     *)
(* natural number that is not 0, d the discriminant of K, v the set of the   *)
(* primes p <= x that split completely in K, u the set of the statement      *)
(* and w the set of the primes that divide k m.                              *)
(* - K is Galois over Q (KUMMER_GALOIS), log |d| <= n (2 log k + log m)      *)
(*   (KUMMER_DISCRIMINANT), and a prime that does not divide k m is in v     *)
(*   if and only if it is in u (KUMMER_SPLIT).                               *)
(* - u is a subset of v, and v of the union of u and w                       *)
(*   (KUMMER_SPLIT_COPRIME). So |u| <= |v| <= |u| + |w|, and                 *)
(*   |w| <= log(k m) / log 2 (OMEGA_LE_LOG).                                 *)
(* - | n |v| - Li(x) | <= C1 sqrt(x) log(|d| x^n) (SPLIT_PRIMES_COUNT), and  *)
(*   0 <= log(|d| x^n) = log |d| + n log x (PIT_LOG_DISCRIMINANT)            *)
(*   <= n (2 log k + log m + log x) <= 2 n log(m k x). So                    *)
(*   | |v| - Li(x) / n | <= 2 |C1| sqrt(x) log(m k x).                       *)
(* - log(k m) / log 2 <= 2 (log k + log m) <= 2 sqrt(x) log(m k x), as       *)
(*   log 2 >= 1/2 (LOG_2_LOWER) and sqrt(x) >= 1.                            *)
(* ------------------------------------------------------------------------- *)

let KUMMER_SPLIT_COUNT_FIELD = prove
 (`?C. !(K:A ring) z t k a x.
         number_field K /\ z IN ring_carrier K /\ ring_order K z = k /\
         ~(k = 0) /\ t IN ring_carrier K /\
         ring_pow K t k = ring_of_int K a /\ ~(a = &0) /\
         subfield_generated K {z,t} = K /\ &2 <= x
         ==> abs(&(CARD {p | prime p /\ &p <= x /\ (p == 1) (mod k) /\
                             (a pow ((p - 1) DIV k) == &1) (mod &p)}) -
                 real_integral (real_interval[&2,x]) (\u. inv(log u)) /
                 &(extension_degree (subfield_generated K {},K) I))
             <= C * sqrt x * log(abs(real_of_int a) * &k * x)`,
  X_CHOOSE_TAC `C1:real` SPLIT_PRIMES_COUNT THEN
  EXISTS_TAC `&2 * abs C1 + &2` THEN
  MAP_EVERY X_GEN_TAC
   [`K:A ring`; `z:A`; `t:A`; `k:num`; `a:int`; `x:real`] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN
   `?m. ~(m = 0) /\ abs(real_of_int a) = &m /\
        !p. (&p:int) divides &k * a <=> p divides k * m`
  (X_CHOOSE_THEN `m:num` STRIP_ASSUME_TAC) THENL
   [EXISTS_TAC `num_of_int(abs a)` THEN
    REWRITE_TAC[GSYM INT_OF_NUM_EQ; num_divides; GSYM INT_OF_NUM_MUL;
                GSYM int_abs_th; GSYM int_of_num_th] THEN
    SIMP_TAC[INT_OF_NUM_OF_INT; INT_ABS_POS] THEN
    ASM_REWRITE_TAC[INT_ABS_ZERO] THEN GEN_TAC THEN
    DISJ_CASES_TAC(INT_ARITH `abs(a:int) = a \/ abs a = --a`) THEN
    ASM_REWRITE_TAC[] THEN CONV_TAC INTEGER_RULE;
    ALL_TAC] THEN
  MP_TAC(ISPECL [`K:A ring`; `z:A`; `t:A`; `k:num`; `a:int`]
    KUMMER_DISCRIMINANT) THEN
  MP_TAC(ISPECL [`K:A ring`; `z:A`; `t:A`; `k:num`; `a:int`]
    KUMMER_GALOIS) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  SUBGOAL_THEN
   `!p. prime p /\ ~(p divides k * m)
        ==> (totally_split (integer_ring,ring_of_integers (K:A ring))
                           (ring_of_int K)
                           (ideal_generated integer_ring {&p}) <=>
             (p == 1) (mod k) /\
             ((a:int) pow ((p - 1) DIV k) == &1) (mod &p))`
  ASSUME_TAC THENL
   [X_GEN_TAC `p:num` THEN STRIP_TAC THEN MATCH_MP_TAC KUMMER_SPLIT THEN
    MAP_EVERY EXISTS_TAC [`z:A`; `t:A`] THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`K:A ring`; `x:real`]) THEN
  MP_TAC(ISPECL [`K:A ring`; `x:real`] PIT_LOG_DISCRIMINANT) THEN
  ASM_REWRITE_TAC[] THEN
  ANTS_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC)) THEN
  ABBREV_TAC
   `v = {p | prime p /\ &p <= x /\
             totally_split (integer_ring,ring_of_integers (K:A ring))
                           (ring_of_int K)
                           (ideal_generated integer_ring {&p})}` THEN
  ABBREV_TAC
   `u = {p | prime p /\ &p <= x /\ (p == 1) (mod k) /\
             ((a:int) pow ((p - 1) DIV k) == &1) (mod &p)}` THEN
  ABBREV_TAC `w = {p | prime p /\ p divides k * m}` THEN
  SUBGOAL_THEN
   `&(CARD(u:num->bool)) <= &(CARD(v:num->bool)) /\
    &(CARD(v:num->bool)) <= &(CARD(u:num->bool)) + log(&(k * m)) / log(&2)`
  STRIP_ASSUME_TAC THENL
   [SUBGOAL_THEN
     `FINITE(v:num->bool) /\ FINITE(u:num->bool) /\ FINITE(w:num->bool)`
    STRIP_ASSUME_TAC THENL
     [MAP_EVERY EXPAND_TAC ["v"; "u"; "w"] THEN REPEAT CONJ_TAC THENL
       [MATCH_MP_TAC FINITE_SUBSET THEN
        EXISTS_TAC `{p | prime p /\ &p <= x}` THEN
        REWRITE_TAC[FINITE_PRIMES_LE_REAL] THEN SET_TAC[];
        MATCH_MP_TAC FINITE_SUBSET THEN
        EXISTS_TAC `{p | prime p /\ &p <= x}` THEN
        REWRITE_TAC[FINITE_PRIMES_LE_REAL] THEN SET_TAC[];
        MATCH_MP_TAC FINITE_PRIME_DIVISORS THEN
        ASM_REWRITE_TAC[MULT_EQ_0]];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `(u:num->bool) SUBSET v /\ v SUBSET u UNION w`
    STRIP_ASSUME_TAC THENL
     [MAP_EVERY EXPAND_TAC ["v"; "u"; "w"] THEN
      REWRITE_TAC[SUBSET; IN_UNION; IN_ELIM_THM] THEN
      ASM_MESON_TAC[KUMMER_SPLIT_COPRIME];
      ALL_TAC] THEN
    MP_TAC(SPEC `k * m:num` OMEGA_LE_LOG) THEN
    ASM_REWRITE_TAC[ARITH_RULE `1 <= n <=> ~(n = 0)`; MULT_EQ_0] THEN
    MP_TAC(ISPECL [`u:num->bool`; `w:num->bool`] CARD_UNION_LE) THEN
    MP_TAC(ISPECL [`v:num->bool`; `(u:num->bool) UNION w`] CARD_SUBSET) THEN
    MP_TAC(ISPECL [`u:num->bool`; `v:num->bool`] CARD_SUBSET) THEN
    ASM_REWRITE_TAC[FINITE_UNION; GSYM REAL_OF_NUM_LE;
                    GSYM REAL_OF_NUM_ADD] THEN
    REAL_ARITH_TAC;
    ALL_TAC] THEN
  ABBREV_TAC `L = real_integral (real_interval[&2,x]) (\u. inv(log u))` THEN
  ABBREV_TAC
   `ld = log(abs(real_of_int(number_field_discriminant (K:A ring))))` THEN
  SUBGOAL_THEN
   `&0 < &k /\ &0 <= log(&k) /\ &0 < &m /\ &0 <= log(&m) /\
    log(&2) <= log x /\ &1 <= sqrt x`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[REAL_OF_NUM_LT; LT_NZ; LOG_POS; REAL_OF_NUM_LE; LE_1;
                 LOG_MONO_LE_IMP; REAL_ARITH `&0 < &2`] THEN
    MATCH_MP_TAC REAL_LE_RSQRT THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `log(&m * &k * x) = log(&m) + log(&k) + log x /\
                log(&(k * m)) = log(&k) + log(&m)`
  (CONJUNCTS_THEN SUBST_ALL_TAC) THENL
   [REWRITE_TAC[GSYM REAL_OF_NUM_MUL] THEN
    ASM_SIMP_TAC[LOG_MUL; REAL_LT_MUL; REAL_ARITH `&2 <= x ==> &0 < x`];
    ALL_TAC] THEN
  MP_TAC LOG_2_LOWER THEN
  ABBREV_TAC `lk = log(&k)` THEN ABBREV_TAC `lm = log(&m)` THEN
  ABBREV_TAC `lx = log x` THEN
  ABBREV_TAC `l2 = log(&2)` THEN ABBREV_TAC `sx = sqrt x` THEN
  ABBREV_TAC
   `N = &(extension_degree (subfield_generated (K:A ring) {},K) I)` THEN
  ABBREV_TAC `cs = &(CARD(v:num->bool))` THEN
  ABBREV_TAC `cu = &(CARD(u:num->bool))` THEN
  REPEAT DISCH_TAC THEN
  SUBGOAL_THEN `C1 <= abs C1 /\ &0 <= abs C1` MP_TAC THENL
   [REAL_ARITH_TAC; ALL_TAC] THEN
  ABBREV_TAC `c = abs C1` THEN STRIP_TAC THEN
  SUBGOAL_THEN `abs(cs - L / N) <= (&2 * c) * sx * (lm + lk + lx)`
  ASSUME_TAC THENL
   [SUBGOAL_THEN `cs - L / N = (N * cs - L) / N` SUBST1_TAC THENL
     [UNDISCH_TAC `&1 <= N` THEN CONV_TAC REAL_FIELD; ALL_TAC] THEN
    ASM_SIMP_TAC[REAL_ABS_DIV; REAL_LE_LDIV_EQ;
                 REAL_ARITH `&1 <= N ==> &0 < abs N`] THEN
    FIRST_X_ASSUM(MATCH_MP_TAC o MATCH_MP (REAL_ARITH
     `abs y <= b ==> b <= d ==> abs y <= d`)) THEN
    ASM_SIMP_TAC[REAL_ARITH `&1 <= N ==> abs N = N`] THEN
    MATCH_MP_TAC REAL_LE_TRANS THEN
    EXISTS_TAC `c * sx * (N * &2 * (lm + lk + lx))` THEN
    CONJ_TAC THENL [ALL_TAC; REAL_ARITH_TAC] THEN
    MATCH_MP_TAC REAL_LE_TRANS THEN
    EXISTS_TAC `c * sx * (ld + N * lx)` THEN CONJ_TAC THENL
     [REWRITE_TAC[REAL_MUL_ASSOC] THEN MATCH_MP_TAC REAL_LE_RMUL THEN
      CONJ_TAC THENL
       [MATCH_MP_TAC REAL_LE_RMUL THEN ASM_REAL_ARITH_TAC;
        MATCH_MP_TAC REAL_LE_ADD THEN ASM_REWRITE_TAC[] THEN
        MATCH_MP_TAC REAL_LE_MUL THEN ASM_REAL_ARITH_TAC];
      MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC REAL_LE_LMUL THEN
      CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
      MATCH_MP_TAC REAL_LE_TRANS THEN
      EXISTS_TAC `N * (&2 * lk + lm) + N * lx` THEN
      CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
      REWRITE_TAC[GSYM REAL_ADD_LDISTRIB] THEN
      MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REAL_ARITH_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN `(lk + lm) / l2 <= &2 * sx * (lm + lk + lx)` ASSUME_TAC THENL
   [ASM_SIMP_TAC[REAL_LE_LDIV_EQ; REAL_ARITH
     `&6931 / &10000 <= l2 ==> &0 < l2`] THEN
    MATCH_MP_TAC REAL_LE_TRANS THEN
    EXISTS_TAC `(&2 * &1 * (lk + lm)) * &1 / &2` THEN
    CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    MATCH_MP_TAC REAL_LE_MUL2 THEN REPEAT CONJ_TAC THENL
     [ASM_REAL_ARITH_TAC;
      MATCH_MP_TAC REAL_LE_LMUL THEN
      CONJ_TAC THENL [REAL_ARITH_TAC; ALL_TAC] THEN
      MATCH_MP_TAC REAL_LE_MUL2 THEN ASM_REAL_ARITH_TAC;
      REAL_ARITH_TAC;
      ASM_REAL_ARITH_TAC];
    ALL_TAC] THEN
  REWRITE_TAC[REAL_ARITH
   `(&2 * c + &2) * sx * (lm + lk + lx) =
    (&2 * c) * sx * (lm + lk + lx) + &2 * sx * (lm + lk + lx)`] THEN
  ASM_REAL_ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* KUMMER_SPLIT_COUNT: the case of KUMMER_SPLIT_COUNT_FIELD for squarefree   *)
(* k and a, h, s as in the head of this file, with the same constant. k      *)
(* and a are not 0 (SQUAREFREE_0, KUMMER_BASE_NONZERO); for the field of     *)
(* KUMMER_COMPLEX_FIELD_EXISTS the degree n has n gcd(h,k) e(k) = k phi(k)   *)
(* (KUMMER_DEGREE), and k phi(k) is not 0 (PHI_EQ_0), so the main term       *)
(* Li(x) / n is the main term of the statement.                              *)
(* ------------------------------------------------------------------------- *)

let KUMMER_SPLIT_COUNT = prove
 (`?C. !a h s k x.
         (!q. prime q ==> ((?n. a = n pow q) <=> q divides h)) /\ ODD h /\
         squarefree(num_of_int(abs s)) /\ (?c. a = s * c pow 2) /\
         squarefree k /\ &2 <= x
         ==> abs(&(CARD {p | prime p /\ &p <= x /\ (p == 1) (mod k) /\
                             (a pow ((p - 1) DIV k) == &1) (mod &p)}) -
                 &(gcd(h,k) *
                   (if EVEN k /\ (s == &1) (mod &4) /\ s divides &k
                    then 2 else 1)) /
                 &(k * phi k) *
                 real_integral (real_interval[&2,x]) (\t. inv(log t)))
             <= C * sqrt x * log(abs(real_of_int a) * &k * x)`,
  X_CHOOSE_TAC `C:real`
   (INST_TYPE [`:complex`,`:A`] KUMMER_SPLIT_COUNT_FIELD) THEN
  EXISTS_TAC `C:real` THEN
  MAP_EVERY X_GEN_TAC [`a:int`; `h:num`; `s:int`; `k:num`; `x:real`] THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  SUBGOAL_THEN `~(k = 0) /\ ~(a:int = &0)` STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[SQUAREFREE_0; KUMMER_BASE_NONZERO]; ALL_TAC] THEN
  MP_TAC(SPECL [`k:num`; `a:int`] KUMMER_COMPLEX_FIELD_EXISTS) THEN
  ASM_REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC [`K:complex ring`; `z:complex`; `t:complex`] THEN
  STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPECL
   [`K:complex ring`; `z:complex`; `t:complex`; `k:num`; `a:int`;
    `x:real`]) THEN
  MP_TAC(ISPECL [`K:complex ring`; `z:complex`; `t:complex`; `k:num`;
                 `a:int`; `h:num`; `s:int`] KUMMER_DEGREE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MATCH_MP_TAC EQ_IMP THEN AP_THM_TAC THEN AP_TERM_TAC THEN AP_TERM_TAC THEN
  AP_TERM_TAC THEN CONV_TAC SYM_CONV THEN
  MATCH_MP_TAC(REAL_FIELD
   `~(d = &0) /\ n * e = d ==> e / d * l = l / n`) THEN
  ASM_REWRITE_TAC[REAL_OF_NUM_MUL; REAL_OF_NUM_EQ; MULT_EQ_0; PHI_EQ_0]);;

(* ------------------------------------------------------------------------- *)
(* KUMMER_2_SPLIT_COUNT: the case a = 2, h = 1, s = 2 of KUMMER_SPLIT_COUNT; *)
(* with C a constant of that theorem, 2 |C| serves.                          *)
(* - 2 is not the q-th power of an integer n for a prime q: then             *)
(*   2 = |n|^q, and a power j^q of a natural number is a prime number only   *)
(*   if q = 1 (PRIME_EXP). 2 is squarefree, and 2 = 2 * 1^2.                 *)
(* - gcd(1,k) = 1, and 2 is not 1 modulo 4, so the main term is              *)
(*   Li(x) / (k phi(k)). The power and the congruence of integers in the set *)
(*   are those of natural numbers (INT_OF_NUM_POW, num_congruent).           *)
(* - 0 <= log(2 k x) = log 2 + log(k x) <= 2 log(k x), as k >= 1 and         *)
(*   x >= 2.                                                                 *)
(* ------------------------------------------------------------------------- *)

let KUMMER_2_SPLIT_COUNT = prove
 (`?C. !k x. squarefree k /\ &2 <= x
              ==> abs(&(CARD {p | prime p /\ &p <= x /\ (p == 1) (mod k) /\
                                  (2 EXP ((p - 1) DIV k) == 1) (mod p)}) -
                      real_integral (real_interval[&2,x]) (\t. inv(log t)) /
                      &(k * phi k))
                  <= C * sqrt x * log(&k * x)`,
  X_CHOOSE_TAC `C:real` KUMMER_SPLIT_COUNT THEN
  EXISTS_TAC `&2 * abs C` THEN
  MAP_EVERY X_GEN_TAC [`k:num`; `x:real`] THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o
    SPECL [`&2:int`; `1`; `&2:int`; `k:num`; `x:real`]) THEN
  SUBGOAL_THEN `~((&2:int == &1) (mod &4))` ASSUME_TAC THENL
   [REWRITE_TAC[GSYM num_congruent; CONG] THEN CONV_TAC NUM_REDUCE_CONV;
    ALL_TAC] THEN
  ASM_REWRITE_TAC[GCD_1; MULT_CLAUSES; DIVIDES_ONE; INT_ABS_NUM;
                  NUM_OF_INT_OF_NUM; int_of_num_th; REAL_ABS_NUM] THEN
  REWRITE_TAC[INT_OF_NUM_POW; GSYM num_congruent] THEN
  ANTS_TAC THENL
   [SIMP_TAC[PRIME_IMP_SQUAREFREE; PRIME_2; ARITH] THEN CONJ_TAC THENL
     [X_GEN_TAC `q:num` THEN DISCH_TAC THEN
      MATCH_MP_TAC(TAUT `~p /\ ~q ==> (p <=> q)`) THEN
      CONJ_TAC THENL [ALL_TAC; ASM_MESON_TAC[PRIME_1]] THEN
      DISCH_THEN(X_CHOOSE_THEN `n:int` (MP_TAC o AP_TERM `abs:int->int`)) THEN
      REWRITE_TAC[INT_ABS_POW; INT_ABS_NUM] THEN
      SUBGOAL_THEN `?m. abs(n:int) = &m` (CHOOSE_THEN SUBST1_TAC) THENL
       [REWRITE_TAC[INT_OF_NUM_EXISTS; INT_ABS_POS]; ALL_TAC] THEN
      REWRITE_TAC[INT_OF_NUM_POW; INT_OF_NUM_EQ] THEN
      ASM_MESON_TAC[PRIME_EXP; PRIME_2; PRIME_1];
      EXISTS_TAC `&1:int` THEN CONV_TAC INT_REDUCE_CONV];
    REWRITE_TAC[REAL_ARITH `&1 / d * l = l / d`]] THEN
  MATCH_MP_TAC(REAL_ARITH `b <= c ==> a <= b ==> a <= c`) THEN
  SUBGOAL_THEN `&1 <= &k` ASSUME_TAC THENL
   [REWRITE_TAC[REAL_OF_NUM_LE; ARITH_RULE `1 <= k <=> ~(k = 0)`] THEN
    ASM_MESON_TAC[SQUAREFREE_0];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `&0 <= log(&2 * &k * x) /\ log(&2 * &k * x) <= &2 * log(&k * x)`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[LOG_MUL; LOG_POS; LOG_MONO_LE_IMP; REAL_LT_MUL]; ALL_TAC] THEN
  SUBGOAL_THEN `&0 <= sqrt x` ASSUME_TAC THENL
   [MATCH_MP_TAC SQRT_POS_LE THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  TRANS_TAC REAL_LE_TRANS `abs C * sqrt x * log(&2 * &k * x)` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC REAL_LE_RMUL THEN ASM_SIMP_TAC[REAL_LE_MUL] THEN
    REAL_ARITH_TAC;
    REWRITE_TAC[REAL_ARITH `(&2 * c) * s * l = c * s * &2 * l`] THEN
    MATCH_MP_TAC REAL_LE_LMUL THEN REWRITE_TAC[REAL_ABS_POS] THEN
    MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REWRITE_TAC[]]);;

prioritize_real();;
prioritize_num();;
