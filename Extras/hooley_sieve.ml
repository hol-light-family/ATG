(* ========================================================================= *)
(* Hooley's sieve for Artin's conjecture on primitive roots, for the number  *)
(* 2: the part that needs neither a number field nor a zeta function.        *)
(*                                                                           *)
(*   ARTIN_PRIMITIVE_INDEX                                                   *)
(*     |- !p. prime p                                                        *)
(*            ==> (order p 2 = p - 1 <=>                                     *)
(*                 ~(p = 2) /\ (p - 1) DIV order p 2 = 1)                    *)
(*   ARTIN_INDEX                                                             *)
(*     |- !p k. prime p /\ ~(k = 0)                                          *)
(*              ==> ((p == 1) (mod k) /\                                     *)
(*                   (2 EXP ((p - 1) DIV k) == 1) (mod p) <=>                *)
(*                   ~(p = 2) /\ k divides (p - 1) DIV order p 2)            *)
(*   ARTIN_SIEVE_IDENTITY                                                    *)
(*     |- !m x. &(CARD {p | prime p /\ &p <= x /\ ~(p = 2) /\                *)
(*                          !q. prime q /\ q <= m                            *)
(*                              ==> ~(q divides (p - 1) DIV order p 2)}) =   *)
(*              sum {k | k divides primorial m}                              *)
(*                  (\k. mobius k *                                          *)
(*                       &(CARD {p | prime p /\ &p <= x /\                   *)
(*                                   (p == 1) (mod k) /\                     *)
(*                                   (2 EXP ((p - 1) DIV k) == 1) (mod p)})) *)
(*   ARTIN_EULER_PRODUCT_FINITE                                              *)
(*     |- !m. sum {k | k divides primorial m}                                *)
(*                (\k. mobius k / (&k * &(phi k))) =                         *)
(*            product {q | prime q /\ q <= m}                                *)
(*                    (\q. &1 - inv(&q * (&q - &1)))                         *)
(*   ARTIN_CONSTANT                                                          *)
(*     |- ?A. &0 < A /\                                                      *)
(*            ((\N. product {q | prime q /\ q <= N}                          *)
(*                          (\q. &1 - inv(&q * (&q - &1)))) ---> A)          *)
(*            sequentially /\                                                *)
(*            !m. 1 <= m                                                     *)
(*                ==> A <= product {q | prime q /\ q <= m}                   *)
(*                                 (\q. &1 - inv(&q * (&q - &1))) /\         *)
(*                    product {q | prime q /\ q <= m}                        *)
(*                            (\q. &1 - inv(&q * (&q - &1)))                 *)
(*                    <= A + inv(&m)                                         *)
(*   ARTIN_LI_LE                                                             *)
(*     |- !x. &2 <= x                                                        *)
(*            ==> &0 <= real_integral (real_interval[&2,x])                  *)
(*                                    (\t. inv(log t)) /\                    *)
(*                real_integral (real_interval[&2,x]) (\t. inv(log t))       *)
(*                <= &4 * x / log x                                          *)
(*   ARTIN_RANGE_3                                                           *)
(*     |- ?C X. !x. X <= x                                                   *)
(*                  ==> &(CARD {p | prime p /\ &p <= x /\                    *)
(*                                  ?q. prime q /\                           *)
(*                                      sqrt x / log x pow 3 < &q /\         *)
(*                                      &q <= sqrt x * log x /\              *)
(*                                      (p == 1) (mod q)})                   *)
(*                      <= C * x * log(log x) / log x pow 2                  *)
(*   ARTIN_RANGE_4                                                           *)
(*     |- !x. &2 <= x                                                        *)
(*            ==> &(CARD {p | prime p /\ &p <= x /\ ~(p = 2) /\              *)
(*                            ?q. prime q /\ sqrt x * log x < &q /\          *)
(*                                q divides (p - 1) DIV order p 2})          *)
(*                <= x / log x pow 2                                         *)
(*   CARD_EXISTS_LE_SUM                                                      *)
(*     |- !R s t. FINITE s /\ FINITE t                                       *)
(*                ==> &(CARD {p | p IN s /\ ?q. q IN t /\ R q p})            *)
(*                    <= sum t (\q. &(CARD {p | p IN s /\ R q p}))           *)
(*                                                                           *)
(* In the usual notation. For a prime p let i(p) = (p - 1) / ord(p) be the   *)
(* index of 2 modulo p, where ord(p) is the order of 2 in the multiplicative *)
(* group modulo p. Then 2 is a primitive root modulo p iff p is odd and      *)
(* i(p) = 1, and for k >= 1                                                  *)
(*   p == 1 (mod k) and 2^((p - 1)/k) == 1 (mod p)  iff  p is odd, k | i(p). *)
(* For a real x and a natural number m, the number of the odd primes p <= x  *)
(* whose index has no prime factor q <= m is the sum, over the divisors k of *)
(* the product of the primes up to m, of mu(k) times the number of the       *)
(* primes p <= x that satisfy the two congruences for k; and the sum of      *)
(* mu(k) / (k phi(k)) over the same k is the product of the numbers          *)
(* 1 - 1/(q (q - 1)) over the primes q <= m. These products decrease to a    *)
(* limit A > 0, Artin's constant 0.3739558..., and exceed it by at most 1/m. *)
(* Li(x), the integral of 1 / log(t) from 2 to x, is at most 4 x / log(x).   *)
(* For all large x at most C x log(log x) / log(x)^2 primes p <= x are       *)
(* congruent to 1 modulo some prime q with                                   *)
(* sqrt(x) / log(x)^3 < q <= sqrt(x) log(x); and for x >= 2 at most          *)
(* x / log(x)^2 odd primes p <= x have an index that is divisible by some    *)
(* prime q > sqrt(x) log(x).                                                 *)
(*                                                                           *)
(* E. Artin conjectured in 1927 that 2 is a primitive root modulo infinitely *)
(* many primes, and that the number of these primes up to x is asymptotic to *)
(* A x / log(x). C. Hooley proved it in 1967, with the error term            *)
(* O(x log(log x) / log(x)^2), from the Riemann hypothesis for the Dedekind  *)
(* zeta functions of the fields Q(zeta_k, 2^(1/k)) ("On Artin's conjecture", *)
(* Journal fuer die reine und angewandte Mathematik 225, 209-220; also in    *)
(* his tract Applications of sieve methods to the theory of numbers,         *)
(* Cambridge University Press 1976). The primes p that satisfy the           *)
(* two congruences for k are, but for the divisors of 2 k, the primes that   *)
(* split completely in that field, and the hypothesis counts them with an    *)
(* error of the size sqrt(x) log(k x). Hooley sorts the primes q that may    *)
(* divide the index of 2 modulo p <= x by their size:                        *)
(* - q <= log(x) / 6. Inclusion and exclusion over the numbers k composed of *)
(*   these q (ARTIN_SIEVE_IDENTITY); the main terms Li(x) mu(k) / (k phi(k)) *)
(*   of the counts add up to Li(x) times the finite product                  *)
(*   (ARTIN_EULER_PRODUCT_FINITE), which is near A (ARTIN_CONSTANT).         *)
(* - log(x) / 6 < q <= sqrt(x) / log(x)^3. The counts for k = q, added up    *)
(*   (CARD_EXISTS_LE_SUM, ARTIN_LI_LE).                                      *)
(* - sqrt(x) / log(x)^3 < q <= sqrt(x) log(x). Only p == 1 (mod q) is used:  *)
(*   the Brun-Titchmarsh theorem for each q, and the theorem of Mertens for  *)
(*   the sum of the 1/q (ARTIN_RANGE_3). The factor log(log x) of the error  *)
(*   term comes from this range.                                             *)
(* - q > sqrt(x) log(x). The order j of 2 modulo p is then at most           *)
(*   sqrt(x) / log(x), and p divides 2^j - 1 (ARTIN_RANGE_4).                *)
(* (Hooley divides at sqrt(x) / log(x)^2 where sqrt(x) / log(x)^3 stands     *)
(* here; with the cube the second range needs no estimate of Chebyshev's     *)
(* kind for the number of the primes q.) The first two ranges need the count *)
(* of the primes that split completely in a number field; they, and the      *)
(* theorem, are in Extras/artin_primitive_roots.ml. This file has what       *)
(* stands on the library of HOL Light alone. In the statements:              *)
(*                                                                           *)
(* - x is a real number and & embeds the natural numbers in the reals; p, q, *)
(*   k, m, N are natural numbers. (p == 1) (mod k) is the congruence of      *)
(*   natural numbers and DIV their division. order p 2                       *)
(*   (Library/pocklington.ml) is the least d >= 1 with 2^d == 1 (mod p) for  *)
(*   an odd p, and order 2 2 = 0; so order p 2 = p - 1 says that 2 is a      *)
(*   primitive root modulo p, and it is false for p = 2.                     *)
(* - primorial m (Sieve/bernoulli_primorial.ml) is the product of the primes *)
(*   up to m; its divisors are the squarefree numbers whose prime factors    *)
(*   are all at most m. mobius is the Moebius function with real values      *)
(*   (Library/multiplicative.ml) and phi is Euler's function.                *)
(* - (s ---> A) sequentially is the convergence of a real sequence           *)
(*   (Multivariate/realanalysis.ml), and                                     *)
(*   real_integral (real_interval[&2,x]) (\t. inv(log t)) is Li(x).          *)
(* - log is the natural logarithm. In ARTIN_RANGE_3 the constant C is 5184;  *)
(*   the bound X comes from the Brun-Titchmarsh theorem of the library,      *)
(*   which holds from a point on that is not explicit.                       *)
(*                                                                           *)
(* The proofs, in the order of the file.                                     *)
(*                                                                           *)
(* The index. For an odd prime p the order r of 2 divides p - 1 by Fermat's  *)
(* theorem (ORDER_DIVIDES_PHI), so r i(p) = p - 1 and neither factor is 0    *)
(* (ARTIN_ODD). The two congruences for k say that k divides p - 1 and that  *)
(* r divides (p - 1) / k (ORDER_DIVIDES), that is, that k r divides          *)
(* p - 1 = r i(p). For p = 2 they would say that k * 0 divides 1.            *)
(*                                                                           *)
(* Inclusion and exclusion. Let P = primorial m. For n >= 1 the sum of mu(k) *)
(* over the common divisors k of n and P is the sum over the divisors of     *)
(* gcd(n,P), which is 1 if gcd(n,P) = 1 and 0 if not (DIVISORSUM_MOBIUS).    *)
(* With n = i(p) for an odd prime p, and with ARTIN_INDEX for each k, this   *)
(* is the statement at one prime (ARTIN_SIEVE_POINT): gcd(i(p),P) = 1 iff no *)
(* prime q <= m divides i(p) (PRIME_DIVIDES_PRIMORIAL_EQ). Its sum over the  *)
(* primes p <= x, with the two finite sums exchanged, is                     *)
(* ARTIN_SIEVE_IDENTITY.                                                     *)
(*                                                                           *)
(* The finite product. f(k) = mu(k) / (k phi(k)) is multiplicative, hence so *)
(* is its sum g(n) over the divisors of n (REAL_MULTIPLICATIVE_DIVISORSUM),  *)
(* and g(q) = 1 - 1/(q (q - 1)) at a prime q. Induction on m:                *)
(* primorial (m + 1) is primorial m, times m + 1 if m + 1 is prime           *)
(* (PRIMORIAL_CLAUSES), and m + 1 is then prime to primorial m; the product  *)
(* of the g(q) changes in the same way.                                      *)
(*                                                                           *)
(* Artin's constant. Let s(N) be the product over the primes up to N. If     *)
(* N + 1 is prime, then s(N + 1) = s(N) (1 - t) with                         *)
(* t = 1/((N + 1) N) = 1/N - 1/(N + 1); if not, s(N + 1) = s(N). So          *)
(* 0 < s(N) <= 1 by induction, the s(N) decrease, and the numbers s(N) - 1/N *)
(* increase from N = 1 on, since s(N) t <= t. A bounded monotone sequence    *)
(* converges; its limit A is at most s(m), and s(m) - 1/m <= A because       *)
(* s(m) - 1/m <= s(n) - 1/n <= s(n) for n >= m >= 1. At m = 3 this gives     *)
(* A >= 5/12 - 1/3 > 0.                                                      *)
(*                                                                           *)
(* Li. On [a,b] with a > 1 the function 1 / log is continuous and at most    *)
(* 1 / log(a). So Li(x) <= (c - 2) / log 2 + (x - c) / log(c) for            *)
(* 2 <= c <= x. For x <= 4 take c = x, and log(x) <= 2 log 2. For x >= 4     *)
(* take c = s = sqrt(x): then log(c) = log(x) / 2, and what is left to show  *)
(* is (s - 2) log(s) <= (x + s) log 2; here log 2 >= 1/2 and                 *)
(* log(s) = log 2 + log(s / 2) <= 1 + (s / 2 - 1) = s / 2.                   *)
(*                                                                           *)
(* The third range. Write L = log(x), s = sqrt(x), y2 = s / L^3, y3 = s L.   *)
(* For K >= 1 and x >= exp(576 + 32 K) (ARTIN_RANGE_3_LARGE): L^2 <= 16 s    *)
(* (LOG_POW_LE_SQRT), so K L <= L^2 / 32 <= s / 2; 12 log(L) <= 24 sqrt(L)   *)
(* <= L; log(y2) = L / 2 - 3 log(L) >= L / 4 and log(y3) = L / 2 + log(L).   *)
(* Let y be the bound of BRUN_TITCHMARSH for the constant 2 + 1, let         *)
(* K = abs y + 1, n the integer part of x, and q <= y3 a prime. Then         *)
(* y q <= K s L <= x / 2 <= n and                                            *)
(* log(n / q) >= log(x / 2) - log(y3) >= L / 4, so at most                   *)
(* 3 n / ((q - 1) log(n / q)) <= 24 x / (q L) primes p <= x are 1 modulo q   *)
(* (ARTIN_RANGE_3_BRUN_TITCHMARSH). By MERTENS_RECIP_VARIATION the sum of    *)
(* 1/q over the primes q in (y2,y3] is at most                               *)
(* log(log(y3) / log(y2)) + 50 / log(y2) <= (4 log(L) + 50) / log(y2)        *)
(* <= 216 log(L) / L (ARTIN_RANGE_3_MERTENS). The union bound over these q   *)
(* gives 24 * 216 = 5184.                                                    *)
(*                                                                           *)
(* The fourth range. Let p <= x be an odd prime, q > s L a prime that        *)
(* divides i(p), and j the order of 2 modulo p. Then                         *)
(* j q <= j i(p) = p - 1 < x, so j <= J = s / L, and p divides 2^j - 1       *)
(* (ORDER). The number 2^j - 1 has at most log(2^j - 1) / log 2 <= j <= J    *)
(* prime factors (OMEGA_LE_LOG), and there are at most J numbers j from 1    *)
(* to J (CARD_NUM_LE_REAL): by the union bound at most J^2 = x / L^2 primes  *)
(* p.                                                                        *)
(*                                                                           *)
(* Lemmas:                                                                   *)
(*   ARTIN_ODD                        the order and the index of 2 modulo an *)
(*                                    odd prime p are not 0, and their       *)
(*                                    product is p - 1                       *)
(*   ARTIN_PRIMORIAL                  primorial m is not 0 and has finitely  *)
(*                                    many divisors                          *)
(*   ARTIN_MOBIUS_POINT               the sum of mu over the common divisors *)
(*                                    of two numbers                         *)
(*   ARTIN_SIEVE_POINT                inclusion and exclusion at one prime p *)
(*   ARTIN_MOBIUS_PHI_MULTIPLICATIVE  mu(k) / (k phi(k)) is multiplicative   *)
(*   ARTIN_EULER_FACTOR               its sum over the divisors of a prime   *)
(*   ARTIN_PRODUCT_PRIMES_CLAUSES     a product over the primes up to N + 1  *)
(*   ARTIN_CONSTANT_LEMMA             the limit of a sequence that satisfies *)
(*                                    the recursion of the partial products  *)
(*   ARTIN_LI_PIECE                   the integral of 1 / log over [a,b]     *)
(*   ARTIN_LI_SPLIT                   Li(x), split at a point c              *)
(*   ARTIN_RANGE_3_LARGE              logarithms and square roots, x large   *)
(*   ARTIN_RANGE_3_MERTENS            the sum of 1/q over the third range    *)
(*   ARTIN_RANGE_3_BRUN_TITCHMARSH    the primes p <= x that are 1 modulo a  *)
(*                                    prime q <= sqrt(x) log(x)              *)
(*                                                                           *)
(* Needs, of HOL Light only: Sieve/brun_titchmarsh.ml (BRUN_TITCHMARSH),     *)
(* Sieve/primes.ml (MERTENS_RECIP_VARIATION, SUM_PRIMES_INTERVAL,            *)
(* FINITE_PRIMES_LE_REAL), Sieve/nt.ml (OMEGA_LE_LOG, LOG_POW_LE_SQRT,       *)
(* LOG_GE_1, CARD_NUM_LE_REAL, FINITE_NUM_INTERVAL, FINITE_NUM_RANGE_LE,     *)
(* FINITE_PRIME_DIVISORS, REAL_LE_DIV_BOTH), Sieve/bernoulli_primorial.ml    *)
(* (primorial, PRIMORIAL_CLAUSES, PRIMORIAL_NZ, FINITE_PRIMORIAL_PRIMES,     *)
(* PRIME_DIVIDES_PRIMORIAL_EQ), 100/primerecip.ml                            *)
(* (CARD_UNIONS_IMAGE_LE_NSUM), Examples/mangoldt.ml (LOG_2_BOUNDS),         *)
(* Library/multiplicative.ml (mobius, real_multiplicative,                   *)
(* REAL_MULTIPLICATIVE_DIVISORSUM, DIVISORSUM_MOBIUS, MOBIUS_MULT,           *)
(* MOBIUS_PRIME, MOBIUS_1), Library/pocklington.ml (order, ORDER,            *)
(* ORDER_DIVIDES, ORDER_DIVIDES_PHI, ORDER_EQ_0, phi, PHI_PRIME,             *)
(* PHI_MULTIPLICATIVE, PHI_1, CONG_1_DIVIDES, CONG_1_DIVIDES_EQ,             *)
(* PRIME_CONV), Library/prime.ml (PRIME_COPRIME_EQ, COPRIME_PRIME_EQ,        *)
(* DIVIDES_PRIME_PRIME, PRIME_GE_2, PRIME_IMP_NZ, PRIME_0, PRIME_1, PRIME_2, *)
(* COPRIME_GCD, COPRIME_REFL, GCD_SYM, GCD_ZERO, DIVIDES_GCD,                *)
(* DIVIDES_LMUL2_EQ, DIVIDES_ZERO, DIVIDES_1, DIVIDES_REFL,                  *)
(* FINITE_DIVISORS_EQ), Library/floor.ml (FLOOR, FLOOR_POS, REAL_LE_FLOOR,   *)
(* INTEGER_CLOSED), Multivariate/realanalysis.ml (REAL_INTEGRAL_COMBINE,     *)
(* REAL_INTEGRAL_UBOUND, REAL_INTEGRAL_POS, REAL_INTEGRABLE_CONTINUOUS,      *)
(* REAL_CONTINUOUS_ON_INV, REAL_CONTINUOUS_ON_LOG,                           *)
(* CONVERGENT_REAL_BOUNDED_MONOTONE, REALLIM_UBOUND, REALLIM_LBOUND, and in  *)
(* its load EVENTUALLY_SEQUENTIALLY, TRIVIAL_LIMIT_SEQUENTIALLY,             *)
(* IN_REAL_INTERVAL) and Multivariate/transcendentals.ml (log, LOG_MUL,      *)
(* LOG_DIV, LOG_POW, LOG_SQRT, LOG_EXP, LOG_LE, LOG_LE_STRONG, LOG_MONO_LE,  *)
(* LOG_MONO_LE_IMP, LOG_POS_LT, REAL_EXP_LE_X, REAL_EXP_POS_LT).             *)
(* Priority: real.                                                           *)
(* ========================================================================= *)

type_invention_error := false;;
needs "Library/floor.ml";;
needs "Library/prime.ml";;
needs "Library/pocklington.ml";;
needs "Library/multiplicative.ml";;
needs "Multivariate/realanalysis.ml";;
needs "Multivariate/transcendentals.ml";;
needs "Examples/mangoldt.ml";;
needs "100/primerecip.ml";;
needs "Sieve/nt.ml";;
needs "Sieve/primes.ml";;
needs "Sieve/bernoulli_primorial.ml";;
needs "Sieve/brun_titchmarsh.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* The index (p - 1) DIV order p 2 of 2 modulo a prime p.                    *)
(*                                                                           *)
(* ARTIN_ODD: for an odd prime p the order of 2 and the index are not 0, and *)
(* their product is p - 1.                                                   *)
(* ARTIN_PRIMITIVE_INDEX: 2 is a primitive root modulo p iff p is odd and    *)
(* the index is 1.                                                           *)
(* ARTIN_INDEX: for k >= 1, p == 1 (mod k) and 2^((p - 1)/k) == 1 (mod p)    *)
(* iff p is odd and k divides the index.                                     *)
(* ------------------------------------------------------------------------- *)

let ARTIN_ODD = prove
 (`!p. prime p /\ ~(p = 2)
       ==> ~(order p 2 = 0) /\
           order p 2 * ((p - 1) DIV order p 2) = p - 1 /\
           ~((p - 1) DIV order p 2 = 0)`,
  SMT_TAC[ORDER_DIVIDES_PHI; PHI_PRIME; PRIME_COPRIME_EQ; DIVIDES_PRIME_PRIME;
          PRIME_2; PRIME_GE_2; DIVIDES_DIV_MULT; MULT_SYM]);;

let ARTIN_PRIMITIVE_INDEX = prove
 (`!p. prime p
       ==> (order p 2 = p - 1 <=> ~(p = 2) /\ (p - 1) DIV order p 2 = 1)`,
  SMT_TAC[ARTIN_ODD; ORDER_EQ_0; COPRIME_REFL]);;

let ARTIN_INDEX = prove
 (`!p k. prime p /\ ~(k = 0)
         ==> ((p == 1) (mod k) /\ (2 EXP ((p - 1) DIV k) == 1) (mod p) <=>
              ~(p = 2) /\ k divides (p - 1) DIV order p 2)`,
  SMT_TAC[CONG_1_DIVIDES_EQ; PRIME_IMP_NZ; ORDER_DIVIDES;
          DIVIDES_DIVIDES_DIV_EQ; ORDER_EQ_0; COPRIME_REFL; DIVIDES_ZERO;
          ARTIN_ODD; DIVIDES_LMUL2_EQ; MULT_SYM]);;

(* ------------------------------------------------------------------------- *)
(* The union bound by a sum: the number of the p in s that are related to    *)
(* some q in t is at most the sum, over the q in t, of the number of the p   *)
(* in s that are related to q. This is CARD_UNIONS_IMAGE_LE_NSUM for the     *)
(* sets {p | p IN s /\ R q p}, with a real sum.                              *)
(* ------------------------------------------------------------------------- *)

let CARD_EXISTS_LE_SUM = prove
 (`!(R:B->A->bool) s t.
        FINITE s /\ FINITE t
        ==> &(CARD {p | p IN s /\ ?q. q IN t /\ R q p})
            <= sum t (\q. &(CARD {p | p IN s /\ R q p}))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`\q:B. {p:A | p IN s /\ R q p}`; `t:B->bool`]
    CARD_UNIONS_IMAGE_LE_NSUM) THEN
  ASM_SIMP_TAC[FINITE_RESTRICT; GSYM REAL_OF_NUM_LE; REAL_OF_NUM_SUM] THEN
  MATCH_MP_TAC(REAL_ARITH `a = b ==> b <= c ==> a <= c`) THEN
  AP_TERM_TAC THEN AP_TERM_TAC THEN
  REWRITE_TAC[UNIONS_IMAGE; EXTENSION; IN_ELIM_THM] THEN MESON_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Inclusion and exclusion over the divisors of primorial m, the product of  *)
(* the primes up to m.                                                       *)
(*                                                                           *)
(* ARTIN_PRIMORIAL: the set of the primes up to m is finite, primorial m is  *)
(* not 0, and it has finitely many divisors.                                 *)
(* ARTIN_MOBIUS_POINT: for n and P not 0 the sum of mobius k over the common *)
(* divisors k of n and P is 1 if n and P are coprime, and 0 if not.          *)
(* ARTIN_SIEVE_POINT: for a prime p, the sum of mobius k over the divisors k *)
(* of primorial m for which p satisfies the two congruences is 1 if p is odd *)
(* and no prime q <= m divides the index of 2 modulo p, and 0 if not.        *)
(* ARTIN_SIEVE_IDENTITY: the sum of this over the primes p <= x.             *)
(* ------------------------------------------------------------------------- *)

let ARTIN_PRIMORIAL = prove
 (`!m. FINITE {q | prime q /\ q <= m} /\
       ~(primorial m = 0) /\
       FINITE {k | k divides primorial m}`,
  REWRITE_TAC[FINITE_DIVISORS_EQ; PRIMORIAL_NZ; FINITE_PRIMORIAL_PRIMES]);;

let ARTIN_MOBIUS_POINT = prove
 (`!n P. ~(n = 0) /\ ~(P = 0)
         ==> sum {k | k divides P}
                 (\k. if k divides n then mobius k else &0) =
             if coprime(n,P) then &1 else &0`,
  REWRITE_TAC[GSYM SUM_RESTRICT_SET; IN_ELIM_THM; GSYM DIVIDES_GCD] THEN
  SMT_TAC[DIVISORSUM_MOBIUS; ETA_AX; GCD_ZERO; COPRIME_GCD; GCD_SYM]);;

let ARTIN_SIEVE_POINT = prove
 (`!m p. prime p
         ==> sum {k | k divides primorial m}
                 (\k. if (p == 1) (mod k) /\
                         (2 EXP ((p - 1) DIV k) == 1) (mod p)
                      then mobius k else &0) =
             if ~(p = 2) /\
                (!q. prime q /\ q <= m
                     ==> ~(q divides (p - 1) DIV order p 2))
             then &1 else &0`,
  REPEAT STRIP_TAC THEN
  TRANS_TAC EQ_TRANS
   `sum {k | k divides primorial m}
        (\k. if ~(p = 2) /\ k divides (p - 1) DIV order p 2
             then mobius k else &0)` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC SUM_EQ THEN REWRITE_TAC[IN_ELIM_THM] THEN
    ASM_SMT_TAC[ARTIN_INDEX; DIVIDES_ZERO; PRIMORIAL_NZ];
    ALL_TAC] THEN
  ASM_CASES_TAC `p = 2` THEN ASM_REWRITE_TAC[SUM_0] THEN
  MP_TAC(SPEC `p:num` ARTIN_ODD) THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  ASM_SIMP_TAC[ARTIN_MOBIUS_POINT; PRIMORIAL_NZ] THEN
  AP_THM_TAC THEN AP_THM_TAC THEN AP_TERM_TAC THEN
  SMT_TAC[COPRIME_PRIME_EQ; PRIME_DIVIDES_PRIMORIAL_EQ]);;

let ARTIN_SIEVE_IDENTITY = prove
 (`!m x. &(CARD {p | prime p /\ &p <= x /\ ~(p = 2) /\
                     !q. prime q /\ q <= m
                         ==> ~(q divides (p - 1) DIV order p 2)}) =
         sum {k | k divides primorial m}
             (\k. mobius k *
                  &(CARD {p | prime p /\ &p <= x /\ (p == 1) (mod k) /\
                              (2 EXP ((p - 1) DIV k) == 1) (mod p)}))`,
  REPEAT GEN_TAC THEN
  TRANS_TAC EQ_TRANS
   `sum {p | prime p /\ &p <= x}
        (\p. sum {k | k divides primorial m}
                 (\k. if (p == 1) (mod k) /\
                         (2 EXP ((p - 1) DIV k) == 1) (mod p)
                      then mobius k else &0))` THEN
  CONJ_TAC THENL
   [TRANS_TAC EQ_TRANS
     `sum {p | prime p /\ &p <= x}
          (\p. if ~(p = 2) /\
                  (!q. prime q /\ q <= m
                       ==> ~(q divides (p - 1) DIV order p 2))
               then &1 else &0)` THEN
    CONJ_TAC THENL
     [REWRITE_TAC[GSYM SUM_RESTRICT_SET] THEN
      SIMP_TAC[GSYM CARD_EQ_SUM; FINITE_RESTRICT; FINITE_PRIMES_LE_REAL] THEN
      REWRITE_TAC[IN_ELIM_THM; GSYM CONJ_ASSOC];
      MATCH_MP_TAC SUM_EQ THEN SIMP_TAC[IN_ELIM_THM; ARTIN_SIEVE_POINT]];
    W(MP_TAC o PART_MATCH (lhand o rand) SUM_SWAP o lhand o snd) THEN
    REWRITE_TAC[FINITE_PRIMES_LE_REAL; ARTIN_PRIMORIAL] THEN
    DISCH_THEN SUBST1_TAC THEN MATCH_MP_TAC SUM_EQ THEN
    X_GEN_TAC `k:num` THEN DISCH_TAC THEN
    REWRITE_TAC[GSYM SUM_RESTRICT_SET] THEN
    SIMP_TAC[SUM_CONST; FINITE_RESTRICT; FINITE_PRIMES_LE_REAL] THEN
    REWRITE_TAC[IN_ELIM_THM; GSYM CONJ_ASSOC] THEN
    MATCH_ACCEPT_TAC REAL_MUL_SYM]);;

(* ------------------------------------------------------------------------- *)
(* The finite Euler product.                                                 *)
(*                                                                           *)
(* ARTIN_MOBIUS_PHI_MULTIPLICATIVE: mobius k / (k phi(k)) is multiplicative. *)
(* ARTIN_EULER_FACTOR: its sum over the divisors 1 and q of a prime q is     *)
(* 1 - 1/(q (q - 1)).                                                        *)
(* ARTIN_PRODUCT_PRIMES_CLAUSES: a product over the primes up to N + 1 is    *)
(* the product over the primes up to N, times the factor at N + 1 if N + 1   *)
(* is prime.                                                                 *)
(* ARTIN_EULER_PRODUCT_FINITE: by induction on m.                            *)
(* ------------------------------------------------------------------------- *)

let ARTIN_MOBIUS_PHI_MULTIPLICATIVE = prove
 (`real_multiplicative (\k. mobius k / (&k * &(phi k)))`,
  REWRITE_TAC[real_multiplicative; MOBIUS_1; PHI_1] THEN
  CONJ_TAC THENL [CONV_TAC REAL_RAT_REDUCE_CONV; ALL_TAC] THEN
  SIMP_TAC[MOBIUS_MULT; PHI_MULTIPLICATIVE; GSYM REAL_OF_NUM_MUL] THEN
  REWRITE_TAC[real_div; REAL_INV_MUL] THEN REAL_ARITH_TAC);;

let ARTIN_EULER_FACTOR = prove
 (`!q. prime q
       ==> sum {k | k divides q} (\k. mobius k / (&k * &(phi k))) =
           &1 - inv(&q * (&q - &1))`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP PRIME_GE_2) THEN
  SUBGOAL_THEN `{k | k divides q} = {1,q}` SUBST1_TAC THENL
   [REWRITE_TAC[EXTENSION; IN_ELIM_THM; IN_INSERT; NOT_IN_EMPTY] THEN
    ASM_MESON_TAC[prime; DIVIDES_REFL; DIVIDES_1];
    ALL_TAC] THEN
  SIMP_TAC[SUM_CLAUSES; FINITE_INSERT; FINITE_EMPTY; IN_SING;
           NOT_IN_EMPTY] THEN
  ASM_SIMP_TAC[ARITH_RULE `2 <= q ==> ~(1 = q)`; MOBIUS_1; PHI_1;
               MOBIUS_PRIME; PHI_PRIME; GSYM REAL_OF_NUM_SUB;
               ARITH_RULE `2 <= q ==> 1 <= q`] THEN
  REWRITE_TAC[real_div; REAL_MUL_LID; REAL_INV_1] THEN REAL_ARITH_TAC);;

let ARTIN_PRODUCT_PRIMES_CLAUSES = prove
 (`(!f. product {q | prime q /\ q <= 0} f = &1) /\
   (!f N. product {q | prime q /\ q <= SUC N} f =
          if prime(SUC N) then f(SUC N) * product {q | prime q /\ q <= N} f
          else product {q | prime q /\ q <= N} f)`,
  CONJ_TAC THEN REPEAT GEN_TAC THENL
   [SUBGOAL_THEN `{q | prime q /\ q <= 0} = {}`
     (fun th -> REWRITE_TAC[th; PRODUCT_CLAUSES]) THEN
    REWRITE_TAC[EXTENSION; IN_ELIM_THM; NOT_IN_EMPTY; LE] THEN
    MESON_TAC[PRIME_0];
    SUBGOAL_THEN
     `{q | prime q /\ q <= SUC N} =
      if prime(SUC N) then SUC N INSERT {q | prime q /\ q <= N}
      else {q | prime q /\ q <= N}`
    SUBST1_TAC THENL
     [COND_CASES_TAC THEN
      REWRITE_TAC[EXTENSION; IN_ELIM_THM; IN_INSERT; LE] THEN
      ASM_MESON_TAC[];
      COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN
      SIMP_TAC[PRODUCT_CLAUSES; ARTIN_PRIMORIAL; IN_ELIM_THM;
               ARITH_RULE `~(SUC N <= N)`]]]);;

let ARTIN_EULER_PRODUCT_FINITE = prove
 (`!m. sum {k | k divides primorial m} (\k. mobius k / (&k * &(phi k))) =
       product {q | prime q /\ q <= m} (\q. &1 - inv(&q * (&q - &1)))`,
  MP_TAC(MATCH_MP REAL_MULTIPLICATIVE_DIVISORSUM
    ARTIN_MOBIUS_PHI_MULTIPLICATIVE) THEN
  REWRITE_TAC[real_multiplicative] THEN STRIP_TAC THEN
  INDUCT_TAC THEN
  ASM_REWRITE_TAC[PRIMORIAL_CLAUSES; ARTIN_PRODUCT_PRIMES_CLAUSES] THEN
  COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN
  FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN
  ASM_SIMP_TAC[GSYM ARTIN_EULER_FACTOR] THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN
  ASM_SIMP_TAC[PRIME_COPRIME_EQ; PRIME_DIVIDES_PRIMORIAL_EQ] THEN ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* Artin's constant, the limit of the products of the 1 - 1/(q (q - 1)) over *)
(* the primes q <= N.                                                        *)
(*                                                                           *)
(* ARTIN_CONSTANT_LEMMA: a sequence s with s(0) = 1 and s(N + 1) = s(N),     *)
(* times 1 - 1/((N + 1) N) if N + 1 is prime, has a limit A > 0, and         *)
(* A <= s(m) <= A + 1/m for m >= 1.                                          *)
(* ------------------------------------------------------------------------- *)

let ARTIN_CONSTANT_LEMMA = prove
 (`!s. s 0 = &1 /\
       (!N. s(SUC N) =
            if prime(SUC N)
            then (&1 - inv(&(SUC N) * (&(SUC N) - &1))) * s N
            else s N)
       ==> ?A. &0 < A /\ (s ---> A) sequentially /\
               !m. 1 <= m ==> A <= s m /\ s m <= A + inv(&m)`,
  GEN_TAC THEN DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "rec")) THEN
  SUBGOAL_THEN `(s:num->real) 3 = &5 / &12` ASSUME_TAC THENL
   [REMOVE_THEN "rec" (fun th ->
      MAP_EVERY (MP_TAC o C SPEC th) [`2`; `1`; `0`]) THEN
    ASM_REWRITE_TAC[] THEN CONV_TAC NUM_REDUCE_CONV THEN
    REWRITE_TAC[PRIME_1; PRIME_2; EQT_ELIM(PRIME_CONV `prime 3`)] THEN
    REPEAT(DISCH_THEN SUBST1_TAC) THEN CONV_TAC REAL_RAT_REDUCE_CONV;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!N. &0 < s N /\ s N <= &1
        ==> &0 < s(SUC N) /\ s(SUC N) <= s N /\
            (1 <= N ==> s N - inv(&N) <= s(SUC N) - inv(&(SUC N)))`
  ASSUME_TAC THENL
   [GEN_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    COND_CASES_TAC THEN ASM_REWRITE_TAC[REAL_LE_REFL] THENL
     [FIRST_ASSUM(MP_TAC o MATCH_MP PRIME_GE_2) THEN
      REWRITE_TAC[ARITH_RULE `2 <= SUC N <=> 1 <= N`] THEN
      REWRITE_TAC[GSYM REAL_OF_NUM_LE; GSYM REAL_OF_NUM_SUC] THEN
      DISCH_TAC THEN ASM_REWRITE_TAC[] THEN
      SUBGOAL_THEN
       `inv((&N + &1) * ((&N + &1) - &1)) = inv(&N) - inv(&N + &1)`
      SUBST1_TAC THENL
       [POP_ASSUM MP_TAC THEN CONV_TAC REAL_FIELD; ALL_TAC] THEN
      MP_TAC(SPECL [`&N:real`; `&N + &1`] REAL_LE_INV2) THEN
      MP_TAC(SPEC `&N:real` REAL_INV_LE_1) THEN
      MP_TAC(SPEC `&N + &1` REAL_LT_INV) THEN
      MP_TAC(SPECL [`&1 - (inv(&N) - inv(&N + &1))`; `(s:num->real) N`]
        REAL_LT_MUL) THEN
      MP_TAC(SPECL [`inv(&N) - inv(&N + &1)`; `(s:num->real) N`]
        REAL_LE_MUL) THEN
      MP_TAC(SPECL [`inv(&N) - inv(&N + &1)`; `&1 - (s:num->real) N`]
        REAL_LE_MUL) THEN
      ASM_REAL_ARITH_TAC;
      REWRITE_TAC[GSYM REAL_OF_NUM_LE; GSYM REAL_OF_NUM_SUC] THEN
      DISCH_TAC THEN
      MP_TAC(SPECL [`&N:real`; `&N + &1`] REAL_LE_INV2) THEN
      ASM_REAL_ARITH_TAC];
    ALL_TAC] THEN
  REMOVE_THEN "rec" (K ALL_TAC) THEN
  SUBGOAL_THEN `!N. &0 < (s:num->real) N /\ s N <= &1` ASSUME_TAC THENL
   [INDUCT_TAC THEN ASM_SMT_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `!m n. m <= n ==> (s:num->real) n <= s m` ASSUME_TAC THENL
   [MATCH_MP_TAC TRANSITIVE_STEPWISE_LE THEN ASM_SMT_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!m n. 1 <= m /\ m <= n ==> (s:num->real) m - inv(&m) <= s n - inv(&n)`
  ASSUME_TAC THENL
   [GEN_TAC THEN INDUCT_TAC THEN ASM_SMT_TAC[LE]; ALL_TAC] THEN
  MP_TAC(SPEC `s:num->real` CONVERGENT_REAL_BOUNDED_MONOTONE) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[LE_REFL; ARITH_RULE `n <= SUC n`] THEN
    REWRITE_TAC[real_bounded; FORALL_IN_IMAGE; IN_UNIV] THEN ASM_SMT_TAC[];
    ALL_TAC] THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `A:real` THEN DISCH_TAC THEN
  ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC(TAUT `b /\ (b ==> a) ==> a /\ b`) THEN CONJ_TAC THENL
   [X_GEN_TAC `m:num` THEN DISCH_TAC THEN CONJ_TAC THENL
     [MATCH_MP_TAC(ISPEC `sequentially` REALLIM_UBOUND) THEN
      EXISTS_TAC `s:num->real` THEN
      ASM_REWRITE_TAC[TRIVIAL_LIMIT_SEQUENTIALLY; EVENTUALLY_SEQUENTIALLY] THEN
      EXISTS_TAC `m:num` THEN ASM_SIMP_TAC[];
      REWRITE_TAC[REAL_ARITH `x <= a + i <=> x - i <= a`] THEN
      MATCH_MP_TAC(ISPEC `sequentially` REALLIM_LBOUND) THEN
      EXISTS_TAC `s:num->real` THEN
      ASM_REWRITE_TAC[TRIVIAL_LIMIT_SEQUENTIALLY; EVENTUALLY_SEQUENTIALLY] THEN
      EXISTS_TAC `m:num` THEN X_GEN_TAC `n:num` THEN DISCH_TAC THEN
      TRANS_TAC REAL_LE_TRANS `(s:num->real) n - inv(&n)` THEN
      ASM_SIMP_TAC[REAL_ARITH `x - i <= x <=> &0 <= i`; REAL_LE_INV_EQ;
                   REAL_POS]];
    DISCH_THEN(MP_TAC o SPEC `3`) THEN ASM_REWRITE_TAC[] THEN
    CONV_TAC NUM_REDUCE_CONV THEN REAL_ARITH_TAC]);;

let ARTIN_CONSTANT = prove
 (`?A. &0 < A /\
       ((\N. product {q | prime q /\ q <= N}
                     (\q. &1 - inv(&q * (&q - &1)))) ---> A) sequentially /\
       !m. 1 <= m
           ==> A <= product {q | prime q /\ q <= m}
                            (\q. &1 - inv(&q * (&q - &1))) /\
               product {q | prime q /\ q <= m}
                       (\q. &1 - inv(&q * (&q - &1))) <= A + inv(&m)`,
  MP_TAC(ISPEC
   `\N. product {q | prime q /\ q <= N} (\q. &1 - inv(&q * (&q - &1)))`
   ARTIN_CONSTANT_LEMMA) THEN
  REWRITE_TAC[ARTIN_PRODUCT_PRIMES_CLAUSES]);;

(* ------------------------------------------------------------------------- *)
(* The logarithmic integral: Li(x) <= 4 x / log(x) for x >= 2.               *)
(*                                                                           *)
(* ARTIN_LI_PIECE: for 1 < a <= b the function 1 / log is integrable over    *)
(* [a,b], and its integral lies between 0 and (b - a) / log(a).              *)
(* ARTIN_LI_SPLIT: Li(x) <= (c - 2) / log 2 + (x - c) / log(c) for           *)
(* 2 <= c <= x.                                                              *)
(* ------------------------------------------------------------------------- *)

let ARTIN_LI_PIECE = prove
 (`!a b. &1 < a /\ a <= b
         ==> (\t. inv(log t)) real_integrable_on real_interval[a,b] /\
             &0 <= real_integral (real_interval[a,b]) (\t. inv(log t)) /\
             real_integral (real_interval[a,b]) (\t. inv(log t))
             <= (b - a) / log a`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `!t. t IN real_interval[a,b] ==> &0 < log a /\ log a <= log t`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[IN_REAL_INTERVAL; LOG_POS_LT; LOG_MONO_LE_IMP]; ALL_TAC] THEN
  MATCH_MP_TAC(TAUT `a /\ (a ==> b) ==> a /\ b`) THEN CONJ_TAC THENL
   [MATCH_MP_TAC REAL_INTEGRABLE_CONTINUOUS THEN
    MATCH_MP_TAC REAL_CONTINUOUS_ON_INV THEN REWRITE_TAC[ETA_AX] THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC REAL_CONTINUOUS_ON_LOG THEN
      REWRITE_TAC[IN_REAL_INTERVAL] THEN ASM_REAL_ARITH_TAC;
      ASM_MESON_TAC[REAL_ARITH `&0 < l /\ l <= x ==> ~(x = &0)`]];
    DISCH_TAC THEN CONJ_TAC THENL
     [MATCH_MP_TAC REAL_INTEGRAL_POS THEN ASM_REWRITE_TAC[] THEN
      REWRITE_TAC[REAL_LE_INV_EQ] THEN
      ASM_MESON_TAC[REAL_ARITH `&0 < l /\ l <= x ==> &0 <= x`];
      REWRITE_TAC[real_div] THEN ONCE_REWRITE_TAC[REAL_MUL_SYM] THEN
      MATCH_MP_TAC REAL_INTEGRAL_UBOUND THEN ASM_REWRITE_TAC[] THEN
      REPEAT STRIP_TAC THEN MATCH_MP_TAC REAL_LE_INV2 THEN
      ASM_SIMP_TAC[]]]);;

let ARTIN_LI_SPLIT = prove
 (`!c x. &2 <= c /\ c <= x
         ==> real_integral (real_interval[&2,x]) (\t. inv(log t))
             <= (c - &2) / log(&2) + (x - c) / log c`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`\t. inv(log t)`; `&2`; `x:real`; `c:real`]
    REAL_INTEGRAL_COMBINE) THEN
  ASM_SIMP_TAC[ARTIN_LI_PIECE; REAL_ARITH `&1 < &2`;
               REAL_ARITH `&2 <= c /\ c <= x ==> &2 <= x`] THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN MATCH_MP_TAC REAL_LE_ADD2 THEN
  ASM_SIMP_TAC[ARTIN_LI_PIECE; REAL_ARITH `&1 < &2`;
               REAL_ARITH `&2 <= c ==> &1 < c`]);;

let ARTIN_LI_LE = prove
 (`!x. &2 <= x
       ==> &0 <= real_integral (real_interval[&2,x]) (\t. inv(log t)) /\
           real_integral (real_interval[&2,x]) (\t. inv(log t))
           <= &4 * x / log x`,
  GEN_TAC THEN DISCH_TAC THEN
  ASM_SIMP_TAC[ARTIN_LI_PIECE; REAL_ARITH `&1 < &2`] THEN
  STRIP_ASSUME_TAC LOG_2_BOUNDS THEN
  SUBGOAL_THEN `&0 < log(&2) /\ &0 < log x` STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN MATCH_MP_TAC LOG_POS_LT THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  ASM_CASES_TAC `x <= &4` THENL
   [MP_TAC(SPECL [`x:real`; `x:real`] ARTIN_LI_SPLIT) THEN
    ASM_REWRITE_TAC[REAL_LE_REFL; REAL_SUB_REFL; real_div; REAL_MUL_LZERO;
                    REAL_ADD_RID] THEN
    MATCH_MP_TAC(REWRITE_RULE[IMP_CONJ_ALT] REAL_LE_TRANS) THEN
    REWRITE_TAC[GSYM real_div] THEN
    REWRITE_TAC[REAL_ARITH `&4 * x / l = (&4 * x) / l`] THEN
    ASM_SIMP_TAC[RAT_LEMMA4] THEN
    SUBGOAL_THEN `log x <= &2 * log(&2)` ASSUME_TAC THENL
     [SIMP_TAC[GSYM LOG_POW; REAL_ARITH `&0 < &2`] THEN
      MATCH_MP_TAC LOG_MONO_LE_IMP THEN ASM_REAL_ARITH_TAC;
      ALL_TAC] THEN
    TRANS_TAC REAL_LE_TRANS `(x - &2) * (&2 * log(&2))` THEN CONJ_TAC THENL
     [MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REAL_ARITH_TAC;
      MP_TAC(SPECL [`x:real`; `log(&2)`] REAL_LE_MUL) THEN
      ASM_REAL_ARITH_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `&2 <= sqrt x /\ sqrt x pow 2 = x /\ log x = &2 * log(sqrt x)`
  MP_TAC THENL
   [ASM_SIMP_TAC[LOG_SQRT; SQRT_POW_2; REAL_ARITH `&2 <= x ==> &0 <= x`;
                 REAL_ARITH `&2 <= x ==> &0 < x`] THEN
    CONJ_TAC THENL [MATCH_MP_TAC REAL_LE_RSQRT; ALL_TAC] THEN
    ASM_REAL_ARITH_TAC;
    SPEC_TAC(`sqrt x`,`s:real`) THEN GEN_TAC THEN STRIP_TAC] THEN
  SUBGOAL_THEN `&0 < log s /\ log s <= s / &2` STRIP_ASSUME_TAC THENL
   [MP_TAC(SPECL [`&2`; `s / &2`] LOG_MUL) THEN
    MP_TAC(SPEC `s / &2 - &1` LOG_LE_STRONG) THEN
    REWRITE_TAC[REAL_ARITH
     `&1 + s / &2 - &1 = s / &2 /\ &2 * s / &2 = s`] THEN
    ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(SPECL [`s:real`; `x:real`] ARTIN_LI_SPLIT) THEN ANTS_TAC THENL
   [MP_TAC(SPECL [`s:real`; `s - &1`] REAL_LE_MUL) THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  MATCH_MP_TAC(REWRITE_RULE[IMP_CONJ_ALT] REAL_LE_TRANS) THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `&4 * x / (&2 * log s) = (x + s) / log s + (x - s) / log s`
  SUBST1_TAC THENL
   [UNDISCH_TAC `&0 < log s` THEN CONV_TAC REAL_FIELD; ALL_TAC] THEN
  REWRITE_TAC[REAL_LE_RADD] THEN ASM_SIMP_TAC[RAT_LEMMA4] THEN
  TRANS_TAC REAL_LE_TRANS `(s - &2) * s / &2` THEN CONJ_TAC THENL
   [MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  TRANS_TAC REAL_LE_TRANS `(x + s) * &1 / &2` THEN CONJ_TAC THENL
   [ASM_REAL_ARITH_TAC;
    MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REAL_ARITH_TAC]);;

(* ------------------------------------------------------------------------- *)
(* The primes p <= x that are 1 modulo some prime q with                     *)
(* sqrt(x) / log(x)^3 < q <= sqrt(x) log(x).                                 *)
(*                                                                           *)
(* ARTIN_RANGE_3_LARGE: what is used of x >= exp(576 + 32 K), K >= 1. With   *)
(* L = log(x) and s = sqrt(x): L >= 576, log(L) >= 1, 12 log(L) <= L,        *)
(* K L <= s / 2, and the logarithms of s / L^3 and of s L.                   *)
(* ARTIN_RANGE_3_MERTENS: the sum of 1/q over the primes q of the range is   *)
(* at most 216 log(log x) / log(x).                                          *)
(* ARTIN_RANGE_3_BRUN_TITCHMARSH: for all large x and every prime            *)
(* q <= sqrt(x) log(x), at most 24 x / (q log(x)) primes p <= x are 1 modulo *)
(* q.                                                                        *)
(* ------------------------------------------------------------------------- *)

let ARTIN_RANGE_3_LARGE = prove
 (`!K x. &1 <= K /\ exp(&576 + &32 * K) <= x
         ==> &2 <= x /\ &576 <= log x /\ &1 <= log(log x) /\
             &12 * log(log x) <= log x /\
             &0 < sqrt x /\ sqrt x pow 2 = x /\
             K * log x <= sqrt x / &2 /\
             &0 < sqrt x / log x pow 3 /\
             log(sqrt x / log x pow 3) = log x / &2 - &3 * log(log x) /\
             log(sqrt x * log x) = log x / &2 + log(log x)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPEC `&576 + &32 * K` REAL_EXP_LE_X) THEN DISCH_TAC THEN
  SUBGOAL_THEN `&2 <= x` ASSUME_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `&576 + &32 * K <= log x` ASSUME_TAC THENL
   [GEN_REWRITE_TAC LAND_CONV [GSYM LOG_EXP] THEN
    MATCH_MP_TAC LOG_MONO_LE_IMP THEN ASM_REWRITE_TAC[REAL_EXP_POS_LT];
    ALL_TAC] THEN
  ABBREV_TAC `L = log x` THEN
  SUBGOAL_THEN `&0 < sqrt x /\ sqrt x pow 2 = x /\ log(sqrt x) = L / &2`
  MP_TAC THENL
   [EXPAND_TAC "L" THEN
    ASM_SIMP_TAC[SQRT_POS_LT; SQRT_POW_2; LOG_SQRT;
                 REAL_ARITH `&2 <= x ==> &0 < x`;
                 REAL_ARITH `&2 <= x ==> &0 <= x`];
    ALL_TAC] THEN
  MP_TAC(SPECL [`2`; `x:real`] LOG_POW_LE_SQRT) THEN
  ASM_SIMP_TAC[REAL_ARITH `&2 <= x ==> &1 <= x`] THEN
  CONV_TAC REAL_RAT_REDUCE_CONV THEN
  SPEC_TAC(`sqrt x`,`s:real`) THEN GEN_TAC THEN DISCH_TAC THEN
  DISCH_THEN STRIP_ASSUME_TAC THEN
  SUBGOAL_THEN `&1 <= log L /\ &12 * log L <= L` STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [MATCH_MP_TAC LOG_GE_1 THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    MP_TAC(SPECL [`1`; `L:real`] LOG_POW_LE_SQRT) THEN
    MP_TAC(SPECL [`&24`; `L:real`] REAL_LE_RSQRT) THEN
    MP_TAC(SPEC `L:real` SQRT_POW_2) THEN
    MP_TAC(SPECL [`sqrt L - &24`; `sqrt L`] REAL_LE_MUL) THEN
    REWRITE_TAC[REAL_POW_1] THEN CONV_TAC REAL_RAT_REDUCE_CONV THEN
    ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 < L /\ &0 < L pow 3` STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL [ALL_TAC; MATCH_MP_TAC REAL_POW_LT] THEN
    ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  ASM_SIMP_TAC[LOG_DIV; LOG_MUL; LOG_POW; REAL_LT_DIV] THEN
  REPEAT CONJ_TAC THEN TRY ASM_REAL_ARITH_TAC THEN
  TRANS_TAC REAL_LE_TRANS `L / &32 * L` THEN CONJ_TAC THENL
   [MATCH_MP_TAC REAL_LE_RMUL THEN ASM_REAL_ARITH_TAC;
    ASM_REAL_ARITH_TAC]);;

let ARTIN_RANGE_3_MERTENS = prove
 (`!x. exp(&608) <= x
       ==> sum {q | sqrt x / log x pow 3 < &q /\ &q <= sqrt x * log x}
               (\q. if prime q then inv(&q) else &0)
           <= &216 * log(log x) / log x`,
  GEN_TAC THEN DISCH_TAC THEN
  MP_TAC(SPECL [`&1`; `x:real`] ARTIN_RANGE_3_LARGE) THEN
  ASM_REWRITE_TAC[REAL_ARITH `&576 + &32 * &1 = &608`; REAL_LE_REFL] THEN
  MAP_EVERY ABBREV_TAC
   [`L = log x`; `y2 = sqrt x / L pow 3`; `y3 = sqrt x * L`;
    `l = log L`] THEN
  STRIP_TAC THEN ABBREV_TAC `a = L / &2 - &3 * l` THEN
  SUBGOAL_THEN `L / &2 + l = a + &4 * l` SUBST_ALL_TAC THENL
   [EXPAND_TAC "a" THEN REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `L / &4 <= a` ASSUME_TAC THENL
   [EXPAND_TAC "a" THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `&0 < y3` ASSUME_TAC THENL
   [EXPAND_TAC "y3" THEN MATCH_MP_TAC REAL_LT_MUL THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `&2 <= y2 /\ y2 <= y3` STRIP_ASSUME_TAC THENL
   [MP_TAC(SPECL [`&2`; `y2:real`] LOG_MONO_LE) THEN
    MP_TAC(SPECL [`y2:real`; `y3:real`] LOG_MONO_LE) THEN
    MP_TAC LOG_2_BOUNDS THEN ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(SPECL [`y2:real`; `y3:real`] MERTENS_RECIP_VARIATION) THEN
  MP_TAC(ISPECL [`\p:num. inv(&p)`; `y2:real`; `y3:real`]
    SUM_PRIMES_INTERVAL) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  MATCH_MP_TAC(REAL_ARITH
   `lb - la <= &4 * l / a /\ (&4 * l + &50) / a <= (&216 * l) / L
    ==> abs((s3 - lb) - (s2 - la)) <= &50 / a
        ==> s3 - s2 <= &216 * l / L`) THEN
  SUBGOAL_THEN `&0 < a /\ &0 < a + &4 * l /\ &0 < L` STRIP_ASSUME_TAC THENL
   [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  CONJ_TAC THENL
   [ASM_SIMP_TAC[GSYM LOG_DIV] THEN
    SUBGOAL_THEN `(a + &4 * l) / a = &1 + &4 * l / a` SUBST1_TAC THENL
     [UNDISCH_TAC `&0 < a` THEN CONV_TAC REAL_FIELD; ALL_TAC] THEN
    MATCH_MP_TAC LOG_LE THEN MATCH_MP_TAC REAL_LE_MUL THEN
    CONJ_TAC THENL [REAL_ARITH_TAC; MATCH_MP_TAC REAL_LE_DIV] THEN
    ASM_REAL_ARITH_TAC;
    ASM_SIMP_TAC[RAT_LEMMA4] THEN
    MP_TAC(SPECL [`&216 * l`; `L / &4`; `a:real`] REAL_LE_LMUL) THEN
    MP_TAC(SPECL [`l - &1`; `L:real`] REAL_LE_MUL) THEN
    ASM_REAL_ARITH_TAC]);;

let ARTIN_RANGE_3_BRUN_TITCHMARSH = prove
 (`?X. !x q. X <= x /\ prime q /\ &q <= sqrt x * log x
             ==> &(CARD {p | prime p /\ &p <= x /\ (p == 1) (mod q)})
                 <= (&24 * x / log x) * inv(&q)`,
  X_CHOOSE_TAC `y:real` (MATCH_MP BRUN_TITCHMARSH (REAL_ARITH `&0 < &1`)) THEN
  EXISTS_TAC `exp(&576 + &32 * (abs y + &1))` THEN
  MAP_EVERY X_GEN_TAC [`x:real`; `q:num`] THEN STRIP_TAC THEN
  MP_TAC(SPECL [`abs y + &1`; `x:real`] ARTIN_RANGE_3_LARGE) THEN
  ASM_REWRITE_TAC[REAL_ARITH `&1 <= abs y + &1`] THEN
  MAP_EVERY ABBREV_TAC [`L = log x`; `s = sqrt x`; `l = log L`] THEN
  STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP PRIME_GE_2) THEN
  SUBGOAL_THEN `&2 <= &q` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[REAL_OF_NUM_LE]; ALL_TAC] THEN
  MP_TAC(SPEC `x:real` FLOOR_POS) THEN
  ANTS_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_TAC `n:num`) THEN
  MP_TAC(SPEC `x:real` FLOOR) THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `!p. &p <= x <=> p <= n` (fun th -> REWRITE_TAC[th]) THENL
   [GEN_TAC THEN MP_TAC(SPECL [`x:real`; `&p:real`] REAL_LE_FLOOR) THEN
    ASM_REWRITE_TAC[INTEGER_CLOSED; REAL_OF_NUM_LE] THEN MESON_TAC[];
    ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`n:num`; `q:num`; `1`]) THEN
  ANTS_TAC THENL
   [CONJ_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
    TRANS_TAC REAL_LE_TRANS `(abs y + &1) * (s * L)` THEN CONJ_TAC THENL
     [TRANS_TAC REAL_LE_TRANS `abs y * &q` THEN CONJ_TAC THENL
       [MATCH_MP_TAC REAL_LE_RMUL THEN REWRITE_TAC[REAL_POS] THEN
        REAL_ARITH_TAC;
        MATCH_MP_TAC REAL_LE_MUL2 THEN ASM_REWRITE_TAC[REAL_POS] THEN
        REAL_ARITH_TAC];
      MP_TAC(SPECL [`s:real`; `s / &2 - (abs y + &1) * L`] REAL_LE_MUL) THEN
      ASM_REAL_ARITH_TAC];
    ALL_TAC] THEN
  MATCH_MP_TAC(REWRITE_RULE[IMP_CONJ_ALT] REAL_LE_TRANS) THEN
  ASM_SIMP_TAC[PHI_PRIME; GSYM REAL_OF_NUM_SUB;
               ARITH_RULE `2 <= q ==> 1 <= q`] THEN
  SUBGOAL_THEN `&0 < &n /\ &0 < &q /\ &0 < L` STRIP_ASSUME_TAC THENL
   [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `L / &4 <= log(&n / &q)` ASSUME_TAC THENL
   [ASM_SIMP_TAC[LOG_DIV] THEN
    MP_TAC(SPECL [`x / &2`; `&n:real`] LOG_MONO_LE_IMP) THEN
    MP_TAC(SPECL [`&q:real`; `s * L:real`] LOG_MONO_LE_IMP) THEN
    MP_TAC(SPECL [`x:real`; `&2`] LOG_DIV) THEN
    MP_TAC LOG_2_BOUNDS THEN ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  TRANS_TAC REAL_LE_TRANS `&3 * x / (&q / &2 * L / &4)` THEN CONJ_TAC THENL
   [REWRITE_TAC[REAL_ARITH `&2 + &1 = &3`] THEN
    MATCH_MP_TAC REAL_LE_LMUL THEN
    CONJ_TAC THENL [REAL_ARITH_TAC; ALL_TAC] THEN
    MATCH_MP_TAC REAL_LE_DIV_BOTH THEN ASM_REWRITE_TAC[REAL_POS] THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC REAL_LT_MUL THEN ASM_REAL_ARITH_TAC;
      MATCH_MP_TAC REAL_LE_MUL2 THEN ASM_REAL_ARITH_TAC];
    MATCH_MP_TAC REAL_EQ_IMP_LE THEN
    MAP_EVERY UNDISCH_TAC [`&0 < &q`; `&0 < L`] THEN
    CONV_TAC REAL_FIELD]);;

let ARTIN_RANGE_3 = prove
 (`?C X. !x. X <= x
             ==> &(CARD {p | prime p /\ &p <= x /\
                             ?q. prime q /\ sqrt x / log x pow 3 < &q /\
                                 &q <= sqrt x * log x /\ (p == 1) (mod q)})
                 <= C * x * log(log x) / log x pow 2`,
  X_CHOOSE_TAC `X:real` ARTIN_RANGE_3_BRUN_TITCHMARSH THEN
  MAP_EVERY EXISTS_TAC [`&5184`; `max X (exp(&608))`] THEN
  X_GEN_TAC `x:real` THEN REWRITE_TAC[REAL_MAX_LE] THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`\q p. prime q /\ (p == 1) (mod q)`; `{p | prime p /\ &p <= x}`;
    `{q | sqrt x / log x pow 3 < &q /\ &q <= sqrt x * log x}`]
   CARD_EXISTS_LE_SUM) THEN
  REWRITE_TAC[FINITE_PRIMES_LE_REAL; FINITE_NUM_INTERVAL; IN_ELIM_THM] THEN
  MATCH_MP_TAC(REAL_ARITH
   `a = a' /\ b <= c ==> a' <= b ==> a <= c`) THEN
  CONJ_TAC THENL
   [AP_TERM_TAC THEN AP_TERM_TAC THEN
    REWRITE_TAC[EXTENSION; IN_ELIM_THM] THEN MESON_TAC[];
    ALL_TAC] THEN
  TRANS_TAC REAL_LE_TRANS
   `sum {q | sqrt x / log x pow 3 < &q /\ &q <= sqrt x * log x}
        (\q. (&24 * x / log x) * (if prime q then inv(&q) else &0))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC SUM_LE THEN REWRITE_TAC[FINITE_NUM_INTERVAL; IN_ELIM_THM] THEN
    X_GEN_TAC `q:num` THEN STRIP_TAC THEN COND_CASES_TAC THEN
    ASM_REWRITE_TAC[EMPTY_GSPEC; CARD_CLAUSES; REAL_MUL_RZERO;
                    REAL_LE_REFL; GSYM CONJ_ASSOC] THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(SPECL [`&1`; `x:real`] ARTIN_RANGE_3_LARGE) THEN
  ASM_REWRITE_TAC[REAL_ARITH `&576 + &32 * &1 = &608`; REAL_LE_REFL] THEN
  STRIP_TAC THEN REWRITE_TAC[SUM_LMUL] THEN
  TRANS_TAC REAL_LE_TRANS
   `(&24 * x / log x) * (&216 * log(log x) / log x)` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC REAL_LE_LMUL THEN ASM_SIMP_TAC[ARTIN_RANGE_3_MERTENS] THEN
    MATCH_MP_TAC REAL_LE_MUL THEN
    CONJ_TAC THENL [REAL_ARITH_TAC; MATCH_MP_TAC REAL_LE_DIV] THEN
    ASM_REAL_ARITH_TAC;
    MATCH_MP_TAC REAL_EQ_IMP_LE THEN
    REWRITE_TAC[real_div; REAL_POW_2; REAL_INV_MUL] THEN REAL_ARITH_TAC]);;

(* ------------------------------------------------------------------------- *)
(* The odd primes p <= x whose index is divisible by some prime              *)
(* q > sqrt(x) log(x): at most x / log(x)^2 for x >= 2.                      *)
(* ------------------------------------------------------------------------- *)

let ARTIN_RANGE_4 = prove
 (`!x. &2 <= x
       ==> &(CARD {p | prime p /\ &p <= x /\ ~(p = 2) /\
                       ?q. prime q /\ sqrt x * log x < &q /\
                           q divides (p - 1) DIV order p 2})
           <= x / log x pow 2`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `&0 < sqrt x /\ &0 < log x` STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL [MATCH_MP_TAC SQRT_POS_LT; MATCH_MP_TAC LOG_POS_LT] THEN
    ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  ABBREV_TAC `J = sqrt x / log x` THEN
  SUBGOAL_THEN `&0 <= J` ASSUME_TAC THENL
   [EXPAND_TAC "J" THEN ASM_SIMP_TAC[REAL_LE_DIV; REAL_LT_IMP_LE];
    ALL_TAC] THEN
  TRANS_TAC REAL_LE_TRANS
   `&(CARD {p | p IN {p | prime p /\ &p <= x} /\
                ?j. j IN {j | 1 <= j /\ &j <= J} /\
                    p divides 2 EXP j - 1})` THEN
  CONJ_TAC THENL
   [REWRITE_TAC[REAL_OF_NUM_LE] THEN MATCH_MP_TAC CARD_SUBSET THEN
    SIMP_TAC[FINITE_RESTRICT; FINITE_PRIMES_LE_REAL] THEN
    REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN X_GEN_TAC `p:num` THEN
    DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
    ASM_REWRITE_TAC[] THEN
    FIRST_X_ASSUM(X_CHOOSE_THEN `q:num` STRIP_ASSUME_TAC) THEN
    EXISTS_TAC `order p 2` THEN
    MP_TAC(SPEC `p:num` ARTIN_ODD) THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    SIMP_TAC[CONG_1_DIVIDES; ORDER] THEN
    ASM_REWRITE_TAC[ARITH_RULE `1 <= n <=> ~(n = 0)`] THEN
    SUBGOAL_THEN `&(order p 2) * &q <= x` ASSUME_TAC THENL
     [TRANS_TAC REAL_LE_TRANS `&p` THEN
      ASM_REWRITE_TAC[REAL_OF_NUM_MUL; REAL_OF_NUM_LE] THEN
      ASM_SMT_TAC[LE_MULT_LCANCEL; DIVIDES_LE;
                  ARITH_RULE `a <= b - 1 ==> a <= b`];
      ALL_TAC] THEN
    EXPAND_TAC "J" THEN ASM_SIMP_TAC[REAL_LE_RDIV_EQ] THEN
    MATCH_MP_TAC REAL_LE_RCANCEL_IMP THEN EXISTS_TAC `sqrt x` THEN
    ASM_REWRITE_TAC[GSYM REAL_POW_2] THEN
    ASM_SIMP_TAC[SQRT_POW_2; REAL_ARITH `&2 <= x ==> &0 <= x`] THEN
    TRANS_TAC REAL_LE_TRANS `&(order p 2) * &q` THEN ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[GSYM REAL_MUL_ASSOC] THEN MATCH_MP_TAC REAL_LE_LMUL THEN
    REWRITE_TAC[REAL_POS] THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  W(MP_TAC o PART_MATCH (lhand o rand) CARD_EXISTS_LE_SUM o lhand o snd) THEN
  REWRITE_TAC[FINITE_PRIMES_LE_REAL; FINITE_NUM_RANGE_LE] THEN
  MATCH_MP_TAC(REWRITE_RULE[IMP_CONJ_ALT] REAL_LE_TRANS) THEN
  TRANS_TAC REAL_LE_TRANS `sum {j | 1 <= j /\ &j <= J} (\j. J)` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC SUM_LE THEN
    REWRITE_TAC[FINITE_NUM_RANGE_LE; IN_ELIM_THM] THEN
    X_GEN_TAC `j:num` THEN STRIP_TAC THEN
    TRANS_TAC REAL_LE_TRANS `&j` THEN ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `1 <= 2 EXP j - 1` ASSUME_TAC THENL
     [MP_TAC(SPEC `j:num` LT_POW2_REFL) THEN ASM_ARITH_TAC; ALL_TAC] THEN
    TRANS_TAC REAL_LE_TRANS
     `&(CARD {p | prime p /\ p divides 2 EXP j - 1})` THEN
    CONJ_TAC THENL
     [REWRITE_TAC[REAL_OF_NUM_LE] THEN MATCH_MP_TAC CARD_SUBSET THEN
      CONJ_TAC THENL
       [SET_TAC[];
        MATCH_MP_TAC FINITE_PRIME_DIVISORS THEN ASM_ARITH_TAC];
      FIRST_ASSUM(MP_TAC o MATCH_MP OMEGA_LE_LOG) THEN
      MATCH_MP_TAC(REWRITE_RULE[IMP_CONJ_ALT] REAL_LE_TRANS) THEN
      SIMP_TAC[REAL_LE_LDIV_EQ; LOG_POS_LT; REAL_ARITH `&1 < &2`;
               GSYM LOG_POW; REAL_ARITH `&0 < &2`] THEN
      MATCH_MP_TAC LOG_MONO_LE_IMP THEN
      REWRITE_TAC[REAL_OF_NUM_POW; REAL_OF_NUM_LE; REAL_OF_NUM_LT] THEN
      ASM_ARITH_TAC];
    SIMP_TAC[SUM_CONST; FINITE_NUM_RANGE_LE] THEN
    TRANS_TAC REAL_LE_TRANS `J * J` THEN CONJ_TAC THENL
     [MATCH_MP_TAC REAL_LE_RMUL THEN ASM_SIMP_TAC[CARD_NUM_LE_REAL];
      EXPAND_TAC "J" THEN REWRITE_TAC[GSYM REAL_POW_2; REAL_POW_DIV] THEN
      ASM_SIMP_TAC[SQRT_POW_2; REAL_ARITH `&2 <= x ==> &0 <= x`;
                   REAL_LE_REFL]]]);;

prioritize_real();;
prioritize_num();;
