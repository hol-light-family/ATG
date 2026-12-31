(* ========================================================================= *)
(* Hooley's sieve for Artin's conjecture on primitive roots, for an integer  *)
(* a as the base: the part that needs neither a number field nor a zeta      *)
(* function.                                                                 *)
(*                                                                           *)
(*   ARTIN_ORDER_INT                                                         *)
(*     |- !p a n. ~(p = 0)                                                   *)
(*                ==> ((a pow n == &1) (mod &p) <=>                          *)
(*                     order p (num_of_int(a rem &p)) divides n)             *)
(*   ARTIN_PRIMITIVE_ROOT_ORDER                                              *)
(*     |- !p a. ~(p = 0)                                                     *)
(*              ==> ((!n. (a pow n == &1) (mod &p) <=>                       *)
(*                        (p - 1) divides n) <=>                             *)
(*                   order p (num_of_int(a rem &p)) = p - 1)                 *)
(*   ARTIN_PRIMITIVE_INDEX                                                   *)
(*     |- !a p. prime p                                                      *)
(*              ==> ((!n. (a pow n == &1) (mod &p) <=>                       *)
(*                        (p - 1) divides n) <=>                             *)
(*                   ~(&p divides a) /\                                      *)
(*                   (p - 1) DIV order p (num_of_int(a rem &p)) = 1)         *)
(*   ARTIN_INDEX                                                             *)
(*     |- !a p k. prime p                                                    *)
(*                ==> ((p == 1) (mod k) /\                                   *)
(*                     (a pow ((p - 1) DIV k) == &1) (mod &p) <=>            *)
(*                     ~(&p divides a) /\                                    *)
(*                     k divides                                             *)
(*                     (p - 1) DIV order p (num_of_int(a rem &p)))           *)
(*   ARTIN_SIEVE_IDENTITY                                                    *)
(*     |- !a m x.                                                            *)
(*          &(CARD {p | prime p /\ &p <= x /\ ~(&p divides a) /\             *)
(*                      !q. prime q /\ q <= m                                *)
(*                          ==> ~(q divides                                  *)
(*                                (p - 1) DIV                                *)
(*                                order p (num_of_int(a rem &p)))}) =        *)
(*          sum {k | k divides primorial m}                                  *)
(*              (\k. mobius k *                                              *)
(*                   &(CARD {p | prime p /\ &p <= x /\                       *)
(*                               (p == 1) (mod k) /\                         *)
(*                               (a pow ((p - 1) DIV k) == &1)               *)
(*                               (mod &p)}))                                 *)
(*   ARTIN_EULER_PRODUCT_GEN                                                 *)
(*     |- !f m. real_multiplicative f                                        *)
(*              ==> sum {k | k divides primorial m} f =                      *)
(*                  product {q | prime q /\ q <= m} (\q. &1 + f q)           *)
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
(*     |- !a x. &2 <= abs a /\ &2 <= x                                       *)
(*              ==> &(CARD {p | prime p /\ &p <= x /\ ~(&p divides a) /\     *)
(*                              ?q. prime q /\ sqrt x * log x < &q /\        *)
(*                                  q divides                                *)
(*                                  (p - 1) DIV                              *)
(*                                  order p (num_of_int(a rem &p))})         *)
(*                  <= log(real_of_int(max a (&1 - a))) / log(&2) *          *)
(*                     x / log x pow 2                                       *)
(*   CARD_EXISTS_LE_SUM                                                      *)
(*     |- !R s t. FINITE s /\ FINITE t                                       *)
(*                ==> &(CARD {p | p IN s /\ ?q. q IN t /\ R q p})            *)
(*                    <= sum t (\q. &(CARD {p | p IN s /\ R q p}))           *)
(*                                                                           *)
(* In the usual notation. Let a be an integer. For a prime p that does not   *)
(* divide a let ord(p) be the order of a in the multiplicative group modulo  *)
(* p, and i(p) = (p - 1) / ord(p) the index of a modulo p. Then a is a       *)
(* primitive root modulo p iff p does not divide a and i(p) = 1, and for     *)
(* k >= 1                                                                    *)
(*   p == 1 (mod k) and a^((p - 1)/k) == 1 (mod p)                           *)
(*   iff  p does not divide a and k | i(p).                                  *)
(* For a real x and a natural number m, the number of the primes p <= x that *)
(* do not divide a and whose index has no prime factor q <= m is the sum,    *)
(* over the divisors k of the product of the primes up to m, of mu(k) times  *)
(* the number of the primes p <= x that satisfy the two congruences for k.   *)
(* The sum of a multiplicative function f over the same k is the product of  *)
(* the numbers 1 + f(q) over the primes q <= m. For                          *)
(* f(k) = mu(k) / (k phi(k)) these are the numbers 1 - 1/(q (q - 1)), whose  *)
(* products decrease to a limit A > 0, Artin's constant 0.3739558..., and    *)
(* exceed it by at most 1/m.                                                 *)
(* Li(x), the integral of 1 / log(t) from 2 to x, is at most 4 x / log(x).   *)
(* For all large x at most C x log(log x) / log(x)^2 primes p <= x are       *)
(* congruent to 1 modulo some prime q with                                   *)
(* sqrt(x) / log(x)^3 < q <= sqrt(x) log(x); and for |a| >= 2 and x >= 2 at  *)
(* most (log M / log 2) x / log(x)^2 primes p <= x that do not divide a have *)
(* an index that is divisible by some prime q > sqrt(x) log(x), where M is   *)
(* the greater of a and 1 - a.                                               *)
(*                                                                           *)
(* E. Artin conjectured in 1927 that an integer a other than -1 and the      *)
(* squares is a primitive root modulo infinitely many primes, and that these *)
(* primes have a density. C. Hooley proved it in 1967, with the error term   *)
(* O(x log(log x) / log(x)^2), from the Riemann hypothesis for the Dedekind  *)
(* zeta functions of the fields Q(zeta_k, a^(1/k)) ("On Artin's conjecture", *)
(* Journal fuer die reine und angewandte Mathematik 225, 209-220; also in    *)
(* his tract Applications of sieve methods to the theory of numbers,         *)
(* Cambridge University Press 1976). The primes p that satisfy the two       *)
(* congruences for k are, but for the divisors of a k, the primes that split *)
(* completely in that field, and the hypothesis counts them with an error of *)
(* the size sqrt(x) log(k x). Hooley sorts the primes q that may divide the  *)
(* index of a modulo p <= x by their size:                                   *)
(* - q <= log(x) / 6. Inclusion and exclusion over the numbers k composed of *)
(*   these q (ARTIN_SIEVE_IDENTITY). If the count for k has the main term    *)
(*   d(k) Li(x), the main terms add up to Li(x) times the sum of the         *)
(*   mu(k) d(k). The sum of a multiplicative function over these k is a      *)
(*   finite product (ARTIN_EULER_PRODUCT_GEN); for a = 2, where              *)
(*   d(k) = 1 / (k phi(k)), it is the product of the 1 - 1/(q (q - 1))       *)
(*   (ARTIN_EULER_PRODUCT_FINITE), which is near A (ARTIN_CONSTANT).         *)
(* - log(x) / 6 < q <= sqrt(x) / log(x)^3. The counts for k = q, added up    *)
(*   (CARD_EXISTS_LE_SUM, ARTIN_LI_LE).                                      *)
(* - sqrt(x) / log(x)^3 < q <= sqrt(x) log(x). Only p == 1 (mod q) is used:  *)
(*   the Brun-Titchmarsh theorem for each q, and the theorem of Mertens for  *)
(*   the sum of the 1/q (ARTIN_RANGE_3). The factor log(log x) of the error  *)
(*   term comes from this range.                                             *)
(* - q > sqrt(x) log(x). The order j of a modulo p is then at most           *)
(*   sqrt(x) / log(x), and p divides a^j - 1, which is not 0 if |a| >= 2     *)
(*   (ARTIN_RANGE_4).                                                        *)
(* (Hooley divides at sqrt(x) / log(x)^2 where sqrt(x) / log(x)^3 stands     *)
(* here; with the cube the second range needs no estimate of Chebyshev's     *)
(* kind for the number of the primes q.) The first two ranges need the count *)
(* of the primes that split completely in a number field; they, and the      *)
(* sieve for a base a, are in Extras/artin_primitive_roots.ml. This file has *)
(* what stands on the library of HOL Light alone. In the statements:         *)
(*                                                                           *)
(* - a is an integer, of the type int, and x a real number; p, q, k, m, n, N *)
(*   are natural numbers, and & embeds the natural numbers in the integers   *)
(*   and in the reals. (a pow n == &1) (mod &p) is the congruence of         *)
(*   integers, (p == 1) (mod k) that of natural numbers, and DIV is the      *)
(*   division of natural numbers. a rem &p is the remainder r of a modulo p, *)
(*   the integer with 0 <= r < p and a == r (mod p), and num_of_int makes it *)
(*   a natural number. order p r (Library/pocklington.ml) is the least       *)
(*   d >= 1 with r^d == 1 (mod p) if r is prime to p, and 0 if not. So       *)
(*   order p (num_of_int(a rem &p)) is the order of a modulo p; it is 0 for  *)
(*   a prime p that divides a, and then the index (p - 1) DIV 0 is 0 too.    *)
(* - "a is a primitive root modulo p" is written with congruences alone:     *)
(*   a^n == 1 (mod p) holds exactly for the multiples n of p - 1. By         *)
(*   ARTIN_PRIMITIVE_ROOT_ORDER it says that the order of a modulo p is      *)
(*   p - 1. For p = 2 it holds exactly if a is odd.                          *)
(* - ARTIN_INDEX holds for k = 0 too: (p == 1) (mod 0) says that p = 1, and  *)
(*   0 divides only 0, so both sides are false.                              *)
(* - For a natural number b as the base, order p (num_of_int(&b rem &p)) is  *)
(*   order p b (ORDER_MOD), the congruence (&b pow n == &1) (mod &p) of      *)
(*   integers is (b EXP n == 1) (mod p) (num_congruent), and "b is a         *)
(*   primitive root modulo p" is order p b = p - 1 (ORDER_UNIQUE_ALT). For   *)
(*   b = 2 a prime p divides b iff p = 2, and the bound of ARTIN_RANGE_4 is  *)
(*   x / log(x)^2.                                                           *)
(* - primorial m (Sieve/bernoulli_primorial.ml) is the product of the primes *)
(*   up to m; its divisors are the squarefree numbers whose prime factors    *)
(*   are all at most m. mobius is the Moebius function with real values      *)
(*   (Library/multiplicative.ml), phi is Euler's function, and               *)
(*   real_multiplicative f says that f(1) = 1 and f(m n) = f(m) f(n) for     *)
(*   coprime m and n.                                                        *)
(* - (s ---> A) sequentially is the convergence of a real sequence           *)
(*   (Multivariate/realanalysis.ml), and                                     *)
(*   real_integral (real_interval[&2,x]) (\t. inv(log t)) is Li(x).          *)
(* - log is the natural logarithm, and real_of_int embeds the integers in    *)
(*   the reals. max a (&1 - a) is a for a >= 2 and |a| + 1 for a <= -2. In   *)
(*   ARTIN_RANGE_3 the constant C is 5184; the bound X comes from the        *)
(*   Brun-Titchmarsh theorem of the library, which holds from a point on     *)
(*   that is not explicit.                                                   *)
(*                                                                           *)
(* The proofs, in the order of the file.                                     *)
(*                                                                           *)
(* The index. Let p be a prime and r the remainder of a modulo p. Then       *)
(* a^n == r^n (mod p), so a^n == 1 (mod p) iff the order of r divides n      *)
(* (ARTIN_ORDER_INT, from ORDER_DIVIDES), and r is prime to p iff p does not *)
(* divide a (ARTIN_SIEVE_COPRIME). If p does not divide a, the order j of r  *)
(* divides p - 1 by Fermat's theorem (ORDER_DIVIDES_PHI), so j i(p) = p - 1  *)
(* and neither factor is 0 (ARTIN_SIEVE_ORDER, ARTIN_ODD). The two           *)
(* congruences for k say that k divides p - 1 and that j divides             *)
(* (p - 1) / k, that is, that k j divides p - 1 = j i(p). If p divides a,    *)
(* then j = 0 and they would say that k * 0 divides p - 1.                   *)
(*                                                                           *)
(* Inclusion and exclusion. Let P = primorial m. For n >= 1 the sum of mu(k) *)
(* over the common divisors k of n and P is the sum over the divisors of     *)
(* gcd(n,P), which is 1 if gcd(n,P) = 1 and 0 if not (DIVISORSUM_MOBIUS).    *)
(* With n = i(p) for a prime p that does not divide a, and with ARTIN_INDEX  *)
(* for each k, this is the statement at one prime (ARTIN_SIEVE_POINT):       *)
(* gcd(i(p),P) = 1 iff no prime q <= m divides i(p)                          *)
(* (PRIME_DIVIDES_PRIMORIAL_EQ). Its sum over the primes p <= x, with the    *)
(* two finite sums exchanged, is ARTIN_SIEVE_IDENTITY.                       *)
(*                                                                           *)
(* The finite product. If f is multiplicative, so is its sum g(n) over the   *)
(* divisors of n (REAL_MULTIPLICATIVE_DIVISORSUM), and g(q) = 1 + f(q) at a  *)
(* prime q (ARTIN_EULER_FACTOR). Induction on m: primorial (m + 1) is        *)
(* primorial m, times m + 1 if m + 1 is prime (PRIMORIAL_CLAUSES), and m + 1 *)
(* is then prime to primorial m; the product of the g(q) changes in the same *)
(* way (ARTIN_EULER_PRODUCT_GEN). f(k) = mu(k) / (k phi(k)) is               *)
(* multiplicative and 1 + f(q) = 1 - 1/(q (q - 1))                           *)
(* (ARTIN_EULER_PRODUCT_FINITE).                                             *)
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
(* The fourth range. Let |a| >= 2, let p <= x be a prime that does not       *)
(* divide a, q > s L a prime that divides i(p), and j the order of a modulo  *)
(* p. Then j q <= j i(p) = p - 1 < x, so j <= J = s / L, and p divides       *)
(* a^j - 1 (ARTIN_ORDER_INT). Let M be the greater of a and 1 - a: it is a   *)
(* for a >= 2 and |a| + 1 for a <= -2. The number a^j - 1 is not 0, as       *)
(* |a|^j >= 2, and its absolute value is at most M^j: for a <= -2 it is at   *)
(* most |a|^j + 1 <= (|a| + 1)^j (induction on j). So a^j - 1 has at most    *)
(* log(M^j) / log 2 <= J log M / log 2 prime factors (OMEGA_LE_LOG), and     *)
(* there are at most J numbers j from 1 to J (CARD_NUM_LE_REAL): by the      *)
(* union bound at most (log M / log 2) J^2 = (log M / log 2) x / L^2 primes  *)
(* p.                                                                        *)
(*                                                                           *)
(* Lemmas:                                                                   *)
(*   ARTIN_SIEVE_COPRIME              the remainder of a modulo a prime p is *)
(*                                    prime to p iff p does not divide a     *)
(*   ARTIN_SIEVE_ORDER                the order of a number r prime to a     *)
(*                                    prime p and (p - 1) / order are not 0, *)
(*                                    and their product is p - 1             *)
(*   ARTIN_ODD                        the order and the index of a modulo a  *)
(*                                    prime p that does not divide a are not *)
(*                                    0, and their product is p - 1          *)
(*   ARTIN_PRIMORIAL                  primorial m is not 0 and has finitely  *)
(*                                    many divisors                          *)
(*   ARTIN_PRIMORIAL_SQUAREFREE       primorial m is squarefree              *)
(*   ARTIN_MOBIUS_POINT               the sum of mu over the common divisors *)
(*                                    of two numbers                         *)
(*   ARTIN_SIEVE_POINT                inclusion and exclusion at one prime p *)
(*   ARTIN_MOBIUS_PHI_MULTIPLICATIVE  mu(k) / (k phi(k)) is multiplicative   *)
(*   ARTIN_EULER_FACTOR               the sum of a multiplicative function   *)
(*                                    over the divisors of a prime           *)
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
(* MOBIUS_PRIME, MOBIUS_1, and in its load PRODUCT_EQ),                      *)
(* Library/pocklington.ml (order, ORDER_DIVIDES, ORDER_DIVIDES_PHI,          *)
(* ORDER_EQ_0, phi, PHI_PRIME, PHI_MULTIPLICATIVE, PHI_1, CONG_1_DIVIDES_EQ, *)
(* PRIME_CONV, squarefree, SQUAREFREE_NPRODUCT, PRIME_IMP_SQUAREFREE),       *)
(* Library/prime.ml (PRIME_COPRIME_EQ, COPRIME_PRIME_EQ,                     *)
(* DISTINCT_PRIME_COPRIME, PRIME_GE_2, PRIME_IMP_NZ, PRIME_0, PRIME_1,       *)
(* PRIME_2, COPRIME_GCD, GCD_SYM, GCD_ZERO, DIVIDES_GCD, DIVIDES_LMUL2_EQ,   *)
(* DIVIDES_ZERO, DIVIDES_1, DIVIDES_REFL, DIVIDES_TRANS,                     *)
(* FINITE_DIVISORS_EQ), Library/integer.ml (INT_OF_NUM_OF_INT_REM,           *)
(* INT_CONG_POW), Library/floor.ml (FLOOR, FLOOR_POS, REAL_LE_FLOOR,         *)
(* INTEGER_CLOSED), Multivariate/realanalysis.ml (REAL_INTEGRAL_COMBINE,     *)
(* REAL_INTEGRAL_UBOUND, REAL_INTEGRAL_POS, REAL_INTEGRABLE_CONTINUOUS,      *)
(* REAL_CONTINUOUS_ON_INV, REAL_CONTINUOUS_ON_LOG,                           *)
(* CONVERGENT_REAL_BOUNDED_MONOTONE, REALLIM_UBOUND, REALLIM_LBOUND, and in  *)
(* its load EVENTUALLY_SEQUENTIALLY, TRIVIAL_LIMIT_SEQUENTIALLY,             *)
(* IN_REAL_INTERVAL) and Multivariate/transcendentals.ml (log, LOG_MUL,      *)
(* LOG_DIV, LOG_POW, LOG_SQRT, LOG_EXP, LOG_LE, LOG_LE_STRONG, LOG_MONO_LE,  *)
(* LOG_MONO_LE_IMP, LOG_POS, LOG_POS_LT, REAL_EXP_LE_X, REAL_EXP_POS_LT).    *)
(* Priority: real.                                                           *)
(* ========================================================================= *)

type_invention_error := false;;
needs "Library/floor.ml";;
needs "Library/integer.ml";;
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
(* The order and the index of an integer a modulo p. The order is that of    *)
(* the remainder of a, order p (num_of_int(a rem &p)), and the index is      *)
(* (p - 1) DIV order p (num_of_int(a rem &p)).                               *)
(*                                                                           *)
(* ARTIN_ORDER_INT: for p >= 1, a^n == 1 (mod p) iff the order divides n.    *)
(* ARTIN_PRIMITIVE_ROOT_ORDER: for p >= 1, a^n == 1 (mod p) holds exactly    *)
(* for the multiples n of p - 1 iff the order is p - 1.                      *)
(* ARTIN_SIEVE_COPRIME: for a prime p the remainder of a is prime to p iff p *)
(* does not divide a.                                                        *)
(* ARTIN_SIEVE_ORDER: for a prime p and a natural number r prime to p the    *)
(* order of r and the number (p - 1) DIV order p r are not 0, and their      *)
(* product is p - 1.                                                         *)
(* ARTIN_ODD: for a prime p that does not divide a the order and the index   *)
(* are not 0, and their product is p - 1.                                    *)
(* ARTIN_PRIMITIVE_INDEX: a is a primitive root modulo a prime p iff p does  *)
(* not divide a and the index is 1.                                          *)
(* ARTIN_INDEX: p == 1 (mod k) and a^((p - 1)/k) == 1 (mod p) iff p does not *)
(* divide a and k divides the index (for k = 0 both sides are false).        *)
(* ------------------------------------------------------------------------- *)

let ARTIN_ORDER_INT = prove
 (`!p a n. ~(p = 0)
           ==> (((a:int) pow n == &1) (mod &p) <=>
                order p (num_of_int(a rem &p)) divides n)`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[GSYM ORDER_DIVIDES; num_congruent; GSYM INT_OF_NUM_POW] THEN
  ASM_SIMP_TAC[INT_OF_NUM_OF_INT_REM] THEN
  MATCH_MP_TAC(INTEGER_RULE
   `(x:int == y) (mod n) ==> ((x == &1) (mod n) <=> (y == &1) (mod n))`) THEN
  MATCH_MP_TAC INT_CONG_POW THEN REWRITE_TAC[INT_CONG_RREM] THEN
  CONV_TAC INTEGER_RULE);;

let ARTIN_PRIMITIVE_ROOT_ORDER = prove
 (`!p a. ~(p = 0)
         ==> ((!n. ((a:int) pow n == &1) (mod &p) <=> (p - 1) divides n) <=>
              order p (num_of_int(a rem &p)) = p - 1)`,
  SIMP_TAC[ARTIN_ORDER_INT] THEN
  MESON_TAC[DIVIDES_REFL; DIVIDES_ANTISYM; DIVIDES_TRANS]);;

let ARTIN_SIEVE_COPRIME = prove
 (`!a p. prime p
         ==> (coprime(p,num_of_int(a rem &p)) <=> ~((&p:int) divides a))`,
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[PRIME_COPRIME_EQ] THEN AP_TERM_TAC THEN
  REWRITE_TAC[num_divides] THEN
  ASM_SIMP_TAC[INT_OF_NUM_OF_INT_REM; PRIME_IMP_NZ] THEN
  REWRITE_TAC[GSYM INT_REM_EQ_0; INT_REM_REM]);;

let ARTIN_SIEVE_ORDER = prove
 (`!p r. prime p /\ coprime(p,r)
         ==> ~(order p r = 0) /\
             order p r * ((p - 1) DIV order p r) = p - 1 /\
             ~((p - 1) DIV order p r = 0)`,
  SMT_TAC[ORDER_DIVIDES_PHI; PHI_PRIME; ORDER_EQ_0; PRIME_GE_2;
          DIVIDES_DIV_MULT; MULT_SYM]);;

let ARTIN_ODD = prove
 (`!a p. prime p /\ ~(&p divides a)
         ==> ~(order p (num_of_int(a rem &p)) = 0) /\
             order p (num_of_int(a rem &p)) *
             ((p - 1) DIV order p (num_of_int(a rem &p))) = p - 1 /\
             ~((p - 1) DIV order p (num_of_int(a rem &p)) = 0)`,
  MESON_TAC[ARTIN_SIEVE_ORDER; ARTIN_SIEVE_COPRIME]);;

let ARTIN_PRIMITIVE_INDEX = prove
 (`!a p. prime p
         ==> ((!n. ((a:int) pow n == &1) (mod &p) <=> (p - 1) divides n) <=>
              ~(&p divides a) /\
              (p - 1) DIV order p (num_of_int(a rem &p)) = 1)`,
  SIMP_TAC[ARTIN_PRIMITIVE_ROOT_ORDER; PRIME_IMP_NZ;
           GSYM ARTIN_SIEVE_COPRIME] THEN
  SMT_TAC[ARTIN_SIEVE_ORDER; ORDER_EQ_0; PRIME_GE_2]);;

let ARTIN_INDEX = prove
 (`!a p k. prime p
           ==> ((p == 1) (mod k) /\
                ((a:int) pow ((p - 1) DIV k) == &1) (mod &p) <=>
                ~(&p divides a) /\
                k divides (p - 1) DIV order p (num_of_int(a rem &p)))`,
  SIMP_TAC[ARTIN_ORDER_INT; PRIME_IMP_NZ] THEN
  SMT_TAC[CONG_1_DIVIDES_EQ; PRIME_IMP_NZ; DIVIDES_DIVIDES_DIV_EQ;
          ORDER_EQ_0; DIVIDES_ZERO; ARTIN_ODD; ARTIN_SIEVE_COPRIME;
          DIVIDES_LMUL2_EQ; MULT_SYM; PRIME_GE_2]);;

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
(* ARTIN_PRIMORIAL_SQUAREFREE: primorial m is squarefree.                    *)
(* ARTIN_MOBIUS_POINT: for n and P not 0 the sum of mobius k over the common *)
(* divisors k of n and P is 1 if n and P are coprime, and 0 if not.          *)
(* ARTIN_SIEVE_POINT: for a prime p, the sum of mobius k over the divisors k *)
(* of primorial m for which p satisfies the two congruences is 1 if p does   *)
(* not divide a and no prime q <= m divides the index of a modulo p, and 0   *)
(* if not.                                                                   *)
(* ARTIN_SIEVE_IDENTITY: the sum of this over the primes p <= x.             *)
(* ------------------------------------------------------------------------- *)

let ARTIN_PRIMORIAL = prove
 (`!m. FINITE {q | prime q /\ q <= m} /\
       ~(primorial m = 0) /\
       FINITE {k | k divides primorial m}`,
  REWRITE_TAC[FINITE_DIVISORS_EQ; PRIMORIAL_NZ; FINITE_PRIMORIAL_PRIMES]);;

let ARTIN_PRIMORIAL_SQUAREFREE = prove
 (`!m. squarefree(primorial m)`,
  SIMP_TAC[primorial; SQUAREFREE_NPRODUCT; FINITE_PRIMORIAL_PRIMES;
           pairwise; IN_ELIM_THM] THEN
  MESON_TAC[DISTINCT_PRIME_COPRIME; PRIME_IMP_SQUAREFREE]);;

let ARTIN_MOBIUS_POINT = prove
 (`!n P. ~(n = 0) /\ ~(P = 0)
         ==> sum {k | k divides P}
                 (\k. if k divides n then mobius k else &0) =
             if coprime(n,P) then &1 else &0`,
  REWRITE_TAC[GSYM SUM_RESTRICT_SET; IN_ELIM_THM; GSYM DIVIDES_GCD] THEN
  SMT_TAC[DIVISORSUM_MOBIUS; ETA_AX; GCD_ZERO; COPRIME_GCD; GCD_SYM]);;

let ARTIN_SIEVE_POINT = prove
 (`!a m p. prime p
           ==> sum {k | k divides primorial m}
                   (\k. if (p == 1) (mod k) /\
                           ((a:int) pow ((p - 1) DIV k) == &1) (mod &p)
                        then mobius k else &0) =
               if ~(&p divides a) /\
                  (!q. prime q /\ q <= m
                       ==> ~(q divides
                             (p - 1) DIV order p (num_of_int(a rem &p))))
               then &1 else &0`,
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[ARTIN_INDEX] THEN
  ASM_CASES_TAC `(&p:int) divides a` THEN ASM_REWRITE_TAC[SUM_0] THEN
  MP_TAC(SPECL [`a:int`; `p:num`] ARTIN_ODD) THEN ASM_REWRITE_TAC[] THEN
  STRIP_TAC THEN ASM_SIMP_TAC[ARTIN_MOBIUS_POINT; PRIMORIAL_NZ] THEN
  AP_THM_TAC THEN AP_THM_TAC THEN AP_TERM_TAC THEN
  SMT_TAC[COPRIME_PRIME_EQ; PRIME_DIVIDES_PRIMORIAL_EQ]);;

let ARTIN_SIEVE_IDENTITY = prove
 (`!a m x.
        &(CARD {p | prime p /\ &p <= x /\ ~(&p divides a) /\
                    !q. prime q /\ q <= m
                        ==> ~(q divides
                              (p - 1) DIV order p (num_of_int(a rem &p)))}) =
        sum {k | k divides primorial m}
            (\k. mobius k *
                 &(CARD {p | prime p /\ &p <= x /\ (p == 1) (mod k) /\
                             ((a:int) pow ((p - 1) DIV k) == &1) (mod &p)}))`,
  REPEAT GEN_TAC THEN
  TRANS_TAC EQ_TRANS
   `sum {p | prime p /\ &p <= x}
        (\p. sum {k | k divides primorial m}
                 (\k. if (p == 1) (mod k) /\
                         ((a:int) pow ((p - 1) DIV k) == &1) (mod &p)
                      then mobius k else &0))` THEN
  CONJ_TAC THENL
   [TRANS_TAC EQ_TRANS
     `sum {p | prime p /\ &p <= x}
          (\p. if ~((&p:int) divides a) /\
                  (!q. prime q /\ q <= m
                       ==> ~(q divides
                             (p - 1) DIV order p (num_of_int(a rem &p))))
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
(* ARTIN_EULER_FACTOR: the sum of a multiplicative function f over the       *)
(* divisors 1 and q of a prime q is 1 + f(q).                                *)
(* ARTIN_PRODUCT_PRIMES_CLAUSES: a product over the primes up to N + 1 is    *)
(* the product over the primes up to N, times the factor at N + 1 if N + 1   *)
(* is prime.                                                                 *)
(* ARTIN_EULER_PRODUCT_GEN: the sum of a multiplicative function f over the  *)
(* divisors of primorial m is the product of the 1 + f(q) over the primes    *)
(* q <= m; by induction on m.                                                *)
(* ARTIN_EULER_PRODUCT_FINITE: the case f(k) = mobius k / (k phi(k)), where  *)
(* 1 + f(q) = 1 - 1/(q (q - 1)).                                             *)
(* ------------------------------------------------------------------------- *)

let ARTIN_MOBIUS_PHI_MULTIPLICATIVE = prove
 (`real_multiplicative (\k. mobius k / (&k * &(phi k)))`,
  REWRITE_TAC[real_multiplicative; MOBIUS_1; PHI_1] THEN
  CONJ_TAC THENL [CONV_TAC REAL_RAT_REDUCE_CONV; ALL_TAC] THEN
  SIMP_TAC[MOBIUS_MULT; PHI_MULTIPLICATIVE; GSYM REAL_OF_NUM_MUL] THEN
  REWRITE_TAC[real_div; REAL_INV_MUL] THEN REAL_ARITH_TAC);;

let ARTIN_EULER_FACTOR = prove
 (`!f q. real_multiplicative f /\ prime q
         ==> sum {k | k divides q} f = &1 + f q`,
  REWRITE_TAC[real_multiplicative] THEN REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP PRIME_GE_2) THEN
  SUBGOAL_THEN `{k | k divides q} = {1,q}` SUBST1_TAC THENL
   [REWRITE_TAC[EXTENSION; IN_ELIM_THM; IN_INSERT; NOT_IN_EMPTY] THEN
    ASM_MESON_TAC[prime; DIVIDES_REFL; DIVIDES_1];
    ALL_TAC] THEN
  SIMP_TAC[SUM_CLAUSES; FINITE_INSERT; FINITE_EMPTY; IN_SING;
           NOT_IN_EMPTY] THEN
  ASM_SIMP_TAC[ARITH_RULE `2 <= q ==> ~(1 = q)`] THEN REAL_ARITH_TAC);;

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

let ARTIN_EULER_PRODUCT_GEN = prove
 (`!f m. real_multiplicative f
         ==> sum {k | k divides primorial m} f =
             product {q | prime q /\ q <= m} (\q. &1 + f q)`,
  GEN_TAC THEN REWRITE_TAC[RIGHT_FORALL_IMP_THM] THEN DISCH_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP REAL_MULTIPLICATIVE_DIVISORSUM) THEN
  REWRITE_TAC[real_multiplicative] THEN STRIP_TAC THEN
  INDUCT_TAC THEN
  ASM_REWRITE_TAC[PRIMORIAL_CLAUSES; ARTIN_PRODUCT_PRIMES_CLAUSES] THEN
  COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN
  FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN
  ASM_SIMP_TAC[GSYM ARTIN_EULER_FACTOR] THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN
  ASM_SIMP_TAC[PRIME_COPRIME_EQ; PRIME_DIVIDES_PRIMORIAL_EQ] THEN ARITH_TAC);;

let ARTIN_EULER_PRODUCT_FINITE = prove
 (`!m. sum {k | k divides primorial m} (\k. mobius k / (&k * &(phi k))) =
       product {q | prime q /\ q <= m} (\q. &1 - inv(&q * (&q - &1)))`,
  GEN_TAC THEN
  SIMP_TAC[ARTIN_EULER_PRODUCT_GEN; ARTIN_MOBIUS_PHI_MULTIPLICATIVE] THEN
  MATCH_MP_TAC PRODUCT_EQ THEN REWRITE_TAC[IN_ELIM_THM] THEN
  X_GEN_TAC `q:num` THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP PRIME_GE_2) THEN
  ASM_SIMP_TAC[MOBIUS_PRIME; PHI_PRIME; GSYM REAL_OF_NUM_SUB;
               ARITH_RULE `2 <= q ==> 1 <= q`] THEN
  REWRITE_TAC[real_div; REAL_MUL_LID] THEN REAL_ARITH_TAC);;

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
(* The primes p <= x that do not divide a and whose index is divisible by    *)
(* some prime q > sqrt(x) log(x), for |a| >= 2: at most                      *)
(* (log M / log 2) x / log(x)^2, where M = max a (1 - a) is a for a >= 2 and *)
(* |a| + 1 for a <= -2. The lemma: for j >= 1 the number a^j - 1 is not 0    *)
(* and at most M^j in absolute value, as c^j + 1 <= (c + 1)^j for c >= 2.    *)
(* ------------------------------------------------------------------------- *)

let ARTIN_RANGE_4 = prove
 (`!a x. &2 <= abs a /\ &2 <= x
         ==> &(CARD {p | prime p /\ &p <= x /\ ~(&p divides a) /\
                         ?q. prime q /\ sqrt x * log x < &q /\
                             q divides
                             (p - 1) DIV order p (num_of_int(a rem &p))})
             <= log(real_of_int(max a (&1 - a))) / log(&2) *
                x / log x pow 2`,
  let lemma = prove
   (`!a:int j. &2 <= abs a /\ ~(j = 0)
               ==> &1 <= abs(a pow j - &1) /\
                   abs(a pow j - &1) <= max a (&1 - a) pow j`,
    let th = prove
     (`!c:int. &2 <= c
               ==> !n. &2 <= c pow (SUC n) /\
                       c pow (SUC n) + &1 <= (c + &1) pow (SUC n)`,
      GEN_TAC THEN DISCH_TAC THEN INDUCT_TAC THENL
       [REWRITE_TAC[INT_POW; INT_MUL_RID] THEN ASM_INT_ARITH_TAC;
        ONCE_REWRITE_TAC[INT_POW] THEN POP_ASSUM MP_TAC THEN
        SPEC_TAC(`(c + &1:int) pow SUC n`,`r:int`) THEN
        SPEC_TAC(`(c:int) pow SUC n`,`p:int`) THEN REPEAT STRIP_TAC THENL
         [MP_TAC(SPECL [`&2:int`; `c:int`; `&2:int`; `p:int`] INT_LE_MUL2);
          MP_TAC(SPECL [`c + &1:int`; `p + &1:int`; `r:int`] INT_LE_LMUL)] THEN
        ASM_INT_ARITH_TAC]) in
    GEN_TAC THEN MATCH_MP_TAC num_INDUCTION THEN REWRITE_TAC[NOT_SUC] THEN
    X_GEN_TAC `n:num` THEN DISCH_THEN(K ALL_TAC) THEN DISCH_TAC THEN
    FIRST_ASSUM(MP_TAC o SPEC `n:num` o MATCH_MP th) THEN
    REWRITE_TAC[GSYM INT_ABS_POW] THEN
    DISJ_CASES_TAC(INT_ARITH `&0 <= a \/ a:int < &0`) THENL
     [SUBGOAL_THEN `max a (&1 - a):int = a /\ &0 <= a pow SUC n`
      STRIP_ASSUME_TAC THENL
       [ASM_SIMP_TAC[INT_POW_LE] THEN ASM_INT_ARITH_TAC;
        ASM_REWRITE_TAC[] THEN POP_ASSUM MP_TAC THEN
        SPEC_TAC(`(a:int) pow SUC n`,`y:int`) THEN INT_ARITH_TAC];
      SUBGOAL_THEN `max a (&1 - a):int = abs a + &1` SUBST1_TAC THENL
       [ASM_INT_ARITH_TAC;
        SPEC_TAC(`(abs a + &1:int) pow SUC n`,`z:int`) THEN
        SPEC_TAC(`(a:int) pow SUC n`,`y:int`) THEN INT_ARITH_TAC]]) in
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `&0 < sqrt x /\ &0 < log x` STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL [MATCH_MP_TAC SQRT_POS_LT; MATCH_MP_TAC LOG_POS_LT] THEN
    ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  ABBREV_TAC `J = sqrt x / log x` THEN
  SUBGOAL_THEN `&0 <= J` ASSUME_TAC THENL
   [EXPAND_TAC "J" THEN ASM_SIMP_TAC[REAL_LE_DIV; REAL_LT_IMP_LE];
    ALL_TAC] THEN
  SUBGOAL_THEN `&1 <= real_of_int(max a (&1 - a))` ASSUME_TAC THENL
   [REWRITE_TAC[GSYM int_of_num_th; GSYM int_le] THEN ASM_INT_ARITH_TAC;
    ALL_TAC] THEN
  ABBREV_TAC `c = log(real_of_int(max a (&1 - a))) / log(&2)` THEN
  SUBGOAL_THEN `&0 <= c` ASSUME_TAC THENL
   [EXPAND_TAC "c" THEN MATCH_MP_TAC REAL_LE_DIV THEN CONJ_TAC THEN
    MATCH_MP_TAC LOG_POS THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!j. 1 <= j
        ==> FINITE {p | prime p /\ (&p:int) divides a pow j - &1} /\
            &(CARD {p | prime p /\ (&p:int) divides a pow j - &1}) <= &j * c`
  ASSUME_TAC THENL
   [X_GEN_TAC `j:num` THEN DISCH_TAC THEN
    MP_TAC(SPECL [`a:int`; `j:num`] lemma) THEN ASM_SIMP_TAC[LE_1] THEN
    ABBREV_TAC `N = num_of_int(abs(a pow j - &1))` THEN
    SUBGOAL_THEN `(&N:int) = abs(a pow j - &1)` ASSUME_TAC THENL
     [EXPAND_TAC "N" THEN MATCH_MP_TAC INT_OF_NUM_OF_INT THEN
      REWRITE_TAC[INT_ABS_POS];
      ALL_TAC] THEN
    SUBGOAL_THEN `!p. (&p:int) divides a pow j - &1 <=> p divides N`
     (fun th -> REWRITE_TAC[th]) THENL
     [ASM_REWRITE_TAC[num_divides; INT_DIVIDES_RABS]; ALL_TAC] THEN
    FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN
    REWRITE_TAC[int_le; int_of_num_th; int_pow_th; REAL_OF_NUM_LE] THEN
    STRIP_TAC THEN CONJ_TAC THENL
     [MATCH_MP_TAC FINITE_PRIME_DIVISORS THEN ASM_ARITH_TAC; ALL_TAC] THEN
    TRANS_TAC REAL_LE_TRANS `log(&N) / log(&2)` THEN
    ASM_SIMP_TAC[OMEGA_LE_LOG] THEN EXPAND_TAC "c" THEN
    REWRITE_TAC[real_div; REAL_MUL_ASSOC] THEN MATCH_MP_TAC REAL_LE_RMUL THEN
    CONJ_TAC THENL
     [TRANS_TAC REAL_LE_TRANS `log(real_of_int(max a (&1 - a)) pow j)` THEN
      CONJ_TAC THENL
       [MATCH_MP_TAC LOG_MONO_LE_IMP THEN
        ASM_REWRITE_TAC[REAL_OF_NUM_LT] THEN ASM_ARITH_TAC;
        MATCH_MP_TAC REAL_EQ_IMP_LE THEN MATCH_MP_TAC LOG_POW THEN
        ASM_REAL_ARITH_TAC];
      REWRITE_TAC[REAL_LE_INV_EQ] THEN MATCH_MP_TAC LOG_POS THEN
      REAL_ARITH_TAC];
    ALL_TAC] THEN
  TRANS_TAC REAL_LE_TRANS
   `&(CARD {p | p IN {p | prime p /\ &p <= x} /\
                ?j. j IN {j | 1 <= j /\ &j <= J} /\
                    (&p:int) divides a pow j - &1})` THEN
  CONJ_TAC THENL
   [REWRITE_TAC[REAL_OF_NUM_LE] THEN MATCH_MP_TAC CARD_SUBSET THEN
    SIMP_TAC[FINITE_RESTRICT; FINITE_PRIMES_LE_REAL] THEN
    REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN X_GEN_TAC `p:num` THEN
    DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
    ASM_REWRITE_TAC[] THEN
    FIRST_X_ASSUM(X_CHOOSE_THEN `q:num` STRIP_ASSUME_TAC) THEN
    MP_TAC(SPECL [`a:int`; `p:num`] ARTIN_ODD) THEN ASM_REWRITE_TAC[] THEN
    ABBREV_TAC `j = order p (num_of_int(a rem &p))` THEN STRIP_TAC THEN
    EXISTS_TAC `j:num` THEN
    REWRITE_TAC[INTEGER_RULE
     `!d z:int. d divides z - &1 <=> (z == &1) (mod d)`] THEN
    ASM_SIMP_TAC[ARTIN_ORDER_INT; PRIME_IMP_NZ; DIVIDES_REFL; LE_1] THEN
    SUBGOAL_THEN `&j * &q <= x` ASSUME_TAC THENL
     [TRANS_TAC REAL_LE_TRANS `&p` THEN
      ASM_REWRITE_TAC[REAL_OF_NUM_MUL; REAL_OF_NUM_LE] THEN
      ASM_SMT_TAC[LE_MULT_LCANCEL; DIVIDES_LE;
                  ARITH_RULE `m <= n - 1 ==> m <= n`];
      ALL_TAC] THEN
    EXPAND_TAC "J" THEN ASM_SIMP_TAC[REAL_LE_RDIV_EQ] THEN
    MATCH_MP_TAC REAL_LE_RCANCEL_IMP THEN EXISTS_TAC `sqrt x` THEN
    ASM_REWRITE_TAC[GSYM REAL_POW_2] THEN
    ASM_SIMP_TAC[SQRT_POW_2; REAL_ARITH `&2 <= x ==> &0 <= x`] THEN
    TRANS_TAC REAL_LE_TRANS `&j * &q` THEN ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[GSYM REAL_MUL_ASSOC] THEN MATCH_MP_TAC REAL_LE_LMUL THEN
    REWRITE_TAC[REAL_POS] THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  W(MP_TAC o PART_MATCH (lhand o rand) CARD_EXISTS_LE_SUM o lhand o snd) THEN
  REWRITE_TAC[FINITE_PRIMES_LE_REAL; FINITE_NUM_RANGE_LE] THEN
  MATCH_MP_TAC(REWRITE_RULE[IMP_CONJ_ALT] REAL_LE_TRANS) THEN
  TRANS_TAC REAL_LE_TRANS `sum {j | 1 <= j /\ &j <= J} (\j. J * c)` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC SUM_LE THEN
    REWRITE_TAC[FINITE_NUM_RANGE_LE; IN_ELIM_THM] THEN
    X_GEN_TAC `j:num` THEN STRIP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `j:num`) THEN ASM_REWRITE_TAC[] THEN
    STRIP_TAC THEN TRANS_TAC REAL_LE_TRANS `&j * c` THEN CONJ_TAC THENL
     [TRANS_TAC REAL_LE_TRANS
       `&(CARD {p | prime p /\ (&p:int) divides a pow j - &1})` THEN
      ASM_REWRITE_TAC[REAL_OF_NUM_LE] THEN MATCH_MP_TAC CARD_SUBSET THEN
      ASM_REWRITE_TAC[] THEN SET_TAC[];
      MATCH_MP_TAC REAL_LE_RMUL THEN ASM_REWRITE_TAC[]];
    SIMP_TAC[SUM_CONST; FINITE_NUM_RANGE_LE] THEN
    TRANS_TAC REAL_LE_TRANS `J * J * c` THEN CONJ_TAC THENL
     [MATCH_MP_TAC REAL_LE_RMUL THEN
      ASM_SIMP_TAC[CARD_NUM_LE_REAL; REAL_LE_MUL];
      REWRITE_TAC[REAL_ARITH `j * j * c = c * j pow 2`] THEN
      EXPAND_TAC "J" THEN REWRITE_TAC[REAL_POW_DIV] THEN
      ASM_SIMP_TAC[SQRT_POW_2; REAL_ARITH `&2 <= x ==> &0 <= x`;
                   REAL_LE_REFL]]]);;

prioritize_real();;
prioritize_num();;
