(* ========================================================================= *)
(* Artin's conjecture on primitive roots, after Hooley: the sieve for an     *)
(* integer a as the base, and the theorem for the number 2. The number of    *)
(* the primes p <= x that have 2 as a primitive root is                      *)
(* A Li(x) + O(x log(log x) / log(x)^2), where A is Artin's constant.        *)
(*                                                                           *)
(*   ARTIN_PRIMITIVE_ROOT_2_HOOLEY                                           *)
(*     |- ?A C. &0 < A /\                                                    *)
(*              ((\N. product {q | prime q /\ q <= N}                        *)
(*                            (\q. &1 - inv(&q * (&q - &1)))) ---> A)        *)
(*              sequentially /\                                              *)
(*              !x. &3 <= x                                                  *)
(*                  ==> abs(&(CARD {p | prime p /\ &p <= x /\                *)
(*                                      order p 2 = p - 1}) -                *)
(*                          A * real_integral (real_interval[&2,x])          *)
(*                                            (\t. inv(log t)))              *)
(*                      <= C * x * log(log x) / log x pow 2                  *)
(*   ARTIN_PRIMITIVE_ROOT_2                                                  *)
(*     |- ?A. &0 < A /\                                                      *)
(*            ((\N. product {q | prime q /\ q <= N}                          *)
(*                          (\q. &1 - inv(&q * (&q - &1)))) ---> A)          *)
(*            sequentially /\                                                *)
(*            ((\n. &(CARD {p | prime p /\ p <= n /\ order p 2 = p - 1}) *   *)
(*                  log(&n) / &n) ---> A) sequentially                       *)
(*   ARTIN_PRIMITIVE_ROOT_2_INFINITE                                         *)
(*     |- INFINITE {p | prime p /\ order p 2 = p - 1}                        *)
(*   ARTIN_HOOLEY_SIEVE                                                      *)
(*     |- !a d A.                                                            *)
(*          &2 <= abs a /\                                                   *)
(*          (?C. !k x. squarefree k /\ &2 <= x                               *)
(*                     ==> abs(&(CARD {p | prime p /\ &p <= x /\             *)
(*                                         (p == 1) (mod k) /\               *)
(*                                         (a pow ((p - 1) DIV k) == &1)     *)
(*                                         (mod &p)}) -                      *)
(*                             d k * real_integral (real_interval[&2,x])     *)
(*                                                 (\t. inv(log t)))         *)
(*                         <= C * sqrt x * log(&k * x)) /\                   *)
(*          (?B. !q. prime q ==> d q <= B / &q pow 2) /\                     *)
(*          (?B m0. !m. m0 <= m                                              *)
(*                      ==> abs(sum {k | k divides primorial m}              *)
(*                                  (\k. mobius k * d k) - A) <= B / &m)     *)
(*          ==> ?C. !x. &3 <= x                                              *)
(*                      ==> abs(&(CARD {p | prime p /\ &p <= x /\            *)
(*                                          !n. (a pow n == &1) (mod &p) <=> *)
(*                                              (p - 1) divides n}) -        *)
(*                              A * real_integral (real_interval[&2,x])      *)
(*                                                (\t. inv(log t)))          *)
(*                          <= C * x * log(log x) / log x pow 2              *)
(*   ARTIN_DENSITY_LIMIT_GENERAL                                             *)
(*     |- !P A E.                                                            *)
(*          (!x. &3 <= x                                                     *)
(*               ==> abs(&(CARD {p | prime p /\ &p <= x /\ P p}) -           *)
(*                       A * real_integral (real_interval[&2,x])             *)
(*                                         (\t. inv(log t)))                 *)
(*                   <= E x) /\                                              *)
(*          ((\n. E(&n) * log(&n) / &n) ---> &0) sequentially                *)
(*          ==> ((\n. &(CARD {p | prime p /\ p <= n /\ P p}) *               *)
(*                    log(&n) / &n) ---> A) sequentially /\                  *)
(*              ((\n. &(CARD {p | prime p /\ p <= n /\ P p}) /               *)
(*                    &(CARD {p | prime p /\ p <= n})) ---> A) sequentially  *)
(*   ARTIN_DENSITY_LIMIT                                                     *)
(*     |- !a A. (?C. !x. &3 <= x                                             *)
(*                       ==> abs(&(CARD {p | prime p /\ &p <= x /\           *)
(*                                           !n. (a pow n == &1)             *)
(*                                               (mod &p) <=>                *)
(*                                               (p - 1) divides n}) -       *)
(*                               A * real_integral (real_interval[&2,x])     *)
(*                                                 (\t. inv(log t)))         *)
(*                           <= C * x * log(log x) / log x pow 2)            *)
(*              ==> ((\n. &(CARD {p | prime p /\ p <= n /\                   *)
(*                                    !m. (a pow m == &1) (mod &p) <=>       *)
(*                                        (p - 1) divides m}) *              *)
(*                        log(&n) / &n) ---> A) sequentially                 *)
(*   ARTIN_INFINITE                                                          *)
(*     |- !a A. &0 < A /\                                                    *)
(*              ((\n. &(CARD {p | prime p /\ p <= n /\                       *)
(*                                !m. (a pow m == &1) (mod &p) <=>           *)
(*                                    (p - 1) divides m}) *                  *)
(*                    log(&n) / &n) ---> A) sequentially                     *)
(*              ==> INFINITE {p | prime p /\                                 *)
(*                                !n. (a pow n == &1) (mod &p) <=>           *)
(*                                    (p - 1) divides n}                     *)
(*                                                                           *)
(* In the usual notation. Let N(x) be the number of the primes p <= x such   *)
(* that 2 is a primitive root modulo p, that is, such that the powers of 2   *)
(* give every residue modulo p that is prime to p. Then for all x >= 3       *)
(*                                                                           *)
(*   |N(x) - A Li(x)| <= C x log(log x) / log(x)^2,                          *)
(*                                                                           *)
(* where Li(x) is the integral of 1 / log t from 2 to x and A is Artin's     *)
(* constant, the product of the 1 - 1/(q (q - 1)) over all primes q          *)
(* (A = 0.3739558...). So N(n) log(n) / n tends to A: by the prime number    *)
(* theorem 2 is a primitive root for the proportion A of the primes. In      *)
(* particular there are infinitely many such primes. In the statements:      *)
(*                                                                           *)
(* - order p 2 (Library/pocklington.ml of HOL Light) is the order of 2 in    *)
(*   the group of the residues modulo p that are prime to p; for an odd      *)
(*   prime p it is p - 1 exactly if 2 is a primitive root modulo p.          *)
(*   (order 2 2 = 0: the prime 2 is not counted.)                            *)
(* - The constant A is given by its property: it is positive, and it is the  *)
(*   limit as N grows of the product of the 1 - 1/(q (q - 1)) over the       *)
(*   primes q <= N. (s ---> l) sequentially is the convergence of a real     *)
(*   sequence (Multivariate/realanalysis.ml), product the product of real    *)
(*   numbers over a finite set, & embeds the natural numbers in the real     *)
(*   numbers, inv is 1/x, and the real_integral is Li(x).                    *)
(* - C is one constant for all x >= 3. (For x <= e the logarithm of log x is *)
(*   not positive, so the statement begins at 3.)                            *)
(*                                                                           *)
(* The sieve is stated for an integer a and a real function d of a natural   *)
(* number (ARTIN_HOOLEY_SIEVE). Let |a| >= 2. Suppose that for squarefree k  *)
(* the number of the primes p <= x with p == 1 (mod k) and                   *)
(* a^((p - 1)/k) == 1 (mod p) is d(k) Li(x), with an error of at most        *)
(* C sqrt(x) log(k x); that d(q) <= B / q^2 at the primes q; and that from   *)
(* some m0 on the sum of the mu(k) d(k) over the divisors k of the product   *)
(* of the primes up to m is within B / m of a number A. Then the number      *)
(* N_a(x) of the primes p <= x that have a as a primitive root satisfies     *)
(* |N_a(x) - A Li(x)| <= C x log(log x) / log(x)^2 for x >= 3. No sign is    *)
(* asked of d or of A. With such a formula N_a(n) log(n) / n tends to A      *)
(* (ARTIN_DENSITY_LIMIT), and if A > 0 there are infinitely many primes with *)
(* the primitive root a (ARTIN_INFINITE). The theorems for the number 2 are  *)
(* the instance a = 2, d(k) = 1 / (k phi(k)) of these three. The theorem for *)
(* every base other than -1 and the squares (ARTIN_PRIMITIVE_ROOT_HOOLEY and *)
(* its companions) is in Extras/artin_conjecture.ml, on the count of         *)
(* Extras/kummer_split_primes.ml (KUMMER_SPLIT_COUNT) and the main term of   *)
(* Extras/artin_density.ml. The step from such a formula to the limit does   *)
(* not depend on the set of the primes or on Hooley's error term. Let P be   *)
(* a property of primes, N(x) the number of the primes p <= x with P, and    *)
(* pi(n) the number of all primes p <= n. If |N(x) - A Li(x)| <= E(x) for    *)
(* x >= 3 and E(n) log(n) / n tends to 0, then N(n) log(n) / n tends to A,   *)
(* and so does N(n) / pi(n) (ARTIN_DENSITY_LIMIT_GENERAL). In these          *)
(* statements:                                                               *)
(*                                                                           *)
(* - a is of the type int, d of the type num->real, and "a is a primitive    *)
(*   root modulo p" is written with congruences of integers, as in           *)
(*   Extras/hooley_sieve.ml: (a pow n == &1) (mod &p) holds exactly for the  *)
(*   multiples n of p - 1. For a = 2 this says that order p 2 = p - 1.       *)
(* - squarefree k says that no square other than 1 divides k, primorial m    *)
(*   (Sieve/bernoulli_primorial.ml) is the product of the primes up to m,    *)
(*   and mobius is the Moebius function with real values                     *)
(*   (Library/multiplicative.ml). abs a is the absolute value of the integer *)
(*   a, and DIV the division of natural numbers.                             *)
(* - P is of the type num->bool and E of the type real->real. No sign is     *)
(*   asked of E: the first hypothesis gives E(x) >= 0 for x >= 3.            *)
(*                                                                           *)
(* E. Artin conjectured in 1927 that an integer a other than -1 and the      *)
(* squares is a primitive root modulo infinitely many primes, and that       *)
(* these primes have a density, which for a = 2 is the number A. C. Hooley   *)
(* proved this, with the formula above, from the Riemann hypothesis for the  *)
(* Dedekind zeta functions of the fields Q(zeta_k, a^(1/k)) ("On Artin's     *)
(* conjecture", Journal fuer die reine und angewandte Mathematik 225         *)
(* (1967), 209-220). The extended Riemann hypothesis for Dedekind zeta       *)
(* functions is a theorem of this repository; it enters the theorems for 2   *)
(* through one statement only, the count of the primes that split            *)
(* completely in these fields for a = 2 (KUMMER_2_SPLIT_COUNT of             *)
(* Extras/kummer_split_primes.ml), so they have no hypothesis. The           *)
(* hypotheses of the sieve are on its variables a, d and A.                  *)
(*                                                                           *)
(* The route. For a prime p that does not divide a write                     *)
(* i(p) = (p - 1) / ord(p) for the index of a modulo p, ord(p) being the     *)
(* order of a modulo p. Then a is a primitive root modulo p exactly if p     *)
(* does not divide a and i(p) = 1 (ARTIN_PRIMITIVE_INDEX of                  *)
(* Extras/hooley_sieve.ml), that is, if no prime q divides i(p); and a       *)
(* number k divides i(p) exactly if p == 1 (mod k) and                       *)
(* a^((p - 1)/k) == 1 (mod p) (ARTIN_INDEX). For squarefree k these primes   *)
(* are counted by the first hypothesis: their number up to x is d(k) Li(x)   *)
(* with an error of at most C sqrt(x) log(k x), which for k <= x is at most  *)
(* 2 |C| sqrt(x) log x (ARTIN_SPLIT_COUNT).                                  *)
(* The primes q are taken in four ranges, as in Hooley's proof, with the     *)
(* bounds (log x)/6, sqrt(x) / log(x)^3 and sqrt(x) log x between them.      *)
(* - Range 1 (ARTIN_RANGE_1). Let m <= (log x)/6 be a natural number and P   *)
(*   the product of the primes q <= m (primorial m). The number of the       *)
(*   primes p <= x that do not divide a and such that no prime q <= m        *)
(*   divides i(p) is the sum over the divisors k of P of mu(k) times the     *)
(*   number of the p <= x with k | i(p) (ARTIN_SIEVE_IDENTITY of             *)
(*   Extras/hooley_sieve.ml: inclusion and exclusion). Every k is squarefree *)
(*   (ARTIN_PRIMORIAL_SQUAREFREE), and P <= 4^m (PRIMORIAL_LE_4_EXP of       *)
(*   100/bertrand.ml) <= x^(1/4), as log 4 <= 3/2. So there are at most      *)
(*   x^(1/4) numbers k, each with an error of at most C sqrt(x) log x, and   *)
(*   x^(3/4) log x <= 1728 x / log(x)^2 (LOG_POW_LE_SQRT of Sieve/nt.ml):    *)
(*   the count is s(m) Li(x), where s(m) is the sum of the mu(k) d(k) over   *)
(*   the divisors k of P, with an error of at most C x / log(x)^2.           *)
(* - Range 2 (ARTIN_RANGE_2), for x >= e^12. The number of the p <= x such   *)
(*   that some prime q with (log x)/6 < q <= sqrt(x) / log(x)^3 divides i(p) *)
(*   is at most the sum over these q of the number of the p <= x with        *)
(*   q | i(p) (CARD_EXISTS_LE_SUM of Extras/hooley_sieve.ml), each of which  *)
(*   is at most d(q) Li(x) + C sqrt(x) log x. Here d(q) <= B / q^2 by the    *)
(*   second hypothesis, the sum of the 1 / q^2 over the primes               *)
(*   q >= (log x)/6 is at most 18 / log x (SUM_PRIME_SQUARES_TAIL of         *)
(*   Sieve/primes.ml), Li(x) <= 4 x / log x (ARTIN_LI_LE of                  *)
(*   Extras/hooley_sieve.ml), and there are at most sqrt(x) / log(x)^3       *)
(*   primes q: at most (72 |B| + C) x / log(x)^2.                            *)
(* - Ranges 3 and 4 are ARTIN_RANGE_3 and ARTIN_RANGE_4 of                   *)
(*   Extras/hooley_sieve.ml: at most C x log(log x) / log(x)^2 primes p <= x *)
(*   with p == 1 (mod q) for some prime q between sqrt(x) / log(x)^3 and     *)
(*   sqrt(x) log x (the theorem of Brun and Titchmarsh), and, as |a| >= 2,   *)
(*   at most a multiple of x / log(x)^2 primes p <= x with q | i(p) for some *)
(*   prime q > sqrt(x) log x.                                                *)
(* - The ranges cover (ARTIN_COVER). Let m be the integer part of (log x)/6. *)
(*   A prime p <= x with the primitive root a is counted in range 1, and a   *)
(*   prime counted in range 1 with i(p) > 1 is counted in range 2, 3 or 4,   *)
(*   as a prime q that divides i(p) is greater than m, so greater than       *)
(*   (log x)/6, and has p == 1 (mod q). So N_a(x) is s(m) Li(x) with an      *)
(*   error of at most C x log(log x) / log(x)^2 for large x (ARTIN_RANGES).  *)
(* - By the third hypothesis s(m) is within B / m of A for m >= m0. For      *)
(*   log x >= 12 and log x >= 6 m0 the integer part m of (log x)/6 is at     *)
(*   least m0 and at least (log x)/12, so s(m) is within 12 |B| / log x of   *)
(*   A, which with Li(x) <= 4 x / log x gives the formula for large x        *)
(*   (ARTIN_HOOLEY_LARGE). On a bounded range 3 <= x <= X both N_a(x) and    *)
(*   |A| Li(x) are at most a multiple of x, and                              *)
(*   log(log x) >= log(log 3) > 0 (ARTIN_HOOLEY_SMALL): ARTIN_HOOLEY_SIEVE.  *)
(* - Li(n) log(n) / n tends to 1 (ARTIN_LI_PNT), by the prime number theorem *)
(*   (PNT of 100/pnt.ml) and pi(x) = Li(x) + O(sqrt(x) log x) (VON_KOCH_PI   *)
(*   of Extras/von_koch.ml; any o(x / log x) would do). If                   *)
(*   |N(x) - A Li(x)| <= E(x) for x >= 3, then N(n) log(n) / n differs from  *)
(*   A Li(n) log(n) / n by at most E(n) log(n) / n for n >= 3; so if that    *)
(*   tends to 0, N(n) log(n) / n tends to A, and so does N(n) / pi(n), its   *)
(*   quotient by pi(n) log(n) / n, which tends to 1 (PNT):                   *)
(*   ARTIN_DENSITY_LIMIT_GENERAL. With Hooley's formula                      *)
(*   E(n) log(n) / n is C log(log n) / log n, at most 2 |C| / sqrt(log n)    *)
(*   in absolute value: ARTIN_DENSITY_LIMIT.                                 *)
(* - If only finitely many primes had the primitive root a, N_a(n) would be  *)
(*   bounded and N_a(n) log(n) / n would tend to 0, not to A > 0:            *)
(*   ARTIN_INFINITE.                                                         *)
(* - The number 2. Here d(k) = 1 / (k phi(k)). The count is                  *)
(*   KUMMER_2_SPLIT_COUNT; d(q) = 1 / (q (q - 1)) <= 2 / q^2; and s(m) is    *)
(*   the product of the 1 - 1/(q (q - 1)) over the primes q <= m             *)
(*   (ARTIN_EULER_PRODUCT_FINITE of Extras/hooley_sieve.ml), which decreases *)
(*   to Artin's constant A > 0 and is at most A + 1/m (ARTIN_CONSTANT). For  *)
(*   the base 2 the congruences of integers are those of natural numbers     *)
(*   (num_congruent), and the condition on the powers of 2 is                *)
(*   order p 2 = p - 1 (ORDER_UNIQUE_ALT): ARTIN_PRIMITIVE_ROOT_2_HOOLEY,    *)
(*   ARTIN_PRIMITIVE_ROOT_2 and ARTIN_PRIMITIVE_ROOT_2_INFINITE.             *)
(* The error term is Hooley's. The second range ends at sqrt(x) / log(x)^3,  *)
(* so that the number of the primes q of that range needs no estimate, and   *)
(* range 3 pays for it with a constant only. The main term of range 1 is the *)
(* finite sum itself, which is compared with A at the end, so that no sum    *)
(* over all squarefree k is needed.                                          *)
(*                                                                           *)
(* Lemmas:                                                                   *)
(*   ARTIN_NUM_FLOOR               the integer part of a real number y >= 0  *)
(*                                 as a natural number                       *)
(*   ARTIN_LOG_LARGE               log x >= 12 and log(log x) >= 1 for       *)
(*                                 x >= e^12                                 *)
(*   ARTIN_ROOTS                   the square root and the fourth root of    *)
(*                                 x >= 2 are at least 1 and at most x       *)
(*   ARTIN_SPLIT_COUNT             the count of the primes with k | i(p),    *)
(*                                 for k <= x: the error is C sqrt(x) log x  *)
(*   ARTIN_RANGE_1, ARTIN_RANGE_2  the first two ranges                      *)
(*   ARTIN_COVER                   the four ranges cover                     *)
(*   ARTIN_RANGES                  the formula with the sum over the         *)
(*                                 divisors of primorial m, m the integer    *)
(*                                 part of (log x)/6                         *)
(*   ARTIN_HOOLEY_LARGE, ARTIN_HOOLEY_SMALL                                  *)
(*                                 the formula for large x, and on a bounded *)
(*                                 range                                     *)
(*   ARTIN_LI_PNT                  Li(n) log(n) / n tends to 1               *)
(*                                                                           *)
(* Needs: Extras/kummer_split_primes.ml (KUMMER_2_SPLIT_COUNT),              *)
(* Extras/hooley_sieve.ml (ARTIN_PRIMITIVE_INDEX, ARTIN_INDEX,               *)
(* ARTIN_SIEVE_IDENTITY, ARTIN_PRIMORIAL_SQUAREFREE,                         *)
(* ARTIN_EULER_PRODUCT_FINITE, ARTIN_CONSTANT, ARTIN_LI_LE, ARTIN_RANGE_3,   *)
(* ARTIN_RANGE_4, CARD_EXISTS_LE_SUM) and Extras/von_koch.ml (VON_KOCH_PI).  *)
(* Of HOL Light: 100/pnt.ml (PNT), 100/bertrand.ml (PRIMORIAL_LE_4_EXP),     *)
(* Sieve/primes.ml (SUM_PRIME_SQUARES_TAIL, FINITE_PRIMES_LE_REAL),          *)
(* Sieve/nt.ml (LOG_POW_LE_SQRT, CARD_NUM_LE_REAL, FINITE_NUM_RANGE_LE,      *)
(* LOG_2_UPPER, LOG_3_LOWER, LOG_GE_1), Sieve/bernoulli_primorial.ml         *)
(* (primorial, PRIMORIAL_NZ), Library/pocklington.ml (order, phi,            *)
(* squarefree, PHI_PRIME, ORDER_UNIQUE_ALT, SQUAREFREE_DIVISOR,              *)
(* SQUAREFREE_0, PRIME_IMP_SQUAREFREE), Library/multiplicative.ml (mobius,   *)
(* REAL_ABS_MOBIUS), Library/prime.ml (PRIME_FACTOR, PRIME_GE_2,             *)
(* PRIME_IMP_NZ, PRIME_1, DIVIDES_ZERO, FINITE_DIVISORS), Library/floor.ml   *)
(* (FLOOR, FLOOR_POS, REAL_LE_FLOOR, INTEGER_CLOSED),                        *)
(* Multivariate/transcendentals.ml (LOG_MUL, LOG_POW, LOG_SQRT, LOG_EXP,     *)
(* LOG_POS, LOG_POS_LT, LOG_MONO_LE, LOG_MONO_LE_IMP, REAL_EXP_LE_X,         *)
(* REAL_EXP_POS_LT), Multivariate/metric.ml (EVENTUALLY_SEQUENTIALLY,        *)
(* TRIVIAL_LIMIT_SEQUENTIALLY) and Multivariate/realanalysis.ml              *)
(* (REALLIM_TRANSFORM, REALLIM_TRANSFORM_EVENTUALLY,                         *)
(* REALLIM_NULL_COMPARISON, REALLIM_NULL_LMUL, REALLIM_LMUL, REALLIM_DIV,    *)
(* REALLIM_UNIQUE, REALLIM_1_OVER_LOG, REALLIM_LOG_OVER_N,                   *)
(* REALLIM_REAL_CONTINUOUS_FUNCTION, REAL_CONTINUOUS_AT_SQRT), with the      *)
(* files below them.                                                         *)
(* Priority: real.                                                           *)
(* ========================================================================= *)

type_invention_error := false;;
needs "Extras/kummer_split_primes.ml";;
type_invention_error := false;;
needs "Extras/hooley_sieve.ml";;
type_invention_error := false;;
needs "Extras/von_koch.ml";;
type_invention_error := false;;
needs "Library/floor.ml";;
needs "Library/prime.ml";;
needs "Library/pocklington.ml";;
needs "Library/multiplicative.ml";;
needs "Multivariate/realanalysis.ml";;
needs "Multivariate/transcendentals.ml";;
needs "100/bertrand.ml";;
needs "100/pnt.ml";;
needs "Sieve/nt.ml";;
needs "Sieve/primes.ml";;
needs "Sieve/bernoulli_primorial.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* The integer part of a real number y >= 0, as a natural number m: the      *)
(* natural numbers q <= y are those with q <= m.                             *)
(* ------------------------------------------------------------------------- *)

let ARTIN_NUM_FLOOR = prove
 (`!y. &0 <= y
       ==> ?m. &m <= y /\ y < &m + &1 /\ !q. &q <= y <=> q <= m`,
  SMT_TAC[FLOOR_POS; FLOOR; REAL_LE_FLOOR; INTEGER_CLOSED; REAL_OF_NUM_LE]);;

(* ------------------------------------------------------------------------- *)
(* For x >= e^12: x >= 2, log x >= 12 and log(log x) >= 1.                   *)
(* ------------------------------------------------------------------------- *)

let ARTIN_LOG_LARGE = prove
 (`!x. exp(&12) <= x ==> &2 <= x /\ &12 <= log x /\ &1 <= log(log x)`,
  SMT_TAC[LOG_MONO_LE_IMP; LOG_EXP; REAL_EXP_POS_LT; REAL_EXP_LE_X;
          LOG_GE_1]);;

(* ------------------------------------------------------------------------- *)
(* For x >= 2: the square root and the fourth root of x are at least 1 and   *)
(* at most x.                                                                *)
(* ------------------------------------------------------------------------- *)

let ARTIN_ROOTS = prove
 (`!x. &2 <= x
       ==> &0 < x /\ &0 < log x /\
           &1 <= sqrt x /\ sqrt x pow 2 = x /\ sqrt x <= x /\
           &1 <= sqrt(sqrt x) /\ sqrt(sqrt x) pow 2 = sqrt x /\
           sqrt(sqrt x) pow 4 = x /\ sqrt(sqrt x) <= x`,
  SMT_TAC[LOG_POS_LT; REAL_LE_RSQRT; SQRT_POW_2; SQRT_POS_LE; REAL_POW_ONE;
          REAL_POW_POW; REAL_POW_MONO; REAL_POW_1;
          ARITH_RULE `2 * 2 = 4 /\ 1 <= 2 /\ 1 <= 4`]);;

(* ------------------------------------------------------------------------- *)
(* The count of the primes p <= x with p == 1 (mod k) and                    *)
(* a^((p - 1)/k) == 1 (mod p), for k <= x. If for squarefree k it is         *)
(* d(k) Li(x) with an error of at most C sqrt(x) log(k x), then for k <= x   *)
(* the error is at most 2 |C| sqrt(x) log x, as log(k x) <= 2 log x. This is *)
(* the form in which both ranges use the count.                              *)
(* ------------------------------------------------------------------------- *)

let ARTIN_SPLIT_COUNT = prove
 (`!a d. (?C. !k x. squarefree k /\ &2 <= x
                    ==> abs(&(CARD {p | prime p /\ &p <= x /\
                                        (p == 1) (mod k) /\
                                        ((a:int) pow ((p - 1) DIV k) == &1)
                                        (mod &p)}) -
                            d k * real_integral (real_interval[&2,x])
                                                (\t. inv(log t)))
                        <= C * sqrt x * log(&k * x))
         ==> ?C. &0 <= C /\
                 !k x. squarefree k /\ &k <= x /\ &2 <= x
                       ==> abs(&(CARD {p | prime p /\ &p <= x /\
                                           (p == 1) (mod k) /\
                                           ((a:int) pow ((p - 1) DIV k) == &1)
                                           (mod &p)}) -
                               d k * real_integral (real_interval[&2,x])
                                                   (\t. inv(log t)))
                           <= C * sqrt x * log x`,
  REPEAT GEN_TAC THEN DISCH_THEN(X_CHOOSE_TAC `C:real`) THEN
  EXISTS_TAC `&2 * abs C` THEN CONJ_TAC THENL [REAL_ARITH_TAC; ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`k:num`; `x:real`] THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`k:num`; `x:real`]) THEN
  ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC(REAL_ARITH `b <= c ==> a <= b ==> a <= c`) THEN
  SUBGOAL_THEN `&1 <= &k` ASSUME_TAC THENL
   [REWRITE_TAC[REAL_OF_NUM_LE; ARITH_RULE `1 <= k <=> ~(k = 0)`] THEN
    ASM_MESON_TAC[SQUAREFREE_0];
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 <= log(&k * x) /\ log(&k * x) <= &2 * log x`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[LOG_MUL; LOG_POS; LOG_MONO_LE_IMP]; ALL_TAC] THEN
  SUBGOAL_THEN `&0 <= sqrt x` ASSUME_TAC THENL
   [MATCH_MP_TAC SQRT_POS_LE THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  TRANS_TAC REAL_LE_TRANS `abs C * sqrt x * log(&k * x)` THEN CONJ_TAC THENL
   [MATCH_MP_TAC REAL_LE_RMUL THEN ASM_SIMP_TAC[REAL_LE_MUL] THEN
    REAL_ARITH_TAC;
    REWRITE_TAC[REAL_ARITH `(&2 * c) * s * l = c * s * &2 * l`] THEN
    MATCH_MP_TAC REAL_LE_LMUL THEN REWRITE_TAC[REAL_ABS_POS] THEN
    MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* Range 1: the primes q <= m, for a natural number m <= (log x)/6. With     *)
(* P = primorial m, the product of the primes up to m, the count is a sum    *)
(* over the divisors k of P (inclusion and exclusion), and its main term is  *)
(* Li(x) times the sum of the mu(k) d(k). There are at most                  *)
(* P <= 4^m <= x^(1/4) divisors, each k <= x^(1/4) with an error of at most  *)
(* C sqrt(x) log x, and log(x)^3 <= 1728 x^(1/4).                            *)
(* ------------------------------------------------------------------------- *)

let ARTIN_RANGE_1 = prove
 (`!a d. (?C. !k x. squarefree k /\ &2 <= x
                    ==> abs(&(CARD {p | prime p /\ &p <= x /\
                                        (p == 1) (mod k) /\
                                        ((a:int) pow ((p - 1) DIV k) == &1)
                                        (mod &p)}) -
                            d k * real_integral (real_interval[&2,x])
                                                (\t. inv(log t)))
                        <= C * sqrt x * log(&k * x))
         ==> ?C. !m x. &2 <= x /\ &m <= log x / &6
                       ==> abs(&(CARD
                                  {p | prime p /\ &p <= x /\
                                       ~(&p divides a) /\
                                       !q. prime q /\ q <= m
                                           ==> ~(q divides
                                                 (p - 1) DIV
                                                 order p
                                                 (num_of_int(a rem &p)))}) -
                               sum {k | k divides primorial m}
                                   (\k. mobius k * d k) *
                               real_integral (real_interval[&2,x])
                                             (\t. inv(log t)))
                           <= C * x / log x pow 2`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(X_CHOOSE_THEN `C:real` STRIP_ASSUME_TAC o
    MATCH_MP ARTIN_SPLIT_COUNT) THEN
  EXISTS_TAC `&1728 * C` THEN MAP_EVERY X_GEN_TAC [`m:num`; `x:real`] THEN
  STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP ARTIN_ROOTS) THEN
  ABBREV_TAC `r = sqrt(sqrt x)` THEN STRIP_TAC THEN
  SUBGOAL_THEN `&0 < r` ASSUME_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  REWRITE_TAC[ARTIN_SIEVE_IDENTITY] THEN
  MP_TAC(SPEC `m:num` PRIMORIAL_NZ) THEN
  MP_TAC(SPEC `m:num` ARTIN_PRIMORIAL_SQUAREFREE) THEN
  MP_TAC(REWRITE_RULE[GSYM primorial] (SPEC `m:num` PRIMORIAL_LE_4_EXP)) THEN
  ABBREV_TAC `P = primorial m` THEN REPEAT DISCH_TAC THEN
  SUBGOAL_THEN `&P <= r` ASSUME_TAC THENL
   [TRANS_TAC REAL_LE_TRANS `&4 pow m` THEN CONJ_TAC THENL
     [ASM_REWRITE_TAC[REAL_OF_NUM_POW; REAL_OF_NUM_LE]; ALL_TAC] THEN
    SUBGOAL_THEN `log(&4 pow m) <= log r` MP_TAC THENL
     [ALL_TAC;
      MATCH_MP_TAC EQ_IMP THEN MATCH_MP_TAC LOG_MONO_LE THEN
      ASM_SIMP_TAC[REAL_POW_LT; REAL_OF_NUM_LT; ARITH]] THEN
    SUBGOAL_THEN `log(&4) <= &3 / &2 /\ log x = &4 * log r`
    STRIP_ASSUME_TAC THENL
     [CONJ_TAC THENL
       [SUBGOAL_THEN `&4 = &2 pow 2` SUBST1_TAC THENL
         [CONV_TAC REAL_RAT_REDUCE_CONV; ALL_TAC] THEN
        SIMP_TAC[LOG_POW; REAL_OF_NUM_LT; ARITH] THEN
        MP_TAC LOG_2_UPPER THEN REAL_ARITH_TAC;
        ASM_MESON_TAC[LOG_POW]];
      ALL_TAC] THEN
    SIMP_TAC[LOG_POW; REAL_OF_NUM_LT; ARITH] THEN
    TRANS_TAC REAL_LE_TRANS `&m * &3 / &2` THEN CONJ_TAC THENL
     [MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REWRITE_TAC[REAL_POS];
      ASM_REAL_ARITH_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN `log x pow 3 <= &1728 * r` ASSUME_TAC THENL
   [MP_TAC(SPECL [`3`; `sqrt x`] LOG_POW_LE_SQRT) THEN
    ASM_SIMP_TAC[LOG_SQRT] THEN CONV_TAC REAL_RAT_REDUCE_CONV THEN
    REAL_ARITH_TAC;
    ALL_TAC] THEN
  ASM_SIMP_TAC[GSYM SUM_SUB; GSYM SUM_RMUL; FINITE_DIVISORS] THEN
  TRANS_TAC REAL_LE_TRANS
   `&(CARD {k | k divides P}) * C * sqrt x * log x` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC SUM_ABS_BOUND THEN ASM_SIMP_TAC[FINITE_DIVISORS] THEN
    X_GEN_TAC `k:num` THEN REWRITE_TAC[IN_ELIM_THM] THEN DISCH_TAC THEN
    REWRITE_TAC[REAL_ARITH `m * c - (m * d) * l = m * (c - d * l)`;
                REAL_ABS_MUL] THEN
    GEN_REWRITE_TAC RAND_CONV [GSYM REAL_MUL_LID] THEN
    MATCH_MP_TAC REAL_LE_MUL2 THEN
    REWRITE_TAC[REAL_ABS_POS; REAL_ABS_MOBIUS] THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [ASM_MESON_TAC[SQUAREFREE_DIVISOR]; ALL_TAC] THEN
    TRANS_TAC REAL_LE_TRANS `&P` THEN CONJ_TAC THENL
     [REWRITE_TAC[REAL_OF_NUM_LE] THEN ASM_MESON_TAC[DIVIDES_LE];
      ASM_REAL_ARITH_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN `&(CARD {k | k divides P}) <= r` ASSUME_TAC THENL
   [TRANS_TAC REAL_LE_TRANS `&P` THEN ASM_REWRITE_TAC[REAL_OF_NUM_LE] THEN
    TRANS_TAC LE_TRANS `CARD(1..P)` THEN CONJ_TAC THENL
     [MATCH_MP_TAC CARD_SUBSET THEN
      REWRITE_TAC[FINITE_NUMSEG; SUBSET; IN_ELIM_THM; IN_NUMSEG] THEN
      X_GEN_TAC `k:num` THEN DISCH_TAC THEN
      FIRST_ASSUM(MP_TAC o MATCH_MP DIVIDES_LE) THEN
      ASM_CASES_TAC `k = 0` THENL
       [ASM_MESON_TAC[DIVIDES_ZERO]; ASM_SIMP_TAC[LE_1]];
      REWRITE_TAC[CARD_NUMSEG_1; LE_REFL]];
    ALL_TAC] THEN
  TRANS_TAC REAL_LE_TRANS `r * C * sqrt x * log x` THEN CONJ_TAC THENL
   [MATCH_MP_TAC REAL_LE_RMUL THEN ASM_REWRITE_TAC[] THEN
    REPEAT(MATCH_MP_TAC REAL_LE_MUL THEN CONJ_TAC) THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `log x <= (&1728 * r) / log x pow 2` ASSUME_TAC THENL
   [ASM_SIMP_TAC[REAL_LE_RDIV_EQ; REAL_POW_LT] THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(&1728 * C) * x / log x pow 2 =
    r * C * sqrt x * (&1728 * r) / log x pow 2`
  SUBST1_TAC THENL
   [MAP_EVERY (fun t -> UNDISCH_THEN t (SUBST1_TAC o SYM))
     [`r pow 2 = sqrt x`; `r pow 4 = x`] THEN
    REAL_ARITH_TAC;
    REPEAT(MATCH_MP_TAC REAL_LE_LMUL THEN CONJ_TAC THENL
     [ASM_REAL_ARITH_TAC; ALL_TAC]) THEN
    ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* Range 2: the primes q with (log x)/6 < q <= sqrt(x) / log(x)^3. The count *)
(* is at most the sum over these q of the counts for k = q, each at most     *)
(* d(q) Li(x) + C sqrt(x) log x, where d(q) <= B / q^2; the sum of the 1/q^2 *)
(* is at most 18 / log x, and there are at most sqrt(x) / log(x)^3 primes q. *)
(* ------------------------------------------------------------------------- *)

let ARTIN_RANGE_2 = prove
 (`!a d. (?C. !k x. squarefree k /\ &2 <= x
                    ==> abs(&(CARD {p | prime p /\ &p <= x /\
                                        (p == 1) (mod k) /\
                                        ((a:int) pow ((p - 1) DIV k) == &1)
                                        (mod &p)}) -
                            d k * real_integral (real_interval[&2,x])
                                                (\t. inv(log t)))
                        <= C * sqrt x * log(&k * x)) /\
         (?B. !q. prime q ==> d q <= B / &q pow 2)
         ==> ?C X. !x. X <= x
                       ==> &(CARD {p | prime p /\ &p <= x /\
                                       ~(&p divides a) /\
                                       ?q. prime q /\ log x / &6 < &q /\
                                           &q <= sqrt x / log x pow 3 /\
                                           q divides
                                           (p - 1) DIV
                                           order p (num_of_int(a rem &p))})
                           <= C * x / log x pow 2`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2
   (X_CHOOSE_THEN `C:real` STRIP_ASSUME_TAC o MATCH_MP ARTIN_SPLIT_COUNT)
   (X_CHOOSE_TAC `B:real`)) THEN
  MAP_EVERY EXISTS_TAC [`&72 * abs B + C`; `exp(&12)`] THEN
  X_GEN_TAC `x:real` THEN
  DISCH_THEN(STRIP_ASSUME_TAC o MATCH_MP ARTIN_LOG_LARGE) THEN
  MP_TAC(SPEC `x:real` ARTIN_LI_LE) THEN ASM_REWRITE_TAC[] THEN
  ABBREV_TAC `li = real_integral (real_interval[&2,x]) (\t. inv(log t))` THEN
  STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP ARTIN_ROOTS) THEN
  SUBGOAL_THEN
   `&0 <= sqrt x / log x pow 3 /\ sqrt x / log x pow 3 <= sqrt x`
  MP_TAC THENL
   [SUBGOAL_THEN `&1 <= log x pow 3` ASSUME_TAC THENL
     [MATCH_MP_TAC REAL_POW_LE_1 THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    ASM_SIMP_TAC[REAL_LE_RDIV_EQ; REAL_LE_LDIV_EQ;
                 REAL_ARITH `&1 <= z ==> &0 < z`] THEN
    REWRITE_TAC[REAL_MUL_LZERO] THEN
    CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    GEN_REWRITE_TAC LAND_CONV [GSYM REAL_MUL_RID] THEN
    MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REAL_ARITH_TAC;
    ABBREV_TAC `y = sqrt x / log x pow 3` THEN STRIP_TAC] THEN
  SUBGOAL_THEN
   `{p | prime p /\ &p <= x /\ ~(&p divides a) /\
         ?q. prime q /\ log x / &6 < &q /\ &q <= y /\
             q divides (p - 1) DIV order p (num_of_int(a rem &p))} =
    {p | prime p /\ &p <= x /\
         ?q. prime q /\ log x / &6 < &q /\ &q <= y /\
             (p == 1) (mod q) /\
             ((a:int) pow ((p - 1) DIV q) == &1) (mod &p)}`
  SUBST1_TAC THENL
   [REWRITE_TAC[EXTENSION; IN_ELIM_THM] THEN
    MESON_TAC[ARTIN_INDEX];
    ALL_TAC] THEN
  SUBGOAL_THEN `FINITE {q | prime q /\ log x / &6 < &q /\ &q <= y}`
  ASSUME_TAC THENL
   [MATCH_MP_TAC FINITE_SUBSET THEN EXISTS_TAC `{q | prime q /\ &q <= y}` THEN
    REWRITE_TAC[FINITE_PRIMES_LE_REAL] THEN SET_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`\q p. (p == 1) (mod q) /\
           ((a:int) pow ((p - 1) DIV q) == &1) (mod &p)`;
    `{p | prime p /\ &p <= x}`;
    `{q | prime q /\ log x / &6 < &q /\ &q <= y}`] CARD_EXISTS_LE_SUM) THEN
  ASM_REWRITE_TAC[FINITE_PRIMES_LE_REAL; IN_ELIM_THM; GSYM CONJ_ASSOC] THEN
  MATCH_MP_TAC(REAL_ARITH `b <= c ==> a <= b ==> a <= c`) THEN
  TRANS_TAC REAL_LE_TRANS
   `sum {q | prime q /\ log x / &6 < &q /\ &q <= y}
        (\q. (abs B * li) * inv(&q pow 2) + C * sqrt x * log x)` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC SUM_LE THEN ASM_REWRITE_TAC[IN_ELIM_THM] THEN
    X_GEN_TAC `q:num` THEN STRIP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPECL [`q:num`; `x:real`]) THEN
    ASM_SIMP_TAC[PRIME_IMP_SQUAREFREE] THEN
    ANTS_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    MATCH_MP_TAC(REAL_ARITH
     `b <= d ==> abs(a - b) <= c ==> a <= d + c`) THEN
    TRANS_TAC REAL_LE_TRANS `B / &q pow 2 * li` THEN
    ASM_SIMP_TAC[REAL_LE_RMUL] THEN
    REWRITE_TAC[real_div; REAL_ARITH `(b * i) * l = (b * l) * i`] THEN
    MATCH_MP_TAC REAL_LE_RMUL THEN
    REWRITE_TAC[REAL_LE_INV_EQ; REAL_LE_POW_2] THEN
    MATCH_MP_TAC REAL_LE_RMUL THEN ASM_REWRITE_TAC[] THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  ASM_SIMP_TAC[SUM_ADD; SUM_LMUL; SUM_CONST] THEN
  SUBGOAL_THEN
   `sum {q | prime q /\ log x / &6 < &q /\ &q <= y} (\q. inv(&q pow 2))
    <= &18 / log x`
  ASSUME_TAC THENL
   [TRANS_TAC REAL_LE_TRANS
     `sum {p | prime p /\ log x / &6 <= &p /\ &p < y + &1}
          (\p. inv(&p pow 2))` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC SUM_SUBSET_SIMPLE THEN
      REWRITE_TAC[REAL_LE_INV_EQ; REAL_LE_POW_2] THEN CONJ_TAC THENL
       [MATCH_MP_TAC FINITE_SUBSET THEN
        EXISTS_TAC `{p | prime p /\ &p <= y + &1}` THEN
        REWRITE_TAC[FINITE_PRIMES_LE_REAL];
        ALL_TAC] THEN
      REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN REPEAT STRIP_TAC THEN
      ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC;
      MP_TAC(SPECL [`log x / &6`; `y + &1`] SUM_PRIME_SQUARES_TAIL) THEN
      ANTS_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
      MATCH_MP_TAC(REAL_ARITH `b = c ==> a <= b ==> a <= c`) THEN
      REWRITE_TAC[real_div; REAL_INV_MUL; REAL_INV_INV] THEN
      REAL_ARITH_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `&(CARD {q | prime q /\ log x / &6 < &q /\ &q <= y}) <= y`
  ASSUME_TAC THENL
   [TRANS_TAC REAL_LE_TRANS `&(CARD {m | 1 <= m /\ &m <= y})` THEN
    ASM_SIMP_TAC[CARD_NUM_LE_REAL; REAL_OF_NUM_LE] THEN
    MATCH_MP_TAC CARD_SUBSET THEN REWRITE_TAC[FINITE_NUM_RANGE_LE] THEN
    REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN MESON_TAC[PRIME_IMP_NZ; LE_1];
    ALL_TAC] THEN
  MATCH_MP_TAC(REAL_ARITH
   `a <= (&72 * b) * z /\ c' <= c * z ==> a + c' <= (&72 * b + c) * z`) THEN
  CONJ_TAC THENL
   [TRANS_TAC REAL_LE_TRANS `(abs B * li) * &18 / log x` THEN CONJ_TAC THENL
     [MATCH_MP_TAC REAL_LE_LMUL THEN
      ASM_SIMP_TAC[REAL_LE_MUL; REAL_ABS_POS];
      ALL_TAC] THEN
    TRANS_TAC REAL_LE_TRANS `(abs B * &4 * x / log x) * &18 / log x` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC REAL_LE_RMUL THEN CONJ_TAC THENL
       [MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REWRITE_TAC[REAL_ABS_POS];
        MATCH_MP_TAC REAL_LE_DIV THEN ASM_REAL_ARITH_TAC];
      REWRITE_TAC[real_div; REAL_POW_2; REAL_INV_MUL] THEN REAL_ARITH_TAC];
    TRANS_TAC REAL_LE_TRANS `C * sqrt x * y * log x` THEN CONJ_TAC THENL
     [REPEAT(MATCH_MP_TAC REAL_LE_LMUL THEN CONJ_TAC THENL
       [ASM_REAL_ARITH_TAC; ALL_TAC]) THEN
      MATCH_MP_TAC REAL_LE_RMUL THEN ASM_REAL_ARITH_TAC;
      EXPAND_TAC "y" THEN MATCH_MP_TAC REAL_EQ_IMP_LE THEN
      SUBGOAL_THEN `~(log x = &0)` MP_TAC THENL
       [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
      UNDISCH_TAC `sqrt x pow 2 = x` THEN CONV_TAC REAL_FIELD]]);;

(* ------------------------------------------------------------------------- *)
(* The four ranges cover. Let (log x)/6 < m + 1. A prime p <= x with the     *)
(* primitive root a lies in the set of range 1 for m, and a prime of that    *)
(* set without the primitive root a lies in the set of range 2, 3 or 4,      *)
(* since the index then has a prime factor q > m, and so q > (log x)/6. So   *)
(* if the count of range 1 is within b1 of a number e and the counts of      *)
(* ranges 2, 3, 4 are at most b2, b3, b4, the number of the primes p <= x    *)
(* with the primitive root a is within b1 + b2 + b3 + b4 of e.               *)
(* ------------------------------------------------------------------------- *)

let ARTIN_COVER = prove
 (`!a x m e b1 b2 b3 b4.
        log x / &6 < &m + &1 /\
        abs(&(CARD {p | prime p /\ &p <= x /\ ~(&p divides a) /\
                        !q. prime q /\ q <= m
                            ==> ~(q divides
                                  (p - 1) DIV
                                  order p (num_of_int(a rem &p)))}) - e)
        <= b1 /\
        &(CARD {p | prime p /\ &p <= x /\ ~(&p divides a) /\
                    ?q. prime q /\ log x / &6 < &q /\
                        &q <= sqrt x / log x pow 3 /\
                        q divides
                        (p - 1) DIV order p (num_of_int(a rem &p))}) <= b2 /\
        &(CARD {p | prime p /\ &p <= x /\
                    ?q. prime q /\ sqrt x / log x pow 3 < &q /\
                        &q <= sqrt x * log x /\ (p == 1) (mod q)}) <= b3 /\
        &(CARD {p | prime p /\ &p <= x /\ ~(&p divides a) /\
                    ?q. prime q /\ sqrt x * log x < &q /\
                        q divides
                        (p - 1) DIV order p (num_of_int(a rem &p))}) <= b4
        ==> abs(&(CARD {p | prime p /\ &p <= x /\
                            !n. ((a:int) pow n == &1) (mod &p) <=>
                                (p - 1) divides n}) - e)
            <= b1 + b2 + b3 + b4`,
  let lemma = prove
   (`!s n n1 m2 m3 m4:A->bool.
        FINITE s /\ n SUBSET n1 /\ n1 SUBSET n UNION m2 UNION m3 UNION m4 /\
        n SUBSET s /\ m2 SUBSET s /\ m3 SUBSET s /\ m4 SUBSET s
        ==> !e b1 b2 b3 b4.
                abs(&(CARD n1) - e) <= b1 /\ &(CARD m2) <= b2 /\
                &(CARD m3) <= b3 /\ &(CARD m4) <= b4
                ==> abs(&(CARD n) - e) <= b1 + b2 + b3 + b4`,
    SMT_TAC[CARD_SUBSET; CARD_UNION_LE; FINITE_SUBSET; FINITE_UNION;
            REAL_OF_NUM_ADD; REAL_OF_NUM_LE]) in
  REPEAT GEN_TAC THEN DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN
  MAP_EVERY (fun v -> SPEC_TAC(v,v))
   [`b4:real`; `b3:real`; `b2:real`; `b1:real`; `e:real`] THEN
  MATCH_MP_TAC lemma THEN
  EXISTS_TAC `{p | prime p /\ &p <= x}` THEN
  REWRITE_TAC[FINITE_PRIMES_LE_REAL] THEN
  REWRITE_TAC[SUBSET; IN_UNION; IN_ELIM_THM] THEN
  REPEAT CONJ_TAC THEN X_GEN_TAC `p:num` THEN
  ASM_CASES_TAC `prime p` THEN ASM_REWRITE_TAC[] THEN
  ASM_CASES_TAC `&p <= x` THEN ASM_REWRITE_TAC[] THEN
  ASM_SIMP_TAC[ARTIN_PRIMITIVE_INDEX] THEN
  ASM_SMT_TAC[ARTIN_INDEX; PRIME_FACTOR; PRIME_1; DIVIDES_ONE;
              REAL_OF_NUM_LE; REAL_OF_NUM_ADD; REAL_OF_NUM_LT]);;

(* ------------------------------------------------------------------------- *)
(* The four ranges together, for |a| >= 2: Hooley's formula with the sum of  *)
(* the mu(k) d(k) over the divisors k of primorial m in the place of the     *)
(* density, m being the integer part of (log x)/6.                           *)
(* ------------------------------------------------------------------------- *)

let ARTIN_RANGES = prove
 (`!a d. &2 <= abs a /\
         (?C. !k x. squarefree k /\ &2 <= x
                    ==> abs(&(CARD {p | prime p /\ &p <= x /\
                                        (p == 1) (mod k) /\
                                        ((a:int) pow ((p - 1) DIV k) == &1)
                                        (mod &p)}) -
                            d k * real_integral (real_interval[&2,x])
                                                (\t. inv(log t)))
                        <= C * sqrt x * log(&k * x)) /\
         (?B. !q. prime q ==> d q <= B / &q pow 2)
         ==> ?C X. !m x. X <= x /\ &m <= log x / &6 /\ log x / &6 < &m + &1
                         ==> abs(&(CARD {p | prime p /\ &p <= x /\
                                             !n. ((a:int) pow n == &1)
                                                 (mod &p) <=>
                                                 (p - 1) divides n}) -
                                 sum {k | k divides primorial m}
                                     (\k. mobius k * d k) *
                                 real_integral (real_interval[&2,x])
                                               (\t. inv(log t)))
                             <= C * x * log(log x) / log x pow 2`,
  let lemma = prove
   (`!c g h. &0 <= g /\ g <= h ==> c * g <= abs c * h`,
    REPEAT STRIP_TAC THEN TRANS_TAC REAL_LE_TRANS `abs c * g` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC REAL_LE_RMUL; MATCH_MP_TAC REAL_LE_LMUL] THEN
    ASM_REAL_ARITH_TAC) in
  REPEAT GEN_TAC THEN DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN
  DISCH_THEN(fun th ->
    X_CHOOSE_TAC `C1:real` (MATCH_MP ARTIN_RANGE_1 (CONJUNCT1 th)) THEN
    X_CHOOSE_THEN `C2:real` (X_CHOOSE_TAC `X2:real`)
     (MATCH_MP ARTIN_RANGE_2 th)) THEN
  X_CHOOSE_THEN `C3:real` (X_CHOOSE_TAC `X3:real`) ARTIN_RANGE_3 THEN
  MP_TAC(SPEC `a:int` ARTIN_RANGE_4) THEN ASM_REWRITE_TAC[] THEN
  ABBREV_TAC `C4 = log(real_of_int(max a (&1 - a))) / log(&2)` THEN
  DISCH_TAC THEN
  MAP_EVERY EXISTS_TAC
   [`abs C1 + abs C2 + abs C3 + abs C4`; `abs X2 + abs X3 + exp(&12)`] THEN
  MAP_EVERY X_GEN_TAC [`m:num`; `x:real`] THEN STRIP_TAC THEN
  SUBGOAL_THEN `X2 <= x /\ X3 <= x /\ exp(&12) <= x` STRIP_ASSUME_TAC THENL
   [MP_TAC(SPEC `&12` REAL_EXP_POS_LT) THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP ARTIN_LOG_LARGE) THEN
  TRANS_TAC REAL_LE_TRANS
   `C1 * x / log x pow 2 + C2 * x / log x pow 2 +
    C3 * x * log(log x) / log x pow 2 + C4 * x / log x pow 2` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC ARTIN_COVER THEN EXISTS_TAC `m:num` THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `&0 <= x / log x pow 2 /\
    x / log x pow 2 <= x * log(log x) / log x pow 2`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[real_div] THEN CONJ_TAC THENL
     [MATCH_MP_TAC REAL_LE_MUL THEN
      REWRITE_TAC[REAL_LE_INV_EQ; REAL_LE_POW_2] THEN ASM_REAL_ARITH_TAC;
      MATCH_MP_TAC REAL_LE_LMUL THEN
      CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
      GEN_REWRITE_TAC LAND_CONV [GSYM REAL_MUL_LID] THEN
      MATCH_MP_TAC REAL_LE_RMUL THEN
      ASM_REWRITE_TAC[REAL_LE_INV_EQ; REAL_LE_POW_2]];
    ALL_TAC] THEN
  MP_TAC(SPECL [`C1:real`; `x / log x pow 2`;
                `x * log(log x) / log x pow 2`] lemma) THEN
  MP_TAC(SPECL [`C2:real`; `x / log x pow 2`;
                `x * log(log x) / log x pow 2`] lemma) THEN
  MP_TAC(SPECL [`C3:real`; `x * log(log x) / log x pow 2`;
                `x * log(log x) / log x pow 2`] lemma) THEN
  MP_TAC(SPECL [`C4:real`; `x / log x pow 2`;
                `x * log(log x) / log x pow 2`] lemma) THEN
  ASM_REAL_ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* The asymptotic formula for large x, for a number A that the sums of the   *)
(* mu(k) d(k) over the divisors of primorial m approach at the rate 1/m:     *)
(* from m0 on they are within B / m of A. For x >= exp(12) + exp(6 m0) the   *)
(* integer part m of (log x)/6 is at least m0 and at least (log x)/12, so    *)
(* the sum is within 12 |B| / log x of A, and the logarithmic integral is at *)
(* most 4 x / log x.                                                         *)
(* ------------------------------------------------------------------------- *)

let ARTIN_HOOLEY_LARGE = prove
 (`!a d A.
        &2 <= abs a /\
        (?C. !k x. squarefree k /\ &2 <= x
                   ==> abs(&(CARD {p | prime p /\ &p <= x /\
                                       (p == 1) (mod k) /\
                                       ((a:int) pow ((p - 1) DIV k) == &1)
                                       (mod &p)}) -
                           d k * real_integral (real_interval[&2,x])
                                               (\t. inv(log t)))
                       <= C * sqrt x * log(&k * x)) /\
        (?B. !q. prime q ==> d q <= B / &q pow 2) /\
        (?B m0. !m. m0 <= m
                    ==> abs(sum {k | k divides primorial m}
                                (\k. mobius k * d k) - A) <= B / &m)
        ==> ?C X. !x. X <= x
                      ==> abs(&(CARD {p | prime p /\ &p <= x /\
                                          !n. ((a:int) pow n == &1)
                                              (mod &p) <=>
                                              (p - 1) divides n}) -
                              A * real_integral (real_interval[&2,x])
                                                (\t. inv(log t)))
                          <= C * x * log(log x) / log x pow 2`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(MP_TAC o MATCH_MP
   (TAUT `a /\ b /\ c /\ d ==> (a /\ b /\ c) /\ d`)) THEN
  DISCH_THEN(CONJUNCTS_THEN2
   (X_CHOOSE_THEN `C:real` (X_CHOOSE_THEN `X:real` (LABEL_TAC "R")) o
    MATCH_MP ARTIN_RANGES)
   (X_CHOOSE_THEN `B:real` (X_CHOOSE_THEN `m0:num` (LABEL_TAC "A")))) THEN
  MAP_EVERY EXISTS_TAC
   [`abs C + &48 * abs B`; `abs X + exp(&12) + exp(&6 * &m0)`] THEN
  X_GEN_TAC `x:real` THEN DISCH_TAC THEN
  SUBGOAL_THEN `X <= x /\ exp(&12) <= x /\ exp(&6 * &m0) <= x`
  STRIP_ASSUME_TAC THENL
   [MP_TAC(SPEC `&12` REAL_EXP_POS_LT) THEN
    MP_TAC(SPEC `&6 * &m0` REAL_EXP_POS_LT) THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP ARTIN_LOG_LARGE) THEN
  MP_TAC(SPEC `log x / &6` ARTIN_NUM_FLOOR) THEN
  ANTS_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `m:num` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `1 <= m /\ m0 <= m` STRIP_ASSUME_TAC THENL
   [MP_TAC(SPECL [`exp(&6 * &m0)`; `x:real`] LOG_MONO_LE_IMP) THEN
    ASM_REWRITE_TAC[LOG_EXP; REAL_EXP_POS_LT] THEN
    FIRST_ASSUM(fun th -> REWRITE_TAC[GSYM th]) THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `inv(&m) <= &12 / log x` ASSUME_TAC THENL
   [SUBGOAL_THEN `&12 / log x = inv(log x / &12)` SUBST1_TAC THENL
     [REWRITE_TAC[REAL_INV_DIV]; ALL_TAC] THEN
    MATCH_MP_TAC REAL_LE_INV2 THEN
    UNDISCH_TAC `1 <= m` THEN REWRITE_TAC[GSYM REAL_OF_NUM_LE] THEN
    ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  REMOVE_THEN "A" (MP_TAC o SPEC `m:num`) THEN
  REMOVE_THEN "R" (MP_TAC o SPECL [`m:num`; `x:real`]) THEN
  MP_TAC(SPEC `x:real` ARTIN_LI_LE) THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC `li = real_integral (real_interval[&2,x]) (\t. inv(log t))` THEN
  ABBREV_TAC
   `s = sum {k | k divides primorial m} (\k. mobius k * d k)` THEN
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `abs((s - A) * li) <= (&48 * abs B) * x * log(log x) / log x pow 2 /\
    C * x * log(log x) / log x pow 2 <= abs C * x * log(log x) / log x pow 2`
  MP_TAC THENL [ALL_TAC; ASM_REAL_ARITH_TAC] THEN
  SUBGOAL_THEN `&0 <= x * log(log x) / log x pow 2` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_LE_MUL THEN
    CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    MATCH_MP_TAC REAL_LE_DIV THEN REWRITE_TAC[REAL_LE_POW_2] THEN
    ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  CONJ_TAC THENL
   [ALL_TAC; MATCH_MP_TAC REAL_LE_RMUL THEN ASM_REWRITE_TAC[] THEN
             REAL_ARITH_TAC] THEN
  REWRITE_TAC[REAL_ABS_MUL] THEN
  TRANS_TAC REAL_LE_TRANS `(abs B * &12 / log x) * (&4 * x / log x)` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC REAL_LE_MUL2 THEN REWRITE_TAC[REAL_ABS_POS] THEN
    CONJ_TAC THENL [ALL_TAC; ASM_REAL_ARITH_TAC] THEN
    TRANS_TAC REAL_LE_TRANS `abs B * inv(&m)` THEN CONJ_TAC THENL
     [TRANS_TAC REAL_LE_TRANS `B / &m` THEN ASM_REWRITE_TAC[real_div] THEN
      MATCH_MP_TAC REAL_LE_RMUL THEN
      REWRITE_TAC[REAL_LE_INV_EQ; REAL_POS] THEN REAL_ARITH_TAC;
      MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REWRITE_TAC[REAL_ABS_POS]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(abs B * &12 / log x) * (&4 * x / log x) =
    (&48 * abs B) * x * &1 / log x pow 2`
  SUBST1_TAC THENL
   [REWRITE_TAC[real_div; REAL_POW_2; REAL_INV_MUL] THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  REPEAT(MATCH_MP_TAC REAL_LE_LMUL THEN CONJ_TAC THENL
   [ASM_REAL_ARITH_TAC; ALL_TAC]) THEN
  SUBGOAL_THEN `&0 < log x pow 2` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_POW_LT THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  ASM_SIMP_TAC[REAL_LE_DIV2_EQ]);;

(* ------------------------------------------------------------------------- *)
(* The same on a bounded range 3 <= x <= X, for every number A: there both   *)
(* sides are at most a multiple of x, as there are at most x primes up to x, *)
(* the logarithmic integral is at most 4 x, and                              *)
(* log(log x) >= log(log 3) > 0.                                             *)
(* ------------------------------------------------------------------------- *)

let ARTIN_HOOLEY_SMALL = prove
 (`!a A X.
        ?C. !x. &3 <= x /\ x <= X
                ==> abs(&(CARD {p | prime p /\ &p <= x /\
                                    !n. ((a:int) pow n == &1) (mod &p) <=>
                                        (p - 1) divides n}) -
                        A * real_integral (real_interval[&2,x])
                                          (\t. inv(log t)))
                    <= C * x * log(log x) / log x pow 2`,
  REPEAT GEN_TAC THEN
  EXISTS_TAC `(&1 + &4 * abs A) * log X pow 2 / log(log(&3))` THEN
  X_GEN_TAC `x:real` THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `log x <= log X /\ &1 <= log x /\
    &0 < log(log(&3)) /\ log(log(&3)) <= log(log x)`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[LOG_3_LOWER; LOG_MONO_LE_IMP; LOG_POS_LT]; ALL_TAC] THEN
  MP_TAC(SPEC `x:real` ARTIN_LI_LE) THEN
  ANTS_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  ABBREV_TAC `li = real_integral (real_interval[&2,x]) (\t. inv(log t))` THEN
  STRIP_TAC THEN
  SUBGOAL_THEN
   `&(CARD {p | prime p /\ &p <= x /\
                !n. ((a:int) pow n == &1) (mod &p) <=> (p - 1) divides n})
    <= x`
  ASSUME_TAC THENL
   [TRANS_TAC REAL_LE_TRANS `&(CARD {m | 1 <= m /\ &m <= x})` THEN
    CONJ_TAC THENL
     [REWRITE_TAC[REAL_OF_NUM_LE] THEN MATCH_MP_TAC CARD_SUBSET THEN
      REWRITE_TAC[FINITE_NUM_RANGE_LE; SUBSET; IN_ELIM_THM] THEN
      MESON_TAC[PRIME_IMP_NZ; LE_1];
      MATCH_MP_TAC CARD_NUM_LE_REAL THEN ASM_REAL_ARITH_TAC];
    ALL_TAC] THEN
  TRANS_TAC REAL_LE_TRANS `(&1 + &4 * abs A) * x` THEN CONJ_TAC THENL
   [SUBGOAL_THEN `abs(A * li) <= abs A * &4 * x` MP_TAC THENL
     [REWRITE_TAC[REAL_ABS_MUL] THEN MATCH_MP_TAC REAL_LE_LMUL THEN
      REWRITE_TAC[REAL_ABS_POS] THEN
      TRANS_TAC REAL_LE_TRANS `&4 * x / log x` THEN
      CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
      MATCH_MP_TAC REAL_LE_LMUL THEN REWRITE_TAC[REAL_POS] THEN
      ASM_SIMP_TAC[REAL_LE_LDIV_EQ; REAL_ARITH `&1 <= l ==> &0 < l`] THEN
      GEN_REWRITE_TAC LAND_CONV [GSYM REAL_MUL_RID] THEN
      MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REAL_ARITH_TAC;
      MP_TAC(SPEC
       `CARD {p | prime p /\ &p <= x /\
                  !n. ((a:int) pow n == &1) (mod &p) <=> (p - 1) divides n}`
       REAL_POS) THEN
      ASM_REAL_ARITH_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `((&1 + &4 * abs A) * log X pow 2 / log(log(&3))) *
    x * log(log x) / log x pow 2 =
    ((&1 + &4 * abs A) * x) *
    (log X pow 2 * log(log x)) / (log(log(&3)) * log x pow 2)`
  SUBST1_TAC THENL
   [REWRITE_TAC[real_div; REAL_INV_MUL] THEN REAL_ARITH_TAC; ALL_TAC] THEN
  GEN_REWRITE_TAC LAND_CONV [GSYM REAL_MUL_RID] THEN
  MATCH_MP_TAC REAL_LE_LMUL THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC REAL_LE_MUL THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `&0 < log(log(&3)) * log x pow 2` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_LT_MUL THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC REAL_POW_LT THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  ASM_SIMP_TAC[REAL_LE_RDIV_EQ; REAL_MUL_LID] THEN
  GEN_REWRITE_TAC RAND_CONV [REAL_MUL_SYM] THEN
  MATCH_MP_TAC REAL_LE_MUL2 THEN REWRITE_TAC[REAL_LE_POW_2] THEN
  ASM_SIMP_TAC[REAL_LT_IMP_LE] THEN MATCH_MP_TAC REAL_POW_LE2 THEN
  ASM_REAL_ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* Hooley's sieve for a base a with |a| >= 2 and a function d. If the primes *)
(* p <= x with p == 1 (mod k) and a^((p - 1)/k) == 1 (mod p) are counted by  *)
(* d(k) Li(x) with an error of at most C sqrt(x) log(k x) for squarefree k,  *)
(* if d(q) <= B / q^2 at the primes q, and if the sums of the mu(k) d(k)     *)
(* over the divisors k of primorial m are within B / m of A from some m0 on, *)
(* then the number of the primes p <= x with the primitive root a is         *)
(* A Li(x) with Hooley's error term.                                         *)
(* ------------------------------------------------------------------------- *)

let ARTIN_HOOLEY_SIEVE = prove
 (`!a d A.
        &2 <= abs a /\
        (?C. !k x. squarefree k /\ &2 <= x
                   ==> abs(&(CARD {p | prime p /\ &p <= x /\
                                       (p == 1) (mod k) /\
                                       ((a:int) pow ((p - 1) DIV k) == &1)
                                       (mod &p)}) -
                           d k * real_integral (real_interval[&2,x])
                                               (\t. inv(log t)))
                       <= C * sqrt x * log(&k * x)) /\
        (?B. !q. prime q ==> d q <= B / &q pow 2) /\
        (?B m0. !m. m0 <= m
                    ==> abs(sum {k | k divides primorial m}
                                (\k. mobius k * d k) - A) <= B / &m)
        ==> ?C. !x. &3 <= x
                    ==> abs(&(CARD {p | prime p /\ &p <= x /\
                                        !n. ((a:int) pow n == &1)
                                            (mod &p) <=>
                                            (p - 1) divides n}) -
                            A * real_integral (real_interval[&2,x])
                                              (\t. inv(log t)))
                        <= C * x * log(log x) / log x pow 2`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(X_CHOOSE_THEN `C1:real` (X_CHOOSE_TAC `X:real`) o
    MATCH_MP ARTIN_HOOLEY_LARGE) THEN
  X_CHOOSE_TAC `C2:real`
   (SPECL [`a:int`; `A:real`; `X:real`] ARTIN_HOOLEY_SMALL) THEN
  EXISTS_TAC `abs C1 + abs C2` THEN X_GEN_TAC `x:real` THEN DISCH_TAC THEN
  SUBGOAL_THEN `&0 <= x * log(log x) / log x pow 2` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_LE_MUL THEN
    CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    MATCH_MP_TAC REAL_LE_DIV THEN REWRITE_TAC[REAL_LE_POW_2] THEN
    MATCH_MP_TAC LOG_POS THEN
    MP_TAC(SPECL [`&3`; `x:real`] LOG_MONO_LE_IMP) THEN
    MP_TAC LOG_3_LOWER THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  DISJ_CASES_TAC(REAL_ARITH `X <= x \/ x <= X`) THENL
   [TRANS_TAC REAL_LE_TRANS `C1 * x * log(log x) / log x pow 2`;
    TRANS_TAC REAL_LE_TRANS `C2 * x * log(log x) / log x pow 2`] THEN
  ASM_SIMP_TAC[] THEN MATCH_MP_TAC REAL_LE_RMUL THEN
  ASM_REWRITE_TAC[] THEN REAL_ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* The logarithmic integral against n / log n: Li(n) log n / n tends to 1,   *)
(* by the prime number theorem and the estimate of pi(x) - Li(x) under the   *)
(* Riemann hypothesis (any o(x / log x) would do).                           *)
(* ------------------------------------------------------------------------- *)

let ARTIN_LI_PNT = prove
 (`((\n. real_integral (real_interval[&2,&n]) (\t. inv(log t)) *
         log(&n) / &n) ---> &1) sequentially`,
  X_CHOOSE_TAC `C:real` VON_KOCH_PI THEN
  MATCH_MP_TAC REALLIM_TRANSFORM THEN
  EXISTS_TAC `\n. &(CARD {p | prime p /\ p <= n}) / (&n / log(&n))` THEN
  REWRITE_TAC[PNT] THEN MATCH_MP_TAC REALLIM_NULL_COMPARISON THEN
  EXISTS_TAC `\n. (&216 * abs C) * inv(log(&n))` THEN CONJ_TAC THENL
   [ALL_TAC;
    MATCH_MP_TAC REALLIM_NULL_LMUL THEN REWRITE_TAC[REALLIM_1_OVER_LOG]] THEN
  REWRITE_TAC[EVENTUALLY_SEQUENTIALLY] THEN EXISTS_TAC `2` THEN
  X_GEN_TAC `n:num` THEN DISCH_TAC THEN
  SUBGOAL_THEN `&2 <= &n` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[REAL_OF_NUM_LE]; ALL_TAC] THEN
  SUBGOAL_THEN
   `&0 < &n /\ &0 < log(&n) /\ &0 < sqrt(&n) /\ sqrt(&n) pow 2 = &n /\
    log(&n) pow 3 <= &216 * sqrt(&n)`
  MP_TAC THENL
   [REPEAT CONJ_TAC THENL
     [ASM_REAL_ARITH_TAC;
      MATCH_MP_TAC LOG_POS_LT THEN ASM_REAL_ARITH_TAC;
      MATCH_MP_TAC SQRT_POS_LT THEN ASM_REAL_ARITH_TAC;
      MATCH_MP_TAC SQRT_POW_2 THEN ASM_REAL_ARITH_TAC;
      MP_TAC(SPECL [`3`; `&n`] LOG_POW_LE_SQRT) THEN
      CONV_TAC REAL_RAT_REDUCE_CONV THEN DISCH_THEN MATCH_MP_TAC THEN
      ASM_REAL_ARITH_TAC];
    ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `&n`) THEN
  ASM_REWRITE_TAC[REAL_OF_NUM_LE] THEN
  MAP_EVERY ABBREV_TAC
   [`s = sqrt(&n)`; `l = log(&n)`;
    `li = real_integral (real_interval[&2,&n]) (\t. inv(log t))`;
    `pn = &(CARD {p | prime p /\ p <= n})`] THEN
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `pn / (&n / l) - li * l / &n = (pn - li) * l / &n`
  SUBST1_TAC THENL
   [MAP_EVERY UNDISCH_TAC [`&0 < &n`; `&0 < l`] THEN CONV_TAC REAL_FIELD;
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 <= l / &n` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_LE_DIV THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  REWRITE_TAC[REAL_ABS_MUL] THEN
  FIRST_ASSUM(SUBST1_TAC o GEN_REWRITE_RULE I [GSYM REAL_ABS_REFL]) THEN
  TRANS_TAC REAL_LE_TRANS `(abs C * s * l) * l / &n` THEN CONJ_TAC THENL
   [MATCH_MP_TAC REAL_LE_RMUL THEN ASM_REWRITE_TAC[] THEN
    TRANS_TAC REAL_LE_TRANS `C * s * l:real` THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC REAL_LE_RMUL THEN
    CONJ_TAC THENL [REAL_ARITH_TAC; ALL_TAC] THEN
    MATCH_MP_TAC REAL_LE_MUL THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(abs C * s * l) * l / &n = abs C * l pow 3 / (s * l) /\
    (&216 * abs C) * inv l = abs C * (&216 * s) / (s * l)`
  (CONJUNCTS_THEN SUBST1_TAC) THENL
   [UNDISCH_THEN `s pow 2 = &n` (SUBST1_TAC o SYM) THEN
    MAP_EVERY UNDISCH_TAC [`&0 < s`; `&0 < l`] THEN CONV_TAC REAL_FIELD;
    ALL_TAC] THEN
  MATCH_MP_TAC REAL_LE_LMUL THEN REWRITE_TAC[REAL_ABS_POS] THEN
  ASM_SIMP_TAC[REAL_LE_DIV2_EQ; REAL_LT_MUL]);;

(* ------------------------------------------------------------------------- *)
(* The density, for any set of primes. Let P be a property of primes and     *)
(* N(x) the number of the primes p <= x with P. If |N(x) - A Li(x)| <= E(x)  *)
(* for x >= 3 and E(n) log(n) / n tends to 0, then N(n) log(n) / n tends to  *)
(* A, and so does N(n) / pi(n), pi(n) being the number of the primes up to   *)
(* n. For N(n) log(n) / n differs from A Li(n) log(n) / n, which tends to A  *)
(* (ARTIN_LI_PNT), by at most E(n) log(n) / n for n >= 3; and N(n) / pi(n)   *)
(* is for n >= 2 the quotient of N(n) log(n) / n by pi(n) / (n / log n),     *)
(* which tends to 1 (PNT).                                                   *)
(* ------------------------------------------------------------------------- *)

let ARTIN_DENSITY_LIMIT_GENERAL = prove
 (`!P A E.
        (!x. &3 <= x
             ==> abs(&(CARD {p | prime p /\ &p <= x /\ P p}) -
                     A * real_integral (real_interval[&2,x])
                                       (\t. inv(log t)))
                 <= E x) /\
        ((\n. E(&n) * log(&n) / &n) ---> &0) sequentially
        ==> ((\n. &(CARD {p | prime p /\ p <= n /\ P p}) * log(&n) / &n)
             ---> A) sequentially /\
            ((\n. &(CARD {p | prime p /\ p <= n /\ P p}) /
                  &(CARD {p | prime p /\ p <= n})) ---> A) sequentially`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MATCH_MP_TAC(TAUT `a /\ (a ==> b) ==> a /\ b`) THEN CONJ_TAC THENL
   [MATCH_MP_TAC REALLIM_TRANSFORM THEN
    EXISTS_TAC
     `\n. A * real_integral (real_interval[&2,&n]) (\t. inv(log t)) *
              log(&n) / &n` THEN
    CONJ_TAC THENL
     [ALL_TAC;
      MP_TAC(SPEC `A:real` (MATCH_MP REALLIM_LMUL ARTIN_LI_PNT)) THEN
      REWRITE_TAC[REAL_MUL_RID]] THEN
    MATCH_MP_TAC REALLIM_NULL_COMPARISON THEN
    EXISTS_TAC `\n. E(&n) * log(&n) / &n` THEN ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[EVENTUALLY_SEQUENTIALLY] THEN EXISTS_TAC `3` THEN
    X_GEN_TAC `n:num` THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `&n`) THEN
    ASM_REWRITE_TAC[REAL_OF_NUM_LE] THEN
    SUBGOAL_THEN `&0 <= log(&n) / &n` MP_TAC THENL
     [MATCH_MP_TAC REAL_LE_DIV THEN REWRITE_TAC[REAL_POS] THEN
      MATCH_MP_TAC LOG_POS THEN REWRITE_TAC[REAL_OF_NUM_LE] THEN
      ASM_ARITH_TAC;
      ALL_TAC] THEN
    SPEC_TAC(`log(&n) / &n`,`y:real`) THEN GEN_TAC THEN REPEAT DISCH_TAC THEN
    REWRITE_TAC[REAL_ARITH `a * li * y - c * y = --((c - a * li) * y)`] THEN
    REWRITE_TAC[REAL_ABS_NEG; REAL_ABS_MUL] THEN
    ASM_SIMP_TAC[REAL_ARITH `&0 <= y ==> abs y = y`; REAL_LE_RMUL];
    DISCH_TAC THEN
    MP_TAC(ISPECL
     [`sequentially`;
      `\n. &(CARD {p | prime p /\ p <= n /\ P p}) * log(&n) / &n`;
      `\n. &(CARD {p | prime p /\ p <= n}) / (&n / log(&n))`;
      `A:real`; `&1`] REALLIM_DIV) THEN
    ASM_REWRITE_TAC[PNT; REAL_DIV_1; REAL_OF_NUM_EQ; ARITH_EQ] THEN
    MATCH_MP_TAC(REWRITE_RULE[IMP_CONJ] REALLIM_TRANSFORM_EVENTUALLY) THEN
    REWRITE_TAC[EVENTUALLY_SEQUENTIALLY] THEN EXISTS_TAC `2` THEN
    X_GEN_TAC `n:num` THEN DISCH_TAC THEN
    SUBGOAL_THEN `&0 < &n /\ &0 < log(&n)` MP_TAC THENL
     [CONJ_TAC THENL [ALL_TAC; MATCH_MP_TAC LOG_POS_LT] THEN
      REWRITE_TAC[REAL_OF_NUM_LT] THEN ASM_ARITH_TAC;
      ALL_TAC] THEN
    REWRITE_TAC[real_div; REAL_INV_MUL; REAL_INV_INV] THEN
    SPEC_TAC(`inv(&(CARD {p | prime p /\ p <= n}))`,`b:real`) THEN
    CONV_TAC REAL_FIELD]);;

(* ------------------------------------------------------------------------- *)
(* The density. If the number N(x) of the primes p <= x with the primitive   *)
(* root a is A Li(x) with Hooley's error term, then N(n) log(n) / n tends to *)
(* A: by the prime number theorem the proportion of these primes among the   *)
(* primes is A. This is ARTIN_DENSITY_LIMIT_GENERAL for the error term       *)
(* E(x) = C x log(log x) / log(x)^2: for n >= 3 the number                   *)
(* E(n) log(n) / n = C log(log n) / log n is at most 2 |C| / sqrt(log n) in  *)
(* absolute value, as log(log n) <= 2 sqrt(log n) (LOG_POW_LE_SQRT).         *)
(* ------------------------------------------------------------------------- *)

let ARTIN_DENSITY_LIMIT = prove
 (`!a A. (?C. !x. &3 <= x
                  ==> abs(&(CARD {p | prime p /\ &p <= x /\
                                      !n. ((a:int) pow n == &1) (mod &p) <=>
                                          (p - 1) divides n}) -
                          A * real_integral (real_interval[&2,x])
                                            (\t. inv(log t)))
                      <= C * x * log(log x) / log x pow 2)
         ==> ((\n. &(CARD {p | prime p /\ p <= n /\
                               !m. ((a:int) pow m == &1) (mod &p) <=>
                                   (p - 1) divides m}) *
                   log(&n) / &n) ---> A) sequentially`,
  REPEAT GEN_TAC THEN DISCH_THEN(X_CHOOSE_TAC `C:real`) THEN
  MP_TAC(ISPECL
   [`\p. !n. ((a:int) pow n == &1) (mod &p) <=> (p - 1) divides n`;
    `A:real`; `\x. C * x * log(log x) / log x pow 2`]
   ARTIN_DENSITY_LIMIT_GENERAL) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL [ALL_TAC; SIMP_TAC[]] THEN
  MATCH_MP_TAC REALLIM_NULL_COMPARISON THEN
  EXISTS_TAC `\n. (&2 * abs C) * sqrt(inv(log(&n)))` THEN CONJ_TAC THENL
   [ALL_TAC;
    MATCH_MP_TAC REALLIM_NULL_LMUL THEN
    MP_TAC(ISPECL [`sqrt`; `sequentially`; `\n. inv(log(&n))`; `&0`]
      REALLIM_REAL_CONTINUOUS_FUNCTION) THEN
    REWRITE_TAC[REAL_CONTINUOUS_AT_SQRT; REALLIM_1_OVER_LOG; SQRT_0]] THEN
  REWRITE_TAC[EVENTUALLY_SEQUENTIALLY] THEN EXISTS_TAC `3` THEN
  X_GEN_TAC `n:num` THEN DISCH_TAC THEN
  SUBGOAL_THEN `&3 <= &n` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[REAL_OF_NUM_LE]; ALL_TAC] THEN
  SUBGOAL_THEN `&1 <= log(&n)` ASSUME_TAC THENL
   [ASM_SMT_TAC[LOG_MONO_LE_IMP; LOG_3_LOWER]; ALL_TAC] THEN
  SUBGOAL_THEN
   `&0 < &n /\ &0 < sqrt(log(&n)) /\ sqrt(log(&n)) pow 2 = log(&n) /\
    &0 <= log(log(&n)) /\ log(log(&n)) <= &2 * sqrt(log(&n))`
  MP_TAC THENL
   [REPEAT CONJ_TAC THENL
     [ASM_REAL_ARITH_TAC;
      MATCH_MP_TAC SQRT_POS_LT THEN ASM_REAL_ARITH_TAC;
      MATCH_MP_TAC SQRT_POW_2 THEN ASM_REAL_ARITH_TAC;
      MATCH_MP_TAC LOG_POS THEN ASM_REWRITE_TAC[];
      MP_TAC(SPECL [`1`; `log(&n)`] LOG_POW_LE_SQRT) THEN
      ASM_REWRITE_TAC[REAL_POW_1; REAL_MUL_RID]];
    ALL_TAC] THEN
  REWRITE_TAC[SQRT_INV] THEN
  MAP_EVERY ABBREV_TAC [`l = log(&n)`; `w = sqrt l`; `ll = log l`] THEN
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `(C * &n * ll / l pow 2) * l / &n = C * ll / l /\
    (&2 * abs C) * inv w = abs C * (&2 * w) / l`
  (CONJUNCTS_THEN SUBST1_TAC) THENL
   [UNDISCH_THEN `w pow 2 = l` (SUBST1_TAC o SYM) THEN
    MAP_EVERY UNDISCH_TAC [`&0 < &n`; `&0 < w`] THEN CONV_TAC REAL_FIELD;
    ALL_TAC] THEN
  REWRITE_TAC[REAL_ABS_MUL] THEN MATCH_MP_TAC REAL_LE_LMUL THEN
  REWRITE_TAC[REAL_ABS_POS] THEN
  SUBGOAL_THEN `abs(ll / l) = ll / l` SUBST1_TAC THENL
   [REWRITE_TAC[REAL_ABS_REFL] THEN MATCH_MP_TAC REAL_LE_DIV THEN
    ASM_REAL_ARITH_TAC;
    ASM_SIMP_TAC[REAL_LE_DIV2_EQ; REAL_ARITH `&1 <= l ==> &0 < l`]]);;

(* ------------------------------------------------------------------------- *)
(* If N(n) log(n) / n tends to a number A > 0, there are infinitely many     *)
(* primes with the primitive root a: otherwise their number up to n, times   *)
(* log n / n, would tend to 0.                                               *)
(* ------------------------------------------------------------------------- *)

let ARTIN_INFINITE = prove
 (`!a A. &0 < A /\
         ((\n. &(CARD {p | prime p /\ p <= n /\
                           !m. ((a:int) pow m == &1) (mod &p) <=>
                               (p - 1) divides m}) *
               log(&n) / &n) ---> A) sequentially
         ==> INFINITE {p | prime p /\
                           !n. ((a:int) pow n == &1) (mod &p) <=>
                               (p - 1) divides n}`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[INFINITE] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `((\n. &(CARD {p | prime p /\ p <= n /\
                      !m. ((a:int) pow m == &1) (mod &p) <=>
                          (p - 1) divides m}) *
          log(&n) / &n) ---> &0) sequentially`
  ASSUME_TAC THENL
   [MATCH_MP_TAC REALLIM_NULL_COMPARISON THEN
    EXISTS_TAC
     `\n. &(CARD {p | prime p /\
                      !m. ((a:int) pow m == &1) (mod &p) <=>
                          (p - 1) divides m}) *
          log(&n) / &n` THEN
    CONJ_TAC THENL
     [REWRITE_TAC[EVENTUALLY_SEQUENTIALLY] THEN EXISTS_TAC `1` THEN
      X_GEN_TAC `n:num` THEN DISCH_TAC THEN
      SUBGOAL_THEN `&0 <= log(&n) / &n` ASSUME_TAC THENL
       [MATCH_MP_TAC REAL_LE_DIV THEN REWRITE_TAC[REAL_POS] THEN
        MATCH_MP_TAC LOG_POS THEN ASM_REWRITE_TAC[REAL_OF_NUM_LE];
        ALL_TAC] THEN
      REWRITE_TAC[REAL_ABS_MUL; REAL_ABS_NUM] THEN
      FIRST_ASSUM(SUBST1_TAC o GEN_REWRITE_RULE I [GSYM REAL_ABS_REFL]) THEN
      MATCH_MP_TAC REAL_LE_RMUL THEN ASM_REWRITE_TAC[REAL_OF_NUM_LE] THEN
      MATCH_MP_TAC CARD_SUBSET THEN ASM_REWRITE_TAC[] THEN SET_TAC[];
      MATCH_MP_TAC REALLIM_NULL_LMUL THEN REWRITE_TAC[REALLIM_LOG_OVER_N]];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`sequentially`;
    `\n. &(CARD {p | prime p /\ p <= n /\
                     !m. ((a:int) pow m == &1) (mod &p) <=>
                         (p - 1) divides m}) *
         log(&n) / &n`;
    `A:real`; `&0`] REALLIM_UNIQUE) THEN
  ASM_REWRITE_TAC[TRIVIAL_LIMIT_SEQUENTIALLY] THEN ASM_REAL_ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* Artin's conjecture for the number 2 with Hooley's error term: the sieve   *)
(* for a = 2 and d(k) = 1 / (k phi(k)). The count is KUMMER_2_SPLIT_COUNT,   *)
(* d(q) = 1 / (q (q - 1)) <= 2 / q^2, and the sum of the mu(k) / (k phi(k))  *)
(* over the divisors of primorial m is the product of the 1 - 1/(q (q - 1))  *)
(* over the primes q <= m, which for m >= 1 is within 1/m of Artin's         *)
(* constant. For the base 2 the congruences of integers are those of natural *)
(* numbers, and "2^n == 1 (mod p) exactly for the multiples n of p - 1" says *)
(* that order p 2 = p - 1.                                                   *)
(* ------------------------------------------------------------------------- *)

let ARTIN_PRIMITIVE_ROOT_2_HOOLEY = prove
 (`?A C. &0 < A /\
         ((\N. product {q | prime q /\ q <= N}
                       (\q. &1 - inv(&q * (&q - &1)))) ---> A)
         sequentially /\
         !x. &3 <= x
             ==> abs(&(CARD {p | prime p /\ &p <= x /\ order p 2 = p - 1}) -
                     A * real_integral (real_interval[&2,x])
                                       (\t. inv(log t)))
                 <= C * x * log(log x) / log x pow 2`,
  X_CHOOSE_THEN `A:real` STRIP_ASSUME_TAC ARTIN_CONSTANT THEN
  MP_TAC(SPECL [`&2:int`; `\k. inv(&k * &(phi k))`; `A:real`]
    ARTIN_HOOLEY_SIEVE) THEN
  REWRITE_TAC[INT_OF_NUM_POW; GSYM num_congruent; GSYM ORDER_UNIQUE_ALT] THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [CONV_TAC INT_REDUCE_CONV;
      MP_TAC KUMMER_2_SPLIT_COUNT THEN
      REWRITE_TAC[real_div; GSYM REAL_OF_NUM_MUL; REAL_MUL_AC];
      EXISTS_TAC `&2` THEN X_GEN_TAC `q:num` THEN DISCH_TAC THEN
      FIRST_ASSUM(ASSUME_TAC o MATCH_MP PRIME_GE_2) THEN
      SUBGOAL_THEN `&2 <= &q` ASSUME_TAC THENL
       [ASM_REWRITE_TAC[REAL_OF_NUM_LE]; ALL_TAC] THEN
      ASM_SIMP_TAC[PHI_PRIME; GSYM REAL_OF_NUM_SUB;
                   ARITH_RULE `2 <= q ==> 1 <= q`] THEN
      SUBGOAL_THEN `&2 / &q pow 2 = inv(&q pow 2 / &2)` SUBST1_TAC THENL
       [REWRITE_TAC[REAL_INV_DIV]; ALL_TAC] THEN
      MATCH_MP_TAC REAL_LE_INV2 THEN
      MP_TAC(SPECL [`&q`; `&q - &2`] REAL_LE_MUL) THEN ASM_REAL_ARITH_TAC;
      MAP_EVERY EXISTS_TAC [`&1`; `1`] THEN X_GEN_TAC `m:num` THEN
      DISCH_TAC THEN FIRST_X_ASSUM(MP_TAC o SPEC `m:num`) THEN
      ASM_REWRITE_TAC[GSYM real_div; ARTIN_EULER_PRODUCT_FINITE] THEN
      REWRITE_TAC[real_div; REAL_MUL_LID] THEN REAL_ARITH_TAC];
    DISCH_THEN(X_CHOOSE_TAC `C:real`) THEN
    MAP_EVERY EXISTS_TAC [`A:real`; `C:real`] THEN ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* Artin's conjecture for the number 2: the density of the primes with       *)
(* primitive root 2 among the primes is Artin's constant.                    *)
(* ------------------------------------------------------------------------- *)

let ARTIN_PRIMITIVE_ROOT_2 = prove
 (`?A. &0 < A /\
       ((\N. product {q | prime q /\ q <= N}
                     (\q. &1 - inv(&q * (&q - &1)))) ---> A)
       sequentially /\
       ((\n. &(CARD {p | prime p /\ p <= n /\ order p 2 = p - 1}) *
             log(&n) / &n) ---> A) sequentially`,
  X_CHOOSE_THEN `A:real` (X_CHOOSE_THEN `C:real` STRIP_ASSUME_TAC)
    ARTIN_PRIMITIVE_ROOT_2_HOOLEY THEN
  EXISTS_TAC `A:real` THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(SPECL [`&2:int`; `A:real`] ARTIN_DENSITY_LIMIT) THEN
  REWRITE_TAC[INT_OF_NUM_POW; GSYM num_congruent; GSYM ORDER_UNIQUE_ALT] THEN
  DISCH_THEN MATCH_MP_TAC THEN EXISTS_TAC `C:real` THEN ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* There are infinitely many primes with primitive root 2.                   *)
(* ------------------------------------------------------------------------- *)

let ARTIN_PRIMITIVE_ROOT_2_INFINITE = prove
 (`INFINITE {p | prime p /\ order p 2 = p - 1}`,
  X_CHOOSE_THEN `A:real` STRIP_ASSUME_TAC ARTIN_PRIMITIVE_ROOT_2 THEN
  MP_TAC(SPECL [`&2:int`; `A:real`] ARTIN_INFINITE) THEN
  ASM_REWRITE_TAC[INT_OF_NUM_POW; GSYM num_congruent;
                  GSYM ORDER_UNIQUE_ALT]);;

prioritize_real();;
prioritize_num();;
