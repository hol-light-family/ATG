(* ========================================================================= *)
(* The theorems of Landau and of Gronwall on the extreme orders of Euler's   *)
(* function and of the sum of the divisors.                                  *)
(*                                                                           *)
(*   LANDAU_TOTIENT                                                          *)
(*     |- (!e. &0 < e                                                        *)
(*             ==> ?N. !n. N <= n                                            *)
(*                         ==> exp(--euler_mascheroni) - e                   *)
(*                             <= &(phi n) * log(log(&n)) / &n) /\           *)
(*        (!e N. &0 < e                                                      *)
(*               ==> ?n. N <= n /\                                           *)
(*                       &(phi n) * log(log(&n)) / &n                        *)
(*                       <= exp(--euler_mascheroni) + e)                     *)
(*   GRONWALL_SIGMA                                                          *)
(*     |- (!e. &0 < e                                                        *)
(*             ==> ?N. !n. N <= n                                            *)
(*                         ==> &(sigma n)                                    *)
(*                             <= (exp(euler_mascheroni) + e) * &n *         *)
(*                                log(log(&n))) /\                           *)
(*        (!e N. &0 < e                                                      *)
(*               ==> ?n. N <= n /\                                           *)
(*                       (exp(euler_mascheroni) - e) * &n * log(log(&n))     *)
(*                       <= &(sigma n))                                      *)
(*                                                                           *)
(* In the usual notation, with gamma for Euler's constant:                   *)
(*   the lower limit of phi(n) log log n / n is exp(-gamma),                 *)
(*   the upper limit of sigma(n) / (n log log n) is exp(gamma),              *)
(* where phi(n) is the number of the m from 1 to n that are coprime to n and *)
(* sigma(n) is the sum of the divisors of n. The first is the theorem of     *)
(* E. Landau ("Ueber den Verlauf der zahlentheoretischen Funktion phi(x)",   *)
(* Archiv der Mathematik und Physik 5 (1903)), the second that of            *)
(* T. H. Gronwall ("Some asymptotic expressions in the theory of numbers",   *)
(* Transactions of the American Mathematical Society 14 (1913)); they are    *)
(* Theorems 328 and 323 of G. H. Hardy and E. M. Wright, An introduction to  *)
(* the theory of numbers, where they are proved in section 22.9. Each        *)
(* statement has two clauses, which together say what the limit is, without  *)
(* the notion of a lower or an upper limit: for every e > 0 the quotient     *)
(* phi(n) log log n / n is at least exp(-gamma) - e from some N on, and it   *)
(* is at most exp(-gamma) + e at some n beyond any given N; and the same for *)
(* sigma(n) / (n log log n) with exp(gamma) + e above and exp(gamma) - e     *)
(* below, the inequalities being multiplied by n log log n. No hypothesis is *)
(* used, and the file needs Extras/mertens_third.ml and HOL Light's library  *)
(* alone: its load reads no other file of this repository. Both theorems     *)
(* rest on the third theorem of Mertens with Euler's constant, along a       *)
(* sequence of real numbers that tends to infinity (MERTENS_THIRD_ALONG of   *)
(* Extras/mertens_third.ml). They are the theorems behind two criteria for   *)
(* the Riemann hypothesis, that of J.-L. Nicolas (1983) for phi at the       *)
(* products of the first primes and that of G. Robin (1984),                 *)
(* sigma(n) < exp(gamma) n log log n for all n > 5040. Nicolas's inequality  *)
(* for all large products of the first primes is proved, from the            *)
(* hypothesis, in Extras/nicolas_criterion.ml; for every product, and for    *)
(* Robin's inequality, explicit constants are needed, and those are not      *)
(* proved. In the statements:                                                *)
(*                                                                           *)
(* - n and N are natural numbers, & embeds them in the real numbers, and e   *)
(*   is a real number.                                                       *)
(* - phi is Euler's function of Library/pocklington.ml of HOL Light, and     *)
(*   sigma is the sum of the divisors of Library/multiplicative.ml:          *)
(*   sigma n = nsum {d | d divides n} (\i. i) for n > 0.                     *)
(* - euler_mascheroni is Euler's constant gamma = 0.5772..., defined in      *)
(*   Multivariate/gamma.ml as the limit of 1 + 1/2 + ... + 1/n - log n, so   *)
(*   that exp(-gamma) = 0.5614... and exp(gamma) = 1.7810...                 *)
(* - log is the natural logarithm. For n >= 3 the number log n is > 1 and    *)
(*   log(log(&n)) is the logarithm of a positive number. The first clauses   *)
(*   hold from an N on, and the second ones beyond every N, so the values    *)
(*   of log(log(&n)) at n < 3 do not matter.                                 *)
(*                                                                           *)
(* The route. Write P(x) for the product of 1 - 1/p over the primes p <= x,  *)
(* and c = exp(-gamma).                                                      *)
(* - Mertens's theorem along a sequence. If f(n) tends to infinity, then     *)
(*   P(f(n)) log f(n) tends to c (MERTENS_THIRD_ALONG of                     *)
(*   Extras/mertens_third.ml). If moreover g(n) / log f(n) tends to 0, then  *)
(*   P(f(n)) (log f(n) + g(n)) tends to c, as the factor                     *)
(*   1 + g(n) / log f(n) tends to 1 (EXTREME_MERTENS_ALONG).                 *)
(* - Products over the primes that divide n. phi(n) / n is the product of    *)
(*   1 - 1/p over these primes (PHI_PRODUCT_PRIMES of                        *)
(*   Sieve/brun_titchmarsh.ml). For sigma, with a(p) the exponent of p in n  *)
(*   and both products over the primes p that divide n,                      *)
(*     sigma(n) * product of (1 - 1/p) = n * product of (1 - p^-(a(p) + 1))  *)
(*   (GRONWALL_SIGMA_PRODUCT): sigma is multiplicative, and                  *)
(*   (p - 1) sigma(p^a) = p^(a + 1) - 1. Hence sigma(n) phi(n) <= n^2        *)
(*   (EXTREME_SIGMA_PHI), and by this inequality a lower bound for phi is    *)
(*   an upper bound for sigma, and conversely (EXTREME_ORDER_DUAL).          *)
(* - The lower bound for phi (LANDAU_PHI_LOWER). For n >= 1 and real y > 1,  *)
(*     phi(n) / n >= P(y) (1 - log n / (y log y)).                           *)
(*   The primes p <= y that divide n give at least P(y). For the primes      *)
(*   p > y that divide n, the product of the 1 - 1/p is at least 1 minus     *)
(*   the sum of the 1/p (EXTREME_PRODUCT_ONE_MINUS), 1/p is at most          *)
(*   log p / (y log y), and the sum of log p over the primes that divide n   *)
(*   is at most log n. At y = log n this is                                  *)
(*     phi(n) log log n / n >= P(log n) (log log n - 1),                     *)
(*   and the right side tends to c (LANDAU_LOG_LIMIT): the first clause of   *)
(*   LANDAU_TOTIENT (LANDAU_TOTIENT_LOWER).                                  *)
(* - The numbers n(k) = ((2^k)!)^(2 k), for sigma. The primes that divide    *)
(*   n(k) are the primes p <= 2^k, at most 2^k of them, each with an         *)
(*   exponent >= 2 k; so the second product above is at least                *)
(*   1 - 2^k / 2^(2 k + 1), and                                              *)
(*     sigma(n(k)) P(2^k) >= n(k) (1 - 2^-(k + 1))                           *)
(*   (GRONWALL_FACT_SIGMA). As m! <= m^m, log n(k) <= 2^k 2 k^2, so          *)
(*     log log n(k) <= log(2^k) + log 2 + 2 log k                            *)
(*   (GRONWALL_FACT_SIZE), and P(2^k) times the right side tends to c, as    *)
(*   log(k) / k tends to 0 (GRONWALL_FACT_LIMIT). So                         *)
(*   sigma(n(k)) >= (exp(gamma) - e) n(k) log log n(k) for all large k,      *)
(*   where n(k) >= k: the second clause of GRONWALL_SIGMA                    *)
(*   (GRONWALL_SIGMA_LARGE).                                                 *)
(* - The other two clauses, by EXTREME_ORDER_DUAL: the first of              *)
(*   GRONWALL_SIGMA from the first of LANDAU_TOTIENT with                    *)
(*   c - 1 / (exp(gamma) + e) in the place of e, the second of               *)
(*   LANDAU_TOTIENT from the second of GRONWALL_SIGMA with                   *)
(*   exp(gamma) - 1 / (c + e) in the place of e.                             *)
(* For the size of n(k) the bound m! <= m^m is enough: this file cites no    *)
(* bound of Chebyshev for the primes.                                        *)
(*                                                                           *)
(* Lemmas:                                                                   *)
(*   EXTREME_PRODUCT_ONE_MINUS  a product of numbers 1 - u(x), 0 <= u <= 1,  *)
(*                              is at least 1 minus the sum of the u(x)      *)
(*   EXTREME_PRODUCT_SPLIT      a product of numbers in [0,1] over s is at   *)
(*                              least that over t times that over s - t      *)
(*   EXTREME_LOG_LOG_POS        log n > 1 and log log n > 0 for n >= 3       *)
(*   EXTREME_ORDER_DUAL         with s f <= x^2: a lower bound for f l / x   *)
(*                              is an upper bound for s, and conversely      *)
(*   EXTREME_MERTENS_ALONG      P(f(n)) (log f(n) + g(n)) -> exp(-gamma) if  *)
(*                              f(n) -> infinity and g(n) / log f(n) -> 0    *)
(*   GRONWALL_SIGMA_PRIMEPOW    (p - 1) sigma(p^k) = p^(k + 1) - 1           *)
(*   GRONWALL_SIGMA_PRODUCT     sigma(n) and the product of 1 - 1/p over     *)
(*                              the primes that divide n                     *)
(*   EXTREME_SIGMA_PHI          sigma(n) phi(n) <= n^2                       *)
(*   LANDAU_PHI_LOWER           phi(n) / n >= P(y) (1 - log n / (y log y))   *)
(*   LANDAU_LOG_LIMIT           P(log n) (log log n - 1) -> exp(-gamma)      *)
(*   LANDAU_TOTIENT_LOWER       the first clause of LANDAU_TOTIENT           *)
(*   GRONWALL_FACT_SIGMA        sigma at the numbers ((2^k)!)^(2 k)          *)
(*   GRONWALL_FACT_SIZE         the size of these numbers                    *)
(*   GRONWALL_FACT_LIMIT        P(2^k) (log(2^k) + log 2 + 2 log k)          *)
(*                              -> exp(-gamma)                               *)
(*   GRONWALL_SIGMA_LARGE       the second clause of GRONWALL_SIGMA          *)
(*                                                                           *)
(* Needs: Extras/mertens_third.ml (MERTENS_THIRD_ALONG,                      *)
(* MERTENS_INV_LOG_ALONG, MERTENS_PRODUCT_EXP, MERTENS_FINITE_PRIMES_LE). Of *)
(* HOL Light: Sieve/brun_titchmarsh.ml (PHI_PRODUCT_PRIMES), Sieve/primes.ml *)
(* (FINITE_PRIMES_LE_REAL), Sieve/nt.ml (FINITE_PRIME_DIVISORS,              *)
(* NPRODUCT_PRIME_DIVISORS_DIVIDES, LOG_3_LOWER, LOG_2_UPPER),               *)
(* Multivariate/gamma.ml (euler_mascheroni), Multivariate/realanalysis.ml    *)
(* (REALLIM_SEQUENTIALLY, REALLIM_TRANSFORM_EVENTUALLY, REALLIM_NULL_ADD,    *)
(* REALLIM_NULL_LMUL, REALLIM_ADD, REALLIM_MUL, REALLIM_LMUL,                *)
(* REALLIM_1_OVER_N, REALLIM_LOG_OVER_N, REALLIM_POWN, REAL_SEQ_OFFSET),     *)
(* Multivariate/transcendentals.ml (log, exp, LOG_MONO_LE_IMP, LOG_POS,      *)
(* LOG_POS_LT, LOG_EXP, LOG_POW, LOG_MUL, LOG_PRODUCT, REAL_EXP_NEG,         *)
(* REAL_EXP_NEG_MUL, REAL_EXP_POS_LT), Library/multiplicative.ml (sigma,     *)
(* MULTIPLICATIVE_SIGMA, MULTIPLICATIVE_EXPAND, DIVISOR_SUM_SIGMA,           *)
(* DIVISOR_SUM_PRIMEPOW), Library/pocklington.ml (phi), Library/products.ml  *)
(* (PRODUCT_UNION, PRODUCT_POS_LE, PRODUCT_LE_1, PRODUCT_EQ, PRODUCT_MUL,    *)
(* REAL_OF_NUM_NPRODUCT) and Library/prime.ml (index, LE_INDEX,              *)
(* PRIME_FACTORIZATION, PRIME_DIVEXP_EQ, DIVIDES_FACT_PRIME, DIVIDES_EXP,    *)
(* DIVIDES_ZERO, PRIME_GE_2, PRIME_IMP_NZ, PRIME_1); and of the files that   *)
(* these read, Multivariate/metric.ml (sequentially,                         *)
(* EVENTUALLY_SEQUENTIALLY) and Multivariate/misc.ml (SUM_GP_BASIC).         *)
(* Priority: real.                                                           *)
(* ========================================================================= *)

(* This file reads Extras/mertens_third.ml and no other file of the          *)
(* repository. A file that needs it beside other files of the repository     *)
(* names those first: they read the proof of the Riemann hypothesis and with *)
(* it Multivariate/make_complex.ml of HOL Light, which must be read before   *)
(* the files that need parts of it.                                          *)

type_invention_error := false;;
needs "Extras/mertens_third.ml";;
type_invention_error := false;;
needs "Library/prime.ml";;
type_invention_error := false;;
needs "Library/products.ml";;
type_invention_error := false;;
needs "Library/pocklington.ml";;
type_invention_error := false;;
needs "Library/multiplicative.ml";;
type_invention_error := false;;
needs "Multivariate/transcendentals.ml";;
type_invention_error := false;;
needs "Multivariate/realanalysis.ml";;
type_invention_error := false;;
needs "Multivariate/gamma.ml";;
type_invention_error := false;;
needs "Sieve/nt.ml";;
type_invention_error := false;;
needs "Sieve/primes.ml";;
type_invention_error := false;;
needs "Sieve/brun_titchmarsh.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* Four elementary lemmas.                                                   *)
(*                                                                           *)
(* EXTREME_PRODUCT_ONE_MINUS: for a finite set s and numbers u(x) in [0,1],  *)
(* the product of the 1 - u(x) over s is at least 1 minus the sum of the     *)
(* u(x). By induction on s: if the product over s is at least 1 - S, then    *)
(* with a new element a it is at least (1 - u(a)) (1 - S), as                *)
(* 1 - u(a) >= 0, and this is 1 - u(a) - S + u(a) S >= 1 - (u(a) + S), as    *)
(* the sum S is not negative. HOL Light has this statement as                *)
(* PRODUCT_ONE_MINUS in Sieve/waring_singular.ml, a file of the circle       *)
(* method whose load reads nineteen files of the library that this file      *)
(* does not need; so it is proved again here.                                *)
(*                                                                           *)
(* EXTREME_PRODUCT_SPLIT: for finite sets s and t and numbers f(x) in [0,1]  *)
(* on s and t, the product of f over t times the product over s - t is at    *)
(* most the product over s. The union of s and t is the disjoint union of    *)
(* t and s - t, and that of s and t - s (PRODUCT_UNION, twice); the          *)
(* product over t - s is at most 1 (PRODUCT_LE_1), and the product over s    *)
(* is not negative.                                                          *)
(*                                                                           *)
(* EXTREME_LOG_LOG_POS: for n >= 3, n > 0, log n > 1 and log log n > 0, as   *)
(* log 3 >= 1.0986 (LOG_3_LOWER of Sieve/nt.ml).                             *)
(*                                                                           *)
(* EXTREME_ORDER_DUAL: let a, l, x > 0 and s, f >= 0 with s f <= x^2. If     *)
(* 1/a <= f l / x, then s <= a x l; and if (1/a) x l <= s, then              *)
(* f l / x <= a. For the first, x <= a f l, so                               *)
(* s x <= s (a f l) = (a l) (s f) <= (a l) x^2; for the second,              *)
(* (f l / a) x = f ((1/a) x l) <= f s <= x^2. It is used with s = sigma(n),  *)
(* f = phi(n), x = n and l = log log n.                                      *)
(* ------------------------------------------------------------------------- *)

let EXTREME_PRODUCT_ONE_MINUS = prove
 (`!u (s:A->bool).
        FINITE s /\ (!x. x IN s ==> &0 <= u x /\ u x <= &1)
        ==> &1 - sum s u <= product s (\x. &1 - u x)`,
  GEN_TAC THEN REWRITE_TAC[IMP_CONJ] THEN
  MATCH_MP_TAC FINITE_INDUCT_STRONG THEN
  SIMP_TAC[SUM_CLAUSES; PRODUCT_CLAUSES; FORALL_IN_INSERT] THEN
  CONJ_TAC THENL [REAL_ARITH_TAC; ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`a:A`; `s:A->bool`] THEN REPEAT STRIP_TAC THEN
  TRANS_TAC REAL_LE_TRANS `(&1 - u(a:A)) * (&1 - sum s u)` THEN CONJ_TAC THENL
   [MATCH_MP_TAC(REAL_ARITH
     `&0 <= a * S ==> &1 - (a + S) <= (&1 - a) * (&1 - S)`) THEN
    MATCH_MP_TAC REAL_LE_MUL THEN ASM_SIMP_TAC[SUM_POS_LE];
    MATCH_MP_TAC REAL_LE_LMUL THEN ASM_SIMP_TAC[] THEN ASM_REAL_ARITH_TAC]);;

let EXTREME_PRODUCT_SPLIT = prove
 (`!f (s:A->bool) t.
        FINITE s /\ FINITE t /\
        (!x. x IN s UNION t ==> &0 <= f x /\ f x <= &1)
        ==> product t f * product (s DIFF t) f <= product s f`,
  REWRITE_TAC[IN_UNION] THEN REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`f:A->real`; `t:A->bool`; `s DIFF t:A->bool`]
    PRODUCT_UNION) THEN
  MP_TAC(ISPECL [`f:A->real`; `s:A->bool`; `t DIFF s:A->bool`]
    PRODUCT_UNION) THEN
  ASM_SIMP_TAC[FINITE_DIFF; SET_RULE `DISJOINT (s:A->bool) (t DIFF s)`] THEN
  SUBGOAL_THEN `s UNION (t DIFF s) = t UNION (s DIFF t):A->bool` SUBST1_TAC
  THENL [SET_TAC[]; ALL_TAC] THEN
  DISCH_THEN(fun th -> DISCH_THEN(SUBST1_TAC o SYM) THEN SUBST1_TAC th) THEN
  GEN_REWRITE_TAC RAND_CONV [GSYM REAL_MUL_RID] THEN
  MATCH_MP_TAC REAL_LE_LMUL THEN CONJ_TAC THENL
   [MATCH_MP_TAC PRODUCT_POS_LE; MATCH_MP_TAC PRODUCT_LE_1] THEN
  ASM_SIMP_TAC[FINITE_DIFF; IN_DIFF]);;

let EXTREME_LOG_LOG_POS = prove
 (`!n. 3 <= n ==> &0 < &n /\ &1 < log(&n) /\ &0 < log(log(&n))`,
  GEN_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN `&3 <= &n` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[REAL_OF_NUM_LE]; ALL_TAC] THEN
  SUBGOAL_THEN `&1 < log(&n)` ASSUME_TAC THENL
   [MP_TAC(SPECL [`&3`; `&n`] LOG_MONO_LE_IMP) THEN MP_TAC LOG_3_LOWER THEN
    ASM_REAL_ARITH_TAC;
    ASM_SIMP_TAC[LOG_POS_LT] THEN ASM_REAL_ARITH_TAC]);;

let EXTREME_ORDER_DUAL = prove
 (`!a l x s f.
        &0 < a /\ &0 < l /\ &0 < x /\ &0 <= s /\ &0 <= f /\ s * f <= x pow 2
        ==> (inv a <= f * l / x ==> s <= a * x * l) /\
            (inv a * x * l <= s ==> f * l / x <= a)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[REAL_ARITH `f * l / x = (f * l) / x`] THEN
  ASM_SIMP_TAC[REAL_LE_RDIV_EQ; REAL_LE_LDIV_EQ] THEN
  CONJ_TAC THEN DISCH_TAC THENL
   [MP_TAC(ISPECL [`s:real`; `a * x * l`; `x:real`] REAL_LE_RMUL_EQ) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    TRANS_TAC REAL_LE_TRANS `(a * l) * (s * f)` THEN CONJ_TAC THENL
     [REWRITE_TAC[REAL_ARITH `(a * l) * s * f = s * (f * l) * a`] THEN
      MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REWRITE_TAC[] THEN
      MP_TAC(ISPECL [`x:real`; `f * l`; `a:real`] REAL_LE_LDIV_EQ) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
      ASM_REAL_ARITH_TAC;
      REWRITE_TAC[REAL_ARITH `(a * x * l) * x = (a * l) * x pow 2`] THEN
      MATCH_MP_TAC REAL_LE_LMUL THEN
      ASM_SIMP_TAC[REAL_LE_MUL; REAL_LT_IMP_LE]];
    MP_TAC(ISPECL [`f * l`; `x:real`; `a:real`] REAL_LE_LDIV_EQ) THEN
    ASM_REWRITE_TAC[REAL_ARITH `a * x = x * a`] THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN
    MP_TAC(ISPECL [`(f * l) / a`; `x:real`; `x:real`] REAL_LE_RMUL_EQ) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    TRANS_TAC REAL_LE_TRANS `f * s` THEN CONJ_TAC THENL
     [REWRITE_TAC[REAL_ARITH `(f * l) / a * x = f * inv a * x * l`] THEN
      MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REWRITE_TAC[];
      ASM_REAL_ARITH_TAC]]);;

(* ------------------------------------------------------------------------- *)
(* Mertens's third theorem along a sequence, with a term of lower order.     *)
(* P(x) is the product of 1 - 1/p over the primes p <= x. A sequence f of    *)
(* real numbers tends to infinity if for every B there is an N with          *)
(* f(n) >= B for all n >= N.                                                 *)
(*                                                                           *)
(* EXTREME_MERTENS_ALONG: if f tends to infinity and g(n) / log f(n) tends   *)
(* to 0, then P(f(n)) (log f(n) + g(n)) tends to exp(-gamma). By             *)
(* MERTENS_THIRD_ALONG of Extras/mertens_third.ml, P(f(n)) log f(n) tends    *)
(* to exp(-gamma). Take N with f(n) >= 2 for n >= N, so that log f(n) > 0    *)
(* there; for these n,                                                       *)
(*   P(f(n)) (log f(n) + g(n))                                               *)
(*     = P(f(n)) log f(n) + (P(f(n)) log f(n)) (g(n) / log f(n)),            *)
(* which tends to exp(-gamma) + exp(-gamma) 0.                               *)
(* ------------------------------------------------------------------------- *)

let EXTREME_MERTENS_ALONG = prove
 (`!f g. (!B. ?N. !n. N <= n ==> B <= f n) /\
         ((\n. g n / log(f n)) ---> &0) sequentially
         ==> ((\n. product {p | prime p /\ &p <= f n} (\p. &1 - inv(&p)) *
                   (log(f n) + g n)) ---> exp(--euler_mascheroni))
             sequentially`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP MERTENS_THIRD_ALONG) THEN
  FIRST_X_ASSUM(X_CHOOSE_TAC `N:num` o SPEC `&2` o
    check (is_forall o concl)) THEN
  MATCH_MP_TAC REALLIM_TRANSFORM_EVENTUALLY THEN
  EXISTS_TAC
   `\n:num. product {p | prime p /\ &p <= f n} (\p. &1 - inv(&p)) * log(f n) +
            (product {p | prime p /\ &p <= f n} (\p. &1 - inv(&p)) *
             log(f n)) * g n / log(f n)` THEN
  CONJ_TAC THENL
   [REWRITE_TAC[EVENTUALLY_SEQUENTIALLY] THEN EXISTS_TAC `N:num` THEN
    X_GEN_TAC `n:num` THEN DISCH_TAC THEN REWRITE_TAC[] THEN
    SUBGOAL_THEN `&0 < log(f(n:num))` MP_TAC THENL
     [MATCH_MP_TAC LOG_POS_LT THEN
      FIRST_X_ASSUM(MP_TAC o SPEC `n:num` o check (is_forall o concl)) THEN
      ASM_REWRITE_TAC[] THEN REAL_ARITH_TAC;
      CONV_TAC REAL_FIELD];
    SUBGOAL_THEN
     `exp(--euler_mascheroni) =
      exp(--euler_mascheroni) + exp(--euler_mascheroni) * &0`
    SUBST1_TAC THENL [REAL_ARITH_TAC; ALL_TAC] THEN
    MATCH_MP_TAC REALLIM_ADD THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC REALLIM_MUL THEN ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* The sum of the divisors and the primes that divide n.                     *)
(*                                                                           *)
(* GRONWALL_SIGMA_PRIMEPOW: (p - 1) sigma(p^k) = p^(k + 1) - 1 for a prime   *)
(* p. The divisors of p^k are the p^i with i <= k (DIVISOR_SUM_PRIMEPOW of   *)
(* Library/multiplicative.ml), and their sum is a geometric sum              *)
(* (SUM_GP_BASIC).                                                           *)
(*                                                                           *)
(* GRONWALL_SIGMA_PRODUCT: for n >= 1, with a(p) = index p n, the exponent   *)
(* of p in n, and both products over the primes p that divide n,             *)
(*   sigma(n) * product of (1 - 1/p) = n * product of (1 - 1/p^(a(p) + 1)).  *)
(* sigma is multiplicative, so sigma(n) is the product of the                *)
(* sigma(p^a(p)) (MULTIPLICATIVE_EXPAND), and n is the product of the        *)
(* p^a(p) (PRIME_FACTORIZATION). So it is enough that for each p             *)
(*   sigma(p^a) (1 - 1/p) = p^a (1 - 1 / (p^a p)),                           *)
(* which is GRONWALL_SIGMA_PRIMEPOW divided by p.                            *)
(*                                                                           *)
(* EXTREME_SIGMA_PHI: sigma(n) phi(n) <= n^2. For n >= 1, phi(n) is n times  *)
(* the product of 1 - 1/p over the primes p that divide n                    *)
(* (PHI_PRODUCT_PRIMES of Sieve/brun_titchmarsh.ml), so by                   *)
(* GRONWALL_SIGMA_PRODUCT sigma(n) phi(n) is n^2 times a product of numbers  *)
(* 1 - 1 / p^(a(p) + 1), which lie in [0,1]. For n = 0 both sides are 0.     *)
(* ------------------------------------------------------------------------- *)

let GRONWALL_SIGMA_PRIMEPOW = prove
 (`!p k. prime p ==> (&p - &1) * &(sigma(p EXP k)) = &p pow (k + 1) - &1`,
  REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[GSYM DIVISOR_SUM_SIGMA; DIVISOR_SUM_PRIMEPOW; MULT_CLAUSES] THEN
  SIMP_TAC[REAL_OF_NUM_SUM; FINITE_NUMSEG; GSYM REAL_OF_NUM_POW] THEN
  REWRITE_TAC[REAL_ARITH
   `(a - &1) * b = c - &1 <=> (&1 - a) * b = &1 - c`; SUM_GP_BASIC; ADD1]);;

let GRONWALL_SIGMA_PRODUCT = prove
 (`!n. ~(n = 0)
       ==> &(sigma n) *
           product {p | prime p /\ p divides n} (\p. &1 - inv(&p)) =
           &n * product {p | prime p /\ p divides n}
                        (\p. &1 - inv(&p pow (index p n + 1)))`,
  REPEAT STRIP_TAC THEN
  TRANS_TAC EQ_TRANS
   `&(nproduct {p | prime p /\ p divides n} (\p. p EXP index p n)) *
    product {p | prime p /\ p divides n}
            (\p. &1 - inv(&p pow (index p n + 1)))` THEN
  CONJ_TAC THENL [ALL_TAC; ASM_SIMP_TAC[PRIME_FACTORIZATION]] THEN
  MP_TAC(SPECL [`sigma`; `n:num`] MULTIPLICATIVE_EXPAND) THEN
  ASM_REWRITE_TAC[MULTIPLICATIVE_SIGMA] THEN DISCH_THEN SUBST1_TAC THEN
  ASM_SIMP_TAC[REAL_OF_NUM_NPRODUCT; GSYM PRODUCT_MUL;
               FINITE_PRIME_DIVISORS] THEN
  MATCH_MP_TAC PRODUCT_EQ THEN REWRITE_TAC[IN_ELIM_THM] THEN
  X_GEN_TAC `p:num` THEN STRIP_TAC THEN
  MP_TAC(SPECL [`p:num`; `index p n`] GRONWALL_SIGMA_PRIMEPOW) THEN
  ASM_REWRITE_TAC[GSYM REAL_OF_NUM_POW; REAL_POW_ADD; REAL_POW_1] THEN
  SUBGOAL_THEN `&2 <= &p /\ &0 < &p pow index p n` MP_TAC THENL
   [ASM_SIMP_TAC[REAL_OF_NUM_LE; PRIME_GE_2; REAL_POW_LT; REAL_OF_NUM_LT;
                 PRIME_IMP_NZ; LE_1];
    CONV_TAC REAL_FIELD]);;

let EXTREME_SIGMA_PHI = prove
 (`!n. &(sigma n) * &(phi n) <= &n pow 2`,
  GEN_TAC THEN ASM_CASES_TAC `n = 0` THENL
   [ASM_REWRITE_TAC[sigma; REAL_MUL_LZERO] THEN REAL_ARITH_TAC; ALL_TAC] THEN
  ASM_SIMP_TAC[PHI_PRODUCT_PRIMES] THEN
  ONCE_REWRITE_TAC[REAL_ARITH `s * n * p = n * s * p`] THEN
  ASM_SIMP_TAC[GRONWALL_SIGMA_PRODUCT; REAL_POW_2] THEN
  MATCH_MP_TAC REAL_LE_LMUL THEN REWRITE_TAC[REAL_POS] THEN
  GEN_REWRITE_TAC RAND_CONV [GSYM REAL_MUL_RID] THEN
  MATCH_MP_TAC REAL_LE_LMUL THEN REWRITE_TAC[REAL_POS] THEN
  MATCH_MP_TAC PRODUCT_LE_1 THEN
  ASM_SIMP_TAC[FINITE_PRIME_DIVISORS; IN_ELIM_THM] THEN
  X_GEN_TAC `p:num` THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`index p n + 1`; `&p`] REAL_POW_LE_1) THEN
  ASM_SIMP_TAC[REAL_OF_NUM_LE; PRIME_IMP_NZ; LE_1] THEN
  DISCH_THEN(MP_TAC o MATCH_MP REAL_INV_LE_1) THEN
  MP_TAC(ISPEC `&p pow (index p n + 1)` REAL_LE_INV_EQ) THEN
  SIMP_TAC[REAL_POW_LE; REAL_POS] THEN REAL_ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* Landau's lower bound for phi. P(x) is the product of 1 - 1/p over the     *)
(* primes p <= x.                                                            *)
(*                                                                           *)
(* LANDAU_PHI_LOWER: for n >= 1 and real y > 1,                              *)
(*   P(y) (1 - log n / (y log y)) <= phi(n) / n.                             *)
(* Let d be the set of the primes that divide n and t that of the primes     *)
(* p <= y, both finite. phi(n) / n is the product of 1 - 1/p over d          *)
(* (PHI_PRODUCT_PRIMES), which is at least P(y) times the product over       *)
(* d - t (EXTREME_PRODUCT_SPLIT). The product over d - t is at least 1       *)
(* minus the sum of the 1/p over d - t (EXTREME_PRODUCT_ONE_MINUS). For p    *)
(* in d - t, p >= y, so 1/p <= 1/y = log y / (y log y) <= log p / (y log y). *)
(* The sum of log p over d - t is at most that over d, which is the          *)
(* logarithm of the product of the primes that divide n (LOG_PRODUCT), a     *)
(* divisor of n (NPRODUCT_PRIME_DIVISORS_DIVIDES of Sieve/nt.ml): at most    *)
(* log n.                                                                    *)
(*                                                                           *)
(* LANDAU_LOG_LIMIT: P(log n) (log log n - 1) tends to exp(-gamma). This is  *)
(* EXTREME_MERTENS_ALONG for f(n) = log n, which tends to infinity (given    *)
(* B, log n >= B for n >= exp B), and g(n) = -1, where -1 / log log n        *)
(* tends to 0 by MERTENS_INV_LOG_ALONG of Extras/mertens_third.ml.           *)
(*                                                                           *)
(* LANDAU_TOTIENT_LOWER: the first clause of LANDAU_TOTIENT. Given e > 0,    *)
(* take N with abs(P(log n) (log log n - 1) - exp(-gamma)) < e for n >= N.   *)
(* For n >= N + 3, with l = log n > 1 and L = log l > 0, LANDAU_PHI_LOWER at *)
(* y = l is P(l) (1 - l / (l L)) <= phi(n) / n; times L it is                *)
(* P(l) (L - 1) <= phi(n) L / n.                                             *)
(* ------------------------------------------------------------------------- *)

let LANDAU_PHI_LOWER = prove
 (`!n y. ~(n = 0) /\ &1 < y
         ==> product {p | prime p /\ &p <= y} (\p. &1 - inv(&p)) *
             (&1 - log(&n) / (y * log y))
             <= &(phi n) / &n`,
  REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[PHI_PRODUCT_PRIMES; REAL_OF_NUM_EQ;
               REAL_FIELD `~(n = &0) ==> (n * x) / n = x`] THEN
  SUBGOAL_THEN
   `!p. prime p
        ==> &0 < &p /\ &1 <= &p /\ &0 <= inv(&p) /\ inv(&p) <= &1 /\
            &0 <= &1 - inv(&p) /\ &1 - inv(&p) <= &1`
  ASSUME_TAC THENL
   [X_GEN_TAC `p:num` THEN DISCH_THEN(MP_TAC o MATCH_MP PRIME_GE_2) THEN
    REWRITE_TAC[GSYM REAL_OF_NUM_LE] THEN DISCH_TAC THEN
    MP_TAC(SPEC `&p` REAL_INV_LE_1) THEN
    MP_TAC(SPEC `&p` REAL_LE_INV_EQ) THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 < log y /\ &0 < y * log y` STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[LOG_POS_LT; REAL_LT_MUL; REAL_ARITH `&1 < y ==> &0 < y`];
    ALL_TAC] THEN
  MP_TAC(SPEC `n:num` FINITE_PRIME_DIVISORS) THEN
  MP_TAC(SPEC `n:num` NPRODUCT_PRIME_DIVISORS_DIVIDES) THEN
  MP_TAC(SPEC `y:real` FINITE_PRIMES_LE_REAL) THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `(!p. p IN {p | prime p /\ p divides n} ==> prime p) /\
    (!p. p IN {p | prime p /\ &p <= y} ==> prime p) /\
    (!p. p IN {p | prime p /\ p divides n} DIFF {p | prime p /\ &p <= y}
         ==> prime p /\ y <= &p)`
  MP_TAC THENL
   [REWRITE_TAC[IN_DIFF; IN_ELIM_THM] THEN SIMP_TAC[] THEN GEN_TAC THEN
    ASM_CASES_TAC `prime p` THEN ASM_REWRITE_TAC[] THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  ABBREV_TAC `d = {p | prime p /\ p divides n}` THEN
  ABBREV_TAC `t = {p | prime p /\ &p <= y}` THEN REPEAT STRIP_TAC THEN
  TRANS_TAC REAL_LE_TRANS
   `product t (\p. &1 - inv(&p)) * product (d DIFF t) (\p. &1 - inv(&p))` THEN
  CONJ_TAC THENL
   [ALL_TAC;
    MATCH_MP_TAC EXTREME_PRODUCT_SPLIT THEN
    ASM_REWRITE_TAC[IN_UNION] THEN ASM_MESON_TAC[]] THEN
  MATCH_MP_TAC REAL_LE_LMUL THEN CONJ_TAC THENL
   [MATCH_MP_TAC PRODUCT_POS_LE THEN ASM_SIMP_TAC[]; ALL_TAC] THEN
  TRANS_TAC REAL_LE_TRANS `&1 - sum (d DIFF t) (\p. inv(&p))` THEN
  CONJ_TAC THENL
   [ALL_TAC;
    MATCH_MP_TAC EXTREME_PRODUCT_ONE_MINUS THEN ASM_SIMP_TAC[FINITE_DIFF]] THEN
  REWRITE_TAC[REAL_ARITH `&1 - a <= &1 - b <=> b <= a`] THEN
  TRANS_TAC REAL_LE_TRANS `sum (d DIFF t) (\p. log(&p) / (y * log y))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC SUM_LE THEN ASM_SIMP_TAC[FINITE_DIFF] THEN
    X_GEN_TAC `p:num` THEN DISCH_TAC THEN
    TRANS_TAC REAL_LE_TRANS `log y / (y * log y)` THEN CONJ_TAC THENL
     [ASM_SIMP_TAC[REAL_FIELD `&0 < l ==> l / (y * l) = inv y`] THEN
      MATCH_MP_TAC REAL_LE_INV2 THEN ASM_SIMP_TAC[] THEN ASM_REAL_ARITH_TAC;
      ASM_SIMP_TAC[REAL_LE_DIV2_EQ] THEN MATCH_MP_TAC LOG_MONO_LE_IMP THEN
      ASM_SIMP_TAC[] THEN ASM_REAL_ARITH_TAC];
    ALL_TAC] THEN
  REWRITE_TAC[real_div; SUM_RMUL] THEN MATCH_MP_TAC REAL_LE_RMUL THEN
  ASM_SIMP_TAC[REAL_LE_INV_EQ; REAL_LT_IMP_LE] THEN
  TRANS_TAC REAL_LE_TRANS `sum d (\p. log(&p))` THEN CONJ_TAC THENL
   [MATCH_MP_TAC SUM_SUBSET_SIMPLE THEN
    ASM_SIMP_TAC[SUBSET_DIFF; IN_DIFF; LOG_POS];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`\p:num. &p`; `d:num->bool`] LOG_PRODUCT) THEN
  ASM_SIMP_TAC[GSYM REAL_OF_NUM_NPRODUCT] THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN MATCH_MP_TAC LOG_MONO_LE_IMP THEN
  REWRITE_TAC[REAL_OF_NUM_LT; REAL_OF_NUM_LE] THEN
  MP_TAC(SPECL [`nproduct d (\p:num. p)`; `n:num`] DIVIDES_LE) THEN
  UNDISCH_TAC `nproduct d (\p:num. p) divides n` THEN
  ASM_CASES_TAC `nproduct d (\p:num. p) = 0` THEN
  ASM_REWRITE_TAC[DIVIDES_ZERO] THEN DISCH_TAC THEN ASM_REWRITE_TAC[] THEN
  ASM_ARITH_TAC);;

let LANDAU_LOG_LIMIT = prove
 (`((\n. product {p | prime p /\ &p <= log(&n)} (\p. &1 - inv(&p)) *
         (log(log(&n)) - &1)) ---> exp(--euler_mascheroni)) sequentially`,
  SUBGOAL_THEN `!B. ?N. !n. N <= n ==> B <= log(&n)` ASSUME_TAC THENL
   [X_GEN_TAC `B:real` THEN MP_TAC(SPEC `exp B` REAL_ARCH_SIMPLE) THEN
    MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `N:num` THEN DISCH_TAC THEN
    X_GEN_TAC `n:num` THEN DISCH_TAC THEN
    MP_TAC(SPECL [`exp B`; `&n`] LOG_MONO_LE_IMP) THEN
    REWRITE_TAC[LOG_EXP; REAL_EXP_POS_LT] THEN DISCH_THEN MATCH_MP_TAC THEN
    TRANS_TAC REAL_LE_TRANS `&N` THEN ASM_REWRITE_TAC[REAL_OF_NUM_LE];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`\n:num. log(&n)`; `\n:num. -- &1`]
    EXTREME_MERTENS_ALONG) THEN
  MP_TAC(ISPEC `\n:num. log(&n)` MERTENS_INV_LOG_ALONG) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SPEC `-- &1` o MATCH_MP REALLIM_NULL_LMUL) THEN
  REWRITE_TAC[GSYM real_div] THEN DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
  REWRITE_TAC[GSYM real_sub]);;

let LANDAU_TOTIENT_LOWER = prove
 (`!e. &0 < e
       ==> ?N. !n. N <= n
                   ==> exp(--euler_mascheroni) - e
                       <= &(phi n) * log(log(&n)) / &n`,
  REPEAT STRIP_TAC THEN MP_TAC LANDAU_LOG_LIMIT THEN
  REWRITE_TAC[REALLIM_SEQUENTIALLY] THEN
  DISCH_THEN(MP_TAC o SPEC `e:real`) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_TAC `N:num`) THEN
  EXISTS_TAC `N + 3` THEN X_GEN_TAC `n:num` THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `n:num`) THEN
  ANTS_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  MP_TAC(SPEC `n:num` EXTREME_LOG_LOG_POS) THEN
  ANTS_TAC THENL [ASM_ARITH_TAC; STRIP_TAC] THEN
  MP_TAC(SPECL [`n:num`; `log(&n)`] LANDAU_PHI_LOWER) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  ABBREV_TAC
   `P = product {p | prime p /\ &p <= log(&n)} (\p. &1 - inv(&p))` THEN
  ABBREV_TAC `l = log(&n)` THEN ABBREV_TAC `L = log l` THEN
  DISCH_THEN(MP_TAC o SPEC `L:real` o
    MATCH_MP (REWRITE_RULE[IMP_CONJ] REAL_LE_RMUL)) THEN
  ASM_SIMP_TAC[REAL_LT_IMP_LE] THEN
  SUBGOAL_THEN `(P * (&1 - l / (l * L))) * L = P * (L - &1)` SUBST1_TAC THENL
   [UNDISCH_TAC `&0 < L` THEN UNDISCH_TAC `&1 < l` THEN CONV_TAC REAL_FIELD;
    REAL_ARITH_TAC]);;

(* ------------------------------------------------------------------------- *)
(* The numbers n(k) = ((2^k)!)^(2 k) and Gronwall's lower bound for sigma.   *)
(* P(x) is the product of 1 - 1/p over the primes p <= x.                    *)
(*                                                                           *)
(* GRONWALL_FACT_SIGMA: for k >= 1,                                          *)
(*   n(k) (1 - 1 / 2^(k + 1)) <= sigma(n(k)) P(2^k).                         *)
(* A prime divides n(k) if and only if it divides (2^k)!, that is, if and    *)
(* only if it is <= 2^k (PRIME_DIVEXP_EQ, DIVIDES_FACT_PRIME of              *)
(* Library/prime.ml). So by GRONWALL_SIGMA_PRODUCT, sigma(n(k)) P(2^k) is    *)
(* n(k) times the product of the 1 - 1 / p^(a(p) + 1) over the primes        *)
(* p <= 2^k, where a(p) = index p n(k) >= 2 k, as p^(2 k) divides n(k)       *)
(* (LE_INDEX, DIVIDES_EXP). Each 1 / p^(a(p) + 1) is at most                 *)
(* 1 / 2^(2 k + 1), and there are at most 2^k primes p <= 2^k; so by         *)
(* EXTREME_PRODUCT_ONE_MINUS the product is at least                         *)
(* 1 - 2^k / 2^(2 k + 1) = 1 - 1 / 2^(k + 1).                                *)
(*                                                                           *)
(* GRONWALL_FACT_SIZE: for k >= 1, n(k) >= k, n(k) >= 3 and                  *)
(*   log log n(k) <= log(2^k) + log 2 + 2 log k.                             *)
(* With m = 2^k: m! >= 2, so n(k) >= 2^(2 k) > 2 k. And m! <= m^m (by        *)
(* induction), so                                                            *)
(*   log n(k) = 2 k log(m!) <= 2 k m log m = 2 k m k log 2 <= m 2 k^2,       *)
(* as log 2 <= 1 (LOG_2_UPPER of Sieve/nt.ml); the logarithm of m 2 k^2 is   *)
(* log m + log 2 + 2 log k.                                                  *)
(*                                                                           *)
(* GRONWALL_FACT_LIMIT: P(2^k) (log(2^k) + log 2 + 2 log k) tends to         *)
(* exp(-gamma). This is EXTREME_MERTENS_ALONG for f(k) = 2^k, which tends    *)
(* to infinity as 2^k > k, and g(k) = log 2 + 2 log k: for k >= 1,           *)
(*   g(k) / log(2^k) = 1/k + (2 / log 2) (log(k) / k),                       *)
(* which tends to 0 (REALLIM_1_OVER_N, REALLIM_LOG_OVER_N).                  *)
(*                                                                           *)
(* GRONWALL_SIGMA_LARGE: the second clause of GRONWALL_SIGMA. If             *)
(* exp(gamma) - e <= 0, the left side is not positive at n = N + 3. Else     *)
(* multiply the limit of GRONWALL_FACT_LIMIT by exp(gamma) - e and add       *)
(* 1 / 2^(k + 1), which tends to 0 (REALLIM_POWN): with B(k) for             *)
(* log(2^k) + log 2 + 2 log k,                                               *)
(*   (exp(gamma) - e) P(2^k) B(k) + 1 / 2^(k + 1)                            *)
(* tends to (exp(gamma) - e) exp(-gamma) = 1 - e exp(-gamma), so it is < 1   *)
(* from some K on. Take k = K + N + 1 and n = n(k) >= k >= N. Then           *)
(*   (exp(gamma) - e) n log log n P(2^k)                                     *)
(*     <= n (exp(gamma) - e) P(2^k) B(k) <= n (1 - 1 / 2^(k + 1))            *)
(*     <= sigma(n) P(2^k)                                                    *)
(* (GRONWALL_FACT_SIZE, GRONWALL_FACT_SIGMA), and P(2^k) > 0.                *)
(* ------------------------------------------------------------------------- *)

let GRONWALL_FACT_SIGMA = prove
 (`!k. ~(k = 0)
       ==> &(FACT(2 EXP k) EXP (2 * k)) * (&1 - inv(&2 pow (k + 1)))
           <= &(sigma(FACT(2 EXP k) EXP (2 * k))) *
              product {p | prime p /\ &p <= &2 pow k} (\p. &1 - inv(&p))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `{p | prime p /\ &p <= &2 pow k} = {p | prime p /\ p <= 2 EXP k}`
  SUBST1_TAC THENL
   [REWRITE_TAC[REAL_OF_NUM_POW; REAL_OF_NUM_LE]; ALL_TAC] THEN
  ABBREV_TAC `n = FACT(2 EXP k) EXP (2 * k)` THEN
  SUBGOAL_THEN `~(n = 0)` ASSUME_TAC THENL
   [EXPAND_TAC "n" THEN REWRITE_TAC[EXP_EQ_0; FACT_NZ]; ALL_TAC] THEN
  MP_TAC(SPEC `n:num` GRONWALL_SIGMA_PRODUCT) THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `{p | prime p /\ p divides n} = {p | prime p /\ p <= 2 EXP k}`
  SUBST1_TAC THENL
   [EXPAND_TAC "n" THEN REWRITE_TAC[EXTENSION; IN_ELIM_THM] THEN
    X_GEN_TAC `p:num` THEN ASM_CASES_TAC `prime p` THEN
    ASM_SIMP_TAC[PRIME_DIVEXP_EQ; DIVIDES_FACT_PRIME; MULT_EQ_0; ARITH_EQ];
    DISCH_THEN SUBST1_TAC] THEN
  MATCH_MP_TAC REAL_LE_LMUL THEN REWRITE_TAC[REAL_POS] THEN
  SUBGOAL_THEN
   `!p. p IN {p | prime p /\ p <= 2 EXP k}
        ==> &0 <= inv(&p pow (index p n + 1)) /\
            inv(&p pow (index p n + 1)) <= inv(&2 pow (2 * k + 1)) /\
            inv(&2 pow (2 * k + 1)) <= &1`
  ASSUME_TAC THENL
   [X_GEN_TAC `p:num` THEN REWRITE_TAC[IN_ELIM_THM] THEN STRIP_TAC THEN
    SIMP_TAC[REAL_LE_INV_EQ; REAL_POW_LE; REAL_POS] THEN CONJ_TAC THENL
     [MATCH_MP_TAC REAL_LE_INV2 THEN
      SIMP_TAC[REAL_POW_LT; REAL_OF_NUM_LT; ARITH] THEN
      TRANS_TAC REAL_LE_TRANS `&p pow (2 * k + 1)` THEN CONJ_TAC THENL
       [MATCH_MP_TAC REAL_POW_LE2 THEN
        ASM_SIMP_TAC[REAL_OF_NUM_LE; PRIME_GE_2; LE_0];
        MATCH_MP_TAC REAL_POW_MONO THEN
        ASM_SIMP_TAC[REAL_OF_NUM_LE; PRIME_IMP_NZ; LE_1; LE_ADD_RCANCEL] THEN
        REWRITE_TAC[LE_INDEX] THEN
        ASM_SIMP_TAC[MESON[PRIME_1] `prime p ==> ~(p = 1)`] THEN
        EXPAND_TAC "n" THEN MATCH_MP_TAC DIVIDES_EXP THEN
        ASM_SIMP_TAC[DIVIDES_FACT_PRIME]];
      MATCH_MP_TAC REAL_INV_LE_1 THEN MATCH_MP_TAC REAL_POW_LE_1 THEN
      REAL_ARITH_TAC];
    ALL_TAC] THEN
  TRANS_TAC REAL_LE_TRANS
   `&1 - sum {p | prime p /\ p <= 2 EXP k}
             (\p. inv(&p pow (index p n + 1)))` THEN
  CONJ_TAC THENL
   [ALL_TAC;
    MATCH_MP_TAC EXTREME_PRODUCT_ONE_MINUS THEN
    REWRITE_TAC[MERTENS_FINITE_PRIMES_LE] THEN
    ASM_MESON_TAC[REAL_LE_TRANS]] THEN
  REWRITE_TAC[REAL_ARITH `&1 - a <= &1 - b <=> b <= a`] THEN
  TRANS_TAC REAL_LE_TRANS
   `sum {p | prime p /\ p <= 2 EXP k} (\p. inv(&2 pow (2 * k + 1)))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC SUM_LE THEN ASM_SIMP_TAC[MERTENS_FINITE_PRIMES_LE];
    ALL_TAC] THEN
  SIMP_TAC[SUM_CONST; MERTENS_FINITE_PRIMES_LE] THEN
  TRANS_TAC REAL_LE_TRANS `&2 pow k * inv(&2 pow (2 * k + 1))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC REAL_LE_RMUL THEN
    SIMP_TAC[REAL_LE_INV_EQ; REAL_POW_LE; REAL_POS] THEN
    REWRITE_TAC[REAL_OF_NUM_POW; REAL_OF_NUM_LE] THEN
    TRANS_TAC LE_TRANS `CARD(1..2 EXP k)` THEN CONJ_TAC THENL
     [MATCH_MP_TAC CARD_SUBSET THEN
      REWRITE_TAC[FINITE_NUMSEG; SUBSET; IN_ELIM_THM; IN_NUMSEG] THEN
      MESON_TAC[PRIME_IMP_NZ; LE_1];
      REWRITE_TAC[CARD_NUMSEG_1; LE_REFL]];
    SUBGOAL_THEN `&2 pow (2 * k + 1) = &2 pow k * &2 pow (k + 1)` SUBST1_TAC
    THENL
     [REWRITE_TAC[GSYM REAL_POW_ADD] THEN AP_TERM_TAC THEN ARITH_TAC;
      ALL_TAC] THEN
    REWRITE_TAC[REAL_INV_MUL] THEN MATCH_MP_TAC REAL_EQ_IMP_LE THEN
    MP_TAC(SPECL [`&2`; `k:num`] REAL_POW_LT) THEN CONV_TAC REAL_FIELD]);;

let GRONWALL_FACT_SIZE = prove
 (`!k. ~(k = 0)
       ==> k <= FACT(2 EXP k) EXP (2 * k) /\
           3 <= FACT(2 EXP k) EXP (2 * k) /\
           log(log(&(FACT(2 EXP k) EXP (2 * k))))
           <= log(&2 pow k) + log(&2) + &2 * log(&k)`,
  GEN_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN `!m. FACT m <= m EXP m` ASSUME_TAC THENL
   [INDUCT_TAC THEN REWRITE_TAC[FACT; EXP; LE_REFL] THEN
    MATCH_MP_TAC LE_MULT2 THEN REWRITE_TAC[LE_REFL] THEN
    TRANS_TAC LE_TRANS `m EXP m` THEN ASM_REWRITE_TAC[EXP_MONO_LE] THEN
    ARITH_TAC;
    ALL_TAC] THEN
  REWRITE_TAC[REAL_OF_NUM_POW] THEN
  MP_TAC(SPEC `k:num` LT_POW2_REFL) THEN
  MP_TAC(SPEC `2 * k` LT_POW2_REFL) THEN
  SUBGOAL_THEN `log(&(2 EXP k)) = &k * log(&2)` MP_TAC THENL
   [SIMP_TAC[GSYM REAL_OF_NUM_POW; LOG_POW; REAL_OF_NUM_LT; ARITH];
    ALL_TAC] THEN
  ABBREV_TAC `m = 2 EXP k` THEN REPEAT DISCH_TAC THEN
  SUBGOAL_THEN `2 EXP (2 * k) <= FACT m EXP (2 * k)` ASSUME_TAC THENL
   [REWRITE_TAC[EXP_MONO_LE] THEN DISJ1_TAC THEN
    TRANS_TAC LE_TRANS `FACT 2` THEN CONJ_TAC THENL
     [CONV_TAC NUM_REDUCE_CONV; MATCH_MP_TAC FACT_MONO THEN ASM_ARITH_TAC];
    ALL_TAC] THEN
  REPEAT(CONJ_TAC THENL [ASM_ARITH_TAC; ALL_TAC]) THEN
  SUBGOAL_THEN `&0 < &m /\ &0 < &k` STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[REAL_OF_NUM_LT] THEN ASM_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `log(&(FACT m EXP (2 * k))) <= &m * &2 * &k pow 2`
  ASSUME_TAC THENL
   [REWRITE_TAC[GSYM REAL_OF_NUM_POW] THEN
    SIMP_TAC[LOG_POW; REAL_OF_NUM_LT; FACT_LT] THEN
    TRANS_TAC REAL_LE_TRANS `&(2 * k) * &m * &k * log(&2)` THEN CONJ_TAC THENL
     [MATCH_MP_TAC REAL_LE_LMUL THEN REWRITE_TAC[REAL_POS] THEN
      TRANS_TAC REAL_LE_TRANS `log(&m pow m)` THEN CONJ_TAC THENL
       [MATCH_MP_TAC LOG_MONO_LE_IMP THEN
        ASM_REWRITE_TAC[REAL_OF_NUM_LT; FACT_LT; REAL_OF_NUM_POW;
                        REAL_OF_NUM_LE];
        ASM_SIMP_TAC[LOG_POW; REAL_LE_REFL]];
      REWRITE_TAC[GSYM REAL_OF_NUM_MUL; REAL_ARITH
       `(&2 * k) * m * k * l = (m * &2 * k pow 2) * l`] THEN
      GEN_REWRITE_TAC RAND_CONV [GSYM REAL_MUL_RID] THEN
      MATCH_MP_TAC REAL_LE_LMUL THEN
      SIMP_TAC[REAL_LE_MUL; REAL_POS; REAL_POW_LE] THEN
      MP_TAC LOG_2_UPPER THEN REAL_ARITH_TAC];
    ALL_TAC] THEN
  TRANS_TAC REAL_LE_TRANS `log(&m * &2 * &k pow 2)` THEN CONJ_TAC THENL
   [MATCH_MP_TAC LOG_MONO_LE_IMP THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC LOG_POS_LT THEN REWRITE_TAC[REAL_OF_NUM_LT] THEN
    ASM_ARITH_TAC;
    ASM_SIMP_TAC[LOG_MUL; LOG_POW; REAL_LT_MUL; REAL_POW_LT; REAL_OF_NUM_LT;
                 ARITH; REAL_LE_REFL]]);;

let GRONWALL_FACT_LIMIT = prove
 (`((\k. product {p | prime p /\ &p <= &2 pow k} (\p. &1 - inv(&p)) *
         (log(&2 pow k) + log(&2) + &2 * log(&k)))
    ---> exp(--euler_mascheroni)) sequentially`,
  MP_TAC(ISPECL [`\k:num. &2 pow k`; `\k:num. log(&2) + &2 * log(&k)`]
    EXTREME_MERTENS_ALONG) THEN
  REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN CONJ_TAC THENL
   [X_GEN_TAC `B:real` THEN MP_TAC(SPEC `B:real` REAL_ARCH_SIMPLE) THEN
    MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `M:num` THEN DISCH_TAC THEN
    X_GEN_TAC `k:num` THEN DISCH_TAC THEN
    TRANS_TAC REAL_LE_TRANS `&M` THEN ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[REAL_OF_NUM_POW; REAL_OF_NUM_LE] THEN
    MP_TAC(SPEC `k:num` LT_POW2_REFL) THEN ASM_ARITH_TAC;
    MATCH_MP_TAC REALLIM_TRANSFORM_EVENTUALLY THEN
    EXISTS_TAC `\k. inv(&k) + &2 / log(&2) * log(&k) / &k` THEN
    CONJ_TAC THENL
     [REWRITE_TAC[EVENTUALLY_SEQUENTIALLY] THEN EXISTS_TAC `1` THEN
      X_GEN_TAC `k:num` THEN DISCH_TAC THEN
      SIMP_TAC[LOG_POW; REAL_OF_NUM_LT; ARITH] THEN
      SUBGOAL_THEN `&0 < &k /\ &0 < log(&2)` MP_TAC THENL
       [ASM_SIMP_TAC[REAL_OF_NUM_LT; LE_1; LOG_POS_LT; REAL_ARITH `&1 < &2`];
        CONV_TAC REAL_FIELD];
      MATCH_MP_TAC REALLIM_NULL_ADD THEN REWRITE_TAC[REALLIM_1_OVER_N] THEN
      MATCH_MP_TAC REALLIM_NULL_LMUL THEN REWRITE_TAC[REALLIM_LOG_OVER_N]]]);;

let GRONWALL_SIGMA_LARGE = prove
 (`!e N. &0 < e
         ==> ?n. N <= n /\
                 (exp(euler_mascheroni) - e) * &n * log(log(&n))
                 <= &(sigma n)`,
  REPEAT STRIP_TAC THEN
  ASM_CASES_TAC `exp(euler_mascheroni) - e <= &0` THENL
   [EXISTS_TAC `N + 3` THEN REWRITE_TAC[LE_ADD] THEN
    MP_TAC(SPEC `N + 3` EXTREME_LOG_LOG_POS) THEN
    REWRITE_TAC[ARITH_RULE `3 <= N + 3`] THEN STRIP_TAC THEN
    MATCH_MP_TAC(REAL_ARITH `&0 <= --a * b /\ &0 <= s ==> a * b <= s`) THEN
    REWRITE_TAC[REAL_POS] THEN MATCH_MP_TAC REAL_LE_MUL THEN
    CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    MATCH_MP_TAC REAL_LE_MUL THEN ASM_SIMP_TAC[REAL_POS; REAL_LT_IMP_LE];
    ALL_TAC] THEN
  MP_TAC(SPEC `exp(euler_mascheroni) - e`
   (MATCH_MP REALLIM_LMUL GRONWALL_FACT_LIMIT)) THEN
  MP_TAC(SPEC `1` (MATCH_MP REAL_SEQ_OFFSET (MATCH_MP REALLIM_POWN
   (EQT_ELIM(REAL_RAT_REDUCE_CONV `abs(inv(&2)) < &1`))))) THEN
  REWRITE_TAC[REAL_POW_INV; IMP_IMP] THEN
  DISCH_THEN(MP_TAC o MATCH_MP REALLIM_ADD o ONCE_REWRITE_RULE[CONJ_SYM]) THEN
  REWRITE_TAC[REALLIM_SEQUENTIALLY] THEN
  DISCH_THEN(MP_TAC o SPEC `e * exp(--euler_mascheroni)`) THEN
  ASM_SIMP_TAC[REAL_LT_MUL; REAL_EXP_POS_LT] THEN
  DISCH_THEN(X_CHOOSE_THEN `K:num` (MP_TAC o SPEC `K + N + 1`)) THEN
  REWRITE_TAC[LE_ADD] THEN
  MP_TAC(SPEC `K + N + 1` GRONWALL_FACT_SIGMA) THEN
  MP_TAC(SPEC `K + N + 1` GRONWALL_FACT_SIZE) THEN
  REWRITE_TAC[ADD_EQ_0; ARITH_EQ] THEN
  ABBREV_TAC `k = K + N + 1` THEN
  ABBREV_TAC `n = FACT(2 EXP k) EXP (2 * k)` THEN
  ABBREV_TAC `B = log(&2 pow k) + log(&2) + &2 * log(&k)` THEN
  ABBREV_TAC `L = log(log(&n))` THEN
  ABBREV_TAC `a = inv(&2 pow (k + 1))` THEN
  SUBGOAL_THEN
   `&0 < product {p | prime p /\ &p <= &2 pow k} (\p. &1 - inv(&p))`
  MP_TAC THENL
   [REWRITE_TAC[MERTENS_PRODUCT_EXP; REAL_EXP_POS_LT]; ALL_TAC] THEN
  ABBREV_TAC
   `P = product {p | prime p /\ &p <= &2 pow k} (\p. &1 - inv(&p))` THEN
  MP_TAC(SPEC `euler_mascheroni` REAL_EXP_NEG_MUL) THEN
  ABBREV_TAC `E = exp(euler_mascheroni)` THEN
  ABBREV_TAC `c = exp(--euler_mascheroni)` THEN
  REPEAT STRIP_TAC THEN EXISTS_TAC `n:num` THEN
  CONJ_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `(E - e) * P * B <= &1 - a` ASSUME_TAC THENL
   [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  TRANS_TAC REAL_LE_TRANS `(E - e) * &n * B` THEN CONJ_TAC THENL
   [MATCH_MP_TAC REAL_LE_LMUL THEN
    CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REWRITE_TAC[REAL_POS];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`(E - e) * &n * B`; `&(sigma n)`; `P:real`]
    REAL_LE_RMUL_EQ) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  TRANS_TAC REAL_LE_TRANS `&n * (&1 - a)` THEN ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[REAL_ARITH `((E - e) * n * B) * P = n * (E - e) * P * B`] THEN
  MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REWRITE_TAC[REAL_POS]);;

(* ------------------------------------------------------------------------- *)
(* The two theorems.                                                         *)
(*                                                                           *)
(* LANDAU_TOTIENT: the first clause is LANDAU_TOTIENT_LOWER. For the second  *)
(* let e > 0 and N be given, and write c = exp(-gamma), so that              *)
(* exp(gamma) = 1/c > 1 / (c + e). GRONWALL_SIGMA_LARGE with                 *)
(* exp(gamma) - 1 / (c + e) in the place of e gives an n >= N + 3 with       *)
(* (1 / (c + e)) n log log n <= sigma(n), and then                           *)
(* phi(n) log log n / n <= c + e by EXTREME_ORDER_DUAL, as                   *)
(* sigma(n) phi(n) <= n^2 (EXTREME_SIGMA_PHI) and n, log log n > 0           *)
(* (EXTREME_LOG_LOG_POS).                                                    *)
(*                                                                           *)
(* GRONWALL_SIGMA: the second clause is GRONWALL_SIGMA_LARGE. For the first  *)
(* let e > 0, and write E = exp(gamma), so that exp(-gamma) = 1/E >          *)
(* 1 / (E + e). LANDAU_TOTIENT_LOWER with exp(-gamma) - 1 / (E + e) in the   *)
(* place of e gives an N with 1 / (E + e) <= phi(n) log log n / n for        *)
(* n >= N, and then sigma(n) <= (E + e) n log log n for n >= N + 3 by        *)
(* EXTREME_ORDER_DUAL.                                                       *)
(* ------------------------------------------------------------------------- *)

let LANDAU_TOTIENT = prove
 (`(!e. &0 < e
        ==> ?N. !n. N <= n
                    ==> exp(--euler_mascheroni) - e
                        <= &(phi n) * log(log(&n)) / &n) /\
   (!e N. &0 < e
          ==> ?n. N <= n /\
                  &(phi n) * log(log(&n)) / &n
                  <= exp(--euler_mascheroni) + e)`,
  REWRITE_TAC[LANDAU_TOTIENT_LOWER] THEN REPEAT STRIP_TAC THEN
  MP_TAC(SPECL
   [`exp(euler_mascheroni) - inv(exp(--euler_mascheroni) + e)`; `N + 3`]
   GRONWALL_SIGMA_LARGE) THEN
  SUBGOAL_THEN `&0 < exp(--euler_mascheroni) + e` ASSUME_TAC THENL
   [MP_TAC(SPEC `--euler_mascheroni` REAL_EXP_POS_LT) THEN
    ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  ANTS_TAC THENL
   [REWRITE_TAC[REAL_SUB_LT] THEN
    SUBGOAL_THEN `exp(euler_mascheroni) = inv(exp(--euler_mascheroni))`
    SUBST1_TAC THENL [REWRITE_TAC[REAL_EXP_NEG; REAL_INV_INV]; ALL_TAC] THEN
    MATCH_MP_TAC REAL_LT_INV2 THEN REWRITE_TAC[REAL_EXP_POS_LT] THEN
    ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  REWRITE_TAC[REAL_ARITH `E - (E - x) = x`] THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `n:num` THEN STRIP_TAC THEN
  CONJ_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  MP_TAC(SPEC `n:num` EXTREME_LOG_LOG_POS) THEN
  ANTS_TAC THENL [ASM_ARITH_TAC; STRIP_TAC] THEN
  MP_TAC(ISPECL
   [`exp(--euler_mascheroni) + e`; `log(log(&n))`; `&n`; `&(sigma n)`;
    `&(phi n)`] EXTREME_ORDER_DUAL) THEN
  ASM_SIMP_TAC[REAL_POS; EXTREME_SIGMA_PHI]);;

let GRONWALL_SIGMA = prove
 (`(!e. &0 < e
        ==> ?N. !n. N <= n
                    ==> &(sigma n)
                        <= (exp(euler_mascheroni) + e) * &n * log(log(&n))) /\
   (!e N. &0 < e
          ==> ?n. N <= n /\
                  (exp(euler_mascheroni) - e) * &n * log(log(&n))
                  <= &(sigma n))`,
  REWRITE_TAC[GRONWALL_SIGMA_LARGE] THEN REPEAT STRIP_TAC THEN
  MP_TAC(SPEC `exp(--euler_mascheroni) - inv(exp(euler_mascheroni) + e)`
    LANDAU_TOTIENT_LOWER) THEN
  SUBGOAL_THEN `&0 < exp(euler_mascheroni) + e` ASSUME_TAC THENL
   [MP_TAC(SPEC `euler_mascheroni` REAL_EXP_POS_LT) THEN
    ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  ANTS_TAC THENL
   [REWRITE_TAC[REAL_SUB_LT; REAL_EXP_NEG] THEN MATCH_MP_TAC REAL_LT_INV2 THEN
    REWRITE_TAC[REAL_EXP_POS_LT] THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  REWRITE_TAC[REAL_ARITH `c - (c - x) = x`] THEN
  DISCH_THEN(X_CHOOSE_TAC `N:num`) THEN EXISTS_TAC `N + 3` THEN
  X_GEN_TAC `n:num` THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `n:num`) THEN
  ANTS_TAC THENL [ASM_ARITH_TAC; DISCH_TAC] THEN
  MP_TAC(SPEC `n:num` EXTREME_LOG_LOG_POS) THEN
  ANTS_TAC THENL [ASM_ARITH_TAC; STRIP_TAC] THEN
  MP_TAC(ISPECL
   [`exp(euler_mascheroni) + e`; `log(log(&n))`; `&n`; `&(sigma n)`;
    `&(phi n)`] EXTREME_ORDER_DUAL) THEN
  ASM_SIMP_TAC[REAL_POS; EXTREME_SIGMA_PHI]);;

prioritize_real();;
prioritize_num();;
