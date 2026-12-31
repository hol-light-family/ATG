(* ========================================================================= *)
(* Mertens's third theorem with Euler's constant, from HOL Light's library   *)
(* alone.                                                                    *)
(*                                                                           *)
(*   MERTENS_THIRD                                                           *)
(*     |- ((\n. product {p | prime p /\ p <= n} (\p. &1 - inv(&p)) *         *)
(*              log(&n)) ---> exp(--euler_mascheroni)) sequentially          *)
(*   MERTENS_PRODUCT_LOG_EULER                                               *)
(*     |- ?C. !x. &2 <= x                                                    *)
(*                ==> abs(sum {p | prime p /\ &p <= x}                       *)
(*                            (\p. --log(&1 - inv(&p))) -                    *)
(*                        log(log x) - euler_mascheroni)                     *)
(*                    <= C / log x                                           *)
(*                                                                           *)
(* In the usual notation, with gamma for Euler's constant and with p running *)
(* over the primes:                                                          *)
(*   (the product of 1 - 1/p over p <= n) log n -> exp(-gamma),              *)
(*   the sum of -log(1 - 1/p) over p <= x                                    *)
(*                          = log log x + gamma + O(1 / log x)               *)
(* for n -> infinity and for real x >= 2. The first statement is the third   *)
(* theorem of F. Mertens ("Ein Beitrag zur analytischen Zahlentheorie",      *)
(* Journal fuer die reine und angewandte Mathematik 78 (1874)): the product  *)
(* is asymptotic to exp(-gamma) / log x (G. H. Hardy and E. M. Wright, An    *)
(* introduction to the theory of numbers, chapter XXII). The second is the   *)
(* same theorem for the logarithm of the product, with the error term of     *)
(* Mertens, and the first follows from it. The first is proved along every   *)
(* sequence f of real numbers that tends to infinity, in the place of the    *)
(* sequence of the natural numbers (MERTENS_THIRD_ALONG):                    *)
(*   (the product of 1 - 1/p over p <= f(n)) log f(n) -> exp(-gamma).        *)
(* No hypothesis is used, and this file needs HOL Light's library alone: its *)
(* load reads no other proof of this repository. Extras/mertens_constant.ml  *)
(* has the product with the error term of the Riemann hypothesis             *)
(* (RH_MERTENS_THIRD), and Extras/landau_gronwall.ml takes from              *)
(* MERTENS_THIRD_ALONG the theorems of Landau and of Gronwall on the extreme *)
(* orders of Euler's function and of the sum of the divisors. In the         *)
(* statements:                                                               *)
(*                                                                           *)
(* - x is a real number and & embeds the natural numbers in the real         *)
(*   numbers. The sum is over the primes p <= x and the product over the     *)
(*   primes p <= n for a natural number n; these sets are finite.            *)
(* - euler_mascheroni is Euler's constant gamma = 0.5772..., defined in      *)
(*   Multivariate/gamma.ml of HOL Light as the limit of                      *)
(*   1 + 1/2 + ... + 1/n - log n (EULER_MASCHERONI), and                     *)
(*   exp(--euler_mascheroni) is exp(-gamma) = 0.5614...                      *)
(* - (f ---> l) sequentially says that the sequence f of real numbers tends  *)
(*   to l.                                                                   *)
(* - log is the natural logarithm; for x >= 2 the number log x is positive,  *)
(*   so log(log x) is the logarithm of a positive number.                    *)
(* - The constant C is bound by a quantifier and depends on nothing.         *)
(*                                                                           *)
(* The route. Write U(x) for the sum of -log(1 - 1/p) over the primes        *)
(* p <= x, so that the product of 1 - 1/p over these primes is exp(-U(x))    *)
(* (MERTENS_PRODUCT_EXP). By MERTENS_RECIP of Sieve/primes.ml, for the sum   *)
(* of 1/p, and RMT_LOG_SERIES, for the difference between -log(1 - 1/p) and  *)
(* 1/p, U(x) = log log x + K + O(1 / log x) with a constant K that these     *)
(* theorems do not name. What has to be shown is K = gamma                   *)
(* (MERTENS_CONSTANT_EULER). The classical proof compares the sum of         *)
(* p^(-1-d) over the primes with log zeta(1 + d) as d tends to 0 and takes   *)
(* gamma from the integral of exp(-t) log t over the positive numbers t,     *)
(* which is -gamma. Here the same comparison is made through Abel's limit    *)
(* theorem against the harmonic series, where gamma is present by its        *)
(* definition, and no integral is needed.                                    *)
(* - Blocks. Let A(k) = U(e^k) - U(e^(k-1)) for k >= 1, the sum of           *)
(*   -log(1 - 1/p) over the primes p with e^(k-1) < p <= e^k; A(k) >= 0      *)
(*   (MERTENS_BLOCK_POS). The sum of A(1), ..., A(n) is U(e^n)               *)
(*   (MERTENS_PRIME_SUM_TELESCOPE). So if U(e^n) - log n tends to K, then so *)
(*   does A(1) + ... + A(n) - log n.                                         *)
(* - Abel (MERTENS_ABEL_HARMONIC). Let A be any real sequence such that      *)
(*   A(1) + ... + A(n) - log n tends to L. The sequence A(k) - 1/k has       *)
(*   partial sums that tend to L - gamma (EULER_MASCHERONI). By Abel's limit *)
(*   theorem (REAL_ABEL_LIMIT_THEOREM of Multivariate/realanalysis.ml) the   *)
(*   sum of the (A(k) - 1/k) r^k tends to L - gamma as r tends to 1 from     *)
(*   below, and the sum of the r^k / k is -log(1 - r) (MERTENS_LOG_SERIES).  *)
(*   So, with F(r) the sum of the A(k) r^k,                                  *)
(*     F(r) + log(1 - r) -> L - gamma   as r -> 1 from below.                *)
(* - The blocks against the primes (MERTENS_PRIME_BLOCK, MERTENS_BLOCKS).    *)
(*   Let d > 0 and r = e^(-d), and let W(x) be the sum of                    *)
(*   -log(1 - 1/p) p^(-d) over the primes p <= x. A prime p with             *)
(*   e^(k-1) < p <= e^k has r^k <= p^(-d) <= r^(k-1) = e^d r^k. So the sum   *)
(*   of the A(k) r^k over k <= n is at most W(e^n), and W(e^n) is at most    *)
(*   e^d times that sum.                                                     *)
(* - The Euler product (MERTENS_EULER_LOG, MERTENS_EULER_SUM_LE_LIMIT). Let  *)
(*   V(x) be the sum of -log(1 - p^(-1-d)) over the primes p <= x. The V(n)  *)
(*   increase to log zeta(1 + d) (EULER_PRODUCT of 100/pnt.ml), where        *)
(*   zeta(1 + d) is real and >= 1.                                           *)
(* - W against V (MERTENS_LOG_TERM, MERTENS_WEIGHT_TERM,                     *)
(*   MERTENS_WEIGHT_COMPARISON). For 0 < q <= 1/2 and 0 < u <= 1,            *)
(*     abs((-log(1 - q)) u + log(1 - q u)) <= 2 q^2 (1 - u),                 *)
(*   by the mean value theorem. With q = 1/p and u = p^(-d), where           *)
(*   1 - u <= d log p, the terms of W and of V at p differ by at most 2 d    *)
(*   log(p) / p^2, and the sum of the log(n) / n^2 converges                 *)
(*   (MERTENS_LOG_SQUARE_SUMMABLE). So abs(W(x) - V(x)) <= B d for all x and *)
(*   all d > 0, with a constant B.                                           *)
(* - The pole (MERTENS_ZETA_POLE_REAL, MERTENS_ZETA_POLE_LOG). d zeta(1 + d) *)
(*   tends to 1 as d tends to 0 from above (RIEMANN_ZETA_POLE of             *)
(*   Multivariate/zeta.ml), so log zeta(1 + d) + log d tends to 0.           *)
(* - The squeeze (MERTENS_BLOCK_SERIES_BOUNDS, MERTENS_LOG_ONE_MINUS_EXP,    *)
(*   MERTENS_CONSTANT_EULER). By the last three points, with l = F(e^(-d)),  *)
(*     l <= log zeta(1 + d) + B d,   log zeta(1 + d) <= e^d l + B d.         *)
(*   With log d - 2 d <= log(1 - e^(-d)) <= log d for 0 < d <= 1/2 this      *)
(*   gives, for r = e^(-d),                                                  *)
(*     abs(F(r) + log(1 - r))                                                *)
(*       <= abs(log zeta(1 + d) + log d) + (abs B + 2) d - d log d,          *)
(*   which tends to 0 along d = 1/(N + 1). Along the same sequence           *)
(*   F(r) + log(1 - r) tends to K - gamma by Abel. So K = gamma.             *)
(* - Mertens's theorem. Hence U(x) = log log x + gamma + O(1 / log x)        *)
(*   (MERTENS_PRODUCT_LOG_EULER). Let f be a sequence of real numbers that   *)
(*   tends to infinity. Then 1 / log f(n) tends to 0                         *)
(*   (MERTENS_INV_LOG_ALONG), so U(f(n)) - log log f(n) tends to gamma       *)
(*   (MERTENS_THIRD_LOG_ALONG), and the exponential of its negative, which   *)
(*   is the product of 1 - 1/p over the primes p <= f(n) times log f(n),     *)
(*   tends to exp(-gamma) (MERTENS_THIRD_ALONG). MERTENS_THIRD_LOG and       *)
(*   MERTENS_THIRD are the case f(n) = n.                                    *)
(*                                                                           *)
(* Lemmas:                                                                   *)
(*   RMT_LOG_SQRT               what is used of log t and sqrt t for t >= 2  *)
(*   RMT_LOG_SERIES             the sums of -log(1 - 1/p) - 1/p have a       *)
(*                              limit, with the error 6/x                    *)
(*   MERTENS_LOG_SERIES         the sum of the r^k / k is -log(1 - r)        *)
(*   MERTENS_ABEL_HARMONIC      if A(1) + ... + A(n) - log n -> L, then the  *)
(*                              sum of the A(k) r^k, plus log(1 - r), tends  *)
(*                              to L - gamma as r -> 1 from below            *)
(*   MERTENS_PRIME_RPOW         0 < 1 - p^(-(1 + d)) < 1                     *)
(*   MERTENS_FINITE_PRIMES_LE   the primes p <= n are finitely many          *)
(*   MERTENS_ZETA_REAL          zeta is real at the real numbers             *)
(*   MERTENS_EULER_LOG          zeta(1 + d) >= 1, and the V(n) tend to       *)
(*                              log zeta(1 + d)                              *)
(*   MERTENS_ZETA_POLE_REAL     d zeta(1 + d) -> 1 as d -> 0 from above      *)
(*   MERTENS_ZETA_POLE_LOG      log zeta(1 + d) + log d -> 0                 *)
(*   MERTENS_PRIME_LOG_POS      -log(1 - 1/p) >= 0                           *)
(*   MERTENS_PRIME_SUM_TELESCOPE                                             *)
(*                              a sum over the primes p <= e^n as the sum    *)
(*                              of its increments over the blocks            *)
(*   MERTENS_EXP_RPOW           (e^t)^(-d) = e^(-(d t))                      *)
(*   MERTENS_PRIME_BLOCK        the increment of W over (x,y] between        *)
(*                              y^(-d) and x^(-d) times that of U            *)
(*   MERTENS_BLOCKS             the sum of the A(k) r^k over k <= n against  *)
(*                              W(e^n)                                       *)
(*   MERTENS_LOG_TERM           abs((-log(1 - q)) u + log(1 - q u))          *)
(*                              <= 2 q^2 (1 - u)                             *)
(*   MERTENS_LOG_SQUARE_SUMMABLE                                             *)
(*                              the series of the log(n) / n^2 converges     *)
(*   MERTENS_PRIME_LOG_SQUARE_BOUND                                          *)
(*                              the sums of log(p) / p^2 are bounded         *)
(*   MERTENS_WEIGHT_TERM        the terms of W and V at a prime compared     *)
(*   MERTENS_WEIGHT_COMPARISON  abs(W(x) - V(x)) <= B d                      *)
(*   MERTENS_BLOCK_POS          A(k) >= 0                                    *)
(*   MERTENS_EULER_TERM_POS     -log(1 - p^(-(1 + d))) >= 0                  *)
(*   MERTENS_EULER_SUM_LE_LIMIT V(x) <= log zeta(1 + d)                      *)
(*   MERTENS_BLOCK_SERIES_BOUNDS                                             *)
(*                              the two bounds for F(e^(-d))                 *)
(*   MERTENS_LOG_ONE_MINUS_EXP  log d - 2 d <= log(1 - e^(-d)) <= log d      *)
(*   MERTENS_CONSTANT_EULER     if U(e^n) - log n -> K, then K = gamma       *)
(*   MERTENS_PRODUCT_LOG_EULER  abs(U(x) - log log x - gamma) <= C / log x   *)
(*   MERTENS_PRODUCT_EXP        the product of 1 - 1/p is exp(-U(x))         *)
(*   MERTENS_INV_LOG_ALONG      1 / log f(n) -> 0 if f(n) -> infinity        *)
(*   MERTENS_THIRD_LOG_ALONG    U(f(n)) - log log f(n) -> gamma if           *)
(*                              f(n) -> infinity                             *)
(*   MERTENS_THIRD_LOG          U(n) - log log n -> gamma                    *)
(*   MERTENS_THIRD_ALONG        the product over p <= f(n), times log f(n),  *)
(*                              -> exp(-gamma) if f(n) -> infinity           *)
(*                                                                           *)
(* Needs, of HOL Light only: Sieve/primes.ml (MERTENS_RECIP,                 *)
(* LOG_ONE_MINUS_BOUNDS, SUM_PRIMES_INTERVAL, SUM_PRIME_SQUARES_TAIL,        *)
(* FINITE_PRIMES_LE_REAL, FINITE_PRIMES_LT), Sieve/nt.ml (LOG_2_LOWER,       *)
(* LOG_POW_LE_SQRT, FINITE_NUM_INTERVAL), Sieve/sums.ml (CAUCHY_RATE_LIMIT), *)
(* Sieve/dseries.ml (DSERIES_ABS_SUMMABLE), 100/pnt.ml (EULER_PRODUCT),      *)
(* Multivariate/zeta.ml (riemann_zeta, RIEMANN_ZETA_POLE,                    *)
(* REAL_RIEMANN_ZETA), Multivariate/gamma.ml (euler_mascheroni,              *)
(* EULER_MASCHERONI), Multivariate/cauchy.ml (CLOG_CONVERGES),               *)
(* Multivariate/realanalysis.ml (the limits and the series of real numbers:  *)
(* REAL_ABEL_LIMIT_THEOREM, REALLIM_COMPOSE_WITHIN, REALLIM_UNIQUE,          *)
(* REALLIM_SEQUENTIALLY, REALLIM_NULL, REALLIM_NULL_COMPARISON,              *)
(* REALLIM_NULL_ADD, REALLIM_NULL_LMUL, REALLIM_TRANSFORM_EVENTUALLY,        *)
(* REALLIM_REAL_CONTINUOUS_FUNCTION, REALLIM_LBOUND, REALLIM_UBOUND,         *)
(* REALLIM_SUB, REALLIM_NEG, REALLIM_ABS, REALLIM_COMPLEX,                   *)
(* REALLIM_WITHINREAL, REALLIM_WITHINREAL_SUBSET, EVENTUALLY_WITHINREAL,     *)
(* REALLIM_1_OVER_N, REALLIM_1_OVER_N_OFFSET, REALLIM_LOG_OVER_N,            *)
(* REAL_SEQ_OFFSET, REAL_SERIES_FROM, REAL_SERIES_ADD, REAL_SUMS_INFSUM,     *)
(* REAL_SUMS_SUMMABLE, REAL_INFSUM_UNIQUE, REAL_SUMS_COMPLEX,                *)
(* REAL_SUMMABLE_COMPLEX, REAL_PARTIAL_SUMS_LE_INFSUM_GEN,                   *)
(* REAL_CONTINUOUS_AT_EXP, REAL_CONTINUOUS_AT_LOG,                           *)
(* HAS_REAL_DERIVATIVE_ATREAL_WITHIN, REAL_MVT_VERY_SIMPLE, REAL_DIFF_TAC,   *)
(* atreal), Multivariate/transcendentals.ml (log, exp, rpow, cpow, EXP_LOG,  *)
(* LOG_EXP, LOG_1, LOG_INV, LOG_MUL, LOG_PRODUCT, LOG_POS, LOG_POS_LT,       *)
(* LOG_LT_X, LOG_MONO_LE_IMP, REAL_EXP_0, REAL_EXP_ADD, REAL_EXP_NEG,        *)
(* REAL_EXP_N, REAL_EXP_SUM, REAL_EXP_LE_X, REAL_EXP_LT_1, REAL_EXP_MONO_LE, *)
(* REAL_EXP_POS_LE, REAL_EXP_POS_LT, RPOW_ADD, RPOW_NEG, RPOW_POW, RPOW_LE2, *)
(* RPOW_LE_1, RPOW_LT_1, RPOW_POS_LE, RPOW_POS_LT, CX_LOG, CX_RPOW, CPOW_N), *)
(* Library/products.ml (PRODUCT_EQ, PRODUCT_LE, PRODUCT_ONE) and             *)
(* Library/prime.ml (PRIME_GE_2); and of the files that these read,          *)
(* Multivariate/complex_algebra.ml (Cx, Re, cproduct, complex_div, REAL,     *)
(* REAL_CX, RE_CX, COMPLEX_NORM_CX, CX_INJ, CX_ADD, CX_SUB, CX_NEG, CX_MUL,  *)
(* CX_DIV, CX_INV, CX_POW, CX_PRODUCT, CPRODUCT_EQ, COMPLEX_POW_1,           *)
(* COMPLEX_POW_ADD, COMPLEX_POW_MUL, COMPLEX_POW_ONE, COMPLEX_RING),         *)
(* Multivariate/topology.ml (LIM_AT, SERIES_NEG, SUMMABLE_EQ),               *)
(* Multivariate/metric.ml (sequentially, within, real_sums, real_summable,   *)
(* real_infsum, EVENTUALLY_SEQUENTIALLY, EVENTUALLY_TRUE, ALWAYS_EVENTUALLY, *)
(* TRIVIAL_LIMIT_SEQUENTIALLY), Multivariate/misc.ml (from, IN_FROM,         *)
(* IN_REAL_INTERVAL) and Multivariate/vectors.ml (dist).                     *)
(* Priority: real.                                                           *)
(* ========================================================================= *)

(* This file reads no file of the repository. A file that needs it beside    *)
(* files of the repository names those first: they read the proof of the     *)
(* Riemann hypothesis and with it Multivariate/make_complex.ml of HOL Light, *)
(* which must be read before the files that need parts of it.                *)

type_invention_error := false;;
needs "Library/prime.ml";;
type_invention_error := false;;
needs "Library/products.ml";;
type_invention_error := false;;
needs "Multivariate/transcendentals.ml";;
type_invention_error := false;;
needs "Multivariate/realanalysis.ml";;
type_invention_error := false;;
needs "Multivariate/cauchy.ml";;
type_invention_error := false;;
needs "Multivariate/gamma.ml";;
type_invention_error := false;;
needs "Multivariate/zeta.ml";;
type_invention_error := false;;
needs "100/pnt.ml";;
type_invention_error := false;;
needs "Sieve/nt.ml";;
type_invention_error := false;;
needs "Sieve/sums.ml";;
type_invention_error := false;;
needs "Sieve/dseries.ml";;
type_invention_error := false;;
needs "Sieve/primes.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* Two preliminary lemmas.                                                   *)
(*                                                                           *)
(* RMT_LOG_SQRT: for t >= 2, log t >= log 2 >= 2/3 (LOG_2_LOWER),            *)
(* log t <= 2 sqrt(t) (LOG_POW_LE_SQRT with the exponent 1), sqrt(t) >= 1,   *)
(* and sqrt(t)^2 = t.                                                        *)
(*                                                                           *)
(* RMT_LOG_SERIES: the sums of -log(1 - 1/p) - 1/p over the primes p <= x    *)
(* have a limit, from which they differ by at most 6/x. For a prime p the    *)
(* term lies between 0 and 2/p^2 (LOG_ONE_MINUS_BOUNDS at 1/p <= 1/2). For   *)
(* 2 <= x <= y the difference of the sums at y and at x is the sum of the    *)
(* terms over the primes in (x,y] (SUM_PRIMES_INTERVAL): it is not           *)
(* negative, and at most twice the sum of 1/p^2 over the primes in           *)
(* [x,y + 1), which is at most 3/x (SUM_PRIME_SQUARES_TAIL). 6/x is small    *)
(* at x = 6/e + 2: CAUCHY_RATE_LIMIT of Sieve/sums.ml.                       *)
(* ------------------------------------------------------------------------- *)

let RMT_LOG_SQRT = prove
 (`!t. &2 <= t
       ==> &0 < t /\ &0 < log t /\ &2 / &3 <= log t /\
           log t <= &2 * sqrt t /\ &0 < sqrt t /\ &1 <= sqrt t /\
           sqrt t pow 2 = t`,
  GEN_TAC THEN DISCH_TAC THEN
  MP_TAC(SPECL [`&2`; `t:real`] LOG_MONO_LE_IMP) THEN
  MP_TAC(SPECL [`1`; `t:real`] LOG_POW_LE_SQRT) THEN
  MP_TAC(SPECL [`&1`; `t:real`] REAL_LE_RSQRT) THEN
  MP_TAC(SPEC `t:real` SQRT_POW_2) THEN MP_TAC LOG_2_LOWER THEN
  REWRITE_TAC[REAL_POW_1; REAL_MUL_RID; REAL_POW_ONE] THEN
  ASM_REAL_ARITH_TAC);;

let RMT_LOG_SERIES = prove
 (`?G C. !x. &2 <= x
             ==> abs(sum {p | prime p /\ &p <= x}
                         (\p. --log(&1 - inv(&p)) - inv(&p)) - G) <= C / x`,
  MP_TAC(ISPECL
   [`\x. sum {p | prime p /\ &p <= x} (\p. --log(&1 - inv(&p)) - inv(&p))`;
    `\x. &6 / x`; `&2`] CAUCHY_RATE_LIMIT) THEN
  REWRITE_TAC[] THEN ANTS_TAC THENL
   [CONJ_TAC THENL
     [MAP_EVERY X_GEN_TAC [`x:real`; `y:real`] THEN STRIP_TAC THEN
      SUBGOAL_THEN
       `!p. prime p
            ==> &0 <= --log(&1 - inv(&p)) - inv(&p) /\
                --log(&1 - inv(&p)) - inv(&p) <= &2 * inv(&p pow 2)`
      ASSUME_TAC THENL
       [X_GEN_TAC `p:num` THEN DISCH_THEN(MP_TAC o MATCH_MP PRIME_GE_2) THEN
        REWRITE_TAC[GSYM REAL_OF_NUM_LE] THEN DISCH_TAC THEN
        MP_TAC(SPEC `inv(&p)` LOG_ONE_MINUS_BOUNDS) THEN
        REWRITE_TAC[REAL_POW_INV; REAL_LE_INV_EQ; REAL_POS] THEN
        ANTS_TAC THENL
         [MATCH_MP_TAC REAL_LE_INV2 THEN ASM_REAL_ARITH_TAC;
          REAL_ARITH_TAC];
        ALL_TAC] THEN
      ASM_SIMP_TAC[GSYM SUM_PRIMES_INTERVAL; GSYM SUM_RESTRICT_SET] THEN
      MATCH_MP_TAC(REAL_ARITH
       `!q. &0 <= s /\ s <= &2 * q /\ q <= &3 / x ==> abs s <= &6 / x`) THEN
      EXISTS_TAC
       `sum {p | prime p /\ x <= &p /\ &p < y + &1} (\p. inv(&p pow 2))` THEN
      ASM_SIMP_TAC[SUM_PRIME_SQUARES_TAIL; GSYM SUM_LMUL] THEN CONJ_TAC THENL
       [MATCH_MP_TAC SUM_POS_LE THEN ASM_SIMP_TAC[IN_ELIM_THM]; ALL_TAC] THEN
      MATCH_MP_TAC SUM_LE_INCLUDED THEN EXISTS_TAC `\p:num. p` THEN
      SIMP_TAC[FINITE_RESTRICT; FINITE_NUM_INTERVAL; REAL_LE_MUL;
               REAL_LE_INV_EQ; REAL_POW_LE; REAL_POS] THEN
      REWRITE_TAC[IN_ELIM_THM] THEN CONJ_TAC THENL
       [MATCH_MP_TAC FINITE_SUBSET THEN
        EXISTS_TAC `{p | prime p /\ &p < y + &1}` THEN
        REWRITE_TAC[FINITE_PRIMES_LT] THEN SET_TAC[];
        X_GEN_TAC `p:num` THEN STRIP_TAC THEN EXISTS_TAC `p:num` THEN
        ASM_SIMP_TAC[] THEN ASM_REAL_ARITH_TAC];
      X_GEN_TAC `e:real` THEN DISCH_TAC THEN EXISTS_TAC `&6 / e + &2` THEN
      SUBGOAL_THEN `&0 < &6 / e` ASSUME_TAC THENL
       [ASM_SIMP_TAC[REAL_LT_DIV; REAL_ARITH `&0 < &6`]; ALL_TAC] THEN
      ASM_SIMP_TAC[REAL_LT_LDIV_EQ; REAL_ARITH `&0 < a ==> &0 < a + &2`] THEN
      ASM_SIMP_TAC[REAL_FIELD
       `&0 < e ==> e * (&6 / e + &2) = &6 + &2 * e`] THEN
      ASM_REAL_ARITH_TAC];
    MATCH_MP_TAC MONO_EXISTS THEN GEN_TAC THEN DISCH_TAC THEN
    EXISTS_TAC `&6` THEN ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* Abel's limit theorem against the harmonic series.                         *)
(*                                                                           *)
(* MERTENS_LOG_SERIES: for abs r < 1 the series of the r^k / k, k >= 1, has  *)
(* the sum -log(1 - r). It is CLOG_CONVERGES of Multivariate/cauchy.ml (the  *)
(* series of the (-1)^(k + 1) z^k / k has the sum clog(1 + z) for a complex  *)
(* z with norm z < 1) at z = -r, with the signs changed.                     *)
(*                                                                           *)
(* MERTENS_ABEL_HARMONIC: let A be a sequence of real numbers such that      *)
(* A(1) + ... + A(n) - log n tends to L. Then the series of the A(k) r^k     *)
(* converges for abs r < 1, and its sum plus log(1 - r) tends to L - gamma   *)
(* as r tends to 1 from below, where gamma is Euler's constant. The partial  *)
(* sums of the A(k) - 1/k are those of the A(k) minus log n, less            *)
(* 1 + 1/2 + ... + 1/n - log n, and tend to L - gamma (EULER_MASCHERONI of   *)
(* Multivariate/gamma.ml). So the series of the A(k) - 1/k has the sum       *)
(* L - gamma, and by Abel's limit theorem (REAL_ABEL_LIMIT_THEOREM of        *)
(* Multivariate/realanalysis.ml) the series of the (A(k) - 1/k) r^k          *)
(* converges for abs r < 1, to a sum that tends to L - gamma as r tends to 1 *)
(* within r <= 1. Adding the series of MERTENS_LOG_SERIES gives the series   *)
(* of the A(k) r^k, with the sum of the former minus log(1 - r). Nothing is  *)
(* asked of the signs of the A(k).                                           *)
(* ------------------------------------------------------------------------- *)

let MERTENS_LOG_SERIES = prove
 (`!r. abs r < &1 ==> ((\k. r pow k / &k) real_sums --log(&1 - r)) (from 1)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPEC `Cx(--r)` CLOG_CONVERGES) THEN
  ASM_REWRITE_TAC[COMPLEX_NORM_CX; REAL_ABS_NEG; GSYM CX_ADD;
                  GSYM real_sub] THEN
  ASM_SIMP_TAC[GSYM CX_LOG; REAL_ARITH `abs r < &1 ==> &0 < &1 - r`] THEN
  DISCH_THEN(MP_TAC o MATCH_MP SERIES_NEG) THEN
  REWRITE_TAC[REAL_SUMS_COMPLEX; o_DEF; CX_NEG; CX_DIV; CX_POW] THEN
  MATCH_MP_TAC EQ_IMP THEN AP_THM_TAC THEN AP_THM_TAC THEN AP_TERM_TAC THEN
  REWRITE_TAC[FUN_EQ_THM] THEN X_GEN_TAC `k:num` THEN
  REWRITE_TAC[COMPLEX_POW_ADD; COMPLEX_POW_1; complex_div] THEN
  SUBGOAL_THEN `--Cx r pow k = --Cx(&1) pow k * Cx r pow k` SUBST1_TAC THENL
   [REWRITE_TAC[GSYM COMPLEX_POW_MUL] THEN AP_THM_TAC THEN AP_TERM_TAC THEN
    CONV_TAC COMPLEX_RING;
    ALL_TAC] THEN
  SUBGOAL_THEN `--Cx(&1) pow k * --Cx(&1) pow k = Cx(&1)` MP_TAC THENL
   [REWRITE_TAC[GSYM COMPLEX_POW_MUL] THEN
    REWRITE_TAC[COMPLEX_RING `--Cx(&1) * --Cx(&1) = Cx(&1)`;
                COMPLEX_POW_ONE];
    CONV_TAC COMPLEX_RING]);;

let MERTENS_ABEL_HARMONIC = prove
 (`!A L. ((\n. sum (1..n) A - log(&n)) ---> L) sequentially
         ==> (!r. abs r < &1 ==> real_summable (from 1) (\k. A k * r pow k)) /\
             ((\r. real_infsum (from 1) (\k. A k * r pow k) + log(&1 - r))
              ---> L - euler_mascheroni) (atreal (&1) within {r | r < &1})`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `((\k. A k - inv(&k)) real_sums (L - euler_mascheroni)) (from 1)`
  ASSUME_TAC THENL
   [REWRITE_TAC[REAL_SERIES_FROM; SUM_SUB_NUMSEG] THEN
    MP_TAC(CONJ (ASSUME `((\n. sum (1..n) A - log(&n)) ---> L) sequentially`)
                EULER_MASCHERONI) THEN
    DISCH_THEN(MP_TAC o MATCH_MP REALLIM_SUB) THEN
    MATCH_MP_TAC EQ_IMP THEN AP_THM_TAC THEN AP_THM_TAC THEN AP_TERM_TAC THEN
    REWRITE_TAC[FUN_EQ_THM] THEN GEN_TAC THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP REAL_ABEL_LIMIT_THEOREM o
    MATCH_MP REAL_SUMS_SUMMABLE) THEN
  FIRST_ASSUM(SUBST1_TAC o MATCH_MP REAL_INFSUM_UNIQUE) THEN
  REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!r. abs r < &1
        ==> ((\k. A k * r pow k) real_sums
             (real_infsum (from 1) (\k. (A k - inv(&k)) * r pow k) -
              log(&1 - r))) (from 1)`
  ASSUME_TAC THENL
   [X_GEN_TAC `r:real` THEN DISCH_TAC THEN
    MP_TAC(ISPECL
     [`\k. (A k - inv(&k)) * r pow k`;
      `real_infsum (from 1) (\k. (A k - inv(&k)) * r pow k)`;
      `\k:num. r pow k / &k`; `--log(&1 - r)`; `from 1`] REAL_SERIES_ADD) THEN
    ASM_SIMP_TAC[REAL_SUMS_INFSUM; MERTENS_LOG_SERIES; GSYM real_sub] THEN
    MATCH_MP_TAC EQ_IMP THEN AP_THM_TAC THEN AP_THM_TAC THEN AP_TERM_TAC THEN
    REWRITE_TAC[FUN_EQ_THM; real_div] THEN GEN_TAC THEN CONV_TAC REAL_RING;
    ALL_TAC] THEN
  CONJ_TAC THENL [ASM_MESON_TAC[REAL_SUMS_SUMMABLE]; ALL_TAC] THEN
  MATCH_MP_TAC REALLIM_TRANSFORM_EVENTUALLY THEN
  EXISTS_TAC `\r. real_infsum (from 1) (\k. (A k - inv(&k)) * r pow k)` THEN
  CONJ_TAC THENL
   [REWRITE_TAC[EVENTUALLY_WITHINREAL; IN_ELIM_THM] THEN EXISTS_TAC `&1` THEN
    REWRITE_TAC[REAL_LT_01] THEN X_GEN_TAC `r:real` THEN STRIP_TAC THEN
    SUBGOAL_THEN `abs r < &1` ASSUME_TAC THENL
     [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `r:real`) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(SUBST1_TAC o MATCH_MP REAL_INFSUM_UNIQUE) THEN REAL_ARITH_TAC;
    MATCH_MP_TAC REALLIM_WITHINREAL_SUBSET THEN EXISTS_TAC `{z | z <= &1}` THEN
    ASM_REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN REAL_ARITH_TAC]);;

(* ------------------------------------------------------------------------- *)
(* The Euler product at real points to the right of 1.                       *)
(*                                                                           *)
(* MERTENS_PRIME_RPOW: for a prime p and d > 0 the number 1 - p^(-(1 + d))   *)
(* lies strictly between 0 and 1, as p^(1 + d) > 1.                          *)
(*                                                                           *)
(* MERTENS_FINITE_PRIMES_LE: the primes p <= n are finitely many, for a      *)
(* natural number n: FINITE_PRIMES_LE_REAL of Sieve/primes.ml at the real    *)
(* number n.                                                                 *)
(*                                                                           *)
(* MERTENS_ZETA_REAL: the zeta function is real at the real numbers          *)
(* (REAL_RIEMANN_ZETA of Multivariate/zeta.ml), in the form of an equation:  *)
(* zeta(x) is the complex number of its real part.                           *)
(*                                                                           *)
(* MERTENS_EULER_LOG: for d > 0, zeta(1 + d) >= 1, and the sums of           *)
(* -log(1 - p^(-(1 + d))) over the primes p <= n tend to log zeta(1 + d) as  *)
(* n grows. By EULER_PRODUCT of 100/pnt.ml the products of 1 / (1 - p^(-s))  *)
(* over the primes p <= n tend to zeta(s) for Re s > 1. At s = 1 + d the     *)
(* factors are real numbers >= 1 (MERTENS_PRIME_RPOW), so the products are   *)
(* real and >= 1, and so is their limit. The logarithm is continuous at the  *)
(* limit, so the logarithms of the products tend to log zeta(1 + d); and the *)
(* logarithm of the product is the sum of the logarithms of the factors      *)
(* (LOG_PRODUCT), where log(1 / y) = -log y.                                 *)
(*                                                                           *)
(* MERTENS_ZETA_POLE_REAL: d zeta(1 + d) tends to 1 as d tends to 0 from     *)
(* above. It is RIEMANN_ZETA_POLE of Multivariate/zeta.ml,                   *)
(* (s - 1) zeta(s) -> 1 as s -> 1, along the real numbers s = 1 + d.         *)
(*                                                                           *)
(* MERTENS_ZETA_POLE_LOG: log zeta(1 + d) + log d tends to 0 as d tends to 0 *)
(* from above. For d > 0 it is log(d zeta(1 + d)), as zeta(1 + d) >= 1, and  *)
(* the logarithm is continuous at 1, where it is 0.                          *)
(* ------------------------------------------------------------------------- *)

let MERTENS_PRIME_RPOW = prove
 (`!p d. prime p /\ &0 < d
         ==> &0 < &1 - inv(&p rpow (&1 + d)) /\
             &1 - inv(&p rpow (&1 + d)) < &1`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `&1 < &p rpow (&1 + d)` ASSUME_TAC THENL
   [MATCH_MP_TAC RPOW_LT_1 THEN CONJ_TAC THENL
     [REWRITE_TAC[REAL_OF_NUM_LT] THEN
      FIRST_ASSUM(MP_TAC o MATCH_MP PRIME_GE_2) THEN ARITH_TAC;
      ASM_REAL_ARITH_TAC];
    ALL_TAC] THEN
  MP_TAC(SPEC `&p rpow (&1 + d)` REAL_INV_LT_1) THEN
  MP_TAC(SPEC `&p rpow (&1 + d)` REAL_LT_INV_EQ) THEN
  ASM_REAL_ARITH_TAC);;

let MERTENS_FINITE_PRIMES_LE = prove
 (`!n. FINITE {p | prime p /\ p <= n}`,
  REWRITE_TAC[GSYM REAL_OF_NUM_LE; FINITE_PRIMES_LE_REAL]);;

let MERTENS_ZETA_REAL = prove
 (`!x. Cx(Re(riemann_zeta(Cx x))) = riemann_zeta(Cx x)`,
  SIMP_TAC[GSYM REAL; REAL_RIEMANN_ZETA; REAL_CX]);;

let MERTENS_EULER_LOG = prove
 (`!d. &0 < d
       ==> &1 <= Re(riemann_zeta(Cx(&1 + d))) /\
           ((\n. sum {p | prime p /\ p <= n}
                     (\p. --log(&1 - inv(&p rpow (&1 + d))))) --->
            log(Re(riemann_zeta(Cx(&1 + d))))) sequentially`,
  GEN_TAC THEN DISCH_TAC THEN
  MP_TAC(SPEC `Cx(&1 + d)` EULER_PRODUCT) THEN REWRITE_TAC[RE_CX] THEN
  ANTS_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  GEN_REWRITE_TAC (LAND_CONV o RATOR_CONV o RAND_CONV)
   [GSYM MERTENS_ZETA_REAL] THEN
  SUBGOAL_THEN
   `(\n. cproduct {p | prime p /\ p <= n}
                  (\p. inv(Cx(&1) - inv(Cx(&p) cpow Cx(&1 + d))))) =
    Cx o (\n. product {p | prime p /\ p <= n}
                      (\p. inv(&1 - inv(&p rpow (&1 + d)))))`
  SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM; o_THM] THEN X_GEN_TAC `n:num` THEN
    SIMP_TAC[CX_PRODUCT; MERTENS_FINITE_PRIMES_LE] THEN
    MATCH_MP_TAC CPRODUCT_EQ THEN REWRITE_TAC[IN_ELIM_THM] THEN
    X_GEN_TAC `p:num` THEN STRIP_TAC THEN
    SUBGOAL_THEN `&0 < &p` ASSUME_TAC THENL
     [REWRITE_TAC[REAL_OF_NUM_LT] THEN
      FIRST_ASSUM(MP_TAC o MATCH_MP PRIME_GE_2) THEN ARITH_TAC;
      ASM_SIMP_TAC[CX_INV; CX_SUB; CX_RPOW]];
    ALL_TAC] THEN
  REWRITE_TAC[GSYM REALLIM_COMPLEX] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `!n. &1 <= product {p | prime p /\ p <= n}
                      (\p. inv(&1 - inv(&p rpow (&1 + d))))`
  ASSUME_TAC THENL
   [GEN_TAC THEN MATCH_MP_TAC REAL_LE_TRANS THEN
    EXISTS_TAC `product {p | prime p /\ p <= n} (\p. &1)` THEN CONJ_TAC THENL
     [REWRITE_TAC[PRODUCT_ONE; REAL_LE_REFL]; ALL_TAC] THEN
    MATCH_MP_TAC PRODUCT_LE THEN
    REWRITE_TAC[MERTENS_FINITE_PRIMES_LE; IN_ELIM_THM; REAL_POS] THEN
    X_GEN_TAC `p:num` THEN STRIP_TAC THEN
    MP_TAC(SPECL [`p:num`; `d:real`] MERTENS_PRIME_RPOW) THEN
    ASM_REWRITE_TAC[] THEN
    STRIP_TAC THEN MATCH_MP_TAC REAL_INV_1_LE THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `&1 <= Re(riemann_zeta(Cx(&1 + d)))` ASSUME_TAC THENL
   [MATCH_MP_TAC(ISPEC `sequentially` REALLIM_LBOUND) THEN
    EXISTS_TAC `\n. product {p | prime p /\ p <= n}
                            (\p. inv(&1 - inv(&p rpow (&1 + d))))` THEN
    ASM_REWRITE_TAC[TRIVIAL_LIMIT_SEQUENTIALLY; EVENTUALLY_TRUE];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL
   [`log`; `sequentially`;
    `\n. product {p | prime p /\ p <= n}
                 (\p. inv(&1 - inv(&p rpow (&1 + d))))`;
    `Re(riemann_zeta(Cx(&1 + d)))`] REALLIM_REAL_CONTINUOUS_FUNCTION) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [MATCH_MP_TAC REAL_CONTINUOUS_AT_LOG THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  MATCH_MP_TAC EQ_IMP THEN AP_THM_TAC THEN AP_THM_TAC THEN AP_TERM_TAC THEN
  REWRITE_TAC[FUN_EQ_THM] THEN X_GEN_TAC `n:num` THEN
  W(MP_TAC o PART_MATCH (lhand o rand) LOG_PRODUCT o lhand o snd) THEN
  REWRITE_TAC[MERTENS_FINITE_PRIMES_LE; IN_ELIM_THM] THEN ANTS_TAC THENL
   [X_GEN_TAC `p:num` THEN STRIP_TAC THEN
    MP_TAC(SPECL [`p:num`; `d:real`] MERTENS_PRIME_RPOW) THEN
    ASM_SIMP_TAC[REAL_LT_INV_EQ];
    DISCH_THEN SUBST1_TAC] THEN
  MATCH_MP_TAC SUM_EQ THEN REWRITE_TAC[IN_ELIM_THM] THEN
  X_GEN_TAC `p:num` THEN STRIP_TAC THEN MATCH_MP_TAC LOG_INV THEN
  MP_TAC(SPECL [`p:num`; `d:real`] MERTENS_PRIME_RPOW) THEN ASM_SIMP_TAC[]);;

let MERTENS_ZETA_POLE_REAL = prove
 (`((\d. d * Re(riemann_zeta(Cx(&1 + d)))) ---> &1)
   (atreal (&0) within {d | &0 < d})`,
  REWRITE_TAC[REALLIM_WITHINREAL; IN_ELIM_THM; REAL_SUB_RZERO] THEN
  X_GEN_TAC `e:real` THEN DISCH_TAC THEN
  MP_TAC RIEMANN_ZETA_POLE THEN REWRITE_TAC[LIM_AT] THEN
  DISCH_THEN(MP_TAC o SPEC `e:real`) THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `k:real` THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[] THEN X_GEN_TAC `d:real` THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `Cx(&1 + d)`) THEN
  REWRITE_TAC[dist; GSYM CX_SUB; COMPLEX_NORM_CX;
              REAL_ARITH `(&1 + d) - &1 = d`] THEN
  ASM_REWRITE_TAC[] THEN
  GEN_REWRITE_TAC (LAND_CONV o ONCE_DEPTH_CONV) [GSYM MERTENS_ZETA_REAL] THEN
  REWRITE_TAC[GSYM CX_MUL; GSYM CX_SUB; COMPLEX_NORM_CX]);;

let MERTENS_ZETA_POLE_LOG = prove
 (`((\d. log(Re(riemann_zeta(Cx(&1 + d)))) + log d) ---> &0)
   (atreal (&0) within {d | &0 < d})`,
  MATCH_MP_TAC REALLIM_TRANSFORM_EVENTUALLY THEN
  EXISTS_TAC `\d. log(d * Re(riemann_zeta(Cx(&1 + d))))` THEN CONJ_TAC THENL
   [REWRITE_TAC[EVENTUALLY_WITHINREAL; IN_ELIM_THM] THEN EXISTS_TAC `&1` THEN
    REWRITE_TAC[REAL_LT_01] THEN X_GEN_TAC `d:real` THEN STRIP_TAC THEN
    MP_TAC(SPEC `d:real` MERTENS_EULER_LOG) THEN ASM_REWRITE_TAC[] THEN
    STRIP_TAC THEN
    ASM_SIMP_TAC[LOG_MUL; REAL_ARITH `&1 <= x ==> &0 < x`] THEN
    REAL_ARITH_TAC;
    GEN_REWRITE_TAC (RATOR_CONV o RAND_CONV) [GSYM LOG_1] THEN
    MATCH_MP_TAC(REWRITE_RULE[]
     (ISPEC `log` REALLIM_REAL_CONTINUOUS_FUNCTION)) THEN
    REWRITE_TAC[MERTENS_ZETA_POLE_REAL] THEN
    MATCH_MP_TAC REAL_CONTINUOUS_AT_LOG THEN REAL_ARITH_TAC]);;

(* ------------------------------------------------------------------------- *)
(* The blocks of primes. Write U(x) for the sum of -log(1 - 1/p) over the    *)
(* primes p <= x, and for d > 0 write W(x) for the sum of                    *)
(* -log(1 - 1/p) p^(-d) over the same primes.                                *)
(*                                                                           *)
(* MERTENS_PRIME_LOG_POS: -log(1 - 1/p) >= 0 for a prime p; it is at least   *)
(* 1/p by LOG_ONE_MINUS_BOUNDS of Sieve/primes.ml, as 1/p <= 1/2.            *)
(*                                                                           *)
(* MERTENS_PRIME_SUM_TELESCOPE: for any function g on the primes, with S(x)  *)
(* the sum of g over the primes p <= x, the sum of the S(e^k) - S(e^(k - 1)) *)
(* over the k from 1 to n is S(e^n). The sum telescopes, and                 *)
(* S(e^0) = S(1) = 0, as no prime is <= 1.                                   *)
(*                                                                           *)
(* MERTENS_EXP_RPOW: (e^t)^(-d) = e^(-(d t)), by the definition of rpow.     *)
(*                                                                           *)
(* MERTENS_PRIME_BLOCK: for d > 0 and 0 < x <= y,                            *)
(*   y^(-d) (U(y) - U(x)) <= W(y) - W(x) <= x^(-d) (U(y) - U(x)).            *)
(* The differences are the sums over the primes p with x < p <= y of         *)
(* -log(1 - 1/p) and of -log(1 - 1/p) p^(-d) (SUM_PRIMES_INTERVAL of         *)
(* Sieve/primes.ml); for such p, y^(-d) <= p^(-d) <= x^(-d), and             *)
(* -log(1 - 1/p) >= 0.                                                       *)
(*                                                                           *)
(* MERTENS_BLOCKS: for d > 0 and every n, with r = e^(-d) and                *)
(* A(k) = U(e^k) - U(e^(k - 1)), the sum of -log(1 - 1/p) over the primes p  *)
(* with e^(k - 1) < p <= e^k,                                                *)
(*   the sum of the A(k) r^k over k <= n  <=  W(e^n)                         *)
(*   W(e^n)  <=  e^d times the sum of the A(k) r^k over k <= n.              *)
(* By MERTENS_PRIME_SUM_TELESCOPE, W(e^n) is the sum of the                  *)
(* W(e^k) - W(e^(k - 1)) over the k from 1 to n, and by MERTENS_PRIME_BLOCK  *)
(* with x = e^(k - 1) and y = e^k each of these lies between r^k A(k) and    *)
(* r^(k - 1) A(k) = e^d r^k A(k). (For n = 0 all the sums are empty.)        *)
(* ------------------------------------------------------------------------- *)

let MERTENS_PRIME_LOG_POS = prove
 (`!p. prime p ==> &0 <= --log(&1 - inv(&p))`,
  REPEAT STRIP_TAC THEN MP_TAC(SPEC `inv(&p)` LOG_ONE_MINUS_BOUNDS) THEN
  SUBGOAL_THEN `&0 <= inv(&p) /\ inv(&p) <= inv(&2)` STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[REAL_LE_INV_EQ; REAL_POS] THEN MATCH_MP_TAC REAL_LE_INV2 THEN
    REWRITE_TAC[REAL_OF_NUM_LE; REAL_OF_NUM_LT; ARITH] THEN
    ASM_SIMP_TAC[PRIME_GE_2];
    ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC]);;

let MERTENS_PRIME_SUM_TELESCOPE = prove
 (`!g n. sum (1..n) (\k. sum {p | prime p /\ &p <= exp(&k)} g -
                         sum {p | prime p /\ &p <= exp(&k - &1)} g) =
         sum {p | prime p /\ &p <= exp(&n)} g`,
  GEN_TAC THEN INDUCT_TAC THENL
   [REWRITE_TAC[SUM_CLAUSES_NUMSEG; ARITH; REAL_EXP_0] THEN
    CONV_TAC SYM_CONV THEN
    SUBGOAL_THEN `{p | prime p /\ &p <= &1} = {}`
     (fun th -> REWRITE_TAC[th; SUM_CLAUSES]) THEN
    REWRITE_TAC[EXTENSION; IN_ELIM_THM; NOT_IN_EMPTY; REAL_OF_NUM_LE] THEN
    X_GEN_TAC `p:num` THEN
    DISCH_THEN(CONJUNCTS_THEN2 (MP_TAC o MATCH_MP PRIME_GE_2) MP_TAC) THEN
    ARITH_TAC;
    ASM_REWRITE_TAC[SUM_CLAUSES_NUMSEG; ARITH_RULE `1 <= SUC n`] THEN
    REWRITE_TAC[GSYM REAL_OF_NUM_SUC; REAL_ARITH `(n + &1) - &1 = n`] THEN
    REAL_ARITH_TAC]);;

let MERTENS_EXP_RPOW = prove
 (`!t d. exp t rpow (--d) = exp(--(d * t))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[rpow; REAL_EXP_POS_LT; LOG_EXP] THEN
  AP_TERM_TAC THEN REAL_ARITH_TAC);;

let MERTENS_PRIME_BLOCK = prove
 (`!d x y. &0 < d /\ &0 < x /\ x <= y
           ==> y rpow (--d) *
               (sum {p | prime p /\ &p <= y} (\p. --log(&1 - inv(&p))) -
                sum {p | prime p /\ &p <= x} (\p. --log(&1 - inv(&p))))
               <= sum {p | prime p /\ &p <= y}
                      (\p. --log(&1 - inv(&p)) * &p rpow (--d)) -
                  sum {p | prime p /\ &p <= x}
                      (\p. --log(&1 - inv(&p)) * &p rpow (--d)) /\
               sum {p | prime p /\ &p <= y}
                   (\p. --log(&1 - inv(&p)) * &p rpow (--d)) -
               sum {p | prime p /\ &p <= x}
                   (\p. --log(&1 - inv(&p)) * &p rpow (--d))
               <= x rpow (--d) *
                  (sum {p | prime p /\ &p <= y} (\p. --log(&1 - inv(&p))) -
                   sum {p | prime p /\ &p <= x} (\p. --log(&1 - inv(&p))))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ASM_SIMP_TAC[GSYM SUM_PRIMES_INTERVAL; GSYM SUM_LMUL] THEN
  CONJ_TAC THEN MATCH_MP_TAC SUM_LE THEN
  REWRITE_TAC[FINITE_NUM_INTERVAL; IN_ELIM_THM] THEN
  X_GEN_TAC `n:num` THEN STRIP_TAC THEN
  COND_CASES_TAC THEN REWRITE_TAC[REAL_MUL_RZERO; REAL_LE_REFL] THEN
  FIRST [MATCH_MP_TAC(REAL_ARITH `a * u <= a * v ==> u * a <= a * v`);
         MATCH_MP_TAC(REAL_ARITH `a * u <= a * v ==> a * u <= v * a`)] THEN
  MATCH_MP_TAC REAL_LE_LMUL THEN ASM_SIMP_TAC[MERTENS_PRIME_LOG_POS] THEN
  REWRITE_TAC[RPOW_NEG] THEN MATCH_MP_TAC REAL_LE_INV2 THEN
  (CONJ_TAC THENL
    [MATCH_MP_TAC RPOW_POS_LT THEN ASM_REAL_ARITH_TAC;
     MATCH_MP_TAC RPOW_LE2 THEN ASM_REAL_ARITH_TAC]));;

let MERTENS_BLOCKS = prove
 (`!d n. &0 < d
         ==> sum (1..n)
                 (\k. (sum {p | prime p /\ &p <= exp(&k)}
                           (\p. --log(&1 - inv(&p))) -
                       sum {p | prime p /\ &p <= exp(&k - &1)}
                           (\p. --log(&1 - inv(&p)))) * exp(--d) pow k)
             <= sum {p | prime p /\ &p <= exp(&n)}
                    (\p. --log(&1 - inv(&p)) * &p rpow (--d)) /\
             sum {p | prime p /\ &p <= exp(&n)}
                 (\p. --log(&1 - inv(&p)) * &p rpow (--d))
             <= exp d *
                sum (1..n)
                    (\k. (sum {p | prime p /\ &p <= exp(&k)}
                              (\p. --log(&1 - inv(&p))) -
                          sum {p | prime p /\ &p <= exp(&k - &1)}
                              (\p. --log(&1 - inv(&p)))) * exp(--d) pow k)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  GEN_REWRITE_TAC (BINOP_CONV o ONCE_DEPTH_CONV)
   [GSYM(ISPEC `\p. --log(&1 - inv(&p)) * &p rpow (--d)`
      MERTENS_PRIME_SUM_TELESCOPE)] THEN
  REWRITE_TAC[GSYM SUM_LMUL] THEN CONJ_TAC THEN
  (MATCH_MP_TAC SUM_LE_NUMSEG THEN X_GEN_TAC `k:num` THEN STRIP_TAC THEN
   REWRITE_TAC[] THEN
   MP_TAC(SPECL [`d:real`; `exp(&k - &1)`; `exp(&k)`] MERTENS_PRIME_BLOCK) THEN
   ASM_REWRITE_TAC[REAL_EXP_POS_LT; REAL_EXP_MONO_LE; MERTENS_EXP_RPOW] THEN
   (ANTS_TAC THENL [REAL_ARITH_TAC; ALL_TAC]) THEN
   REWRITE_TAC[GSYM REAL_EXP_N] THEN
   SUBGOAL_THEN
    `exp(--(d * (&k - &1))) = exp d * exp(&k * --d) /\
     exp(--(d * &k)) = exp(&k * --d)`
    (CONJUNCTS_THEN SUBST1_TAC)
   THENL
    [REWRITE_TAC[GSYM REAL_EXP_ADD] THEN CONJ_TAC THEN AP_TERM_TAC THEN
     REAL_ARITH_TAC;
     REAL_ARITH_TAC]));;

(* ------------------------------------------------------------------------- *)
(* The two weights compared. For d > 0 write V(x) for the sum of             *)
(* -log(1 - p^(-(1 + d))) over the primes p <= x, the logarithm of a partial *)
(* Euler product; W(x) is as above.                                          *)
(*                                                                           *)
(* MERTENS_LOG_TERM: for 0 < q <= 1/2 and 0 < u <= 1,                        *)
(*   abs((-log(1 - q)) u - (-log(1 - q u))) <= 2 q^2 (1 - u).                *)
(* Let f(v) = (-log(1 - q)) v + log(1 - q v) for u <= v <= 1, where          *)
(* 1 - q v > 0. Then f(1) = 0 and f'(v) = -log(1 - q) - q / (1 - q v), so by *)
(* the mean value theorem (REAL_MVT_VERY_SIMPLE) the number on the left,     *)
(* f(u), is -f'(v) (1 - u) for some v between u and 1. Both -log(1 - q) and  *)
(* q / (1 - q v) lie between q and q + 2 q^2: the first by                   *)
(* LOG_ONE_MINUS_BOUNDS, the second as 0 <= q v <= q <= 1/2. So              *)
(* abs(f'(v)) <= 2 q^2.                                                      *)
(*                                                                           *)
(* MERTENS_LOG_SQUARE_SUMMABLE: the series of the log(n) / n^2 converges. It *)
(* is DSERIES_ABS_SUMMABLE of Sieve/dseries.ml (a Dirichlet series whose     *)
(* coefficients are at most B (1 + log n)^k in modulus converges for         *)
(* Re s > 1) for the coefficients log n at s = 2.                            *)
(*                                                                           *)
(* MERTENS_PRIME_LOG_SQUARE_BOUND: the sums of log(p) / p^2 over the primes  *)
(* p <= x are bounded, by the sum of that series: the terms of the series    *)
(* are not negative, and the primes p <= x are finitely many numbers n >= 1  *)
(* (REAL_PARTIAL_SUMS_LE_INFSUM_GEN).                                        *)
(*                                                                           *)
(* MERTENS_WEIGHT_TERM: for a prime p and d > 0,                             *)
(*   abs((-log(1 - 1/p)) p^(-d) - (-log(1 - p^(-(1 + d)))))                  *)
(*     <= d * 2 log(p) / p^2.                                                *)
(* This is MERTENS_LOG_TERM with q = 1/p <= 1/2 and u = p^(-d), which lies   *)
(* in (0,1]; then q u = p^(-(1 + d)), and                                    *)
(* 1 - u = 1 - exp(-d log p) <= d log p.                                     *)
(*                                                                           *)
(* MERTENS_WEIGHT_COMPARISON: there is a B with abs(W(x) - V(x)) <= B d for  *)
(* all x and all d > 0. The difference is a sum over the primes p <= x of    *)
(* terms that are at most d * 2 log(p) / p^2 in absolute value               *)
(* (MERTENS_WEIGHT_TERM); B is twice the bound of                            *)
(* MERTENS_PRIME_LOG_SQUARE_BOUND.                                           *)
(* ------------------------------------------------------------------------- *)

let MERTENS_LOG_TERM = prove
 (`!q u. &0 < q /\ q <= &1 / &2 /\ &0 < u /\ u <= &1
         ==> abs(--log(&1 - q) * u - --log(&1 - q * u))
             <= &2 * q pow 2 * (&1 - u)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`\v. --log(&1 - q) * v + log(&1 - q * v)`;
    `\v. --log(&1 - q) - q / (&1 - q * v)`; `u:real`; `&1`]
   REAL_MVT_VERY_SIMPLE) THEN
  ASM_REWRITE_TAC[IN_REAL_INTERVAL] THEN ANTS_TAC THENL
   [X_GEN_TAC `v:real` THEN STRIP_TAC THEN
    MATCH_MP_TAC HAS_REAL_DERIVATIVE_ATREAL_WITHIN THEN
    SUBGOAL_THEN `&0 < &1 - q * v` ASSUME_TAC THENL
     [MATCH_MP_TAC(REAL_ARITH
       `q * v <= &1 / &2 * &1 ==> &0 < &1 - q * v`) THEN
      MATCH_MP_TAC REAL_LE_MUL2 THEN ASM_REAL_ARITH_TAC;
      ALL_TAC] THEN
    REAL_DIFF_TAC THEN ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC `&0 < &1 - q * v` THEN CONV_TAC REAL_FIELD;
    ALL_TAC] THEN
  REWRITE_TAC[REAL_MUL_RID; REAL_ARITH `--l * &1 + l = &0`] THEN
  DISCH_THEN(X_CHOOSE_THEN `v:real` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN
   `--log(&1 - q) * u - --log(&1 - q * u) =
    --((--log(&1 - q) - q / (&1 - q * v)) * (&1 - u))`
  SUBST1_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  REWRITE_TAC[REAL_ABS_NEG; REAL_ABS_MUL; REAL_MUL_ASSOC] THEN
  MATCH_MP_TAC REAL_LE_MUL2 THEN
  REWRITE_TAC[REAL_ABS_POS] THEN
  CONJ_TAC THENL [ALL_TAC; ASM_REAL_ARITH_TAC] THEN
  MP_TAC(SPEC `q:real` LOG_ONE_MINUS_BOUNDS) THEN
  ANTS_TAC THENL [ASM_REAL_ARITH_TAC; STRIP_TAC] THEN
  SUBGOAL_THEN
   `q <= q / (&1 - q * v) /\ q / (&1 - q * v) <= q + &2 * q pow 2`
  MP_TAC THENL [ALL_TAC; ASM_REAL_ARITH_TAC] THEN
  SUBGOAL_THEN `&0 <= q * v /\ q * v <= q /\ &0 < &1 - q * v`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC REAL_LE_MUL THEN ASM_REAL_ARITH_TAC;
      GEN_REWRITE_TAC RAND_CONV [GSYM REAL_MUL_RID] THEN
      MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REAL_ARITH_TAC;
      MATCH_MP_TAC(REAL_ARITH
       `q * v <= &1 / &2 * &1 ==> &0 < &1 - q * v`) THEN
      MATCH_MP_TAC REAL_LE_MUL2 THEN ASM_REAL_ARITH_TAC];
    ALL_TAC] THEN
  ASM_SIMP_TAC[REAL_LE_RDIV_EQ; REAL_LE_LDIV_EQ] THEN CONJ_TAC THENL
   [MATCH_MP_TAC(REAL_ARITH
     `&0 <= q * (q * v) ==> q * (&1 - q * v) <= q`) THEN
    MATCH_MP_TAC REAL_LE_MUL THEN ASM_REAL_ARITH_TAC;
    MATCH_MP_TAC(REAL_ARITH
     `q * (q * v) <= q * q /\ &2 * q pow 2 * (q * v) <= q pow 2 /\
      q pow 2 = q * q
      ==> q <= (q + &2 * q pow 2) * (&1 - q * v)`) THEN
    REWRITE_TAC[REAL_POW_2] THEN REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REAL_ARITH_TAC;
      ONCE_REWRITE_TAC[REAL_ARITH
       `&2 * (q * q) * x = (q * q) * (&2 * x)`] THEN
      GEN_REWRITE_TAC RAND_CONV [GSYM REAL_MUL_RID] THEN
      MATCH_MP_TAC REAL_LE_LMUL THEN
      CONJ_TAC THENL [MATCH_MP_TAC REAL_LE_MUL THEN ASM_REAL_ARITH_TAC;
                      ASM_REAL_ARITH_TAC]]]);;

let MERTENS_LOG_SQUARE_SUMMABLE = prove
 (`real_summable (from 1) (\n. log(&n) / &n pow 2)`,
  REWRITE_TAC[REAL_SUMMABLE_COMPLEX; o_DEF] THEN
  MP_TAC(ISPECL [`\n. Cx(log(&n))`; `&1`; `1`; `Cx(&2)`]
    DSERIES_ABS_SUMMABLE) THEN
  REWRITE_TAC[RE_CX; COMPLEX_NORM_CX; REAL_POW_1; REAL_MUL_LID] THEN
  ANTS_TAC THENL
   [CONJ_TAC THENL [ALL_TAC; REAL_ARITH_TAC] THEN X_GEN_TAC `n:num` THEN
    DISCH_TAC THEN MP_TAC(SPEC `&n` LOG_POS) THEN
    ASM_REWRITE_TAC[REAL_OF_NUM_LE] THEN REAL_ARITH_TAC;
    MATCH_MP_TAC(REWRITE_RULE[IMP_CONJ] SUMMABLE_EQ) THEN
    REWRITE_TAC[IN_FROM] THEN X_GEN_TAC `n:num` THEN DISCH_TAC THEN
    ASM_SIMP_TAC[CPOW_N; CX_INJ; REAL_OF_NUM_EQ; CX_DIV; CX_POW;
                 ARITH_RULE `1 <= n ==> ~(n = 0)`]]);;

let MERTENS_PRIME_LOG_SQUARE_BOUND = prove
 (`?B. !x. sum {p | prime p /\ &p <= x} (\p. log(&p) / &p pow 2) <= B`,
  EXISTS_TAC `real_infsum (from 1) (\n. log(&n) / &n pow 2)` THEN
  GEN_TAC THEN MATCH_MP_TAC REAL_PARTIAL_SUMS_LE_INFSUM_GEN THEN
  REWRITE_TAC[FINITE_PRIMES_LE_REAL; MERTENS_LOG_SQUARE_SUMMABLE] THEN
  REWRITE_TAC[SUBSET; IN_FROM; IN_ELIM_THM] THEN CONJ_TAC THENL
   [X_GEN_TAC `p:num` THEN
    DISCH_THEN(MP_TAC o MATCH_MP PRIME_GE_2 o CONJUNCT1) THEN ARITH_TAC;
    X_GEN_TAC `n:num` THEN DISCH_TAC THEN MATCH_MP_TAC REAL_LE_DIV THEN
    REWRITE_TAC[REAL_LE_POW_2] THEN MATCH_MP_TAC LOG_POS THEN
    ASM_REWRITE_TAC[REAL_OF_NUM_LE]]);;

let MERTENS_WEIGHT_TERM = prove
 (`!p d. prime p /\ &0 < d
         ==> abs(--log(&1 - inv(&p)) * &p rpow (--d) -
                 --log(&1 - inv(&p rpow (&1 + d))))
             <= d * &2 * log(&p) / &p pow 2`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `&2 <= &p` ASSUME_TAC THENL
   [ASM_SIMP_TAC[REAL_OF_NUM_LE; PRIME_GE_2]; ALL_TAC] THEN
  SUBGOAL_THEN `&0 < &p /\ &1 <= &p` STRIP_ASSUME_TAC THENL
   [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `&1 <= &p rpow d` ASSUME_TAC THENL
   [MATCH_MP_TAC RPOW_LE_1 THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `inv(&p rpow (&1 + d)) = inv(&p) * &p rpow (--d)`
  SUBST1_TAC THENL
   [ASM_SIMP_TAC[RPOW_ADD; RPOW_POW; REAL_POW_1; REAL_INV_MUL; RPOW_NEG];
    ALL_TAC] THEN
  MP_TAC(SPECL [`inv(&p)`; `&p rpow (--d)`] MERTENS_LOG_TERM) THEN
  SUBGOAL_THEN
   `&0 < &p rpow (--d) /\ &p rpow (--d) <= &1 /\
    &1 - &p rpow (--d) <= d * log(&p)`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[RPOW_POS_LT] THEN CONJ_TAC THENL
     [REWRITE_TAC[RPOW_NEG] THEN MATCH_MP_TAC REAL_INV_LE_1 THEN
      ASM_REWRITE_TAC[];
      ASM_REWRITE_TAC[rpow] THEN
      MP_TAC(SPEC `--d * log(&p)` REAL_EXP_LE_X) THEN REAL_ARITH_TAC];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[REAL_LT_INV_EQ] THEN ANTS_TAC THENL
   [MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `inv(&2)` THEN
    CONJ_TAC THENL [ALL_TAC; CONV_TAC REAL_RAT_REDUCE_CONV] THEN
    MATCH_MP_TAC REAL_LE_INV2 THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  MATCH_MP_TAC(REAL_ARITH `b <= c ==> a <= b ==> a <= c`) THEN
  REWRITE_TAC[REAL_POW_INV; real_div] THEN
  MATCH_MP_TAC(REAL_ARITH
   `(&2 * i) * x <= (&2 * i) * (d * l) ==> &2 * i * x <= d * &2 * l * i`) THEN
  MATCH_MP_TAC REAL_LE_LMUL THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC REAL_LE_MUL THEN
  REWRITE_TAC[REAL_POS; REAL_LE_INV_EQ; REAL_LE_POW_2]);;

let MERTENS_WEIGHT_COMPARISON = prove
 (`?B. !d x. &0 < d
             ==> abs(sum {p | prime p /\ &p <= x}
                         (\p. --log(&1 - inv(&p)) * &p rpow (--d)) -
                     sum {p | prime p /\ &p <= x}
                         (\p. --log(&1 - inv(&p rpow (&1 + d)))))
                 <= B * d`,
  X_CHOOSE_TAC `B:real` MERTENS_PRIME_LOG_SQUARE_BOUND THEN
  EXISTS_TAC `&2 * B` THEN REPEAT STRIP_TAC THEN
  SIMP_TAC[GSYM SUM_SUB; FINITE_PRIMES_LE_REAL] THEN
  MATCH_MP_TAC REAL_LE_TRANS THEN
  EXISTS_TAC `sum {p | prime p /\ &p <= x}
                  (\p. d * &2 * log(&p) / &p pow 2)` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC SUM_ABS_LE THEN
    REWRITE_TAC[FINITE_PRIMES_LE_REAL; IN_ELIM_THM] THEN
    REPEAT STRIP_TAC THEN MATCH_MP_TAC MERTENS_WEIGHT_TERM THEN
    ASM_REWRITE_TAC[];
    REWRITE_TAC[SUM_LMUL] THEN
    ONCE_REWRITE_TAC[REAL_ARITH `(&2 * B) * d = d * &2 * B`] THEN
    MATCH_MP_TAC REAL_LE_LMUL THEN
    CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REWRITE_TAC[REAL_POS]]);;

(* ------------------------------------------------------------------------- *)
(* The squeeze. As above, U(x) is the sum of -log(1 - 1/p) over the primes   *)
(* p <= x, A(k) = U(e^k) - U(e^(k - 1)), and for d > 0, W(x) and V(x) are    *)
(* the sums of -log(1 - 1/p) p^(-d) and of -log(1 - p^(-(1 + d))) over the   *)
(* primes p <= x.                                                            *)
(*                                                                           *)
(* MERTENS_BLOCK_POS: A(k) >= 0. It is the sum of -log(1 - 1/p) over the     *)
(* primes p with e^(k - 1) < p <= e^k (SUM_PRIMES_INTERVAL), and the terms   *)
(* are not negative (MERTENS_PRIME_LOG_POS).                                 *)
(*                                                                           *)
(* MERTENS_EULER_TERM_POS: -log(1 - p^(-(1 + d))) >= 0 for a prime p and     *)
(* d > 0, as 0 < 1 - p^(-(1 + d)) <= 1 (MERTENS_PRIME_RPOW).                 *)
(*                                                                           *)
(* MERTENS_EULER_SUM_LE_LIMIT: V(x) <= log zeta(1 + d) for every real x and  *)
(* d > 0. Take a natural number N >= x. For n >= N the sum of                *)
(* MERTENS_EULER_LOG over the primes p <= n consists of the terms of V(x)    *)
(* and of further terms that are not negative; so V(x) is at most each of    *)
(* these sums, and at most their limit.                                      *)
(*                                                                           *)
(* MERTENS_BLOCK_SERIES_BOUNDS: there is a B such that for every d > 0, if   *)
(* the series of the A(k) e^(-d k), k >= 1, has the sum l, then              *)
(*   l <= log zeta(1 + d) + B d   and   log zeta(1 + d) <= e^d l + B d.      *)
(* B is the constant of MERTENS_WEIGHT_COMPARISON. Let s(n) be the partial   *)
(* sums of the series. First, for every n,                                   *)
(*   s(n) <= W(e^n) <= V(e^n) + B d <= log zeta(1 + d) + B d                 *)
(* (MERTENS_BLOCKS, MERTENS_WEIGHT_COMPARISON, MERTENS_EULER_SUM_LE_LIMIT),  *)
(* and l is the limit of the s(n). Second, for every natural number N,       *)
(*   V(N) <= W(N) + B d <= W(e^N) + B d <= e^d s(N) + B d <= e^d l + B d:    *)
(* the second step as N <= e^N and the terms of W are not negative, the      *)
(* third by MERTENS_BLOCKS, the last as the terms of the series are not      *)
(* negative, so that s(N) <= l; and log zeta(1 + d) is the limit of the V(N) *)
(* (MERTENS_EULER_LOG). Of the sequence A the proof uses MERTENS_BLOCK_POS   *)
(* and MERTENS_BLOCKS only: it gives the sequence the name A and keeps these *)
(* two facts.                                                                *)
(*                                                                           *)
(* MERTENS_LOG_ONE_MINUS_EXP: for 0 < d <= 1/2,                              *)
(*   log d - 2 d <= log(1 - e^(-d)) <= log d.                                *)
(* First, d (1 - d) <= 1 - e^(-d) <= d: the upper bound is 1 - d <= e^(-d),  *)
(* and the lower one follows from e^(-d) <= 1 / (1 + d) <= 1 - d + d^2. The  *)
(* logarithm is increasing, and log(d (1 - d)) = log d + log(1 - d), where   *)
(* log(1 - d) >= -(d + 2 d^2) >= -2 d (LOG_ONE_MINUS_BOUNDS).                *)
(*                                                                           *)
(* MERTENS_CONSTANT_EULER: if U(e^n) - log n tends to K as n grows, then K   *)
(* is Euler's constant gamma. The sum of A(1), ..., A(n) is U(e^n)           *)
(* (MERTENS_PRIME_SUM_TELESCOPE). So by MERTENS_ABEL_HARMONIC the series of  *)
(* the A(k) r^k converges for abs r < 1, to a sum F(r), and                  *)
(* F(r) + log(1 - r) tends to K - gamma as r tends to 1 from below; then it  *)
(* does so along r = e^(-d) with d = 1/(N + 1) for N = 0, 1, 2, ...          *)
(* (REALLIM_COMPOSE_WITHIN). A sequence has one limit only (REALLIM_UNIQUE), *)
(* so it is enough to show that this sequence tends to 0. Let N >= 1, so     *)
(* that 0 < d <= 1/2, and write r = e^(-d), l = F(r) and                     *)
(* Z = log zeta(1 + d). By MERTENS_BLOCK_SERIES_BOUNDS, l <= Z + B d and     *)
(* Z <= e^d l + B d, so that r (Z - B d) <= l; and                           *)
(* log d - 2 d <= log(1 - r) <= log d (MERTENS_LOG_ONE_MINUS_EXP). Hence     *)
(*   l + log(1 - r) <= (Z + log d) + B d,                                    *)
(*   l + log(1 - r) >= r (Z + log d) - r B d + (1 - r) log d - 2 d           *)
(*                  >= -abs(Z + log d) - abs(B) d + d log d - 2 d,           *)
(* as 0 < r < 1, log d <= 0 and 1 - r <= d. So                               *)
(*   abs(l + log(1 - r)) <= abs(Z + log d) + (abs B + 2) d - d log d,        *)
(* and the three terms on the right tend to 0 along d = 1/(N + 1): the first *)
(* by MERTENS_ZETA_POLE_LOG, and the last is log(N + 1) / (N + 1)            *)
(* (REALLIM_LOG_OVER_N).                                                     *)
(* ------------------------------------------------------------------------- *)

let MERTENS_BLOCK_POS = prove
 (`!k. &0 <= sum {p | prime p /\ &p <= exp(&k)} (\p. --log(&1 - inv(&p))) -
             sum {p | prime p /\ &p <= exp(&k - &1)}
                 (\p. --log(&1 - inv(&p)))`,
  GEN_TAC THEN
  SIMP_TAC[GSYM SUM_PRIMES_INTERVAL; REAL_EXP_MONO_LE;
           REAL_ARITH `k - &1 <= k`] THEN
  MATCH_MP_TAC SUM_POS_LE THEN REWRITE_TAC[FINITE_NUM_INTERVAL] THEN
  GEN_TAC THEN DISCH_TAC THEN REWRITE_TAC[] THEN COND_CASES_TAC THEN
  ASM_SIMP_TAC[MERTENS_PRIME_LOG_POS; REAL_LE_REFL]);;

let MERTENS_EULER_TERM_POS = prove
 (`!p d. prime p /\ &0 < d ==> &0 <= --log(&1 - inv(&p rpow (&1 + d)))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`p:num`; `d:real`] MERTENS_PRIME_RPOW) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(SPECL [`&1 - inv(&p rpow (&1 + d))`; `&1`] LOG_MONO_LE_IMP) THEN
  ASM_SIMP_TAC[REAL_LT_IMP_LE; LOG_1] THEN REAL_ARITH_TAC);;

let MERTENS_EULER_SUM_LE_LIMIT = prove
 (`!d x. &0 < d
         ==> sum {p | prime p /\ &p <= x}
                 (\p. --log(&1 - inv(&p rpow (&1 + d))))
             <= log(Re(riemann_zeta(Cx(&1 + d))))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPEC `x:real` REAL_ARCH_SIMPLE) THEN
  DISCH_THEN(X_CHOOSE_TAC `N:num`) THEN
  MATCH_MP_TAC(ISPEC `sequentially` REALLIM_LBOUND) THEN
  EXISTS_TAC
   `\n. sum {p | prime p /\ p <= n}
            (\p. --log(&1 - inv(&p rpow (&1 + d))))` THEN
  ASM_SIMP_TAC[MERTENS_EULER_LOG; TRIVIAL_LIMIT_SEQUENTIALLY] THEN
  REWRITE_TAC[EVENTUALLY_SEQUENTIALLY] THEN EXISTS_TAC `N:num` THEN
  X_GEN_TAC `n:num` THEN DISCH_TAC THEN
  MATCH_MP_TAC SUM_SUBSET_SIMPLE THEN
  REWRITE_TAC[MERTENS_FINITE_PRIMES_LE] THEN CONJ_TAC THENL
   [REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN X_GEN_TAC `p:num` THEN
    STRIP_TAC THEN ASM_REWRITE_TAC[GSYM REAL_OF_NUM_LE] THEN
    SUBGOAL_THEN `&N <= &n` MP_TAC THENL
     [ASM_REWRITE_TAC[REAL_OF_NUM_LE]; ASM_REAL_ARITH_TAC];
    REWRITE_TAC[IN_DIFF; IN_ELIM_THM] THEN REPEAT STRIP_TAC THEN
    MATCH_MP_TAC MERTENS_EULER_TERM_POS THEN ASM_REWRITE_TAC[]]);;

let MERTENS_BLOCK_SERIES_BOUNDS = prove
 (`?B. !d l.
        &0 < d /\
        ((\k. (sum {p | prime p /\ &p <= exp(&k)}
                   (\p. --log(&1 - inv(&p))) -
               sum {p | prime p /\ &p <= exp(&k - &1)}
                   (\p. --log(&1 - inv(&p)))) * exp(--d) pow k)
         real_sums l) (from 1)
        ==> l <= log(Re(riemann_zeta(Cx(&1 + d)))) + B * d /\
            log(Re(riemann_zeta(Cx(&1 + d)))) <= exp d * l + B * d`,
  X_CHOOSE_TAC `B:real` MERTENS_WEIGHT_COMPARISON THEN EXISTS_TAC `B:real` THEN
  MAP_EVERY X_GEN_TAC [`d:real`; `l:real`] THEN
  REWRITE_TAC[REAL_SERIES_FROM] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `d:real` o check (is_forall o concl)) THEN
  MP_TAC(SPEC `d:real` MERTENS_BLOCKS) THEN MP_TAC MERTENS_BLOCK_POS THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC
   `A k = sum {p | prime p /\ &p <= exp(&k)} (\p. --log(&1 - inv(&p))) -
          sum {p | prime p /\ &p <= exp(&k - &1)}
              (\p. --log(&1 - inv(&p)))` THEN
  POP_ASSUM(K ALL_TAC) THEN REPEAT DISCH_TAC THEN CONJ_TAC THEN
  MATCH_MP_TAC(ISPEC `sequentially` REALLIM_UBOUND) THENL
   [EXISTS_TAC `\n. sum (1..n) (\k. A k * exp(--d) pow k)` THEN
    ASM_REWRITE_TAC[TRIVIAL_LIMIT_SEQUENTIALLY] THEN
    MATCH_MP_TAC ALWAYS_EVENTUALLY THEN X_GEN_TAC `n:num` THEN
    REWRITE_TAC[] THEN
    MP_TAC(SPECL [`d:real`; `exp(&n)`] MERTENS_EULER_SUM_LE_LIMIT) THEN
    ASM_REWRITE_TAC[] THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `exp(&n)`) THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `n:num` o
      check (is_conj o snd o dest_forall o concl)) THEN
    REAL_ARITH_TAC;
    ALL_TAC] THEN
  EXISTS_TAC
   `\n. sum {p | prime p /\ p <= n}
            (\p. --log(&1 - inv(&p rpow (&1 + d))))` THEN
  ASM_SIMP_TAC[MERTENS_EULER_LOG; TRIVIAL_LIMIT_SEQUENTIALLY] THEN
  MATCH_MP_TAC ALWAYS_EVENTUALLY THEN X_GEN_TAC `N:num` THEN
  REWRITE_TAC[GSYM REAL_OF_NUM_LE] THEN
  SUBGOAL_THEN
   `sum {p | prime p /\ &p <= &N} (\p. --log(&1 - inv(&p)) * &p rpow (--d))
    <= sum {p | prime p /\ &p <= exp(&N)}
           (\p. --log(&1 - inv(&p)) * &p rpow (--d))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC SUM_SUBSET_SIMPLE THEN
    REWRITE_TAC[FINITE_PRIMES_LE_REAL] THEN CONJ_TAC THENL
     [REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN X_GEN_TAC `p:num` THEN
      STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
      MP_TAC(SPEC `&N` REAL_EXP_LE_X) THEN ASM_REAL_ARITH_TAC;
      REWRITE_TAC[IN_DIFF; IN_ELIM_THM] THEN REPEAT STRIP_TAC THEN
      MATCH_MP_TAC REAL_LE_MUL THEN ASM_SIMP_TAC[MERTENS_PRIME_LOG_POS] THEN
      MATCH_MP_TAC RPOW_POS_LE THEN REWRITE_TAC[REAL_POS]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `exp d * sum (1..N) (\k. A k * exp(--d) pow k) <= exp d * l`
  ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_LE_LMUL THEN REWRITE_TAC[REAL_EXP_POS_LE] THEN
    MATCH_MP_TAC(ISPEC `sequentially` REALLIM_LBOUND) THEN
    EXISTS_TAC `\n. sum (1..n) (\k. A k * exp(--d) pow k)` THEN
    ASM_REWRITE_TAC[TRIVIAL_LIMIT_SEQUENTIALLY; EVENTUALLY_SEQUENTIALLY] THEN
    EXISTS_TAC `N:num` THEN X_GEN_TAC `n:num` THEN DISCH_TAC THEN
    MATCH_MP_TAC SUM_SUBSET_SIMPLE THEN
    ASM_SIMP_TAC[FINITE_NUMSEG; SUBSET_NUMSEG; LE_REFL; REAL_LE_MUL;
                 REAL_POW_LE; REAL_EXP_POS_LE];
    ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `&N` o check (is_forall o concl)) THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `N:num` o
    check (is_conj o snd o dest_forall o concl)) THEN
  ASM_REAL_ARITH_TAC);;

let MERTENS_LOG_ONE_MINUS_EXP = prove
 (`!d. &0 < d /\ d <= &1 / &2
       ==> log d - &2 * d <= log(&1 - exp(--d)) /\
           log(&1 - exp(--d)) <= log d`,
  GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `d * (&1 - d) <= &1 - exp(--d) /\ &1 - exp(--d) <= d`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [ALL_TAC;
      MP_TAC(SPEC `--d:real` REAL_EXP_LE_X) THEN REAL_ARITH_TAC] THEN
    SUBGOAL_THEN `exp(--d) <= inv(&1 + d) /\ inv(&1 + d) <= &1 - d + d * d`
    MP_TAC THENL [ALL_TAC; REAL_ARITH_TAC] THEN CONJ_TAC THENL
     [REWRITE_TAC[REAL_EXP_NEG] THEN MATCH_MP_TAC REAL_LE_INV2 THEN
      MP_TAC(SPEC `d:real` REAL_EXP_LE_X) THEN ASM_REAL_ARITH_TAC;
      SUBGOAL_THEN `inv(&1 + d) = &1 / (&1 + d)` SUBST1_TAC THENL
       [REWRITE_TAC[real_div; REAL_MUL_LID]; ALL_TAC] THEN
      ASM_SIMP_TAC[REAL_LE_LDIV_EQ; REAL_ARITH `&0 < d ==> &0 < &1 + d`] THEN
      MATCH_MP_TAC(REAL_ARITH
       `&0 <= d * d * d ==> &1 <= (&1 - d + d * d) * (&1 + d)`) THEN
      REPEAT(MATCH_MP_TAC REAL_LE_MUL THEN CONJ_TAC) THEN
      ASM_REAL_ARITH_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 < d * (&1 - d)` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_LT_MUL THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `log(d * (&1 - d))` THEN
    CONJ_TAC THENL
     [ALL_TAC; MATCH_MP_TAC LOG_MONO_LE_IMP THEN ASM_REWRITE_TAC[]] THEN
    ASM_SIMP_TAC[LOG_MUL; REAL_ARITH `d <= &1 / &2 ==> &0 < &1 - d`] THEN
    MP_TAC(SPEC `d:real` LOG_ONE_MINUS_BOUNDS) THEN
    ANTS_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    MATCH_MP_TAC(REAL_ARITH
     `d pow 2 <= &1 / &2 * d
      ==> d <= --l1 /\ --l1 <= d + &2 * d pow 2
          ==> l - &2 * d <= l + l1`) THEN
    REWRITE_TAC[REAL_POW_2] THEN MATCH_MP_TAC REAL_LE_RMUL THEN
    ASM_REAL_ARITH_TAC;
    MATCH_MP_TAC LOG_MONO_LE_IMP THEN ASM_REAL_ARITH_TAC]);;

let MERTENS_CONSTANT_EULER = prove
 (`!K. ((\n. sum {p | prime p /\ &p <= exp(&n)} (\p. --log(&1 - inv(&p))) -
            log(&n)) ---> K) sequentially
       ==> K = euler_mascheroni`,
  GEN_TAC THEN DISCH_TAC THEN
  X_CHOOSE_TAC `B:real` MERTENS_BLOCK_SERIES_BOUNDS THEN
  MP_TAC(ISPECL
   [`\k. sum {p | prime p /\ &p <= exp(&k)} (\p. --log(&1 - inv(&p))) -
         sum {p | prime p /\ &p <= exp(&k - &1)}
             (\p. --log(&1 - inv(&p)))`;
    `K:real`] MERTENS_ABEL_HARMONIC) THEN
  ASM_REWRITE_TAC[MERTENS_PRIME_SUM_TELESCOPE] THEN
  ABBREV_TAC
   `A k = sum {p | prime p /\ &p <= exp(&k)} (\p. --log(&1 - inv(&p))) -
          sum {p | prime p /\ &p <= exp(&k - &1)}
              (\p. --log(&1 - inv(&p)))` THEN
  POP_ASSUM(K ALL_TAC) THEN STRIP_TAC THEN
  MATCH_MP_TAC(REAL_ARITH `K - g = &0 ==> K = g`) THEN
  MATCH_MP_TAC(ISPEC `sequentially` REALLIM_UNIQUE) THEN
  EXISTS_TAC
   `\N. real_infsum (from 1) (\k. A k * exp(--inv(&N + &1)) pow k) +
        log(&1 - exp(--inv(&N + &1)))` THEN
  REWRITE_TAC[TRIVIAL_LIMIT_SEQUENTIALLY] THEN
  SUBGOAL_THEN
   `!N. &0 < inv(&N + &1) /\ inv(&N + &1) <= &1 /\
        &0 < exp(--inv(&N + &1)) /\ exp(--inv(&N + &1)) < &1`
  ASSUME_TAC THENL
   [GEN_TAC THEN
    SUBGOAL_THEN `&0 < inv(&N + &1) /\ inv(&N + &1) <= &1` STRIP_ASSUME_TAC
    THENL
     [REWRITE_TAC[REAL_LT_INV_EQ] THEN CONJ_TAC THENL
       [MP_TAC(SPEC `N:num` REAL_POS) THEN REAL_ARITH_TAC;
        MATCH_MP_TAC REAL_INV_LE_1 THEN MP_TAC(SPEC `N:num` REAL_POS) THEN
        REAL_ARITH_TAC];
      ASM_REWRITE_TAC[REAL_EXP_POS_LT] THEN REWRITE_TAC[REAL_EXP_NEG] THEN
      MATCH_MP_TAC REAL_INV_LT_1 THEN MATCH_MP_TAC REAL_EXP_LT_1 THEN
      ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [MP_TAC(ISPECL
     [`sequentially`; `\N:num. exp(--inv(&N + &1))`;
      `\r. real_infsum (from 1) (\k. A k * r pow k) + log(&1 - r)`;
      `{r | r < &1}`; `&1`; `K - euler_mascheroni`]
     REALLIM_COMPOSE_WITHIN) THEN
    ASM_REWRITE_TAC[o_DEF; IN_ELIM_THM] THEN DISCH_THEN MATCH_MP_TAC THEN
    CONJ_TAC THENL
     [GEN_REWRITE_TAC (RATOR_CONV o RAND_CONV) [GSYM REAL_EXP_0] THEN
      MATCH_MP_TAC(REWRITE_RULE[]
       (ISPEC `exp` REALLIM_REAL_CONTINUOUS_FUNCTION)) THEN
      REWRITE_TAC[REAL_CONTINUOUS_AT_EXP] THEN
      GEN_REWRITE_TAC (RATOR_CONV o RAND_CONV) [GSYM REAL_NEG_0] THEN
      MATCH_MP_TAC REALLIM_NEG THEN REWRITE_TAC[REALLIM_1_OVER_N_OFFSET];
      MATCH_MP_TAC ALWAYS_EVENTUALLY THEN X_GEN_TAC `N:num` THEN
      REWRITE_TAC[] THEN FIRST_X_ASSUM(MP_TAC o SPEC `N:num`) THEN
      REAL_ARITH_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `((\N. log(Re(riemann_zeta(Cx(&1 + inv(&N + &1))))) + log(inv(&N + &1)))
     ---> &0) sequentially`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL
     [`sequentially`; `\N:num. inv(&N + &1)`;
      `\d. log(Re(riemann_zeta(Cx(&1 + d)))) + log d`;
      `{d | &0 < d}`; `&0`; `&0`] REALLIM_COMPOSE_WITHIN) THEN
    REWRITE_TAC[o_DEF; IN_ELIM_THM; MERTENS_ZETA_POLE_LOG;
                REALLIM_1_OVER_N_OFFSET] THEN
    DISCH_THEN MATCH_MP_TAC THEN MATCH_MP_TAC ALWAYS_EVENTUALLY THEN
    X_GEN_TAC `N:num` THEN REWRITE_TAC[] THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `N:num`) THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  MATCH_MP_TAC REALLIM_NULL_COMPARISON THEN
  EXISTS_TAC
   `\N. abs(log(Re(riemann_zeta(Cx(&1 + inv(&N + &1))))) +
            log(inv(&N + &1))) +
        (abs B + &2) * inv(&N + &1) +
        log(&(N + 1)) / &(N + 1)` THEN
  CONJ_TAC THENL
   [ALL_TAC;
    REPEAT(MATCH_MP_TAC REALLIM_NULL_ADD THEN CONJ_TAC) THENL
     [FIRST_X_ASSUM(MP_TAC o MATCH_MP REALLIM_ABS) THEN
      REWRITE_TAC[REAL_ABS_NUM];
      MATCH_MP_TAC REALLIM_NULL_LMUL THEN
      REWRITE_TAC[REALLIM_1_OVER_N_OFFSET];
      MP_TAC(SPEC `1` (MATCH_MP REAL_SEQ_OFFSET REALLIM_LOG_OVER_N)) THEN
      REWRITE_TAC[]]] THEN
  REWRITE_TAC[EVENTUALLY_SEQUENTIALLY] THEN EXISTS_TAC `1` THEN
  X_GEN_TAC `N:num` THEN DISCH_TAC THEN REWRITE_TAC[] THEN
  FIRST_X_ASSUM(STRIP_ASSUME_TAC o SPEC `N:num` o
    check (is_conj o snd o dest_forall o concl)) THEN
  ABBREV_TAC `d = inv(&N + &1)` THEN
  SUBGOAL_THEN `d <= &1 / &2` ASSUME_TAC THENL
   [EXPAND_TAC "d" THEN
    SUBGOAL_THEN `&1 / &2 = inv(&2)` SUBST1_TAC THENL
     [CONV_TAC REAL_RAT_REDUCE_CONV; ALL_TAC] THEN
    MATCH_MP_TAC REAL_LE_INV2 THEN
    UNDISCH_TAC `1 <= N` THEN REWRITE_TAC[GSYM REAL_OF_NUM_LE] THEN
    REAL_ARITH_TAC;
    ALL_TAC] THEN
  ABBREV_TAC `l = real_infsum (from 1) (\k. A k * exp(--d) pow k)` THEN
  SUBGOAL_THEN `((\k. A k * exp(--d) pow k) real_sums l) (from 1)`
  ASSUME_TAC THENL
   [EXPAND_TAC "l" THEN REWRITE_TAC[REAL_SUMS_INFSUM] THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `exp(--d)` o
      check (is_imp o snd o dest_forall o concl)) THEN
    REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`d:real`; `l:real`]) THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC `Z = log(Re(riemann_zeta(Cx(&1 + d))))` THEN STRIP_TAC THEN
  MP_TAC(SPEC `d:real` MERTENS_LOG_ONE_MINUS_EXP) THEN ASM_REWRITE_TAC[] THEN
  ABBREV_TAC `r = exp(--d)` THEN STRIP_TAC THEN
  SUBGOAL_THEN `log(&(N + 1)) / &(N + 1) = --(d * log d)` SUBST1_TAC THENL
   [EXPAND_TAC "d" THEN REWRITE_TAC[GSYM REAL_OF_NUM_ADD; real_div] THEN
    SUBGOAL_THEN `log(inv(&N + &1)) = --log(&N + &1)` SUBST1_TAC THENL
     [MATCH_MP_TAC LOG_INV THEN MP_TAC(SPEC `N:num` REAL_POS) THEN
      REAL_ARITH_TAC;
      REAL_ARITH_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN `r * (Z - B * d) <= l` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `r * (exp d * l)` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REAL_ARITH_TAC;
      EXPAND_TAC "r" THEN
      REWRITE_TAC[REAL_MUL_ASSOC; GSYM REAL_EXP_ADD; REAL_ADD_LINV;
                  REAL_EXP_0; REAL_MUL_LID; REAL_LE_REFL]];
    ALL_TAC] THEN
  SUBGOAL_THEN `log d <= &0` ASSUME_TAC THENL
   [GEN_REWRITE_TAC RAND_CONV [GSYM LOG_1] THEN
    MATCH_MP_TAC LOG_MONO_LE_IMP THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `&1 - r <= d` ASSUME_TAC THENL
   [EXPAND_TAC "r" THEN MP_TAC(SPEC `--d:real` REAL_EXP_LE_X) THEN
    REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `--abs(Z + log d) <= r * (Z + log d) /\
    r * (B * d) <= abs B * d /\
    d * log d <= (&1 - r) * log d /\
    B * d <= abs B * d /\ d * log d <= &0`
  MP_TAC THENL
   [REPEAT CONJ_TAC THENL
     [ALL_TAC; ALL_TAC; ALL_TAC;
      MATCH_MP_TAC REAL_LE_RMUL THEN ASM_REAL_ARITH_TAC;
      MATCH_MP_TAC(REAL_ARITH `&0 <= d * --l ==> d * l <= &0`) THEN
      MATCH_MP_TAC REAL_LE_MUL THEN ASM_REAL_ARITH_TAC] THENL
     [MATCH_MP_TAC(REAL_ARITH
       `abs(r * e) <= &1 * abs e ==> --abs e <= r * e`) THEN
      REWRITE_TAC[REAL_ABS_MUL] THEN MATCH_MP_TAC REAL_LE_RMUL THEN
      ASM_REAL_ARITH_TAC;
      MATCH_MP_TAC(REAL_ARITH
       `abs(r * b * d) <= &1 * abs b * d ==> r * b * d <= abs b * d`) THEN
      REWRITE_TAC[REAL_ABS_MUL] THEN MATCH_MP_TAC REAL_LE_MUL2 THEN
      REWRITE_TAC[REAL_ABS_POS] THEN
      CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN CONJ_TAC THENL
       [MATCH_MP_TAC REAL_LE_MUL THEN REWRITE_TAC[REAL_ABS_POS];
        MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REAL_ARITH_TAC];
      MATCH_MP_TAC(REAL_ARITH
       `&0 <= (d - (&1 - r)) * --l ==> d * l <= (&1 - r) * l`) THEN
      MATCH_MP_TAC REAL_LE_MUL THEN ASM_REAL_ARITH_TAC];
    ALL_TAC] THEN
  ASM_REAL_ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* Mertens's third theorem. A sequence f of real numbers tends to infinity   *)
(* if for every B there is an N with f(n) >= B for all n >= N.               *)
(*                                                                           *)
(* MERTENS_PRODUCT_LOG_EULER: there is a C with                              *)
(*   abs(U(x) - log log x - gamma) <= C / log x   for all x >= 2.            *)
(* HOL Light has the sum of 1/p over the primes p <= x as log log x + M with *)
(* an error of at most 50 / log x (MERTENS_RECIP of Sieve/primes.ml), and    *)
(* the sums of -log(1 - 1/p) - 1/p over the primes p <= x differ from their  *)
(* limit G by at most D / x (RMT_LOG_SERIES). U(x) is the sum of the two,    *)
(* so, as log x < x,                                                         *)
(*   abs(U(x) - log log x - (M + G)) <= (50 + abs D) / log x.                *)
(* At x = e^n the right side is (50 + abs D) / n, so U(e^n) - log n tends to *)
(* M + G, and M + G = gamma by MERTENS_CONSTANT_EULER.                       *)
(*                                                                           *)
(* MERTENS_PRODUCT_EXP: the product of 1 - 1/p over the primes p <= x is     *)
(* exp(-U(x)). The exponential of a finite sum is the product of the         *)
(* exponentials (REAL_EXP_SUM), and exp(log(1 - 1/p)) = 1 - 1/p, as          *)
(* 1 - 1/p > 0.                                                              *)
(*                                                                           *)
(* MERTENS_INV_LOG_ALONG: if f tends to infinity, then 1 / log f(n) tends to *)
(* 0. Given e > 0, take N with f(n) >= exp(1/e + 1) for n >= N; then         *)
(* log f(n) >= 1/e + 1 > 1/e > 0.                                            *)
(*                                                                           *)
(* MERTENS_THIRD_LOG_ALONG: if f tends to infinity, then                     *)
(* U(f(n)) - log log f(n) tends to gamma. Take N with f(n) >= 2 for n >= N.  *)
(* For these n the bound of MERTENS_PRODUCT_LOG_EULER at x = f(n) is         *)
(*   abs(U(f(n)) - log log f(n) - gamma) <= C / log f(n),                    *)
(* and the right side tends to 0 (MERTENS_INV_LOG_ALONG).                    *)
(*                                                                           *)
(* MERTENS_THIRD_LOG: U(n) - log log n tends to gamma along the natural      *)
(* numbers n. This is MERTENS_THIRD_LOG_ALONG for f(n) = n, which tends to   *)
(* infinity (REAL_ARCH_SIMPLE).                                              *)
(*                                                                           *)
(* MERTENS_THIRD_ALONG: if f tends to infinity, then the product of 1 - 1/p  *)
(* over the primes p <= f(n), times log f(n), tends to exp(-gamma). For      *)
(* f(n) >= 2 it is exp(-(U(f(n)) - log log f(n))), as log f(n) > 0           *)
(* (MERTENS_PRODUCT_EXP); the exponential function is continuous, and        *)
(* U(f(n)) - log log f(n) tends to gamma (MERTENS_THIRD_LOG_ALONG).          *)
(*                                                                           *)
(* MERTENS_THIRD: the product of 1 - 1/p over the primes p <= n, times       *)
(* log n, tends to exp(-gamma). This is MERTENS_THIRD_ALONG for f(n) = n.    *)
(* ------------------------------------------------------------------------- *)

let MERTENS_PRODUCT_LOG_EULER = prove
 (`?C. !x. &2 <= x
           ==> abs(sum {p | prime p /\ &p <= x} (\p. --log(&1 - inv(&p))) -
                   log(log x) - euler_mascheroni)
               <= C / log x`,
  X_CHOOSE_TAC `M:real` MERTENS_RECIP THEN
  X_CHOOSE_THEN `G:real` (X_CHOOSE_TAC `D:real`) RMT_LOG_SERIES THEN
  SUBGOAL_THEN
   `!x. &2 <= x
        ==> abs(sum {p | prime p /\ &p <= x} (\p. --log(&1 - inv(&p))) -
                log(log x) - (M + G))
            <= (&50 + abs D) / log x`
  ASSUME_TAC THENL
   [X_GEN_TAC `x:real` THEN DISCH_TAC THEN
    REPEAT(FIRST_X_ASSUM(MP_TAC o SPEC `x:real`)) THEN ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN
     `sum {p | prime p /\ &p <= x} (\p. --log(&1 - inv(&p))) =
      sum {p | prime p /\ &p <= x} (\p. inv(&p)) +
      sum {p | prime p /\ &p <= x} (\p. --log(&1 - inv(&p)) - inv(&p))`
    SUBST1_TAC THENL
     [SIMP_TAC[GSYM SUM_ADD; FINITE_PRIMES_LE_REAL] THEN
      REWRITE_TAC[REAL_ARITH `a + (b - a) = b:real`];
      ALL_TAC] THEN
    SUBGOAL_THEN `D / x <= abs D / log x` MP_TAC THENL
     [ALL_TAC; REWRITE_TAC[real_div] THEN REAL_ARITH_TAC] THEN
    MP_TAC(SPEC `x:real` RMT_LOG_SQRT) THEN ASM_REWRITE_TAC[] THEN
    STRIP_TAC THEN REWRITE_TAC[real_div] THEN
    MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `abs D * inv x` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC REAL_LE_RMUL THEN
      ASM_SIMP_TAC[REAL_ABS_LE; REAL_LE_INV_EQ; REAL_LT_IMP_LE];
      MATCH_MP_TAC REAL_LE_LMUL THEN REWRITE_TAC[REAL_ABS_POS] THEN
      MATCH_MP_TAC REAL_LE_INV2 THEN
      ASM_SIMP_TAC[REAL_LT_IMP_LE; LOG_LT_X]];
    ALL_TAC] THEN
  SUBGOAL_THEN `M + G = euler_mascheroni` SUBST_ALL_TAC THENL
   [ALL_TAC; EXISTS_TAC `&50 + abs D` THEN ASM_REWRITE_TAC[]] THEN
  MATCH_MP_TAC MERTENS_CONSTANT_EULER THEN
  ONCE_REWRITE_TAC[REALLIM_NULL] THEN
  MATCH_MP_TAC REALLIM_NULL_COMPARISON THEN
  EXISTS_TAC `\n. (&50 + abs D) * inv(&n)` THEN CONJ_TAC THENL
   [ALL_TAC;
    MATCH_MP_TAC REALLIM_NULL_LMUL THEN REWRITE_TAC[REALLIM_1_OVER_N]] THEN
  REWRITE_TAC[EVENTUALLY_SEQUENTIALLY] THEN EXISTS_TAC `1` THEN
  X_GEN_TAC `n:num` THEN DISCH_TAC THEN REWRITE_TAC[GSYM real_div] THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `exp(&n)`) THEN REWRITE_TAC[LOG_EXP] THEN
  DISCH_THEN MATCH_MP_TAC THEN MP_TAC(SPEC `&n` REAL_EXP_LE_X) THEN
  UNDISCH_TAC `1 <= n` THEN REWRITE_TAC[GSYM REAL_OF_NUM_LE] THEN
  REAL_ARITH_TAC);;

let MERTENS_PRODUCT_EXP = prove
 (`!x. product {p | prime p /\ &p <= x} (\p. &1 - inv(&p)) =
       exp(--(sum {p | prime p /\ &p <= x} (\p. --log(&1 - inv(&p)))))`,
  GEN_TAC THEN REWRITE_TAC[GSYM SUM_NEG; REAL_NEG_NEG] THEN
  SIMP_TAC[REAL_EXP_SUM; FINITE_PRIMES_LE_REAL] THEN
  MATCH_MP_TAC PRODUCT_EQ THEN REWRITE_TAC[IN_ELIM_THM] THEN
  X_GEN_TAC `p:num` THEN STRIP_TAC THEN CONV_TAC SYM_CONV THEN
  MATCH_MP_TAC EXP_LOG THEN
  SUBGOAL_THEN `inv(&p) <= inv(&2)` MP_TAC THENL
   [MATCH_MP_TAC REAL_LE_INV2 THEN
    REWRITE_TAC[REAL_OF_NUM_LE; REAL_OF_NUM_LT; ARITH] THEN
    ASM_SIMP_TAC[PRIME_GE_2];
    CONV_TAC REAL_RAT_REDUCE_CONV THEN REAL_ARITH_TAC]);;

let MERTENS_INV_LOG_ALONG = prove
 (`!f:num->real.
        (!B. ?N. !n. N <= n ==> B <= f n)
        ==> ((\n. inv(log(f n))) ---> &0) sequentially`,
  GEN_TAC THEN DISCH_TAC THEN
  REWRITE_TAC[REALLIM_SEQUENTIALLY; REAL_SUB_RZERO] THEN
  X_GEN_TAC `e:real` THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `exp(inv e + &1)`) THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `N:num` THEN
  MATCH_MP_TAC MONO_FORALL THEN X_GEN_TAC `n:num` THEN
  MATCH_MP_TAC MONO_IMP THEN REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(SPECL [`exp(inv e + &1)`; `(f:num->real) n`] LOG_MONO_LE_IMP) THEN
  ASM_REWRITE_TAC[REAL_EXP_POS_LT; LOG_EXP] THEN DISCH_TAC THEN
  SUBGOAL_THEN `&0 < inv e` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[REAL_LT_INV_EQ]; ALL_TAC] THEN
  REWRITE_TAC[REAL_ABS_INV] THEN
  GEN_REWRITE_TAC RAND_CONV [GSYM REAL_INV_INV] THEN
  MATCH_MP_TAC REAL_LT_INV2 THEN ASM_REAL_ARITH_TAC);;

let MERTENS_THIRD_LOG_ALONG = prove
 (`!f:num->real.
        (!B. ?N. !n. N <= n ==> B <= f n)
        ==> ((\n. sum {p | prime p /\ &p <= f n} (\p. --log(&1 - inv(&p))) -
                  log(log(f n))) ---> euler_mascheroni) sequentially`,
  GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP MERTENS_INV_LOG_ALONG) THEN
  FIRST_X_ASSUM(X_CHOOSE_TAC `N:num` o SPEC `&2` o
    check (is_forall o concl)) THEN
  X_CHOOSE_TAC `C:real` MERTENS_PRODUCT_LOG_EULER THEN
  ONCE_REWRITE_TAC[REALLIM_NULL] THEN
  MATCH_MP_TAC REALLIM_NULL_COMPARISON THEN
  EXISTS_TAC `\n:num. C * inv(log(f n))` THEN CONJ_TAC THENL
   [REWRITE_TAC[EVENTUALLY_SEQUENTIALLY] THEN EXISTS_TAC `N:num` THEN
    X_GEN_TAC `n:num` THEN DISCH_TAC THEN REWRITE_TAC[GSYM real_div] THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_SIMP_TAC[];
    MATCH_MP_TAC REALLIM_NULL_LMUL THEN ASM_REWRITE_TAC[]]);;

let MERTENS_THIRD_LOG = prove
 (`((\n. sum {p | prime p /\ &p <= &n} (\p. --log(&1 - inv(&p))) -
         log(log(&n))) ---> euler_mascheroni) sequentially`,
  MP_TAC(SPEC `\n:num. &n` MERTENS_THIRD_LOG_ALONG) THEN REWRITE_TAC[] THEN
  DISCH_THEN MATCH_MP_TAC THEN
  MESON_TAC[REAL_ARCH_SIMPLE; REAL_OF_NUM_LE; REAL_LE_TRANS]);;

let MERTENS_THIRD_ALONG = prove
 (`!f:num->real.
        (!B. ?N. !n. N <= n ==> B <= f n)
        ==> ((\n. product {p | prime p /\ &p <= f n} (\p. &1 - inv(&p)) *
                  log(f n)) ---> exp(--euler_mascheroni)) sequentially`,
  GEN_TAC THEN DISCH_TAC THEN
  MATCH_MP_TAC REALLIM_TRANSFORM_EVENTUALLY THEN
  EXISTS_TAC
   `\n:num. exp(--(sum {p | prime p /\ &p <= f n}
                       (\p. --log(&1 - inv(&p))) - log(log(f n))))` THEN
  CONJ_TAC THENL
   [FIRST_X_ASSUM(X_CHOOSE_TAC `N:num` o SPEC `&2`) THEN
    REWRITE_TAC[EVENTUALLY_SEQUENTIALLY] THEN EXISTS_TAC `N:num` THEN
    X_GEN_TAC `n:num` THEN DISCH_TAC THEN
    REWRITE_TAC[MERTENS_PRODUCT_EXP; REAL_EXP_ADD;
                REAL_ARITH `--(u - l) = --u + l`] THEN
    AP_TERM_TAC THEN MATCH_MP_TAC EXP_LOG THEN MATCH_MP_TAC LOG_POS_LT THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `n:num`) THEN ASM_REWRITE_TAC[] THEN
    REAL_ARITH_TAC;
    MATCH_MP_TAC(REWRITE_RULE[]
     (ISPEC `exp` REALLIM_REAL_CONTINUOUS_FUNCTION)) THEN
    REWRITE_TAC[REAL_CONTINUOUS_AT_EXP] THEN MATCH_MP_TAC REALLIM_NEG THEN
    MATCH_MP_TAC MERTENS_THIRD_LOG_ALONG THEN ASM_REWRITE_TAC[]]);;

let MERTENS_THIRD = prove
 (`((\n. product {p | prime p /\ p <= n} (\p. &1 - inv(&p)) * log(&n)) --->
    exp(--euler_mascheroni)) sequentially`,
  MP_TAC(SPEC `\n:num. &n` MERTENS_THIRD_ALONG) THEN
  REWRITE_TAC[REAL_OF_NUM_LE] THEN DISCH_THEN MATCH_MP_TAC THEN
  MESON_TAC[REAL_ARCH_SIMPLE; REAL_OF_NUM_LE; REAL_LE_TRANS]);;

prioritize_real();;
prioritize_num();;
