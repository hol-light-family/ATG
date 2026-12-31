(* ========================================================================= *)
(* The k-free numbers, from HOL Light's library alone: their number up to x  *)
(* as a sum over the Moebius function, the count x / zeta(k) + O(x^(1/k)),   *)
(* and the density 6 / pi^2 of the squarefree numbers.                       *)
(*                                                                           *)
(*   KFREE_COUNT_MOBIUS                                                      *)
(*     |- !k x. 1 <= k /\ &0 <= x                                            *)
(*              ==> &(CARD {n | 1 <= n /\ &n <= x /\                         *)
(*                              (!m. m EXP k divides n ==> m = 1)}) =        *)
(*                  sum {d | 1 <= d /\ &d pow k <= x}                        *)
(*                      (\d. mobius d * floor(x / &d pow k))                 *)
(*   KFREE_COUNT_ELEMENTARY                                                  *)
(*     |- !k. 2 <= k                                                         *)
(*            ==> !x. &1 <= x                                                *)
(*                    ==> abs(&(CARD {n | 1 <= n /\ &n <= x /\               *)
(*                                        (!m. m EXP k divides n             *)
(*                                             ==> m = 1)}) -                *)
(*                            x / Re(riemann_zeta(Cx(&k))))                  *)
(*                        <= &3 * x rpow (inv(&k))                           *)
(*   SQUAREFREE_COUNT_ELEMENTARY                                             *)
(*     |- !x. &1 <= x                                                        *)
(*            ==> abs(&(CARD {n | squarefree n /\ &n <= x}) -                *)
(*                    &6 / pi pow 2 * x)                                     *)
(*                <= &3 * sqrt x                                             *)
(*   SQUAREFREE_DENSITY                                                      *)
(*     |- ((\N. &(CARD {n | squarefree n /\ n <= N}) / &N) --->              *)
(*         &6 / pi pow 2) sequentially                                       *)
(*                                                                           *)
(* In the usual notation: a natural number n >= 1 is k-free if no k-th       *)
(* power m^k with m > 1 divides it; the 2-free numbers are the squarefree    *)
(* numbers. Let Q_k(x) be the number of the k-free numbers n <= x, mu the    *)
(* Moebius function, [u] the largest integer <= u and zeta the zeta          *)
(* function of Riemann. Then                                                 *)
(*   Q_k(x) = the sum of mu(d) [x / d^k] over the d >= 1 with d^k <= x       *)
(*                                            for k >= 1 and real x >= 0,    *)
(*   |Q_k(x) - x / zeta(k)| <= 3 x^(1/k)      for k >= 2 and real x >= 1,    *)
(*   |Q_2(x) - 6 x / pi^2| <= 3 sqrt x        for real x >= 1,               *)
(*   Q_2(N) / N -> 6 / pi^2                   as N -> infinity.              *)
(* The last statement says that the squarefree numbers have the density      *)
(* 6 / pi^2 = 0.6079... The count 6 x / pi^2 + O(sqrt x) of the squarefree   *)
(* numbers is in G. H. Hardy and E. M. Wright, An introduction to the        *)
(* theory of numbers, chapter XVIII; the count x / zeta(k) + O(x^(1/k)) of   *)
(* the k-free numbers goes back to L. Gegenbauer (1885). No hypothesis is    *)
(* used, and this file needs HOL Light's library alone: its load reads no    *)
(* other proof of this repository. Extras/squarefree_count.ml takes from     *)
(* KFREE_COUNT_MOBIUS the count with the error term that the Riemann         *)
(* hypothesis gives. In the statements:                                      *)
(*                                                                           *)
(* - k, n, m and d are natural numbers, x is a real number, and & embeds     *)
(*   the natural numbers in the real numbers. m EXP k is the power of        *)
(*   natural numbers and x pow k that of a real number with a natural        *)
(*   exponent.                                                               *)
(* - The k-free numbers are written out: 1 <= n and                          *)
(*   !m. m EXP k divides n ==> m = 1. For k = 2 the second condition is      *)
(*   squarefree n of Library/pocklington.ml of HOL Light, which fails for    *)
(*   n = 0 (SQUAREFREE_KFREE_RANGE).                                         *)
(* - CARD s is the number of the elements of the set s; the sets here are    *)
(*   finite.                                                                 *)
(* - mobius is the Moebius function of Library/multiplicative.ml of HOL      *)
(*   Light, with real values, and floor u is the largest integer <= u, as    *)
(*   a real number (Library/floor.ml).                                       *)
(* - riemann_zeta is the zeta function of Multivariate/zeta.ml of HOL        *)
(*   Light, a function of a complex variable; Cx embeds the real numbers     *)
(*   in the complex numbers and Re is the real part. For a natural number    *)
(*   k >= 2 the value zeta(k) is the real number 1 + 1/2^k + 1/3^k + ...     *)
(*   (REAL_SUMS_RIEMANN_ZETA_NUM there), and zeta(2) = pi^2 / 6              *)
(*   (RIEMANN_ZETA_2 of Multivariate/zeta_functional_equation.ml).           *)
(* - x rpow y is the power with a real exponent, so that x rpow (inv(&k))    *)
(*   is the k-th root of x; sqrt x is the square root.                       *)
(* - (f ---> l) sequentially says that the sequence f of real numbers        *)
(*   tends to l. (The term of the sequence of SQUAREFREE_DENSITY at N = 0    *)
(*   is 0 / 0, which is 0 in HOL Light.)                                     *)
(* - In KFREE_COUNT_MOBIUS both sides are 0 for 0 <= x < 1. The constant 3   *)
(*   of the two counts is 1 for the fractional parts and 2 for the tail of   *)
(*   the series of the mu(d) / d^k; it is not the best one.                  *)
(*                                                                           *)
(* The route is the classical one. Let k >= 1.                               *)
(* (a) For n >= 1 the sum of mu(d) over the d with d^k | n is 1 if n is      *)
(*     k-free and 0 otherwise (KFREE_MOBIUS_SUM). Without factorizations:    *)
(*     the d with d^k | n lie between 1 and n (KFREE_DIVISOR_RANGE), 1 is    *)
(*     one of them, and with d and e also lcm(d,e) is one, as                *)
(*     lcm(d,e)^k = lcm(d^k,e^k) (LCM_EXP). So they are the divisors of      *)
(*     the largest of them, D (KFREE_DIVISORS), and the sum of mu over the   *)
(*     divisors of D is 1 for D = 1 and 0 otherwise (DIVISORSUM_MOBIUS).     *)
(* (b) Summing (a) over the n <= x and exchanging the two summations: for    *)
(*     each d the n with 1 <= n <= x that d^k divides are counted, and       *)
(*     their number is [x / d^k] (KFREE_COUNT_MULTIPLES); only the d with    *)
(*     d^k <= x occur. This is KFREE_COUNT_MOBIUS.                           *)
(* (c) Let k >= 2, x >= 1 and y = x^(1/k), so that d^k <= x says d <= y.     *)
(*     As [u] differs from u by at most 1 and |mu(d)| <= 1, the sum of (b)   *)
(*     differs from x times the sum of mu(d) / d^k over the d <= y by at     *)
(*     most the number of these d, which is at most y (KFREE_FLOOR_SUM).     *)
(* (d) The series of the mu(d) / d^k converges to 1 / zeta(k)                *)
(*     (KFREE_MOBIUS_SERIES, which is DIRICHLET_SERIES_MOBIUS at s = k in    *)
(*     real terms). If every block of the series from N + 1 to M is at       *)
(*     most b in absolute value, then the sum up to N differs from           *)
(*     1 / zeta(k) by at most b (KFREE_MOBIUS_SERIES_BLOCK). For N >= 1      *)
(*     the sum of 1 / d^(k+1) over N < d <= M is at most 1 / N^k             *)
(*     (KFREE_POWER_TAIL, from SUM_RPOW_TAIL of Sieve/dseries.ml). With N    *)
(*     the largest integer <= y, a block after N is at most                  *)
(*     1 / (N+1)^k + 1 / (N+1)^(k-1) <= 1 / y^k + y / y^k in absolute        *)
(*     value, so the sum of mu(d) / d^k over the d <= y differs              *)
(*     from 1 / zeta(k) by at most 2 y / y^k = 2 y / x                       *)
(*     (KFREE_MOBIUS_TAIL_ELEMENTARY).                                       *)
(* (e) By (c) and (d), |Q_k(x) - x / zeta(k)| <= y + x (2 y / x) = 3 y       *)
(*     (KFREE_COUNT_ELEMENTARY).                                             *)
(* (f) For k = 2: zeta(2) = pi^2 / 6 and x^(1/2) = sqrt x                    *)
(*     (SQUAREFREE_COUNT_ELEMENTARY). At x = N, divided by N: Q_2(N) / N     *)
(*     differs from 6 / pi^2 by at most 3 sqrt(N) / N = 3 sqrt(1 / N),       *)
(*     which tends to 0 (SQUAREFREE_DENSITY).                                *)
(*                                                                           *)
(* Lemmas:                                                                   *)
(*   KFREE_DIVISOR_RANGE           d^k | n gives 1 <= d and d^k <= n         *)
(*   KFREE_DIVISORS                the d with d^k | n are the divisors of    *)
(*                                 one number                                *)
(*   KFREE_MOBIUS_SUM              the sum of mu(d) over the d with d^k | n  *)
(*   KFREE_RANGE_NUMSEG            the n with 1 <= n <= x are 1, ..., [x]    *)
(*   KFREE_COUNT_MULTIPLES         the number of the multiples of m up to x  *)
(*                                 is [x / m]                                *)
(*   KFREE_MOBIUS_SERIES           the series of the mu(n) / n^k has the     *)
(*                                 sum 1 / zeta(k)                           *)
(*   KFREE_MOBIUS_SERIES_BLOCK     from a bound for the blocks of this       *)
(*                                 series to its sum                         *)
(*   KFREE_POWER_TAIL              the sum of 1 / d^(k+1) over N < d <= M    *)
(*                                 is at most 1 / N^k                        *)
(*   KFREE_MOBIUS_TAIL_ELEMENTARY  the sum of mu(d) / d^k over the d <= y    *)
(*                                 differs from 1 / zeta(k) by at most       *)
(*                                 2 y / y^k                                 *)
(*   KFREE_FLOOR_SUM               the sum of mu(d) [x / d^k] over the       *)
(*                                 d <= y differs from x times the sum of    *)
(*                                 mu(d) / d^k by at most y                  *)
(*   SQUAREFREE_KFREE_RANGE        the squarefree n <= x are the 2-free n    *)
(*                                 with 1 <= n <= x                          *)
(*   SQUAREFREE_ZETA_2             x / zeta(2) = (6 / pi^2) x                *)
(*                                                                           *)
(* Needs, of HOL Light only: Library/floor.ml (floor, FLOOR, FLOOR_NUM,      *)
(* FLOOR_POS, INTEGER_CLOSED, REAL_FLOOR_FLOOR_DIV, REAL_LE_FLOOR),          *)
(* Library/prime.ml (DIVIDES_0, DIVIDES_1, DIVIDES_EXP, DIVIDES_LCM_LEFT,    *)
(* DIVIDES_REFL, DIVIDES_TRANS, DIVIDES_ZERO, LCM_DIVIDES, LCM_EXP, LE_LCM), *)
(* Library/pocklington.ml (squarefree, SQUAREFREE_0),                        *)
(* Library/multiplicative.ml (mobius, DIVISORSUM_MOBIUS, REAL_ABS_MOBIUS),   *)
(* Multivariate/transcendentals.ml (pi, rpow, CPOW_N, PI_POS, RPOW_LE_1,     *)
(* RPOW_NEG, RPOW_POW, RPOW_RPOW, RPOW_SQRT), Multivariate/realanalysis.ml   *)
(* (the limits and the series of real numbers: REALLIM_1_OVER_N,             *)
(* REALLIM_ABS, REALLIM_CONST, REALLIM_NULL, REALLIM_NULL_COMPARISON,        *)
(* REALLIM_NULL_LMUL, REALLIM_REAL_CONTINUOUS_FUNCTION, REALLIM_SUB,         *)
(* REALLIM_UBOUND, REAL_CONTINUOUS_AT_SQRT, REAL_SERIES_FROM,                *)
(* REAL_SUMS_COMPLEX), Multivariate/zeta.ml (riemann_zeta,                   *)
(* DIRICHLET_SERIES_MOBIUS, REAL_RIEMANN_ZETA),                              *)
(* Multivariate/zeta_functional_equation.ml (RIEMANN_ZETA_2),                *)
(* Examples/mangoldt.ml (SUM_DIVISORS_FLOOR_LEMMA), Sieve/nt.ml              *)
(* (FINITE_NUM_RANGE_LE, CARD_NUM_LE_REAL) and Sieve/dseries.ml              *)
(* (SUM_RPOW_TAIL); and of the files that these read,                        *)
(* Multivariate/complex_algebra.ml (Cx, Re, CX_DIV, CX_INJ, CX_INV, CX_POW,  *)
(* REAL, REAL_CX, RE_CX), Multivariate/metric.ml (real_sums, sequentially,   *)
(* EVENTUALLY_SEQUENTIALLY, TRIVIAL_LIMIT_SEQUENTIALLY),                     *)
(* Multivariate/misc.ml (from, IN_FROM) and Multivariate/topology.ml         *)
(* (SUMS_EQ).                                                                *)
(* Priority: real.                                                           *)
(* ========================================================================= *)

(* This file reads no file of the repository. A file that needs it beside    *)
(* files of the repository names those first: they read the proof of the     *)
(* Riemann hypothesis and with it Multivariate/make_complex.ml of HOL Light, *)
(* which must be read before the files that need parts of it.                *)

type_invention_error := false;;
needs "Library/floor.ml";;
type_invention_error := false;;
needs "Library/prime.ml";;
type_invention_error := false;;
needs "Library/pocklington.ml";;
type_invention_error := false;;
needs "Library/multiplicative.ml";;
type_invention_error := false;;
needs "Multivariate/transcendentals.ml";;
type_invention_error := false;;
needs "Multivariate/realanalysis.ml";;
type_invention_error := false;;
needs "Multivariate/zeta.ml";;
type_invention_error := false;;
needs "Multivariate/zeta_functional_equation.ml";;
type_invention_error := false;;
needs "Examples/mangoldt.ml";;
type_invention_error := false;;
needs "Sieve/nt.ml";;
type_invention_error := false;;
needs "Sieve/dseries.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* The sum of mu(d) over the d with d^k | n, for k >= 1 and n >= 1.          *)
(*                                                                           *)
(* KFREE_DIVISOR_RANGE: if d^k divides n, then d >= 1 and d^k <= n.          *)
(*                                                                           *)
(* KFREE_DIVISORS: the numbers d with d^k | n are the divisors of one        *)
(* number D. By KFREE_DIVISOR_RANGE they lie between 1 and n, and 1 is one   *)
(* of them; let D be the largest (num_MAX). If d^k | n, then                 *)
(* lcm(D,d)^k = lcm(D^k,d^k) divides n (LCM_EXP), so lcm(D,d) <= D; and      *)
(* D <= lcm(D,d), as d is not 0 (LE_LCM). So lcm(D,d) = D, which says that   *)
(* d divides D (DIVIDES_LCM_LEFT). If d divides D, then d^k divides D^k,     *)
(* which divides n.                                                          *)
(*                                                                           *)
(* KFREE_MOBIUS_SUM: so the sum of mu(d) over these d is the sum of mu       *)
(* over the divisors of D, which is 1 for D = 1 and 0 otherwise              *)
(* (DIVISORSUM_MOBIUS); and D = 1 says that no d other than 1 has d^k | n.   *)
(* ------------------------------------------------------------------------- *)

let KFREE_DIVISOR_RANGE = prove
 (`!k n d. 1 <= k /\ 1 <= n /\ d EXP k divides n ==> 1 <= d /\ d EXP k <= n`,
  SMT_TAC[EXP_ZERO; DIVIDES_ZERO; DIVIDES_LE]);;

let KFREE_DIVISORS = prove
 (`!k n. 1 <= k /\ 1 <= n ==> ?D. !d. d EXP k divides n <=> d divides D`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPEC `\d:num. d EXP k divides n` num_MAX) THEN REWRITE_TAC[] THEN
  MATCH_MP_TAC(TAUT `p /\ (q ==> r) ==> ((p <=> q) ==> r)`) THEN
  SUBGOAL_THEN `!d. d EXP k divides n ==> 1 <= d /\ d <= n` ASSUME_TAC THENL
   [ASM_SMT_TAC[KFREE_DIVISOR_RANGE; EXP_1; LE_EXP]; ALL_TAC] THEN
  CONJ_TAC THENL [ASM_MESON_TAC[EXP_ONE; DIVIDES_1]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `D:num` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `D:num` THEN X_GEN_TAC `d:num` THEN EQ_TAC THEN DISCH_TAC THENL
   [SUBGOAL_THEN `lcm(D,d) EXP k divides n` ASSUME_TAC THENL
     [ASM_REWRITE_TAC[GSYM LCM_EXP; LCM_DIVIDES]; ALL_TAC] THEN
    ASM_SMT_TAC[DIVIDES_LCM_LEFT; LE_LCM];
    ASM_MESON_TAC[DIVIDES_TRANS; DIVIDES_EXP]]);;

let KFREE_MOBIUS_SUM = prove
 (`!k n. 1 <= k /\ 1 <= n
         ==> sum {d | d EXP k divides n} mobius =
             if !m. m EXP k divides n ==> m = 1 then &1 else &0`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`k:num`; `n:num`] KFREE_DIVISORS) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_TAC `D:num`) THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `1 <= D` ASSUME_TAC THENL
   [ASM_SMT_TAC[DIVIDES_0; EXP_ZERO; DIVIDES_ZERO]; ALL_TAC] THEN
  MP_TAC(SPEC `D:num` DIVISORSUM_MOBIUS) THEN ASM_REWRITE_TAC[ETA_AX] THEN
  DISCH_THEN SUBST1_TAC THEN AP_THM_TAC THEN AP_THM_TAC THEN AP_TERM_TAC THEN
  MESON_TAC[DIVIDES_ONE; DIVIDES_REFL]);;

(* ------------------------------------------------------------------------- *)
(* The number of the k-free numbers up to x as a sum over d.                 *)
(*                                                                           *)
(* KFREE_RANGE_NUMSEG: for real x >= 0 the natural numbers n with            *)
(* 1 <= n <= x are 1, ..., N, where N is the natural number floor x          *)
(* (FLOOR_POS, REAL_LE_FLOOR). (Sieve/bilinear.ml of HOL Light has this as   *)
(* NUMSEG_REAL_FLOOR, with N <= x < N + 1 in the place of floor x = N; its   *)
(* load reads the large sieve and with it many files of Sieve/ that this     *)
(* file does not need.)                                                      *)
(*                                                                           *)
(* KFREE_COUNT_MULTIPLES: for m >= 1 and x >= 0 the number of the n with     *)
(* 1 <= n <= x that m divides is floor(x / m). With N = floor x these are    *)
(* the multiples of m among 1, ..., N, floor(N / m) of them                  *)
(* (SUM_DIVISORS_FLOOR_LEMMA of Examples/mangoldt.ml), and                   *)
(* floor(floor x / m) = floor(x / m) (REAL_FLOOR_FLOOR_DIV).                 *)
(*                                                                           *)
(* KFREE_COUNT_MOBIUS: the number of the k-free n <= x is the sum over the   *)
(* n with 1 <= n <= x of the indicator of the k-free numbers, which is the   *)
(* sum of mu(d) over the d with d^k | n (KFREE_MOBIUS_SUM); such a d has     *)
(* 1 <= d and d^k <= n <= x (KFREE_DIVISOR_RANGE). Exchanging the two        *)
(* summations (SUM_SUM_RESTRICT), the sum is that of mu(d) times the number  *)
(* of the n with 1 <= n <= x that d^k divides, over the d >= 1 with          *)
(* d^k <= x, and that number is floor(x / d^k) (KFREE_COUNT_MULTIPLES).      *)
(* ------------------------------------------------------------------------- *)

let KFREE_RANGE_NUMSEG = prove
 (`!x. &0 <= x ==> ?N. floor x = &N /\ {n | 1 <= n /\ &n <= x} = 1..N`,
  GEN_TAC THEN DISCH_THEN(X_CHOOSE_TAC `N:num` o MATCH_MP FLOOR_POS) THEN
  EXISTS_TAC `N:num` THEN
  ASM_REWRITE_TAC[EXTENSION; IN_ELIM_THM; IN_NUMSEG] THEN
  ASM_SMT_TAC[REAL_LE_FLOOR; INTEGER_CLOSED; REAL_OF_NUM_LE]);;

let KFREE_COUNT_MULTIPLES = prove
 (`!x m. &0 <= x /\ 1 <= m
         ==> &(CARD {n | 1 <= n /\ &n <= x /\ m divides n}) = floor(x / &m)`,
  REPEAT STRIP_TAC THEN
  FIRST_X_ASSUM(X_CHOOSE_THEN `N:num` STRIP_ASSUME_TAC o
    MATCH_MP KFREE_RANGE_NUMSEG) THEN
  SUBGOAL_THEN
   `{n | 1 <= n /\ &n <= x /\ m divides n} = {n | n IN 1..N /\ m divides n}`
  SUBST1_TAC THENL
   [FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN
    REWRITE_TAC[IN_ELIM_THM; CONJ_ASSOC];
    ALL_TAC] THEN
  SIMP_TAC[CARD_EQ_SUM; FINITE_RESTRICT; FINITE_NUMSEG] THEN
  REWRITE_TAC[SUM_RESTRICT_SET] THEN
  ASM_SIMP_TAC[SUM_DIVISORS_FLOOR_LEMMA; LE_1] THEN
  ONCE_REWRITE_TAC[GSYM REAL_FLOOR_FLOOR_DIV] THEN
  ASM_REWRITE_TAC[FLOOR_NUM]);;

let KFREE_COUNT_MOBIUS = prove
 (`!k x. 1 <= k /\ &0 <= x
         ==> &(CARD {n | 1 <= n /\ &n <= x /\
                         (!m. m EXP k divides n ==> m = 1)}) =
             sum {d | 1 <= d /\ &d pow k <= x}
                 (\d. mobius d * floor(x / &d pow k))`,
  REPEAT STRIP_TAC THEN
  ASSUME_TAC(SPEC `x:real` FINITE_NUM_RANGE_LE) THEN
  SUBGOAL_THEN `FINITE {d | 1 <= d /\ &d pow k <= x}` ASSUME_TAC THENL
   [FIRST_ASSUM(MATCH_MP_TAC o MATCH_MP
     (REWRITE_RULE[IMP_CONJ] FINITE_SUBSET)) THEN
    REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN
    ASM_SMT_TAC[REAL_POW_MONO; REAL_POW_1; REAL_OF_NUM_LE];
    ALL_TAC] THEN
  TRANS_TAC EQ_TRANS
   `sum {n | 1 <= n /\ &n <= x}
        (\n. sum {d | d IN {d | 1 <= d /\ &d pow k <= x} /\
                      d EXP k divides n} (\d. mobius d))` THEN
  CONJ_TAC THENL
   [SUBGOAL_THEN
     `{n | 1 <= n /\ &n <= x /\ (!m. m EXP k divides n ==> m = 1)} =
      {n | n IN {n | 1 <= n /\ &n <= x} /\
           (!m. m EXP k divides n ==> m = 1)}`
    SUBST1_TAC THENL [REWRITE_TAC[IN_ELIM_THM; CONJ_ASSOC]; ALL_TAC] THEN
    ASM_SIMP_TAC[CARD_EQ_SUM; FINITE_RESTRICT] THEN
    GEN_REWRITE_TAC LAND_CONV [SUM_RESTRICT_SET] THEN
    MATCH_MP_TAC SUM_EQ THEN X_GEN_TAC `n:num` THEN
    REWRITE_TAC[IN_ELIM_THM] THEN STRIP_TAC THEN
    ASM_SIMP_TAC[GSYM KFREE_MOBIUS_SUM; ETA_AX] THEN
    AP_THM_TAC THEN AP_TERM_TAC THEN
    REWRITE_TAC[EXTENSION; IN_ELIM_THM; REAL_OF_NUM_POW] THEN
    ASM_SMT_TAC[KFREE_DIVISOR_RANGE; REAL_OF_NUM_LE];
    MP_TAC(ISPECL
     [`\(n:num) (d:num). d EXP k divides n`; `\(n:num) (d:num). mobius d`;
      `{n | 1 <= n /\ &n <= x}`; `{d | 1 <= d /\ &d pow k <= x}`]
     SUM_SUM_RESTRICT) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    MATCH_MP_TAC SUM_EQ THEN X_GEN_TAC `d:num` THEN
    DISCH_THEN(STRIP_ASSUME_TAC o REWRITE_RULE[IN_ELIM_THM]) THEN
    ASM_SIMP_TAC[SUM_CONST; FINITE_RESTRICT] THEN
    SUBGOAL_THEN `1 <= d EXP k` ASSUME_TAC THENL
     [ASM_SMT_TAC[EXP_EQ_0]; ALL_TAC] THEN
    REWRITE_TAC[IN_ELIM_THM; GSYM CONJ_ASSOC; REAL_OF_NUM_POW] THEN
    ASM_SIMP_TAC[KFREE_COUNT_MULTIPLES] THEN REWRITE_TAC[REAL_MUL_SYM]]);;

(* ------------------------------------------------------------------------- *)
(* The series of the mu(n) / n^k, for a natural number k >= 2.               *)
(*                                                                           *)
(* KFREE_MOBIUS_SERIES: its sum is 1 / zeta(k). This is                      *)
(* DIRICHLET_SERIES_MOBIUS of Multivariate/zeta.ml at s = k, where           *)
(* n^s = n^k for n >= 1 (CPOW_N) and zeta(k) is real (REAL_RIEMANN_ZETA).    *)
(*                                                                           *)
(* KFREE_MOBIUS_SERIES_BLOCK: if for every M >= N the sum of the             *)
(* mu(d) / d^k over N < d <= M is at most b in absolute value, then the sum  *)
(* over the d <= N differs from 1 / zeta(k) by at most b: as M grows, the    *)
(* sums over N < d <= M tend to 1 / zeta(k) minus the sum over the d <= N    *)
(* (REALLIM_UBOUND).                                                         *)
(* ------------------------------------------------------------------------- *)

let KFREE_MOBIUS_SERIES = prove
 (`!k. 2 <= k
       ==> ((\n. mobius n / &n pow k) real_sums
            inv(Re(riemann_zeta(Cx(&k))))) (from 1)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPEC `Cx(&k)` DIRICHLET_SERIES_MOBIUS) THEN
  REWRITE_TAC[RE_CX; REAL_OF_NUM_LT] THEN
  ANTS_TAC THENL [ASM_ARITH_TAC; DISCH_THEN(MP_TAC o CONJUNCT2)] THEN
  MP_TAC(SPEC `Cx(&k)` REAL_RIEMANN_ZETA) THEN
  REWRITE_TAC[REAL_CX] THEN GEN_REWRITE_TAC LAND_CONV [REAL] THEN
  DISCH_THEN(fun th ->
    GEN_REWRITE_TAC (LAND_CONV o LAND_CONV o RAND_CONV) [SYM th]) THEN
  REWRITE_TAC[REAL_SUMS_COMPLEX; o_DEF; CX_INV] THEN
  MATCH_MP_TAC(REWRITE_RULE[IMP_CONJ] SUMS_EQ) THEN
  REWRITE_TAC[IN_FROM] THEN X_GEN_TAC `n:num` THEN DISCH_TAC THEN
  ASM_SIMP_TAC[CPOW_N; CX_INJ; REAL_OF_NUM_EQ; LE_1] THEN
  REWRITE_TAC[CX_DIV; CX_POW]);;

let KFREE_MOBIUS_SERIES_BLOCK = prove
 (`!k N b. 2 <= k /\
           (!M. N <= M
                ==> abs(sum(N+1..M) (\d. mobius d / &d pow k)) <= b)
           ==> abs(sum(1..N) (\d. mobius d / &d pow k) -
                   inv(Re(riemann_zeta(Cx(&k))))) <= b`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP KFREE_MOBIUS_SERIES) THEN
  REWRITE_TAC[REAL_SERIES_FROM] THEN DISCH_TAC THEN
  ONCE_REWRITE_TAC[REAL_ABS_SUB] THEN
  MATCH_MP_TAC(ISPEC `sequentially` REALLIM_UBOUND) THEN
  EXISTS_TAC `\M. abs(sum(1..M) (\d. mobius d / &d pow k) -
                      sum(1..N) (\d. mobius d / &d pow k))` THEN
  REWRITE_TAC[TRIVIAL_LIMIT_SEQUENTIALLY; EVENTUALLY_SEQUENTIALLY] THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC REALLIM_ABS THEN MATCH_MP_TAC REALLIM_SUB THEN
    ASM_REWRITE_TAC[REALLIM_CONST];
    EXISTS_TAC `N:num` THEN X_GEN_TAC `M:num` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`\d. mobius d / &d pow k`; `1`; `N:num`; `M:num`]
      SUM_COMBINE_R) THEN
    ASM_REWRITE_TAC[ARITH_RULE `1 <= N + 1`] THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN
    REWRITE_TAC[REAL_ARITH `(a + b) - a:real = b`] THEN ASM_SIMP_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* The sums of the 1 / d^(k+1), for k >= 1, and the sum of the mu(d) / d^k   *)
(* over the d <= y.                                                          *)
(*                                                                           *)
(* KFREE_POWER_TAIL: for N >= 1 the sum of the 1 / d^(k+1) over N < d <= M   *)
(* is at most 1 / N^k. This is SUM_RPOW_TAIL of Sieve/dseries.ml at the      *)
(* exponent k, which has the bound 1 / (k N^k), with                         *)
(* d^(-(k+1)) = 1 / d^(k+1) (RPOW_NEG, RPOW_POW).                            *)
(*                                                                           *)
(* KFREE_MOBIUS_TAIL_ELEMENTARY: for k >= 2 and real y >= 1 the sum of the   *)
(* mu(d) / d^k over the d <= y differs from 1 / zeta(k) by at most           *)
(* 2 y / y^k. Let N = floor y, so that N <= y < N + 1, and k = j + 1. By     *)
(* KFREE_MOBIUS_SERIES_BLOCK and |mu(d)| <= 1 (REAL_ABS_MOBIUS) it is        *)
(* enough to bound the sum of the 1 / d^k over N < d <= M. Its first term    *)
(* is 1 / (N + 1)^k <= 1 / y^k, the others add up to at most                 *)
(* 1 / (N + 1)^j <= 1 / y^j (KFREE_POWER_TAIL), and                          *)
(* 1 / y^k + 1 / y^j = (1 + y) / y^k <= 2 y / y^k.                           *)
(* ------------------------------------------------------------------------- *)

let KFREE_POWER_TAIL = prove
 (`!k N M. 1 <= k /\ 1 <= N
           ==> sum(N+1..M) (\d. inv(&d pow (k + 1))) <= inv(&N pow k)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`N:num`; `M:num`; `&k`] SUM_RPOW_TAIL) THEN
  ASM_SIMP_TAC[REAL_OF_NUM_LT; LE_1; RPOW_NEG; REAL_OF_NUM_ADD; RPOW_POW] THEN
  MATCH_MP_TAC(REAL_ARITH `a <= b ==> s <= a ==> s <= b`) THEN
  ASM_SIMP_TAC[REAL_LE_LDIV_EQ; REAL_OF_NUM_LT; LE_1] THEN
  GEN_REWRITE_TAC LAND_CONV [GSYM REAL_MUL_RID] THEN
  MATCH_MP_TAC REAL_LE_LMUL THEN
  ASM_SIMP_TAC[REAL_LE_INV_EQ; REAL_POW_LE; REAL_POS; REAL_OF_NUM_LE]);;

let KFREE_MOBIUS_TAIL_ELEMENTARY = prove
 (`!k y. 2 <= k /\ &1 <= y
         ==> abs(sum {d | 1 <= d /\ &d <= y} (\d. mobius d / &d pow k) -
                 inv(Re(riemann_zeta(Cx(&k))))) <= &2 * y / y pow k`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPEC `y:real` KFREE_RANGE_NUMSEG) THEN
  ANTS_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `N:num`
   (CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC)) THEN
  MP_TAC(SPEC `y:real` FLOOR) THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MATCH_MP_TAC KFREE_MOBIUS_SERIES_BLOCK THEN ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `M:num` THEN DISCH_TAC THEN
  TRANS_TAC REAL_LE_TRANS `sum(N+1..M) (\d. inv(&d pow k))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC SUM_ABS_LE THEN REWRITE_TAC[FINITE_NUMSEG] THEN
    X_GEN_TAC `d:num` THEN DISCH_TAC THEN
    REWRITE_TAC[real_div; REAL_ABS_MUL; REAL_ABS_INV; REAL_ABS_POW;
                REAL_ABS_NUM] THEN
    GEN_REWRITE_TAC RAND_CONV [GSYM REAL_MUL_LID] THEN
    MATCH_MP_TAC REAL_LE_RMUL THEN
    SIMP_TAC[REAL_ABS_MOBIUS; REAL_LE_INV_EQ; REAL_POW_LE; REAL_POS];
    ALL_TAC] THEN
  SUBGOAL_THEN `?j. k = j + 1 /\ 1 <= j`
   (X_CHOOSE_THEN `j:num` (CONJUNCTS_THEN2 SUBST_ALL_TAC ASSUME_TAC))
  THENL [EXISTS_TAC `k - 1` THEN ASM_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN
   `&0 < y pow j /\ &0 < y pow (j + 1) /\
    y pow j <= &(N + 1) pow j /\ y pow (j + 1) <= &(N + 1) pow (j + 1)`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[GSYM REAL_OF_NUM_ADD] THEN
    ASM_SMT_TAC[REAL_POW_LT; REAL_POW_LE2];
    ALL_TAC] THEN
  TRANS_TAC REAL_LE_TRANS `inv(y pow (j + 1)) + inv(y pow j)` THEN
  CONJ_TAC THENL
   [ASM_CASES_TAC `M < N + 1` THENL
     [ASM_SIMP_TAC[SUM_TRIV_NUMSEG] THEN MATCH_MP_TAC REAL_LE_ADD THEN
      ASM_SIMP_TAC[REAL_LE_INV_EQ; REAL_LT_IMP_LE];
      ALL_TAC] THEN
    ASM_SIMP_TAC[SUM_CLAUSES_LEFT; ARITH_RULE
     `~(M < N + 1) ==> N + 1 <= M`] THEN
    MATCH_MP_TAC REAL_LE_ADD2 THEN CONJ_TAC THENL
     [MATCH_MP_TAC REAL_LE_INV2 THEN ASM_REWRITE_TAC[];
      TRANS_TAC REAL_LE_TRANS `inv(&(N + 1) pow j)` THEN CONJ_TAC THENL
       [MATCH_MP_TAC KFREE_POWER_TAIL THEN ASM_REWRITE_TAC[] THEN ARITH_TAC;
        MATCH_MP_TAC REAL_LE_INV2 THEN ASM_REWRITE_TAC[]]];
    REWRITE_TAC[REAL_POW_ADD; REAL_POW_1] THEN
    ASM_SIMP_TAC[REAL_LE_DIV2_EQ; REAL_LT_MUL;
     REAL_ARITH `&1 <= y ==> &0 < y`; REAL_ARITH `a * b / c = (a * b) / c`;
     REAL_FIELD `&0 < Y /\ &1 <= y
                 ==> inv(Y * y) + inv Y = (&1 + y) / (Y * y)`] THEN
    ASM_REAL_ARITH_TAC]);;

(* ------------------------------------------------------------------------- *)
(* The number of the k-free numbers up to x, for k >= 2 and x >= 1.          *)
(*                                                                           *)
(* KFREE_FLOOR_SUM: for real x and y >= 0 the sum of the                     *)
(* mu(d) floor(x / d^k) over the d with 1 <= d <= y differs from x times     *)
(* the sum of the mu(d) / d^k over these d by at most y. For floor(u)        *)
(* differs from u by at most 1 (FLOOR) and |mu(d)| <= 1 (REAL_ABS_MOBIUS),   *)
(* so the difference is at most the number of these d, which is at most y    *)
(* (CARD_NUM_LE_REAL of Sieve/nt.ml).                                        *)
(*                                                                           *)
(* KFREE_COUNT_ELEMENTARY: the number of the k-free numbers up to x differs  *)
(* from x / zeta(k) by at most 3 x^(1/k). Let y = x^(1/k), so that y >= 1,   *)
(* y^k = x, and d^k <= x says d <= y. By KFREE_COUNT_MOBIUS and              *)
(* KFREE_FLOOR_SUM the count differs from x times the sum of the             *)
(* mu(d) / d^k over the d <= y by at most y, and x times that sum differs    *)
(* from x / zeta(k) by at most x (2 y / x) = 2 y                             *)
(* (KFREE_MOBIUS_TAIL_ELEMENTARY).                                           *)
(* ------------------------------------------------------------------------- *)

let KFREE_FLOOR_SUM = prove
 (`!k x y. &0 <= y
           ==> abs(sum {d | 1 <= d /\ &d <= y}
                       (\d. mobius d * floor(x / &d pow k)) -
                   x * sum {d | 1 <= d /\ &d <= y}
                           (\d. mobius d / &d pow k)) <= y`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[GSYM SUM_LMUL] THEN
  SIMP_TAC[GSYM SUM_SUB; FINITE_NUM_RANGE_LE] THEN
  TRANS_TAC REAL_LE_TRANS `&(CARD {d | 1 <= d /\ &d <= y}) * &1` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC SUM_ABS_BOUND THEN REWRITE_TAC[FINITE_NUM_RANGE_LE] THEN
    X_GEN_TAC `d:num` THEN DISCH_TAC THEN
    REWRITE_TAC[REAL_ARITH `m * f - x * m / p = m * (f - x / p)`;
                REAL_ABS_MUL] THEN
    GEN_REWRITE_TAC RAND_CONV [GSYM REAL_MUL_LID] THEN
    MATCH_MP_TAC REAL_LE_MUL2 THEN
    REWRITE_TAC[REAL_ABS_POS; REAL_ABS_MOBIUS] THEN
    MP_TAC(SPEC `x / &d pow k` FLOOR) THEN REAL_ARITH_TAC;
    ASM_SIMP_TAC[REAL_MUL_RID; CARD_NUM_LE_REAL]]);;

let KFREE_COUNT_ELEMENTARY = prove
 (`!k. 2 <= k
       ==> !x. &1 <= x
               ==> abs(&(CARD {n | 1 <= n /\ &n <= x /\
                                   (!m. m EXP k divides n ==> m = 1)}) -
                       x / Re(riemann_zeta(Cx(&k))))
                   <= &3 * x rpow (inv(&k))`,
  REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[KFREE_COUNT_MOBIUS; ARITH_RULE `2 <= k ==> 1 <= k`;
               REAL_ARITH `&1 <= x ==> &0 <= x`] THEN
  ABBREV_TAC `y = x rpow (inv(&k))` THEN
  SUBGOAL_THEN `&1 <= y /\ y pow k = x` STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "y" THEN CONJ_TAC THENL
     [MATCH_MP_TAC RPOW_LE_1 THEN ASM_REWRITE_TAC[REAL_LE_INV_EQ; REAL_POS];
      REWRITE_TAC[GSYM RPOW_POW] THEN
      ASM_SIMP_TAC[RPOW_RPOW; REAL_ARITH `&1 <= x ==> &0 <= x`;
                   REAL_MUL_LINV; REAL_OF_NUM_EQ;
                   ARITH_RULE `2 <= k ==> ~(k = 0)`] THEN
      REWRITE_TAC[RPOW_POW; REAL_POW_1]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `{d | 1 <= d /\ &d pow k <= x} = {d | 1 <= d /\ &d <= y}`
  SUBST1_TAC THENL
   [REWRITE_TAC[EXTENSION; IN_ELIM_THM] THEN
    ASM_SMT_TAC[REAL_POW_LE2_REV; REAL_POW_LE2; REAL_POS];
    ALL_TAC] THEN
  MATCH_MP_TAC(REAL_ARITH
   `!p. abs(q - p) <= y /\ abs(p - z) <= &2 * y ==> abs(q - z) <= &3 * y`) THEN
  EXISTS_TAC `x * sum {d | 1 <= d /\ &d <= y} (\d. mobius d / &d pow k)` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC KFREE_FLOOR_SUM THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  REWRITE_TAC[REAL_ARITH `x * p - x / z = x * (p - inv z)`; REAL_ABS_MUL] THEN
  MP_TAC(SPECL [`k:num`; `y:real`] KFREE_MOBIUS_TAIL_ELEMENTARY) THEN
  ASM_SIMP_TAC[REAL_ARITH `a * b / c = (a * b) / c`; REAL_LE_RDIV_EQ;
               REAL_ARITH `&1 <= x ==> &0 < x /\ abs x = x`] THEN
  REAL_ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* The squarefree numbers: k = 2.                                            *)
(*                                                                           *)
(* SQUAREFREE_KFREE_RANGE: the squarefree n with n <= x are the n >= 1 with  *)
(* n <= x that no square m^2 with m other than 1 divides: this is the        *)
(* definition of squarefree, and 0 is not squarefree (SQUAREFREE_0).         *)
(*                                                                           *)
(* SQUAREFREE_ZETA_2: x / zeta(2) = (6 / pi^2) x, by RIEMANN_ZETA_2.         *)
(*                                                                           *)
(* SQUAREFREE_COUNT_ELEMENTARY: KFREE_COUNT_ELEMENTARY at k = 2, with        *)
(* x^(1/2) = sqrt x (RPOW_SQRT).                                             *)
(*                                                                           *)
(* SQUAREFREE_DENSITY: at x = N >= 1, divided by N, the proportion of the    *)
(* squarefree numbers among 1, ..., N differs from 6 / pi^2 by at most       *)
(* 3 sqrt(N) / N = 3 sqrt(1 / N) (SQRT_INV, REAL_DIV_SQRT), and sqrt(1 / N)  *)
(* tends to sqrt 0 = 0 (REALLIM_1_OVER_N, REAL_CONTINUOUS_AT_SQRT).          *)
(* ------------------------------------------------------------------------- *)

let SQUAREFREE_KFREE_RANGE = prove
 (`!x. {n | squarefree n /\ &n <= x} =
       {n | 1 <= n /\ &n <= x /\ (!m. m EXP 2 divides n ==> m = 1)}`,
  REWRITE_TAC[EXTENSION; IN_ELIM_THM; GSYM squarefree] THEN
  MESON_TAC[SQUAREFREE_0; ARITH_RULE `1 <= n <=> ~(n = 0)`]);;

let SQUAREFREE_ZETA_2 = prove
 (`!x. x / Re(riemann_zeta(Cx(&2))) = &6 / pi pow 2 * x`,
  GEN_TAC THEN REWRITE_TAC[RIEMANN_ZETA_2; RE_CX] THEN
  MP_TAC PI_POS THEN CONV_TAC REAL_FIELD);;

let SQUAREFREE_COUNT_ELEMENTARY = prove
 (`!x. &1 <= x
       ==> abs(&(CARD {n | squarefree n /\ &n <= x}) - &6 / pi pow 2 * x)
           <= &3 * sqrt x`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPEC `x:real`
   (MATCH_MP KFREE_COUNT_ELEMENTARY (ARITH_RULE `2 <= 2`))) THEN
  ASM_REWRITE_TAC[GSYM SQUAREFREE_KFREE_RANGE; SQUAREFREE_ZETA_2] THEN
  REWRITE_TAC[REAL_ARITH `inv(&2) = &1 / &2`] THEN
  ASM_SIMP_TAC[RPOW_SQRT; REAL_ARITH `&1 <= x ==> &0 <= x`]);;

let SQUAREFREE_DENSITY = prove
 (`((\N. &(CARD {n | squarefree n /\ n <= N}) / &N) ---> &6 / pi pow 2)
   sequentially`,
  ONCE_REWRITE_TAC[REALLIM_NULL] THEN
  MATCH_MP_TAC REALLIM_NULL_COMPARISON THEN
  EXISTS_TAC `\N. &3 * sqrt(inv(&N))` THEN CONJ_TAC THENL
   [REWRITE_TAC[EVENTUALLY_SEQUENTIALLY] THEN EXISTS_TAC `1` THEN
    X_GEN_TAC `N:num` THEN DISCH_TAC THEN
    MP_TAC(SPEC `&N` SQUAREFREE_COUNT_ELEMENTARY) THEN
    ASM_REWRITE_TAC[REAL_OF_NUM_LE] THEN DISCH_TAC THEN
    SUBGOAL_THEN `&0 < &N` ASSUME_TAC THENL
     [REWRITE_TAC[REAL_OF_NUM_LT] THEN ASM_ARITH_TAC; ALL_TAC] THEN
    ASM_SIMP_TAC[REAL_FIELD `&0 < n ==> c / n - l = (c - l * n) / n`;
                 REAL_ABS_DIV; REAL_ABS_NUM; REAL_LE_LDIV_EQ] THEN
    SUBGOAL_THEN `(&3 * sqrt(inv(&N))) * &N = &3 * sqrt(&N)`
    SUBST1_TAC THENL
     [REWRITE_TAC[SQRT_INV; REAL_ARITH `(a * inv s) * n = a * n / s`] THEN
      SIMP_TAC[REAL_DIV_SQRT; REAL_POS];
      ASM_REWRITE_TAC[]];
    MATCH_MP_TAC REALLIM_NULL_LMUL THEN
    MP_TAC(ISPECL [`sqrt`; `sequentially`; `\n. inv(&n)`; `&0`]
      REALLIM_REAL_CONTINUOUS_FUNCTION) THEN
    REWRITE_TAC[REAL_CONTINUOUS_AT_SQRT; REALLIM_1_OVER_N; SQRT_0]]);;

prioritize_real();;
prioritize_num();;
