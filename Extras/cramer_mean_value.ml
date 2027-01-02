(* ========================================================================= *)
(* Cramer's mean value theorem: by the Riemann hypothesis, psi(x) - x has    *)
(* the size of sqrt x in mean square.                                        *)
(*                                                                           *)
(*   CRAMER_MEAN_VALUE                                                       *)
(*     |- ?C. !X. &2 <= X                                                    *)
(*                ==> (\x. (sum {n | 1 <= n /\ &n <= x} mangoldt - x) pow 2) *)
(*                    real_integrable_on real_interval[X,&2 * X] /\          *)
(*                    real_integral (real_interval[X,&2 * X])                *)
(*                      (\x. (sum {n | 1 <= n /\ &n <= x} mangoldt - x)      *)
(*                           pow 2)                                          *)
(*                    <= C * X pow 2                                         *)
(*                                                                           *)
(* In the usual notation. The sum is Chebyshev's function psi(x), the sum of *)
(* the von Mangoldt function Lambda(n) (mangoldt, Examples/mangoldt.ml of    *)
(* HOL Light) over the n <= x. There is a constant C such that for every     *)
(* X >= 2                                                                    *)
(*   the function (psi(x) - x)^2 is integrable over the interval [X, 2 X],   *)
(*   and its integral over [X, 2 X] is at most C X^2.                        *)
(* So the mean of (psi(x) - x)^2 over [X, 2 X] is at most C X: in mean       *)
(* square psi(x) - x has the size of sqrt x, where von Koch's theorem        *)
(* (VON_KOCH_PSI, Extras/von_koch_contour.ml) gives sqrt(x) log^2 x at every *)
(* point.                                                                    *)
(*                                                                           *)
(* This is the mean value theorem of H. Cramer ("Ein Mittelwertsatz in der   *)
(* Primzahltheorie", Mathematische Zeitschrift 12 (1922), 147-153), a        *)
(* consequence of the Riemann hypothesis: see H. L. Montgomery and R. C.     *)
(* Vaughan, Multiplicative number theory I, chapter 13. The classical theory *)
(* has more than the bound: the value of a mean of (psi(x) - x)^2 / x, a sum *)
(* over the zeros of zeta. No such value is proved here, and the constant C  *)
(* is only said to exist.                                                    *)
(*                                                                           *)
(* The Riemann hypothesis is a theorem of this repository                    *)
(* (RH_MAIN_RIEMANN_HYPOTHESIS, RH/riemann_hypothesis.ml), so the statement  *)
(* has no hypothesis. The proof uses it through the explicit formula of      *)
(* Extras/von_koch_contour.ml and through Extras/zero_pair_sums.ml: the      *)
(* zeros of zeta in the critical strip are the points 1/2 + i g. In the      *)
(* statement:                                                                *)
(*                                                                           *)
(* - mangoldt is the von Mangoldt function, and the set of the n with        *)
(*   1 <= n <= x is finite (FINITE_NUM_RANGE_LE, Sieve/nt.ml of HOL Light).  *)
(* - real_integrable_on and real_integral are the integral of                *)
(*   Multivariate/realanalysis.ml of HOL Light (the gauge integral on the    *)
(*   real line). The first conjunct says that the integral exists: psi is a  *)
(*   step function.                                                          *)
(*                                                                           *)
(* Notation. Lambda is mangoldt; P(y) is the sum of Lambda(n) (y - n) over   *)
(* the n <= y, so that P(x + 1) - P(x) is the sum of Lambda(n) against the   *)
(* weight that is 1 up to x and falls linearly to 0 at x + 1.                *)
(* Z(s) = (s - 1) zeta(s) is the entire function rh_zeta_continuation        *)
(* (RH/rh_rational.ml), and m(rho) = rh_primes_zeta_order rho is the order   *)
(* of a zero rho of Z (RH/rh_primes_zeta.ml). D(x,s) = vk_kernel x s is the  *)
(* kernel ((x + 1)^(s + 1) - x^(s + 1)) / (s (s + 1)) of that weight         *)
(* (Extras/von_koch_contour.ml). An ordinate is a real number g with         *)
(* zeta(1/2 + i g) = 0, and m(g) is the order of zeta at 1/2 + i g, the      *)
(* least k such that the k-th derivative of zeta at that point is not 0.     *)
(*                                                                           *)
(* The proof, in the order of the file.                                      *)
(* - The trapezoid weight. P(x + 1) - P(x) differs from psi(x) by one term,  *)
(*   which is at most log(x + 1) (CM_TRAPEZOID_AVERAGE).                     *)
(* - The explicit formula. VK_EXPLICIT_ZEROS of Extras/von_koch_contour.ml,  *)
(*   for x >= 1 and a height Th >= 6 with no zero of Z on the upper side of  *)
(*   the rectangle [9/20, 2] x [-Th, Th] and |Z'/Z| <= B there:              *)
(*       |P(x + 1) - P(x) - (x + 1/2)                                        *)
(*        + (sum of m(rho) D(x,rho) over the zeros rho, |Im rho| < Th)|      *)
(*         <= 768 (x + 1)^3 / Th + 8 (B + 1) (x + 1)^3 / Th^2                *)
(*            + |integral over the left side|.                               *)
(*   For X >= 2 one height Th between (2 X + 1)^4 and (2 X + 1)^4 + 1        *)
(*   serves all x in [X, 2 X]: the right side is then at most C1 sqrt x      *)
(*   (CM_EXPLICIT_AVERAGE, with VK_XI_LD_GOOD_HEIGHT of                      *)
(*   Extras/von_koch_zeta.ml for the height and VK_LEFT_EDGE for the left    *)
(*   side, which is at most C (x + 1)^(9/20) log^2 Th).                      *)
(* - The kernel is an average of powers. For x > 0 and Re z > 0,             *)
(*   z D(x,z) is the integral of u^z over the segment from x to x + 1        *)
(*   (CM_KERNEL_PATH_INTEGRAL; a path integral over such a segment is the    *)
(*   integral over the interval [x, x + 1], CM_UNIT_SEGMENT_INTEGRAL). So    *)
(*   the sum over the zeros of the explicit formula is the integral over     *)
(*   that segment of                                                         *)
(*       U(u) = sum of m(g) u^(1/2 + i g) / (1/2 + i g), |g| < Th,           *)
(*   the function cm_zero_sum Th (CM_ZERO_SUM_AVERAGE): the zeros of Z in    *)
(*   the half-plane Re s > 0 are the points 1/2 + i g, and a sum over them   *)
(*   is a sum over the ordinates (CM_ZERO_SUM_ORDINATES of                   *)
(*   Extras/zero_pair_sums.ml).                                              *)
(* - The inequality of Cauchy and Schwarz on an interval: the square of the  *)
(*   absolute value of the integral of f over [a,b] is at most b - a times   *)
(*   the integral of |f|^2 over [a,b] (CM_SEGMENT_SQUARE, from HOELDER_BOUND *)
(*   of Multivariate/lpspaces.ml of HOL Light). It is used for the segment   *)
(*   from x to x + 1, where b - a = 1.                                       *)
(* - The integral of the averages. For a function q without negative         *)
(*   values and a window of length h >= 0, the integral over x in [a,b] of   *)
(*   the integral of q over [x, x + h] is at most h times the integral of q  *)
(*   over [a, b + h] (CM_MOVING_AVERAGE; by primitives, with no theorem on   *)
(*   double integrals). It is used with h = 1.                               *)
(* - The mean square of U. For 0 < X <= Y the integral of |U(y)|^2 over      *)
(*   [X,Y] is at most C2 Y^2, whatever the height Th                         *)
(*   (CM_ZERO_SUM_MEAN_SQUARE): by CM_MEAN_SQUARE of                         *)
(*   Extras/zero_pair_sums.ml it is at most 24 Y^2 times the sum over the    *)
(*   pairs of ordinates g, h of                                              *)
(*       m(g) m(h) / (|1/2 + i g| |1/2 + i h| (1 + |g - h|)^2),              *)
(*   each term is at most the term with 1 + |g - h| in the place of its      *)
(*   square, and the sums of these are bounded (CM_ZERO_PAIRS_SUBSET of      *)
(*   that file).                                                             *)
(* - The theorem. Let X >= 2 and X <= x <= 2 X, and let s be the sum over    *)
(*   the zeros. Then                                                         *)
(*       |psi(x) - x| <= |s| + C1 sqrt x + log(x + 1) + 1/2                  *)
(*                    <= |s| + (|C1| + 5) sqrt x                             *)
(*   (CM_SQRT_BOUNDS), and |s|^2 is at most the integral of |U|^2 over       *)
(*   [x, x + 1]. So                                                          *)
(*       (psi(x) - x)^2 <= 2 (integral of |U|^2 over [x, x + 1])             *)
(*                         + 4 (|C1| + 5)^2 X,                               *)
(*   and the integral over [X, 2 X] of the right side is at most             *)
(*       2 (integral of |U|^2 over [X, 2 X + 1]) + 4 (|C1| + 5)^2 X^2        *)
(*         <= (18 |C2| + 4 (|C1| + 5)^2) X^2.                                *)
(*   The left side is integrable (CM_PSI_SQUARE_INTEGRABLE): psi and x do    *)
(*   not decrease (CM_PSI_MONOTONE), and the square of the difference of     *)
(*   two such functions is integrable (CM_MONOTONE_SQUARE_INTEGRABLE).       *)
(*                                                                           *)
(* Lemmas:                                                                   *)
(*   CM_SQRT_BOUNDS            for x >= 1: sqrt x >= 1,                      *)
(*                             sqrt(x + 1) <= 2 sqrt x and                   *)
(*                             log(x + 1) <= 4 sqrt x                        *)
(*   CM_TRAPEZOID_AVERAGE      |P(x + 1) - P(x) - psi(x)| <= log(x + 1)      *)
(*   CM_EXPLICIT_AVERAGE       the explicit formula with one height for      *)
(*                             the interval [X, 2 X] and the error           *)
(*                             C sqrt x                                      *)
(*   CM_UNIT_SEGMENT_INTEGRAL  a path integral over the segment from a to    *)
(*                             a + 1 of the real axis is the integral over   *)
(*                             the interval [a, a + 1]                       *)
(*   CM_KERNEL_PATH_INTEGRAL   z D(x,z) is the integral of u^z over the      *)
(*                             segment from x to x + 1                       *)
(*   CM_SEGMENT_SQUARE         the inequality of Cauchy and Schwarz on an    *)
(*                             interval [a,b]                                *)
(*   CM_MOVING_AVERAGE         the integral over [a,b] of the integrals      *)
(*                             over [x, x + h] is at most h times the        *)
(*                             integral over [a, b + h]                      *)
(*   CM_ZERO_SUM_AVERAGE       the sum over the zeros of the explicit        *)
(*                             formula is the integral of cm_zero_sum Th     *)
(*                             over the segment from x to x + 1              *)
(*   CM_ZERO_SUM_MEAN_SQUARE   the integral of |cm_zero_sum Th y|^2 over     *)
(*                             [X,Y] is at most C Y^2                        *)
(*   CM_PSI_MONOTONE           psi does not decrease                         *)
(*   CM_MONOTONE_SQUARE_INTEGRABLE                                           *)
(*                             the square of the difference of two           *)
(*                             functions that do not decrease is integrable  *)
(*                             over every interval                           *)
(*   CM_PSI_SQUARE_INTEGRABLE  (psi(x) - x)^2 is integrable over every       *)
(*                             interval                                      *)
(* CM_SEGMENT_SQUARE and CM_MOVING_AVERAGE in these general forms,           *)
(* CM_PSI_MONOTONE and CM_MONOTONE_SQUARE_INTEGRABLE are also cited by       *)
(* Extras/selberg_mean_square.ml.                                            *)
(*                                                                           *)
(* Needs: Extras/zero_pair_sums.ml (CM_POWER_INTEGRAL,                       *)
(* CM_ZERO_SUM_ORDINATES, CM_ORDINATES_FINITE, CM_MEAN_SQUARE_INTEGRABLE,    *)
(* CM_MEAN_SQUARE, CM_ZERO_PAIRS_SUBSET) and, in its load,                   *)
(* Extras/von_koch_contour.ml (vk_kernel, VK_TRAPEZOID_SERIES,               *)
(* VK_EXPLICIT_ZEROS, VK_LEFT_EDGE, VK_LOG_LE, VK_EXP_HALF_LOG),             *)
(* Extras/von_koch_zeta.ml (VK_XI_LD_GOOD_HEIGHT), RH/rh_primes_zeta.ml      *)
(* (rh_primes_zeta_order) and RH/rh_rational.ml (rh_zeta_continuation);      *)
(* Extras/log_power_bound.ml (LOG_POW_LE_RPOW), which stands on HOL Light's  *)
(* library alone. Of HOL Light, all in that load: ANT/algmisc.ml             *)
(* (REAL_LE_LMUL_ABS), Sieve/nt.ml (MANGOLDT_LE_LOG, FINITE_NUM_RANGE_LE,    *)
(* LOG_POW_LE_SQRT), Examples/mangoldt.ml                                    *)
(* (mangoldt, MANGOLDT_POS_LE), Multivariate/cauchy.ml (path integrals:      *)
(* HAS_PATH_INTEGRAL_LINEPATH, LINEPATH_CX, HAS_PATH_INTEGRAL_VSUM,          *)
(* HAS_PATH_INTEGRAL_COMPLEX_LMUL),                                          *)
(* Multivariate/realanalysis.ml (REAL_INTEGRAL, REAL_INTEGRAL_COMBINE,       *)
(* REAL_INDEFINITE_INTEGRAL_CONTINUOUS_RIGHT,                                *)
(* REAL_INTEGRAL_HAS_REAL_DERIVATIVE, REAL_FUNDAMENTAL_THEOREM_OF_CALCULUS,  *)
(* REAL_DIFF_CHAIN_WITHIN, REAL_INTEGRAL_POS, REAL_INTEGRAL_UBOUND,          *)
(* HAS_REAL_INTEGRAL_LE, REAL_INTEGRABLE_INCREASING,                         *)
(* REAL_INTEGRABLE_INCREASING_PRODUCT), Multivariate/lpspaces.ml             *)
(* (HOELDER_BOUND), Multivariate/measure.ml (MEASURE_INTERVAL_1,             *)
(* INTEGRABLE_IMP_MEASURABLE), Multivariate/integration.ml                   *)
(* (HAS_INTEGRAL_TRANSLATION), Multivariate/topology.ml                      *)
(* (INTERVAL_TRANSLATION), Multivariate/transcendentals.ml (log with         *)
(* LOG_POS, LOG_LT_X and LOG_MONO_LE_IMP; rpow, RPOW_POW) and the core       *)
(* (REAL_LE_LSQRT, REAL_LE_RSQRT, SQRT_POW_2, REAL_POW_LE2,                  *)
(* REAL_POW_MONO_INV, SUM_SUBSET_SIMPLE, SUM_LE).                            *)
(* Priority: real.                                                           *)
(* ========================================================================= *)

type_invention_error := false;;
needs "Extras/zero_pair_sums.ml";;
type_invention_error := false;;
needs "Extras/von_koch_contour.ml";;
type_invention_error := false;;
needs "Extras/von_koch_zeta.ml";;
type_invention_error := false;;
needs "RH/rh_primes_zeta.ml";;
type_invention_error := false;;
needs "RH/rh_rational.ml";;
type_invention_error := false;;
needs "Extras/log_power_bound.ml";;
type_invention_error := false;;
needs "Examples/mangoldt.ml";;
type_invention_error := false;;
needs "ANT/algmisc.ml";;
type_invention_error := false;;
needs "Sieve/nt.ml";;
type_invention_error := false;;
needs "Multivariate/topology.ml";;
type_invention_error := false;;
needs "Multivariate/integration.ml";;
type_invention_error := false;;
needs "Multivariate/measure.ml";;
type_invention_error := false;;
needs "Multivariate/transcendentals.ml";;
type_invention_error := false;;
needs "Multivariate/realanalysis.ml";;
type_invention_error := false;;
needs "Multivariate/cauchy.ml";;
type_invention_error := false;;
needs "Multivariate/lpspaces.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* Square roots and a logarithm. For x >= 1: sqrt x >= 1;                    *)
(* sqrt(x + 1) <= 2 sqrt x, as x + 1 <= 4 x; and                             *)
(* log(x + 1) <= 2 sqrt(x + 1) (LOG_POW_LE_SQRT of Sieve/nt.ml of HOL Light  *)
(* with the exponent 1).                                                     *)
(* ------------------------------------------------------------------------- *)

let CM_SQRT_BOUNDS = prove
 (`!x. &1 <= x
       ==> &1 <= sqrt x /\ sqrt(x + &1) <= &2 * sqrt x /\
           log(x + &1) <= &4 * sqrt x`,
  GEN_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN `&1 <= sqrt x` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_LE_RSQRT THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `sqrt(x + &1) <= &2 * sqrt x` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_LE_LSQRT THEN
    ASM_SIMP_TAC[REAL_POW_MUL; SQRT_POW_2;
                 REAL_ARITH `&1 <= x ==> &0 <= x`] THEN
    ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN MP_TAC(SPECL [`1`; `x + &1`] LOG_POW_LE_SQRT) THEN
  REWRITE_TAC[REAL_POW_1] THEN ASM_REAL_ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* The trapezoid weight and psi. Let P(y) be the sum of Lambda(n) (y - n)    *)
(* over the n <= y. By VK_TRAPEZOID_SERIES of Extras/von_koch_contour.ml,    *)
(* P(x + 1) - P(x) is psi(x) and the term Lambda(m + 1) (x - m), where m is  *)
(* the integer part of x; and 0 <= Lambda(m + 1) <= log(m + 1) <= log(x + 1) *)
(* (MANGOLDT_LE_LOG), 0 <= x - m < 1.                                        *)
(* ------------------------------------------------------------------------- *)

let CM_TRAPEZOID_AVERAGE = prove
 (`!x. &1 <= x
       ==> abs((sum {n | 1 <= n /\ &n <= x + &1}
                    (\n. mangoldt n * ((x + &1) - &n)) -
                sum {n | 1 <= n /\ &n <= x} (\n. mangoldt n * (x - &n))) -
               sum {n | 1 <= n /\ &n <= x} mangoldt)
           <= log(x + &1)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`\n:num. Cx(mangoldt n)`; `x:real`] VK_TRAPEZOID_SERIES) THEN
  ASM_REWRITE_TAC[GSYM CX_MUL; VSUM_CX; GSYM CX_SUB; GSYM CX_ADD; CX_INJ;
                  ETA_AX] THEN
  DISCH_THEN(X_CHOOSE_THEN `m:num` STRIP_ASSUME_TAC) THEN
  ASM_REWRITE_TAC[REAL_ARITH `(a + b) - a:real = b`; REAL_ABS_MUL] THEN
  SUBGOAL_THEN `&0 <= mangoldt(m + 1) /\ mangoldt(m + 1) <= log(x + &1)`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[MANGOLDT_POS_LE] THEN
    TRANS_TAC REAL_LE_TRANS `log(&(m + 1))` THEN
    SIMP_TAC[MANGOLDT_LE_LOG; ADD_EQ_0; ARITH] THEN
    MATCH_MP_TAC LOG_MONO_LE_IMP THEN
    REWRITE_TAC[GSYM REAL_OF_NUM_ADD] THEN ASM_REAL_ARITH_TAC;
    MP_TAC(ISPECL [`abs(mangoldt(m + 1))`; `log(x + &1)`; `abs(x - &m)`; `&1`]
      REAL_LE_MUL2) THEN
    ASM_REAL_ARITH_TAC]);;

(* ------------------------------------------------------------------------- *)
(* The explicit formula with one height for the interval [X, 2 X]. Let       *)
(* X >= 2 and w = 2 X + 1 >= 5. VK_XI_LD_GOOD_HEIGHT of                      *)
(* Extras/von_koch_zeta.ml gives a height Th between w^4 and w^4 + 1 with    *)
(* no zero of Z on the upper side of the rectangle and |Z'/Z| <= B there,    *)
(* B = C1 log^2(w^4 + 2); and Th >= 625. For X <= x <= 2 X the three terms   *)
(* on the right of VK_EXPLICIT_ZEROS are then at most multiples of sqrt x:   *)
(* - (x + 1)^3 <= w^3 <= Th, so the first term is at most 768;               *)
(* - log(w^4 + 2) <= 5 log w <= 5 w, as w^4 + 2 <= w^5 (VK_LOG_LE), so       *)
(*   B + 1 <= (25 |C1| + 1) Th, and (B + 1) (x + 1)^3 / Th^2 is at most      *)
(*   25 |C1| + 1;                                                            *)
(* - the integral over the left side is at most C2 E log^2 Th with           *)
(*   E = (x + 1)^(9/20) (VK_LEFT_EDGE). With l = log(x + 1),                 *)
(*   log Th <= 5 log w <= 10 l, as Th <= w^5 and w <= (x + 1)^2; and         *)
(*   l^2 <= 1600 (x + 1)^(1/20) (LOG_POW_LE_RPOW of                          *)
(*   Extras/log_power_bound.ml), so that                                     *)
(*   E log^2 Th <= 160000 sqrt(x + 1) <= 320000 sqrt x.                      *)
(* ------------------------------------------------------------------------- *)

let CM_EXPLICIT_AVERAGE = prove
 (`?C. !X. &2 <= X
           ==> ?Th. !x. X <= x /\ x <= &2 * X
                        ==> norm((vsum {n | 1 <= n /\ &n <= x + &1}
                                       (\n. Cx(mangoldt n) *
                                            Cx((x + &1) - &n)) -
                                  vsum {n | 1 <= n /\ &n <= x}
                                       (\n. Cx(mangoldt n) * Cx(x - &n))) -
                                 Cx(x + &1 / &2) +
                                 vsum {z | rh_zeta_continuation z = Cx(&0) /\
                                           &0 < Re z /\ abs(Im z) < Th}
                                      (\z. Cx(&(rh_primes_zeta_order z)) *
                                           vk_kernel x z))
                            <= C * sqrt x`,
  X_CHOOSE_THEN `C1:real` (LABEL_TAC "height") VK_XI_LD_GOOD_HEIGHT THEN
  X_CHOOSE_THEN `C2:real` (LABEL_TAC "left") VK_LEFT_EDGE THEN
  EXISTS_TAC `&768 + &8 * (&25 * abs C1 + &1) + &320000 * abs C2` THEN
  X_GEN_TAC `X:real` THEN DISCH_TAC THEN
  ABBREV_TAC `w = &2 * X + &1` THEN
  SUBGOAL_THEN
   `&5 <= w /\ &625 <= w pow 4 /\ w pow 2 <= w pow 4 /\
    w pow 3 <= w pow 4 /\ w pow 4 + &2 <= w pow 5`
  STRIP_ASSUME_TAC THENL
   [MATCH_MP_TAC(TAUT `a /\ (a ==> b) ==> a /\ b`) THEN
    CONJ_TAC THENL [ASM_REAL_ARITH_TAC; DISCH_TAC] THEN
    MP_TAC(SPECL [`4`; `&5`; `w:real`] REAL_POW_LE2) THEN
    MP_TAC(SPECL [`2`; `4`; `w:real`] REAL_POW_MONO) THEN
    MP_TAC(SPECL [`3`; `4`; `w:real`] REAL_POW_MONO) THEN
    MP_TAC(SPECL [`&5`; `w:real`; `w pow 4`] REAL_LE_RMUL) THEN
    REWRITE_TAC[ARITH] THEN CONV_TAC REAL_RAT_REDUCE_CONV THEN
    ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  REMOVE_THEN "height" (MP_TAC o SPEC `w pow 4`) THEN
  ANTS_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `Th:real` THEN STRIP_TAC THEN
  X_GEN_TAC `x:real` THEN STRIP_TAC THEN
  SUBGOAL_THEN `&0 < Th` ASSUME_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  MP_TAC(SPECL [`x:real`; `Th:real`; `C1 * log(w pow 4 + &2) pow 2`]
    VK_EXPLICIT_ZEROS) THEN
  ASM_REWRITE_TAC[] THEN
  ANTS_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  REMOVE_THEN "left" (MP_TAC o SPECL [`x:real`; `Th:real`]) THEN
  ANTS_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `(x + &1) pow 3 <= Th /\ w <= (x + &1) pow 2`
  STRIP_ASSUME_TAC THENL
   [MP_TAC(SPECL [`3`; `x + &1`; `w:real`] REAL_POW_LE2) THEN
    MP_TAC(SPEC `x:real` REAL_LE_POW_2) THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(SPEC `x:real` CM_SQRT_BOUNDS) THEN
  ANTS_TAC THENL [ASM_REAL_ARITH_TAC; STRIP_TAC] THEN
  SUBGOAL_THEN
   `log(w pow 4 + &2) <= &5 * log w /\ log Th <= &5 * log w /\
    log w <= &2 * log(x + &1)`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THEN MATCH_MP_TAC VK_LOG_LE THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `&0 <= log(w pow 4 + &2) /\ &0 <= log Th /\ &0 <= log(x + &1) /\
    log w <= w`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC LOG_POS; MATCH_MP_TAC LOG_POS; MATCH_MP_TAC LOG_POS;
      MATCH_MP_TAC REAL_LT_IMP_LE THEN MATCH_MP_TAC LOG_LT_X] THEN
    ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `&0 <= (x + &1) pow 3 / Th pow 2 /\ (x + &1) pow 3 / Th <= &1 /\
    Th * (x + &1) pow 3 / Th pow 2 = (x + &1) pow 3 / Th`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC REAL_LE_DIV THEN CONJ_TAC THEN MATCH_MP_TAC REAL_POW_LE THEN
      ASM_REAL_ARITH_TAC;
      ASM_SIMP_TAC[REAL_LE_LDIV_EQ] THEN ASM_REAL_ARITH_TAC;
      UNDISCH_TAC `&0 < Th` THEN CONV_TAC REAL_FIELD];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `log(x + &1) pow 2 <= &1600 * (x + &1) rpow (&1 / &20) /\
    exp(&9 / &20 * log(x + &1)) * (x + &1) rpow (&1 / &20) = sqrt(x + &1)`
  STRIP_ASSUME_TAC THENL
   [SUBGOAL_THEN `&0 < x + &1` ASSUME_TAC THENL
     [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    CONJ_TAC THENL
     [MP_TAC(SPECL [`2`; `&1 / &20`; `x + &1`] LOG_POW_LE_RPOW) THEN
      CONV_TAC REAL_RAT_REDUCE_CONV THEN REWRITE_TAC[] THEN
      DISCH_THEN MATCH_MP_TAC THEN ASM_REAL_ARITH_TAC;
      ASM_SIMP_TAC[rpow; GSYM REAL_EXP_ADD; GSYM VK_EXP_HALF_LOG] THEN
      AP_TERM_TAC THEN REAL_ARITH_TAC];
    ALL_TAC] THEN
  ABBREV_TAC `q1 = (x + &1) pow 3 / Th` THEN
  ABBREV_TAC `q2 = (x + &1) pow 3 / Th pow 2` THEN
  ABBREV_TAC `l0 = log(w pow 4 + &2)` THEN
  ABBREV_TAC `l = log(x + &1)` THEN
  ABBREV_TAC `lT = log Th` THEN
  ABBREV_TAC `E = exp(&9 / &20 * l)` THEN
  ABBREV_TAC `R = (x + &1) rpow (&1 / &20)` THEN
  SUBGOAL_THEN `(C1 * l0 pow 2 + &1) * q2 <= &25 * abs C1 + &1`
  ASSUME_TAC THENL
   [MP_TAC(SPECL [`C1:real`; `l0 pow 2`; `&25 * Th`] REAL_LE_LMUL_ABS) THEN
    ANTS_TAC THENL
     [REWRITE_TAC[REAL_LE_POW_2] THEN
      MP_TAC(SPECL [`2`; `l0:real`; `&5 * w`] REAL_POW_LE2) THEN
      REWRITE_TAC[REAL_POW_MUL] THEN CONV_TAC REAL_RAT_REDUCE_CONV THEN
      ASM_REAL_ARITH_TAC;
      DISCH_TAC] THEN
    MP_TAC(SPECL [`C1 * l0 pow 2 + &1`; `(&25 * abs C1 + &1) * Th`; `q2:real`]
      REAL_LE_RMUL) THEN
    ANTS_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    MP_TAC(SPECL [`&25 * abs C1 + &1`; `q1:real`; `&1`] REAL_LE_LMUL) THEN
    ANTS_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    UNDISCH_THEN `Th * q2 = q1` (SUBST1_TAC o SYM) THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 <= E * lT pow 2 /\ E * lT pow 2 <= &320000 * sqrt x`
  STRIP_ASSUME_TAC THENL
   [SUBGOAL_THEN `&0 <= E` ASSUME_TAC THENL
     [EXPAND_TAC "E" THEN REWRITE_TAC[REAL_EXP_POS_LE]; ALL_TAC] THEN
    ASM_SIMP_TAC[REAL_LE_MUL; REAL_LE_POW_2] THEN
    MP_TAC(SPECL [`2`; `lT:real`; `&10 * l`] REAL_POW_LE2) THEN
    ANTS_TAC THENL [ASM_REAL_ARITH_TAC; DISCH_TAC] THEN
    MP_TAC(SPECL [`E:real`; `lT pow 2`; `&160000 * R`] REAL_LE_LMUL) THEN
    ANTS_TAC THENL [ASM_REAL_ARITH_TAC; ASM_REAL_ARITH_TAC];
    ALL_TAC] THEN
  MP_TAC(SPECL [`C2:real`; `E * lT pow 2`; `&320000 * sqrt x`]
    REAL_LE_LMUL_ABS) THEN
  MP_TAC(SPECL [`&25 * abs C1 + &1`; `&1`; `sqrt x`] REAL_LE_LMUL) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL [REAL_ARITH_TAC; ALL_TAC] THEN
  ASM_REAL_ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* A path integral over a segment of length one of the real axis is the      *)
(* integral over the interval: the point of parameter t of the segment from  *)
(* a to a + 1 is a + t (LINEPATH_CX), and the interval [a, a + 1] is the     *)
(* interval [0,1] moved by a (HAS_INTEGRAL_TRANSLATION,                      *)
(* INTERVAL_TRANSLATION).                                                    *)
(* ------------------------------------------------------------------------- *)

let CM_UNIT_SEGMENT_INTEGRAL = prove
 (`!f i a. (f has_path_integral i) (linepath(Cx a,Cx(a + &1))) <=>
           ((\t. f(Cx(drop t))) has_integral i)
           (interval[lift a,lift(a + &1)])`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[HAS_PATH_INTEGRAL_LINEPATH; LINEPATH_CX; GSYM CX_SUB] THEN
  REWRITE_TAC[REAL_ARITH `(&1 - t) * a + t * (a + &1) = a + t`;
              REAL_ARITH `(a + &1) - a = &1`; COMPLEX_MUL_RID] THEN
  SUBGOAL_THEN
   `interval[lift a,lift(a + &1)] =
    IMAGE (\x. lift a + x) (interval[vec 0,vec 1])`
  SUBST1_TAC THENL
   [REWRITE_TAC[GSYM INTERVAL_TRANSLATION; VECTOR_ADD_RID; LIFT_ADD;
                LIFT_NUM];
    REWRITE_TAC[GSYM HAS_INTEGRAL_TRANSLATION; DROP_ADD; LIFT_DROP]]);;

(* ------------------------------------------------------------------------- *)
(* The kernel of the trapezoid weight is an average of powers: for x > 0     *)
(* and Re z > 0,                                                             *)
(*   z vk_kernel x z = ((x + 1)^(z + 1) - x^(z + 1)) / (z + 1)               *)
(* is the integral of u^z over the segment from x to x + 1, by               *)
(* CM_POWER_INTEGRAL of Extras/zero_pair_sums.ml (the integral of a power    *)
(* over an interval) and the lemma above. So vk_kernel x z is the average    *)
(* of u^z / z over the segment.                                              *)
(* ------------------------------------------------------------------------- *)

let CM_KERNEL_PATH_INTEGRAL = prove
 (`!x z. &0 < x /\ &0 < Re z
         ==> ((\u. u cpow z) has_path_integral z * vk_kernel x z)
             (linepath(Cx x,Cx(x + &1)))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[CM_UNIT_SEGMENT_INTEGRAL] THEN
  SUBGOAL_THEN `~(z = Cx(&0)) /\ ~(z + Cx(&1) = Cx(&0))` STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN DISCH_THEN(MP_TAC o AP_TERM `Re`) THEN
    REWRITE_TAC[RE_ADD; RE_CX] THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(SPECL [`z:complex`; `x:real`; `x + &1`] CM_POWER_INTEGRAL) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  MATCH_MP_TAC EQ_IMP THEN AP_THM_TAC THEN AP_TERM_TAC THEN
  REWRITE_TAC[vk_kernel] THEN
  UNDISCH_TAC `~(z = Cx(&0))` THEN UNDISCH_TAC `~(z + Cx(&1) = Cx(&0))` THEN
  CONV_TAC COMPLEX_FIELD);;

(* ------------------------------------------------------------------------- *)
(* The inequality of Cauchy and Schwarz on an interval: if i is the integral *)
(* of a complex function f over [a,b] and |f|^2 is integrable over [a,b],    *)
(* then |i|^2 is at most b - a times the integral of |f|^2. This is          *)
(* HOELDER_BOUND of Multivariate/lpspaces.ml of HOL Light for the exponent 2 *)
(* and the interval [a,b], which has the measure b - a: the function f is    *)
(* measurable as it is integrable (INTEGRABLE_IMP_MEASURABLE), and the real  *)
(* integral is the integral over the interval (REAL_INTEGRAL). For the       *)
(* segment from x to x + 1 of the real axis the first hypothesis is a path   *)
(* integral (CM_UNIT_SEGMENT_INTEGRAL), and the factor b - a is 1.           *)
(* ------------------------------------------------------------------------- *)

let CM_SEGMENT_SQUARE = prove
 (`!(f:real->complex) i a b.
        a <= b /\
        ((\t. f(drop t)) has_integral i) (interval[lift a,lift b]) /\
        (\y. norm(f y) pow 2) real_integrable_on real_interval[a,b]
        ==> norm i pow 2
            <= (b - a) * real_integral (real_interval[a,b])
                                       (\y. norm(f y) pow 2)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (fun th ->
    SUBST1_TAC(MATCH_MP REAL_INTEGRAL th) THEN
    MP_TAC(MATCH_MP (REWRITE_RULE[IMP_CONJ] REAL_INTEGRAL_POS) th) THEN
    SUBST1_TAC(MATCH_MP REAL_INTEGRAL th) THEN
    MP_TAC(REWRITE_RULE[REAL_INTEGRABLE_ON] th)))) THEN
  REWRITE_TAC[REAL_LE_POW_2; o_DEF; IMAGE_LIFT_REAL_INTERVAL] THEN
  DISCH_TAC THEN
  DISCH_THEN(SUBST1_TAC o SYM o MATCH_MP
   (REAL_ARITH `&0 <= d ==> abs d = d`)) THEN
  MP_TAC(ISPECL
   [`\t. (f:real->complex)(drop t)`;
    `interval[lift a,lift b]`; `&2`] HOELDER_BOUND) THEN
  ASM_REWRITE_TAC[lspace; IN_ELIM_THM; RPOW_POW; MEASURABLE_INTERVAL;
                  MEASURE_INTERVAL_1; LIFT_DROP; NORM_1] THEN
  CONV_TAC REAL_RAT_REDUCE_CONV THEN
  REWRITE_TAC[RPOW_POW; REAL_POW_1] THEN
  FIRST_ASSUM(SUBST1_TAC o MATCH_MP INTEGRAL_UNIQUE) THEN
  ANTS_TAC THENL
   [ASM_MESON_TAC[INTEGRABLE_IMP_MEASURABLE; HAS_INTEGRAL_INTEGRABLE];
    SIMP_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* The integral of the averages over a window of length h >= 0. Let f be     *)
(* integrable over [a, b + h] and without negative values there. Then the    *)
(* integral of f over [x, x + h] is an integrable function of x on [a,b],    *)
(* and its integral over [a,b] is at most h times the integral of f over     *)
(* [a, b + h]. No theorem on double integrals is used: let V(y) be the       *)
(* integral of f over [a,y], which is continuous, does not decrease and is 0 *)
(* at a, and let W(y) be the integral of V over [a,y], which has the         *)
(* derivative V(y) (REAL_INTEGRAL_HAS_REAL_DERIVATIVE). The integral of f    *)
(* over [x, x + h] is V(x + h) - V(x), the derivative of W(x + h) - W(x); so *)
(* its integral over [a,b] is                                                *)
(*   (W(b + h) - W(b)) - (W(a + h) - W(a))                                   *)
(* (REAL_FUNDAMENTAL_THEOREM_OF_CALCULUS), the integral of V over            *)
(* [b, b + h], which is at most h V(b + h), minus the integral of V over     *)
(* [a, a + h], which is not negative. The lemma: the integrals of g over     *)
(* [a,d] and [a,c] differ by the integral over [c,d]                         *)
(* (REAL_INTEGRAL_COMBINE).                                                  *)
(* ------------------------------------------------------------------------- *)

let CM_MOVING_AVERAGE =
  let lemma = prove
   (`!g a c d e.
          g real_integrable_on real_interval[a,e] /\
          a <= c /\ c <= d /\ d <= e
          ==> g real_integrable_on real_interval[c,d] /\
              real_integral (real_interval[a,d]) g -
              real_integral (real_interval[a,c]) g =
              real_integral (real_interval[c,d]) g`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `!u v. a <= u /\ v <= e ==> g real_integrable_on real_interval[u,v]`
    ASSUME_TAC THENL
     [REPEAT STRIP_TAC THEN MATCH_MP_TAC REAL_INTEGRABLE_SUBINTERVAL THEN
      MAP_EVERY EXISTS_TAC [`a:real`; `e:real`] THEN
      ASM_REWRITE_TAC[SUBSET_REAL_INTERVAL] THEN ASM_REAL_ARITH_TAC;
      ASM_SIMP_TAC[] THEN
      MP_TAC(ISPECL [`g:real->real`; `a:real`; `d:real`; `c:real`]
        REAL_INTEGRAL_COMBINE) THEN
      ASM_SIMP_TAC[REAL_LE_REFL] THEN REAL_ARITH_TAC]) in
  prove
   (`!f a b h.
          a <= b /\ &0 <= h /\ f real_integrable_on real_interval[a,b + h] /\
          (!y. a <= y /\ y <= b + h ==> &0 <= f y)
          ==> (\x. real_integral (real_interval[x,x + h]) f)
              real_integrable_on real_interval[a,b] /\
              real_integral (real_interval[a,b])
                            (\x. real_integral (real_interval[x,x + h]) f)
              <= h * real_integral (real_interval[a,b + h]) f`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    ABBREV_TAC `V = \y. real_integral (real_interval[a,y]) f` THEN
    SUBGOAL_THEN
     `!c d. a <= c /\ c <= d /\ d <= b + h
            ==> (V:real->real) d - V c =
                real_integral (real_interval[c,d]) f /\
                V c <= V d`
    (LABEL_TAC "V") THENL
     [REPEAT GEN_TAC THEN STRIP_TAC THEN
      MP_TAC(ISPECL [`f:real->real`; `a:real`; `c:real`; `d:real`; `b + h`]
        lemma) THEN
      ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
      MP_TAC(ISPECL [`f:real->real`; `real_interval[c:real,d]`]
        REAL_INTEGRAL_POS) THEN
      ASM_REWRITE_TAC[IN_REAL_INTERVAL] THEN ANTS_TAC THENL
       [REPEAT STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
        ASM_REAL_ARITH_TAC;
        EXPAND_TAC "V" THEN ASM_REAL_ARITH_TAC];
      ALL_TAC] THEN
    SUBGOAL_THEN `(V:real->real) real_continuous_on real_interval[a,b + h]`
    ASSUME_TAC THENL
     [EXPAND_TAC "V" THEN
      MATCH_MP_TAC REAL_INDEFINITE_INTEGRAL_CONTINUOUS_RIGHT THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    ABBREV_TAC `W = \y. real_integral (real_interval[a,y]) V` THEN
    SUBGOAL_THEN
     `!c d. a <= c /\ c <= d /\ d <= b + h
            ==> V real_integrable_on real_interval[c,d] /\
                (W:real->real) d - W c =
                real_integral (real_interval[c,d]) V`
    (LABEL_TAC "W") THENL
     [REPEAT GEN_TAC THEN STRIP_TAC THEN
      MP_TAC(ISPECL [`V:real->real`; `a:real`; `c:real`; `d:real`; `b + h`]
        lemma) THEN
      ASM_SIMP_TAC[REAL_INTEGRABLE_CONTINUOUS] THEN EXPAND_TAC "W" THEN
      SIMP_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!y. y IN real_interval[a,b + h]
          ==> ((W:real->real) has_real_derivative V y)
              (atreal y within real_interval[a,b + h])`
    (LABEL_TAC "dW") THENL
     [EXPAND_TAC "W" THEN MATCH_MP_TAC REAL_INTEGRAL_HAS_REAL_DERIVATIVE THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    MP_TAC(ISPECL
     [`\x. (W:real->real)(x + h) - W x`; `\x. (V:real->real)(x + h) - V x`;
      `a:real`; `b:real`] REAL_FUNDAMENTAL_THEOREM_OF_CALCULUS) THEN
    ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
     [X_GEN_TAC `x:real` THEN REWRITE_TAC[IN_REAL_INTERVAL] THEN STRIP_TAC THEN
      MATCH_MP_TAC HAS_REAL_DERIVATIVE_SUB THEN REWRITE_TAC[ETA_AX] THEN
      CONJ_TAC THENL
       [MP_TAC(ISPECL
         [`\x:real. x + h`; `W:real->real`; `&1`; `(V:real->real)(x + h)`;
          `x:real`; `real_interval[a,b]`] REAL_DIFF_CHAIN_WITHIN) THEN
        REWRITE_TAC[o_DEF; REAL_MUL_RID] THEN DISCH_THEN MATCH_MP_TAC THEN
        CONJ_TAC THENL [REAL_DIFF_TAC THEN REAL_ARITH_TAC; ALL_TAC];
        ALL_TAC] THEN
      MATCH_MP_TAC HAS_REAL_DERIVATIVE_WITHIN_SUBSET THEN
      EXISTS_TAC `real_interval[a,b + h]` THEN
      (CONJ_TAC THENL
        [USE_THEN "dW" MATCH_MP_TAC THEN REWRITE_TAC[IN_REAL_INTERVAL] THEN
         ASM_REAL_ARITH_TAC;
         REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; IN_REAL_INTERVAL] THEN
         ASM_REAL_ARITH_TAC]);
      DISCH_TAC] THEN
    SUBGOAL_THEN
     `((\x. real_integral (real_interval[x,x + h]) f) has_real_integral
       ((W:real->real)(b + h) - W b) - (W(a + h) - W a))
      (real_interval[a,b])`
    ASSUME_TAC THENL
     [MATCH_MP_TAC HAS_REAL_INTEGRAL_EQ THEN
      EXISTS_TAC `\x. (V:real->real)(x + h) - V x` THEN
      ASM_REWRITE_TAC[IN_REAL_INTERVAL] THEN REPEAT STRIP_TAC THEN
      USE_THEN "V" (MP_TAC o SPECL [`x:real`; `x + h`]) THEN
      ANTS_TAC THENL [ASM_REAL_ARITH_TAC; SIMP_TAC[]];
      ALL_TAC] THEN
    CONJ_TAC THENL [ASM_MESON_TAC[real_integrable_on]; ALL_TAC] THEN
    FIRST_X_ASSUM(SUBST1_TAC o MATCH_MP REAL_INTEGRAL_UNIQUE) THEN
    USE_THEN "W" (MP_TAC o SPECL [`a:real`; `a + h`]) THEN
    USE_THEN "W" (MP_TAC o SPECL [`b:real`; `b + h`]) THEN
    REPEAT(ANTS_TAC THENL [ASM_REAL_ARITH_TAC; STRIP_TAC]) THEN
    SUBGOAL_THEN `real_integral (real_interval[a,b + h]) f = V(b + h)`
    SUBST1_TAC THENL [EXPAND_TAC "V" THEN REFL_TAC; ALL_TAC] THEN
    SUBGOAL_THEN
     `&0 <= real_integral (real_interval[a,a + h]) V /\
      real_integral (real_interval[b,b + h]) V
      <= (V:real->real)(b + h) * ((b + h) - b)`
    MP_TAC THENL
     [CONJ_TAC THENL
       [MATCH_MP_TAC REAL_INTEGRAL_POS; MATCH_MP_TAC REAL_INTEGRAL_UBOUND] THEN
      ASM_REWRITE_TAC[IN_REAL_INTERVAL; REAL_LE_ADDR] THEN
      X_GEN_TAC `y:real` THEN STRIP_TAC THENL
       [USE_THEN "V" (MP_TAC o SPECL [`a:real`; `y:real`]) THEN
        EXPAND_TAC "V" THEN REWRITE_TAC[REAL_INTEGRAL_REFL] THEN
        ASM_REAL_ARITH_TAC;
        USE_THEN "V" (MP_TAC o SPECL [`y:real`; `b + h`]) THEN
        ASM_REAL_ARITH_TAC];
      ASM_REAL_ARITH_TAC]);;

(* ------------------------------------------------------------------------- *)
(* The sum over the zeros as an integral. cm_zero_sum Th u is the sum of     *)
(* m(g) u^(1/2 + i g) / (1/2 + i g) over the ordinates g with |g| < Th,      *)
(* where m(g) is the order of zeta at 1/2 + i g. For x > 0 its integral      *)
(* over the segment from x to x + 1 is the sum of m(rho) vk_kernel x rho     *)
(* over the zeros rho of Z in the half-plane Re s > 0 with |Im rho| < Th,    *)
(* the sum of VK_EXPLICIT_ZEROS. For that sum is the sum of                  *)
(* m(g) vk_kernel x (1/2 + i g) over these ordinates (CM_ZERO_SUM_ORDINATES  *)
(* of Extras/zero_pair_sums.ml), the ordinates are finitely many             *)
(* (CM_ORDINATES_FINITE of that file), and each term has its integral by     *)
(* CM_KERNEL_PATH_INTEGRAL.                                                  *)
(* ------------------------------------------------------------------------- *)

let cm_zero_sum = new_definition
 `cm_zero_sum Th u =
        vsum {g | abs g < Th /\
                  riemann_zeta(Cx(&1 / &2) + ii * Cx g) = Cx(&0)}
             (\g. Cx(&(minimal k. ~(higher_complex_derivative k riemann_zeta
                                       (Cx(&1 / &2) + ii * Cx g) = Cx(&0)))) /
                  (Cx(&1 / &2) + ii * Cx g) *
                  u cpow (Cx(&1 / &2) + ii * Cx g))`;;

let CM_ZERO_SUM_AVERAGE = prove
 (`!x Th. &0 < x
          ==> (cm_zero_sum Th has_path_integral
               vsum {z | rh_zeta_continuation z = Cx(&0) /\ &0 < Re z /\
                         abs(Im z) < Th}
                    (\z. Cx(&(rh_primes_zeta_order z)) * vk_kernel x z))
              (linepath(Cx x,Cx(x + &1)))`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[REWRITE_RULE[]
   (ISPECL [`\g:real. abs g < Th`; `vk_kernel x`] CM_ZERO_SUM_ORDINATES)] THEN
  SUBGOAL_THEN
   `FINITE {g | abs g < Th /\
                riemann_zeta(Cx(&1 / &2) + ii * Cx g) = Cx(&0)}`
  ASSUME_TAC THENL
   [MATCH_MP_TAC FINITE_SUBSET THEN
    EXISTS_TAC
     `{g | abs g <= Th /\
           riemann_zeta(Cx(&1 / &2) + ii * Cx g) = Cx(&0)}` THEN
    SIMP_TAC[CM_ORDINATES_FINITE; SUBSET; IN_ELIM_THM; REAL_LT_IMP_LE];
    ALL_TAC] THEN
  GEN_REWRITE_TAC (RATOR_CONV o LAND_CONV) [GSYM ETA_AX] THEN
  REWRITE_TAC[cm_zero_sum] THEN
  MATCH_MP_TAC HAS_PATH_INTEGRAL_VSUM THEN ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `g:real` THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `~(Cx(&1 / &2) + ii * Cx g = Cx(&0)) /\
    &0 < Re(Cx(&1 / &2) + ii * Cx g)`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[COMPLEX_EQ; RE_ADD; IM_ADD; RE_CX; IM_CX; RE_MUL_II;
                IM_MUL_II] THEN
    REAL_ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(SPECL [`x:real`; `Cx(&1 / &2) + ii * Cx g`]
    CM_KERNEL_PATH_INTEGRAL) THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC
   `m = minimal k. ~(higher_complex_derivative k riemann_zeta
                       (Cx(&1 / &2) + ii * Cx g) = Cx(&0))` THEN
  DISCH_THEN(MP_TAC o BETA_RULE o
    SPEC `Cx(&m) / (Cx(&1 / &2) + ii * Cx g)` o
    MATCH_MP HAS_PATH_INTEGRAL_COMPLEX_LMUL) THEN
  MATCH_MP_TAC EQ_IMP THEN AP_THM_TAC THEN AP_TERM_TAC THEN
  UNDISCH_TAC `~(Cx(&1 / &2) + ii * Cx g = Cx(&0))` THEN
  CONV_TAC COMPLEX_FIELD);;

(* ------------------------------------------------------------------------- *)
(* The mean square of that sum. For 0 < X <= Y the function                  *)
(* |cm_zero_sum Th y|^2 of the real variable y is integrable over [X,Y]      *)
(* (CM_MEAN_SQUARE_INTEGRABLE of Extras/zero_pair_sums.ml), and its          *)
(* integral is at most C Y^2, whatever the height Th: by CM_MEAN_SQUARE of   *)
(* that file, with c(g) = m(g) / (1/2 + i g), it is at most 24 Y^2 times the *)
(* sum over the pairs of ordinates g, h with |g|, |h| < Th of                *)
(*   m(g) m(h) / (|1/2 + i g| |1/2 + i h| (1 + |g - h|)^2).                  *)
(* Each term is at most the term with 1 + |g - h| in the place of its        *)
(* square, as 1 / (1 + |g - h|) <= 1, and the sums of these are bounded      *)
(* (CM_ZERO_PAIRS_SUBSET of that file).                                      *)
(* ------------------------------------------------------------------------- *)

let CM_ZERO_SUM_MEAN_SQUARE = prove
 (`?C. !X Y Th. &0 < X /\ X <= Y
                ==> (\y. norm(cm_zero_sum Th (Cx y)) pow 2)
                    real_integrable_on real_interval[X,Y] /\
                    real_integral (real_interval[X,Y])
                                  (\y. norm(cm_zero_sum Th (Cx y)) pow 2)
                    <= C * Y pow 2`,
  X_CHOOSE_TAC `C:real` CM_ZERO_PAIRS_SUBSET THEN EXISTS_TAC `&24 * C` THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[cm_zero_sum] THEN
  ABBREV_TAC
   `S = {g | abs g < Th /\
             riemann_zeta(Cx(&1 / &2) + ii * Cx g) = Cx(&0)}` THEN
  SUBGOAL_THEN
   `S SUBSET {g | abs g <= Th /\
                  riemann_zeta(Cx(&1 / &2) + ii * Cx g) = Cx(&0)}`
  ASSUME_TAC THENL
   [EXPAND_TAC "S" THEN SIMP_TAC[SUBSET; IN_ELIM_THM; REAL_LT_IMP_LE];
    ALL_TAC] THEN
  SUBGOAL_THEN `FINITE(S:real->bool)` ASSUME_TAC THENL
   [ASM_MESON_TAC[FINITE_SUBSET; CM_ORDINATES_FINITE]; ALL_TAC] THEN
  MP_TAC(ISPECL
   [`S:real->bool`;
    `\g. Cx(&(minimal k. ~(higher_complex_derivative k riemann_zeta
                            (Cx(&1 / &2) + ii * Cx g) = Cx(&0)))) /
         (Cx(&1 / &2) + ii * Cx g)`;
    `X:real`; `Y:real`] CM_MEAN_SQUARE_INTEGRABLE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL
   [`S:real->bool`;
    `\g. Cx(&(minimal k. ~(higher_complex_derivative k riemann_zeta
                            (Cx(&1 / &2) + ii * Cx g) = Cx(&0)))) /
         (Cx(&1 / &2) + ii * Cx g)`;
    `X:real`; `Y:real`] CM_MEAN_SQUARE) THEN
  ASM_REWRITE_TAC[COMPLEX_NORM_DIV; COMPLEX_NORM_CX; REAL_ABS_NUM; REAL_FIELD
   `(a / p) * (b / q) / d = a * b / (p * q * d)`] THEN
  MATCH_MP_TAC(REAL_ARITH
   `y * s <= y * c ==> i <= &24 * y * s ==> i <= (&24 * c) * y`) THEN
  MATCH_MP_TAC REAL_LE_LMUL THEN REWRITE_TAC[REAL_LE_POW_2] THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`Th:real`; `S:real->bool`]) THEN
  ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC(REAL_ARITH `s <= t ==> t <= c ==> s <= c`) THEN
  MATCH_MP_TAC SUM_LE THEN ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `g:real` THEN DISCH_TAC THEN
  MATCH_MP_TAC SUM_LE THEN ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `h:real` THEN DISCH_TAC THEN
  REWRITE_TAC[real_div; REAL_INV_MUL; REAL_INV_POW] THEN
  REPEAT(MATCH_MP_TAC REAL_LE_LMUL THEN
         REWRITE_TAC[REAL_POS; REAL_LE_INV_EQ; NORM_POS_LE]) THEN
  GEN_REWRITE_TAC RAND_CONV [GSYM REAL_POW_1] THEN
  MATCH_MP_TAC REAL_POW_MONO_INV THEN
  REWRITE_TAC[REAL_LE_INV_EQ; ARITH] THEN CONJ_TAC THENL
   [REAL_ARITH_TAC; MATCH_MP_TAC REAL_INV_LE_1 THEN REAL_ARITH_TAC]);;

(* ------------------------------------------------------------------------- *)
(* psi does not decrease: for x <= y the n <= x are among the n <= y, and    *)
(* Lambda has no negative value (MANGOLDT_POS_LE).                           *)
(* ------------------------------------------------------------------------- *)

let CM_PSI_MONOTONE = prove
 (`!x y. x <= y
         ==> sum {n | 1 <= n /\ &n <= x} mangoldt
             <= sum {n | 1 <= n /\ &n <= y} mangoldt`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC SUM_SUBSET_SIMPLE THEN
  REWRITE_TAC[FINITE_NUM_RANGE_LE; MANGOLDT_POS_LE; SUBSET; IN_ELIM_THM] THEN
  GEN_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* The square of the difference of two functions that do not decrease is     *)
(* integrable over every interval. For f - g is integrable                   *)
(* (REAL_INTEGRABLE_INCREASING), and                                         *)
(*   (f - g)^2 = f (f - g) - g (f - g),                                      *)
(* where both terms are the product of an integrable function and a          *)
(* function that does not decrease (REAL_INTEGRABLE_INCREASING_PRODUCT).     *)
(* ------------------------------------------------------------------------- *)

let CM_MONOTONE_SQUARE_INTEGRABLE = prove
 (`!(f:real->real) g a b.
        (!x y. x <= y ==> f x <= f y) /\ (!x y. x <= y ==> g x <= g y)
        ==> (\x. (f x - g x) pow 2) real_integrable_on real_interval[a,b]`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `(\x. (f:real->real) x - g x) real_integrable_on real_interval[a,b]`
  ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_INTEGRABLE_SUB THEN CONJ_TAC THEN
    MATCH_MP_TAC REAL_INTEGRABLE_INCREASING THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[REAL_ARITH `(p - x) pow 2 = p * (p - x) - x * (p - x)`] THEN
  MATCH_MP_TAC REAL_INTEGRABLE_SUB THEN CONJ_TAC THEN
  MATCH_MP_TAC REAL_INTEGRABLE_INCREASING_PRODUCT THEN ASM_SIMP_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The integrand of the theorem is integrable over every interval: the case  *)
(* of the lemma above in which f is psi and g is the identity.               *)
(* ------------------------------------------------------------------------- *)

let CM_PSI_SQUARE_INTEGRABLE = prove
 (`!a b. (\x. (sum {n | 1 <= n /\ &n <= x} mangoldt - x) pow 2)
         real_integrable_on real_interval[a,b]`,
  REPEAT GEN_TAC THEN
  MP_TAC(ISPECL
   [`\x. sum {n | 1 <= n /\ &n <= x} mangoldt`; `\x:real. x`;
    `a:real`; `b:real`] CM_MONOTONE_SQUARE_INTEGRABLE) THEN
  REWRITE_TAC[CM_PSI_MONOTONE]);;

(* ------------------------------------------------------------------------- *)
(* Cramer's mean value theorem. Let X >= 2, let Th be the height of          *)
(* CM_EXPLICIT_AVERAGE and q(y) = |cm_zero_sum Th y|^2, which is integrable  *)
(* over [X, 2 X + 1] with an integral of at most C2 (2 X + 1)^2 <= 9 C2 X^2  *)
(* (CM_ZERO_SUM_MEAN_SQUARE). For X <= x <= 2 X let s be the sum over the    *)
(* zeros of the explicit formula. It is the integral of cm_zero_sum Th over  *)
(* the segment from x to x + 1 (CM_ZERO_SUM_AVERAGE), which is an integral   *)
(* over the interval [x, x + 1] (CM_UNIT_SEGMENT_INTEGRAL), so |s|^2 is at   *)
(* most the integral of q over [x, x + 1] (CM_SEGMENT_SQUARE for an interval *)
(* of length one). With A = P(x + 1) - P(x),                                 *)
(*   |psi(x) - x| <= |psi(x) - A| + |A - (x + 1/2)| + 1/2                    *)
(*                <= log(x + 1) + (C1 sqrt x + |s|) + 1/2                    *)
(*                <= |s| + (|C1| + 5) sqrt x                                 *)
(* (CM_TRAPEZOID_AVERAGE, CM_EXPLICIT_AVERAGE, CM_SQRT_BOUNDS), and so, as   *)
(* (u + v)^2 <= 2 u^2 + 2 v^2 and x <= 2 X,                                  *)
(*   (psi(x) - x)^2 <= 2 (the integral of q over [x, x + 1])                 *)
(*                     + 4 (|C1| + 5)^2 X.                                   *)
(* The right side is integrable over [X, 2 X], and its integral is at most   *)
(* twice the integral of q over [X, 2 X + 1] (CM_MOVING_AVERAGE for the      *)
(* window of length one) and 4 (|C1| + 5)^2 X^2.                             *)
(* ------------------------------------------------------------------------- *)

let CRAMER_MEAN_VALUE = prove
 (`?C. !X. &2 <= X
           ==> (\x. (sum {n | 1 <= n /\ &n <= x} mangoldt - x) pow 2)
               real_integrable_on real_interval[X,&2 * X] /\
               real_integral (real_interval[X,&2 * X])
                             (\x. (sum {n | 1 <= n /\ &n <= x} mangoldt - x)
                                  pow 2)
               <= C * X pow 2`,
  X_CHOOSE_THEN `C1:real` (LABEL_TAC "exp") CM_EXPLICIT_AVERAGE THEN
  X_CHOOSE_THEN `C2:real` (LABEL_TAC "mean") CM_ZERO_SUM_MEAN_SQUARE THEN
  EXISTS_TAC `&18 * abs C2 + &4 * (abs C1 + &5) pow 2` THEN
  X_GEN_TAC `X:real` THEN DISCH_TAC THEN
  REWRITE_TAC[CM_PSI_SQUARE_INTEGRABLE] THEN
  REMOVE_THEN "exp" (MP_TAC o SPEC `X:real`) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `Th:real` (LABEL_TAC "exp")) THEN
  REMOVE_THEN "mean" (MP_TAC o SPECL [`X:real`; `&2 * X + &1`; `Th:real`]) THEN
  ANTS_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  ABBREV_TAC `q = \y. norm(cm_zero_sum Th (Cx y)) pow 2` THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`q:real->real`; `X:real`; `&2 * X`; `&1`]
    CM_MOVING_AVERAGE) THEN
  ASM_REWRITE_TAC[REAL_POS; REAL_MUL_LID] THEN ANTS_TAC THENL
   [CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN EXPAND_TAC "q" THEN
    REWRITE_TAC[REAL_LE_POW_2];
    STRIP_TAC] THEN
  SUBGOAL_THEN
   `!x. x IN real_interval[X,&2 * X]
        ==> (sum {n | 1 <= n /\ &n <= x} mangoldt - x) pow 2
            <= &2 * real_integral (real_interval[x,x + &1]) q +
               &4 * (abs C1 + &5) pow 2 * X`
  ASSUME_TAC THENL
   [X_GEN_TAC `x:real` THEN REWRITE_TAC[IN_REAL_INTERVAL] THEN STRIP_TAC THEN
    MP_TAC(ISPECL
     [`\y. cm_zero_sum Th (Cx y)`;
      `vsum {z | rh_zeta_continuation z = Cx(&0) /\ &0 < Re z /\
                 abs(Im z) < Th}
            (\z. Cx(&(rh_primes_zeta_order z)) * vk_kernel x z)`;
      `x:real`; `x + &1`] CM_SEGMENT_SQUARE) THEN
    ASM_REWRITE_TAC[GSYM CM_UNIT_SEGMENT_INTEGRAL; ETA_AX; REAL_MUL_LID;
                    REAL_ARITH `x <= x + &1 /\ (x + &1) - x = &1`] THEN
    ANTS_TAC THENL
     [CONJ_TAC THENL
       [MATCH_MP_TAC CM_ZERO_SUM_AVERAGE THEN ASM_REAL_ARITH_TAC;
        MATCH_MP_TAC REAL_INTEGRABLE_SUBINTERVAL THEN
        MAP_EVERY EXISTS_TAC [`X:real`; `&2 * X + &1`] THEN
        ASM_REWRITE_TAC[SUBSET_REAL_INTERVAL] THEN ASM_REAL_ARITH_TAC];
      ALL_TAC] THEN
    REMOVE_THEN "exp" (MP_TAC o SPEC `x:real`) THEN ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[GSYM CX_MUL; VSUM_CX; GSYM CX_SUB] THEN
    MP_TAC(SPEC `x:real` CM_TRAPEZOID_AVERAGE) THEN
    ANTS_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    MP_TAC(SPEC `x:real` CM_SQRT_BOUNDS) THEN
    ANTS_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    ABBREV_TAC
     `A = sum {n | 1 <= n /\ &n <= x + &1}
              (\n. mangoldt n * ((x + &1) - &n)) -
          sum {n | 1 <= n /\ &n <= x} (\n. mangoldt n * (x - &n))` THEN
    ABBREV_TAC `p = sum {n | 1 <= n /\ &n <= x} mangoldt` THEN
    ABBREV_TAC
     `s = vsum {z | rh_zeta_continuation z = Cx(&0) /\ &0 < Re z /\
                    abs(Im z) < Th}
               (\z. Cx(&(rh_primes_zeta_order z)) * vk_kernel x z)` THEN
    ABBREV_TAC `r = sqrt x` THEN
    REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`Cx(A - (x + &1 / &2))`; `s:complex`]
     (NORM_ARITH `!a b:complex. norm a <= norm(a + b) + norm b`)) THEN
    REWRITE_TAC[COMPLEX_NORM_CX] THEN DISCH_TAC THEN
    SUBGOAL_THEN `abs(p - x) <= norm(s:complex) + (abs C1 + &5) * r`
    ASSUME_TAC THENL
     [MP_TAC(SPECL [`C1:real`; `abs C1`; `r:real`] REAL_LE_RMUL) THEN
      ASM_REAL_ARITH_TAC;
      ALL_TAC] THEN
    SUBGOAL_THEN `r pow 2 = x` ASSUME_TAC THENL
     [EXPAND_TAC "r" THEN MATCH_MP_TAC SQRT_POW_2 THEN ASM_REAL_ARITH_TAC;
      ALL_TAC] THEN
    MP_TAC(SPECL [`2`; `abs(p - x)`; `norm(s:complex) + (abs C1 + &5) * r`]
      REAL_POW_LE2) THEN
    ASM_REWRITE_TAC[REAL_ABS_POS; REAL_POW2_ABS] THEN
    MP_TAC(SPECL [`(abs C1 + &5) pow 2`; `r pow 2`; `&2 * X`]
      REAL_LE_LMUL) THEN
    ANTS_TAC THENL
     [REWRITE_TAC[REAL_LE_POW_2] THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    MP_TAC(SPEC `norm(s:complex) - (abs C1 + &5) * r` REAL_LE_POW_2) THEN
    ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`\x. (sum {n | 1 <= n /\ &n <= x} mangoldt - x) pow 2`;
    `\x. &2 * real_integral (real_interval[x,x + &1]) q +
         &4 * (abs C1 + &5) pow 2 * X`;
    `real_interval[X,&2 * X]`;
    `real_integral (real_interval[X,&2 * X])
      (\x. (sum {n | 1 <= n /\ &n <= x} mangoldt - x) pow 2)`;
    `&2 * real_integral (real_interval[X,&2 * X])
                        (\x. real_integral (real_interval[x,x + &1]) q) +
     (&4 * (abs C1 + &5) pow 2 * X) * (&2 * X - X)`]
   HAS_REAL_INTEGRAL_LE) THEN
  ASM_REWRITE_TAC[GSYM HAS_REAL_INTEGRAL_INTEGRAL;
                  CM_PSI_SQUARE_INTEGRABLE] THEN
  ANTS_TAC THENL
   [MATCH_MP_TAC HAS_REAL_INTEGRAL_ADD THEN CONJ_TAC THENL
     [MATCH_MP_TAC HAS_REAL_INTEGRAL_LMUL THEN
      ASM_REWRITE_TAC[GSYM HAS_REAL_INTEGRAL_INTEGRAL];
      MATCH_MP_TAC HAS_REAL_INTEGRAL_CONST THEN ASM_REAL_ARITH_TAC];
    ALL_TAC] THEN
  MP_TAC(SPECL [`C2:real`; `(&2 * X + &1) pow 2`; `&9 * X pow 2`]
    REAL_LE_LMUL_ABS) THEN
  ANTS_TAC THENL
   [REWRITE_TAC[REAL_LE_POW_2] THEN
    MP_TAC(SPECL [`2`; `&2 * X + &1`; `&3 * X`] REAL_POW_LE2) THEN
    REWRITE_TAC[REAL_POW_MUL] THEN CONV_TAC REAL_RAT_REDUCE_CONV THEN
    ASM_REAL_ARITH_TAC;
    ASM_REAL_ARITH_TAC]);;

prioritize_real();;
prioritize_num();;
