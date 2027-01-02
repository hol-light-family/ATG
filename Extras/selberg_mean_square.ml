(* ========================================================================= *)
(* Selberg's mean square for the primes in short intervals: by the Riemann   *)
(* hypothesis, psi(x + h) - psi(x) - h has the size of sqrt(h) log(2 X / h)  *)
(* in mean square over the x in [X, 2 X], for log^2 X <= h <= X.             *)
(*                                                                           *)
(*   SELBERG_MEAN_SQUARE                                                     *)
(*     |- ?C. !X h.                                                          *)
(*           &2 <= X /\ log X pow 2 <= h /\ h <= X                           *)
(*           ==> (\x. (sum {n | x < &n /\ &n <= x + h} mangoldt - h) pow 2)  *)
(*               real_integrable_on real_interval[X,&2 * X] /\               *)
(*               real_integral (real_interval[X,&2 * X])                     *)
(*                 (\x. (sum {n | x < &n /\ &n <= x + h} mangoldt - h)       *)
(*                      pow 2)                                               *)
(*               <= C * h * X * log(&2 * X / h) pow 2                        *)
(*   SMS_MEAN_SQUARE_ALL                                                     *)
(*     |- ?C. !X h.                                                          *)
(*           &2 <= X /\ &0 <= h /\ h <= X                                    *)
(*           ==> (\x. (sum {n | x < &n /\ &n <= x + h} mangoldt - h) pow 2)  *)
(*               real_integrable_on real_interval[X,&2 * X] /\               *)
(*               real_integral (real_interval[X,&2 * X])                     *)
(*                 (\x. (sum {n | x < &n /\ &n <= x + h} mangoldt - h)       *)
(*                      pow 2)                                               *)
(*               <= C * X * (h * log(&2 * X / h) pow 2 + log X pow 4)        *)
(*                                                                           *)
(* In the usual notation. Lambda is the von Mangoldt function (mangoldt,     *)
(* Examples/mangoldt.ml of HOL Light) and psi(x) is Chebyshev's function,    *)
(* the sum of Lambda(n) over the n <= x. The sum of Lambda(n) over the n     *)
(* with x < n <= x + h is psi(x + h) - psi(x): the primes p in the interval  *)
(* (x, x + h], each counted with the weight log p, and the powers of primes  *)
(* there. There is a constant C such that for every X >= 2 and every h with  *)
(* log^2 X <= h <= X                                                         *)
(*   the function (psi(x + h) - psi(x) - h)^2 of x is integrable over        *)
(*   [X, 2 X], and its integral over [X, 2 X] is at most                     *)
(*   C h X log^2(2 X / h).                                                   *)
(* So the mean of (psi(x + h) - psi(x) - h)^2 over [X, 2 X] is at most       *)
(* C h log^2(2 X / h): in mean square the primes in (x, x + h] have the      *)
(* expected weight h up to sqrt(h) log(2 X / h), where von Koch's theorem    *)
(* (VON_KOCH_PSI, Extras/von_koch_contour.ml) gives sqrt(x) log^2 x at every *)
(* point. For h = X the bound has the size X^2 of the bound of Cramer's mean *)
(* value theorem (CRAMER_MEAN_VALUE, Extras/cramer_mean_value.ml).           *)
(*                                                                           *)
(* This is the mean square estimate of A. Selberg (1943) for the primes in   *)
(* short intervals, a consequence of the Riemann hypothesis, in the form in  *)
(* which it is quoted today: see B. Saffari and R. C. Vaughan, "On the       *)
(* fractional parts of x/n and related sequences. II", Annales de l'Institut *)
(* Fourier 27 (1977), no. 2, 1-30, and H. L. Montgomery and R. C. Vaughan,   *)
(* Multiplicative number theory I, chapter 13.                               *)
(*                                                                           *)
(* The range. The bound C h X log^2(2 X / h) is proved here for              *)
(* log^2 X <= h <= X. The literature has it for all 1 <= h <= X. For all     *)
(* 0 <= h <= X this file proves the bound                                    *)
(*   C X (h log^2(2 X / h) + log^4 X)                                        *)
(* (SMS_MEAN_SQUARE_ALL), which is of the size of the first as soon as       *)
(* h >= log^2 X, and larger than the bound of the literature for smaller h.  *)
(* The cause is the error term of the explicit formula with the cut          *)
(* (EXPLICIT_FORMULA_CUT, Extras/explicit_formula.ml), which is              *)
(* C (x / T + 1) log^2(x T): however large the height T is taken, this       *)
(* bound is at least C log^2(x T) at each point, where the remainder of the  *)
(* classical formula, O(x log^2(x T) / T + log x), falls to O(log x). An     *)
(* error E at each point costs X E^2 in the mean square over [X, 2 X]: here  *)
(* X log^4 X. The theorems on almost all short intervals of                  *)
(* Extras/primes_almost_all_intervals.ml lose nothing by this: they use the  *)
(* mean square for h >= log^2 X only, and for smaller h their bounds hold    *)
(* trivially. The constant C is only said to exist.                          *)
(*                                                                           *)
(* The Riemann hypothesis is a theorem of this repository                    *)
(* (RH_MAIN_RIEMANN_HYPOTHESIS, RH/riemann_hypothesis.ml), so the statements *)
(* have no hypothesis. The proof uses it through the explicit formula        *)
(* EXPLICIT_FORMULA_CUT, in which the sum over the zeros of zeta in the      *)
(* critical strip is a sum over the points 1/2 + i g, and through the sums   *)
(* over pairs of zeros ZLH_LOW_PAIRS and ZLH_HIGH_PAIRS of                   *)
(* Extras/zero_pairs_low_high.ml, whose proofs count the zeros on the        *)
(* critical line as the zeros in the strip. In the statements:               *)
(*                                                                           *)
(* - mangoldt is the von Mangoldt function, and the set of the n with        *)
(*   x < n <= x + h is finite (FINITE_NUM_INTERVAL, Sieve/nt.ml of HOL       *)
(*   Light).                                                                 *)
(* - real_integrable_on and real_integral are the integral of                *)
(*   Multivariate/realanalysis.ml of HOL Light (the gauge integral on the    *)
(*   real line). The first conjunct says that the integral exists: psi is a  *)
(*   step function.                                                          *)
(* - h = 0 is allowed in SMS_MEAN_SQUARE_ALL. The integrand is 0 then, and   *)
(*   on the right h log^2(2 X / h) is 0 times the square of a real number,   *)
(*   whatever the value of the quotient by 0 is.                             *)
(*                                                                           *)
(* Notation. An ordinate is a real number g with zeta(1/2 + i g) = 0;        *)
(* rho = 1/2 + i g is the zero, and m(g) is its order, the least k such that *)
(* the k-th derivative of zeta at rho is not 0. For a finite set S of real   *)
(* numbers and coefficients c(g), q(y) is the square of the absolute value   *)
(* of the sum over S of c(g) y^rho.                                          *)
(*                                                                           *)
(* The proof, in the order of the file. Let X >= 2 and 0 < h <= X.           *)
(* - The explicit formula for an interval (SMS_EXPLICIT_DIFFERENCE).         *)
(*   EXPLICIT_FORMULA_CUT at the points x + h and x with the height          *)
(*   T = 3 X: for X <= x <= 2 X,                                             *)
(*       |psi(x + h) - psi(x) - h                                            *)
(*        + Re(sum of m(g) ((x + h)^rho - x^rho) / rho, |g| <= 3 X)|         *)
(*         <= C1 log^2 X.                                                    *)
(* - The ordinates are split at the height X / h. The low ordinates,         *)
(*   |g| <= X / h: the sum of m(g) ((x + h)^rho - x^rho) / rho over them is  *)
(*   the integral over [x, x + h] of V(v), the sum of m(g) v^(rho - 1)       *)
(*   (SMS_POWER_DIFFERENCE), and |V(v)|^2 = q(v) / v^2 with c(g) = m(g)      *)
(*   (SMS_POWER_SHIFT_NORM). By the inequality of Cauchy and Schwarz         *)
(*   (CM_SEGMENT_SQUARE of Extras/cramer_mean_value.ml) the square of the    *)
(*   sum at x is at most                                                     *)
(*       (h / X^2) (the integral of q over [x, x + h])     (SMS_LOW_POINT).  *)
(*   The integral of this bound over the x in [X, 2 X] is at most h^2 / X^2  *)
(*   times the integral of q over [X, 2 X + h] (CM_MOVING_AVERAGE of that    *)
(*   file). By the mean value lemma CM_MEAN_SQUARE of                        *)
(*   Extras/zero_pair_sums.ml, in the form SMS_MEAN_SQUARE_BELOW for the     *)
(*   intervals below 3 X, that integral is at most 216 X^2 times the sum     *)
(*   over the pairs g, k of low ordinates of                                 *)
(*       m(g) m(k) / (1 + |g - k|)^2,                                        *)
(*   which is at most C (X / h + 1) log^2(X / h + 2) (ZLH_LOW_PAIRS).        *)
(*   Together: at most C2 h X log^2(2 X / h) (SMS_LOW_MEAN, with the         *)
(*   inequalities of SMS_RATIO_BOUNDS).                                      *)
(* - The high ordinates, X / h < |g| <= 3 X: the sum over them is            *)
(*   H(x + h) - H(x), where H(y) is the sum of (m(g) / rho) y^rho, and       *)
(*   |H(x + h) - H(x)|^2 <= 2 q(x + h) + 2 q(x) with c(g) = m(g) / rho       *)
(*   (SMS_NORM_SUB_SQUARE). The integral of q(x + h) over the x in [X, 2 X]  *)
(*   is the integral of q over [X + h, 2 X + h] (SMS_INTEGRAL_SHIFT). That   *)
(*   integral and the integral of q over [X, 2 X] are each at most           *)
(*   216 X^2 times the sum over the pairs g, k of high ordinates of          *)
(*       m(g) m(k) / (|rho(g)| |rho(k)| (1 + |g - k|)^2)                     *)
(*   (SMS_MEAN_SQUARE_BELOW), which is at most                               *)
(*   C log^2(X / h + 2) / (X / h + 1) (ZLH_HIGH_PAIRS). Together: at most    *)
(*   C3 h X log^2(2 X / h) (SMS_HIGH_MEAN).                                  *)
(* - The mean square for every h (SMS_MEAN_SQUARE_ALL). For X <= x <= 2 X,   *)
(*       (psi(x + h) - psi(x) - h)^2                                         *)
(*         <= 3 |low sum|^2 + 3 |high sum|^2 + 3 C1^2 log^4 X.               *)
(*   The right side is at most an integrable function whose integral over    *)
(*   [X, 2 X] is at most 3 (C2 + C3) h X log^2(2 X / h) + 3 C1^2 X log^4 X,  *)
(*   and the left side is integrable, as psi does not decrease               *)
(*   (SMS_INTERVAL_SQUARE_INTEGRABLE). For h = 0 the integrand is 0.         *)
(* - The theorem. For log^2 X <= h <= X,                                     *)
(*   log^4 X <= 16384 h log^2(2 X / h) (SMS_LOG_FOURTH_BOUND).               *)
(* No theorem on double integrals is used: CM_MOVING_AVERAGE integrates the  *)
(* integral over [x, x + h] by primitives.                                   *)
(*                                                                           *)
(* Lemmas:                                                                   *)
(*   SMS_INTERVAL_SUM          the sum of Lambda(n) over x < n <= x + h is   *)
(*                             psi(x + h) - psi(x)                           *)
(*   SMS_EXPLICIT_DIFFERENCE   the explicit formula for psi(x + h) - psi(x)  *)
(*                             with the height 3 X and the error C log^2 X   *)
(*   SMS_POWER_DIFFERENCE      a sum of c(g) ((x + h)^rho - x^rho) / rho is  *)
(*                             the integral over [x, x + h] of the sum of    *)
(*                             c(g) v^(rho - 1)                              *)
(*   SMS_POWER_SHIFT_NORM      |sum of c(g) y^(rho - 1)|^2 is q(y) / y^2     *)
(*   SMS_LOW_POINT             for x >= X the square of such a sum is at     *)
(*                             most h / X^2 times the integral of q over     *)
(*                             [x, x + h]                                    *)
(*   SMS_MEAN_SQUARE_BELOW     the integral of q over an interval [a,b]      *)
(*                             with 0 < a <= b <= 3 X is at most 216 X^2     *)
(*                             times the sum over the pairs of S of          *)
(*                             |c(g)| |c(k)| / (1 + |g - k|)^2               *)
(*   SMS_RATIO_BOUNDS          the inequalities between X / h, h and the     *)
(*                             logarithms                                    *)
(*   SMS_LOW_MEAN              the mean square of the sum over the low       *)
(*                             ordinates                                     *)
(*   SMS_INTEGRAL_SHIFT        the integral of f(x + h) over [a,b] is the    *)
(*                             integral of f over [a + h, b + h]             *)
(*   SMS_NORM_SUB_SQUARE       |u - v|^2 <= 2 |u|^2 + 2 |v|^2                *)
(*   SMS_HIGH_MEAN             the mean square of the sum over the high      *)
(*                             ordinates                                     *)
(*   SMS_INTERVAL_SQUARE_INTEGRABLE                                          *)
(*                             (psi(x + h) - psi(x) - h)^2 is integrable     *)
(*                             over [a,b] for a >= 0                         *)
(*   SMS_MEAN_SQUARE_ALL       the mean square for 0 <= h <= X               *)
(*   SMS_LOG_FOURTH_BOUND      log^4 X <= 16384 h log^2(2 X / h) for         *)
(*                             log^2 X <= h <= X                             *)
(*                                                                           *)
(* Needs: Extras/explicit_formula.ml (EXPLICIT_FORMULA_CUT),                 *)
(* Extras/zero_pairs_low_high.ml (ZLH_LOW_PAIRS, ZLH_HIGH_PAIRS),            *)
(* Extras/cramer_mean_value.ml (CM_SEGMENT_SQUARE, CM_MOVING_AVERAGE,        *)
(* CM_PSI_MONOTONE, CM_MONOTONE_SQUARE_INTEGRABLE), Extras/zero_pair_sums.ml *)
(* (CM_POWER_INTEGRAL, CM_MEAN_SQUARE_INTEGRABLE, CM_MEAN_SQUARE,            *)
(* CM_ORDINATES_FINITE) and Extras/von_koch_contour.ml (VK_LOG_LE);          *)
(* Extras/log_power_bound.ml (LOG_POW_LE_RPOW), which stands on HOL Light's  *)
(* library alone. Of HOL Light, all in that load: Examples/mangoldt.ml       *)
(* (mangoldt, LOG_2_BOUNDS), ANT/algmisc.ml (REAL_LE_LMUL_ABS), Sieve/nt.ml  *)
(* (FINITE_NUM_RANGE_LE), Multivariate/realanalysis.ml                       *)
(* (HAS_REAL_INTEGRAL_AFFINITY, HAS_REAL_INTEGRAL_LE, HAS_REAL_INTEGRAL_ADD, *)
(* HAS_REAL_INTEGRAL_LMUL, HAS_REAL_INTEGRAL_CONST, REAL_INTEGRAL_LE,        *)
(* REAL_INTEGRAL_LMUL, REAL_INTEGRABLE_EQ,                                   *)
(* REAL_INTEGRABLE_DECREASING_PRODUCT), Multivariate/integration.ml          *)
(* (HAS_INTEGRAL_VSUM), Multivariate/canal.ml (HAS_INTEGRAL_COMPLEX_LMUL),   *)
(* Multivariate/transcendentals.ml (cpow with CPOW_SUB and CPOW_N; log with  *)
(* LOG_POS, LOG_MUL, LOG_MONO_LE_IMP and LOG_SQRT; RPOW_SQRT),               *)
(* Multivariate/complex_algebra.ml (COMPLEX_NORM_GE_RE_IM,                   *)
(* VSUM_COMPLEX_RMUL), Multivariate/vectors.ml (VSUM_SUB, VSUM_UNION,        *)
(* VSUM_EQ) and the core (SUM_UNION_EQ, SUM_POS_LE, REAL_POW_LE2,            *)
(* REAL_LE_MUL2, REAL_LE_INV2, SQRT_POW_2).                                  *)
(* Priority: real.                                                           *)
(* ========================================================================= *)

type_invention_error := false;;
needs "Extras/explicit_formula.ml";;
type_invention_error := false;;
needs "Extras/zero_pairs_low_high.ml";;
type_invention_error := false;;
needs "Extras/cramer_mean_value.ml";;
type_invention_error := false;;
needs "Extras/zero_pair_sums.ml";;
type_invention_error := false;;
needs "Extras/von_koch_contour.ml";;
type_invention_error := false;;
needs "Extras/log_power_bound.ml";;
type_invention_error := false;;
needs "Examples/mangoldt.ml";;
type_invention_error := false;;
needs "ANT/algmisc.ml";;
type_invention_error := false;;
needs "Sieve/nt.ml";;
type_invention_error := false;;
needs "Multivariate/integration.ml";;
type_invention_error := false;;
needs "Multivariate/canal.ml";;
type_invention_error := false;;
needs "Multivariate/transcendentals.ml";;
type_invention_error := false;;
needs "Multivariate/realanalysis.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* The sum of Lambda over an interval. For x >= 0 and h >= 0 the sum of      *)
(* Lambda(n) over the n with x < n <= x + h is psi(x + h) - psi(x): the n    *)
(* with 1 <= n <= x + h are those with 1 <= n <= x and those with            *)
(* x < n <= x + h (SUM_UNION_EQ; the set is finite by FINITE_NUM_RANGE_LE of *)
(* Sieve/nt.ml of HOL Light).                                                *)
(* ------------------------------------------------------------------------- *)

let SMS_INTERVAL_SUM = prove
 (`!x h. &0 <= x /\ &0 <= h
         ==> sum {n | x < &n /\ &n <= x + h} mangoldt =
             sum {n | 1 <= n /\ &n <= x + h} mangoldt -
             sum {n | 1 <= n /\ &n <= x} mangoldt`,
  REPEAT STRIP_TAC THEN
  MATCH_MP_TAC(REAL_ARITH `a + s = u ==> s = u - a`) THEN
  MATCH_MP_TAC SUM_UNION_EQ THEN
  REWRITE_TAC[FINITE_NUM_RANGE_LE; EXTENSION; IN_INTER; IN_UNION;
              IN_ELIM_THM; NOT_IN_EMPTY] THEN
  CONJ_TAC THENL [REAL_ARITH_TAC; ALL_TAC] THEN
  X_GEN_TAC `n:num` THEN ASM_CASES_TAC `n = 0` THENL
   [ASM_REWRITE_TAC[ARITH] THEN ASM_REAL_ARITH_TAC;
    ASM_SIMP_TAC[LE_1] THEN ASM_REAL_ARITH_TAC]);;

(* ------------------------------------------------------------------------- *)
(* The explicit formula for an interval. Let X >= 2, X <= x <= 2 X and       *)
(* 0 <= h <= X. EXPLICIT_FORMULA_CUT of Extras/explicit_formula.ml at the    *)
(* points x + h and x, both with the height T = 3 X, gives                   *)
(*   |psi(x + h) - psi(x) - h                                                *)
(*    + Re(sum of m(g) ((x + h)^rho - x^rho) / rho, |g| <= 3 X)|             *)
(*     <= C log^2 X,        rho = 1/2 + i g.                                 *)
(* Both points y lie in [2, 3 X], so that y / T + 1 <= 2 and                 *)
(* log(y T) = log y + log(3 X) <= 6 log X, as 3 X <= X^3 (VK_LOG_LE of       *)
(* Extras/von_koch_contour.ml): each of the two errors is at most            *)
(* 72 C log^2 X. The two sums over the ordinates are subtracted term by      *)
(* term (VSUM_SUB; the ordinates are finitely many, CM_ORDINATES_FINITE of   *)
(* Extras/zero_pair_sums.ml).                                                *)
(* ------------------------------------------------------------------------- *)

let SMS_EXPLICIT_DIFFERENCE = prove
 (`?C. !X x h.
        &2 <= X /\ X <= x /\ x <= &2 * X /\ &0 <= h /\ h <= X
        ==> abs(sum {n | x < &n /\ &n <= x + h} mangoldt - h +
                Re(vsum {t | abs t <= &3 * X /\
                             riemann_zeta(Cx(&1 / &2) + ii * Cx t) = Cx(&0)}
                        (\t. Cx(&(minimal k.
                                    ~(higher_complex_derivative k
                                        riemann_zeta
                                        (Cx(&1 / &2) + ii * Cx t) =
                                      Cx(&0)))) *
                             (Cx(x + h) cpow (Cx(&1 / &2) + ii * Cx t) -
                              Cx x cpow (Cx(&1 / &2) + ii * Cx t)) /
                             (Cx(&1 / &2) + ii * Cx t))))
            <= C * log X pow 2`,
  X_CHOOSE_TAC `C:real` EXPLICIT_FORMULA_CUT THEN
  EXISTS_TAC `&144 * abs C` THEN REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `!y. &2 <= y /\ y <= &3 * X
        ==> C * (y / (&3 * X) + &1) * log(y * &3 * X) pow 2
            <= &72 * abs C * log X pow 2`
  ASSUME_TAC THENL
   [X_GEN_TAC `y:real` THEN STRIP_TAC THEN
    SUBGOAL_THEN `&3 * X <= X pow 3` ASSUME_TAC THENL
     [MP_TAC(SPECL [`2`; `&2`; `X:real`] REAL_POW_LE2) THEN
      ANTS_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
      CONV_TAC REAL_RAT_REDUCE_CONV THEN DISCH_TAC THEN
      MP_TAC(SPECL [`X:real`; `&4`; `X pow 2`] REAL_LE_LMUL) THEN
      REWRITE_TAC[REAL_ARITH `x * x pow 2 = x pow 3`] THEN
      ASM_REAL_ARITH_TAC;
      ALL_TAC] THEN
    SUBGOAL_THEN
     `&0 <= log y /\ log y <= &3 * log X /\
      &0 <= log(&3 * X) /\ log(&3 * X) <= &3 * log X`
    STRIP_ASSUME_TAC THENL
     [REPEAT CONJ_TAC THENL
       [MATCH_MP_TAC LOG_POS; MATCH_MP_TAC VK_LOG_LE;
        MATCH_MP_TAC LOG_POS; MATCH_MP_TAC VK_LOG_LE] THEN
      ASM_REAL_ARITH_TAC;
      ALL_TAC] THEN
    SUBGOAL_THEN `log(y * &3 * X) = log y + log(&3 * X)` SUBST1_TAC THENL
     [MATCH_MP_TAC LOG_MUL THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    SUBGOAL_THEN `&0 <= y / (&3 * X) /\ y / (&3 * X) <= &1`
    STRIP_ASSUME_TAC THENL
     [ASM_SIMP_TAC[REAL_LE_RDIV_EQ; REAL_LE_LDIV_EQ;
                   REAL_ARITH `&2 <= X ==> &0 < &3 * X`] THEN
      ASM_REAL_ARITH_TAC;
      ALL_TAC] THEN
    MP_TAC(SPECL [`2`; `log y + log(&3 * X)`; `&6 * log X`] REAL_POW_LE2) THEN
    ANTS_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    REWRITE_TAC[REAL_POW_MUL] THEN CONV_TAC REAL_RAT_REDUCE_CONV THEN
    DISCH_TAC THEN
    MP_TAC(SPECL
     [`y / (&3 * X) + &1`; `&2`; `(log y + log(&3 * X)) pow 2`;
      `&36 * log X pow 2`] REAL_LE_MUL2) THEN
    ASM_REWRITE_TAC[REAL_LE_POW_2] THEN
    ANTS_TAC THENL [ASM_REAL_ARITH_TAC; DISCH_TAC] THEN
    MP_TAC(SPECL
     [`C:real`; `(y / (&3 * X) + &1) * (log y + log(&3 * X)) pow 2`;
      `&2 * &36 * log X pow 2`] REAL_LE_LMUL_ABS) THEN
    ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
     [MATCH_MP_TAC REAL_LE_MUL THEN REWRITE_TAC[REAL_LE_POW_2] THEN
      ASM_REAL_ARITH_TAC;
      REAL_ARITH_TAC];
    ALL_TAC] THEN
  MP_TAC(SPECL [`x:real`; `h:real`] SMS_INTERVAL_SUM) THEN
  ANTS_TAC THENL [ASM_REAL_ARITH_TAC; DISCH_THEN SUBST1_TAC] THEN
  FIRST_ASSUM(MP_TAC o SPEC `x + h:real`) THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `x:real`) THEN
  FIRST_ASSUM(MP_TAC o SPECL [`x + h:real`; `&3 * X`]) THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`x:real`; `&3 * X`]) THEN
  REWRITE_TAC[complex_div; COMPLEX_SUB_RDISTRIB; COMPLEX_SUB_LDISTRIB] THEN
  SIMP_TAC[VSUM_SUB; CM_ORDINATES_FINITE; RE_SUB] THEN
  ASM_REAL_ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* The difference of two powers as an integral. For a finite set S of real   *)
(* numbers, coefficients c(g), x > 0 and h >= 0, with rho = 1/2 + i g: the   *)
(* sum over S of c(g) ((x + h)^rho - x^rho) / rho is the integral over       *)
(* [x, x + h] of the sum over S of c(g) v^(rho - 1) (CM_POWER_INTEGRAL of    *)
(* Extras/zero_pair_sums.ml for each term; HAS_INTEGRAL_VSUM).               *)
(* ------------------------------------------------------------------------- *)

let SMS_POWER_DIFFERENCE = prove
 (`!S (c:real->complex) x h.
        FINITE S /\ &0 < x /\ &0 <= h
        ==> ((\v. vsum S (\g. c g * Cx(drop v) cpow
                                    (Cx(&1 / &2) + ii * Cx g - Cx(&1))))
             has_integral
             vsum S (\g. c g * (Cx(x + h) cpow (Cx(&1 / &2) + ii * Cx g) -
                                Cx x cpow (Cx(&1 / &2) + ii * Cx g)) /
                               (Cx(&1 / &2) + ii * Cx g)))
            (interval[lift x,lift(x + h)])`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC HAS_INTEGRAL_VSUM THEN
  ASM_REWRITE_TAC[] THEN X_GEN_TAC `g:real` THEN DISCH_TAC THEN
  MATCH_MP_TAC HAS_INTEGRAL_COMPLEX_LMUL THEN
  MP_TAC(SPECL [`Cx(&1 / &2) + ii * Cx g - Cx(&1)`; `x:real`; `x + h:real`]
    CM_POWER_INTEGRAL) THEN
  REWRITE_TAC[COMPLEX_RING `(a + b - Cx(&1)) + Cx(&1) = a + b`] THEN
  DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
  CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  DISCH_THEN(MP_TAC o AP_TERM `Re`) THEN
  REWRITE_TAC[RE_ADD; RE_CX; RE_MUL_II; IM_CX] THEN REAL_ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* The powers v^(rho - 1) under the norm. For y > 0 the sum over S of        *)
(* c(g) y^(rho - 1) is the sum of c(g) y^rho divided by y (CPOW_SUB), so     *)
(* that the square of its absolute value is that of the sum of c(g) y^rho    *)
(* divided by y^2.                                                           *)
(* ------------------------------------------------------------------------- *)

let SMS_POWER_SHIFT_NORM = prove
 (`!S (c:real->complex) y.
        FINITE S /\ &0 < y
        ==> norm(vsum S (\g. c g * Cx y cpow
                                   (Cx(&1 / &2) + ii * Cx g - Cx(&1)))) pow 2 =
            inv(y pow 2) *
            norm(vsum S (\g. c g *
                             Cx y cpow (Cx(&1 / &2) + ii * Cx g))) pow 2`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `vsum S (\g. c g * Cx y cpow (Cx(&1 / &2) + ii * Cx g - Cx(&1))) =
    vsum S (\g. (c:real->complex) g * Cx y cpow (Cx(&1 / &2) + ii * Cx g)) *
    inv(Cx y)`
  SUBST1_TAC THENL
   [ASM_SIMP_TAC[GSYM VSUM_COMPLEX_RMUL] THEN MATCH_MP_TAC VSUM_EQ THEN
    REPEAT STRIP_TAC THEN
    REWRITE_TAC[COMPLEX_RING `a + b - Cx(&1) = (a + b) - Cx(&1)`] THEN
    ASM_SIMP_TAC[CPOW_SUB; CPOW_N; CX_INJ; COMPLEX_POW_1; complex_div;
                 COMPLEX_MUL_ASSOC; REAL_LT_IMP_NZ];
    REWRITE_TAC[COMPLEX_NORM_MUL; COMPLEX_NORM_INV; COMPLEX_NORM_CX;
                REAL_POW_MUL; REAL_POW_INV; REAL_POW2_ABS] THEN
    REAL_ARITH_TAC]);;

(* ------------------------------------------------------------------------- *)
(* The sum over the low ordinates at a point, by the inequality of Cauchy    *)
(* and Schwarz. For a finite set S, coefficients c(g), 0 < X <= x and        *)
(* h >= 0, let q(y) be the square of the absolute value of the sum over S of *)
(* c(g) y^rho, rho = 1/2 + i g. Then                                         *)
(*   |sum over S of c(g) ((x + h)^rho - x^rho) / rho|^2                      *)
(*     <= (h / X^2) (the integral of q over [x, x + h]).                     *)
(* For the sum is the integral over [x, x + h] of V(v), the sum of           *)
(* c(g) v^(rho - 1) (SMS_POWER_DIFFERENCE), and |V(v)|^2 = q(v) / v^2        *)
(* (SMS_POWER_SHIFT_NORM), which is integrable as the product of q           *)
(* (CM_MEAN_SQUARE_INTEGRABLE of Extras/zero_pair_sums.ml) and a function    *)
(* that decreases (REAL_INTEGRABLE_DECREASING_PRODUCT) and is at most        *)
(* q(v) / X^2. So the square of the integral is at most h times the integral *)
(* of |V|^2 (CM_SEGMENT_SQUARE of Extras/cramer_mean_value.ml).              *)
(* ------------------------------------------------------------------------- *)

let SMS_LOW_POINT = prove
 (`!S (c:real->complex) X x h.
        FINITE S /\ &0 < X /\ X <= x /\ &0 <= h
        ==> norm(vsum S (\g. c g * (Cx(x + h) cpow (Cx(&1 / &2) + ii * Cx g) -
                                    Cx x cpow (Cx(&1 / &2) + ii * Cx g)) /
                                   (Cx(&1 / &2) + ii * Cx g))) pow 2
            <= (h * inv(X pow 2)) *
               real_integral (real_interval[x,x + h])
                 (\y. norm(vsum S
                            (\g. c g *
                                 Cx y cpow (Cx(&1 / &2) + ii * Cx g))) pow 2)`,
  REPEAT STRIP_TAC THEN
  ABBREV_TAC
   `q = \y. norm(vsum S (\g. (c:real->complex) g *
                             Cx y cpow (Cx(&1 / &2) + ii * Cx g))) pow 2` THEN
  ABBREV_TAC
   `V = \y. vsum S (\g. (c:real->complex) g * Cx y cpow
                        (Cx(&1 / &2) + ii * Cx g - Cx(&1)))` THEN
  SUBGOAL_THEN
   `(q:real->real) real_integrable_on real_interval[x,x + h] /\
    (!y. &0 <= q y) /\
    (!y. x <= y ==> norm((V:real->complex) y) pow 2 = inv(y pow 2) * q y)`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "q" THEN EXPAND_TAC "V" THEN REWRITE_TAC[REAL_LE_POW_2] THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC CM_MEAN_SQUARE_INTEGRABLE;
      REPEAT STRIP_TAC THEN MATCH_MP_TAC SMS_POWER_SHIFT_NORM] THEN
    ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!y z. &0 < y /\ y <= z ==> inv(z pow 2) <= inv(y pow 2)`
  (LABEL_TAC "inv") THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC REAL_LE_INV2 THEN CONJ_TAC THENL
     [MATCH_MP_TAC REAL_POW_LT; MATCH_MP_TAC REAL_POW_LE2] THEN
    ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(\y. norm((V:real->complex) y) pow 2) real_integrable_on
    real_interval[x,x + h]`
  ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_INTEGRABLE_EQ THEN
    EXISTS_TAC `\y. inv(y pow 2) * (q:real->real) y` THEN
    ASM_SIMP_TAC[IN_REAL_INTERVAL] THEN
    MATCH_MP_TAC REAL_INTEGRABLE_DECREASING_PRODUCT THEN
    ASM_REWRITE_TAC[IN_REAL_INTERVAL] THEN REPEAT STRIP_TAC THEN
    USE_THEN "inv" MATCH_MP_TAC THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`V:real->complex`;
    `vsum S (\g. (c:real->complex) g *
                 (Cx(x + h) cpow (Cx(&1 / &2) + ii * Cx g) -
                  Cx x cpow (Cx(&1 / &2) + ii * Cx g)) /
                 (Cx(&1 / &2) + ii * Cx g))`;
    `x:real`; `x + h:real`] CM_SEGMENT_SQUARE) THEN
  ASM_REWRITE_TAC[REAL_LE_ADDR; REAL_ARITH `(x + h) - x = h`] THEN
  ANTS_TAC THENL
   [EXPAND_TAC "V" THEN MATCH_MP_TAC SMS_POWER_DIFFERENCE THEN
    ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  MATCH_MP_TAC(REAL_ARITH `b <= c ==> a <= b ==> a <= c`) THEN
  REWRITE_TAC[GSYM REAL_MUL_ASSOC] THEN
  MATCH_MP_TAC REAL_LE_LMUL THEN ASM_SIMP_TAC[GSYM REAL_INTEGRAL_LMUL] THEN
  MATCH_MP_TAC REAL_INTEGRAL_LE THEN
  ASM_SIMP_TAC[REAL_INTEGRABLE_LMUL; IN_REAL_INTERVAL] THEN
  REPEAT STRIP_TAC THEN MATCH_MP_TAC REAL_LE_RMUL THEN ASM_REWRITE_TAC[] THEN
  USE_THEN "inv" MATCH_MP_TAC THEN ASM_REAL_ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* The mean value lemma below 3 X. For a finite set S, coefficients c(g) and *)
(* 0 < a <= b <= 3 X the integral over [a,b] of the square of the absolute   *)
(* value of the sum over S of c(g) y^rho is at most 216 X^2 times the sum    *)
(* over the pairs g, k of S of |c(g)| |c(k)| / (1 + |g - k|)^2. This is      *)
(* CM_MEAN_SQUARE of Extras/zero_pair_sums.ml with 24 b^2 <= 24 (3 X)^2: the *)
(* sum over the pairs is not negative.                                       *)
(* ------------------------------------------------------------------------- *)

let SMS_MEAN_SQUARE_BELOW = prove
 (`!S (c:real->complex) X a b.
        FINITE S /\ &0 < a /\ a <= b /\ b <= &3 * X
        ==> real_integral (real_interval[a,b])
              (\y. norm(vsum S
                         (\g. c g *
                              Cx y cpow (Cx(&1 / &2) + ii * Cx g))) pow 2)
            <= &216 * X pow 2 *
               sum S (\g. sum S (\h. norm(c g) * norm(c h) /
                                      (&1 + abs(g - h)) pow 2))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`S:real->bool`; `c:real->complex`; `a:real`; `b:real`]
    CM_MEAN_SQUARE) THEN
  ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC(REAL_ARITH
   `y * p <= (&9 * x) * p ==> i <= &24 * y * p ==> i <= &216 * x * p`) THEN
  MATCH_MP_TAC REAL_LE_RMUL THEN CONJ_TAC THENL
   [MP_TAC(SPECL [`2`; `b:real`; `&3 * X`] REAL_POW_LE2) THEN
    REWRITE_TAC[REAL_POW_MUL] THEN CONV_TAC REAL_RAT_REDUCE_CONV THEN
    DISCH_THEN MATCH_MP_TAC THEN ASM_REAL_ARITH_TAC;
    REPEAT(MATCH_MP_TAC SUM_POS_LE THEN ASM_REWRITE_TAC[] THEN
           GEN_TAC THEN DISCH_TAC) THEN
    SIMP_TAC[REAL_LE_MUL; REAL_LE_DIV; NORM_POS_LE; REAL_LE_POW_2]]);;

(* ------------------------------------------------------------------------- *)
(* The ratio r = X / h and the logarithms. For 0 < h <= X: r >= 1, and       *)
(* log(r + 2) <= 2 log(2 r), as r + 2 <= (2 r)^2 (VK_LOG_LE of               *)
(* Extras/von_koch_contour.ml), so that log^2(r + 2) <= 4 log^2(2 X / h).    *)
(* With r + 1 <= 2 r and r / (r + 1) <= 1 this gives the two inequalities    *)
(* that turn the bounds for the sums over pairs of ordinates into            *)
(* h X log^2(2 X / h).                                                       *)
(* ------------------------------------------------------------------------- *)

let SMS_RATIO_BOUNDS = prove
 (`!X h. &0 < h /\ h <= X
         ==> &0 <= X / h /\
             h pow 2 * (X / h + &1) * log(X / h + &2) pow 2
             <= &8 * h * X * log(&2 * X / h) pow 2 /\
             X pow 2 * log(X / h + &2) pow 2 / (X / h + &1)
             <= &4 * h * X * log(&2 * X / h) pow 2`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `&1 <= X / h` MP_TAC THENL
   [ASM_SIMP_TAC[REAL_LE_RDIV_EQ; REAL_MUL_LID]; ALL_TAC] THEN
  ABBREV_TAC `r = X / h` THEN DISCH_TAC THEN
  SUBGOAL_THEN `X = r * h` SUBST_ALL_TAC THENL
   [EXPAND_TAC "r" THEN UNDISCH_TAC `&0 < h` THEN CONV_TAC REAL_FIELD;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `&0 <= log(r + &2) /\ log(r + &2) <= &2 * log(&2 * r)`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL [MATCH_MP_TAC LOG_POS; MATCH_MP_TAC VK_LOG_LE] THEN
    MP_TAC(SPECL [`r - &1`; `&4 * r + &3`] REAL_LE_MUL) THEN
    ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(SPECL [`2`; `log(r + &2)`; `&2 * log(&2 * r)`] REAL_POW_LE2) THEN
  ASM_REWRITE_TAC[REAL_POW_MUL] THEN CONV_TAC REAL_RAT_REDUCE_CONV THEN
  DISCH_TAC THEN
  CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN CONJ_TAC THENL
   [MP_TAC(SPECL
     [`h pow 2 * (r + &1)`; `&2 * h pow 2 * r`; `log(r + &2) pow 2`;
      `&4 * log(&2 * r) pow 2`] REAL_LE_MUL2) THEN
    ASM_REWRITE_TAC[REAL_LE_POW_2] THEN ANTS_TAC THENL
     [CONJ_TAC THENL
       [MATCH_MP_TAC REAL_LE_MUL THEN REWRITE_TAC[REAL_LE_POW_2] THEN
        ASM_REAL_ARITH_TAC;
        MP_TAC(SPECL [`h pow 2`; `r + &1`; `&2 * r`] REAL_LE_LMUL) THEN
        REWRITE_TAC[REAL_LE_POW_2] THEN ASM_REAL_ARITH_TAC];
      REAL_ARITH_TAC];
    MP_TAC(SPECL
     [`(r * h) pow 2 / (r + &1)`; `h pow 2 * r`; `log(r + &2) pow 2`;
      `&4 * log(&2 * r) pow 2`] REAL_LE_MUL2) THEN
    ASM_REWRITE_TAC[REAL_LE_POW_2] THEN ANTS_TAC THENL
     [CONJ_TAC THENL
       [MATCH_MP_TAC REAL_LE_DIV THEN REWRITE_TAC[REAL_LE_POW_2] THEN
        ASM_REAL_ARITH_TAC;
        ASM_SIMP_TAC[REAL_LE_LDIV_EQ;
                     REAL_ARITH `&1 <= r ==> &0 < r + &1`] THEN
        MP_TAC(SPECL [`h pow 2`; `r:real`] REAL_LE_MUL) THEN
        REWRITE_TAC[REAL_LE_POW_2] THEN ASM_REAL_ARITH_TAC];
      REWRITE_TAC[real_div] THEN REAL_ARITH_TAC]]);;

(* ------------------------------------------------------------------------- *)
(* The mean square of the sum over the low ordinates. Let 0 < h <= X and let *)
(* S be a set of ordinates g with |g| <= X / h. There is a function q that   *)
(* is integrable over [X, 2 X], with an integral of at most                  *)
(* C h X log^2(2 X / h), such that for X <= x <= 2 X                         *)
(*   |sum over S of m(g) ((x + h)^rho - x^rho) / rho|^2 <= q(x).             *)
(* Let q1(y) be the square of the absolute value of the sum over S of        *)
(* m(g) y^rho, and q(x) = (h / X^2) (the integral of q1 over [x, x + h]),    *)
(* which bounds the square at x by SMS_LOW_POINT. The integral over [X, 2 X] *)
(* of the integral of q1 over [x, x + h] is at most h times the integral of  *)
(* q1 over [X, 2 X + h] (CM_MOVING_AVERAGE of Extras/cramer_mean_value.ml),  *)
(* which is at most 216 X^2 P by the mean value lemma                        *)
(* (SMS_MEAN_SQUARE_BELOW), where P is the sum over the pairs g, k of S of   *)
(* m(g) m(k) / (1 + |g - k|)^2; and P <= C0 (r + 1) log^2(r + 2), r = X / h  *)
(* (ZLH_LOW_PAIRS of Extras/zero_pairs_low_high.ml). Together the integral   *)
(* of q is at most 216 C0 h^2 (r + 1) log^2(r + 2), which is at most         *)
(* 1728 C0 h X log^2(2 X / h) (SMS_RATIO_BOUNDS).                            *)
(* ------------------------------------------------------------------------- *)

let SMS_LOW_MEAN = prove
 (`?C. !X h S.
        &0 < h /\ h <= X /\
        S SUBSET {g | abs g <= X / h /\
                      riemann_zeta(Cx(&1 / &2) + ii * Cx g) = Cx(&0)}
        ==> ?q. q real_integrable_on real_interval[X,&2 * X] /\
                real_integral (real_interval[X,&2 * X]) q
                <= C * h * X * log(&2 * X / h) pow 2 /\
                !x. X <= x /\ x <= &2 * X
                    ==> norm(vsum S
                              (\g. Cx(&(minimal k.
                                          ~(higher_complex_derivative k
                                              riemann_zeta
                                              (Cx(&1 / &2) + ii * Cx g) =
                                            Cx(&0)))) *
                                   (Cx(x + h) cpow (Cx(&1 / &2) + ii * Cx g) -
                                    Cx x cpow (Cx(&1 / &2) + ii * Cx g)) /
                                   (Cx(&1 / &2) + ii * Cx g))) pow 2
                        <= q x`,
  X_CHOOSE_THEN `C:real` (LABEL_TAC "pairs") ZLH_LOW_PAIRS THEN
  EXISTS_TAC `&1728 * abs C` THEN
  MAP_EVERY X_GEN_TAC [`X:real`; `h:real`; `S:real->bool`] THEN STRIP_TAC THEN
  MP_TAC(SPECL [`X:real`; `h:real`] SMS_RATIO_BOUNDS) THEN
  ASM_REWRITE_TAC[] THEN ABBREV_TAC `r = X / h` THEN STRIP_TAC THEN
  SUBGOAL_THEN `&0 < X /\ &0 <= h` STRIP_ASSUME_TAC THENL
   [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `FINITE(S:real->bool)` ASSUME_TAC THENL
   [ASM_MESON_TAC[FINITE_SUBSET; CM_ORDINATES_FINITE]; ALL_TAC] THEN
  ABBREV_TAC
   `c = \g. Cx(&(minimal k. ~(higher_complex_derivative k riemann_zeta
                               (Cx(&1 / &2) + ii * Cx g) = Cx(&0))))` THEN
  ABBREV_TAC
   `q = \y. norm(vsum S (\g. (c:real->complex) g *
                             Cx y cpow (Cx(&1 / &2) + ii * Cx g))) pow 2` THEN
  ABBREV_TAC
   `P = sum S (\g. sum S (\k. norm((c:real->complex) g) * norm(c k) /
                              (&1 + abs(g - k)) pow 2))` THEN
  SUBGOAL_THEN `P <= abs C * (r + &1) * log(r + &2) pow 2` ASSUME_TAC THENL
   [REMOVE_THEN "pairs" (MP_TAC o SPECL [`r:real`; `S:real->bool`]) THEN
    ASM_REWRITE_TAC[] THEN EXPAND_TAC "P" THEN EXPAND_TAC "c" THEN
    REWRITE_TAC[COMPLEX_NORM_CX; REAL_ABS_NUM] THEN
    MATCH_MP_TAC(REAL_ARITH `b <= c ==> a <= b ==> a <= c`) THEN
    MATCH_MP_TAC REAL_LE_RMUL THEN REWRITE_TAC[REAL_ABS_LE] THEN
    MATCH_MP_TAC REAL_LE_MUL THEN REWRITE_TAC[REAL_LE_POW_2] THEN
    ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(q:real->real) real_integrable_on real_interval[X,&2 * X + h] /\
    (!y. &0 <= q y) /\
    real_integral (real_interval[X,&2 * X + h]) q <= &216 * X pow 2 * P`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "q" THEN
    ASM_SIMP_TAC[CM_MEAN_SQUARE_INTEGRABLE; REAL_LE_POW_2] THEN
    MP_TAC(ISPECL [`S:real->bool`; `c:real->complex`; `X:real`; `X:real`;
                   `&2 * X + h`] SMS_MEAN_SQUARE_BELOW) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(ISPECL [`q:real->real`; `X:real`; `&2 * X`; `h:real`]
    CM_MOVING_AVERAGE) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL [ASM_REAL_ARITH_TAC; STRIP_TAC] THEN
  EXISTS_TAC
   `\x. (h * inv(X pow 2)) * real_integral (real_interval[x,x + h]) q` THEN
  ASM_SIMP_TAC[REAL_INTEGRABLE_LMUL; REAL_INTEGRAL_LMUL] THEN CONJ_TAC THENL
   [TRANS_TAC REAL_LE_TRANS `(h * inv(X pow 2)) * h * &216 * X pow 2 * P` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC REAL_LE_LMUL THEN
      ASM_SIMP_TAC[REAL_LE_MUL; REAL_LE_INV_EQ; REAL_LE_POW_2] THEN
      TRANS_TAC REAL_LE_TRANS
       `h * real_integral (real_interval[X,&2 * X + h]) q` THEN
      ASM_SIMP_TAC[REAL_LE_LMUL];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `(h * inv(X pow 2)) * h * &216 * X pow 2 * P = &216 * h pow 2 * P`
    SUBST1_TAC THENL
     [UNDISCH_TAC `&0 < X` THEN CONV_TAC REAL_FIELD; ALL_TAC] THEN
    MP_TAC(SPECL
     [`h pow 2`; `P:real`; `abs C * (r + &1) * log(r + &2) pow 2`]
     REAL_LE_LMUL) THEN
    MP_TAC(SPECL
     [`abs C`; `h pow 2 * (r + &1) * log(r + &2) pow 2`;
      `&8 * h * X * log(&2 * r) pow 2`] REAL_LE_LMUL) THEN
    ASM_REWRITE_TAC[REAL_ABS_POS; REAL_LE_POW_2] THEN REAL_ARITH_TAC;
    X_GEN_TAC `x:real` THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`S:real->bool`; `c:real->complex`; `X:real`; `x:real`;
                   `h:real`] SMS_LOW_POINT) THEN
    ASM_REWRITE_TAC[] THEN EXPAND_TAC "c" THEN REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* The integral of a function moved by h: the integral of f(x + h) over      *)
(* [a,b] is the integral of f over [a + h, b + h]. This is                   *)
(* HAS_REAL_INTEGRAL_AFFINITY of Multivariate/realanalysis.ml of HOL Light   *)
(* with the factor 1. (HAS_REAL_INTEGRAL_TRANSLATION of                      *)
(* FLT/measureintegral.ml of this repository says the same for any set; that *)
(* file and the files that it needs are not read here.)                      *)
(* ------------------------------------------------------------------------- *)

let SMS_INTEGRAL_SHIFT = prove
 (`!f a b h i. (f has_real_integral i) (real_interval[a + h,b + h])
               ==> ((\x. f(x + h)) has_real_integral i) (real_interval[a,b])`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(MP_TAC o SPECL [`&1`; `h:real`] o MATCH_MP
   (REWRITE_RULE[IMP_CONJ] HAS_REAL_INTEGRAL_AFFINITY)) THEN
  REWRITE_TAC[REAL_OF_NUM_EQ; ARITH_EQ; REAL_ABS_NUM; REAL_INV_1;
              REAL_MUL_LID] THEN
  MATCH_MP_TAC EQ_IMP THEN AP_TERM_TAC THEN
  REWRITE_TAC[EXTENSION; IN_IMAGE; IN_REAL_INTERVAL] THEN
  X_GEN_TAC `y:real` THEN EQ_TAC THENL
   [STRIP_TAC THEN ASM_REAL_ARITH_TAC;
    STRIP_TAC THEN EXISTS_TAC `y + h:real` THEN ASM_REAL_ARITH_TAC]);;

(* ------------------------------------------------------------------------- *)
(* The square of the absolute value of a difference of two complex numbers   *)
(* is at most twice the sum of the squares.                                  *)
(* ------------------------------------------------------------------------- *)

let SMS_NORM_SUB_SQUARE = prove
 (`!u v:complex. norm(u - v) pow 2 <= &2 * norm u pow 2 + &2 * norm v pow 2`,
  REPEAT GEN_TAC THEN
  MP_TAC(SPECL
   [`2`; `norm(u - v:complex)`; `norm(u:complex) + norm(v:complex)`]
   REAL_POW_LE2) THEN
  ANTS_TAC THENL [CONV_TAC NORM_ARITH; ALL_TAC] THEN
  MP_TAC(SPEC `norm(u:complex) - norm(v:complex)` REAL_LE_POW_2) THEN
  REAL_ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* The mean square of the sum over the high ordinates. Let 0 < h <= X and    *)
(* let S be a set of ordinates g with X / h < |g| <= T. There is a function  *)
(* q that is integrable over [X, 2 X], with an integral of at most           *)
(* C h X log^2(2 X / h), such that for X <= x <= 2 X                         *)
(*   |sum over S of m(g) ((x + h)^rho - x^rho) / rho|^2 <= q(x).             *)
(* Let q2(y) be the square of the absolute value of the sum over S of        *)
(* (m(g) / rho) y^rho, and q(x) = 2 q2(x + h) + 2 q2(x)                      *)
(* (SMS_NORM_SUB_SQUARE). The integral of q2(x + h) over [X, 2 X] is that of *)
(* q2 over [X + h, 2 X + h] (SMS_INTEGRAL_SHIFT). Both intervals lie in      *)
(* [X, 3 X], and over such an interval the integral of q2 is at most         *)
(* 216 X^2 P by the mean value lemma (SMS_MEAN_SQUARE_BELOW), where P is the *)
(* sum over the pairs g, k of S of                                           *)
(* m(g) m(k) / (|rho(g)| |rho(k)| (1 + |g - k|)^2); and                      *)
(* P <= C0 log^2(r + 2) / (r + 1), r = X / h (ZLH_HIGH_PAIRS of              *)
(* Extras/zero_pairs_low_high.ml). Together the integral of q is at most     *)
(* 864 C0 X^2 log^2(r + 2) / (r + 1), which is at most                       *)
(* 3456 C0 h X log^2(2 X / h) (SMS_RATIO_BOUNDS).                            *)
(* ------------------------------------------------------------------------- *)

let SMS_HIGH_MEAN = prove
 (`?C. !X h T S.
        &0 < h /\ h <= X /\
        S SUBSET {g | X / h < abs g /\ abs g <= T /\
                      riemann_zeta(Cx(&1 / &2) + ii * Cx g) = Cx(&0)}
        ==> ?q. q real_integrable_on real_interval[X,&2 * X] /\
                real_integral (real_interval[X,&2 * X]) q
                <= C * h * X * log(&2 * X / h) pow 2 /\
                !x. X <= x /\ x <= &2 * X
                    ==> norm(vsum S
                              (\g. Cx(&(minimal k.
                                          ~(higher_complex_derivative k
                                              riemann_zeta
                                              (Cx(&1 / &2) + ii * Cx g) =
                                            Cx(&0)))) *
                                   (Cx(x + h) cpow (Cx(&1 / &2) + ii * Cx g) -
                                    Cx x cpow (Cx(&1 / &2) + ii * Cx g)) /
                                   (Cx(&1 / &2) + ii * Cx g))) pow 2
                        <= q x`,
  X_CHOOSE_THEN `C:real` (LABEL_TAC "pairs") ZLH_HIGH_PAIRS THEN
  EXISTS_TAC `&3456 * abs C` THEN
  MAP_EVERY X_GEN_TAC [`X:real`; `h:real`; `t:real`; `S:real->bool`] THEN
  STRIP_TAC THEN
  MP_TAC(SPECL [`X:real`; `h:real`] SMS_RATIO_BOUNDS) THEN
  ASM_REWRITE_TAC[] THEN ABBREV_TAC `r = X / h` THEN STRIP_TAC THEN
  SUBGOAL_THEN `&0 < X` ASSUME_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `FINITE(S:real->bool)` ASSUME_TAC THENL
   [MATCH_MP_TAC FINITE_SUBSET THEN
    EXISTS_TAC `{g | abs g <= t /\
                     riemann_zeta(Cx(&1 / &2) + ii * Cx g) = Cx(&0)}` THEN
    REWRITE_TAC[CM_ORDINATES_FINITE] THEN ASM SET_TAC[];
    ALL_TAC] THEN
  ABBREV_TAC
   `c = \g. Cx(&(minimal k. ~(higher_complex_derivative k riemann_zeta
                               (Cx(&1 / &2) + ii * Cx g) = Cx(&0)))) /
            (Cx(&1 / &2) + ii * Cx g)` THEN
  ABBREV_TAC
   `q = \y. norm(vsum S (\g. (c:real->complex) g *
                             Cx y cpow (Cx(&1 / &2) + ii * Cx g))) pow 2` THEN
  ABBREV_TAC
   `P = sum S (\g. sum S (\k. norm((c:real->complex) g) * norm(c k) /
                              (&1 + abs(g - k)) pow 2))` THEN
  SUBGOAL_THEN `P <= abs C * log(r + &2) pow 2 / (r + &1)` ASSUME_TAC THENL
   [REMOVE_THEN "pairs" (MP_TAC o SPECL
     [`r:real`; `t:real`; `S:real->bool`]) THEN
    ASM_REWRITE_TAC[] THEN EXPAND_TAC "P" THEN EXPAND_TAC "c" THEN
    REWRITE_TAC[COMPLEX_NORM_DIV; COMPLEX_NORM_CX; REAL_ABS_NUM; REAL_FIELD
     `(a / p) * (b / q) / d = a * b / (p * q * d)`] THEN
    MATCH_MP_TAC(REAL_ARITH `b <= c ==> a <= b ==> a <= c`) THEN
    MATCH_MP_TAC REAL_LE_RMUL THEN REWRITE_TAC[REAL_ABS_LE] THEN
    MATCH_MP_TAC REAL_LE_DIV THEN REWRITE_TAC[REAL_LE_POW_2] THEN
    ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(!a b. &0 < a ==> (q:real->real) real_integrable_on real_interval[a,b]) /\
    (!a b. &0 < a /\ a <= b /\ b <= &3 * X
           ==> real_integral (real_interval[a,b]) q <= &216 * X pow 2 * P)`
  (CONJUNCTS_THEN2 (LABEL_TAC "int") (LABEL_TAC "mean")) THENL
   [CONJ_TAC THENL
     [EXPAND_TAC "q" THEN ASM_SIMP_TAC[CM_MEAN_SQUARE_INTEGRABLE];
      REPEAT STRIP_TAC THEN
      MP_TAC(ISPECL [`S:real->bool`; `c:real->complex`; `X:real`; `a:real`;
                     `b:real`] SMS_MEAN_SQUARE_BELOW) THEN
      ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  EXISTS_TAC `\x. &2 * (q:real->real)(x + h) + &2 * q x` THEN
  SUBGOAL_THEN
   `((\x. &2 * (q:real->real)(x + h) + &2 * q x) has_real_integral
     (&2 * real_integral (real_interval[X + h,&2 * X + h]) q +
      &2 * real_integral (real_interval[X,&2 * X]) q))
    (real_interval[X,&2 * X])`
  ASSUME_TAC THENL
   [MATCH_MP_TAC HAS_REAL_INTEGRAL_ADD THEN CONJ_TAC THEN
    MATCH_MP_TAC HAS_REAL_INTEGRAL_LMUL THENL
     [MATCH_MP_TAC SMS_INTEGRAL_SHIFT; ALL_TAC] THEN
    REWRITE_TAC[ETA_AX; GSYM HAS_REAL_INTEGRAL_INTEGRAL] THEN
    USE_THEN "int" MATCH_MP_TAC THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [ASM_MESON_TAC[real_integrable_on];
    FIRST_ASSUM(SUBST1_TAC o MATCH_MP REAL_INTEGRAL_UNIQUE) THEN
    USE_THEN "mean" (MP_TAC o SPECL [`X + h:real`; `&2 * X + h`]) THEN
    REMOVE_THEN "mean" (MP_TAC o SPECL [`X:real`; `&2 * X`]) THEN
    REPEAT(ANTS_TAC THENL [ASM_REAL_ARITH_TAC; DISCH_TAC]) THEN
    MP_TAC(SPECL
     [`X pow 2`; `P:real`; `abs C * log(r + &2) pow 2 / (r + &1)`]
     REAL_LE_LMUL) THEN
    MP_TAC(SPECL
     [`abs C`; `X pow 2 * log(r + &2) pow 2 / (r + &1)`;
      `&4 * h * X * log(&2 * r) pow 2`] REAL_LE_LMUL) THEN
    ASM_REWRITE_TAC[REAL_ABS_POS; REAL_LE_POW_2] THEN ASM_REAL_ARITH_TAC;
    X_GEN_TAC `x:real` THEN STRIP_TAC THEN REWRITE_TAC[] THEN
    SUBGOAL_THEN
     `vsum S
       (\g. Cx(&(minimal k. ~(higher_complex_derivative k riemann_zeta
                               (Cx(&1 / &2) + ii * Cx g) = Cx(&0)))) *
            (Cx(x + h) cpow (Cx(&1 / &2) + ii * Cx g) -
             Cx x cpow (Cx(&1 / &2) + ii * Cx g)) /
            (Cx(&1 / &2) + ii * Cx g)) =
      vsum S (\g. (c:real->complex) g *
                  Cx(x + h) cpow (Cx(&1 / &2) + ii * Cx g)) -
      vsum S (\g. c g * Cx x cpow (Cx(&1 / &2) + ii * Cx g))`
    SUBST1_TAC THENL
     [ASM_SIMP_TAC[GSYM VSUM_SUB] THEN MATCH_MP_TAC VSUM_EQ THEN
      REPEAT STRIP_TAC THEN EXPAND_TAC "c" THEN
      REWRITE_TAC[complex_div] THEN CONV_TAC COMPLEX_RING;
      EXPAND_TAC "q" THEN REWRITE_TAC[SMS_NORM_SUB_SQUARE]]]);;

(* ------------------------------------------------------------------------- *)
(* The integrand of the mean square is integrable. For h >= 0 and a >= 0 the *)
(* function (psi(x + h) - psi(x) - h)^2 of x is integrable over [a,b]: on    *)
(* that interval it is (f(x) - g(x))^2 with f(x) = psi(x + h) and            *)
(* g(x) = psi(x) + h (SMS_INTERVAL_SUM), and neither function decreases      *)
(* (CM_PSI_MONOTONE, CM_MONOTONE_SQUARE_INTEGRABLE of                        *)
(* Extras/cramer_mean_value.ml).                                             *)
(* ------------------------------------------------------------------------- *)

let SMS_INTERVAL_SQUARE_INTEGRABLE = prove
 (`!h a b. &0 <= h /\ &0 <= a
           ==> (\x. (sum {n | x < &n /\ &n <= x + h} mangoldt - h) pow 2)
               real_integrable_on real_interval[a,b]`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC REAL_INTEGRABLE_EQ THEN
  EXISTS_TAC
   `\x. (sum {n | 1 <= n /\ &n <= x + h} mangoldt -
         (sum {n | 1 <= n /\ &n <= x} mangoldt + h)) pow 2` THEN
  CONJ_TAC THENL
   [X_GEN_TAC `x:real` THEN REWRITE_TAC[IN_REAL_INTERVAL] THEN STRIP_TAC THEN
    MP_TAC(SPECL [`x:real`; `h:real`] SMS_INTERVAL_SUM) THEN
    ANTS_TAC THENL [ASM_REAL_ARITH_TAC; DISCH_THEN SUBST1_TAC] THEN
    REAL_ARITH_TAC;
    MP_TAC(ISPECL
     [`\x. sum {n | 1 <= n /\ &n <= x + h} mangoldt`;
      `\x. sum {n | 1 <= n /\ &n <= x} mangoldt + h`;
      `a:real`; `b:real`] CM_MONOTONE_SQUARE_INTEGRABLE) THEN
    REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
    SIMP_TAC[CM_PSI_MONOTONE; REAL_LE_RADD]]);;

(* ------------------------------------------------------------------------- *)
(* The mean square for every h. For X >= 2 and 0 <= h <= X the integral over *)
(* [X, 2 X] of (psi(x + h) - psi(x) - h)^2 is at most                        *)
(*   C X (h log^2(2 X / h) + log^4 X).                                       *)
(* For h = 0 the integrand is 0. Let h > 0. The ordinates g with |g| <= 3 X  *)
(* are the low ones, |g| <= X / h, and the high ones, X / h < |g| <= 3 X;    *)
(* let l(x) and u(x) be the sums of m(g) ((x + h)^rho - x^rho) / rho over    *)
(* the two sets. By SMS_EXPLICIT_DIFFERENCE, for X <= x <= 2 X,              *)
(*   |psi(x + h) - psi(x) - h| <= |l(x)| + |u(x)| + C1 log^2 X,              *)
(* so that, as (a + b + c)^2 <= 3 a^2 + 3 b^2 + 3 c^2,                       *)
(*   (psi(x + h) - psi(x) - h)^2 <= 3 ql(x) + 3 qh(x) + 3 C1^2 log^4 X       *)
(* with the functions ql and qh of SMS_LOW_MEAN and SMS_HIGH_MEAN. The       *)
(* integral over [X, 2 X] of the right side is at most                       *)
(*   3 (C2 + C3) h X log^2(2 X / h) + 3 C1^2 X log^4 X.                      *)
(* ------------------------------------------------------------------------- *)

let SMS_MEAN_SQUARE_ALL = prove
 (`?C. !X h. &2 <= X /\ &0 <= h /\ h <= X
             ==> (\x. (sum {n | x < &n /\ &n <= x + h} mangoldt - h) pow 2)
                 real_integrable_on real_interval[X,&2 * X] /\
                 real_integral (real_interval[X,&2 * X])
                   (\x. (sum {n | x < &n /\ &n <= x + h} mangoldt - h) pow 2)
                 <= C * X * (h * log(&2 * X / h) pow 2 + log X pow 4)`,
  X_CHOOSE_THEN `C1:real` (LABEL_TAC "formula") SMS_EXPLICIT_DIFFERENCE THEN
  X_CHOOSE_THEN `C2:real` (LABEL_TAC "low") SMS_LOW_MEAN THEN
  X_CHOOSE_THEN `C3:real` (LABEL_TAC "high") SMS_HIGH_MEAN THEN
  EXISTS_TAC `&3 * (abs C2 + abs C3) + &3 * C1 pow 2` THEN
  MAP_EVERY X_GEN_TAC [`X:real`; `h:real`] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `(\x. (sum {n | x < &n /\ &n <= x + h} mangoldt - h) pow 2)
    real_integrable_on real_interval[X,&2 * X]`
  ASSUME_TAC THENL
   [MATCH_MP_TAC SMS_INTERVAL_SQUARE_INTEGRABLE THEN ASM_REAL_ARITH_TAC;
    ASM_REWRITE_TAC[]] THEN
  SUBGOAL_THEN `&0 <= X /\ &0 <= log X pow 4` STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    REWRITE_TAC[REAL_ARITH `x pow 4 = (x pow 2) pow 2`; REAL_LE_POW_2];
    ALL_TAC] THEN
  ASM_CASES_TAC `h = &0` THENL
   [UNDISCH_THEN `h = &0` SUBST_ALL_TAC THEN
    SUBGOAL_THEN `!x. {n | x < &n /\ &n <= x + &0} = {}`
     (fun th -> REWRITE_TAC[th])
    THENL
     [REWRITE_TAC[EXTENSION; IN_ELIM_THM; NOT_IN_EMPTY] THEN REAL_ARITH_TAC;
      ALL_TAC] THEN
    REWRITE_TAC[SUM_CLAUSES; REAL_SUB_REFL] THEN
    CONV_TAC REAL_RAT_REDUCE_CONV THEN
    REWRITE_TAC[REAL_INTEGRAL_0; REAL_MUL_LZERO; REAL_ADD_LID] THEN
    REPEAT(MATCH_MP_TAC REAL_LE_MUL THEN CONJ_TAC) THEN ASM_REWRITE_TAC[] THEN
    MP_TAC(SPEC `C1:real` REAL_LE_POW_2) THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 < h` ASSUME_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  ABBREV_TAC
   `S1 = {t | abs t <= &3 * X /\ abs t <= X / h /\
              riemann_zeta(Cx(&1 / &2) + ii * Cx t) = Cx(&0)}` THEN
  ABBREV_TAC
   `S2 = {t | X / h < abs t /\ abs t <= &3 * X /\
              riemann_zeta(Cx(&1 / &2) + ii * Cx t) = Cx(&0)}` THEN
  REMOVE_THEN "low" (MP_TAC o SPECL [`X:real`; `h:real`; `S1:real->bool`]) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN EXPAND_TAC "S1" THEN SET_TAC[];
    DISCH_THEN(X_CHOOSE_THEN `ql:real->real` STRIP_ASSUME_TAC)] THEN
  REMOVE_THEN "high" (MP_TAC o SPECL
   [`X:real`; `h:real`; `&3 * X`; `S2:real->bool`]) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN EXPAND_TAC "S2" THEN REWRITE_TAC[SUBSET_REFL];
    DISCH_THEN(X_CHOOSE_THEN `qh:real->real` STRIP_ASSUME_TAC)] THEN
  SUBGOAL_THEN
   `{t | abs t <= &3 * X /\
         riemann_zeta(Cx(&1 / &2) + ii * Cx t) = Cx(&0)} = S1 UNION S2 /\
    DISJOINT (S1:real->bool) S2`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "S1" THEN EXPAND_TAC "S2" THEN
    REWRITE_TAC[DISJOINT; EXTENSION; IN_INTER; IN_UNION; IN_ELIM_THM;
                NOT_IN_EMPTY] THEN
    CONJ_TAC THEN GEN_TAC THEN
    ASM_CASES_TAC `riemann_zeta(Cx(&1 / &2) + ii * Cx x) = Cx(&0)` THEN
    ASM_REWRITE_TAC[] THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(SPEC `&3 * X` CM_ORDINATES_FINITE) THEN
  ASM_REWRITE_TAC[FINITE_UNION] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!x. x IN real_interval[X,&2 * X]
        ==> (sum {n | x < &n /\ &n <= x + h} mangoldt - h) pow 2
            <= &3 * (ql:real->real) x + &3 * qh x +
               &3 * (C1 * log X pow 2) pow 2`
  ASSUME_TAC THENL
   [X_GEN_TAC `x:real` THEN REWRITE_TAC[IN_REAL_INTERVAL] THEN STRIP_TAC THEN
    REMOVE_THEN "formula" (MP_TAC o SPECL [`X:real`; `x:real`; `h:real`]) THEN
    REPEAT(FIRST_X_ASSUM(MP_TAC o SPEC `x:real` o
      check (is_forall o concl))) THEN
    ASM_REWRITE_TAC[] THEN
    ABBREV_TAC
     `w = \t. Cx(&(minimal k. ~(higher_complex_derivative k riemann_zeta
                                 (Cx(&1 / &2) + ii * Cx t) = Cx(&0)))) *
              (Cx(x + h) cpow (Cx(&1 / &2) + ii * Cx t) -
               Cx x cpow (Cx(&1 / &2) + ii * Cx t)) /
              (Cx(&1 / &2) + ii * Cx t)` THEN
    ASM_SIMP_TAC[VSUM_UNION; RE_ADD] THEN
    MAP_EVERY (fun t -> MP_TAC(SPEC t COMPLEX_NORM_GE_RE_IM))
     [`vsum S1 (w:real->complex)`; `vsum S2 (w:real->complex)`] THEN
    MAP_EVERY ABBREV_TAC
     [`n1 = norm(vsum S1 (w:real->complex))`;
      `n2 = norm(vsum S2 (w:real->complex))`;
      `e = C1 * log X pow 2`;
      `d = sum {n | x < &n /\ &n <= x + h} mangoldt - h`] THEN
    REPEAT STRIP_TAC THEN
    MP_TAC(SPECL [`2`; `abs d`; `n1 + n2 + e:real`] REAL_POW_LE2) THEN
    ANTS_TAC THENL [ASM_REAL_ARITH_TAC; REWRITE_TAC[REAL_POW2_ABS]] THEN
    MAP_EVERY (fun t -> MP_TAC(SPEC t REAL_LE_POW_2))
     [`n1 - n2:real`; `n1 - e:real`; `n2 - e:real`] THEN
    ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`\x. (sum {n | x < &n /\ &n <= x + h} mangoldt - h) pow 2`;
    `\x. &3 * (ql:real->real) x + &3 * qh x + &3 * (C1 * log X pow 2) pow 2`;
    `real_interval[X,&2 * X]`;
    `real_integral (real_interval[X,&2 * X])
       (\x. (sum {n | x < &n /\ &n <= x + h} mangoldt - h) pow 2)`;
    `&3 * real_integral (real_interval[X,&2 * X]) ql +
     &3 * real_integral (real_interval[X,&2 * X]) qh +
     (&3 * (C1 * log X pow 2) pow 2) * (&2 * X - X)`]
   HAS_REAL_INTEGRAL_LE) THEN
  ASM_REWRITE_TAC[GSYM HAS_REAL_INTEGRAL_INTEGRAL] THEN
  ANTS_TAC THENL
   [REPEAT(MATCH_MP_TAC HAS_REAL_INTEGRAL_ADD THEN CONJ_TAC) THEN
    TRY(MATCH_MP_TAC HAS_REAL_INTEGRAL_LMUL) THEN
    ASM_REWRITE_TAC[GSYM HAS_REAL_INTEGRAL_INTEGRAL] THEN
    MATCH_MP_TAC HAS_REAL_INTEGRAL_CONST THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 <= h * X * log(&2 * X / h) pow 2` ASSUME_TAC THENL
   [REPEAT(MATCH_MP_TAC REAL_LE_MUL THEN CONJ_TAC) THEN
    ASM_REWRITE_TAC[REAL_LE_POW_2] THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(SPECL [`C2:real`; `abs C2`; `h * X * log(&2 * X / h) pow 2`]
    REAL_LE_RMUL) THEN
  MP_TAC(SPECL [`C3:real`; `abs C3`; `h * X * log(&2 * X / h) pow 2`]
    REAL_LE_RMUL) THEN
  MP_TAC(SPECL [`C1 pow 2`; `h * X * log(&2 * X / h) pow 2`] REAL_LE_MUL) THEN
  MP_TAC(SPECL [`abs C2 + abs C3`; `X * log X pow 4`] REAL_LE_MUL) THEN
  MP_TAC(SPECL [`X:real`; `log X pow 4`] REAL_LE_MUL) THEN
  ASM_REWRITE_TAC[REAL_ABS_LE; REAL_LE_POW_2] THEN ASM_REAL_ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* The fourth power of the logarithm in the range of the theorem. For X >= 2 *)
(* and log^2 X <= h <= X,                                                    *)
(*   log^4 X <= 16384 h log^2(2 X / h).                                      *)
(* If h <= sqrt X, then 2 X / h >= sqrt X and log(2 X / h) >= (log X) / 2,   *)
(* so that h log^2(2 X / h) >= log^2 X (log^2 X) / 4. If h > sqrt X, then    *)
(* log^4 X <= 4096 sqrt X (LOG_POW_LE_RPOW of Extras/log_power_bound.ml)     *)
(* and log(2 X / h) >= log 2 >= 1/2 (LOG_2_BOUNDS of Examples/mangoldt.ml of *)
(* HOL Light).                                                               *)
(* ------------------------------------------------------------------------- *)

let SMS_LOG_FOURTH_BOUND = prove
 (`!X h. &2 <= X /\ log X pow 2 <= h /\ h <= X
         ==> log X pow 4 <= &16384 * h * log(&2 * X / h) pow 2`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `&0 < X /\ &1 / &2 <= log X` STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    TRANS_TAC REAL_LE_TRANS `log(&2)` THEN REWRITE_TAC[LOG_2_BOUNDS] THEN
    MATCH_MP_TAC LOG_MONO_LE_IMP THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(SPECL [`2`; `&1 / &2`; `log X`] REAL_POW_LE2) THEN
  ASM_REWRITE_TAC[] THEN CONV_TAC REAL_RAT_REDUCE_CONV THEN DISCH_TAC THEN
  SUBGOAL_THEN `&0 < h` ASSUME_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  REWRITE_TAC[REAL_ARITH `&2 * X / h = (&2 * X) / h`] THEN
  ABBREV_TAC `r = (&2 * X) / h` THEN
  SUBGOAL_THEN `&2 <= r` ASSUME_TAC THENL
   [EXPAND_TAC "r" THEN ASM_SIMP_TAC[REAL_LE_RDIV_EQ] THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `&1 / &2 <= log r` ASSUME_TAC THENL
   [TRANS_TAC REAL_LE_TRANS `log(&2)` THEN REWRITE_TAC[LOG_2_BOUNDS] THEN
    MATCH_MP_TAC LOG_MONO_LE_IMP THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 <= sqrt X /\ sqrt X * sqrt X = X` STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[SQRT_POS_LE; REAL_LT_IMP_LE; GSYM REAL_POW_2; SQRT_POW_2];
    ALL_TAC] THEN
  ASM_CASES_TAC `h <= sqrt X` THENL
   [SUBGOAL_THEN `log X / &2 <= log r` ASSUME_TAC THENL
     [ASM_SIMP_TAC[GSYM LOG_SQRT] THEN MATCH_MP_TAC LOG_MONO_LE_IMP THEN
      CONJ_TAC THENL
       [MATCH_MP_TAC SQRT_POS_LT THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
      EXPAND_TAC "r" THEN ASM_SIMP_TAC[REAL_LE_RDIV_EQ] THEN
      MP_TAC(SPECL [`sqrt X`; `h:real`; `sqrt X`] REAL_LE_LMUL) THEN
      ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC;
      ALL_TAC] THEN
    MP_TAC(SPECL [`2`; `log X / &2`; `log r`] REAL_POW_LE2) THEN
    ANTS_TAC THENL [ASM_REAL_ARITH_TAC; DISCH_TAC] THEN
    MP_TAC(SPECL [`log X pow 2`; `h:real`; `(log X / &2) pow 2`;
                  `log r pow 2`] REAL_LE_MUL2) THEN
    ASM_REWRITE_TAC[REAL_LE_POW_2] THEN
    MP_TAC(SPECL [`h:real`; `log r pow 2`] REAL_LE_MUL) THEN
    REWRITE_TAC[REAL_LE_POW_2] THEN ASM_REAL_ARITH_TAC;
    MP_TAC(SPECL [`4`; `&1 / &2`; `X:real`] LOG_POW_LE_RPOW) THEN
    ANTS_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    ASM_SIMP_TAC[RPOW_SQRT; REAL_LT_IMP_LE] THEN
    CONV_TAC REAL_RAT_REDUCE_CONV THEN DISCH_TAC THEN
    MP_TAC(SPECL [`2`; `&1 / &2`; `log r`] REAL_POW_LE2) THEN
    ASM_REWRITE_TAC[] THEN CONV_TAC REAL_RAT_REDUCE_CONV THEN DISCH_TAC THEN
    MP_TAC(SPECL [`sqrt X`; `h:real`; `&1 / &4`; `log r pow 2`]
      REAL_LE_MUL2) THEN
    ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC]);;

(* ------------------------------------------------------------------------- *)
(* Selberg's mean square. In the range log^2 X <= h <= X the term log^4 X of *)
(* SMS_MEAN_SQUARE_ALL is at most 16384 h log^2(2 X / h)                     *)
(* (SMS_LOG_FOURTH_BOUND).                                                   *)
(* ------------------------------------------------------------------------- *)

let SELBERG_MEAN_SQUARE = prove
 (`?C. !X h. &2 <= X /\ log X pow 2 <= h /\ h <= X
             ==> (\x. (sum {n | x < &n /\ &n <= x + h} mangoldt - h) pow 2)
                 real_integrable_on real_interval[X,&2 * X] /\
                 real_integral (real_interval[X,&2 * X])
                   (\x. (sum {n | x < &n /\ &n <= x + h} mangoldt - h) pow 2)
                 <= C * h * X * log(&2 * X / h) pow 2`,
  X_CHOOSE_TAC `C:real` SMS_MEAN_SQUARE_ALL THEN
  EXISTS_TAC `&16385 * abs C` THEN
  MAP_EVERY X_GEN_TAC [`X:real`; `h:real`] THEN STRIP_TAC THEN
  SUBGOAL_THEN `&0 <= h` ASSUME_TAC THENL
   [MP_TAC(SPEC `log X` REAL_LE_POW_2) THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`X:real`; `h:real`]) THEN
  ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC MONO_AND THEN REWRITE_TAC[] THEN
  MATCH_MP_TAC(REAL_ARITH `b <= c ==> a <= b ==> a <= c`) THEN
  MP_TAC(SPECL [`X:real`; `h:real`] SMS_LOG_FOURTH_BOUND) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(SPECL
   [`C:real`; `X * (h * log(&2 * X / h) pow 2 + log X pow 4)`;
    `X * &16385 * h * log(&2 * X / h) pow 2`] REAL_LE_LMUL_ABS) THEN
  ANTS_TAC THENL [ALL_TAC; REAL_ARITH_TAC] THEN
  SUBGOAL_THEN `&0 <= h * log(&2 * X / h) pow 2 /\ &0 <= log X pow 4`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[REAL_LE_MUL; REAL_LE_POW_2] THEN
    REWRITE_TAC[REAL_ARITH `x pow 4 = (x pow 2) pow 2`; REAL_LE_POW_2];
    ALL_TAC] THEN
  CONJ_TAC THENL [MATCH_MP_TAC REAL_LE_MUL; MATCH_MP_TAC REAL_LE_LMUL] THEN
  ASM_REAL_ARITH_TAC);;

prioritize_real();;
prioritize_num();;
