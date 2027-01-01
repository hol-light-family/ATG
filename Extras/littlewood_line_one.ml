(* ========================================================================= *)
(* Littlewood's bounds on the line Re s = 1: by the Riemann hypothesis,      *)
(* zeta(1 + i t) and 1 / zeta(1 + i t) are O(log log |t|), and               *)
(* zeta'/zeta(s) is O(log log |t|) in the closed half-plane Re s >= 1.       *)
(*                                                                           *)
(*   LITTLEWOOD_ZETA_LINE_1                                                  *)
(*     |- ?C. &0 < C /\                                                      *)
(*            !t. &3 <= abs t                                                *)
(*                ==> inv(C * log(log(abs t)))                               *)
(*                    <= norm(riemann_zeta(Cx(&1) + ii * Cx t)) /\           *)
(*                    norm(riemann_zeta(Cx(&1) + ii * Cx t))                 *)
(*                    <= C * log(log(abs t))                                 *)
(*   LITTLEWOOD_ZETA_LOGDERIV                                                *)
(*     |- ?C. !s. &1 <= Re s /\ &3 <= abs(Im s)                              *)
(*                ==> norm(complex_derivative riemann_zeta s /               *)
(*                         riemann_zeta s)                                   *)
(*                    <= C * log(log(abs(Im s)))                             *)
(*                                                                           *)
(* In the usual notation, s = sigma + i t: there is a constant C > 0 with    *)
(*   1 / (C log log |t|) <= |zeta(1 + i t)| <= C log log |t|                 *)
(* for all real t with |t| >= 3, and there is a constant C with              *)
(*   |zeta'/zeta(sigma + i t)| <= C log log |t|                              *)
(* for sigma >= 1 and |t| >= 3. These are theorems of J. E. Littlewood under *)
(* the Riemann hypothesis ("On the Riemann zeta-function", Proceedings of    *)
(* the London Mathematical Society 24, 1926; "On the function                *)
(* 1/zeta(1 + t i)", the same Proceedings 27, 1928); see E. C. Titchmarsh,   *)
(* The theory of the Riemann zeta-function, chapter XIV, and H. L.           *)
(* Montgomery and R. C. Vaughan, Multiplicative number theory I, chapter 13. *)
(* Littlewood's theorems have constants:                                     *)
(*   |zeta(1 + i t)| <= (2 exp(gamma) + o(1)) log log t,                     *)
(*   1 / |zeta(1 + i t)| <= (12 exp(gamma) / pi^2 + o(1)) log log t,         *)
(* gamma the constant of Euler. The constants are not proved here: C is      *)
(* some constant. The Riemann hypothesis is a theorem of this repository     *)
(* (RH_MAIN_RIEMANN_HYPOTHESIS, RH/riemann_hypothesis.ml), so the statements *)
(* have no hypothesis. In them:                                              *)
(*                                                                           *)
(* - riemann_zeta is the zeta function of HOL Light (Multivariate/zeta.ml),  *)
(*   a function on the whole plane; t is a real number, Cx embeds the real   *)
(*   numbers in the complex numbers, ii is the imaginary unit, and           *)
(*   complex_derivative riemann_zeta s is zeta'(s).                          *)
(* - The condition |t| >= 3 makes log log |t| positive (log log 3 is about   *)
(*   0.094), and it keeps s away from the pole of zeta at 1. The constants   *)
(*   C depend on nothing.                                                    *)
(* - The second statement has no upper bound for Re s, and it holds on the   *)
(*   line Re s = 1 itself, where zeta has no zero.                           *)
(*                                                                           *)
(* Both are the case of the function Z(s) = (s - 1) zeta(s), which is        *)
(* rh_zeta_continuation of RH/rh_rational.ml, of two theorems for the        *)
(* admissible functions of Extras/von_koch_zeta.ml; these serve the          *)
(* L-functions of the Dirichlet characters as well                           *)
(* (Extras/littlewood_lfunctions.ml). vk_admissible m K f says that f is     *)
(* entire, that K >= 1 and |f(s)| <= K (|s| + 1)^m for Re s >= 1/10, and     *)
(* that |f(2 + i t)| >= 1/4 for all real t. Let f be such a function whose   *)
(* zeros in Re s > 0 lie on the line Re s = 1/2, and let, for Re s > 1,      *)
(*     e / (s - 1) - f'/f(s) = the sum of the a(n) n^(-s) over n >= 1        *)
(* with a real number e, |e| <= 1, and with |a(n)| <= Lambda(n) for n >= 1,  *)
(* where Lambda is the function of von Mangoldt (the sum is dseries a s of   *)
(* Sieve/dseries.ml of HOL Light). The function Z is the case m = 2,         *)
(* K = 12, e = 1, a = Lambda (VK_XI_ADMISSIBLE, VK_XI_ZERO_HALF,             *)
(* VK_XI_LD_DSERIES); for the L-function of a character that is not          *)
(* principal, e = 0. In both theorems the constant C is chosen before m, K,  *)
(* f, e and a:                                                               *)
(*                                                                           *)
(*   LW_LOGDERIV_GENERAL                                                     *)
(*     |- ?C. !m K f e a s.                                                  *)
(*            vk_admissible m K f /\                                         *)
(*            (!s. f s = Cx(&0) /\ &0 < Re s ==> Re s = &1 / &2) /\          *)
(*            abs e <= &1 /\                                                 *)
(*            (!n. 1 <= n ==> norm(a n) <= mangoldt n) /\                    *)
(*            (!s. &1 < Re s                                                 *)
(*                 ==> Cx e / (s - Cx(&1)) -                                 *)
(*                     complex_derivative f s / f s =                        *)
(*                     dseries a s) /\                                       *)
(*            &1 <= Re s /\ (e = &0 \/ &1 <= abs(Im s))                      *)
(*            ==> norm(Cx e / (s - Cx(&1)) -                                 *)
(*                     complex_derivative f s / f s)                         *)
(*                <= C * log(log K + (&m + &1) * log(abs(Im s) + &2) +       *)
(*                           &2)                                             *)
(*   LW_LINE_ONE_GENERAL                                                     *)
(*     |- ?C. &0 < C /\                                                      *)
(*            !m K f e a t.                                                  *)
(*               vk_admissible m K f /\                                      *)
(*               (!s. f s = Cx(&0) /\ &0 < Re s ==> Re s = &1 / &2) /\       *)
(*               abs e <= &1 /\                                              *)
(*               (!n. 1 <= n ==> norm(a n) <= mangoldt n) /\                 *)
(*               (!s. &1 < Re s                                              *)
(*                    ==> Cx e / (s - Cx(&1)) -                              *)
(*                        complex_derivative f s / f s =                     *)
(*                        dseries a s) /\                                    *)
(*               (e = &0 \/ &1 <= abs t)                                     *)
(*               ==> norm(f(Cx(&1) + ii * Cx t))                             *)
(*                   <= C * log(log K + (&m + &1) * log(abs t + &2) +        *)
(*                              &2) *                                        *)
(*                      norm(f(Cx(&2) + ii * Cx t)) /\                       *)
(*                   norm(f(Cx(&2) + ii * Cx t))                             *)
(*                   <= C * log(log K + (&m + &1) * log(abs t + &2) +        *)
(*                              &2) *                                        *)
(*                      norm(f(Cx(&1) + ii * Cx t))                          *)
(*                                                                           *)
(* With X = log K + (m + 1) log(|t| + 2) >= 1/2 and l = log(X + 2) >= 1/2,   *)
(* where t = Im s: |e / (s - 1) - f'/f(s)| <= C l in the closed half-plane   *)
(* Re s >= 1, and each of |f(1 + i t)| and |f(2 + i t)| is at most C l       *)
(* times the other. If e is not 0, then |t| >= 1 is asked: the function      *)
(* e / (s - 1) - f'/f(s) has a pole at 1 (for Z it is -zeta'/zeta). The      *)
(* value at 2 + i t is there to normalize f; for Z it lies between |t|/8     *)
(* and 3 |t|.                                                                *)
(*                                                                           *)
(* The route, for such m, K, f, e and a. The classical proofs reach the      *)
(* Dirichlet series from smoothed sums of its coefficients; here the         *)
(* smoothing is the weight of Cesaro, 1 - n/x, for which                     *)
(* Extras/von_koch_cesaro.ml has the estimate.                               *)
(* - The sums of Cesaro. By LW_CESARO_TWIST of Extras/littlewood_cesaro.ml   *)
(*   the sum of the a(n) n^(-i t) (1 - n/x) over n <= x is                   *)
(*       e x^(1 - i t) / ((1 - i t) (2 - i t))                               *)
(*   up to C sqrt x X, for x >= 1 (the theorem for the kernel of             *)
(*   Extras/von_koch_cesaro.ml, applied to s |-> f(s + i t)). At an integer  *)
(*   x = N, times N: the sum of the a(n) n^(-i t) (N - n) over n <= N is     *)
(*   e N^(2 - i t) / ((1 - i t) (2 - i t)) up to C X N^(3/2)                 *)
(*   (LW_CESARO_NUM).                                                        *)
(* - The Dirichlet series (LW_LOGDERIV_OPEN). At s = sigma + i t it is the   *)
(*   series of the a(n) n^(-i t) at the real point sigma                     *)
(*   (LW_TWIST_DSERIES). For 1 < sigma <= 2, LW_DSERIES_LINE of              *)
(*   Extras/littlewood_summation.ml (summation by parts twice) bounds it by  *)
(*   A (1 + log(C X + 2)), which is at most C' l. For sigma > 2 it is at     *)
(*   most 12 (LH_LAMBDA_DSERIES_RIGHT of Extras/lindelof_hypothesis.ml).     *)
(* - The line (LW_LOGDERIV_GENERAL). The function e / (s - 1) - f'/f(s) is   *)
(*   continuous at the points of the line Re s = 1 that are allowed, for f   *)
(*   has no zero there, and the bound depends on t only: it holds on the     *)
(*   line as well.                                                           *)
(* - A logarithm. In the half-plane Re s > 1/2, f = exp(h) with a            *)
(*   holomorphic h, and h' = f'/f (LH_LOG, LH_LOG_DERIV of                   *)
(*   Extras/lindelof_hypothesis.ml); |f| = exp(Re h). Let d = 1 / (2 l), so  *)
(*   that 0 < d <= 1.                                                        *)
(* - From 1 + i t to 1 + d + i t. There |f'/f| <= |C| l + 1, so that h       *)
(*   changes by at most (|C| l + 1) d <= |C|/2 + 1.                          *)
(* - From 1 + d + i t to 2 + i t. There |f'/f(s)| <= 1 / (sigma - 1) + B     *)
(*   (LW_LOGDERIV_POLE): the Dirichlet series of a is at most that of        *)
(*   Lambda at sigma (LW_DSERIES_MAJORANT), which is                         *)
(*   1 / (sigma - 1) - Z'/Z(sigma), and Z'/Z is bounded on the interval      *)
(*   [1,2] of the real line, where Z has no zero (LW_LAMBDA_PARTIAL). The    *)
(*   mean value theorem for the real part of B s + log(s - 1 - i t) - h(s)   *)
(*   and of B s + log(s - 1 - i t) + h(s), whose derivatives have real       *)
(*   parts >= 0 on the segment, shows that Re h changes by at most           *)
(*   log(1 / d) + B = log(2 l) + B (LW_LOG_SEGMENT).                         *)
(* - Together (LW_LINE_ONE_GENERAL):                                         *)
(*       |Re h(1 + i t) - Re h(2 + i t)| <= log(2 l) + |C|/2 + B + 1,        *)
(*   so that each of |f(1 + i t)|, |f(2 + i t)| is at most                   *)
(*   2 exp(|C| + B + 1) l times the other.                                   *)
(* - zeta on the line 1. For Z, X = log 12 + 3 log(|t| + 2), and for         *)
(*   |t| >= 3, l <= c log log |t| (LW_LOG_LOG). As                           *)
(*   Z(1 + i t) = i t zeta(1 + i t), and as |Z(2 + i t)| lies between |t|/8  *)
(*   and 3 |t| (LW_XI_LINE_2, from ZH_XI_OVER_S_RIGHT of                     *)
(*   Extras/zeta_halfplane.ml), the two inequalities of LW_LINE_ONE_GENERAL  *)
(*   give the theorem (LW_SANDWICH).                                         *)
(* - zeta'/zeta. At a point s other than the pole and the zeros,             *)
(*   zeta'/zeta(s) = Z'/Z(s) - 1 / (s - 1) (LH_ZETA_LOGDERIV), which is      *)
(*   minus the function of LW_LOGDERIV_GENERAL for Z.                        *)
(* The two general theorems are proved from their hypotheses: of the zeros   *)
(* of f they use the condition that is written in them (for the sums of      *)
(* Cesaro and for the logarithm of f), and of zeta only the Dirichlet        *)
(* series of Z'/Z and that zeta has no zero in Re s >= 1. The Riemann        *)
(* hypothesis enters as that condition for Z (VK_XI_ZERO_HALF), in the two   *)
(* theorems on zeta.                                                         *)
(*                                                                           *)
(* Lemmas:                                                                   *)
(*   LW_LOG_BOUNDS          log(X + 2) >= 1/2                                *)
(*   LW_CESARO_NUM          the sums of a(n) n^(-i t) (N - n) over n <= N    *)
(*   LW_TWIST_DSERIES       the series at sigma + i t as a series at sigma   *)
(*   LW_LOGDERIV_OPEN       the bound for e/(s - 1) - f'/f(s) in Re s > 1    *)
(*   LW_POLE_TERM           |e / (s - 1)| <= 1                               *)
(*   LW_LAMBDA_PARTIAL      the sums of Lambda(n) n^(-x), 1 < x <= 2, are    *)
(*                          at most 1 / (x - 1) + B                          *)
(*   LW_DSERIES_MAJORANT    a Dirichlet series with |a(n)| <= Lambda(n) is   *)
(*                          at most 1 / (Re s - 1) + B for 1 < Re s <= 2     *)
(*   LW_DSERIES_RIGHT       |f'/f(s)| <= 2 / (Re s - 1) + B, 1 < Re s <= 2   *)
(*   LW_LOGDERIV_POLE       |f'/f(s)| <= 1 / (Re s - 1) + B there, if e = 0  *)
(*                          or |Im s| >= 1                                   *)
(*   LW_LOG_SEGMENT         the mean value theorem against a logarithm       *)
(*   LW_LOG_LOG             log(X + 2) <= c log log |t| for Z, |t| >= 3      *)
(*   LW_SANDWICH            the arithmetic of the two-sided bound            *)
(*   LW_XI_LINE_2           |t|/8 <= |Z(2 + i t)| <= 3 |t| for |t| >= 3      *)
(* LW_DSERIES_RIGHT has no condition on Im s and is not used below: it       *)
(* serves Extras/littlewood_critical_line.ml, as LW_XI_LINE_2 does too.      *)
(*                                                                           *)
(* Needs: Extras/littlewood_cesaro.ml (LW_CESARO_TWIST,                      *)
(* LW_TWIST_LOG_BOUND), Extras/littlewood_summation.ml (LW_DSERIES_LINE),    *)
(* Extras/lindelof_hypothesis.ml (LH_LOG, LH_LOG_DERIV,                      *)
(* LH_LAMBDA_DSERIES_RIGHT, LH_ZETA_LOGDERIV), Extras/zeta_halfplane.ml      *)
(* (ZH_XI_OVER_S_RIGHT), Extras/von_koch_zeta.ml (vk_admissible,             *)
(* VK_XI_ADMISSIBLE, VK_XI_ZERO_HALF), Extras/von_koch_contour.ml            *)
(* (VK_XI_LD_DSERIES, VK_MANGOLDT_BOUND), RH/rh_rational.ml                  *)
(* (rh_zeta_continuation) and RH/rh_primes_zeta.ml (RH_PRIMES_ZETA_XI_EQ,    *)
(* RH_PRIMES_ZETA_XI_ZERO, RH_PRIMES_ZETA_XI_NONZERO,                        *)
(* RH_PRIMES_ZETA_XI_HOLOMORPHIC). Of HOL Light: Examples/mangoldt.ml        *)
(* (LOG_2_BOUNDS, MANGOLDT_POS_LE), Sieve/nt.ml (LOG_3_LOWER),               *)
(* Sieve/dseries.ml (dseries, NORM_DIV_CPOW_NUM, DSERIES_NORM_BOUND,         *)
(* DSERIES_ABS_SUMMABLE), Sieve/perron.ml (SEGMENT_COMPONENTS) and           *)
(* Multivariate/cauchy.ml with the files below it:                           *)
(* PARTIAL_SUMS_COMPONENT_LE_INFSUM and COMPACT_CONTINUOUS_IMAGE             *)
(* (topology.ml), COMPACT_SEGMENT (convex.ml), IN_SEGMENT_CX_GEN             *)
(* (complexes.ml), COMPLEX_MVT_LINE, COMPLEX_DIFFERENTIABLE_BOUND,           *)
(* CONTINUOUS_COMPLEX_DIV_AT and the rules for complex derivatives           *)
(* (canal.ml), and the logarithms and powers with LOG_MUL,                   *)
(* LOG_MONO_LE_IMP, LOG_INV, CX_LOG, CX_RPOW, CPOW_ADD and RPOW_SQRT         *)
(* (transcendentals.ml). The files of Multivariate/ are all read by the      *)
(* load of RH/riemann_hypothesis.ml, which the first file needed here        *)
(* reads; the file Extras/littlewood_summation.ml reads HOL Light alone      *)
(* and comes last.                                                           *)
(* Priority: complex.                                                        *)
(* ========================================================================= *)

type_invention_error := false;;
needs "Extras/lindelof_hypothesis.ml";;
type_invention_error := false;;
needs "RH/rh_rational.ml";;
type_invention_error := false;;
needs "RH/rh_primes_zeta.ml";;
type_invention_error := false;;
needs "Extras/von_koch_zeta.ml";;
type_invention_error := false;;
needs "Extras/von_koch_contour.ml";;
type_invention_error := false;;
needs "Extras/zeta_halfplane.ml";;
type_invention_error := false;;
needs "Extras/littlewood_cesaro.ml";;
type_invention_error := false;;
needs "Multivariate/cauchy.ml";;
type_invention_error := false;;
needs "Examples/mangoldt.ml";;
type_invention_error := false;;
needs "Sieve/nt.ml";;
type_invention_error := false;;
needs "Sieve/dseries.ml";;
type_invention_error := false;;
needs "Sieve/perron.ml";;
type_invention_error := false;;
needs "Extras/littlewood_summation.ml";;
prioritize_num();;
prioritize_complex();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* The logarithm of the bounds. For K >= 1 the quantity                      *)
(* X = log K + (m + 1) log(|t| + 2) is at least 1/2 (LW_TWIST_LOG_BOUND of   *)
(* Extras/littlewood_cesaro.ml), so that log(X + 2) >= log 2 >= 1/2          *)
(* (LOG_2_BOUNDS of Examples/mangoldt.ml).                                   *)
(* ------------------------------------------------------------------------- *)

let LW_LOG_BOUNDS = prove
 (`!m K t. &1 <= K
           ==> &1 / &2 <= log(log K + (&m + &1) * log(abs t + &2) + &2)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(MP_TAC o SPECL [`m:num`; `t:real`] o
    MATCH_MP (ONCE_REWRITE_RULE[SWAP_FORALL_THM] LW_TWIST_LOG_BOUND)) THEN
  MP_TAC(SPECL [`&2`; `log K + (&m + &1) * log(abs t + &2) + &2`]
    LOG_MONO_LE_IMP) THEN
  MP_TAC LOG_2_BOUNDS THEN REAL_ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* The sums of Cesaro at an integer N >= 1. Let c(n) = a(n) n^(-i t). By     *)
(* LW_CESARO_TWIST of Extras/littlewood_cesaro.ml at x = N the sum of the    *)
(* c(n) (1 - n/N) over n <= N is e N^(1 - i t) / ((1 - i t) (2 - i t)) up    *)
(* to C sqrt N X. Multiplied by N: the sum of the c(n) (N - n) over n <= N   *)
(* is e N^(2 - i t) / ((1 - i t) (2 - i t)) up to C X N^(3/2), as            *)
(* N sqrt N = N^(3/2). The constant is taken >= 0.                           *)
(* ------------------------------------------------------------------------- *)

let LW_CESARO_NUM = prove
 (`?C. &0 <= C /\
       !m K f e a t N.
        vk_admissible m K f /\
        (!s. f s = Cx(&0) /\ &0 < Re s ==> Re s = &1 / &2) /\
        abs e <= &1 /\
        (!n. 1 <= n ==> norm(a n) <= mangoldt n) /\
        (!s. &1 < Re s
             ==> Cx e / (s - Cx(&1)) - complex_derivative f s / f s =
                 dseries a s) /\
        1 <= N
        ==> norm(vsum(1..N)
                   (\n. a n / Cx(&n) cpow (ii * Cx t) * Cx(&N - &n)) -
                 Cx e * Cx(&N) cpow (Cx(&2) - ii * Cx t) /
                 ((Cx(&1) - ii * Cx t) * (Cx(&2) - ii * Cx t)))
            <= (C * (log K + (&m + &1) * log(abs t + &2))) *
               &N rpow (&3 / &2)`,
  X_CHOOSE_TAC `C:real` LW_CESARO_TWIST THEN EXISTS_TAC `abs C` THEN
  REWRITE_TAC[REAL_ABS_POS] THEN REPEAT STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPECL
   [`m:num`; `K:real`; `f:complex->complex`; `e:real`; `a:num->complex`;
    `t:real`; `&N`]) THEN
  ASM_REWRITE_TAC[REAL_OF_NUM_LE; GSYM numseg] THEN
  SUBGOAL_THEN `~(Cx(&N) = Cx(&0))` ASSUME_TAC THENL
   [REWRITE_TAC[CX_INJ; REAL_OF_NUM_EQ] THEN ASM_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN
   `vsum(1..N) (\n. a n / Cx(&n) cpow (ii * Cx t) * Cx(&N - &n)) -
    Cx e * Cx(&N) cpow (Cx(&2) - ii * Cx t) /
    ((Cx(&1) - ii * Cx t) * (Cx(&2) - ii * Cx t)) =
    Cx(&N) *
    (vsum(1..N) (\n. a n / Cx(&n) cpow (ii * Cx t) * Cx(&1 - &n / &N)) -
     Cx e * Cx(&N) cpow (Cx(&1) - ii * Cx t) /
     ((Cx(&1) - ii * Cx t) * (Cx(&2) - ii * Cx t)))`
  SUBST1_TAC THENL
   [REWRITE_TAC[COMPLEX_SUB_LDISTRIB] THEN BINOP_TAC THENL
     [SIMP_TAC[GSYM VSUM_COMPLEX_LMUL; FINITE_NUMSEG] THEN
      MATCH_MP_TAC VSUM_EQ_NUMSEG THEN X_GEN_TAC `n:num` THEN STRIP_TAC THEN
      REWRITE_TAC[CX_SUB; CX_DIV] THEN
      UNDISCH_TAC `~(Cx(&N) = Cx(&0))` THEN CONV_TAC COMPLEX_FIELD;
      REWRITE_TAC[COMPLEX_RING
       `Cx(&2) - ii * Cx t = Cx(&1) + (Cx(&1) - ii * Cx t)`] THEN
      ASM_REWRITE_TAC[CPOW_ADD; CPOW_N; COMPLEX_POW_1] THEN
      REWRITE_TAC[complex_div] THEN CONV_TAC COMPLEX_RING];
    ALL_TAC] THEN
  REWRITE_TAC[COMPLEX_NORM_MUL; COMPLEX_NORM_CX; REAL_ABS_NUM] THEN
  SUBGOAL_THEN `&N rpow (&3 / &2) = &N * sqrt(&N)` SUBST1_TAC THENL
   [REWRITE_TAC[REAL_ARITH `&3 / &2 = &1 + &1 / &2`] THEN
    ASM_SIMP_TAC[RPOW_ADD; REAL_OF_NUM_LT; LE_1; RPOW_POW; REAL_POW_1;
                 RPOW_SQRT; REAL_POS];
    ALL_TAC] THEN
  DISCH_TAC THEN
  REWRITE_TAC[REAL_ARITH `(C * X) * N * s = N * (C * s * X:real)`] THEN
  MATCH_MP_TAC REAL_LE_LMUL THEN REWRITE_TAC[REAL_POS] THEN
  FIRST_X_ASSUM(MATCH_MP_TAC o MATCH_MP (REAL_ARITH
   `n <= a ==> a <= b ==> n <= b`)) THEN
  MATCH_MP_TAC REAL_LE_RMUL THEN REWRITE_TAC[REAL_ABS_LE] THEN
  MATCH_MP_TAC REAL_LE_MUL THEN SIMP_TAC[SQRT_POS_LE; REAL_POS] THEN
  MP_TAC(SPECL [`m:num`; `K:real`; `t:real`] LW_TWIST_LOG_BOUND) THEN
  ANTS_TAC THENL [ASM_MESON_TAC[vk_admissible]; REAL_ARITH_TAC]);;

(* ------------------------------------------------------------------------- *)
(* A Dirichlet series at s = sigma + i t is the series with the              *)
(* coefficients a(n) n^(-i t) at the real point sigma, as                    *)
(* n^s = n^sigma n^(i t).                                                    *)
(* ------------------------------------------------------------------------- *)

let LW_TWIST_DSERIES = prove
 (`!a s. dseries a s =
         dseries (\n. a n / Cx(&n) cpow (ii * Cx(Im s))) (Cx(Re s))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[dseries] THEN AP_TERM_TAC THEN
  REWRITE_TAC[FUN_EQ_THM] THEN X_GEN_TAC `n:num` THEN
  GEN_REWRITE_TAC (LAND_CONV o RAND_CONV o RAND_CONV) [COMPLEX_EXPAND] THEN
  REWRITE_TAC[CPOW_ADD; complex_div; COMPLEX_INV_MUL] THEN
  CONV_TAC COMPLEX_RING);;

(* ------------------------------------------------------------------------- *)
(* The bound for e / (s - 1) - f'/f(s) in the open half-plane Re s > 1,      *)
(* where it is the Dirichlet series of a. Let s = sigma + i t and            *)
(* c(n) = a(n) n^(-i t), so that |c(n)| = |a(n)| <= Lambda(n), and let C be  *)
(* the constant of LW_CESARO_NUM. For 1 < sigma <= 2, LW_DSERIES_LINE of     *)
(* Extras/littlewood_summation.ml with E = C X bounds the series by          *)
(* A (1 + log(C X + 2)). As C X + 2 <= (C + 1) (X + 2),                      *)
(*     log(C X + 2) <= log(C + 1) + l,     l = log(X + 2) >= 1/2,            *)
(* and the bound is at most |A| (2 (1 + log(C + 1)) + 1) l. For sigma > 2    *)
(* the series is at most 12 <= 24 l (LH_LAMBDA_DSERIES_RIGHT of              *)
(* Extras/lindelof_hypothesis.ml).                                           *)
(* ------------------------------------------------------------------------- *)

let LW_LOGDERIV_OPEN = prove
 (`?C. !m K f e a s.
        vk_admissible m K f /\
        (!s. f s = Cx(&0) /\ &0 < Re s ==> Re s = &1 / &2) /\
        abs e <= &1 /\
        (!n. 1 <= n ==> norm(a n) <= mangoldt n) /\
        (!s. &1 < Re s
             ==> Cx e / (s - Cx(&1)) - complex_derivative f s / f s =
                 dseries a s) /\
        &1 < Re s /\ (e = &0 \/ &1 <= abs(Im s))
        ==> norm(Cx e / (s - Cx(&1)) - complex_derivative f s / f s)
            <= C * log(log K + (&m + &1) * log(abs(Im s) + &2) + &2)`,
  X_CHOOSE_THEN `C:real` (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "ces"))
    LW_CESARO_NUM THEN
  X_CHOOSE_THEN `A:real` (LABEL_TAC "ser") LW_DSERIES_LINE THEN
  EXISTS_TAC `abs A * (&2 * (&1 + log(C + &1)) + &1) + &24` THEN
  REPEAT GEN_TAC THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  ASM_SIMP_TAC[] THEN
  SUBGOAL_THEN `&1 <= K` ASSUME_TAC THENL
   [ASM_MESON_TAC[vk_admissible]; ALL_TAC] THEN
  MP_TAC(SPECL [`m:num`; `K:real`; `Im s`] LW_LOG_BOUNDS) THEN
  MP_TAC(SPECL [`m:num`; `K:real`; `Im s`] LW_TWIST_LOG_BOUND) THEN
  ASM_REWRITE_TAC[REAL_ARITH `a + b + &2 = (a + b) + &2`] THEN
  ABBREV_TAC `X = log K + (&m + &1) * log(abs(Im s) + &2)` THEN
  DISCH_THEN(ASSUME_TAC o CONJUNCT2 o CONJUNCT2) THEN DISCH_TAC THEN
  SUBGOAL_THEN `&0 <= log(C + &1)` ASSUME_TAC THENL
   [MATCH_MP_TAC LOG_POS THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  ASM_CASES_TAC `Re s <= &2` THENL
   [ALL_TAC;
    MP_TAC(ISPECL [`a:num->complex`; `s:complex`]
      LH_LAMBDA_DSERIES_RIGHT) THEN
    ASM_REWRITE_TAC[] THEN
    ANTS_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    MATCH_MP_TAC(REAL_ARITH
     `&0 <= a * l /\ &1 / &2 <= l ==> n <= &12 ==> n <= (a + &24) * l`) THEN
    ASM_REWRITE_TAC[] THEN
    REPEAT(MATCH_MP_TAC REAL_LE_MUL THEN CONJ_TAC) THEN
    ASM_REAL_ARITH_TAC] THEN
  ONCE_REWRITE_TAC[LW_TWIST_DSERIES] THEN
  REMOVE_THEN "ser" (MP_TAC o SPECL
   [`\n. (a:num->complex) n / Cx(&n) cpow (ii * Cx(Im s))`; `e:real`;
    `Im s`; `C * X:real`; `Re s`]) THEN
  ASM_SIMP_TAC[NORM_DIV_CPOW_NUM; RE_MUL_II; IM_CX; REAL_NEG_0; RPOW_0;
               REAL_MUL_RID] THEN
  ANTS_TAC THENL
   [X_GEN_TAC `N:num` THEN DISCH_TAC THEN
    REMOVE_THEN "ces" (MP_TAC o SPECL
     [`m:num`; `K:real`; `f:complex->complex`; `e:real`; `a:num->complex`;
      `Im s`; `N:num`]) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `&0 <= log(C * X + &2) /\
    log(C * X + &2) <= log(C + &1) + log(X + &2)`
  STRIP_ASSUME_TAC THENL
   [SUBGOAL_THEN `&0 <= C * X` ASSUME_TAC THENL
     [MATCH_MP_TAC REAL_LE_MUL THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC LOG_POS THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    SUBGOAL_THEN `log(C + &1) + log(X + &2) = log((C + &1) * (X + &2))`
    SUBST1_TAC THENL
     [CONV_TAC SYM_CONV THEN MATCH_MP_TAC LOG_MUL THEN ASM_REAL_ARITH_TAC;
      MATCH_MP_TAC LOG_MONO_LE_IMP THEN ASM_REAL_ARITH_TAC];
    ALL_TAC] THEN
  MATCH_MP_TAC(REAL_ARITH `a <= b ==> n <= a ==> n <= b`) THEN
  TRANS_TAC REAL_LE_TRANS `abs A * (&1 + log(C + &1) + log(X + &2))` THEN
  CONJ_TAC THENL
   [TRANS_TAC REAL_LE_TRANS `abs A * (&1 + log(C * X + &2))` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC REAL_LE_RMUL THEN ASM_REAL_ARITH_TAC;
      MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REAL_ARITH_TAC];
    ALL_TAC] THEN
  MATCH_MP_TAC(REAL_ARITH
   `a * u <= a * (v * l) /\ &0 <= l ==> a * u <= (a * v + &24) * l`) THEN
  CONJ_TAC THENL [ALL_TAC; ASM_REAL_ARITH_TAC] THEN
  MATCH_MP_TAC REAL_LE_LMUL THEN REWRITE_TAC[REAL_ABS_POS] THEN
  MP_TAC(SPECL [`&1 + log(C + &1)`; `&2 * log(X + &2) - &1`]
    REAL_LE_MUL) THEN
  ASM_REAL_ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* The same bound in the closed half-plane Re s >= 1. Let Re s = 1. The      *)
(* function g(z) = e / (z - 1) - f'/f(z) is continuous at s: f is entire     *)
(* and has no zero on the line Re s = 1, and s is not 1 unless e = 0, and    *)
(* then the first term is 0 everywhere. The bound M = C log(X + 2) depends   *)
(* on Im s only, and |g(s + x)| <= M for every real x > 0 by                 *)
(* LW_LOGDERIV_OPEN. If |g(s)| were greater than M, then |g(s + x)| would    *)
(* be greater than M for all small x > 0.                                    *)
(* ------------------------------------------------------------------------- *)

let LW_LOGDERIV_GENERAL = prove
 (`?C. !m K f e a s.
        vk_admissible m K f /\
        (!s. f s = Cx(&0) /\ &0 < Re s ==> Re s = &1 / &2) /\
        abs e <= &1 /\
        (!n. 1 <= n ==> norm(a n) <= mangoldt n) /\
        (!s. &1 < Re s
             ==> Cx e / (s - Cx(&1)) - complex_derivative f s / f s =
                 dseries a s) /\
        &1 <= Re s /\ (e = &0 \/ &1 <= abs(Im s))
        ==> norm(Cx e / (s - Cx(&1)) - complex_derivative f s / f s)
            <= C * log(log K + (&m + &1) * log(abs(Im s) + &2) + &2)`,
  X_CHOOSE_THEN `C:real` (LABEL_TAC "open") LW_LOGDERIV_OPEN THEN
  EXISTS_TAC `C:real` THEN REPEAT GEN_TAC THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  REMOVE_THEN "open" (MP_TAC o SPECL
   [`m:num`; `K:real`; `f:complex->complex`; `e:real`; `a:num->complex`]) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(LABEL_TAC "open") THEN
  ASM_CASES_TAC `&1 < Re s` THENL
   [REMOVE_THEN "open" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `f holomorphic_on (:complex)` ASSUME_TAC THENL
   [ASM_MESON_TAC[vk_admissible]; ALL_TAC] THEN
  ABBREV_TAC
   `B = C * log(log K + (&m + &1) * log(abs(Im s) + &2) + &2)` THEN
  SUBGOAL_THEN
   `(\z. Cx e / (z - Cx(&1)) - complex_derivative f z / f z)
    continuous at s`
  MP_TAC THENL
   [MATCH_MP_TAC CONTINUOUS_SUB THEN CONJ_TAC THENL
     [ASM_CASES_TAC `e = &0` THENL
       [ASM_REWRITE_TAC[complex_div; COMPLEX_MUL_LZERO; CONTINUOUS_CONST];
        ALL_TAC] THEN
      MATCH_MP_TAC CONTINUOUS_COMPLEX_DIV_AT THEN
      REWRITE_TAC[CONTINUOUS_CONST] THEN CONJ_TAC THENL
       [MATCH_MP_TAC CONTINUOUS_SUB THEN
        REWRITE_TAC[CONTINUOUS_AT_ID; CONTINUOUS_CONST];
        DISCH_THEN(MP_TAC o AP_TERM `Im`) THEN
        REWRITE_TAC[IM_SUB; IM_CX] THEN ASM_REAL_ARITH_TAC];
      MATCH_MP_TAC COMPLEX_DIFFERENTIABLE_IMP_CONTINUOUS_AT THEN
      MATCH_MP_TAC COMPLEX_DIFFERENTIABLE_DIV_AT THEN
      REWRITE_TAC[ETA_AX] THEN REPEAT CONJ_TAC THENL
       [MATCH_MP_TAC HOLOMORPHIC_ON_IMP_DIFFERENTIABLE_AT THEN
        EXISTS_TAC `(:complex)` THEN
        ASM_SIMP_TAC[HOLOMORPHIC_COMPLEX_DERIVATIVE; OPEN_UNIV; IN_UNIV];
        MATCH_MP_TAC HOLOMORPHIC_ON_IMP_DIFFERENTIABLE_AT THEN
        EXISTS_TAC `(:complex)` THEN ASM_REWRITE_TAC[OPEN_UNIV; IN_UNIV];
        ASM_MESON_TAC[REAL_ARITH
         `&1 <= x ==> &0 < x /\ ~(x = &1 / &2)`]]];
    ALL_TAC] THEN
  REWRITE_TAC[continuous_at; GSYM REAL_NOT_LT] THEN
  DISCH_THEN(LABEL_TAC "cont") THEN DISCH_TAC THEN
  REMOVE_THEN "cont" (MP_TAC o SPEC
   `norm(Cx e / (s - Cx(&1)) - complex_derivative f s / f s) - B`) THEN
  ANTS_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `d:real` (CONJUNCTS_THEN2 ASSUME_TAC
   (MP_TAC o SPEC `s + Cx(d / &2)`))) THEN
  ANTS_TAC THENL
   [REWRITE_TAC[dist; COMPLEX_RING `(s + x) - s = x`; COMPLEX_NORM_CX] THEN
    ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  REMOVE_THEN "open" (MP_TAC o SPEC `s + Cx(d / &2)`) THEN
  ASM_REWRITE_TAC[RE_ADD; IM_ADD; RE_CX; IM_CX; REAL_ADD_RID] THEN
  ANTS_TAC THENL [ASM_REAL_ARITH_TAC; CONV_TAC NORM_ARITH]);;

(* ------------------------------------------------------------------------- *)
(* The term of the pole: |e / (s - 1)| <= 1 if |e| <= 1 and either e = 0     *)
(* or |Im s| >= 1, for then |s - 1| >= 1.                                    *)
(* ------------------------------------------------------------------------- *)

let LW_POLE_TERM = prove
 (`!e s. abs e <= &1 /\ (e = &0 \/ &1 <= abs(Im s))
         ==> norm(Cx e / (s - Cx(&1))) <= &1`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC DISJ_CASES_TAC) THENL
   [ASM_REWRITE_TAC[complex_div; COMPLEX_MUL_LZERO; COMPLEX_NORM_0;
                    REAL_POS];
    REWRITE_TAC[COMPLEX_NORM_DIV; COMPLEX_NORM_CX] THEN
    MP_TAC(SPEC `s - Cx(&1)` COMPLEX_NORM_GE_RE_IM) THEN
    REWRITE_TAC[IM_SUB; IM_CX; REAL_SUB_RZERO] THEN STRIP_TAC THEN
    SUBGOAL_THEN `&0 < norm(s - Cx(&1))` ASSUME_TAC THENL
     [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    ASM_SIMP_TAC[REAL_LE_LDIV_EQ] THEN ASM_REAL_ARITH_TAC]);;

(* ------------------------------------------------------------------------- *)
(* The series of the Lambda(n) n^(-x) at a real x with 1 < x <= 2: its       *)
(* partial sums are at most 1 / (x - 1) + B. The terms are >= 0, so that a   *)
(* partial sum is at most the sum (PARTIAL_SUMS_COMPONENT_LE_INFSUM), and    *)
(* the sum is 1 / (x - 1) - Z'/Z(x) by VK_XI_LD_DSERIES of                   *)
(* Extras/von_koch_contour.ml. The function Z'/Z is continuous on the        *)
(* segment [1,2] of the real line, for Z is entire and has no zero in        *)
(* Re s >= 1 (RH_PRIMES_ZETA_XI_HOLOMORPHIC, RH_PRIMES_ZETA_XI_NONZERO of    *)
(* RH/rh_primes_zeta.ml), so that it is bounded there                        *)
(* (COMPACT_CONTINUOUS_IMAGE). No hypothesis on zeros is used.               *)
(* ------------------------------------------------------------------------- *)

let LW_LAMBDA_PARTIAL = prove
 (`?B. &0 <= B /\
       !x N. &1 < x /\ x <= &2
             ==> sum(1..N) (\n. mangoldt n * &n rpow (--x))
                 <= inv(x - &1) + B`,
  MP_TAC(ISPECL
   [`\z. complex_derivative rh_zeta_continuation z /
         rh_zeta_continuation z`;
    `segment[Cx(&1),Cx(&2)]`] COMPACT_CONTINUOUS_IMAGE) THEN
  REWRITE_TAC[COMPACT_SEGMENT] THEN ANTS_TAC THENL
   [MATCH_MP_TAC CONTINUOUS_AT_IMP_CONTINUOUS_ON THEN
    REWRITE_TAC[IN_SEGMENT_CX_GEN] THEN X_GEN_TAC `z:complex` THEN
    DISCH_THEN(ASSUME_TAC o MATCH_MP (REAL_ARITH
     `i = &0 /\ (&1 <= r /\ r <= &2 \/ &2 <= r /\ r <= &1) ==> &1 <= r`)) THEN
    MATCH_MP_TAC COMPLEX_DIFFERENTIABLE_IMP_CONTINUOUS_AT THEN
    MATCH_MP_TAC COMPLEX_DIFFERENTIABLE_DIV_AT THEN
    REWRITE_TAC[ETA_AX] THEN REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC HOLOMORPHIC_ON_IMP_DIFFERENTIABLE_AT THEN
      EXISTS_TAC `(:complex)` THEN
      SIMP_TAC[HOLOMORPHIC_COMPLEX_DERIVATIVE; OPEN_UNIV; IN_UNIV;
               RH_PRIMES_ZETA_XI_HOLOMORPHIC];
      MATCH_MP_TAC HOLOMORPHIC_ON_IMP_DIFFERENTIABLE_AT THEN
      EXISTS_TAC `(:complex)` THEN
      REWRITE_TAC[OPEN_UNIV; IN_UNIV; RH_PRIMES_ZETA_XI_HOLOMORPHIC];
      MATCH_MP_TAC RH_PRIMES_ZETA_XI_NONZERO THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  DISCH_THEN(MP_TAC o MATCH_MP COMPACT_IMP_BOUNDED) THEN
  REWRITE_TAC[BOUNDED_POS; FORALL_IN_IMAGE; IN_SEGMENT_CX_GEN] THEN
  DISCH_THEN(X_CHOOSE_THEN `B:real`
   (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "ld"))) THEN
  EXISTS_TAC `B:real` THEN ASM_SIMP_TAC[REAL_LT_IMP_LE] THEN
  MAP_EVERY X_GEN_TAC [`x:real`; `N:num`] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!n. 1 <= n
        ==> Cx(mangoldt n) / Cx(&n) cpow Cx x =
            Cx(mangoldt n * &n rpow (--x))`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    ASM_SIMP_TAC[GSYM CX_RPOW; REAL_OF_NUM_LT; LE_1; GSYM CX_DIV; real_div;
                 RPOW_NEG];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`\n. Cx(mangoldt n) / Cx(&n) cpow Cx x`; `from 1`; `1`;
                 `N:num`] PARTIAL_SUMS_COMPONENT_LE_INFSUM) THEN
  REWRITE_TAC[DIMINDEX_2; ARITH; GSYM RE_DEF; FROM_INTER_NUMSEG; IN_FROM;
              GSYM dseries] THEN
  ANTS_TAC THENL
   [CONJ_TAC THENL
     [X_GEN_TAC `n:num` THEN DISCH_TAC THEN
      ASM_SIMP_TAC[RE_CX] THEN MATCH_MP_TAC REAL_LE_MUL THEN
      SIMP_TAC[MANGOLDT_POS_LE; RPOW_POS_LE; REAL_POS];
      MATCH_MP_TAC DSERIES_ABS_SUMMABLE THEN
      MAP_EVERY EXISTS_TAC [`&1`; `1`] THEN
      ASM_REWRITE_TAC[VK_MANGOLDT_BOUND; RE_CX]];
    ALL_TAC] THEN
  SIMP_TAC[RE_VSUM; FINITE_NUMSEG] THEN
  MATCH_MP_TAC(REAL_ARITH
   `s' = s /\ d <= b ==> s' <= d ==> s <= b`) THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC SUM_EQ_NUMSEG THEN ASM_SIMP_TAC[RE_CX]; ALL_TAC] THEN
  ASM_SIMP_TAC[GSYM VK_XI_LD_DSERIES; RE_CX] THEN
  REWRITE_TAC[RE_SUB; GSYM CX_SUB; GSYM CX_DIV; RE_CX; real_div;
              REAL_MUL_LID] THEN
  MP_TAC(SPEC `complex_derivative rh_zeta_continuation (Cx x) /
               rh_zeta_continuation (Cx x)` COMPLEX_NORM_GE_RE_IM) THEN
  REMOVE_THEN "ld" (MP_TAC o SPEC `Cx x`) THEN
  REWRITE_TAC[RE_CX; IM_CX] THEN ASM_REAL_ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* A Dirichlet series D with coefficients a(n), |a(n)| <= Lambda(n), at a    *)
(* point s with 1 < Re s <= 2: |D(s)| <= 1 / (Re s - 1) + B, with the B of   *)
(* LW_LAMBDA_PARTIAL. For |D(s)| is at most any bound for the partial sums   *)
(* of the |a(n)| n^(-Re s) (DSERIES_NORM_BOUND of Sieve/dseries.ml), which   *)
(* are at most those of the Lambda(n) n^(-Re s).                             *)
(* ------------------------------------------------------------------------- *)

let LW_DSERIES_MAJORANT = prove
 (`?B. &0 <= B /\
       !a s. (!n. 1 <= n ==> norm(a n) <= mangoldt n) /\
             &1 < Re s /\ Re s <= &2
             ==> norm(dseries a s) <= inv(Re s - &1) + B`,
  X_CHOOSE_THEN `B:real` STRIP_ASSUME_TAC LW_LAMBDA_PARTIAL THEN
  EXISTS_TAC `B:real` THEN ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
  MATCH_MP_TAC DSERIES_NORM_BOUND THEN
  MAP_EVERY EXISTS_TAC [`&1`; `1`] THEN ASM_REWRITE_TAC[] THEN
  CONJ_TAC THENL
   [X_GEN_TAC `n:num` THEN DISCH_TAC THEN
    MP_TAC(SPEC `n:num` VK_MANGOLDT_BOUND) THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `n:num`) THEN
    ASM_REWRITE_TAC[COMPLEX_NORM_CX] THEN REAL_ARITH_TAC;
    X_GEN_TAC `N:num` THEN
    TRANS_TAC REAL_LE_TRANS
     `sum(1..N) (\n. mangoldt n * &n rpow (--Re s))` THEN
    ASM_SIMP_TAC[] THEN MATCH_MP_TAC SUM_LE_NUMSEG THEN
    X_GEN_TAC `n:num` THEN STRIP_TAC THEN REWRITE_TAC[] THEN
    MATCH_MP_TAC REAL_LE_RMUL THEN ASM_SIMP_TAC[RPOW_POS_LE; REAL_POS]]);;

(* ------------------------------------------------------------------------- *)
(* The size of f'/f(s) for 1 < Re s <= 2. Here                               *)
(* f'/f(s) = e / (s - 1) - D(s) with the Dirichlet series D of a, and        *)
(* |D(s)| <= 1 / (Re s - 1) + B by LW_DSERIES_MAJORANT. Of f only the        *)
(* identity for f'/f is used.                                                *)
(* LW_DSERIES_RIGHT: |f'/f(s)| <= 2 / (Re s - 1) + B at every such s, as     *)
(* |e / (s - 1)| <= 1 / (Re s - 1).                                          *)
(* LW_LOGDERIV_POLE: |f'/f(s)| <= 1 / (Re s - 1) + B + 1 if e = 0 or         *)
(* |Im s| >= 1, as then |e / (s - 1)| <= 1 (LW_POLE_TERM).                   *)
(* ------------------------------------------------------------------------- *)

let LW_DSERIES_RIGHT = prove
 (`?B. &0 <= B /\
       !f e a s.
          abs e <= &1 /\
          (!n. 1 <= n ==> norm(a n) <= mangoldt n) /\
          (!s. &1 < Re s
               ==> Cx e / (s - Cx(&1)) - complex_derivative f s / f s =
                   dseries a s) /\
          &1 < Re s /\ Re s <= &2
          ==> norm(complex_derivative f s / f s)
              <= &2 * inv(Re s - &1) + B`,
  X_CHOOSE_THEN `B:real` (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "ser"))
    LW_DSERIES_MAJORANT THEN
  EXISTS_TAC `B:real` THEN ASM_REWRITE_TAC[] THEN REPEAT GEN_TAC THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  REMOVE_THEN "ser" (MP_TAC o SPECL [`a:num->complex`; `s:complex`]) THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `norm(Cx e / (s - Cx(&1))) <= inv(Re s - &1)` MP_TAC THENL
   [REWRITE_TAC[COMPLEX_NORM_DIV; COMPLEX_NORM_CX; real_div] THEN
    GEN_REWRITE_TAC RAND_CONV [GSYM REAL_MUL_LID] THEN
    MATCH_MP_TAC REAL_LE_MUL2 THEN
    ASM_REWRITE_TAC[REAL_ABS_POS; REAL_LE_INV_EQ; NORM_POS_LE] THEN
    MATCH_MP_TAC REAL_LE_INV2 THEN
    MP_TAC(SPEC `s - Cx(&1)` COMPLEX_NORM_GE_RE_IM) THEN
    REWRITE_TAC[RE_SUB; RE_CX] THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `s:complex`) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN CONV_TAC NORM_ARITH);;

let LW_LOGDERIV_POLE = prove
 (`?B. &0 <= B /\
       !f e a s.
          abs e <= &1 /\
          (!n. 1 <= n ==> norm(a n) <= mangoldt n) /\
          (!s. &1 < Re s
               ==> Cx e / (s - Cx(&1)) - complex_derivative f s / f s =
                   dseries a s) /\
          &1 < Re s /\ Re s <= &2 /\ (e = &0 \/ &1 <= abs(Im s))
          ==> norm(complex_derivative f s / f s) <= inv(Re s - &1) + B`,
  X_CHOOSE_THEN `B:real` (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "ser"))
    LW_DSERIES_MAJORANT THEN
  EXISTS_TAC `B + &1` THEN
  CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  REPEAT GEN_TAC THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  REMOVE_THEN "ser" (MP_TAC o SPECL [`a:num->complex`; `s:complex`]) THEN
  MP_TAC(SPECL [`e:real`; `s:complex`] LW_POLE_TERM) THEN
  ASM_REWRITE_TAC[] THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `s:complex`) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN CONV_TAC NORM_ARITH);;

(* ------------------------------------------------------------------------- *)
(* The mean value theorem against a logarithm. Let 0 < d <= 1 and B >= 0,    *)
(* and let h have a derivative h' at the points s = sigma + i t with         *)
(* 1 + d <= sigma <= 2, where |h'(s)| <= 1 / (sigma - 1) + B. Then           *)
(*     |Re h(2 + i t) - Re h(1 + d + i t)| <= log(1 / d) + B.                *)
(* For e = 1 and for e = -1 the function                                     *)
(*     g(s) = B s + log(s - 1 - i t) - e h(s)                                *)
(* has at these points the derivative B + 1 / (sigma - 1) - e h'(s), whose   *)
(* real part is >= 0. By the mean value theorem for the real part            *)
(* (COMPLEX_MVT_LINE), Re g(2 + i t) >= Re g(1 + d + i t), which says        *)
(*     e (Re h(2 + i t) - Re h(1 + d + i t)) <= B (1 - d) - log d.           *)
(* The logarithm is the principal one, clog: on the segment s - 1 - i t is   *)
(* a positive real number.                                                   *)
(* ------------------------------------------------------------------------- *)

let LW_LOG_SEGMENT = prove
 (`!h h' t d B.
        &0 < d /\ d <= &1 /\ &0 <= B /\
        (!s. Im s = t /\ &1 + d <= Re s /\ Re s <= &2
             ==> (h has_complex_derivative h' s) (at s) /\
                 norm(h' s) <= inv(Re s - &1) + B)
        ==> abs(Re(h(Cx(&2) + ii * Cx t)) - Re(h(Cx(&1 + d) + ii * Cx t)))
            <= log(inv d) + B`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "hd")))) THEN
  SUBGOAL_THEN
   `!e. e = &1 \/ e = -- &1
        ==> e * (Re(h(Cx(&2) + ii * Cx t)) - Re(h(Cx(&1 + d) + ii * Cx t)))
            <= log(inv d) + B`
   (fun th -> MP_TAC(SPEC `&1` th) THEN MP_TAC(SPEC `-- &1` th))
  THENL [ALL_TAC; REWRITE_TAC[] THEN REAL_ARITH_TAC] THEN
  X_GEN_TAC `e:real` THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `!u. u IN segment[Cx(&1 + d) + ii * Cx t,Cx(&2) + ii * Cx t]
        ==> Im u = t /\ &1 + d <= Re u /\ Re u <= &2`
  (LABEL_TAC "seg") THENL
   [GEN_TAC THEN DISCH_THEN(MP_TAC o MATCH_MP SEGMENT_COMPONENTS) THEN
    REWRITE_TAC[RE_ADD; IM_ADD; RE_CX; IM_CX; RE_MUL_II; IM_MUL_II] THEN
    ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`\s. (Cx B * s + clog(s - Cx(&1) - ii * Cx t)) - Cx e * h s`;
    `\s. (Cx B + inv(s - Cx(&1) - ii * Cx t)) - Cx e * h' s`;
    `Cx(&1 + d) + ii * Cx t`; `Cx(&2) + ii * Cx t`] COMPLEX_MVT_LINE) THEN
  REWRITE_TAC[] THEN ANTS_TAC THENL
   [X_GEN_TAC `u:complex` THEN
    DISCH_THEN(fun th ->
      USE_THEN "seg" (STRIP_ASSUME_TAC o C MATCH_MP th)) THEN
    REMOVE_THEN "hd" (MP_TAC o SPEC `u:complex`) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    MATCH_MP_TAC HAS_COMPLEX_DERIVATIVE_SUB THEN CONJ_TAC THENL
     [COMPLEX_DIFF_TAC THEN
      REWRITE_TAC[RE_SUB; IM_SUB; RE_CX; IM_CX; RE_MUL_II; IM_MUL_II] THEN
      CONJ_TAC THENL [ASM_REAL_ARITH_TAC; CONV_TAC COMPLEX_RING];
      MATCH_MP_TAC HAS_COMPLEX_DERIVATIVE_LMUL_AT THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `u:complex` (CONJUNCTS_THEN2
   (fun th -> USE_THEN "seg" (STRIP_ASSUME_TAC o C MATCH_MP th)) MP_TAC)) THEN
  SUBGOAL_THEN
   `(Cx(&2) + ii * Cx t) - (Cx(&1 + d) + ii * Cx t) = Cx(&1 - d) /\
    (Cx(&2) + ii * Cx t) - Cx(&1) - ii * Cx t = Cx(&1) /\
    (Cx(&1 + d) + ii * Cx t) - Cx(&1) - ii * Cx t = Cx d /\
    u - Cx(&1) - ii * Cx t = Cx(Re u - &1)`
   (fun th -> REWRITE_TAC[th])
  THENL
   [ASM_REWRITE_TAC[COMPLEX_EQ; RE_SUB; IM_SUB; RE_ADD; IM_ADD; RE_CX;
                    IM_CX; RE_MUL_II; IM_MUL_II] THEN
    REAL_ARITH_TAC;
    ALL_TAC] THEN
  ASM_SIMP_TAC[CLOG_1; GSYM CX_LOG; GSYM CX_INV; RE_ADD; RE_SUB; RE_MUL_CX;
               RE_CX; RE_MUL_II; IM_CX; LOG_INV] THEN
  REMOVE_THEN "hd" (MP_TAC o SPEC `u:complex`) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o CONJUNCT2) THEN
  MP_TAC(SPECL
   [`(B + inv(Re u - &1)) - e * Re((h':complex->complex) u)`; `&1 - d`]
   REAL_LE_MUL) THEN
  MP_TAC(SPECL [`B:real`; `d:real`] REAL_LE_MUL) THEN
  MP_TAC(SPEC `(h':complex->complex) u` COMPLEX_NORM_GE_RE_IM) THEN
  FIRST_X_ASSUM(DISJ_CASES_THEN SUBST_ALL_TAC) THEN ASM_REAL_ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* The values on the line 1 against the values on the line 2. Let h be a     *)
(* logarithm of f in the half-plane Re s > 1/2 (LH_LOG, LH_LOG_DERIV of      *)
(* Extras/lindelof_hypothesis.ml): |f| = exp(Re h) and h' = f'/f there. Let  *)
(* l = log(X + 2) >= 1/2 and d = 1 / (2 l), so that 0 < d <= 1, let C be     *)
(* the constant of LW_LOGDERIV_GENERAL and B that of LW_LOGDERIV_POLE.       *)
(* - From 1 + i t to 1 + d + i t. On the segment |f'/f| <= |C| l + 1 by      *)
(*   LW_LOGDERIV_GENERAL and LW_POLE_TERM, so that h changes by at most      *)
(*   (|C| l + 1) d <= |C|/2 + 1 (COMPLEX_DIFFERENTIABLE_BOUND).              *)
(* - From 1 + d + i t to 2 + i t. Re h changes by at most                    *)
(*   log(1 / d) + B = log(2 l) + B (LW_LOGDERIV_POLE, LW_LOG_SEGMENT).       *)
(* So |Re h(1 + i t) - Re h(2 + i t)| <= log(2 l) + |C| + B + 1, and each    *)
(* of |f(1 + i t)|, |f(2 + i t)| is at most 2 exp(|C| + B + 1) l times the   *)
(* other.                                                                    *)
(* ------------------------------------------------------------------------- *)

let LW_LINE_ONE_GENERAL = prove
 (`?C. &0 < C /\
       !m K f e a t.
        vk_admissible m K f /\
        (!s. f s = Cx(&0) /\ &0 < Re s ==> Re s = &1 / &2) /\
        abs e <= &1 /\
        (!n. 1 <= n ==> norm(a n) <= mangoldt n) /\
        (!s. &1 < Re s
             ==> Cx e / (s - Cx(&1)) - complex_derivative f s / f s =
                 dseries a s) /\
        (e = &0 \/ &1 <= abs t)
        ==> norm(f(Cx(&1) + ii * Cx t))
            <= C * log(log K + (&m + &1) * log(abs t + &2) + &2) *
               norm(f(Cx(&2) + ii * Cx t)) /\
            norm(f(Cx(&2) + ii * Cx t))
            <= C * log(log K + (&m + &1) * log(abs t + &2) + &2) *
               norm(f(Cx(&1) + ii * Cx t))`,
  X_CHOOSE_THEN `C:real` (LABEL_TAC "ld") LW_LOGDERIV_GENERAL THEN
  X_CHOOSE_THEN `B:real` (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "pole"))
    LW_LOGDERIV_POLE THEN
  EXISTS_TAC `&2 * exp(abs C + B + &1)` THEN CONJ_TAC THENL
   [MATCH_MP_TAC REAL_LT_MUL THEN REWRITE_TAC[REAL_EXP_POS_LT] THEN
    REAL_ARITH_TAC;
    ALL_TAC] THEN
  REPEAT GEN_TAC THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  SUBGOAL_THEN `f holomorphic_on (:complex) /\ &1 <= K`
  STRIP_ASSUME_TAC THENL [ASM_MESON_TAC[vk_admissible]; ALL_TAC] THEN
  MP_TAC(SPECL [`m:num`; `K:real`; `t:real`] LW_LOG_BOUNDS) THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC `l = log(log K + (&m + &1) * log(abs t + &2) + &2)` THEN
  DISCH_TAC THEN
  REMOVE_THEN "ld" (MP_TAC o SPECL
   [`m:num`; `K:real`; `f:complex->complex`; `e:real`; `a:num->complex`]) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(LABEL_TAC "ld") THEN
  REMOVE_THEN "pole" (MP_TAC o SPECL
   [`f:complex->complex`; `e:real`; `a:num->complex`]) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(LABEL_TAC "pole") THEN
  MP_TAC(SPEC `f:complex->complex` LH_LOG) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `h:complex->complex` STRIP_ASSUME_TAC) THEN
  MP_TAC(SPECL [`f:complex->complex`; `h:complex->complex`;
                `{s:complex | Re s > &1 / &2}`] LH_LOG_DERIV) THEN
  ASM_REWRITE_TAC[OPEN_HALFSPACE_RE_GT; IN_ELIM_THM] THEN ANTS_TAC THENL
   [ASM_MESON_TAC[HOLOMORPHIC_ON_SUBSET; SUBSET_UNIV]; ALL_TAC] THEN
  DISCH_THEN(LABEL_TAC "hd") THEN
  ABBREV_TAC `d = inv(&2 * l)` THEN
  SUBGOAL_THEN
   `&0 < d /\ d <= &1 /\ l * d = &1 / &2 /\ inv d = &2 * l`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "d" THEN REWRITE_TAC[REAL_INV_INV; REAL_LT_INV_EQ] THEN
    REPEAT CONJ_TAC THENL
     [ASM_REAL_ARITH_TAC;
      MATCH_MP_TAC REAL_INV_LE_1 THEN ASM_REAL_ARITH_TAC;
      UNDISCH_TAC `&1 / &2 <= l` THEN CONV_TAC REAL_FIELD];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `abs(Re(h(Cx(&1 + d) + ii * Cx t)) - Re(h(Cx(&1) + ii * Cx t)))
    <= abs C / &2 + &1`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL
     [`h:complex->complex`;
      `\u. complex_derivative f u / (f:complex->complex) u`;
      `segment[Cx(&1) + ii * Cx t,Cx(&1 + d) + ii * Cx t]`;
      `abs C * l + &1`] COMPLEX_DIFFERENTIABLE_BOUND) THEN
    REWRITE_TAC[CONVEX_SEGMENT] THEN ANTS_TAC THENL
     [X_GEN_TAC `u:complex` THEN
      DISCH_THEN(MP_TAC o MATCH_MP SEGMENT_COMPONENTS) THEN
      REWRITE_TAC[RE_ADD; IM_ADD; RE_CX; IM_CX; RE_MUL_II; IM_MUL_II] THEN
      DISCH_TAC THEN
      SUBGOAL_THEN `Im u = t /\ &1 <= Re u /\ Re u <= &1 + d`
      STRIP_ASSUME_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
      CONJ_TAC THENL
       [MATCH_MP_TAC HAS_COMPLEX_DERIVATIVE_AT_WITHIN THEN
        REMOVE_THEN "hd" MATCH_MP_TAC THEN ASM_REAL_ARITH_TAC;
        ALL_TAC] THEN
      REMOVE_THEN "ld" (MP_TAC o SPEC `u:complex`) THEN
      MP_TAC(SPECL [`e:real`; `u:complex`] LW_POLE_TERM) THEN
      ASM_REWRITE_TAC[] THEN
      MP_TAC(SPECL [`C:real`; `abs C`; `l:real`] REAL_LE_RMUL) THEN
      MP_TAC(ISPECL
       [`Cx e / (u - Cx(&1))`;
        `complex_derivative f u / (f:complex->complex) u`]
       (NORM_ARITH `!p q:complex. norm q <= norm(p - q) + norm p`)) THEN
      ASM_REAL_ARITH_TAC;
      ALL_TAC] THEN
    DISCH_THEN(MP_TAC o SPECL
     [`Cx(&1 + d) + ii * Cx t`; `Cx(&1) + ii * Cx t`]) THEN
    REWRITE_TAC[ENDS_IN_SEGMENT] THEN
    SUBGOAL_THEN
     `(Cx(&1 + d) + ii * Cx t) - (Cx(&1) + ii * Cx t) = Cx d`
    SUBST1_TAC THENL
     [REWRITE_TAC[CX_ADD] THEN CONV_TAC COMPLEX_RING; ALL_TAC] THEN
    MP_TAC(SPEC
     `h(Cx(&1 + d) + ii * Cx t) - h(Cx(&1) + ii * Cx t):complex`
     COMPLEX_NORM_GE_RE_IM) THEN
    ASM_SIMP_TAC[RE_SUB; COMPLEX_NORM_CX; REAL_ARITH `&0 < d ==> abs d = d`;
                 REAL_ARITH `(c * l + &1) * d = c * (l * d) + d`] THEN
    ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `abs(Re(h(Cx(&2) + ii * Cx t)) - Re(h(Cx(&1 + d) + ii * Cx t)))
    <= log(&2 * l) + B`
  ASSUME_TAC THENL
   [UNDISCH_THEN `inv d = &2 * l` (SUBST1_TAC o SYM) THEN
    MATCH_MP_TAC LW_LOG_SEGMENT THEN
    EXISTS_TAC `\s. complex_derivative f s / (f:complex->complex) s` THEN
    ASM_REWRITE_TAC[] THEN X_GEN_TAC `s:complex` THEN STRIP_TAC THEN
    CONJ_TAC THENL
     [REMOVE_THEN "hd" MATCH_MP_TAC THEN ASM_REAL_ARITH_TAC;
      REMOVE_THEN "pole" MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
      ASM_REAL_ARITH_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `norm((f:complex->complex)(Cx(&1) + ii * Cx t)) =
    exp(Re(h(Cx(&1) + ii * Cx t))) /\
    norm(f(Cx(&2) + ii * Cx t)) = exp(Re(h(Cx(&2) + ii * Cx t)))`
   (CONJUNCTS_THEN SUBST1_TAC)
  THENL
   [REWRITE_TAC[GSYM NORM_CEXP] THEN CONJ_TAC THEN AP_TERM_TAC THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN
    REWRITE_TAC[RE_ADD; RE_CX; RE_MUL_II; IM_CX] THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!x. (&2 * exp(abs C + B + &1)) * l * exp x =
        exp(log(&2 * l) + (abs C + B + &1) + x)`
   (fun th -> REWRITE_TAC[th; REAL_EXP_MONO_LE])
  THENL
   [GEN_TAC THEN REWRITE_TAC[REAL_EXP_ADD] THEN
    SUBGOAL_THEN `exp(log(&2 * l)) = &2 * l` SUBST1_TAC THENL
     [MATCH_MP_TAC EXP_LOG THEN ASM_REAL_ARITH_TAC; REAL_ARITH_TAC];
    ASM_REAL_ARITH_TAC]);;

(* ------------------------------------------------------------------------- *)
(* The case of Z, where X = log 12 + 3 log(|t| + 2). Let |t| >= 3. Then      *)
(* log log |t| >= log log 3 > 0, as log 3 > 1 (LOG_3_LOWER of Sieve/nt.ml),  *)
(* and log(X + 2) <= c log log |t| with c = 4 / log log 3 + 1: as            *)
(* log 12 <= 4 log 2 <= 4 and log(|t| + 2) <= log(2 |t|) <= 1 + log |t|,     *)
(*     X + 2 <= 9 + 3 log |t| <= 12 log |t|,                                 *)
(* so that log(X + 2) <= log 12 + log log |t| <= 4 + log log |t|.            *)
(* ------------------------------------------------------------------------- *)

let LW_LOG_LOG = prove
 (`?c. &0 < c /\
       !t. &3 <= abs t
           ==> &0 < log(log(abs t)) /\
               log(log(&12) + (&2 + &1) * log(abs t + &2) + &2)
               <= c * log(log(abs t))`,
  SUBGOAL_THEN `&1 < log(&3) /\ &0 < log(log(&3))` STRIP_ASSUME_TAC THENL
   [MATCH_MP_TAC(TAUT `a /\ (a ==> b) ==> a /\ b`) THEN
    SIMP_TAC[LOG_POS_LT] THEN MP_TAC LOG_3_LOWER THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  EXISTS_TAC `&4 / log(log(&3)) + &1` THEN CONJ_TAC THENL
   [MATCH_MP_TAC(REAL_ARITH `&0 < x ==> &0 < x + &1`) THEN
    MATCH_MP_TAC REAL_LT_DIV THEN ASM_REWRITE_TAC[] THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  X_GEN_TAC `t:real` THEN DISCH_TAC THEN
  MP_TAC(SPECL [`&3`; `abs t`] LOG_MONO_LE_IMP) THEN
  ANTS_TAC THENL [ASM_REAL_ARITH_TAC; DISCH_TAC] THEN
  MP_TAC(SPECL [`log(&3)`; `log(abs t)`] LOG_MONO_LE_IMP) THEN
  ANTS_TAC THENL [ASM_REAL_ARITH_TAC; DISCH_TAC] THEN
  CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `log(&12) <= &4` ASSUME_TAC THENL
   [MP_TAC(SPECL [`&12`; `&2 pow 4`] LOG_MONO_LE_IMP) THEN
    SIMP_TAC[LOG_POW; REAL_ARITH `&0 < &2`] THEN
    CONV_TAC REAL_RAT_REDUCE_CONV THEN MP_TAC LOG_2_BOUNDS THEN
    REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `log(abs t + &2) <= &1 + log(abs t)` ASSUME_TAC THENL
   [MP_TAC(SPECL [`abs t + &2`; `&2 * abs t`] LOG_MONO_LE_IMP) THEN
    ANTS_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    MP_TAC(SPECL [`&2`; `abs t`] LOG_MUL) THEN
    ANTS_TAC THENL [ASM_REAL_ARITH_TAC; DISCH_THEN SUBST1_TAC] THEN
    MP_TAC LOG_2_BOUNDS THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(SPECL [`2`; `&12`; `t:real`] LW_TWIST_LOG_BOUND) THEN
  ANTS_TAC THENL [REAL_ARITH_TAC; STRIP_TAC] THEN
  TRANS_TAC REAL_LE_TRANS `log(&12 * log(abs t))` THEN CONJ_TAC THENL
   [MATCH_MP_TAC LOG_MONO_LE_IMP THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  MP_TAC(SPECL [`&12`; `log(abs t)`] LOG_MUL) THEN
  ANTS_TAC THENL [ASM_REAL_ARITH_TAC; DISCH_THEN SUBST1_TAC] THEN
  MATCH_MP_TAC(REAL_ARITH
   `a <= &4 /\ &4 <= c * x ==> a + x <= (c + &1) * x`) THEN
  ASM_REWRITE_TAC[] THEN
  TRANS_TAC REAL_LE_TRANS `&4 / log(log(&3)) * log(log(&3))` THEN
  CONJ_TAC THENL
   [ASM_SIMP_TAC[REAL_DIV_RMUL; REAL_LT_IMP_NZ; REAL_LE_REFL];
    MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC REAL_LE_DIV THEN ASM_REAL_ARITH_TAC]);;

(* ------------------------------------------------------------------------- *)
(* The logarithmic derivative of zeta in the closed half-plane Re s >= 1,    *)
(* for |Im s| >= 3. There s is neither the pole nor a zero of zeta           *)
(* (RH_PRIMES_ZETA_XI_NONZERO of RH/rh_primes_zeta.ml), so that              *)
(* zeta'/zeta(s) = Z'/Z(s) - 1 / (s - 1) (LH_ZETA_LOGDERIV), and by          *)
(* LW_LOGDERIV_GENERAL for Z (m = 2, K = 12, e = 1, a = Lambda) it is at     *)
(* most C log(X + 2) <= |C| c log log |t| in absolute value (LW_LOG_LOG).    *)
(* ------------------------------------------------------------------------- *)

let LITTLEWOOD_ZETA_LOGDERIV = prove
 (`?C. !s. &1 <= Re s /\ &3 <= abs(Im s)
           ==> norm(complex_derivative riemann_zeta s / riemann_zeta s)
               <= C * log(log(abs(Im s)))`,
  X_CHOOSE_THEN `C:real` (MP_TAC o SPECL
   [`2`; `&12`; `rh_zeta_continuation`; `&1`; `\n:num. Cx(mangoldt n)`])
   LW_LOGDERIV_GENERAL THEN
  REWRITE_TAC[VK_XI_ADMISSIBLE; VK_XI_ZERO_HALF; VK_XI_LD_DSERIES;
              COMPLEX_NORM_CX; REAL_ABS_NUM; REAL_LE_REFL;
              REAL_ARITH `abs x <= x <=> &0 <= x`; MANGOLDT_POS_LE;
              REAL_OF_NUM_EQ; ARITH] THEN
  DISCH_THEN(LABEL_TAC "ld") THEN
  X_CHOOSE_THEN `c:real` STRIP_ASSUME_TAC LW_LOG_LOG THEN
  EXISTS_TAC `abs C * c` THEN X_GEN_TAC `s:complex` THEN STRIP_TAC THEN
  SUBGOAL_THEN `~(s = Cx(&1))` ASSUME_TAC THENL
   [DISCH_THEN(MP_TAC o AP_TERM `Im`) THEN REWRITE_TAC[IM_CX] THEN
    ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `~(riemann_zeta s = Cx(&0))` ASSUME_TAC THENL
   [ASM_MESON_TAC[RH_PRIMES_ZETA_XI_ZERO; RH_PRIMES_ZETA_XI_NONZERO];
    ALL_TAC] THEN
  ASM_SIMP_TAC[LH_ZETA_LOGDERIV] THEN ONCE_REWRITE_TAC[NORM_SUB] THEN
  REMOVE_THEN "ld" (MP_TAC o SPEC `s:complex`) THEN
  ANTS_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `Im s`) THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(SPECL [`2`; `&12`; `Im s`] LW_LOG_BOUNDS) THEN
  ANTS_TAC THENL [REAL_ARITH_TAC; ALL_TAC] THEN
  ABBREV_TAC
   `q = log(log(&12) + (&2 + &1) * log(abs(Im s) + &2) + &2)` THEN
  REPEAT STRIP_TAC THEN
  FIRST_X_ASSUM(MATCH_MP_TAC o MATCH_MP (REAL_ARITH
   `n <= a ==> a <= b ==> n <= b`)) THEN
  TRANS_TAC REAL_LE_TRANS `abs C * q` THEN CONJ_TAC THENL
   [MATCH_MP_TAC REAL_LE_RMUL THEN ASM_REAL_ARITH_TAC;
    REWRITE_TAC[GSYM REAL_MUL_ASSOC] THEN MATCH_MP_TAC REAL_LE_LMUL THEN
    ASM_REWRITE_TAC[REAL_ABS_POS]]);;

(* ------------------------------------------------------------------------- *)
(* The arithmetic of the two-sided bound. Let x > 0, 0 < p <= r,             *)
(* x/8 <= n <= 3 x, x z <= p n and n <= p x z. Then 1 / (8 r) <= z <= 8 r:   *)
(* x z <= 3 p x gives z <= 3 p, and x/8 <= p x z gives p z >= 1/8, so that   *)
(* 8 r z >= 1. (Below x = |t|, z = |zeta(1 + i t)|, n = |Z(2 + i t)|.)       *)
(* ------------------------------------------------------------------------- *)

let LW_SANDWICH = prove
 (`!x z n p r.
        &0 < x /\ &0 < p /\ p <= r /\ x / &8 <= n /\ n <= &3 * x /\
        x * z <= p * n /\ n <= p * x * z
        ==> inv(&8 * r) <= z /\ z <= &8 * r`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `&1 / &8 <= p * z /\ z <= &3 * p` STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN MATCH_MP_TAC REAL_LE_LCANCEL_IMP THEN
    EXISTS_TAC `x:real` THEN ASM_REWRITE_TAC[] THENL
     [ASM_REAL_ARITH_TAC;
      MP_TAC(SPECL [`p:real`; `n:real`; `&3 * x`] REAL_LE_LMUL) THEN
      ASM_REAL_ARITH_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 < z /\ &0 < &8 * r` STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL [ALL_TAC; ASM_REAL_ARITH_TAC] THEN
    MATCH_MP_TAC REAL_LT_LCANCEL_IMP THEN EXISTS_TAC `p:real` THEN
    ASM_REWRITE_TAC[REAL_MUL_RZERO] THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  ONCE_REWRITE_TAC[REAL_ARITH `inv x = &1 / x`] THEN
  ASM_SIMP_TAC[REAL_LE_LDIV_EQ] THEN
  MP_TAC(SPECL [`p:real`; `r:real`; `z:real`] REAL_LE_RMUL) THEN
  ASM_REAL_ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* The size of Z on the line 2. Let |t| >= 3. |Z(2 + i t)| lies between      *)
(* |2 + i t|/8 and 7 |2 + i t|/4 (ZH_XI_OVER_S_RIGHT of                      *)
(* Extras/zeta_halfplane.ml), hence between |t|/8 and 3 |t|, as              *)
(* |t| <= |2 + i t| <= |t| + 2.                                              *)
(* ------------------------------------------------------------------------- *)

let LW_XI_LINE_2 = prove
 (`!t. &3 <= abs t
       ==> abs t / &8 <= norm(rh_zeta_continuation(Cx(&2) + ii * Cx t)) /\
           norm(rh_zeta_continuation(Cx(&2) + ii * Cx t)) <= &3 * abs t`,
  GEN_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `abs t <= norm(Cx(&2) + ii * Cx t) /\
    norm(Cx(&2) + ii * Cx t) <= abs t + &2`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [MP_TAC(SPEC `Cx(&2) + ii * Cx t` COMPLEX_NORM_GE_RE_IM) THEN
      REWRITE_TAC[IM_ADD; IM_CX; IM_MUL_II; RE_CX] THEN REAL_ARITH_TAC;
      MP_TAC(ISPECL [`Cx(&2)`; `ii * Cx t`] NORM_TRIANGLE) THEN
      REWRITE_TAC[COMPLEX_NORM_MUL; COMPLEX_NORM_II; COMPLEX_NORM_CX] THEN
      REAL_ARITH_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 < norm(Cx(&2) + ii * Cx t)` ASSUME_TAC THENL
   [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  MP_TAC(SPEC `Cx(&2) + ii * Cx t` ZH_XI_OVER_S_RIGHT) THEN
  ASM_SIMP_TAC[RE_ADD; RE_CX; RE_MUL_II; IM_CX; REAL_NEG_0; REAL_ADD_RID;
               REAL_LE_REFL; COMPLEX_NORM_DIV; REAL_LE_RDIV_EQ;
               REAL_LE_LDIV_EQ] THEN
  ASM_REAL_ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* zeta on the line 1. Let |t| >= 3. Z(1 + i t) = i t zeta(1 + i t)          *)
(* (RH_PRIMES_ZETA_XI_EQ of RH/rh_primes_zeta.ml), and |Z(2 + i t)| lies     *)
(* between |t|/8 and 3 |t| (LW_XI_LINE_2). By LW_LINE_ONE_GENERAL for Z      *)
(* (m = 2, K = 12, e = 1, a = Lambda), with                                  *)
(* p = C log(X + 2) <= C c log log |t| (LW_LOG_LOG),                         *)
(*     |t| |zeta(1 + i t)| <= p |Z(2 + i t)|,                                *)
(*     |Z(2 + i t)| <= p |t| |zeta(1 + i t)|,                                *)
(* and LW_SANDWICH gives the theorem with the constant 8 C c.                *)
(* ------------------------------------------------------------------------- *)

let LITTLEWOOD_ZETA_LINE_1 = prove
 (`?C. &0 < C /\
       !t. &3 <= abs t
           ==> inv(C * log(log(abs t)))
               <= norm(riemann_zeta(Cx(&1) + ii * Cx t)) /\
               norm(riemann_zeta(Cx(&1) + ii * Cx t))
               <= C * log(log(abs t))`,
  X_CHOOSE_THEN `C:real` (CONJUNCTS_THEN2 ASSUME_TAC (MP_TAC o SPECL
   [`2`; `&12`; `rh_zeta_continuation`; `&1`; `\n:num. Cx(mangoldt n)`]))
   LW_LINE_ONE_GENERAL THEN
  REWRITE_TAC[VK_XI_ADMISSIBLE; VK_XI_ZERO_HALF; VK_XI_LD_DSERIES;
              COMPLEX_NORM_CX; REAL_ABS_NUM; REAL_LE_REFL;
              REAL_ARITH `abs x <= x <=> &0 <= x`; MANGOLDT_POS_LE;
              REAL_OF_NUM_EQ; ARITH] THEN
  DISCH_THEN(LABEL_TAC "line") THEN
  X_CHOOSE_THEN `c:real` STRIP_ASSUME_TAC LW_LOG_LOG THEN
  EXISTS_TAC `&8 * C * c` THEN CONJ_TAC THENL
   [REPEAT(MATCH_MP_TAC REAL_LT_MUL THEN CONJ_TAC) THEN
    ASM_REWRITE_TAC[] THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  X_GEN_TAC `t:real` THEN DISCH_TAC THEN
  REMOVE_THEN "line" (MP_TAC o SPEC `t:real`) THEN
  ANTS_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `t:real`) THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(SPECL [`2`; `&12`; `t:real`] LW_LOG_BOUNDS) THEN
  ANTS_TAC THENL [REAL_ARITH_TAC; ALL_TAC] THEN
  ABBREV_TAC `q = log(log(&12) + (&2 + &1) * log(abs t + &2) + &2)` THEN
  ABBREV_TAC `ll = log(log(abs t))` THEN
  SUBGOAL_THEN
   `norm(rh_zeta_continuation(Cx(&1) + ii * Cx t)) =
    abs t * norm(riemann_zeta(Cx(&1) + ii * Cx t))`
  SUBST1_TAC THENL
   [SUBGOAL_THEN `~(Cx(&1) + ii * Cx t = Cx(&1))` ASSUME_TAC THENL
     [DISCH_THEN(MP_TAC o AP_TERM `Im`) THEN
      REWRITE_TAC[IM_ADD; IM_CX; IM_MUL_II; RE_CX] THEN ASM_REAL_ARITH_TAC;
      ALL_TAC] THEN
    ASM_SIMP_TAC[RH_PRIMES_ZETA_XI_EQ; COMPLEX_NORM_MUL] THEN
    REWRITE_TAC[COMPLEX_RING `(Cx(&1) + ii * Cx t) - Cx(&1) = ii * Cx t`;
                COMPLEX_NORM_MUL; COMPLEX_NORM_II; COMPLEX_NORM_CX;
                REAL_MUL_LID];
    ALL_TAC] THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP LW_XI_LINE_2) THEN
  REPEAT(DISCH_THEN STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `&0 < C * q /\ C * q <= C * c * ll` STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [MATCH_MP_TAC REAL_LT_MUL THEN ASM_REAL_ARITH_TAC;
      MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REAL_ARITH_TAC];
    ALL_TAC] THEN
  MP_TAC(SPECL
   [`abs t`; `norm(riemann_zeta(Cx(&1) + ii * Cx t))`;
    `norm(rh_zeta_continuation(Cx(&2) + ii * Cx t))`;
    `C * q:real`; `C * c * ll:real`] LW_SANDWICH) THEN
  REWRITE_TAC[GSYM REAL_MUL_ASSOC] THEN DISCH_THEN MATCH_MP_TAC THEN
  ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC);;

prioritize_real();;
prioritize_num();;
