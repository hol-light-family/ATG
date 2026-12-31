(* ========================================================================= *)
(* The criteria of M. Riesz and of Hardy and Littlewood for the Riemann      *)
(* hypothesis, in the direction from the hypothesis: the series of Riesz is  *)
(* O(x^(1/4 + e)) and the series of Hardy and Littlewood is O(x^(e - 1/4))   *)
(* as x grows, for every e > 0.                                              *)
(*                                                                           *)
(*   RIESZ_SERIES_BOUND                                                      *)
(*     |- !e. &0 < e                                                         *)
(*            ==> ?C. !x. &1 <= x                                            *)
(*                        ==> ?r. ((\k. -- &1 pow (k + 1) * x pow k /        *)
(*                                      (&(FACT(k - 1)) *                    *)
(*                                       Re(riemann_zeta(Cx(&(2 * k))))))    *)
(*                                 real_sums r) (from 1) /\                  *)
(*                                abs r <= C * x rpow (&1 / &4 + e)          *)
(*                                                                           *)
(*   HARDY_LITTLEWOOD_SERIES_BOUND                                           *)
(*     |- !e. &0 < e                                                         *)
(*            ==> ?C. !x. &1 <= x                                            *)
(*                        ==> ?r. ((\k. --x pow k /                          *)
(*                                      (&(FACT k) *                         *)
(*                                       Re(riemann_zeta                     *)
(*                                           (Cx(&(2 * k + 1))))))           *)
(*                                 real_sums r) (from 1) /\                  *)
(*                                abs r <= C * x rpow (e - &1 / &4)          *)
(*                                                                           *)
(* In the usual notation: for a real number x let                            *)
(*                                                                           *)
(*   F(x) = x/(0! zeta(2)) - x^2/(1! zeta(4)) + x^3/(2! zeta(6)) - ...       *)
(*                                                                           *)
(*   G(x) = -x/(1! zeta(3)) + x^2/(2! zeta(5)) - x^3/(3! zeta(7)) + ...      *)
(*                                                                           *)
(* be the series of Riesz, with the terms                                    *)
(* (-1)^(k + 1) x^k / ((k - 1)! zeta(2k)), and the series of Hardy and       *)
(* Littlewood, with the terms (-x)^k / (k! zeta(2k + 1)), for k = 1, 2, ...  *)
(* Both converge for every x. For every e > 0 there is a constant C such     *)
(* that                                                                      *)
(*                                                                           *)
(*   |F(x)| <= C x^(1/4 + e)   and   |G(x)| <= C x^(e - 1/4)                 *)
(*                                                                           *)
(* for all x >= 1.                                                           *)
(*                                                                           *)
(* M. Riesz proved that the first bound holds for every e > 0 if and only    *)
(* if the Riemann hypothesis is true ("Sur l'hypothese de Riemann", Acta     *)
(* Mathematica 40 (1916), 185-190), and G. H. Hardy and J. E. Littlewood     *)
(* gave the criterion with the second series ("Contributions to the theory   *)
(* of the Riemann zeta-function and the theory of the distribution of        *)
(* primes", Acta Mathematica 41 (1918), 119-196); see E. C. Titchmarsh, The  *)
(* theory of the Riemann zeta-function, section 14.32. So each of the two    *)
(* bounds is a consequence of the Riemann hypothesis, and each is in fact    *)
(* equivalent to it. Here the hypothesis is a theorem                        *)
(* (RH_MAIN_RIEMANN_HYPOTHESIS of RH/riemann_hypothesis.ml), and the two     *)
(* statements have no hypothesis. What is proved is the direction from the   *)
(* hypothesis to the bounds; the other direction, from a bound to the        *)
(* Riemann hypothesis, is not proved here.                                   *)
(*                                                                           *)
(* In the statements:                                                        *)
(*                                                                           *)
(* - (f real_sums r) (from 1) says that the series f 1 + f 2 + ... of real   *)
(*   numbers converges to r (real_sums of Multivariate/realanalysis.ml,      *)
(*   from of Multivariate/misc.ml). Each statement has the convergence of    *)
(*   the series and the bound for its sum in one; the sum r is unique        *)
(*   (REAL_SERIES_UNIQUE).                                                   *)
(* - riemann_zeta is the zeta function of Multivariate/zeta.ml, a function   *)
(*   of a complex number. Cx embeds the real numbers in the complex          *)
(*   numbers and & the natural numbers in the real numbers, and Re is the    *)
(*   real part: Re(riemann_zeta(Cx(&(2 * k)))) is zeta(2k), a real number    *)
(*   that is at least 1.                                                     *)
(* - FACT k is k!, and k - 1 is the subtraction of natural numbers; k runs   *)
(*   from 1. -- &1 pow (k + 1) is (-1)^(k + 1), and --x pow k is (-x)^k.     *)
(* - x rpow y is x^y for real x > 0 and y                                    *)
(*   (Multivariate/transcendentals.ml). The constant C depends on e only.    *)
(*                                                                           *)
(* Both series are sums over n of the Moebius function mu against a kernel:  *)
(* for every real x                                                          *)
(*                                                                           *)
(*   F(x) = x (sum of mu(n) / n^2 exp(-x / n^2) over n >= 1),                *)
(*   G(x) = sum of mu(n) / n (exp(-x / n^2) - 1) over n >= 1                 *)
(*                                                                           *)
(* (RIESZ_SERIES_MOBIUS and HARDY_LITTLEWOOD_SERIES_MOBIUS of                *)
(* Extras/riesz_series.ml; these identities use no hypothesis). The bounds   *)
(* are bounds for these sums:                                                *)
(*                                                                           *)
(*   RIESZ_MOBIUS_SUM_BOUND                                                  *)
(*     |- !e. &0 < e                                                         *)
(*            ==> ?C. !x. &1 <= x                                            *)
(*                        ==> abs(x * real_infsum (from 1)                   *)
(*                                     (\n. mobius n / &n pow 2 *            *)
(*                                          exp(--(x / &n pow 2))))          *)
(*                            <= C * x rpow (&1 / &4 + e)                    *)
(*                                                                           *)
(*   HARDY_LITTLEWOOD_MOBIUS_SUM_BOUND                                       *)
(*     |- !e. &0 < e                                                         *)
(*            ==> ?C. !x. &1 <= x                                            *)
(*                        ==> abs(real_infsum (from 1)                       *)
(*                                 (\n. mobius n / &n *                      *)
(*                                      exp(--(x / &n pow 2))))              *)
(*                            <= C * x rpow (e - &1 / &4)                    *)
(*                                                                           *)
(* Here mobius (Library/multiplicative.ml of HOL Light) is mu with real      *)
(* values, and real_infsum (from 1) f is the sum of the series               *)
(* f 1 + f 2 + ... The second statement has the kernel without the term -1:  *)
(* the sum of the mu(n) / n is 0 (MOBIUS_SERIES_AT_1_REAL of                 *)
(* Extras/mobius_series.ml, which has it from the bound for the Mertens      *)
(* function), so that G(x) is also the sum of the mu(n) / n exp(-x / n^2)    *)
(* (RZ_HL_MOBIUS_SERIES).                                                    *)
(*                                                                           *)
(* The route is that of Riesz: summation by parts against the Mertens        *)
(* function M(n) = mu(1) + ... + mu(n), for which |M(n)| <= C n^(1/2 + e)    *)
(* by the Riemann hypothesis (MERTENS_FUNCTION_BOUND_NUM of                  *)
(* Extras/mertens_function.ml, with the sources there).                      *)
(* - Summation by parts. For a sequence g of real numbers the sum of the     *)
(*   mu(n) g(n) over n <= N is                                               *)
(*       M(N) g(N + 1) - sum of M(n) (g(n + 1) - g(n)) over n <= N           *)
(*   (SUM_PARTIAL_PRE of the core of HOL Light). So if                       *)
(*   |g(n + 1) - g(n)| <= b(n) for n >= 1, it is at most                     *)
(*       C (N^(1/2 + e) |g(N + 1)| + sum of n^(1/2 + e) b(n) over n <= N)    *)
(*   in absolute value:                                                      *)
(*                                                                           *)
(*   RZ_MOBIUS_ABEL                                                          *)
(*     |- !e. &0 < e                                                         *)
(*            ==> ?C. !g b N.                                                *)
(*                      (!n. 1 <= n ==> abs(g(n + 1) - g n) <= b n)          *)
(*                      ==> abs(sum (1..N) (\n. mobius n * g n))             *)
(*                          <= C * (&N rpow (&1 / &2 + e) * abs(g(N + 1)) +  *)
(*                                  sum (1..N)                               *)
(*                                      (\n. &n rpow (&1 / &2 + e) * b n))   *)
(*                                                                           *)
(* - Sequences that decay. Let s > 1/2, and let |g(n)| <= A n^(-s) and       *)
(*   |g(n + 1) - g(n)| <= B n^(-s) / n for all n >= 1. With                  *)
(*   e = (s - 1/2) / 2 the first term above is at most A (N + 1)^(-e) <= A,  *)
(*   and the second is B times the sum of the n^(-(1 + e)), which is at      *)
(*   most B (1 + 1/e) (LVF_SUM_RPOW of Extras/liouville_function.ml). So     *)
(*   the sums of the mu(n) g(n) are bounded, by a constant that depends on   *)
(*   s only times A + B:                                                     *)
(*                                                                           *)
(*   RZ_MOBIUS_DECAY                                                         *)
(*     |- !s. &1 / &2 < s                                                    *)
(*            ==> ?C. &0 <= C /\                                             *)
(*                    !g A B N.                                              *)
(*                      (!n. 1 <= n                                          *)
(*                           ==> abs(g n) <= A * &n rpow (--s) /\            *)
(*                               abs(g(n + 1) - g n)                         *)
(*                               <= B * &n rpow (--s) / &n)                  *)
(*                      ==> abs(sum (1..N) (\n. mobius n * g n))             *)
(*                          <= C * (A + B)                                   *)
(*                                                                           *)
(* - The kernels. For F the sequence is g(n) = (x / n^2) exp(-x / n^2), and  *)
(*   for G it is g(n) = exp(-x / n^2) / n. As functions of a real u in the   *)
(*   place of n they have the derivatives, with w = x / u^2,                 *)
(*       (2 / u) w (w - 1) exp(-w)   and   (2w - 1) exp(-w) / u^2,           *)
(*   and for w > 0                                                           *)
(*       w |w - 1| exp(-w) <= min(1, w),   |2w - 1| exp(-w) <= min(1, 2/w)   *)
(*   (RZ_EXP_KERNEL; from 1 + w <= exp(w), which is REAL_EXP_LE_X of HOL     *)
(*   Light, and w^2 <= exp(w), which is RZ_EXP_SQUARE). By the mean value    *)
(*   theorem on the interval from n to n + 1 (REAL_DIFFERENTIABLE_BOUND),    *)
(*   for x > 0 and n >= 1,                                                   *)
(*       |g(n + 1) - g(n)| <= (2 / n) min(1, x / n^2)        for F,          *)
(*       |g(n + 1) - g(n)| <= min(1 / n^2, 2 / x)            for G           *)
(*   (RZ_RIESZ_KERNEL_STEP, RZ_HL_KERNEL_STEP).                              *)
(* - Powers of n. For w > 0 and 0 <= t <= 1, min(1, w) <= w^t                *)
(*   (RZ_MIN_RPOW). With w = x / n^2 and with w = n^2 / x this gives, for    *)
(*   x > 0, n >= 1 and 0 <= t <= 1,                                          *)
(*       |g(n)| <= x^t n^(-2t),   |g(n + 1) - g(n)| <= 2 x^t n^(-2t) / n     *)
(*   for F (RZ_RIESZ_KERNEL_DECAY), and                                      *)
(*       |g(n)| <= x^(-t) n^(-(1 - 2t)),                                     *)
(*       |g(n + 1) - g(n)| <= 2 x^(-t) n^(-(1 - 2t)) / n                     *)
(*   for G (RZ_HL_KERNEL_DECAY). This takes the place of the classical cut   *)
(*   of the sum over n at the square root of x.                              *)
(* - The bounds. For F and e <= 3/4 take t = 1/4 + e and s = 2t: the sums    *)
(*   of the x mu(n) / n^2 exp(-x / n^2) over n <= N are at most              *)
(*   3 K x^(1/4 + e) in absolute value, where K is the constant of           *)
(*   RZ_MOBIUS_DECAY, and so is their limit (RZ_PARTIAL_SUMS_BOUND). For G   *)
(*   and e <= 1/4 take t = 1/4 - e and s = 1 - 2t: the bound is              *)
(*   3 K x^(e - 1/4). In both cases s = 1/2 + 2e. A larger e is replaced by  *)
(*   3/4, by 1/4, as x >= 1.                                                 *)
(* The Riemann hypothesis is used for the bound of M(n) and for the sum of   *)
(* the mu(n) / n, and nowhere else: RZ_MOBIUS_ABEL and RZ_MOBIUS_DECAY rest  *)
(* on the first and RZ_HL_MOBIUS_SERIES on the second, and the lemmas on     *)
(* the exponential function, on the kernels, on powers and on series use     *)
(* no hypothesis at all.                                                     *)
(*                                                                           *)
(* Lemmas:                                                                   *)
(*   RZ_MOBIUS_ABEL          summation by parts against the Mertens function *)
(*   RZ_MOBIUS_DECAY         the sums of mu(n) g(n) are bounded if g(n) is   *)
(*                           O(n^(-s)) and g(n + 1) - g(n) is O(n^(-s) / n), *)
(*                           where s > 1/2                                   *)
(*   RZ_EXP_SQUARE           w^2 <= exp(w) for w >= 0                        *)
(*   RZ_EXP_KERNEL           the bounds for exp(-w) times w, |w - 1|,        *)
(*                           w |w - 1|, |2w - 1| and w |2w - 1|              *)
(*   RZ_RIESZ_KERNEL_STEP    the step of the kernel of F from n to n + 1     *)
(*   RZ_HL_KERNEL_STEP       the step of the kernel of G from n to n + 1     *)
(*   RZ_MIN_RPOW             min(1, w) <= w^t for w > 0 and 0 <= t <= 1      *)
(*   RZ_RPOW_SCALE           (x / n^2)^t = x^t n^(-2t)                       *)
(*   RZ_RIESZ_KERNEL_DECAY   the kernel of F and its steps in powers of n    *)
(*   RZ_HL_KERNEL_DECAY      the kernel of G and its steps in powers of n    *)
(*   RZ_PARTIAL_SUMS_BOUND   a bound for all partial sums of a series is a   *)
(*                           bound for its sum                               *)
(*   RZ_HL_MOBIUS_SERIES     G(x) is the sum of the mu(n) / n exp(-x / n^2)  *)
(*                                                                           *)
(* Needs: Extras/mertens_function.ml (MERTENS_FUNCTION_BOUND_NUM),           *)
(* Extras/mobius_series.ml (MOBIUS_SERIES_AT_1_REAL),                        *)
(* Extras/liouville_function.ml (LVF_SUM_RPOW) and Extras/riesz_series.ml    *)
(* (RIESZ_SERIES_MOBIUS, HARDY_LITTLEWOOD_SERIES_MOBIUS). Of HOL Light:      *)
(* Library/multiplicative.ml (mobius), Multivariate/transcendentals.ml       *)
(* (rpow, RPOW_ADD, RPOW_SUB, RPOW_NEG, RPOW_INV, RPOW_DIV, RPOW_RPOW,       *)
(* RPOW_POW, RPOW_ONE, RPOW_LE2, RPOW_LE_1, RPOW_MONO_LE, RPOW_MONO_INV,     *)
(* RPOW_POS_LE, REAL_EXP_LE_X, REAL_EXP_ADD, REAL_EXP_N, REAL_EXP_NEG),      *)
(* Multivariate/realanalysis.ml (real_sums, real_infsum, REAL_SUMS_INFSUM,   *)
(* REAL_SUMS_SUMMABLE, REAL_INFSUM_UNIQUE, REAL_SERIES_FROM,                 *)
(* REAL_SERIES_ADD, REAL_SERIES_LMUL, REALLIM_ABS, REALLIM_UBOUND,           *)
(* REAL_DIFFERENTIABLE_BOUND, REAL_DIFF_TAC), Multivariate/zeta.ml           *)
(* (riemann_zeta), Sieve/dseries.ml (RPOW_NUM_MONO), and of the core the     *)
(* sums over intervals of natural numbers (SUM_PARTIAL_PRE, SUM_ABS_LE,      *)
(* SUM_EQ_NUMSEG, SUM_POS_LE_NUMSEG). The load of                            *)
(* Extras/mertens_function.ml, which is needed first, reads all of these     *)
(* files of HOL Light. Extras/riesz_series.ml, which reads no proof of a     *)
(* hypothesis, is needed last.                                               *)
(* Priority: real.                                                           *)
(* ========================================================================= *)

type_invention_error := false;;
needs "Extras/mertens_function.ml";;
type_invention_error := false;;
needs "Extras/mobius_series.ml";;
type_invention_error := false;;
needs "Extras/liouville_function.ml";;
type_invention_error := false;;
needs "Library/multiplicative.ml";;
needs "Multivariate/transcendentals.ml";;
needs "Multivariate/realanalysis.ml";;
needs "Multivariate/zeta.ml";;
needs "Sieve/dseries.ml";;
type_invention_error := false;;
needs "Extras/riesz_series.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* RZ_MOBIUS_ABEL: summation by parts against the Mertens function. Let      *)
(* |M(n)| <= C n^h for all n, with h = 1/2 + e (MERTENS_FUNCTION_BOUND_NUM;  *)
(* C is replaced by |C|). As mu(k) = M(k) - M(k - 1) for k >= 1, the sum of  *)
(* the mu(k) g(k) over k <= N is                                             *)
(*     g(N + 1) M(N) - g(1) M(0) - sum of M(k) (g(k + 1) - g(k)) over k <= N *)
(* (SUM_PARTIAL_PRE), and M(0) = 0. The first term is at most                *)
(* |C| N^h |g(N + 1)| in absolute value, and a term of the sum at most       *)
(* |C| k^h b(k). For N = 0 the sum is empty, and the bound is not negative.  *)
(* ------------------------------------------------------------------------- *)

let RZ_MOBIUS_ABEL = prove
 (`!e. &0 < e
       ==> ?C. !g b N.
                (!n. 1 <= n ==> abs(g(n + 1) - g n) <= b n)
                ==> abs(sum(1..N) (\n. mobius n * g n))
                    <= C * (&N rpow (&1 / &2 + e) * abs(g(N + 1)) +
                            sum(1..N) (\n. &n rpow (&1 / &2 + e) * b n))`,
  X_GEN_TAC `e:real` THEN DISCH_TAC THEN
  FIRST_ASSUM(X_CHOOSE_TAC `C:real` o MATCH_MP MERTENS_FUNCTION_BOUND_NUM) THEN
  SUBGOAL_THEN `!n. abs(sum(1..n) mobius) <= abs C * &n rpow (&1 / &2 + e)`
  ASSUME_TAC THENL
   [GEN_TAC THEN FIRST_X_ASSUM(MP_TAC o SPEC `n:num`) THEN
    MATCH_MP_TAC(REAL_ARITH
     `c * x <= d * x ==> a <= c * x ==> a <= d * x`) THEN
    MATCH_MP_TAC REAL_LE_RMUL THEN
    SIMP_TAC[RPOW_POS_LE; REAL_POS] THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  EXISTS_TAC `abs C` THEN REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `sum(1..N) (\n. mobius n * g n) =
    sum(1..N) (\k. g k * (sum(1..k) mobius - sum(1..k-1) mobius))`
  SUBST1_TAC THENL
   [MATCH_MP_TAC SUM_EQ_NUMSEG THEN X_GEN_TAC `k:num` THEN STRIP_TAC THEN
    ASM_SIMP_TAC[SUM_CLAUSES_RIGHT; LE_1] THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(ISPECL [`g:num->real`; `\k. sum(1..k) mobius`; `1`; `N:num`]
    SUM_PARTIAL_PRE) THEN
  REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  COND_CASES_TAC THENL
   [ALL_TAC;
    REWRITE_TAC[REAL_ABS_NUM] THEN MATCH_MP_TAC REAL_LE_MUL THEN
    REWRITE_TAC[REAL_ABS_POS] THEN MATCH_MP_TAC REAL_LE_ADD THEN
    SIMP_TAC[REAL_LE_MUL; RPOW_POS_LE; REAL_POS; REAL_ABS_POS] THEN
    MATCH_MP_TAC SUM_POS_LE_NUMSEG THEN ASM_ARITH_TAC] THEN
  REWRITE_TAC[SUB_REFL; SUM_CLAUSES_NUMSEG; ARITH; REAL_MUL_RZERO;
              REAL_SUB_RZERO; REAL_ADD_LDISTRIB] THEN
  MATCH_MP_TAC(REAL_ARITH
   `abs a <= x /\ abs b <= y ==> abs(a - b) <= x + y`) THEN
  CONJ_TAC THENL
   [REWRITE_TAC[REAL_ABS_MUL] THEN
    ONCE_REWRITE_TAC[REAL_ARITH
     `a * b <= c * d * a <=> a * b <= a * c * d`] THEN
    MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REWRITE_TAC[REAL_ABS_POS];
    ALL_TAC] THEN
  REWRITE_TAC[GSYM SUM_LMUL] THEN MATCH_MP_TAC SUM_ABS_LE THEN
  REWRITE_TAC[FINITE_NUMSEG; IN_NUMSEG] THEN X_GEN_TAC `k:num` THEN
  STRIP_TAC THEN REWRITE_TAC[REAL_ABS_MUL; REAL_MUL_ASSOC] THEN
  MATCH_MP_TAC REAL_LE_MUL2 THEN ASM_SIMP_TAC[REAL_ABS_POS]);;

(* ------------------------------------------------------------------------- *)
(* RZ_MOBIUS_DECAY: the sums of the mu(n) g(n) for a sequence that decays.   *)
(* Let s > 1/2, e = (s - 1/2) / 2 and h = 1/2 + e, so that h - s = -e, and   *)
(* let C be the constant of RZ_MOBIUS_ABEL for e; C >= 1, as its bound for   *)
(* the sequence g = 1 with b = 0 and N = 1 reads 1 <= C. Let                 *)
(* |g(n)| <= A n^(-s) and |g(n + 1) - g(n)| <= B n^(-s) / n for n >= 1; by   *)
(* n = 1, A >= 0 and B >= 0. In RZ_MOBIUS_ABEL with b(n) = B n^(-s) / n the  *)
(* first term is                                                             *)
(*     N^h |g(N + 1)| <= (N + 1)^h A (N + 1)^(-s) = A (N + 1)^(-e) <= A      *)
(* (RPOW_LE2, RPOW_NUM_MONO), and the second is the sum of the               *)
(*     n^h B n^(-s) / n = B n^(-(e + 1))                                     *)
(* over n <= N, which is at most B (1 + 1/e) (LVF_SUM_RPOW). So the sum of   *)
(* the mu(n) g(n) over n <= N is at most C (A + B (1 + 1/e)) in absolute     *)
(* value, and this is at most C (1 + 1/e) (A + B).                           *)
(* ------------------------------------------------------------------------- *)

let RZ_MOBIUS_DECAY = prove
 (`!s. &1 / &2 < s
       ==> ?C. &0 <= C /\
               !g A B N.
                 (!n. 1 <= n
                      ==> abs(g n) <= A * &n rpow (--s) /\
                          abs(g(n + 1) - g n) <= B * &n rpow (--s) / &n)
                 ==> abs(sum(1..N) (\n. mobius n * g n)) <= C * (A + B)`,
  X_GEN_TAC `s:real` THEN DISCH_TAC THEN
  ABBREV_TAC `e = (s - &1 / &2) / &2` THEN
  SUBGOAL_THEN
   `&0 < e /\ (&1 / &2 + e) + --s = --e /\
    (&1 / &2 + e) + --s + -- &1 = --(e + &1)`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "e" THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  FIRST_ASSUM(X_CHOOSE_TAC `C:real` o MATCH_MP RZ_MOBIUS_ABEL) THEN
  SUBGOAL_THEN `&0 <= C /\ &0 <= inv e` STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[REAL_LE_INV_EQ; REAL_LT_IMP_LE] THEN
    FIRST_ASSUM(MP_TAC o SPECL
     [`(\n. &1):num->real`; `(\n. &0):num->real`; `1`]) THEN
    REWRITE_TAC[SUM_SING_NUMSEG; MOBIUS_1; RPOW_ONE; REAL_SUB_REFL;
                REAL_ABS_NUM; REAL_LE_REFL; REAL_MUL_RZERO] THEN
    REAL_ARITH_TAC;
    ALL_TAC] THEN
  EXISTS_TAC `C * (&1 + inv e)` THEN
  ASM_SIMP_TAC[REAL_LE_MUL; REAL_LE_ADD; REAL_POS] THEN
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `&0 <= A /\ &0 <= B` STRIP_ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o SPEC `1`) THEN
    REWRITE_TAC[LE_REFL; RPOW_ONE; REAL_DIV_1; REAL_MUL_RID] THEN
    REAL_ARITH_TAC;
    ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPECL
   [`g:num->real`; `\n. B * &n rpow (--s) / &n`; `N:num`]) THEN
  ASM_SIMP_TAC[] THEN
  MATCH_MP_TAC(REAL_ARITH `x <= y ==> a <= x ==> a <= y`) THEN
  REWRITE_TAC[GSYM REAL_MUL_ASSOC] THEN MATCH_MP_TAC REAL_LE_LMUL THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(SPECL [`A:real`; `inv e`] REAL_LE_MUL) THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC(REAL_ARITH
   `p <= a /\ t <= b * (&1 + i)
    ==> &0 <= a * i ==> p + t <= (&1 + i) * (a + b)`) THEN
  CONJ_TAC THENL
   [TRANS_TAC REAL_LE_TRANS
     `&(N + 1) rpow (&1 / &2 + e) * A * &(N + 1) rpow (--s)` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC REAL_LE_MUL2 THEN
      ASM_SIMP_TAC[RPOW_POS_LE; REAL_POS; REAL_ABS_POS;
                   ARITH_RULE `1 <= N + 1`] THEN
      MATCH_MP_TAC RPOW_LE2 THEN
      REWRITE_TAC[REAL_POS; REAL_OF_NUM_LE; LE_ADD] THEN ASM_REAL_ARITH_TAC;
      GEN_REWRITE_TAC LAND_CONV [REAL_ARITH `x * a * y = a * x * y`] THEN
      ASM_SIMP_TAC[GSYM RPOW_ADD; REAL_OF_NUM_LT; ARITH_RULE `0 < N + 1`] THEN
      GEN_REWRITE_TAC RAND_CONV [GSYM REAL_MUL_RID] THEN
      MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REWRITE_TAC[] THEN
      MP_TAC(SPECL [`1`; `N + 1`; `e:real`] RPOW_NUM_MONO) THEN
      ASM_SIMP_TAC[RPOW_ONE; LE_REFL; ARITH_RULE `1 <= N + 1`;
                   REAL_LT_IMP_LE]];
    TRANS_TAC REAL_LE_TRANS
     `B * sum(1..N) (\n. &n rpow (--(e + &1)))` THEN
    CONJ_TAC THENL
     [REWRITE_TAC[GSYM SUM_LMUL] THEN MATCH_MP_TAC REAL_EQ_IMP_LE THEN
      MATCH_MP_TAC SUM_EQ_NUMSEG THEN X_GEN_TAC `n:num` THEN STRIP_TAC THEN
      REWRITE_TAC[] THEN
      SUBGOAL_THEN `!y. y / &n = y * &n rpow (-- &1)`
       (fun th -> REWRITE_TAC[th])
      THENL
       [REWRITE_TAC[real_div; RPOW_NEG; RPOW_POW; REAL_POW_1]; ALL_TAC] THEN
      GEN_REWRITE_TAC LAND_CONV
       [REAL_ARITH `x * b * y * z = b * x * y * z`] THEN
      ASM_SIMP_TAC[GSYM RPOW_ADD; REAL_OF_NUM_LT; LE_1];
      MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC LVF_SUM_RPOW THEN
      ASM_SIMP_TAC[FINITE_NUMSEG; IN_NUMSEG]]]);;

(* ------------------------------------------------------------------------- *)
(* The exponential function. RZ_EXP_SQUARE: w^2 <= exp(w) for w >= 0. As     *)
(* 1 + y <= exp(y) for every real y (REAL_EXP_LE_X), 2 <= exp(1) and         *)
(* w / 2 <= exp(w / 2 - 1), so that w <= exp(1) exp(w / 2 - 1) = exp(w / 2), *)
(* and the square of this is the claim. (For real powers                     *)
(* Multivariate/transcendentals.ml has w^c <= c^c exp(w - c),                *)
(* RPOW_LE_EXP_STRONG.)                                                      *)
(* RZ_EXP_KERNEL: for w >= 0 the numbers exp(-w), w exp(-w),                 *)
(* |w - 1| exp(-w), w |w - 1| exp(-w) and |2w - 1| exp(-w) are at most 1,    *)
(* and w |2w - 1| exp(-w) is at most 2. Multiplied by E = exp(w) these say   *)
(*     1 <= E,   w <= E,   |w - 1| <= E,   w |w - 1| <= E,   |2w - 1| <= E,  *)
(*     w |2w - 1| <= 2 E,                                                    *)
(* and they follow from 1 + w <= E and w^2 <= E: |w - 1| <= 1 + w;           *)
(* w (w - 1) <= w^2 and w (1 - w) <= w; 2w - 1 <= w^2, as (w - 1)^2 >= 0,    *)
(* and 1 - 2w <= 1; w (2w - 1) <= 2 w^2 and w (1 - 2w) <= w.                 *)
(* ------------------------------------------------------------------------- *)

let RZ_EXP_SQUARE = prove
 (`!w. &0 <= w ==> w pow 2 <= exp w`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `exp w = (exp(&1) * exp(w / &2 - &1)) pow 2` SUBST1_TAC THENL
   [REWRITE_TAC[GSYM REAL_EXP_ADD; GSYM REAL_EXP_N] THEN AP_TERM_TAC THEN
    REAL_ARITH_TAC;
    MATCH_MP_TAC REAL_POW_LE2 THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC(REAL_ARITH `&2 * w / &2 <= a ==> w <= a`) THEN
    MATCH_MP_TAC REAL_LE_MUL2 THEN
    MP_TAC(SPEC `&1` REAL_EXP_LE_X) THEN
    MP_TAC(SPEC `w / &2 - &1` REAL_EXP_LE_X) THEN ASM_REAL_ARITH_TAC]);;

let RZ_EXP_KERNEL = prove
 (`!w. &0 <= w
       ==> exp(--w) <= &1 /\ w * exp(--w) <= &1 /\
           abs(w - &1) * exp(--w) <= &1 /\
           w * abs(w - &1) * exp(--w) <= &1 /\
           abs(&2 * w - &1) * exp(--w) <= &1 /\
           w * abs(&2 * w - &1) * exp(--w) <= &2`,
  GEN_TAC THEN DISCH_TAC THEN
  MP_TAC(SPEC `w:real` RZ_EXP_SQUARE) THEN
  MP_TAC(SPEC `w:real` REAL_EXP_LE_X) THEN
  MP_TAC(SPEC `w - &1` REAL_LE_POW_2) THEN
  MP_TAC(SPEC `w:real` REAL_LE_POW_2) THEN
  ASM_REWRITE_TAC[] THEN REPEAT DISCH_TAC THEN
  REWRITE_TAC[REAL_EXP_NEG; REAL_MUL_ASSOC; GSYM real_div] THEN
  REWRITE_TAC[REAL_ARITH `inv x <= &1 <=> &1 / x <= &1`] THEN
  SIMP_TAC[REAL_LE_LDIV_EQ; REAL_EXP_POS_LT] THEN
  REWRITE_TAC[real_abs] THEN REPEAT COND_CASES_TAC THEN ASM_REAL_ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* The steps of the two kernels, by the mean value theorem. Let x > 0 and    *)
(* n >= 1, let u be a real number with n <= u <= n + 1, and w = x / u^2, so  *)
(* that 0 < w <= x / n^2.                                                    *)
(* RZ_RIESZ_KERNEL_STEP: g(u) = (x / u^2) exp(-x / u^2) has the derivative   *)
(*     g'(u) = (2 / u) w (w - 1) exp(-w),                                    *)
(* and w |w - 1| exp(-w) is at most 1 and at most w (RZ_EXP_KERNEL), so that *)
(*     |g'(u)| <= (2 / n) min(1, x / n^2).                                   *)
(* So |g(n + 1) - g(n)| is at most this bound (REAL_DIFFERENTIABLE_BOUND on  *)
(* the interval from n to n + 1, whose length is 1).                         *)
(* RZ_HL_KERNEL_STEP: g(u) = exp(-x / u^2) / u has the derivative            *)
(*     g'(u) = (2w - 1) exp(-w) / u^2.                                       *)
(* As |2w - 1| exp(-w) <= 1, |g'(u)| <= 1 / u^2 <= 1 / n^2; and as           *)
(* w |2w - 1| exp(-w) <= 2 and 1 / u^2 = w / x, |g'(u)| <= 2 / x.            *)
(* ------------------------------------------------------------------------- *)

let RZ_RIESZ_KERNEL_STEP = prove
 (`!x n. &0 < x /\ 1 <= n
         ==> abs(x / &(n + 1) pow 2 * exp(--(x / &(n + 1) pow 2)) -
                 x / &n pow 2 * exp(--(x / &n pow 2)))
             <= &2 / &n * min (&1) (x / &n pow 2)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `&0 < &n` ASSUME_TAC THENL
   [ASM_SIMP_TAC[REAL_OF_NUM_LT; LE_1]; ALL_TAC] THEN
  MP_TAC(ISPECL
   [`\u. x / u pow 2 * exp(--(x / u pow 2))`;
    `\u. &2 / u * x / u pow 2 * (x / u pow 2 - &1) * exp(--(x / u pow 2))`;
    `real_interval[&n,&(n + 1)]`;
    `&2 / &n * min (&1) (x / &n pow 2)`] REAL_DIFFERENTIABLE_BOUND) THEN
  REWRITE_TAC[IS_REALINTERVAL_INTERVAL; IN_REAL_INTERVAL] THEN
  ANTS_TAC THENL
   [X_GEN_TAC `u:real` THEN STRIP_TAC THEN
    SUBGOAL_THEN `&0 < u` ASSUME_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    CONJ_TAC THENL
     [REAL_DIFF_TAC THEN CONV_TAC NUM_REDUCE_CONV THEN
      POP_ASSUM MP_TAC THEN CONV_TAC REAL_FIELD;
      ALL_TAC] THEN
    SUBGOAL_THEN
     `&0 < x / u pow 2 /\ &0 < &2 / u /\
      x / u pow 2 <= x / &n pow 2 /\ &2 / u <= &2 / &n`
    STRIP_ASSUME_TAC THENL
     [ASM_SIMP_TAC[REAL_LT_DIV; REAL_POW_LT; REAL_OF_NUM_LT; ARITH] THEN
      REWRITE_TAC[real_div] THEN CONJ_TAC THEN MATCH_MP_TAC REAL_LE_LMUL THEN
      ASM_SIMP_TAC[REAL_LT_IMP_LE; REAL_POS] THEN
      MATCH_MP_TAC REAL_LE_INV2 THEN
      ASM_SIMP_TAC[REAL_POW_LT; REAL_POW_LE2; REAL_LT_IMP_LE];
      ALL_TAC] THEN
    ABBREV_TAC `w = x / u pow 2` THEN
    MP_TAC(SPEC `w:real` RZ_EXP_KERNEL) THEN
    ASM_SIMP_TAC[REAL_LT_IMP_LE] THEN STRIP_TAC THEN
    REWRITE_TAC[REAL_ABS_MUL; REAL_ABS_EXP] THEN
    ASM_SIMP_TAC[REAL_ARITH `&0 < y ==> abs y = y`] THEN
    ABBREV_TAC `p = abs(w - &1) * exp(--w)` THEN
    MATCH_MP_TAC REAL_LE_MUL2 THEN ASM_SIMP_TAC[REAL_LT_IMP_LE] THEN
    SUBGOAL_THEN `&0 <= p` ASSUME_TAC THENL
     [EXPAND_TAC "p" THEN
      SIMP_TAC[REAL_LE_MUL; REAL_ABS_POS; REAL_EXP_POS_LE];
      ALL_TAC] THEN
    MP_TAC(SPECL [`w:real`; `p:real`; `&1`] REAL_LE_LMUL) THEN
    MP_TAC(SPECL [`w:real`; `p:real`] REAL_LE_MUL) THEN
    ASM_REAL_ARITH_TAC;
    DISCH_THEN(MP_TAC o SPECL [`&(n + 1)`; `&n`]) THEN
    REWRITE_TAC[GSYM REAL_OF_NUM_ADD;
                REAL_ARITH `abs((n + &1) - n) = &1`; REAL_MUL_RID] THEN
    DISCH_THEN MATCH_MP_TAC THEN REAL_ARITH_TAC]);;

let RZ_HL_KERNEL_STEP = prove
 (`!x n. &0 < x /\ 1 <= n
         ==> abs(exp(--(x / &(n + 1) pow 2)) / &(n + 1) -
                 exp(--(x / &n pow 2)) / &n)
             <= min (inv(&n pow 2)) (&2 / x)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `&0 < &n` ASSUME_TAC THENL
   [ASM_SIMP_TAC[REAL_OF_NUM_LT; LE_1]; ALL_TAC] THEN
  MP_TAC(ISPECL
   [`\u. exp(--(x / u pow 2)) / u`;
    `\u. (&2 * x / u pow 2 - &1) * exp(--(x / u pow 2)) / u pow 2`;
    `real_interval[&n,&(n + 1)]`;
    `min (inv(&n pow 2)) (&2 / x)`] REAL_DIFFERENTIABLE_BOUND) THEN
  REWRITE_TAC[IS_REALINTERVAL_INTERVAL; IN_REAL_INTERVAL] THEN
  ANTS_TAC THENL
   [X_GEN_TAC `u:real` THEN STRIP_TAC THEN
    SUBGOAL_THEN `&0 < u` ASSUME_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    CONJ_TAC THENL
     [REAL_DIFF_TAC THEN CONV_TAC NUM_REDUCE_CONV THEN
      POP_ASSUM MP_TAC THEN CONV_TAC REAL_FIELD;
      ALL_TAC] THEN
    SUBGOAL_THEN
     `&0 < x / u pow 2 /\ &0 <= inv(u pow 2) /\
      inv(u pow 2) <= inv(&n pow 2)`
    STRIP_ASSUME_TAC THENL
     [REPEAT CONJ_TAC THENL
       [ASM_SIMP_TAC[REAL_LT_DIV; REAL_POW_LT];
        REWRITE_TAC[REAL_LE_INV_EQ; REAL_LE_POW_2];
        MATCH_MP_TAC REAL_LE_INV2 THEN
        ASM_SIMP_TAC[REAL_POW_LT; REAL_POW_LE2; REAL_LT_IMP_LE]];
      ALL_TAC] THEN
    ABBREV_TAC `w = x / u pow 2` THEN
    MP_TAC(SPEC `w:real` RZ_EXP_KERNEL) THEN
    ASM_SIMP_TAC[REAL_LT_IMP_LE] THEN STRIP_TAC THEN
    REWRITE_TAC[real_div; REAL_ABS_MUL; REAL_ABS_EXP; REAL_ABS_INV;
                REAL_ABS_POW; REAL_MUL_ASSOC] THEN
    ASM_SIMP_TAC[REAL_ARITH `&0 < u ==> abs u = u`] THEN
    ABBREV_TAC `q = abs(&2 * w - &1) * exp(--w)` THEN
    SUBGOAL_THEN `&0 <= q` ASSUME_TAC THENL
     [EXPAND_TAC "q" THEN
      SIMP_TAC[REAL_LE_MUL; REAL_ABS_POS; REAL_EXP_POS_LE];
      ALL_TAC] THEN
    REWRITE_TAC[REAL_LE_MIN] THEN CONJ_TAC THENL
     [GEN_REWRITE_TAC RAND_CONV [GSYM REAL_MUL_LID] THEN
      MATCH_MP_TAC REAL_LE_MUL2 THEN ASM_REWRITE_TAC[];
      REWRITE_TAC[GSYM real_div] THEN ASM_SIMP_TAC[REAL_LE_RDIV_EQ] THEN
      ONCE_REWRITE_TAC[REAL_ARITH `q / a * x = x / a * q`] THEN
      ASM_REWRITE_TAC[]];
    DISCH_THEN(MP_TAC o SPECL [`&(n + 1)`; `&n`]) THEN
    REWRITE_TAC[GSYM REAL_OF_NUM_ADD;
                REAL_ARITH `abs((n + &1) - n) = &1`; REAL_MUL_RID] THEN
    DISCH_THEN MATCH_MP_TAC THEN REAL_ARITH_TAC]);;

(* ------------------------------------------------------------------------- *)
(* Powers. RZ_MIN_RPOW: min(1, w) <= w^t for w > 0 and 0 <= t <= 1. For      *)
(* w <= 1, w = w^1 <= w^t (RPOW_MONO_INV), and for w >= 1, 1 <= w^t          *)
(* (RPOW_LE_1).                                                              *)
(* RZ_RPOW_SCALE: (x / n^2)^t = x^t n^(-2t), for all real x and t and every  *)
(* natural number n (RPOW_DIV, RPOW_RPOW, RPOW_NEG).                         *)
(* ------------------------------------------------------------------------- *)

let RZ_MIN_RPOW = prove
 (`!w t. &0 < w /\ &0 <= t /\ t <= &1 ==> min (&1) w <= w rpow t`,
  REPEAT STRIP_TAC THEN
  DISJ_CASES_TAC(REAL_ARITH `w <= &1 \/ &1 <= w`) THENL
   [MP_TAC(SPECL [`&1`; `t:real`; `w:real`] RPOW_MONO_INV) THEN
    ASM_REWRITE_TAC[RPOW_POW; REAL_POW_1] THEN ASM_REAL_ARITH_TAC;
    MP_TAC(SPECL [`w:real`; `t:real`] RPOW_LE_1) THEN ASM_REAL_ARITH_TAC]);;

let RZ_RPOW_SCALE = prove
 (`!x n t. (x / &n pow 2) rpow t = x rpow t * &n rpow (--(&2 * t))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[RPOW_DIV; real_div; RPOW_NEG] THEN
  AP_TERM_TAC THEN AP_TERM_TAC THEN REWRITE_TAC[GSYM RPOW_POW] THEN
  SIMP_TAC[RPOW_RPOW; REAL_POS]);;

(* ------------------------------------------------------------------------- *)
(* The kernels in powers of n. Let x > 0, n >= 1 and 0 <= t <= 1, and put    *)
(* z = x / n^2 > 0.                                                          *)
(* RZ_RIESZ_KERNEL_DECAY: g(n) = z exp(-z) is at most 1 and at most z        *)
(* (RZ_EXP_KERNEL), so it is at most z^t = x^t n^(-2t) (RZ_MIN_RPOW,         *)
(* RZ_RPOW_SCALE); and |g(n + 1) - g(n)| <= (2 / n) min(1, z) <= (2 / n) z^t *)
(* (RZ_RIESZ_KERNEL_STEP).                                                   *)
(* RZ_HL_KERNEL_DECAY: here min(1, 1/z) <= (1/z)^t = x^(-t) n^(2t), and      *)
(* n^(-(1 - 2t)) = n^(2t) / n (RPOW_SUB). As exp(-z) <= 1 and                *)
(* z exp(-z) <= 1, g(n) = exp(-z) / n is at most min(1, 1/z) / n, so it is   *)
(* at most x^(-t) n^(2t) / n. And |g(n + 1) - g(n)| is at most 1 / n^2 and   *)
(* at most 2 / x = 2 (1 / n^2) (1 / z) (RZ_HL_KERNEL_STEP), so it is at most *)
(* 2 (1 / n^2) min(1, 1/z) <= 2 (1 / n^2) x^(-t) n^(2t).                     *)
(* ------------------------------------------------------------------------- *)

let RZ_RIESZ_KERNEL_DECAY = prove
 (`!x n t. &0 < x /\ 1 <= n /\ &0 <= t /\ t <= &1
           ==> abs(x / &n pow 2 * exp(--(x / &n pow 2)))
               <= x rpow t * &n rpow (--(&2 * t)) /\
               abs(x / &(n + 1) pow 2 * exp(--(x / &(n + 1) pow 2)) -
                   x / &n pow 2 * exp(--(x / &n pow 2)))
               <= &2 * x rpow t * &n rpow (--(&2 * t)) / &n`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `&0 < &n /\ &0 < x / &n pow 2` STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[REAL_LT_DIV; REAL_POW_LT; REAL_OF_NUM_LT; LE_1];
    ALL_TAC] THEN
  MP_TAC(SPECL [`x / &n pow 2`; `t:real`] RZ_MIN_RPOW) THEN
  ASM_REWRITE_TAC[RZ_RPOW_SCALE] THEN DISCH_TAC THEN
  MP_TAC(SPECL [`x:real`; `n:num`] RZ_RIESZ_KERNEL_STEP) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(SPEC `x / &n pow 2` RZ_EXP_KERNEL) THEN
  ASM_SIMP_TAC[REAL_LT_IMP_LE] THEN STRIP_TAC THEN
  ABBREV_TAC `z = x / &n pow 2` THEN CONJ_TAC THENL
   [MP_TAC(SPECL [`z:real`; `exp(--z)`; `&1`] REAL_LE_LMUL) THEN
    MP_TAC(SPECL [`z:real`; `exp(--z)`] REAL_LE_MUL) THEN
    MP_TAC(SPEC `--z` REAL_EXP_POS_LE) THEN ASM_REAL_ARITH_TAC;
    FIRST_X_ASSUM(MATCH_MP_TAC o MATCH_MP (REAL_ARITH
     `a <= b ==> b <= c ==> a <= c`)) THEN
    REWRITE_TAC[REAL_ARITH `&2 * x * y / n = &2 / n * x * y`] THEN
    MATCH_MP_TAC REAL_LE_LMUL THEN
    ASM_SIMP_TAC[REAL_LE_DIV; REAL_POS; REAL_LT_IMP_LE]]);;

let RZ_HL_KERNEL_DECAY = prove
 (`!x n t. &0 < x /\ 1 <= n /\ &0 <= t /\ t <= &1
           ==> abs(exp(--(x / &n pow 2)) / &n)
               <= x rpow (--t) * &n rpow (--(&1 - &2 * t)) /\
               abs(exp(--(x / &(n + 1) pow 2)) / &(n + 1) -
                   exp(--(x / &n pow 2)) / &n)
               <= &2 * x rpow (--t) * &n rpow (--(&1 - &2 * t)) / &n`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `&0 < &n /\ &0 < x / &n pow 2` STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[REAL_LT_DIV; REAL_POW_LT; REAL_OF_NUM_LT; LE_1];
    ALL_TAC] THEN
  REWRITE_TAC[REAL_NEG_SUB] THEN
  ASM_SIMP_TAC[RPOW_SUB; RPOW_POW; REAL_POW_1] THEN
  MP_TAC(SPECL [`inv(x / &n pow 2)`; `t:real`] RZ_MIN_RPOW) THEN
  ASM_REWRITE_TAC[REAL_LT_INV_EQ; RPOW_INV; RZ_RPOW_SCALE; REAL_INV_MUL;
                  GSYM RPOW_NEG; REAL_MUL_RNEG; REAL_NEG_NEG] THEN
  DISCH_TAC THEN
  MP_TAC(SPECL [`x:real`; `n:num`] RZ_HL_KERNEL_STEP) THEN
  ASM_REWRITE_TAC[REAL_LE_MIN] THEN
  SUBGOAL_THEN
   `inv(&n pow 2) = inv(&n) * inv(&n) /\
    &2 / x = &2 * inv(&n) * inv(&n) * inv(x / &n pow 2)`
   (fun th -> REWRITE_TAC[th])
  THENL
   [REWRITE_TAC[REAL_INV_POW; REAL_POW_2] THEN
    MAP_EVERY UNDISCH_TAC [`&0 < x`; `&0 < &n`] THEN CONV_TAC REAL_FIELD;
    STRIP_TAC] THEN
  MP_TAC(SPEC `x / &n pow 2` RZ_EXP_KERNEL) THEN
  ASM_SIMP_TAC[REAL_LT_IMP_LE] THEN STRIP_TAC THEN
  ABBREV_TAC `z = x / &n pow 2` THEN CONJ_TAC THENL
   [MP_TAC(SPECL [`exp(--z)`; `&1`; `z:real`] REAL_LE_RDIV_EQ) THEN
    MP_TAC(SPECL [`exp(--z)`; `x rpow (--t) * &n rpow (&2 * t)`; `inv(&n)`]
      REAL_LE_RMUL) THEN
    MP_TAC(SPECL [`exp(--z)`; `inv(&n)`] REAL_LE_MUL) THEN
    MP_TAC(SPEC `--z` REAL_EXP_POS_LE) THEN
    MP_TAC(SPEC `&n` REAL_LE_INV_EQ) THEN ASM_REAL_ARITH_TAC;
    MP_TAC(SPECL [`inv(&n) * inv(&n)`; `&1`;
                  `x rpow (--t) * &n rpow (&2 * t)`] REAL_LE_LMUL) THEN
    MP_TAC(SPECL [`inv(&n) * inv(&n)`; `inv z`;
                  `x rpow (--t) * &n rpow (&2 * t)`] REAL_LE_LMUL) THEN
    MP_TAC(SPEC `inv(&n)` REAL_LE_SQUARE) THEN ASM_REAL_ARITH_TAC]);;

(* ------------------------------------------------------------------------- *)
(* Series. RZ_PARTIAL_SUMS_BOUND: if all partial sums of a convergent series *)
(* are at most b in absolute value, so is its sum (REALLIM_ABS,              *)
(* REALLIM_UBOUND).                                                          *)
(* RZ_HL_MOBIUS_SERIES: for every real x the series of the                   *)
(* mu(n) / n exp(-x / n^2) converges, and its sum is that of the series of   *)
(* the mu(n) / n (exp(-x / n^2) - 1). The latter converges                   *)
(* (HARDY_LITTLEWOOD_SERIES_MOBIUS), the series of the mu(n) / n converges   *)
(* to 0 (MOBIUS_SERIES_AT_1_REAL), and two convergent series are added term  *)
(* by term (REAL_SERIES_ADD).                                                *)
(* ------------------------------------------------------------------------- *)

let RZ_PARTIAL_SUMS_BOUND = prove
 (`!f l b. (f real_sums l) (from 1) /\ (!N. abs(sum(1..N) f) <= b)
           ==> abs l <= b`,
  REPEAT GEN_TAC THEN REWRITE_TAC[REAL_SERIES_FROM] THEN STRIP_TAC THEN
  MATCH_MP_TAC(ISPEC `sequentially` REALLIM_UBOUND) THEN
  EXISTS_TAC `\N. abs(sum(1..N) f)` THEN
  ASM_SIMP_TAC[REALLIM_ABS; TRIVIAL_LIMIT_SEQUENTIALLY; ALWAYS_EVENTUALLY]);;

let RZ_HL_MOBIUS_SERIES = prove
 (`!x. ((\n. mobius n / &n * exp(--(x / &n pow 2))) real_sums
        real_infsum (from 1)
          (\n. mobius n / &n * (exp(--(x / &n pow 2)) - &1))) (from 1)`,
  GEN_TAC THEN
  MP_TAC(CONJUNCT1(SPEC `x:real` HARDY_LITTLEWOOD_SERIES_MOBIUS)) THEN
  REWRITE_TAC[GSYM REAL_SUMS_INFSUM] THEN
  DISCH_THEN(MP_TAC o C CONJ MOBIUS_SERIES_AT_1_REAL) THEN
  DISCH_THEN(MP_TAC o MATCH_MP REAL_SERIES_ADD) THEN
  REWRITE_TAC[REAL_ADD_RID; REAL_ARITH `a * (b - &1) + a = a * b`]);;

(* ------------------------------------------------------------------------- *)
(* The bounds for the sums over n. RIESZ_MOBIUS_SUM_BOUND: let               *)
(* r = min(e, 3/4), t = 1/4 + r and s = 2t > 1/2, and let C be the constant  *)
(* of RZ_MOBIUS_DECAY for s. For x >= 1 the sequence                         *)
(* g(n) = (x / n^2) exp(-x / n^2) has |g(n)| <= x^t n^(-s) and               *)
(* |g(n + 1) - g(n)| <= 2 x^t n^(-s) / n (RZ_RIESZ_KERNEL_DECAY), so the     *)
(* sums of the mu(n) g(n) over n <= N are at most C (x^t + 2 x^t) in         *)
(* absolute value. They are the partial sums of a series that converges to   *)
(* x times the sum of the mu(n) / n^2 exp(-x / n^2) (RIESZ_SERIES_MOBIUS,    *)
(* REAL_SERIES_LMUL), so that number is at most 3 C x^t in absolute value    *)
(* (RZ_PARTIAL_SUMS_BOUND), and x^t <= x^(1/4 + e) (RPOW_MONO_LE).           *)
(* HARDY_LITTLEWOOD_MOBIUS_SUM_BOUND: the same with r = min(e, 1/4),         *)
(* t = 1/4 - r and s = 1 - 2t > 1/2, the sequence g(n) = exp(-x / n^2) / n   *)
(* (RZ_HL_KERNEL_DECAY), the series of RZ_HL_MOBIUS_SERIES, and              *)
(* x^(-t) <= x^(e - 1/4).                                                    *)
(* ------------------------------------------------------------------------- *)

let RIESZ_MOBIUS_SUM_BOUND = prove
 (`!e. &0 < e
       ==> ?C. !x. &1 <= x
                   ==> abs(x * real_infsum (from 1)
                                (\n. mobius n / &n pow 2 *
                                     exp(--(x / &n pow 2))))
                       <= C * x rpow (&1 / &4 + e)`,
  X_GEN_TAC `e:real` THEN DISCH_TAC THEN
  ABBREV_TAC `r = min e (&3 / &4)` THEN
  SUBGOAL_THEN `&0 < r /\ r <= e /\ r <= &3 / &4` STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "r" THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  MP_TAC(SPEC `&2 * (&1 / &4 + r)` RZ_MOBIUS_DECAY) THEN
  ANTS_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `C:real` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `&3 * C` THEN X_GEN_TAC `x:real` THEN DISCH_TAC THEN
  TRANS_TAC REAL_LE_TRANS
   `C * (x rpow (&1 / &4 + r) + &2 * x rpow (&1 / &4 + r))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC RZ_PARTIAL_SUMS_BOUND THEN
    EXISTS_TAC `\n. mobius n * x / &n pow 2 * exp(--(x / &n pow 2))` THEN
    CONJ_TAC THENL
     [MP_TAC(CONJUNCT1(SPEC `x:real` RIESZ_SERIES_MOBIUS)) THEN
      REWRITE_TAC[GSYM REAL_SUMS_INFSUM] THEN
      DISCH_THEN(MP_TAC o SPEC `x:real` o MATCH_MP REAL_SERIES_LMUL) THEN
      REWRITE_TAC[real_div; REAL_MUL_AC];
      X_GEN_TAC `N:num` THEN
      FIRST_X_ASSUM(MP_TAC o SPECL
       [`\n. x / &n pow 2 * exp(--(x / &n pow 2))`;
        `x rpow (&1 / &4 + r)`; `&2 * x rpow (&1 / &4 + r)`; `N:num`]) THEN
      REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
      X_GEN_TAC `n:num` THEN DISCH_TAC THEN
      MP_TAC(SPECL [`x:real`; `n:num`; `&1 / &4 + r`]
        RZ_RIESZ_KERNEL_DECAY) THEN
      ASM_REWRITE_TAC[REAL_MUL_ASSOC] THEN DISCH_THEN MATCH_MP_TAC THEN
      ASM_REAL_ARITH_TAC];
    REWRITE_TAC[REAL_ARITH `C * (a + &2 * a) = (&3 * C) * a`] THEN
    MATCH_MP_TAC REAL_LE_LMUL THEN CONJ_TAC THENL
     [ASM_REAL_ARITH_TAC;
      MATCH_MP_TAC RPOW_MONO_LE THEN ASM_REAL_ARITH_TAC]]);;

let HARDY_LITTLEWOOD_MOBIUS_SUM_BOUND = prove
 (`!e. &0 < e
       ==> ?C. !x. &1 <= x
                   ==> abs(real_infsum (from 1)
                            (\n. mobius n / &n * exp(--(x / &n pow 2))))
                       <= C * x rpow (e - &1 / &4)`,
  X_GEN_TAC `e:real` THEN DISCH_TAC THEN
  ABBREV_TAC `r = min e (&1 / &4)` THEN
  SUBGOAL_THEN `&0 < r /\ r <= e /\ r <= &1 / &4` STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "r" THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  MP_TAC(SPEC `&1 - &2 * (&1 / &4 - r)` RZ_MOBIUS_DECAY) THEN
  ANTS_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `C:real` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `&3 * C` THEN X_GEN_TAC `x:real` THEN DISCH_TAC THEN
  TRANS_TAC REAL_LE_TRANS
   `C * (x rpow (--(&1 / &4 - r)) + &2 * x rpow (--(&1 / &4 - r)))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC RZ_PARTIAL_SUMS_BOUND THEN
    EXISTS_TAC `\n. mobius n * exp(--(x / &n pow 2)) / &n` THEN
    CONJ_TAC THENL
     [MP_TAC(SPEC `x:real` RZ_HL_MOBIUS_SERIES) THEN
      DISCH_THEN(MP_TAC o MATCH_MP REAL_SUMS_SUMMABLE) THEN
      REWRITE_TAC[GSYM REAL_SUMS_INFSUM; real_div; REAL_MUL_AC];
      X_GEN_TAC `N:num` THEN
      FIRST_X_ASSUM(MP_TAC o SPECL
       [`\n. exp(--(x / &n pow 2)) / &n`;
        `x rpow (--(&1 / &4 - r))`; `&2 * x rpow (--(&1 / &4 - r))`;
        `N:num`]) THEN
      REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
      X_GEN_TAC `n:num` THEN DISCH_TAC THEN
      MP_TAC(SPECL [`x:real`; `n:num`; `&1 / &4 - r`]
        RZ_HL_KERNEL_DECAY) THEN
      ASM_REWRITE_TAC[REAL_MUL_ASSOC] THEN DISCH_THEN MATCH_MP_TAC THEN
      ASM_REAL_ARITH_TAC];
    REWRITE_TAC[REAL_ARITH `C * (a + &2 * a) = (&3 * C) * a`] THEN
    MATCH_MP_TAC REAL_LE_LMUL THEN CONJ_TAC THENL
     [ASM_REAL_ARITH_TAC;
      MATCH_MP_TAC RPOW_MONO_LE THEN ASM_REAL_ARITH_TAC]]);;

(* ------------------------------------------------------------------------- *)
(* The theorems. The series of Riesz converges to x times the sum of the     *)
(* mu(n) / n^2 exp(-x / n^2) (RIESZ_SERIES_MOBIUS), which is bounded by      *)
(* RIESZ_MOBIUS_SUM_BOUND. The series of Hardy and Littlewood converges to   *)
(* the sum of the mu(n) / n (exp(-x / n^2) - 1)                              *)
(* (HARDY_LITTLEWOOD_SERIES_MOBIUS), which is the sum of the                 *)
(* mu(n) / n exp(-x / n^2) (RZ_HL_MOBIUS_SERIES, REAL_INFSUM_UNIQUE) and is  *)
(* bounded by HARDY_LITTLEWOOD_MOBIUS_SUM_BOUND.                             *)
(* ------------------------------------------------------------------------- *)

let RIESZ_SERIES_BOUND = prove
 (`!e. &0 < e
       ==> ?C. !x. &1 <= x
                   ==> ?r. ((\k. --(&1) pow (k + 1) * x pow k /
                                 (&(FACT(k - 1)) *
                                  Re(riemann_zeta(Cx(&(2 * k))))))
                            real_sums r) (from 1) /\
                           abs r <= C * x rpow (&1 / &4 + e)`,
  X_GEN_TAC `e:real` THEN DISCH_TAC THEN
  FIRST_ASSUM(X_CHOOSE_TAC `C:real` o MATCH_MP RIESZ_MOBIUS_SUM_BOUND) THEN
  EXISTS_TAC `C:real` THEN X_GEN_TAC `x:real` THEN DISCH_TAC THEN
  EXISTS_TAC `x * real_infsum (from 1)
                    (\n. mobius n / &n pow 2 * exp(--(x / &n pow 2)))` THEN
  ASM_SIMP_TAC[RIESZ_SERIES_MOBIUS]);;

let HARDY_LITTLEWOOD_SERIES_BOUND = prove
 (`!e. &0 < e
       ==> ?C. !x. &1 <= x
                   ==> ?r. ((\k. (--x) pow k /
                                 (&(FACT k) *
                                  Re(riemann_zeta(Cx(&(2 * k + 1))))))
                            real_sums r) (from 1) /\
                           abs r <= C * x rpow (e - &1 / &4)`,
  X_GEN_TAC `e:real` THEN DISCH_TAC THEN
  FIRST_ASSUM(X_CHOOSE_TAC `C:real` o
    MATCH_MP HARDY_LITTLEWOOD_MOBIUS_SUM_BOUND) THEN
  EXISTS_TAC `C:real` THEN X_GEN_TAC `x:real` THEN DISCH_TAC THEN
  EXISTS_TAC `real_infsum (from 1)
                (\n. mobius n / &n * (exp(--(x / &n pow 2)) - &1))` THEN
  REWRITE_TAC[HARDY_LITTLEWOOD_SERIES_MOBIUS] THEN
  REWRITE_TAC[GSYM(MATCH_MP REAL_INFSUM_UNIQUE
   (SPEC `x:real` RZ_HL_MOBIUS_SERIES))] THEN
  ASM_SIMP_TAC[]);;

prioritize_real();;
prioritize_num();;
