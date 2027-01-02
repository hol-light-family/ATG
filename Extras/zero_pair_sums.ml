(* ========================================================================= *)
(* Two lemmas for the mean value theorems of Cramer and of Selberg: the mean *)
(* square of a sum of powers y^(1/2 + i g), and the sum over the pairs of    *)
(* the zeros of the Riemann zeta function.                                   *)
(*                                                                           *)
(*   CM_MEAN_SQUARE                                                          *)
(*     |- !S c X Y.                                                          *)
(*          FINITE S /\ &0 < X /\ X <= Y                                     *)
(*          ==> real_integral (real_interval[X,Y])                           *)
(*                (\y. norm(vsum S (\g. c g *                                *)
(*                                      Cx y cpow                            *)
(*                                      (Cx(&1 / &2) + ii * Cx g)))          *)
(*                     pow 2)                                                *)
(*              <= &24 * Y pow 2 *                                           *)
(*                 sum S (\g. sum S (\h. norm(c g) * norm(c h) /             *)
(*                                       (&1 + abs(g - h)) pow 2))           *)
(*   CM_ZERO_PAIRS                                                           *)
(*     |- ?C. !T. sum {g | abs g <= T /\                                     *)
(*                         riemann_zeta(Cx(&1 / &2) + ii * Cx g) = Cx(&0)}   *)
(*                    (\g. sum {h | abs h <= T /\                            *)
(*                                  riemann_zeta(Cx(&1 / &2) + ii * Cx h) =  *)
(*                                  Cx(&0)}                                  *)
(*                             (\h. &(minimal k.                             *)
(*                                      ~(higher_complex_derivative k        *)
(*                                          riemann_zeta                     *)
(*                                          (Cx(&1 / &2) + ii * Cx g) =      *)
(*                                        Cx(&0))) *                         *)
(*                                  &(minimal k.                             *)
(*                                      ~(higher_complex_derivative k        *)
(*                                          riemann_zeta                     *)
(*                                          (Cx(&1 / &2) + ii * Cx h) =      *)
(*                                        Cx(&0))) /                         *)
(*                                  (norm(Cx(&1 / &2) + ii * Cx g) *         *)
(*                                   norm(Cx(&1 / &2) + ii * Cx h) *         *)
(*                                   (&1 + abs(g - h)))))                    *)
(*                <= C                                                       *)
(*                                                                           *)
(* In the usual notation. Let S be a finite set of real numbers, c a complex *)
(* function on S and 0 < X <= Y. The integral over [X,Y] of                  *)
(*   |U(y)|^2,   U(y) = the sum over g in S of c(g) y^(1/2 + i g),           *)
(* is at most 24 Y^2 times the sum over the pairs g, h in S of               *)
(*   |c(g)| |c(h)| / (1 + |g - h|)^2.                                        *)
(* This is the first statement; there is no zeta function in it. For the     *)
(* second, the real numbers g with zeta(1/2 + i g) = 0 are called ordinates, *)
(* as in Extras/zero_ordinates.ml; rho = 1/2 + i g is the zero, and m(g) is  *)
(* its order, the least k such that the k-th derivative of zeta at rho is    *)
(* not 0. The sum over the pairs of ordinates g, h with |g|, |h| <= T of     *)
(*   m(g) m(h) / (|rho| |rho'| (1 + |g - h|)),   rho' = 1/2 + i h,           *)
(* is at most a constant C that does not depend on T: the double series over *)
(* the pairs of the zeros converges.                                         *)
(*                                                                           *)
(* These are the two lemmas on the zeros in the proof of Cramer's mean value *)
(* theorem, that the integral of (psi(x) - x)^2 over [X,2X] is O(X^2)        *)
(* (Extras/cramer_mean_value.ml): psi(x) - x is, up to small terms, an       *)
(* average of the sums of m(g) y^rho / rho over the zeros, and the first     *)
(* lemma with c(g) = m(g) / rho bounds the mean square of such a sum by a    *)
(* double sum that is, term by term, at most the double sum of the second.   *)
(* The square of 1 + |g - h| in the first lemma is what the mean square of   *)
(* psi(x + h) - psi(x) - h over [X,2X] needs (A. Selberg (1943);             *)
(* Extras/selberg_mean_square.ml, with the sums over the pairs of the zeros  *)
(* of Extras/zero_pairs_low_high.ml): with the first power of 1 + |g - h| a  *)
(* logarithm would be lost there. See H. Cramer, "Ein Mittelwertsatz in der  *)
(* Primzahltheorie", Mathematische Zeitschrift 12 (1922), 147-153, and       *)
(* H. L. Montgomery and R. C. Vaughan, Multiplicative number theory I,       *)
(* chapter 13; for the mean square of the primes in short intervals see      *)
(* B. Saffari and R. C. Vaughan, "On the fractional parts of x/n and related *)
(* sequences. II", Annales de l'Institut Fourier 27 (1977), no. 2, 1-30. The *)
(* constant 24 of the first lemma is not the best one, and the second lemma  *)
(* says only that a constant exists.                                         *)
(*                                                                           *)
(* The statements have no hypothesis. The first is analysis and uses none.   *)
(* The second is about the zeros on the critical line; in the books it is a  *)
(* statement about all the zeros in the critical strip that needs no         *)
(* hypothesis, a consequence of the count of the zeros in intervals of       *)
(* length one. The proof here takes that count from                          *)
(* Extras/von_koch_contour.ml (VK_LD_ZERO_RING), for the zeros of            *)
(* Z(s) = (s - 1) zeta(s) in the half-plane Re s > 0, which lie on the line  *)
(* Re s = 1/2 by the Riemann hypothesis (VK_XI_ZERO_HALF of                  *)
(* Extras/von_koch_zeta.ml, from RH_MAIN_RIEMANN_HYPOTHESIS of               *)
(* RH/riemann_hypothesis.ml, a theorem of this repository). In the           *)
(* statements:                                                               *)
(*                                                                           *)
(* - Cx embeds the real numbers in the complex numbers, ii is the imaginary  *)
(*   unit and w cpow z is the power w^z of HOL Light, exp(z log w) for w     *)
(*   other than 0 (Multivariate/transcendentals.ml); vsum and sum are finite *)
(*   sums of complex and of real numbers, and real_integral s f is the       *)
(*   integral of the real function f over the set s                          *)
(*   (Multivariate/realanalysis.ml).                                         *)
(* - riemann_zeta is the zeta function of HOL Light (Multivariate/zeta.ml);  *)
(*   minimal k. P k is the least natural number k with P k, and              *)
(*   higher_complex_derivative k f z is the k-th derivative of f at z.       *)
(* - The sets of the second statement are finite (CM_ORDINATES_FINITE), so   *)
(*   that the sums are sums over the ordinates. CM_ZERO_PAIRS_SUBSET is the  *)
(*   same bound for every set of ordinates g with |g| <= T.                  *)
(*                                                                           *)
(* The proofs, in the order of the file.                                     *)
(*                                                                           *)
(* The mean square. The function y^w of y > 0 has the primitive              *)
(* y^(w + 1) / (w + 1), for w other than -1 (CM_POWER_INTEGRAL). So for      *)
(* 0 < X <= Y the integral of Re(a y^w) over [X,Y] is the real part of       *)
(* a (Y^(w + 1) - X^(w + 1)) / (w + 1) (CM_POWER_MEAN_INTEGRAL); for         *)
(* w = 1 + i u it is at most                                                 *)
(*   |a| (Y^2 + X^2) / |2 + i u| <= 4 Y^2 |a| / (1 + |u|)                    *)
(* in absolute value, as 2 |2 + i u| >= 2 + |u| (CM_POWER_MEAN). For y > 0   *)
(* the square |U(y)|^2 is the double sum of                                  *)
(* Re(c(g) cnj(c(h)) y^(1 + i (g - h))) (CM_SQUARE_EXPAND); its integral     *)
(* over [X,Y] is the double sum of the integrals of these functions          *)
(* (CM_MEAN_SQUARE_INTEGRAL), and it is integrable over every interval       *)
(* [X,Y] with X > 0 (CM_MEAN_SQUARE_INTEGRABLE). This gives each pair g, h   *)
(* the factor 1 / (1 + |g - h|) once. The second factor comes from an        *)
(* average over the scale. For 1 <= v <= 2 the interval [X v / 2, Y v]       *)
(* contains [X,Y] (CM_SCALE_INTERVAL), and |U|^2 is not negative: its        *)
(* integral over [X,Y] is at most its integral F(v) over [X v / 2, Y v],     *)
(* and so at most the integral of F over [1,2]. The integral of              *)
(* Re(a y^(1 + i u)) over [X v / 2, Y v] is Re(a' v^(2 + i u)) with          *)
(* a' = a (Y^(2 + i u) - (X/2)^(2 + i u)) / (2 + i u), and the integral of   *)
(* this function of v over [1,2] is given by CM_POWER_MEAN_INTEGRAL once     *)
(* more: it is at most                                                       *)
(*   |a| ((5/4) Y^2 / |2 + i u|) (9 / |3 + i u|) <= 24 Y^2 |a| / (1 + |u|)^2 *)
(* in absolute value (CM_POWER_DOUBLE_MEAN). No theorem on double integrals  *)
(* is needed, as the inner integrals are known in closed form.               *)
(*                                                                           *)
(* The double series. The zeros are counted in the rings                     *)
(* k <= |Im z| < k + 1, k = 0, 1, 2, ... Let f be an admissible function     *)
(* (vk_admissible m K f of Extras/von_koch_zeta.ml; Z is admissible with     *)
(* m = 2 and K = 12) whose zeros in the half-plane Re s > 0 lie on the line  *)
(* Re s = 1/2, with the orders m(z) = vk_order f z. The sum of m(z) / |z|    *)
(* over the zeros z in the ring k is at most a(k + 1) / (k + 1), where       *)
(* a(n) = C0 (log K + (m + 1) log(n + 2)) (VK_LD_ZERO_RING). For z in the    *)
(* ring k and w in the ring l, 1 + |k - l| <= 2 (1 + |Im z - Im w|)          *)
(* (CM_RING_DISTANCE). Adding up the rings, first over w and then over z     *)
(* (CM_RING_WEIGHT, on VK_LD_RING_SUM, and CM_RING_PAIRS; the two are stated *)
(* for any weight on the zeros that is not negative in the place of          *)
(* m(z) / |z|, for the rings from M to N, and for any power of               *)
(* 1 + |Im z - Im w|, and so serve Extras/zero_pairs_low_high.ml too), the   *)
(* sum over the pairs z, w with |Im z|, |Im w| < N of                        *)
(* m(z) m(w) / (|z| |w| (1 + |Im z - Im w|)) is at most twice                *)
(*   the sum over n, j = 1, ..., N of a(n) a(j) / (n j (1 + |n - j|)).       *)
(* This double sum is bounded (CM_PAIR_SERIES). For a(n) a(j) is at most     *)
(* (a(n)^2 + a(j)^2) / 2, and the two halves give the same sum, by the       *)
(* symmetry of the other factor. If u, v, w > 0 and u <= v + w, then         *)
(*   1 / (u v w) <= u^(-3/2) (v^(-3/2) + w^(-3/2))                           *)
(* (CM_PAIR_KERNEL: with a = sqrt u, b = sqrt v, c = sqrt w this is          *)
(* a b c <= b^3 + c^3, which holds as a <= b + c and                         *)
(* (b + c) b c <= b^3 + c^3); here u = n, v = j and w = 1 + |n - j|. The     *)
(* sums over j of j^(-3/2) and of (1 + |n - j|)^(-3/2) are at most 3 and 6   *)
(* (CM_ZETA_PARTIAL, CM_PAIR_SHIFT: a finite partial sum of the series of    *)
(* n^(-s) is at most s / (s - 1), by REAL_INFSUM_ZETA_BOUNDS of HOL Light).  *)
(* And a(n)^2 <= A n^(1/4) with A = C0^2 (log K + 11 (m + 1))^2              *)
(* (CM_RING_LOG, from log n <= 8 n^(1/8): LOG_POW_LE_RPOW of                 *)
(* Extras/log_power_bound.ml), so that the sum over n is at most 9 A times   *)
(* the sum of n^(-5/4), which is at most 5. This is                          *)
(* CM_ZERO_PAIRS_ADMISSIBLE, with the bound C (log K + m + 1)^2 for every    *)
(* such f.                                                                   *)
(*                                                                           *)
(* The ordinates. The point 1/2 + i g is not the point 1 (CM_LINE_POINT), so *)
(* that Z and zeta vanish there together and m(g) is the order of Z there    *)
(* (RVM_ORDER_DERIVATIVE of Extras/zero_counting.ml). For every condition P  *)
(* on the height, the zeros z of Z in the half-plane Re s > 0 with P(Im z)   *)
(* are the points 1/2 + i g for the ordinates g with P(g)                    *)
(* (CM_ZEROS_ORDINATES; here the Riemann hypothesis enters once more, as     *)
(* VK_XI_ZERO_HALF). The map g |-> 1/2 + i g is injective. So the sum of     *)
(* m(z) f(z) over these zeros, for a complex function f and with the order   *)
(* m(z) = rh_primes_zeta_order z of Z at z, is the sum of m(g) f(1/2 + i g)  *)
(* over these ordinates (CM_ZERO_SUM_ORDINATES; Extras/cramer_mean_value.ml, *)
(* Extras/landau_formula.ml and Extras/explicit_formula.ml pass from their   *)
(* sums over the zeros of Z to sums over the ordinates by it). For pairs: if *)
(* these zeros are finitely many and k >= 0 is a function of two complex     *)
(* numbers, the sum of m(g) m(h) k(1/2 + i g, 1/2 + i h) over the pairs of a *)
(* set of ordinates with P is at most the sum of m(z) m(w) k(z, w) over the  *)
(* pairs of these zeros (CM_ZERO_PAIRS_ORDINATES, by CM_ZERO_SUM_ORDINATES   *)
(* in the inner and in the outer sum and by CM_PAIR_SUM_IMAGE;               *)
(* Extras/zero_pairs_low_high.ml passes from the pairs of the zeros of Z to  *)
(* the pairs of ordinates by it). With the condition |y| < N, for a natural  *)
(* number N > T, this gives the bound of CM_ZERO_PAIRS_ADMISSIBLE for every  *)
(* set of ordinates g with |g| <= T (CM_ZERO_PAIRS_SUBSET).                  *)
(*                                                                           *)
(* Lemmas:                                                                   *)
(*   CM_POWER_INTEGRAL          the integral of y^w over [X,Y]               *)
(*   CM_POWER_MEAN_INTEGRAL     the integral of Re(a y^w) over [X,Y]         *)
(*   CM_POWER_MEAN              the integral of Re(a y^(1 + i u)) over [X,Y] *)
(*                              is at most 4 Y^2 |a| / (1 + |u|)             *)
(*   CM_SCALE_INTERVAL          [X v / 2, Y v] lies in y > 0 and contains    *)
(*                              [X,Y], for 1 <= v <= 2                       *)
(*   CM_POWER_DOUBLE_MEAN       the integral over [1,2] of the integral of   *)
(*                              Re(a y^(1 + i u)) over [X v / 2, Y v] is at  *)
(*                              most 24 Y^2 |a| / (1 + |u|)^2                *)
(*   CM_SQUARE_EXPAND           |U(y)|^2 as a double sum                     *)
(*   CM_MEAN_SQUARE_INTEGRAL    the integral of |U|^2 over [X,Y] as a double *)
(*                              sum                                          *)
(*   CM_MEAN_SQUARE_INTEGRABLE  |U|^2 is integrable over [X,Y] for X > 0     *)
(*   CM_ZETA_PARTIAL            a finite partial sum of the series of        *)
(*                              n^(-s) is at most s / (s - 1)                *)
(*   CM_PAIR_KERNEL             if u <= v + w, then 1 / (u v w) is at most   *)
(*                              u^(-3/2) (v^(-3/2) + w^(-3/2))               *)
(*   CM_PAIR_SHIFT              the sum over j of (1 + |n - j|)^(-3/2) is at *)
(*                              most 6                                       *)
(*   CM_PAIR_SERIES             the double sum of                            *)
(*                              a(n) a(j) / (n j (1 + |n - j|)) is at most   *)
(*                              45 A, if a(n)^2 <= A n^(1/4)                 *)
(*   CM_RING_LOG                (log K + (m + 1) log(n + 2))^2 is at most    *)
(*                              (log K + 11 (m + 1))^2 n^(1/4)               *)
(*   CM_RING_DISTANCE           1 + |k - l| <= 2 (1 + |s - t|) for |s| in    *)
(*                              [k, k + 1) and |t| in [l, l + 1)             *)
(*   CM_RING_WEIGHT             a sum of w(z) p(z) over the zeros, added up  *)
(*                              ring by ring                                 *)
(*   CM_RING_PAIRS              a sum of w(z) w(v) / (1 + |Im z - Im v|)^e   *)
(*                              over the pairs of the zeros, added up ring   *)
(*                              by ring                                      *)
(*   CM_ZERO_PAIRS_ADMISSIBLE   the pairs of the zeros of an admissible      *)
(*                              function whose zeros lie on the line         *)
(*   CM_PAIR_SUM_IMAGE          a double sum over a set is at most the       *)
(*                              double sum over a finite set that contains   *)
(*                              its image under an injective map             *)
(*   CM_LINE_POINT              1/2 + i g is not the point 1                 *)
(*   CM_ZEROS_ORDINATES         the zeros of Z in the half-plane with a      *)
(*                              condition on the height are the points       *)
(*                              1/2 + i g for the ordinates g with it        *)
(*   CM_ZERO_SUM_ORDINATES      a sum of m(z) f(z) over these zeros is the   *)
(*                              sum of m(g) f(1/2 + i g) over these          *)
(*                              ordinates                                    *)
(*   CM_ZERO_PAIRS_ORDINATES    a sum of m(g) m(h) k(1/2 + i g, 1/2 + i h)   *)
(*                              over the pairs of a set of these ordinates   *)
(*                              is at most the sum of m(z) m(w) k(z, w) over *)
(*                              the pairs of these zeros                     *)
(*   CM_ORDINATES_FINITE        the ordinates g with |g| <= T are finitely   *)
(*                              many                                         *)
(*   CM_ZERO_PAIRS_SUBSET       the bound of CM_ZERO_PAIRS for every set of  *)
(*                              ordinates g with |g| <= T                    *)
(*                                                                           *)
(* Needs: Extras/zero_counting.ml (RVM_ORDER_DERIVATIVE, RVM_ZEROS_FINITE)   *)
(* and, in its load, Extras/von_koch_contour.ml (VK_LD_ZERO_RING,            *)
(* VK_LD_RING_SUM, VK_ZEROS_FINITE), Extras/von_koch_zeta.ml (vk_admissible, *)
(* vk_order, VK_XI_ADMISSIBLE, VK_XI_ZERO_HALF, VK_XI_ORDER),                *)
(* RH/rh_primes_zeta.ml (rh_primes_zeta_order, RH_PRIMES_ZETA_XI_ZERO) and   *)
(* RH/rh_rational.ml (rh_zeta_continuation); Extras/von_koch_smooth.ml       *)
(* (VKS_CPOW_DERIV); Extras/log_power_bound.ml (LOG_POW_LE_RPOW), which      *)
(* stands on HOL Light's library alone. Of HOL Light, all in the load of     *)
(* Extras/zero_counting.ml: Sieve/nt.ml (REAL_LE_DIV_BOTH),                  *)
(* Multivariate/canal.ml                                                     *)
(* (HAS_VECTOR_DERIVATIVE_COMPLEX_RMUL, HAS_INTEGRAL_COMPLEX_LMUL),          *)
(* Multivariate/transcendentals.ml (cpow and rpow with NORM_CPOW_REAL,       *)
(* CNJ_CPOW, CPOW_ADD, CPOW_MUL_REAL, RPOW_ADD, RPOW_LE2 and RPOW_SQRT;      *)
(* LOG_LT_X and LOG_MUL),                                                    *)
(* Multivariate/realanalysis.ml (HAS_REAL_INTEGRAL_RE_IM,                    *)
(* HAS_REAL_INTEGRAL_SUM, HAS_REAL_INTEGRAL_EQ, HAS_REAL_INTEGRAL_LE,        *)
(* REAL_INTEGRAL_SUBSET_LE; REAL_INFSUM_ZETA_BOUNDS,                         *)
(* REAL_PARTIAL_SUMS_LE_INFSUM_GEN, REAL_SUMMABLE_ZETA),                     *)
(* Multivariate/integration.ml (FUNDAMENTAL_THEOREM_OF_CALCULUS),            *)
(* Multivariate/complex_algebra.ml (DOT_COMPLEX_MUL_CNJ, VSUM_CX),           *)
(* Multivariate/vectors.ml (NORM_POW_2, DOT_LSUM, DOT_RSUM; vsum by its      *)
(* definition) and the core (SUM_IMAGE, SUM_EQ, SUM_CASES, SUM_SWAP_NUMSEG,  *)
(* SUM_SUBSET_SIMPLE, SUM_LMUL, FINITE_IMAGE_INJ_EQ).                        *)
(* Priority: real.                                                           *)
(* ========================================================================= *)

type_invention_error := false;;
needs "Extras/zero_counting.ml";;
type_invention_error := false;;
needs "Extras/von_koch_contour.ml";;
type_invention_error := false;;
needs "Extras/von_koch_zeta.ml";;
type_invention_error := false;;
needs "Extras/von_koch_smooth.ml";;
type_invention_error := false;;
needs "RH/rh_primes_zeta.ml";;
type_invention_error := false;;
needs "RH/rh_rational.ml";;
type_invention_error := false;;
needs "Extras/log_power_bound.ml";;
type_invention_error := false;;
needs "Sieve/nt.ml";;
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
(* The integral of a power. For a complex number w other than -1 and         *)
(* 0 < X <= Y the function y^w of the real variable y has the integral       *)
(* (Y^(w + 1) - X^(w + 1)) / (w + 1) over [X,Y]: the function                *)
(* y^(w + 1) / (w + 1) has the derivative y^w on the half-line y > 0         *)
(* (VKS_CPOW_DERIV of Extras/von_koch_smooth.ml).                            *)
(* ------------------------------------------------------------------------- *)

let CM_POWER_INTEGRAL = prove
 (`!w X Y. &0 < X /\ X <= Y /\ ~(w + Cx(&1) = Cx(&0))
           ==> ((\x. Cx(drop x) cpow w) has_integral
                (Cx Y cpow (w + Cx(&1)) - Cx X cpow (w + Cx(&1))) /
                (w + Cx(&1)))
               (interval[lift X,lift Y])`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`\x:real^1. Cx(drop x) cpow (w + Cx(&1)) / (w + Cx(&1))`;
                 `\x:real^1. Cx(drop x) cpow w`;
                 `lift X`; `lift Y`] FUNDAMENTAL_THEOREM_OF_CALCULUS) THEN
  ASM_REWRITE_TAC[LIFT_DROP; IN_INTERVAL_1] THEN ANTS_TAC THENL
   [X_GEN_TAC `x:real^1` THEN STRIP_TAC THEN
    MATCH_MP_TAC HAS_VECTOR_DERIVATIVE_AT_WITHIN THEN
    MP_TAC(SPECL [`w + Cx(&1)`; `x:real^1`] VKS_CPOW_DERIV) THEN
    ANTS_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    DISCH_THEN(MP_TAC o SPEC `inv(w + Cx(&1))` o
      MATCH_MP HAS_VECTOR_DERIVATIVE_COMPLEX_RMUL) THEN
    REWRITE_TAC[GSYM complex_div;
                COMPLEX_RING `(w + Cx(&1)) - Cx(&1) = w`] THEN
    MATCH_MP_TAC EQ_IMP THEN AP_THM_TAC THEN AP_TERM_TAC THEN
    UNDISCH_TAC `~(w + Cx(&1) = Cx(&0))` THEN CONV_TAC COMPLEX_FIELD;
    REWRITE_TAC[complex_div; COMPLEX_SUB_RDISTRIB]]);;

(* ------------------------------------------------------------------------- *)
(* The real part of a multiple of a power. For complex numbers a and w, w    *)
(* other than -1, and 0 < X <= Y the function Re(a y^w) of the real variable *)
(* y has the integral Re(a (Y^(w + 1) - X^(w + 1)) / (w + 1)) over [X,Y]:    *)
(* the real part of a times the integral of CM_POWER_INTEGRAL                *)
(* (HAS_INTEGRAL_COMPLEX_LMUL, HAS_REAL_INTEGRAL_RE_IM).                     *)
(* ------------------------------------------------------------------------- *)

let CM_POWER_MEAN_INTEGRAL = prove
 (`!a w X Y.
        &0 < X /\ X <= Y /\ ~(w + Cx(&1) = Cx(&0))
        ==> ((\y. Re(a * Cx y cpow w)) has_real_integral
             Re(a * (Cx Y cpow (w + Cx(&1)) - Cx X cpow (w + Cx(&1))) /
                    (w + Cx(&1))))
            (real_interval[X,Y])`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`w:complex`; `X:real`; `Y:real`] CM_POWER_INTEGRAL) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SPEC `a:complex` o
    MATCH_MP HAS_INTEGRAL_COMPLEX_LMUL) THEN
  REWRITE_TAC[GSYM IMAGE_LIFT_REAL_INTERVAL] THEN
  DISCH_THEN(MP_TAC o CONJUNCT1 o MATCH_MP HAS_REAL_INTEGRAL_RE_IM) THEN
  REWRITE_TAC[LIFT_DROP]);;

(* ------------------------------------------------------------------------- *)
(* The mean of y^(1 + i u). For a complex number a, a real number u and      *)
(* 0 < X <= Y the function Re(a y^(1 + i u)) is integrable over [X,Y], and   *)
(* its integral is at most 4 Y^2 |a| / (1 + |u|) in absolute value: it is    *)
(* the real part of a (Y^(2 + i u) - X^(2 + i u)) / (2 + i u)                *)
(* (CM_POWER_MEAN_INTEGRAL), where |Y^(2 + i u)| = Y^2,                      *)
(* |X^(2 + i u)| = X^2 <= Y^2 and 2 |2 + i u| >= 2 + |u|.                    *)
(* ------------------------------------------------------------------------- *)

let CM_POWER_MEAN = prove
 (`!a u X Y.
        &0 < X /\ X <= Y
        ==> (\y. Re(a * Cx y cpow (Cx(&1) + ii * Cx u)))
            real_integrable_on real_interval[X,Y] /\
            abs(real_integral (real_interval[X,Y])
                  (\y. Re(a * Cx y cpow (Cx(&1) + ii * Cx u))))
            <= &4 * Y pow 2 * norm a / (&1 + abs u)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`a:complex`; `Cx(&1) + ii * Cx u`; `X:real`; `Y:real`]
    CM_POWER_MEAN_INTEGRAL) THEN
  ASM_REWRITE_TAC[COMPLEX_RING
   `(Cx(&1) + ii * u) + Cx(&1) = Cx(&2) + ii * u`] THEN
  ABBREV_TAC `d = Cx(&2) + ii * Cx u` THEN
  SUBGOAL_THEN `&2 <= norm(d:complex) /\ abs u <= norm d`
  STRIP_ASSUME_TAC THENL
   [MP_TAC(SPEC `d:complex` COMPLEX_NORM_GE_RE_IM) THEN EXPAND_TAC "d" THEN
    REWRITE_TAC[RE_ADD; IM_ADD; RE_CX; IM_CX; RE_MUL_II; IM_MUL_II] THEN
    REAL_ARITH_TAC;
    ALL_TAC] THEN
  ANTS_TAC THENL
   [DISCH_THEN SUBST_ALL_TAC THEN POP_ASSUM_LIST(MP_TAC o end_itlist CONJ) THEN
    REWRITE_TAC[COMPLEX_NORM_0] THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  REWRITE_TAC[HAS_REAL_INTEGRAL_INTEGRABLE_INTEGRAL] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC) THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `norm(Cx Y cpow d) = Y pow 2 /\ norm(Cx X cpow d) = X pow 2 /\
    X pow 2 <= Y pow 2`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[NORM_CPOW_REAL; REAL_CX; RE_CX;
                 REAL_ARITH `&0 < X /\ X <= Y ==> &0 < Y`] THEN
    EXPAND_TAC "d" THEN
    REWRITE_TAC[RE_ADD; RE_CX; RE_MUL_II; IM_CX; REAL_NEG_0; REAL_ADD_RID;
                REAL_EXP_N] THEN
    ASM_SIMP_TAC[EXP_LOG; REAL_ARITH `&0 < X /\ X <= Y ==> &0 < Y`] THEN
    MATCH_MP_TAC REAL_POW_LE2 THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  TRANS_TAC REAL_LE_TRANS
   `norm(a * (Cx Y cpow d - Cx X cpow d) / d)` THEN
  REWRITE_TAC[COMPLEX_NORM_GE_RE_IM] THEN
  REWRITE_TAC[COMPLEX_NORM_MUL; COMPLEX_NORM_DIV; real_div] THEN
  REWRITE_TAC[REAL_ARITH `&4 * y * a * i = a * (&2 * y) * (&2 * i)`] THEN
  MATCH_MP_TAC REAL_LE_LMUL THEN REWRITE_TAC[NORM_POS_LE] THEN
  MATCH_MP_TAC REAL_LE_MUL2 THEN
  REWRITE_TAC[NORM_POS_LE; REAL_LE_INV_EQ] THEN CONJ_TAC THENL
   [MP_TAC(ISPECL [`Cx Y cpow d`; `Cx X cpow d`]
     (NORM_ARITH `!p q:complex. norm(p - q) <= norm p + norm q`)) THEN
    ASM_REAL_ARITH_TAC;
    REWRITE_TAC[GSYM real_div] THEN
    SUBGOAL_THEN `&0 < norm(d:complex)` ASSUME_TAC THENL
     [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    ASM_SIMP_TAC[REAL_LE_RDIV_EQ; REAL_ARITH `&0 <= abs u ==> &0 < &1 + abs u`;
                 REAL_ABS_POS] THEN
    REWRITE_TAC[REAL_ARITH `inv d * x = x / d`] THEN
    ASM_SIMP_TAC[REAL_LE_LDIV_EQ] THEN ASM_REAL_ARITH_TAC]);;

(* ------------------------------------------------------------------------- *)
(* The scale. For 0 < X <= Y and 1 <= v <= 2 the interval [X v / 2, Y v] is  *)
(* not empty, lies in the half-line y > 0 and contains the interval [X,Y].   *)
(* ------------------------------------------------------------------------- *)

let CM_SCALE_INTERVAL = prove
 (`!X Y v. &0 < X /\ X <= Y /\ &1 <= v /\ v <= &2
           ==> &0 < X * v / &2 /\ X * v / &2 <= Y * v /\
               X * v / &2 <= X /\ Y <= Y * v`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`X:real`; `v / &2`] REAL_LT_MUL) THEN
  MP_TAC(SPECL [`X:real`; `&1 - v / &2`] REAL_LE_MUL) THEN
  MP_TAC(SPECL [`Y:real`; `v - &1`] REAL_LE_MUL) THEN
  ASM_REAL_ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* The mean of y^(1 + i u) over the scale. For a complex number a, a real    *)
(* number u and 0 < X <= Y, the integral of Re(a y^(1 + i u)) over the       *)
(* interval [X v / 2, Y v], as a function of v, has over [1,2] the integral  *)
(*   Re(a (Y^d - (X/2)^d) / d (2^(d + 1) - 1) / (d + 1)),   d = 2 + i u,     *)
(* and this is at most 24 Y^2 |a| / (1 + |u|)^2 in absolute value. For the   *)
(* integral over [X v / 2, Y v] is Re(a ((Y v)^d - (X v / 2)^d) / d)         *)
(* (CM_POWER_MEAN_INTEGRAL), that is Re(a' v^d) with                         *)
(* a' = a (Y^d - (X/2)^d) / d (CPOW_MUL_REAL), and the integral of this over *)
(* [1,2] is given by CM_POWER_MEAN_INTEGRAL again. And                       *)
(*   |Y^d - (X/2)^d| <= (5/4) Y^2,   |2^(d + 1) - 1| <= 9,                   *)
(*   |d| >= (2/3) (1 + |u|),   |d + 1| >= (3/4) (1 + |u|),                   *)
(* so that the absolute value is at most (45/2) Y^2 |a| / (1 + |u|)^2        *)
(* (REAL_LE_DIV_BOTH of Sieve/nt.ml of HOL Light for the two quotients). The *)
(* second integration gives the second factor 1 / (1 + |u|).                 *)
(* ------------------------------------------------------------------------- *)

let CM_POWER_DOUBLE_MEAN = prove
 (`!a u X Y.
        &0 < X /\ X <= Y
        ==> ((\v. real_integral (real_interval[X * v / &2,Y * v])
                                (\y. Re(a * Cx y cpow (Cx(&1) + ii * Cx u))))
             has_real_integral
             Re(a * (Cx Y cpow (Cx(&2) + ii * Cx u) -
                     Cx(X / &2) cpow (Cx(&2) + ii * Cx u)) /
                    (Cx(&2) + ii * Cx u) *
                    (Cx(&2) cpow (Cx(&3) + ii * Cx u) - Cx(&1)) /
                    (Cx(&3) + ii * Cx u)))
            (real_interval[&1,&2]) /\
            abs(Re(a * (Cx Y cpow (Cx(&2) + ii * Cx u) -
                        Cx(X / &2) cpow (Cx(&2) + ii * Cx u)) /
                       (Cx(&2) + ii * Cx u) *
                       (Cx(&2) cpow (Cx(&3) + ii * Cx u) - Cx(&1)) /
                       (Cx(&3) + ii * Cx u)))
            <= &24 * Y pow 2 * norm a / (&1 + abs u) pow 2`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ABBREV_TAC `d = Cx(&2) + ii * Cx u` THEN
  SUBGOAL_THEN
   `Cx(&3) + ii * Cx u = d + Cx(&1) /\
    (Cx(&1) + ii * Cx u) + Cx(&1) = d`
   (CONJUNCTS_THEN2 SUBST1_TAC ASSUME_TAC)
  THENL
   [EXPAND_TAC "d" THEN CONJ_TAC THEN CONV_TAC COMPLEX_RING; ALL_TAC] THEN
  SUBGOAL_THEN
   `&2 <= norm(d:complex) /\ abs u <= norm d /\
    &3 <= norm(d + Cx(&1)) /\ abs u <= norm(d + Cx(&1)) /\
    Re d = &2 /\ Re(d + Cx(&1)) = &3`
  STRIP_ASSUME_TAC THENL
   [MP_TAC(SPEC `d:complex` COMPLEX_NORM_GE_RE_IM) THEN
    MP_TAC(SPEC `d + Cx(&1)` COMPLEX_NORM_GE_RE_IM) THEN EXPAND_TAC "d" THEN
    REWRITE_TAC[RE_ADD; IM_ADD; RE_CX; IM_CX; RE_MUL_II; IM_MUL_II] THEN
    REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `~(d = Cx(&0)) /\ ~(d + Cx(&1) = Cx(&0))`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN DISCH_THEN(MP_TAC o AP_TERM `norm:complex->real`) THEN
    REWRITE_TAC[COMPLEX_NORM_0] THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  ABBREV_TAC `a' = a * (Cx Y cpow d - Cx(X / &2) cpow d) / d` THEN
  SUBGOAL_THEN
   `a * (Cx Y cpow d - Cx(X / &2) cpow d) / d *
    (Cx(&2) cpow (d + Cx(&1)) - Cx(&1)) / (d + Cx(&1)) =
    a' * (Cx(&2) cpow (d + Cx(&1)) - Cx(&1)) / (d + Cx(&1))`
  SUBST1_TAC THENL
   [EXPAND_TAC "a'" THEN REWRITE_TAC[COMPLEX_MUL_ASSOC]; ALL_TAC] THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC HAS_REAL_INTEGRAL_EQ THEN
    EXISTS_TAC `\v. Re(a' * Cx v cpow d)` THEN CONJ_TAC THENL
     [X_GEN_TAC `v:real` THEN REWRITE_TAC[IN_REAL_INTERVAL] THEN
      STRIP_TAC THEN
      CONV_TAC SYM_CONV THEN MATCH_MP_TAC REAL_INTEGRAL_UNIQUE THEN
      MP_TAC(SPECL [`X:real`; `Y:real`; `v:real`] CM_SCALE_INTERVAL) THEN
      ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
      MP_TAC(SPECL [`a:complex`; `Cx(&1) + ii * Cx u`; `X * v / &2`; `Y * v`]
        CM_POWER_MEAN_INTEGRAL) THEN
      ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC EQ_IMP THEN AP_THM_TAC THEN AP_TERM_TAC THEN
      AP_TERM_TAC THEN EXPAND_TAC "a'" THEN
      SUBGOAL_THEN
       `Cx(Y * v) cpow d = Cx Y cpow d * Cx v cpow d /\
        Cx(X * v / &2) cpow d = Cx(X / &2) cpow d * Cx v cpow d`
       (CONJUNCTS_THEN SUBST1_TAC)
      THENL
       [REWRITE_TAC[REAL_ARITH `X * v / &2 = X / &2 * v`] THEN
        REWRITE_TAC[CX_MUL] THEN
        CONJ_TAC THEN MATCH_MP_TAC CPOW_MUL_REAL THEN
        REWRITE_TAC[REAL_CX; RE_CX] THEN ASM_REAL_ARITH_TAC;
        UNDISCH_TAC `~(d = Cx(&0))` THEN CONV_TAC COMPLEX_FIELD];
      MP_TAC(SPECL [`a':complex`; `d:complex`; `&1`; `&2`]
        CM_POWER_MEAN_INTEGRAL) THEN
      ASM_REWRITE_TAC[CPOW_1] THEN CONV_TAC REAL_RAT_REDUCE_CONV THEN
      REWRITE_TAC[]];
    ALL_TAC] THEN
  TRANS_TAC REAL_LE_TRANS
   `norm(a' * (Cx(&2) cpow (d + Cx(&1)) - Cx(&1)) / (d + Cx(&1)))` THEN
  REWRITE_TAC[COMPLEX_NORM_GE_RE_IM] THEN EXPAND_TAC "a'" THEN
  REWRITE_TAC[COMPLEX_NORM_MUL; COMPLEX_NORM_DIV] THEN
  SUBGOAL_THEN
   `norm(Cx Y cpow d) = Y pow 2 /\
    norm(Cx(X / &2) cpow d) = (X / &2) pow 2 /\
    norm(Cx(&2) cpow (d + Cx(&1))) = &8`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[NORM_CPOW_REAL; REAL_CX; RE_CX; REAL_EXP_N; EXP_LOG;
                 REAL_ARITH `&0 < X /\ X <= Y ==> &0 < Y`;
                 REAL_ARITH `&0 < X ==> &0 < X / &2`;
                 REAL_ARITH `&0 < &2`] THEN
    CONV_TAC REAL_RAT_REDUCE_CONV;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `norm(Cx Y cpow d - Cx(X / &2) cpow d) / norm(d:complex)
    <= (&5 / &4 * Y pow 2) / (&2 / &3 * (&1 + abs u)) /\
    norm(Cx(&2) cpow (d + Cx(&1)) - Cx(&1)) / norm(d + Cx(&1))
    <= &9 / (&3 / &4 * (&1 + abs u)) /\
    &0 <= norm(Cx Y cpow d - Cx(X / &2) cpow d) / norm(d:complex) /\
    &0 <= norm(Cx(&2) cpow (d + Cx(&1)) - Cx(&1)) / norm(d + Cx(&1))`
  STRIP_ASSUME_TAC THENL
   [SIMP_TAC[REAL_LE_DIV; NORM_POS_LE] THEN CONJ_TAC THEN
    MATCH_MP_TAC REAL_LE_DIV_BOTH THEN REWRITE_TAC[NORM_POS_LE] THENL
     [MP_TAC(ISPECL [`Cx Y cpow d`; `Cx(X / &2) cpow d`]
       (NORM_ARITH `!p q:complex. norm(p - q) <= norm p + norm q`)) THEN
      ASM_REWRITE_TAC[] THEN
      MP_TAC(SPECL [`2`; `X / &2`; `Y / &2`] REAL_POW_LE2) THEN
      REWRITE_TAC[REAL_ARITH `(Y / &2) pow 2 = Y pow 2 / &4`] THEN
      ASM_REAL_ARITH_TAC;
      MP_TAC(ISPECL [`Cx(&2) cpow (d + Cx(&1))`; `Cx(&1)`]
       (NORM_ARITH `!p q:complex. norm(p - q) <= norm p + norm q`)) THEN
      ASM_REWRITE_TAC[COMPLEX_NORM_CX] THEN ASM_REAL_ARITH_TAC];
    ALL_TAC] THEN
  REWRITE_TAC[GSYM REAL_MUL_ASSOC] THEN
  MP_TAC(ISPECL
   [`norm(Cx Y cpow d - Cx(X / &2) cpow d) / norm(d:complex)`;
    `(&5 / &4 * Y pow 2) / (&2 / &3 * (&1 + abs u))`;
    `norm(Cx(&2) cpow (d + Cx(&1)) - Cx(&1)) / norm(d + Cx(&1))`;
    `&9 / (&3 / &4 * (&1 + abs u))`] REAL_LE_MUL2) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SPEC `norm(a:complex)` o MATCH_MP
   (REWRITE_RULE[IMP_CONJ_ALT] REAL_LE_LMUL)) THEN
  REWRITE_TAC[NORM_POS_LE] THEN
  MATCH_MP_TAC(REAL_ARITH `y <= z ==> x <= y ==> x <= z`) THEN
  SUBGOAL_THEN
   `norm(a:complex) *
    (&5 / &4 * Y pow 2) / (&2 / &3 * (&1 + abs u)) *
    &9 / (&3 / &4 * (&1 + abs u)) =
    &45 / &2 * Y pow 2 * norm a / (&1 + abs u) pow 2`
  SUBST1_TAC THENL
   [MP_TAC(REAL_ARITH `&0 < &1 + abs u`) THEN CONV_TAC REAL_FIELD;
    ALL_TAC] THEN
  REWRITE_TAC[REAL_MUL_ASSOC] THEN MATCH_MP_TAC REAL_LE_RMUL THEN
  CONJ_TAC THENL
   [MP_TAC(SPEC `Y:real` REAL_LE_POW_2) THEN REAL_ARITH_TAC;
    MATCH_MP_TAC REAL_LE_DIV THEN REWRITE_TAC[NORM_POS_LE; REAL_LE_POW_2]]);;

(* ------------------------------------------------------------------------- *)
(* The square of a sum of powers. Let S be a finite set of real numbers, c a *)
(* complex function on it and y > 0. The square of the absolute value of the *)
(* sum of c(g) y^(1/2 + i g) over g in S is the double sum over g and h of   *)
(* Re(c(g) cnj(c(h)) y^(1 + i (g - h))): |z|^2 is the scalar product of z    *)
(* with itself, which is bilinear (NORM_POW_2, DOT_LSUM, DOT_RSUM), the      *)
(* scalar product of z and w is Re(z cnj(w)) (DOT_COMPLEX_MUL_CNJ), and the  *)
(* conjugate of y^(1/2 + i h) is y^(1/2 - i h) (CNJ_CPOW).                   *)
(* ------------------------------------------------------------------------- *)

let CM_SQUARE_EXPAND = prove
 (`!S c y. FINITE S /\ &0 < y
           ==> norm(vsum S (\g. c g * Cx y cpow (Cx(&1 / &2) + ii * Cx g)))
               pow 2 =
               sum S (\g. sum S (\h.
                 Re((c g * cnj(c h)) *
                    Cx y cpow (Cx(&1) + ii * Cx(g - h)))))`,
  REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[NORM_POW_2; DOT_LSUM; DOT_RSUM; DOT_COMPLEX_MUL_CNJ] THEN
  MATCH_MP_TAC SUM_EQ THEN X_GEN_TAC `g:real` THEN DISCH_TAC THEN
  REWRITE_TAC[] THEN
  MATCH_MP_TAC SUM_EQ THEN X_GEN_TAC `h:real` THEN DISCH_TAC THEN
  REWRITE_TAC[] THEN AP_TERM_TAC THEN
  SUBGOAL_THEN `Im(Cx y) = &0 ==> &0 < Re(Cx y)` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[RE_CX]; ALL_TAC] THEN
  ASM_SIMP_TAC[CNJ_MUL; CNJ_CPOW; CNJ_ADD; CNJ_CX; CNJ_II] THEN
  REWRITE_TAC[COMPLEX_RING `(a * p) * b * q:complex = (a * b) * p * q`] THEN
  AP_TERM_TAC THEN REWRITE_TAC[GSYM CPOW_ADD] THEN AP_TERM_TAC THEN
  REWRITE_TAC[CX_SUB; CX_DIV] THEN CONV_TAC COMPLEX_FIELD);;

(* ------------------------------------------------------------------------- *)
(* The integral of the square. For 0 < X <= Y the square of CM_SQUARE_EXPAND *)
(* has over [X,Y] the integral that is the double sum of the integrals of    *)
(* Re(c(g) cnj(c(h)) y^(1 + i (g - h))): on the interval it is the double    *)
(* sum of these functions, which are integrable by CM_POWER_MEAN             *)
(* (HAS_REAL_INTEGRAL_SUM).                                                  *)
(* ------------------------------------------------------------------------- *)

let CM_MEAN_SQUARE_INTEGRAL = prove
 (`!S c X Y.
        FINITE S /\ &0 < X /\ X <= Y
        ==> ((\y. norm(vsum S (\g. c g * Cx y cpow (Cx(&1 / &2) + ii * Cx g)))
                  pow 2)
             has_real_integral
             sum S (\g. sum S (\h.
               real_integral (real_interval[X,Y])
                 (\y. Re((c g * cnj(c h)) *
                         Cx y cpow (Cx(&1) + ii * Cx(g - h)))))))
            (real_interval[X,Y])`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC HAS_REAL_INTEGRAL_EQ THEN
  EXISTS_TAC
   `\y. sum S (\g. sum S (\h.
          Re((c g * cnj(c h)) * Cx y cpow (Cx(&1) + ii * Cx(g - h)))))` THEN
  CONJ_TAC THENL
   [X_GEN_TAC `y:real` THEN REWRITE_TAC[IN_REAL_INTERVAL] THEN STRIP_TAC THEN
    CONV_TAC SYM_CONV THEN MATCH_MP_TAC CM_SQUARE_EXPAND THEN
    ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  MATCH_MP_TAC HAS_REAL_INTEGRAL_SUM THEN ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `g:real` THEN DISCH_TAC THEN
  MATCH_MP_TAC HAS_REAL_INTEGRAL_SUM THEN ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `h:real` THEN DISCH_TAC THEN
  REWRITE_TAC[GSYM HAS_REAL_INTEGRAL_INTEGRAL] THEN
  ASM_SIMP_TAC[CM_POWER_MEAN]);;

(* ------------------------------------------------------------------------- *)
(* So the square is integrable over every interval [X,Y] with X > 0 (for     *)
(* Y < X the interval is empty).                                             *)
(* ------------------------------------------------------------------------- *)

let CM_MEAN_SQUARE_INTEGRABLE = prove
 (`!S c X Y.
        FINITE S /\ &0 < X
        ==> (\y. norm(vsum S (\g. c g * Cx y cpow (Cx(&1 / &2) + ii * Cx g)))
                 pow 2)
            real_integrable_on real_interval[X,Y]`,
  REPEAT STRIP_TAC THEN ASM_CASES_TAC `X <= Y` THENL
   [MP_TAC(SPEC_ALL CM_MEAN_SQUARE_INTEGRAL) THEN ASM_REWRITE_TAC[] THEN
    MATCH_ACCEPT_TAC HAS_REAL_INTEGRAL_INTEGRABLE;
    SUBGOAL_THEN `real_interval[X,Y] = {}` SUBST1_TAC THENL
     [REWRITE_TAC[REAL_INTERVAL_EQ_EMPTY] THEN ASM_REAL_ARITH_TAC;
      REWRITE_TAC[REAL_INTEGRABLE_ON_EMPTY]]]);;

(* ------------------------------------------------------------------------- *)
(* The mean value lemma. Let S be a finite set of real numbers, c a complex  *)
(* function on it and 0 < X <= Y, and let q(y) be the square of the absolute *)
(* value of the sum of c(g) y^(1/2 + i g). For 1 <= v <= 2 the interval      *)
(* [X v / 2, Y v] contains [X,Y] (CM_SCALE_INTERVAL), and q >= 0, so that    *)
(* the integral of q over [X,Y] is at most its integral F(v) over            *)
(* [X v / 2, Y v], for each such v, and so at most the integral of F over    *)
(* [1,2]. Now F(v) is the double sum of the integrals over [X v / 2, Y v] of *)
(* Re(c(g) cnj(c(h)) y^(1 + i (g - h))) (CM_MEAN_SQUARE_INTEGRAL), and the   *)
(* integral over [1,2] of each of these is at most                           *)
(* 24 Y^2 |c(g)| |c(h)| / (1 + |g - h|)^2 in absolute value                  *)
(* (CM_POWER_DOUBLE_MEAN). No theorem on double integrals is used: the inner *)
(* integrals are known in closed form.                                       *)
(* ------------------------------------------------------------------------- *)

let CM_MEAN_SQUARE = prove
 (`!S c X Y.
      FINITE S /\ &0 < X /\ X <= Y
      ==> real_integral (real_interval[X,Y])
            (\y. norm(vsum S (\g. c g * Cx y cpow (Cx(&1 / &2) + ii * Cx g)))
                 pow 2)
          <= &24 * Y pow 2 *
             sum S (\g. sum S (\h. norm(c g) * norm(c h) /
                                   (&1 + abs(g - h)) pow 2))`,
  REPEAT STRIP_TAC THEN
  ABBREV_TAC
   `q = \y. norm(vsum S (\g. c g * Cx y cpow (Cx(&1 / &2) + ii * Cx g)))
            pow 2` THEN
  SUBGOAL_THEN
   `!A B. &0 < A ==> (q:real->real) real_integrable_on real_interval[A,B]`
  ASSUME_TAC THENL
   [EXPAND_TAC "q" THEN ASM_SIMP_TAC[CM_MEAN_SQUARE_INTEGRABLE]; ALL_TAC] THEN
  SUBGOAL_THEN `!y. &0 <= (q:real->real) y` ASSUME_TAC THENL
   [EXPAND_TAC "q" THEN REWRITE_TAC[REAL_LE_POW_2]; ALL_TAC] THEN
  ABBREV_TAC
   `J = \g h. Re((c g * cnj(c h)) *
                 (Cx Y cpow (Cx(&2) + ii * Cx(g - h)) -
                  Cx(X / &2) cpow (Cx(&2) + ii * Cx(g - h))) /
                 (Cx(&2) + ii * Cx(g - h)) *
                 (Cx(&2) cpow (Cx(&3) + ii * Cx(g - h)) - Cx(&1)) /
                 (Cx(&3) + ii * Cx(g - h)))` THEN
  SUBGOAL_THEN
   `((\v. real_integral (real_interval[X * v / &2,Y * v]) q)
     has_real_integral
     sum S (\g. sum S (\h. (J:real->real->real) g h)))
    (real_interval[&1,&2])`
  ASSUME_TAC THENL
   [MATCH_MP_TAC HAS_REAL_INTEGRAL_EQ THEN
    EXISTS_TAC
     `\v. sum S (\g. sum S (\h.
            real_integral (real_interval[X * v / &2,Y * v])
              (\y. Re((c g * cnj(c h)) *
                      Cx y cpow (Cx(&1) + ii * Cx(g - h))))))` THEN
    CONJ_TAC THENL
     [X_GEN_TAC `v:real` THEN REWRITE_TAC[IN_REAL_INTERVAL] THEN
      STRIP_TAC THEN
      CONV_TAC SYM_CONV THEN MATCH_MP_TAC REAL_INTEGRAL_UNIQUE THEN
      EXPAND_TAC "q" THEN MATCH_MP_TAC CM_MEAN_SQUARE_INTEGRAL THEN
      ASM_REWRITE_TAC[] THEN
      MP_TAC(SPECL [`X:real`; `Y:real`; `v:real`] CM_SCALE_INTERVAL) THEN
      ASM_REWRITE_TAC[] THEN SIMP_TAC[];
      MATCH_MP_TAC HAS_REAL_INTEGRAL_SUM THEN ASM_REWRITE_TAC[] THEN
      X_GEN_TAC `g:real` THEN DISCH_TAC THEN
      MATCH_MP_TAC HAS_REAL_INTEGRAL_SUM THEN ASM_REWRITE_TAC[] THEN
      X_GEN_TAC `h:real` THEN DISCH_TAC THEN EXPAND_TAC "J" THEN
      REWRITE_TAC[] THEN ASM_SIMP_TAC[CM_POWER_DOUBLE_MEAN]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `real_integral (real_interval[X,Y]) q * (&2 - &1)
    <= sum S (\g. sum S (\h. (J:real->real->real) g h))`
  MP_TAC THENL
   [MATCH_MP_TAC HAS_REAL_INTEGRAL_LE THEN
    MAP_EVERY EXISTS_TAC
     [`\v:real. real_integral (real_interval[X,Y]) q`;
      `\v. real_integral (real_interval[X * v / &2,Y * v]) q`;
      `real_interval[&1,&2]`] THEN
    ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [MATCH_MP_TAC HAS_REAL_INTEGRAL_CONST THEN REAL_ARITH_TAC;
      X_GEN_TAC `v:real` THEN REWRITE_TAC[IN_REAL_INTERVAL] THEN
      STRIP_TAC THEN MATCH_MP_TAC REAL_INTEGRAL_SUBSET_LE THEN
      MP_TAC(SPECL [`X:real`; `Y:real`; `v:real`] CM_SCALE_INTERVAL) THEN
      ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
      ASM_SIMP_TAC[SUBSET_REAL_INTERVAL] THEN ASM_REAL_ARITH_TAC];
    ALL_TAC] THEN
  REWRITE_TAC[REAL_ARITH `x * (&2 - &1) = x`] THEN
  MATCH_MP_TAC(REAL_ARITH `s <= b ==> i <= s ==> i <= b`) THEN
  REWRITE_TAC[GSYM SUM_LMUL] THEN
  MATCH_MP_TAC SUM_LE THEN ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `g:real` THEN DISCH_TAC THEN
  MATCH_MP_TAC SUM_LE THEN ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `h:real` THEN DISCH_TAC THEN EXPAND_TAC "J" THEN
  REWRITE_TAC[] THEN
  MP_TAC(SPECL
   [`c(g:real) * cnj(c(h:real))`; `g - h:real`; `X:real`; `Y:real`]
   CM_POWER_DOUBLE_MEAN) THEN
  ASM_REWRITE_TAC[COMPLEX_NORM_MUL; COMPLEX_NORM_CNJ] THEN
  DISCH_THEN(MP_TAC o CONJUNCT2) THEN
  REWRITE_TAC[real_div; REAL_MUL_ASSOC] THEN REAL_ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* Partial sums of the series of n^(-s), s > 1. For an injective function h  *)
(* from a finite set into the natural numbers n >= 1 the sum of h(i)^(-s)    *)
(* is at most s / (s - 1): it is a finite partial sum of the series, whose   *)
(* sum is at most s / (s - 1) (REAL_PARTIAL_SUMS_LE_INFSUM_GEN,              *)
(* REAL_INFSUM_ZETA_BOUNDS).                                                 *)
(* ------------------------------------------------------------------------- *)

let CM_ZETA_PARTIAL = prove
 (`!(h:A->num) t s.
        FINITE t /\ &1 < s /\
        (!i j. i IN t /\ j IN t /\ h i = h j ==> i = j) /\
        (!i. i IN t ==> 1 <= h i)
        ==> sum t (\i. inv(&(h i) rpow s)) <= s / (s - &1)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`h:A->num`; `\m. inv(&m rpow s)`; `t:A->bool`]
    SUM_IMAGE) THEN
  ASM_REWRITE_TAC[o_DEF] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  TRANS_TAC REAL_LE_TRANS `real_infsum (from 1) (\m. inv(&m rpow s))` THEN
  ASM_SIMP_TAC[REAL_INFSUM_ZETA_BOUNDS] THEN
  MATCH_MP_TAC REAL_PARTIAL_SUMS_LE_INFSUM_GEN THEN
  ASM_SIMP_TAC[FINITE_IMAGE; REAL_SUMMABLE_ZETA; SUBSET; FORALL_IN_IMAGE;
               IN_FROM] THEN
  REPEAT STRIP_TAC THEN REWRITE_TAC[REAL_LE_INV_EQ] THEN
  MATCH_MP_TAC REAL_LT_IMP_LE THEN MATCH_MP_TAC RPOW_POS_LT THEN
  REWRITE_TAC[REAL_OF_NUM_LT] THEN ASM_ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* Three factors. If u, v, w > 0 and u <= v + w, then                        *)
(*   1 / (u v w) <= u^(-3/2) (v^(-3/2) + w^(-3/2)).                          *)
(* For put a = sqrt u, b = sqrt v, c = sqrt w. Then a <= b + c, and the      *)
(* claim is a b c <= b^3 + c^3 after multiplication by (a b c)^3; and        *)
(* (b + c) b c <= b^3 + c^3, as the difference is (b + c) (b - c)^2.         *)
(* ------------------------------------------------------------------------- *)

let CM_PAIR_KERNEL = prove
 (`!u v w. &0 < u /\ &0 < v /\ &0 < w /\ u <= v + w
           ==> inv(u * v * w)
               <= inv(u rpow (&3 / &2)) *
                  (inv(v rpow (&3 / &2)) + inv(w rpow (&3 / &2)))`,
  SUBGOAL_THEN
   `!a b c. &0 < a /\ &0 < b /\ &0 < c /\ a pow 2 <= b pow 2 + c pow 2
            ==> inv(a pow 2 * b pow 2 * c pow 2)
                <= inv(a pow 3) * (inv(b pow 3) + inv(c pow 3))`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `a * b * c <= b pow 3 + c pow 3` ASSUME_TAC THENL
     [TRANS_TAC REAL_LE_TRANS `(b + c) * b * c` THEN CONJ_TAC THENL
       [MATCH_MP_TAC REAL_LE_RMUL THEN
        ASM_SIMP_TAC[REAL_LE_MUL; REAL_LT_IMP_LE] THEN
        MATCH_MP_TAC REAL_POW_LE2_REV THEN EXISTS_TAC `2` THEN
        REWRITE_TAC[ARITH_EQ] THEN
        MP_TAC(SPECL [`b:real`; `c:real`] REAL_LT_MUL) THEN
        ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC;
        MP_TAC(SPECL [`b + c:real`; `(b - c) pow 2`] REAL_LE_MUL) THEN
        REWRITE_TAC[REAL_LE_POW_2] THEN ASM_REAL_ARITH_TAC];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `inv(a pow 2 * b pow 2 * c pow 2) =
      (a * b * c) / (a pow 3 * b pow 3 * c pow 3) /\
      inv(a pow 3) * (inv(b pow 3) + inv(c pow 3)) =
      (b pow 3 + c pow 3) / (a pow 3 * b pow 3 * c pow 3)`
    (CONJUNCTS_THEN SUBST1_TAC) THENL
     [MAP_EVERY UNDISCH_TAC [`&0 < a`; `&0 < b`; `&0 < c`] THEN
      CONV_TAC REAL_FIELD;
      SUBGOAL_THEN `&0 < a pow 3 * b pow 3 * c pow 3` ASSUME_TAC THENL
       [REPEAT(MATCH_MP_TAC REAL_LT_MUL THEN CONJ_TAC) THEN
        ASM_SIMP_TAC[REAL_POW_LT];
        ASM_SIMP_TAC[REAL_LE_DIV2_EQ]]];
    ALL_TAC] THEN
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `!x. &0 < x ==> x rpow (&3 / &2) = sqrt x pow 3`
   (fun th -> ASM_SIMP_TAC[th])
  THENL
   [REPEAT STRIP_TAC THEN
    REWRITE_TAC[REAL_ARITH `&3 / &2 = &1 + &1 / &2`] THEN
    ASM_SIMP_TAC[RPOW_ADD; RPOW_POW; RPOW_SQRT; REAL_LT_IMP_LE; REAL_POW_1;
                 REAL_ARITH `s pow 3 = s pow 2 * s`; SQRT_POW_2];
    ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`sqrt u`; `sqrt v`; `sqrt w`]) THEN
  ASM_SIMP_TAC[SQRT_POS_LT; SQRT_POW_2; REAL_LT_IMP_LE]);;

(* ------------------------------------------------------------------------- *)
(* The sum of (1 + |n - j|)^(-3/2) over the natural numbers j = 1, ..., N is *)
(* at most 6, for all n and N: for j <= n the number 1 + |n - j| is          *)
(* n - j + 1, for j > n it is j - n + 1, and on each of the two ranges the   *)
(* map is injective, so that CM_ZETA_PARTIAL gives 3 for each.               *)
(* ------------------------------------------------------------------------- *)

let CM_PAIR_SHIFT = prove
 (`!n N. sum(1..N) (\j. inv((&1 + abs(&n - &j)) rpow (&3 / &2))) <= &6`,
  REPEAT GEN_TAC THEN
  SUBGOAL_THEN
   `!j. inv((&1 + abs(&n - &j)) rpow (&3 / &2)) =
        if j <= n then inv(&(n - j + 1) rpow (&3 / &2))
        else inv(&(j - n + 1) rpow (&3 / &2))`
   (fun th -> REWRITE_TAC[th])
  THENL
   [GEN_TAC THEN COND_CASES_TAC THEN AP_TERM_TAC THEN AP_THM_TAC THEN
    AP_TERM_TAC THEN REWRITE_TAC[GSYM REAL_OF_NUM_ADD] THENL
     [ALL_TAC;
      FIRST_X_ASSUM(ASSUME_TAC o MATCH_MP
       (ARITH_RULE `~(j:num <= n) ==> n <= j`))] THEN
    FIRST_ASSUM(SUBST1_TAC o SYM o MATCH_MP REAL_OF_NUM_SUB) THEN
    FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [GSYM REAL_OF_NUM_LE]) THEN
    REAL_ARITH_TAC;
    ALL_TAC] THEN
  SIMP_TAC[SUM_CASES; FINITE_NUMSEG] THEN
  MATCH_MP_TAC(REAL_ARITH `a <= &3 /\ b <= &3 ==> a + b <= &6`) THEN
  CONJ_TAC THENL
   [MP_TAC(ISPECL [`\j:num. n - j + 1`; `{j | j IN 1..N /\ j <= n}`;
                   `&3 / &2`] CM_ZETA_PARTIAL);
    MP_TAC(ISPECL [`\j:num. j - n + 1`; `{j | j IN 1..N /\ ~(j <= n)}`;
                   `&3 / &2`] CM_ZETA_PARTIAL)] THEN
  REWRITE_TAC[MATCH_MP FINITE_RESTRICT (SPEC_ALL FINITE_NUMSEG)] THEN
  REWRITE_TAC[IN_ELIM_THM; IN_NUMSEG] THEN
  CONV_TAC REAL_RAT_REDUCE_CONV THEN DISCH_THEN MATCH_MP_TAC THEN
  ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* The double series. Let a(n)^2 <= A n^(1/4) for n >= 1. Then the sum over  *)
(* n, j = 1, ..., N of a(n) a(j) / (n j (1 + |n - j|)) is at most 45 A, for  *)
(* every N. For a(n) a(j) <= (a(n)^2 + a(j)^2) / 2, and the two halves give  *)
(* the same sum, by the symmetry of the other factor. By                     *)
(* CM_PAIR_KERNEL for u = n, v = j, w = 1 + |n - j|,                         *)
(*   a(n)^2 / (n j (1 + |n - j|))                                            *)
(*     <= A n^(-5/4) (j^(-3/2) + (1 + |n - j|)^(-3/2));                      *)
(* the sum over j is at most 9 A n^(-5/4) (CM_ZETA_PARTIAL, CM_PAIR_SHIFT),  *)
(* and the sum of n^(-5/4) is at most 5.                                     *)
(* ------------------------------------------------------------------------- *)

let CM_PAIR_SERIES = prove
 (`!a A N.
        (!n. 1 <= n ==> a n pow 2 <= A * &n rpow (&1 / &4))
        ==> sum(1..N) (\n. sum(1..N) (\j.
              a n * a j / (&n * &j * (&1 + abs(&n - &j)))))
            <= &45 * A`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `&0 <= A` ASSUME_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o SPEC `1`) THEN
    REWRITE_TAC[LE_REFL; RPOW_ONE; REAL_MUL_RID] THEN
    MP_TAC(SPEC `(a:num->real) 1` REAL_LE_POW_2) THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!n j. 1 <= n /\ 1 <= j
          ==> &0 < &n /\ &0 < &j /\ &0 < &1 + abs(&n - &j) /\
              &n <= &j + &1 + abs(&n - &j) /\
              &0 <= inv(&n * &j * (&1 + abs(&n - &j)))`
  ASSUME_TAC THENL
   [REPEAT GEN_TAC THEN REWRITE_TAC[GSYM REAL_OF_NUM_LE] THEN STRIP_TAC THEN
    REWRITE_TAC[REAL_LE_INV_EQ] THEN
    REPEAT CONJ_TAC THEN TRY ASM_REAL_ARITH_TAC THEN
    REPEAT(MATCH_MP_TAC REAL_LE_MUL THEN CONJ_TAC) THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  TRANS_TAC REAL_LE_TRANS
   `sum(1..N) (\n. sum(1..N) (\j.
        a n pow 2 / (&n * &j * (&1 + abs(&n - &j)))))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC(REAL_ARITH
     `!s'. &2 * x <= s + s' /\ s' = s ==> x <= s`) THEN
    EXISTS_TAC
     `sum(1..N) (\n. sum(1..N) (\j.
          a j pow 2 / (&n * &j * (&1 + abs(&n - &j)))))` THEN
    CONJ_TAC THENL
     [REWRITE_TAC[GSYM SUM_ADD_NUMSEG; GSYM SUM_LMUL] THEN
      MATCH_MP_TAC SUM_LE_NUMSEG THEN X_GEN_TAC `n:num` THEN STRIP_TAC THEN
      REWRITE_TAC[] THEN
      MATCH_MP_TAC SUM_LE_NUMSEG THEN X_GEN_TAC `j:num` THEN STRIP_TAC THEN
      REWRITE_TAC[real_div] THEN
      MATCH_MP_TAC(REAL_ARITH
       `&0 <= k * (x - y) pow 2
        ==> &2 * x * y * k <= x pow 2 * k + y pow 2 * k`) THEN
      MATCH_MP_TAC REAL_LE_MUL THEN ASM_SIMP_TAC[REAL_LE_POW_2];
      GEN_REWRITE_TAC LAND_CONV [SUM_SWAP_NUMSEG] THEN
      MATCH_MP_TAC SUM_EQ_NUMSEG THEN X_GEN_TAC `n:num` THEN STRIP_TAC THEN
      REWRITE_TAC[] THEN
      MATCH_MP_TAC SUM_EQ_NUMSEG THEN X_GEN_TAC `j:num` THEN STRIP_TAC THEN
      REWRITE_TAC[] THEN
      SUBST1_TAC(SPECL [`&j`; `&n`] REAL_ABS_SUB) THEN
      REWRITE_TAC[REAL_MUL_AC]];
    ALL_TAC] THEN
  TRANS_TAC REAL_LE_TRANS
   `sum(1..N) (\n. (&9 * A) * inv(&n rpow (&5 / &4)))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC SUM_LE_NUMSEG THEN X_GEN_TAC `n:num` THEN STRIP_TAC THEN
    REWRITE_TAC[] THEN
    SUBGOAL_THEN
     `&0 <= inv(&n rpow (&5 / &4)) /\
      A * inv(&n rpow (&5 / &4)) =
      (A * &n rpow (&1 / &4)) * inv(&n rpow (&3 / &2))`
    STRIP_ASSUME_TAC THENL
     [SUBGOAL_THEN
       `&0 < &n rpow (&1 / &4) /\ &0 < &n rpow (&5 / &4) /\
        &n rpow (&3 / &2) = &n rpow (&1 / &4) * &n rpow (&5 / &4)`
      MP_TAC THENL
       [ASM_SIMP_TAC[GSYM RPOW_ADD; RPOW_POS_LT; REAL_OF_NUM_LT; LE_1] THEN
        AP_TERM_TAC THEN CONV_TAC REAL_RAT_REDUCE_CONV;
        STRIP_TAC THEN ASM_SIMP_TAC[REAL_LE_INV_EQ; REAL_LT_IMP_LE] THEN
        REWRITE_TAC[REAL_INV_MUL] THEN
        MATCH_MP_TAC(REAL_FIELD
         `&0 < p ==> a * i = (a * p) * inv p * i`) THEN
        ASM_REWRITE_TAC[]];
      ALL_TAC] THEN
    TRANS_TAC REAL_LE_TRANS
     `sum(1..N) (\j. (A * inv(&n rpow (&5 / &4))) *
                     (inv(&j rpow (&3 / &2)) +
                      inv((&1 + abs(&n - &j)) rpow (&3 / &2))))` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC SUM_LE_NUMSEG THEN X_GEN_TAC `j:num` THEN STRIP_TAC THEN
      ASM_REWRITE_TAC[] THEN
      FIRST_X_ASSUM(MP_TAC o SPECL [`n:num`; `j:num`]) THEN
      ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
      GEN_REWRITE_TAC LAND_CONV [real_div] THEN
      GEN_REWRITE_TAC RAND_CONV [GSYM REAL_MUL_ASSOC] THEN
      MATCH_MP_TAC REAL_LE_MUL2 THEN
      ASM_SIMP_TAC[REAL_LE_POW_2; CM_PAIR_KERNEL];
      REWRITE_TAC[SUM_LMUL; SUM_ADD_NUMSEG] THEN
      MP_TAC(ISPECL [`\j:num. j`; `1..N`; `&3 / &2`] CM_ZETA_PARTIAL) THEN
      MP_TAC(SPECL [`n:num`; `N:num`] CM_PAIR_SHIFT) THEN
      SIMP_TAC[FINITE_NUMSEG; IN_NUMSEG] THEN
      CONV_TAC REAL_RAT_REDUCE_CONV THEN REPEAT DISCH_TAC THEN
      REWRITE_TAC[REAL_ARITH `(&9 * A) * i = (A * i) * &9`] THEN
      MATCH_MP_TAC REAL_LE_LMUL THEN ASM_SIMP_TAC[REAL_LE_MUL] THEN
      MATCH_MP_TAC(REAL_ARITH
       `x <= &3 /\ y <= &6 ==> x + y <= &9`) THEN
      ASM_REWRITE_TAC[]];
    REWRITE_TAC[SUM_LMUL] THEN
    MP_TAC(ISPECL [`\j:num. j`; `1..N`; `&5 / &4`] CM_ZETA_PARTIAL) THEN
    SIMP_TAC[FINITE_NUMSEG; IN_NUMSEG] THEN
    CONV_TAC REAL_RAT_REDUCE_CONV THEN DISCH_TAC THEN
    REWRITE_TAC[REAL_ARITH `&45 * A = (&9 * A) * &5`] THEN
    MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REWRITE_TAC[] THEN
    ASM_REAL_ARITH_TAC]);;

(* ------------------------------------------------------------------------- *)
(* The logarithms of the count. For K >= 1 and n >= 1 the number             *)
(* log K + (m + 1) log(n + 2) is at least 0 and at most                      *)
(* (log K + 11 (m + 1)) n^(1/8): n + 2 <= 3 n, log 3 < 3, and                *)
(* log n <= 8 n^(1/8) (LOG_POW_LE_RPOW of Extras/log_power_bound.ml with     *)
(* k = 1 and e = 1/8), where n^(1/8) >= 1. The statement is the square of    *)
(* this.                                                                     *)
(* ------------------------------------------------------------------------- *)

let CM_RING_LOG = prove
 (`!m K n. &1 <= K /\ 1 <= n
           ==> &0 <= log K + (&m + &1) * log(&n + &2) /\
               (log K + (&m + &1) * log(&n + &2)) pow 2
               <= (log K + &11 * (&m + &1)) pow 2 * &n rpow (&1 / &4)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[GSYM REAL_OF_NUM_LE] THEN
  MP_TAC(SPEC `m:num` REAL_POS) THEN
  SPEC_TAC(`&n`,`x:real`) THEN SPEC_TAC(`&m`,`y:real`) THEN
  REPEAT GEN_TAC THEN DISCH_TAC THEN STRIP_TAC THEN
  ABBREV_TAC `r = x rpow (&1 / &8)` THEN
  SUBGOAL_THEN
   `&1 <= r /\ x rpow (&1 / &4) = r pow 2 /\ log x <= &8 * r`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THENL
     [EXPAND_TAC "r" THEN
      MP_TAC(SPECL [`&1`; `x:real`; `&1 / &8`] RPOW_LE2) THEN
      REWRITE_TAC[RPOW_ONE] THEN DISCH_THEN MATCH_MP_TAC THEN
      ASM_REAL_ARITH_TAC;
      EXPAND_TAC "r" THEN REWRITE_TAC[REAL_POW_2] THEN
      ASM_SIMP_TAC[GSYM RPOW_ADD; REAL_ARITH `&1 <= x ==> &0 < x`] THEN
      AP_TERM_TAC THEN CONV_TAC REAL_RAT_REDUCE_CONV;
      MP_TAC(SPECL [`1`; `&1 / &8`; `x:real`] LOG_POW_LE_RPOW) THEN
      ASM_REWRITE_TAC[REAL_POW_1] THEN CONV_TAC REAL_RAT_REDUCE_CONV THEN
      REWRITE_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `&0 <= log K /\ &0 <= log(x + &2) /\ log(x + &2) <= &11 * r`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC LOG_POS THEN ASM_REWRITE_TAC[];
      MATCH_MP_TAC LOG_POS THEN ASM_REAL_ARITH_TAC;
      TRANS_TAC REAL_LE_TRANS `log(&3 * x)` THEN CONJ_TAC THENL
       [MATCH_MP_TAC LOG_MONO_LE_IMP THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
      ASM_SIMP_TAC[LOG_MUL; REAL_ARITH `&0 < &3`;
                   REAL_ARITH `&1 <= x ==> &0 < x`] THEN
      MP_TAC(SPEC `&3` LOG_LT_X) THEN ASM_REAL_ARITH_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 <= y + &1` ASSUME_TAC THENL
   [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  CONJ_TAC THENL
   [ASM_SIMP_TAC[REAL_LE_ADD; REAL_LE_MUL]; ALL_TAC] THEN
  ASM_REWRITE_TAC[GSYM REAL_POW_MUL] THEN MATCH_MP_TAC REAL_POW_LE2 THEN
  ASM_SIMP_TAC[REAL_LE_ADD; REAL_LE_MUL] THEN
  MP_TAC(SPECL [`log K`; `&1`; `r:real`] REAL_LE_LMUL) THEN
  MP_TAC(SPECL [`y + &1`; `log(x + &2)`; `&11 * r`] REAL_LE_LMUL) THEN
  ASM_REWRITE_TAC[] THEN REAL_ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* Two rings. If k <= |s| < k + 1 and l <= |t| < l + 1 for natural numbers   *)
(* k and l, then 1 + |k - l| <= 2 (1 + |s - t|).                             *)
(* ------------------------------------------------------------------------- *)

let CM_RING_DISTANCE = prove
 (`!k l s t. &k <= abs s /\ abs s < &k + &1 /\
             &l <= abs t /\ abs t < &l + &1
             ==> inv(&1 + abs(s - t)) <= &2 * inv(&1 + abs(&k - &l))`,
  REPEAT STRIP_TAC THEN
  TRANS_TAC REAL_LE_TRANS `inv((&1 + abs(&k - &l)) / &2)` THEN CONJ_TAC THENL
   [MATCH_MP_TAC REAL_LE_INV2 THEN ASM_REAL_ARITH_TAC;
    REWRITE_TAC[REAL_INV_DIV; real_div; REAL_LE_REFL]]);;

(* ------------------------------------------------------------------------- *)
(* Adding up the rings. Let w >= 0 be a weight on the complex numbers, let   *)
(* the sum of w(z) over the zeros z of f with Re z > 0 in the ring           *)
(* k <= |Im z| < k + 1 be at most a(k + 1), and let a function p be at most  *)
(* b(k + 1) >= 0 on the ring k, for every k with M <= k < N. Then the sum of *)
(* w(z) p(z) over the zeros with M <= |Im z| < N is at most the sum of       *)
(* a(n) b(n) over n = M + 1, ..., N (VK_LD_RING_SUM of                       *)
(* Extras/von_koch_contour.ml).                                              *)
(* ------------------------------------------------------------------------- *)

let CM_RING_WEIGHT = prove
 (`!f (w:complex->real) a b (p:complex->real) M N.
        (!z. &0 <= w z) /\
        (!k. M <= k /\ k < N
             ==> FINITE {z | f z = Cx(&0) /\ &0 < Re z /\
                             &k <= abs(Im z) /\ abs(Im z) < &k + &1} /\
                 sum {z | f z = Cx(&0) /\ &0 < Re z /\
                          &k <= abs(Im z) /\ abs(Im z) < &k + &1} w
                 <= a(k + 1) /\
                 &0 <= b(k + 1) /\
                 (!z. &k <= abs(Im z) /\ abs(Im z) < &k + &1
                      ==> p z <= b(k + 1)))
        ==> sum {z | f z = Cx(&0) /\ &0 < Re z /\
                     &M <= abs(Im z) /\ abs(Im z) < &N}
                (\z. w z * p z)
            <= sum(M + 1..N) (\n. a n * b n)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`f:complex->complex`; `\z:complex. (w:complex->real) z * p z`;
    `\n:num. (a:num->real) n * b n`; `M:num`; `N:num`] VK_LD_RING_SUM) THEN
  REWRITE_TAC[] THEN ANTS_TAC THENL [ALL_TAC; SIMP_TAC[]] THEN
  X_GEN_TAC `k:num` THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `k:num`) THEN ASM_REWRITE_TAC[] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  TRANS_TAC REAL_LE_TRANS
   `sum {z | f z = Cx(&0) /\ &0 < Re z /\
             &k <= abs(Im z) /\ abs(Im z) < &k + &1}
        (\z. (w:complex->real) z * b(k + 1))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC SUM_LE THEN ASM_REWRITE_TAC[IN_ELIM_THM] THEN
    REPEAT STRIP_TAC THEN MATCH_MP_TAC REAL_LE_LMUL THEN
    ASM_SIMP_TAC[];
    REWRITE_TAC[SUM_RMUL] THEN MATCH_MP_TAC REAL_LE_RMUL THEN
    ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* The pairs of the rings. Let w >= 0 be a weight on the complex numbers and *)
(* let the sum of w(z) over the zeros z of f with Re z > 0 in the ring       *)
(* k <= |Im z| < k + 1 be at most a(k + 1), for every k with M <= k < N,     *)
(* where a(n) >= 0 for all n. Then, for every natural number e, the sum over *)
(* the pairs z, v of the zeros with M <= |Im z|, |Im v| < N of               *)
(*   w(z) w(v) / (1 + |Im z - Im v|)^e                                       *)
(* is at most the sum over n, j = M + 1, ..., N of                           *)
(*   a(n) a(j) 2^e / (1 + |n - j|)^e.                                        *)
(* For z in the ring k and v in the ring l the number                        *)
(* 1 / (1 + |Im z - Im v|) is at most 2 / (1 + |k - l|) (CM_RING_DISTANCE),  *)
(* and the rings add up by CM_RING_WEIGHT, first over v and then over z.     *)
(* ------------------------------------------------------------------------- *)

let CM_RING_PAIRS = prove
 (`!f (w:complex->real) a e M N.
        (!z. &0 <= w z) /\ (!n. &0 <= a n) /\
        (!k. M <= k /\ k < N
             ==> FINITE {z | f z = Cx(&0) /\ &0 < Re z /\
                             &k <= abs(Im z) /\ abs(Im z) < &k + &1} /\
                 sum {z | f z = Cx(&0) /\ &0 < Re z /\
                          &k <= abs(Im z) /\ abs(Im z) < &k + &1} w
                 <= a(k + 1))
        ==> sum {z | f z = Cx(&0) /\ &0 < Re z /\
                     &M <= abs(Im z) /\ abs(Im z) < &N}
                (\z. sum {v | f v = Cx(&0) /\ &0 < Re v /\
                              &M <= abs(Im v) /\ abs(Im v) < &N}
                         (\v. w z * w v *
                              inv(&1 + abs(Im z - Im v)) pow e))
            <= sum(M + 1..N)
                (\n. a n * sum(M + 1..N)
                       (\j. a j * &2 pow e *
                            inv(&1 + abs(&n - &j)) pow e))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `!x. &0 <= &2 pow e * inv(&1 + abs x) pow e` ASSUME_TAC THENL
   [GEN_TAC THEN MATCH_MP_TAC REAL_LE_MUL THEN CONJ_TAC THEN
    MATCH_MP_TAC REAL_POW_LE THEN REWRITE_TAC[REAL_LE_INV_EQ] THEN
    REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!k z. &k <= abs(Im z) /\ abs(Im z) < &k + &1
          ==> sum {v | f v = Cx(&0) /\ &0 < Re v /\
                       &M <= abs(Im v) /\ abs(Im v) < &N}
                  (\v. (w:complex->real) v *
                       inv(&1 + abs(Im z - Im v)) pow e)
              <= sum(M + 1..N)
                  (\j. a j * &2 pow e *
                       inv(&1 + abs(&(k + 1) - &j)) pow e)`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC CM_RING_WEIGHT THEN
    ASM_REWRITE_TAC[] THEN X_GEN_TAC `l:num` THEN STRIP_TAC THEN
    ASM_SIMP_TAC[] THEN
    REWRITE_TAC[GSYM REAL_OF_NUM_ADD;
                REAL_ARITH `(k + &1) - (l + &1) = k - l`] THEN
    X_GEN_TAC `v:complex` THEN STRIP_TAC THEN
    REWRITE_TAC[GSYM REAL_POW_MUL] THEN MATCH_MP_TAC REAL_POW_LE2 THEN
    REWRITE_TAC[REAL_LE_INV_EQ] THEN CONJ_TAC THENL
     [REAL_ARITH_TAC;
      MATCH_MP_TAC CM_RING_DISTANCE THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  REWRITE_TAC[SUM_LMUL] THEN MATCH_MP_TAC CM_RING_WEIGHT THEN
  ASM_REWRITE_TAC[] THEN X_GEN_TAC `k:num` THEN STRIP_TAC THEN
  ASM_SIMP_TAC[] THEN MATCH_MP_TAC SUM_POS_LE_NUMSEG THEN
  REPEAT STRIP_TAC THEN REWRITE_TAC[] THEN MATCH_MP_TAC REAL_LE_MUL THEN
  ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The pairs of the zeros of an admissible function f (vk_admissible of      *)
(* Extras/von_koch_zeta.ml) whose zeros in the half-plane Re s > 0 lie on    *)
(* the line Re s = 1/2: the sum over the pairs z, w of such zeros with       *)
(* |Im z|, |Im w| < N of m(z) m(w) / (|z| |w| (1 + |Im z - Im w|)), with the *)
(* orders m = vk_order f, is at most C (log K + m + 1)^2, whatever N is.     *)
(* For the zeros z with k <= |Im z| < k + 1 the sum of m(z) / |z| is at most *)
(* a(k + 1) / (k + 1), a(n) = C0 (log K + (m + 1) log(n + 2))                *)
(* (VK_LD_ZERO_RING of Extras/von_koch_contour.ml). So the rings add up      *)
(* (CM_RING_PAIRS with the weight m(z) / |z|, e = 1 and M = 0) to twice the  *)
(* double sum of CM_PAIR_SERIES, and                                         *)
(* a(n)^2 <= C0^2 (log K + 11 (m + 1))^2 n^(1/4) by CM_RING_LOG.             *)
(* ------------------------------------------------------------------------- *)

let CM_ZERO_PAIRS_ADMISSIBLE = prove
 (`?C. !m K f.
        vk_admissible m K f /\
        (!s. f s = Cx(&0) /\ &0 < Re s ==> Re s = &1 / &2)
        ==> !N. sum {z | f z = Cx(&0) /\ &0 < Re z /\ abs(Im z) < &N}
                    (\z. sum {w | f w = Cx(&0) /\ &0 < Re w /\
                                  abs(Im w) < &N}
                             (\w. &(vk_order f z) * &(vk_order f w) /
                                  (norm z * norm w *
                                   (&1 + abs(Im z - Im w)))))
                <= C * (log K + &m + &1) pow 2`,
  X_CHOOSE_THEN `C:real` STRIP_ASSUME_TAC VK_LD_ZERO_RING THEN
  EXISTS_TAC `&10890 * C pow 2` THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN X_GEN_TAC `N:num` THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o CONJUNCT2 o
    GEN_REWRITE_RULE I [vk_admissible]) THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`m:num`; `K:real`; `f:complex->complex`]) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  ABBREV_TAC `a = \n:num. C * (log K + (&m + &1) * log(&n + &2))` THEN
  SUBGOAL_THEN
   `!k. FINITE {z | f z = Cx(&0) /\ &0 < Re z /\
                    &k <= abs(Im z) /\ abs(Im z) < &k + &1} /\
        sum {z | f z = Cx(&0) /\ &0 < Re z /\
                 &k <= abs(Im z) /\ abs(Im z) < &k + &1}
            (\z. &(vk_order f z) / norm z)
        <= a(k + 1) / &(k + 1)`
  ASSUME_TAC THENL
   [X_GEN_TAC `k:num` THEN FIRST_X_ASSUM(MP_TAC o SPEC `k:num`) THEN
    EXPAND_TAC "a" THEN
    REWRITE_TAC[GSYM REAL_OF_NUM_ADD;
                REAL_ARITH `(k + &1) + &2 = k + &3`] THEN
    SIMP_TAC[real_div; GSYM REAL_MUL_ASSOC];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!n. 1 <= n
        ==> &0 <= a n /\
            a n pow 2 <= (C pow 2 * (log K + &11 * (&m + &1)) pow 2) *
                         &n rpow (&1 / &4)`
  ASSUME_TAC THENL
   [X_GEN_TAC `n:num` THEN DISCH_TAC THEN EXPAND_TAC "a" THEN
    REWRITE_TAC[] THEN
    MP_TAC(SPECL [`m:num`; `K:real`; `n:num`] CM_RING_LOG) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN CONJ_TAC THENL
     [MATCH_MP_TAC REAL_LE_MUL THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    REWRITE_TAC[REAL_POW_MUL; GSYM REAL_MUL_ASSOC] THEN
    MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REWRITE_TAC[REAL_LE_POW_2];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!z w. &(vk_order f z) * &(vk_order f w) /
          (norm z * norm w * (&1 + abs(Im z - Im w))) =
          &(vk_order f z) / norm z *
          &(vk_order f w) / norm w * inv(&1 + abs(Im z - Im w))`
   (fun th -> REWRITE_TAC[th])
  THENL [REWRITE_TAC[real_div; REAL_INV_MUL; REAL_MUL_AC]; ALL_TAC] THEN
  MP_TAC(ISPECL
   [`f:complex->complex`; `\z:complex. &(vk_order f z) / norm z`;
    `\n:num. (a:num->real) n / &n`; `1`; `0`; `N:num`] CM_RING_PAIRS) THEN
  ASM_REWRITE_TAC[LE_0; REAL_ABS_POS; ADD_CLAUSES; REAL_POW_1] THEN
  ANTS_TAC THENL
   [SIMP_TAC[REAL_LE_DIV; REAL_POS; NORM_POS_LE] THEN
    X_GEN_TAC `n:num` THEN ASM_CASES_TAC `n = 0` THENL
     [ASM_REWRITE_TAC[real_div; REAL_INV_0; REAL_MUL_RZERO; REAL_LE_REFL];
      ASM_SIMP_TAC[REAL_LE_DIV; REAL_POS; LE_1]];
    ALL_TAC] THEN
  MATCH_MP_TAC(REAL_ARITH `b <= c ==> a <= b ==> a <= c`) THEN
  SUBGOAL_THEN
   `sum(1..N)
     (\n. a n / &n *
          sum(1..N) (\j. a j / &j * &2 * inv(&1 + abs(&n - &j)))) =
    &2 * sum(1..N) (\n. sum(1..N) (\j.
           a n * a j / (&n * &j * (&1 + abs(&n - &j)))))`
  SUBST1_TAC THENL
   [REWRITE_TAC[GSYM SUM_LMUL] THEN
    MATCH_MP_TAC SUM_EQ_NUMSEG THEN X_GEN_TAC `n:num` THEN STRIP_TAC THEN
    REWRITE_TAC[] THEN
    MATCH_MP_TAC SUM_EQ_NUMSEG THEN X_GEN_TAC `j:num` THEN STRIP_TAC THEN
    REWRITE_TAC[real_div; REAL_INV_MUL; REAL_MUL_AC];
    ALL_TAC] THEN
  MP_TAC(SPECL
   [`a:num->real`; `C pow 2 * (log K + &11 * (&m + &1)) pow 2`; `N:num`]
   CM_PAIR_SERIES) THEN
  ASM_SIMP_TAC[] THEN
  SUBGOAL_THEN
   `C pow 2 * (log K + &11 * (&m + &1)) pow 2
    <= C pow 2 * (&11 * (log K + &m + &1)) pow 2`
  MP_TAC THENL
   [MATCH_MP_TAC REAL_LE_LMUL THEN REWRITE_TAC[REAL_LE_POW_2] THEN
    MATCH_MP_TAC REAL_POW_LE2 THEN
    MP_TAC(SPEC `K:real` LOG_POS) THEN MP_TAC(SPEC `m:num` REAL_POS) THEN
    ASM_REWRITE_TAC[] THEN REAL_ARITH_TAC;
    REWRITE_TAC[REAL_POW_MUL] THEN CONV_TAC REAL_RAT_REDUCE_CONV THEN
    REAL_ARITH_TAC]);;

(* ------------------------------------------------------------------------- *)
(* A double sum over a set s, of a function of the images of the two         *)
(* arguments under an injective map p from s into a finite set t, is at most *)
(* the double sum over t, if the function has no negative value on t         *)
(* (SUM_IMAGE, SUM_SUBSET_SIMPLE).                                           *)
(* ------------------------------------------------------------------------- *)

let CM_PAIR_SUM_IMAGE = prove
 (`!(p:A->B) (f:B->B->real) s t.
        FINITE t /\ (!x. x IN s ==> p x IN t) /\
        (!x y. x IN s /\ y IN s /\ p x = p y ==> x = y) /\
        (!z w. z IN t /\ w IN t ==> &0 <= f z w)
        ==> sum s (\x. sum s (\y. f (p x) (p y)))
            <= sum t (\z. sum t (\w. f z w))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `IMAGE (p:A->B) s SUBSET t` ASSUME_TAC THENL
   [ASM SET_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `FINITE(IMAGE (p:A->B) s)` ASSUME_TAC THENL
   [ASM_MESON_TAC[FINITE_SUBSET]; ALL_TAC] THEN
  MP_TAC(GEN `z:B` (ISPECL
   [`p:A->B`; `\w:B. (f:B->B->real) z w`; `s:A->bool`] SUM_IMAGE)) THEN
  ASM_REWRITE_TAC[o_DEF] THEN DISCH_THEN(fun th -> REWRITE_TAC[GSYM th]) THEN
  MP_TAC(ISPECL
   [`p:A->B`; `\z:B. sum (IMAGE (p:A->B) s) (\w. f z w)`; `s:A->bool`]
   SUM_IMAGE) THEN
  ASM_REWRITE_TAC[o_DEF] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  TRANS_TAC REAL_LE_TRANS
   `sum (IMAGE (p:A->B) s) (\z. sum t (\w. (f:B->B->real) z w))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC SUM_LE THEN ASM_REWRITE_TAC[] THEN X_GEN_TAC `z:B` THEN
    DISCH_TAC THEN REWRITE_TAC[] THEN MATCH_MP_TAC SUM_SUBSET_SIMPLE THEN
    ASM_REWRITE_TAC[IN_DIFF] THEN REPEAT STRIP_TAC THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM SET_TAC[];
    MATCH_MP_TAC SUM_SUBSET_SIMPLE THEN ASM_REWRITE_TAC[IN_DIFF] THEN
    REPEAT STRIP_TAC THEN REWRITE_TAC[] THEN MATCH_MP_TAC SUM_POS_LE THEN
    ASM_SIMP_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* The points 1/2 + i g of the critical line, g real. None of them is the    *)
(* point 1. So zeta vanishes at 1/2 + i g exactly if Z(s) = (s - 1) zeta(s)  *)
(* does (RH_PRIMES_ZETA_XI_ZERO), and the least k such that the k-th         *)
(* derivative of zeta at the point is not 0 is the order of Z there          *)
(* (RVM_ORDER_DERIVATIVE of Extras/zero_counting.ml).                        *)
(* ------------------------------------------------------------------------- *)

let CM_LINE_POINT = prove
 (`!g. ~(Cx(&1 / &2) + ii * Cx g = Cx(&1))`,
  GEN_TAC THEN DISCH_THEN(MP_TAC o AP_TERM `Re`) THEN
  REWRITE_TAC[RE_ADD; RE_CX; RE_MUL_II; IM_CX] THEN REAL_ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* From the zeros to the ordinates. For every condition P on the height, the *)
(* zeros z of Z in the half-plane Re s > 0 with P(Im z) are the points       *)
(* 1/2 + i g for the ordinates g with P(g): such a zero has the real part    *)
(* 1/2 (VK_XI_ZERO_HALF, the Riemann hypothesis), and at the points of the   *)
(* line Z and zeta vanish together.                                          *)
(* ------------------------------------------------------------------------- *)

let CM_ZEROS_ORDINATES = prove
 (`!P. {z | rh_zeta_continuation z = Cx(&0) /\ &0 < Re z /\ P(Im z)} =
       IMAGE (\g. Cx(&1 / &2) + ii * Cx g)
             {g | P g /\ riemann_zeta(Cx(&1 / &2) + ii * Cx g) = Cx(&0)}`,
  GEN_TAC THEN REWRITE_TAC[EXTENSION; IN_IMAGE; IN_ELIM_THM] THEN
  X_GEN_TAC `z:complex` THEN EQ_TAC THENL
   [STRIP_TAC THEN EXISTS_TAC `Im z` THEN
    SUBGOAL_THEN `Cx(&1 / &2) + ii * Cx(Im z) = z` ASSUME_TAC THENL
     [MP_TAC(SPEC `z:complex` VK_XI_ZERO_HALF) THEN ASM_REWRITE_TAC[] THEN
      SIMP_TAC[COMPLEX_EQ; RE_ADD; IM_ADD; RE_CX; IM_CX; RE_MUL_II;
               IM_MUL_II] THEN
      REAL_ARITH_TAC;
      ASM_MESON_TAC[RH_PRIMES_ZETA_XI_ZERO; CM_LINE_POINT]];
    DISCH_THEN(X_CHOOSE_THEN `g:real`
     (CONJUNCTS_THEN2 SUBST1_TAC STRIP_ASSUME_TAC)) THEN
    ASM_SIMP_TAC[RH_PRIMES_ZETA_XI_ZERO; CM_LINE_POINT; RE_ADD; RE_CX;
                 RE_MUL_II; IM_ADD; IM_CX; IM_MUL_II; REAL_ADD_LID;
                 REAL_NEG_0; REAL_ADD_RID] THEN
    CONV_TAC REAL_RAT_REDUCE_CONV]);;

(* ------------------------------------------------------------------------- *)
(* The same for a sum with a weight. For every condition P on the height and *)
(* every complex function f, the sum of m(z) f(z) over the zeros z of Z in   *)
(* the half-plane Re s > 0 with P(Im z), where m(z) = rh_primes_zeta_order z *)
(* is the order of Z at z (RH/rh_primes_zeta.ml), is the sum of              *)
(* m(g) f(1/2 + i g) over the ordinates g with P(g), where m(g) is the least *)
(* k such that the k-th derivative of zeta at 1/2 + i g is not 0. The zeros  *)
(* are the points 1/2 + i g (CM_ZEROS_ORDINATES), the map g |-> 1/2 + i g is *)
(* injective (SUM_IMAGE, in each component of the sum; no finiteness is      *)
(* needed), and the two orders agree off the point 1 (RVM_ORDER_DERIVATIVE   *)
(* of Extras/zero_counting.ml, CM_LINE_POINT).                               *)
(* ------------------------------------------------------------------------- *)

let CM_ZERO_SUM_ORDINATES = prove
 (`!P f. vsum {z | rh_zeta_continuation z = Cx(&0) /\ &0 < Re z /\ P(Im z)}
              (\z. Cx(&(rh_primes_zeta_order z)) * f z) =
         vsum {g | P g /\ riemann_zeta(Cx(&1 / &2) + ii * Cx g) = Cx(&0)}
              (\g. Cx(&(minimal k. ~(higher_complex_derivative k
                                       riemann_zeta
                                       (Cx(&1 / &2) + ii * Cx g) =
                                     Cx(&0)))) *
                   f(Cx(&1 / &2) + ii * Cx g))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[CM_ZEROS_ORDINATES; vsum] THEN
  AP_TERM_TAC THEN REWRITE_TAC[FUN_EQ_THM] THEN X_GEN_TAC `i:num` THEN
  W(MP_TAC o PART_MATCH (lhand o rand) SUM_IMAGE o lhand o snd) THEN
  ANTS_TAC THENL
   [REPEAT GEN_TAC THEN
    DISCH_THEN(MP_TAC o AP_TERM `Im` o CONJUNCT2 o CONJUNCT2) THEN
    REWRITE_TAC[IM_ADD; IM_CX; IM_MUL_II; RE_CX] THEN REAL_ARITH_TAC;
    DISCH_THEN SUBST1_TAC] THEN
  MATCH_MP_TAC SUM_EQ THEN REWRITE_TAC[o_THM] THEN
  SIMP_TAC[RVM_ORDER_DERIVATIVE; CM_LINE_POINT]);;

(* ------------------------------------------------------------------------- *)
(* The same for a sum over pairs, with an inequality. For every condition P  *)
(* on the height such that the zeros z of Z in the half-plane Re s > 0 with  *)
(* P(Im z) are finitely many, every function k >= 0 of two complex numbers   *)
(* and every set S of ordinates g with P(g), the sum over the pairs g, h in  *)
(* S of m(g) m(h) k(1/2 + i g, 1/2 + i h) is at most the sum over the pairs  *)
(* z, w of these zeros of m(z) m(w) k(z, w), with the orders of Z. For the   *)
(* latter sum is the sum of m(g) m(h) k(1/2 + i g, 1/2 + i h) over the pairs *)
(* of all the ordinates with P (CM_ZERO_SUM_ORDINATES for real functions,    *)
(* first in the inner and then in the outer sum); these ordinates are        *)
(* finitely many (CM_ZEROS_ORDINATES; g |-> 1/2 + i g is injective), S is a  *)
(* set of them, and no term is negative (CM_PAIR_SUM_IMAGE with the identity *)
(* map).                                                                     *)
(* ------------------------------------------------------------------------- *)

let CM_ZERO_PAIRS_ORDINATES = prove
 (`!P (k:complex->complex->real) S.
        FINITE {z | rh_zeta_continuation z = Cx(&0) /\ &0 < Re z /\
                    P(Im z)} /\
        (!z w. &0 <= k z w) /\
        S SUBSET {g | P g /\ riemann_zeta(Cx(&1 / &2) + ii * Cx g) = Cx(&0)}
        ==> sum S
             (\g. sum S
                   (\h. &(minimal k. ~(higher_complex_derivative k
                                         riemann_zeta
                                         (Cx(&1 / &2) + ii * Cx g) =
                                       Cx(&0))) *
                        &(minimal k. ~(higher_complex_derivative k
                                         riemann_zeta
                                         (Cx(&1 / &2) + ii * Cx h) =
                                       Cx(&0))) *
                        k (Cx(&1 / &2) + ii * Cx g)
                          (Cx(&1 / &2) + ii * Cx h)))
            <= sum {z | rh_zeta_continuation z = Cx(&0) /\ &0 < Re z /\
                        P(Im z)}
                   (\z. sum {w | rh_zeta_continuation w = Cx(&0) /\
                                 &0 < Re w /\ P(Im w)}
                            (\w. &(rh_primes_zeta_order z) *
                                 &(rh_primes_zeta_order w) * k z w))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `FINITE {g | P g /\ riemann_zeta(Cx(&1 / &2) + ii * Cx g) = Cx(&0)}`
  ASSUME_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o
      GEN_REWRITE_RULE RAND_CONV [CM_ZEROS_ORDINATES]) THEN
    MATCH_MP_TAC EQ_IMP THEN MATCH_MP_TAC FINITE_IMAGE_INJ_EQ THEN
    REPEAT GEN_TAC THEN
    DISCH_THEN(MP_TAC o AP_TERM `Im` o CONJUNCT2 o CONJUNCT2) THEN
    REWRITE_TAC[IM_ADD; IM_CX; IM_MUL_II; RE_CX] THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(GEN `f:complex->real` (ISPECL
   [`P:real->bool`; `\z:complex. Cx(f z)`] CM_ZERO_SUM_ORDINATES)) THEN
  REWRITE_TAC[GSYM CX_MUL; VSUM_CX; CX_INJ] THEN
  DISCH_THEN(fun th -> REWRITE_TAC[SUM_LMUL; th]) THEN
  REWRITE_TAC[GSYM SUM_LMUL] THEN
  MATCH_MP_TAC(REWRITE_RULE[] (ISPEC `\g:real. g` CM_PAIR_SUM_IMAGE)) THEN
  ASM_REWRITE_TAC[GSYM SUBSET] THEN SIMP_TAC[] THEN REPEAT STRIP_TAC THEN
  REPEAT(MATCH_MP_TAC REAL_LE_MUL THEN CONJ_TAC) THEN
  ASM_REWRITE_TAC[REAL_POS]);;

(* ------------------------------------------------------------------------- *)
(* The ordinates g with |g| <= T are finitely many: the zeros of Z in the    *)
(* half-plane Re s > 0 with |Im s| <= T are finitely many (RVM_ZEROS_FINITE  *)
(* of Extras/zero_counting.ml), they are the points 1/2 + i g for these      *)
(* ordinates (CM_ZEROS_ORDINATES), and g |-> 1/2 + i g is injective.         *)
(* ------------------------------------------------------------------------- *)

let CM_ORDINATES_FINITE = prove
 (`!T. FINITE {g | abs g <= T /\
                   riemann_zeta(Cx(&1 / &2) + ii * Cx g) = Cx(&0)}`,
  X_GEN_TAC `t:real` THEN
  MP_TAC(ISPECL [`2`; `&12`; `rh_zeta_continuation`; `t:real`]
    RVM_ZEROS_FINITE) THEN
  REWRITE_TAC[VK_XI_ADMISSIBLE; VK_XI_ZERO_HALF;
    BETA_RULE(ISPEC `\g:real. abs g <= t` CM_ZEROS_ORDINATES)] THEN
  MATCH_MP_TAC EQ_IMP THEN MATCH_MP_TAC FINITE_IMAGE_INJ_EQ THEN
  REPEAT GEN_TAC THEN
  DISCH_THEN(MP_TAC o AP_TERM `Im` o CONJUNCT2 o CONJUNCT2) THEN
  REWRITE_TAC[IM_ADD; IM_CX; IM_MUL_II; RE_CX] THEN REAL_ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* The pairs of the zeros of the Riemann zeta function, for every set S of   *)
(* ordinates g with |g| <= T: CM_ZERO_PAIRS_ADMISSIBLE for the function Z,   *)
(* which is admissible and whose zeros in the half-plane lie on the line     *)
(* (VK_XI_ADMISSIBLE, VK_XI_ZERO_HALF), with the orders of Z (VK_XI_ORDER),  *)
(* and CM_ZERO_PAIRS_ORDINATES for the condition |y| < N, with a natural     *)
(* number N > T, and the function 1 / (|z| |w| (1 + |Im z - Im w|)) of z and *)
(* w; the zeros of Z with |Im z| < N are finitely many (VK_ZEROS_FINITE).    *)
(* The constant does not depend on T.                                        *)
(* ------------------------------------------------------------------------- *)

let CM_ZERO_PAIRS_SUBSET = prove
 (`?C. !T S.
        S SUBSET {g | abs g <= T /\
                      riemann_zeta(Cx(&1 / &2) + ii * Cx g) = Cx(&0)}
        ==> sum S
             (\g. sum S
                   (\h. &(minimal k. ~(higher_complex_derivative k
                                         riemann_zeta
                                         (Cx(&1 / &2) + ii * Cx g) =
                                       Cx(&0))) *
                        &(minimal k. ~(higher_complex_derivative k
                                         riemann_zeta
                                         (Cx(&1 / &2) + ii * Cx h) =
                                       Cx(&0))) /
                        (norm(Cx(&1 / &2) + ii * Cx g) *
                         norm(Cx(&1 / &2) + ii * Cx h) *
                         (&1 + abs(g - h)))))
            <= C`,
  X_CHOOSE_THEN `C:real`
   (MP_TAC o SPECL [`2`; `&12`; `rh_zeta_continuation`])
   CM_ZERO_PAIRS_ADMISSIBLE THEN
  REWRITE_TAC[VK_XI_ADMISSIBLE; VK_XI_ZERO_HALF; GSYM VK_XI_ORDER] THEN
  DISCH_TAC THEN EXISTS_TAC `C * (log(&12) + &2 + &1) pow 2` THEN
  MAP_EVERY X_GEN_TAC [`t:real`; `S:real->bool`] THEN DISCH_TAC THEN
  X_CHOOSE_TAC `N:num` (SPEC `t:real` REAL_ARCH_LT) THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `N:num`) THEN
  MATCH_MP_TAC(REAL_ARITH `a <= b ==> b <= c ==> a <= c`) THEN
  MP_TAC(ISPECL
   [`\y:real. abs y < &N`;
    `\z w. inv(norm z * norm w * (&1 + abs(Im z - Im w)))`;
    `S:real->bool`] CM_ZERO_PAIRS_ORDINATES) THEN
  REWRITE_TAC[VK_ZEROS_FINITE; GSYM real_div; REAL_LE_INV_EQ; IM_ADD; IM_CX;
              IM_MUL_II; RE_CX; REAL_ADD_LID] THEN
  DISCH_THEN MATCH_MP_TAC THEN CONJ_TAC THENL
   [REPEAT GEN_TAC THEN
    REPEAT(MATCH_MP_TAC REAL_LE_MUL THEN CONJ_TAC) THEN
    REWRITE_TAC[NORM_POS_LE] THEN REAL_ARITH_TAC;
    FIRST_X_ASSUM(MATCH_MP_TAC o MATCH_MP
     (REWRITE_RULE[IMP_CONJ] SUBSET_TRANS)) THEN
    REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN GEN_TAC THEN STRIP_TAC THEN
    ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC]);;

(* ------------------------------------------------------------------------- *)
(* The pairs of the zeros of the Riemann zeta function: the set of all the   *)
(* ordinates g with |g| <= T in CM_ZERO_PAIRS_SUBSET.                        *)
(* ------------------------------------------------------------------------- *)

let CM_ZERO_PAIRS = prove
 (`?C. !T. sum {g | abs g <= T /\
                    riemann_zeta(Cx(&1 / &2) + ii * Cx g) = Cx(&0)}
              (\g. sum {h | abs h <= T /\
                            riemann_zeta(Cx(&1 / &2) + ii * Cx h) = Cx(&0)}
                       (\h. &(minimal k. ~(higher_complex_derivative k
                                             riemann_zeta
                                             (Cx(&1 / &2) + ii * Cx g) =
                                           Cx(&0))) *
                            &(minimal k. ~(higher_complex_derivative k
                                             riemann_zeta
                                             (Cx(&1 / &2) + ii * Cx h) =
                                           Cx(&0))) /
                            (norm(Cx(&1 / &2) + ii * Cx g) *
                             norm(Cx(&1 / &2) + ii * Cx h) *
                             (&1 + abs(g - h)))))
          <= C`,
  X_CHOOSE_TAC `C:real` CM_ZERO_PAIRS_SUBSET THEN EXISTS_TAC `C:real` THEN
  X_GEN_TAC `t:real` THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
  EXISTS_TAC `t:real` THEN REWRITE_TAC[SUBSET_REFL]);;

prioritize_real();;
prioritize_num();;
