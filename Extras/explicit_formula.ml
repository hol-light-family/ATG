(* ========================================================================= *)
(* The explicit formula for psi with the sum over the zeros cut at a height  *)
(* T: by the Riemann hypothesis, psi(x) is x minus the sum of x^rho / rho    *)
(* over the zeros rho of the Riemann zeta function with |Im rho| <= T, up to *)
(* O((x / T + 1) log^2(x T)).                                                *)
(*                                                                           *)
(*   EXPLICIT_FORMULA_CUT                                                    *)
(*     |- ?C. !x T.                                                          *)
(*           &2 <= x /\ &2 <= T                                              *)
(*           ==> abs(sum {n | 1 <= n /\ &n <= x} mangoldt - x +              *)
(*                   Re(vsum {t | abs t <= T /\                              *)
(*                                riemann_zeta(Cx(&1 / &2) + ii * Cx t) =    *)
(*                                Cx(&0)}                                    *)
(*                           (\t. Cx(&(minimal k.                            *)
(*                                       ~(higher_complex_derivative k       *)
(*                                           riemann_zeta                    *)
(*                                           (Cx(&1 / &2) + ii * Cx t) =     *)
(*                                         Cx(&0)))) *                       *)
(*                                Cx x cpow (Cx(&1 / &2) + ii * Cx t) /      *)
(*                                (Cx(&1 / &2) + ii * Cx t))))               *)
(*               <= C * (x / T + &1) * log(x * T) pow 2                      *)
(*                                                                           *)
(* In the usual notation. The sum of mangoldt is Chebyshev's function        *)
(* psi(x), the sum of the von Mangoldt function Lambda(n) (mangoldt,         *)
(* Examples/mangoldt.ml of HOL Light) over the n <= x. There is a constant C *)
(* such that for all real x >= 2 and T >= 2                                  *)
(*     |psi(x) - x + (sum of m(g) x^(1/2 + i g) / (1/2 + i g), |g| <= T)|    *)
(*       <= C (x / T + 1) log^2(x T),                                        *)
(* where g runs through the real numbers with zeta(1/2 + i g) = 0, the       *)
(* ordinates of the zeros of zeta on the critical line, and m(g) is the      *)
(* order of the zero 1/2 + i g. So the zeros up to the height T give psi(x)  *)
(* up to an error of the size x log^2(x T) / T, as long as T <= x.           *)
(*                                                                           *)
(* This is the explicit formula of Riemann and von Mangoldt with the sum     *)
(* over the zeros cut at T (H. von Mangoldt, "Zu Riemanns Abhandlung 'Ueber  *)
(* die Anzahl der Primzahlen unter einer gegebenen Groesse'", Journal fuer   *)
(* die reine und angewandte Mathematik 114 (1895), 255-305; see H.           *)
(* Davenport, Multiplicative number theory, chapter 17). The books prove it  *)
(* without hypothesis, for the zeros of zeta in the critical strip, and they *)
(* have more than is stated here: the terms -log(2 pi) - log(1 - x^(-2)) / 2 *)
(* of the formula, the value of psi halved at the prime powers, and the      *)
(* remainder O(x log^2(x T) / T + log x), which is smaller still when x is   *)
(* not near a prime power. Here these terms are inside the bound, with       *)
(* log^2(x T) in the place of log x, and the constant C is only said to      *)
(* exist.                                                                    *)
(*                                                                           *)
(* The statement has no hypothesis. The proof uses the Riemann hypothesis,   *)
(* which is a theorem of this repository (RH_MAIN_RIEMANN_HYPOTHESIS,        *)
(* RH/riemann_hypothesis.ml), in the form VK_XI_ZERO_HALF of                 *)
(* Extras/von_koch_zeta.ml, and the statement is about the zeros on the      *)
(* critical line, which by it are all the zeros of zeta in the critical      *)
(* strip (as in RIEMANN_VON_MANGOLDT_LINE of Extras/zero_counting.ml). In    *)
(* the statement:                                                            *)
(*                                                                           *)
(* - riemann_zeta is the zeta function of HOL Light (Multivariate/zeta.ml),  *)
(*   Cx embeds the real numbers in the complex numbers, ii is the imaginary  *)
(*   unit, cpow is the complex power, and the constant C is absolute.        *)
(* - The sum is over the real numbers t with |t| <= T and                    *)
(*   zeta(1/2 + i t) = 0, which are finitely many (CM_ORDINATES_FINITE of    *)
(*   Extras/zero_pair_sums.ml), and mangoldt is summed over the n with       *)
(*   1 <= n <= x.                                                            *)
(* - The order of a zero is written out: minimal k. P k is the least natural *)
(*   number k with P k, and higher_complex_derivative k f z is the k-th      *)
(*   derivative of f at z, so that the factor at t is the least k such that  *)
(*   the k-th derivative of zeta at 1/2 + i t is not 0 (as in                *)
(*   Extras/zero_counting.ml).                                               *)
(* - The zeros come in conjugate pairs, so that the sum over the zeros is a  *)
(*   real number. That is not proved here: the statement has the real part   *)
(*   of the sum.                                                             *)
(*                                                                           *)
(* Notation. Lambda is mangoldt. Z(s) = (s - 1) zeta(s) is the entire        *)
(* function rh_zeta_continuation (RH/rh_rational.ml), L = Z'/Z is            *)
(* rh_primes_zeta_xi_ld and m(rho) = rh_primes_zeta_order rho is the order   *)
(* of a zero rho of Z (RH/rh_primes_zeta.ml). For x > 0,                     *)
(*     G(s) = (1/(s - 1) - L(s)) x^s / s                                     *)
(* is the constant ef_integrand x s of this file; in the half-plane Re s > 1 *)
(* it is x^s / s times the Dirichlet series of Lambda (VK_XI_LD_DSERIES of   *)
(* Extras/von_koch_contour.ml). A = rvm_gamma_log is the logarithm of the    *)
(* factor (s/2) pi^(-s/2) Gamma(s/2) of the functional equation              *)
(* (Extras/zero_counting.ml). The path from p to q is the segment            *)
(* linepath(p,q).                                                            *)
(*                                                                           *)
(* The route. Let x >= 2, c = 1 + 1/(2 log x) and a = 1/(8 log x). Then      *)
(* 1 < c <= 2 and 0 < a <= 1/4, and x^c <= 2 x, x^a <= 2 (EF_ABSCISSAS). Let *)
(* Th >= 4 be a height such that Z has no zero on the segment from           *)
(* 9/20 + i Th to 2 + i Th.                                                  *)
(* - The right side. Perron's formula with the sharp kernel, for the         *)
(*   Dirichlet series of Lambda on the line Re s = c                         *)
(*   (PERRON_SHARP_MANGOLDT of Extras/perron_sharp_kernel.ml), gives the     *)
(*   integral of G from c - i Th to c + i Th as 2 pi i psi(x), up to         *)
(*   C (x log^2 x / Th + log x) (EF_RIGHT_SIDE).                             *)
(* - The contour. The residue theorem VK_LD_RESIDUES of                      *)
(*   Extras/von_koch_contour.ml is for the rectangle [9/20, 2] x [-Th, Th]:  *)
(*   inside it G has the pole 1 with the residue x and the zeros rho of Z    *)
(*   with the residues -m(rho) x^rho / rho. G is holomorphic in the          *)
(*   half-plane Re s > 1 and in the strip 0 < Re s < 1/2, where Z has no     *)
(*   zero; so the right side moves from Re s = 2 to Re s = c and the left    *)
(*   side from Re s = 9/20 to Re s = a (RECTANGLE_SHIFT of Sieve/perron.ml   *)
(*   of HOL Light, Cauchy's theorem for a rectangle). The integral of G      *)
(*   from c - i Th to c + i Th is then 2 pi i times                          *)
(*       x - (sum of m(rho) x^rho / rho over the zeros with |Im rho| < Th)   *)
(*   less the integrals over the upper, the left and the lower side of the   *)
(*   rectangle [a, c] x [-Th, Th] (EF_CONTOUR). On the line Re s = 9/20 the  *)
(*   left side would cost x^(9/20) log^2 Th, which is not in the formula; on *)
(*   the line Re s = a it costs log x + log^2 Th.                            *)
(* - The logarithmic derivative to the left of the critical line. For        *)
(*   0 < Re s <= 9/20,                                                       *)
(*       |L(s)| <= C log(|Im s| + 2)                    (EF_LOGDERIV_STRIP). *)
(*   For |Im s| >= 2 this is the functional equation in the form             *)
(*       L(s) = -L(1 - s) - A'(1 - s) - A'(s)                                *)
(*   (LF_LOGDERIV_REFLECT of Extras/zeta_logderiv_reflection.ml), in which   *)
(*   |L(1 - s)| <= C log(|Im s| + 2) by LH_LD_BOUND of                       *)
(*   Extras/lindelof_hypothesis.ml, as Re(1 - s) >= 11/20, and               *)
(*   A'(s) + A'(1 - s) is log(|Im s| / 2 pi) + O(1/|Im s|)                   *)
(*   (LF_GAMMA_FACTOR_DERIV of Extras/zeta_logderiv_reflection.ml). For      *)
(*   |Im s| <= 2 it is compactness: Z has no zero with 0 <= Re s < 1/2       *)
(*   (EF_ZETA_NONZERO_LEFT; on the line Re s = 0 by the functional equation  *)
(*   RIEMANN_ZETA_FUNCTIONAL_EQUATION of HOL Light, as zeta has no zero on   *)
(*   the line Re s = 1, and zeta(0) = -1/2), so L is continuous, and         *)
(*   bounded, on the rectangle 0 <= Re s <= 9/20, |Im s| <= 2                *)
(*   (EF_LOGDERIV_BOX).                                                      *)
(* - The integrand (EF_INTEGRAND_BOUND): |G(s)| <= (B + 2) x^b / d if        *)
(*   |L(s)| <= B, Re s <= b, |s - 1| >= 1/2 and |s| >= d > 0.                *)
(* - The upper and the lower side (EF_HORIZONTAL). On a segment of the line  *)
(*   Im s = t, |t| >= 1, between two points with real parts in (0, b],       *)
(*   b <= 2, on which Z has no zero and |L| <= B, the integral of G is at    *)
(*   most 2 (B + 2) x^b / |t|.                                               *)
(* - The left side (EF_LEFT_SIDE). The segment from a - i Th to a + i Th is  *)
(*   cut at the heights -1 and 1. In the middle |G| <= C x^a / a. On the two *)
(*   outer parts |G(s)| |Im s| <= C x^a log(Th + 2), and the integral is at  *)
(*   most log Th times that (LF_VERTICAL_LOG_BOUND of                        *)
(*   Extras/zeta_logderiv_reflection.ml). So the left side is at most        *)
(*   C x^a (1/a + log^2(Th + 2)).                                            *)
(* - The formula at the height Th (EF_CUT_HEIGHT). If |L| <= B on the        *)
(*   segment from 9/20 + i Th to 2 + i Th, then                              *)
(*       |psi(x) - x + (sum of m(rho) x^rho / rho, |Im rho| < Th)|           *)
(*         <= C (x / Th (B + log^2 x + log(Th + 2)) + log x                  *)
(*               + log^2(Th + 2)).                                           *)
(*   Z and L commute with the complex conjugation, so that the lower side    *)
(*   is as the upper side (VK_HEIGHT_SYM of Extras/von_koch_contour.ml).     *)
(* - Every T >= 2 (EXPLICIT_FORMULA_CUT). There is a height Th between       *)
(*   T + 2 and T + 3 without a zero of Z on that segment and with            *)
(*   B = C log^2(T + 4) (VK_XI_LD_GOOD_HEIGHT of Extras/von_koch_zeta.ml).   *)
(*   The zeros with T < |Im rho| < Th lie in four rings                      *)
(*   k <= |Im rho| < k + 1, in each of which the sum of the m(rho) / |rho|   *)
(*   is at most C log(k + 3) / (k + 1) (VK_LD_ZERO_RING, VK_LD_RING_SUM of   *)
(*   Extras/von_koch_contour.ml): the sum of m(rho) / |rho| over them is at  *)
(*   most C log T / T (EF_ZEROS_BETWEEN), and |x^rho| = sqrt x <= x. The     *)
(*   zeros of Z in the half-plane Re s > 0 with |Im rho| <= T are the        *)
(*   points 1/2 + i g for the ordinates g with |g| <= T, with the orders of  *)
(*   the statement (CM_ZERO_SUM_ORDINATES of Extras/zero_pair_sums.ml).      *)
(* The Riemann hypothesis is used in the residue theorem (the zeros are      *)
(* inside the rectangle), for the strip 0 < Re s < 1/2 without zeros, in     *)
(* LH_LD_BOUND, for the size sqrt x of x^rho, and in the passage from the    *)
(* zeros of Z to the ordinates.                                              *)
(*                                                                           *)
(* Lemmas:                                                                   *)
(*   EF_ZETA_NONZERO_LEFT         Z has no zero with 0 <= Re s < 1/2         *)
(*   EF_LOGDERIV_BOX              L is bounded on the rectangle              *)
(*                                0 <= Re s <= 9/20, |Im s| <= 2             *)
(*   EF_LOGDERIV_STRIP            |L(s)| <= C log(|Im s| + 2) for            *)
(*                                0 < Re s <= 9/20                           *)
(*   ef_integrand                 the integrand G (a definition)             *)
(*   EF_INTEGRAND                 G written with Z'/Z                        *)
(*   EF_INTEGRAND_DIFFERENTIABLE  G is differentiable at the points of the   *)
(*                                half-plane Re s > 0 other than 1 and the   *)
(*                                zeros of Z                                 *)
(*   EF_INTEGRAND_BOUND           |G(s)| <= (B + 2) x^b / d                  *)
(*   EF_CONTOUR                   the integral of G over the right side of   *)
(*                                the rectangle [a, c] x [-Th, Th]           *)
(*   EF_HORIZONTAL                the integral of G over a segment of a      *)
(*                                horizontal line                            *)
(*   EF_LEFT_SIDE                 the integral of G over the left side       *)
(*   EF_ABSCISSAS                 log x >= 1/2, the abscissas c and a, and   *)
(*                                x^c <= 2 x, x^a <= 2, sqrt x <= x          *)
(*   EF_RIGHT_SIDE                the integral of G over the right side, by  *)
(*                                Perron's formula                           *)
(*   EF_TWO_PI_NORM               |w| <= |2 pi i w|                          *)
(*   EF_CUT_HEIGHT                the formula at a height without zeros      *)
(*   EF_LOG_BOUNDS                log u <= 3 log t for 0 < u <= t + 6, and   *)
(*                                log 12 <= 4 log t, for t >= 2              *)
(*   EF_ZEROS_BETWEEN             the sum of m(rho) / |rho| over the zeros   *)
(*                                with T < |Im rho| < Th, Th <= T + 3        *)
(*                                                                           *)
(* Needs: Extras/zeta_logderiv_reflection.ml (LF_LOGDERIV_REFLECT,           *)
(* LF_GAMMA_FACTOR_DERIV, LF_VERTICAL_LOG_BOUND), Extras/zero_counting.ml    *)
(* (RVM_ZEROS_FINITE), Extras/zero_pair_sums.ml (CM_ZERO_SUM_ORDINATES),     *)
(* Extras/lindelof_hypothesis.ml (LH_LD_BOUND), Extras/von_koch_contour.ml   *)
(* (VK_LD_RESIDUES, VK_RECTANGLE_SIDES, VK_LD_DIFFERENTIABLE, VK_HEIGHT_SYM, *)
(* VK_XI_LD_DSERIES, VK_LD_ZERO_RING, VK_LD_RING_SUM, VK_LOG_LE),            *)
(* Extras/von_koch_zeta.ml (VK_XI_ADMISSIBLE, VK_XI_ZERO_HALF, VK_XI_ORDER,  *)
(* VK_XI_LD_GOOD_HEIGHT, VK_LOG_12), RH/rh_primes_zeta.ml                    *)
(* (rh_primes_zeta_xi_ld, rh_primes_zeta_order,                              *)
(* RH_PRIMES_ZETA_XI_HOLOMORPHIC, RH_PRIMES_ZETA_XI_ZERO,                    *)
(* RH_PRIMES_ZETA_XI_NONZERO) and RH/rh_rational.ml (rh_zeta_continuation);  *)
(* Extras/perron_sharp_kernel.ml (PERRON_SHARP_MANGOLDT,                     *)
(* PERRON_SHARP_HOLOMORPHIC), which stands on HOL Light's library alone. Of  *)
(* HOL Light: Examples/mangoldt.ml (mangoldt, MANGOLDT_POS_LE,               *)
(* LOG_2_BOUNDS), Library/floor.ml (FLOOR, FLOOR_POS),                       *)
(* Multivariate/zeta_functional_equation.ml                                  *)
(* (RIEMANN_ZETA_FUNCTIONAL_EQUATION), Multivariate/zeta.ml                  *)
(* (RIEMANN_ZETA_0), Multivariate/gamma.ml (CGAMMA_NONZERO_RE_POS),          *)
(* Sieve/dseries.ml (dseries), Sieve/perron.ml (RECTANGLE_SHIFT,             *)
(* SEGMENT_COMPONENTS, SIDE_INTEGRAL_BOUND) and Multivariate/cauchy.ml with  *)
(* the files below it: the path integrals with PATH_INTEGRAL_SPLIT_LINEPATH, *)
(* PATH_INTEGRAL_REVERSE_LINEPATH, PATH_INTEGRAL_EQ and                      *)
(* PATH_INTEGRABLE_CONTINUOUS_LINEPATH, the segments with SEGMENT_HORIZONTAL *)
(* and SEGMENT_VERTICAL, the derivative of a holomorphic function with       *)
(* HOLOMORPHIC_COMPLEX_DERIVATIVE and HOLOMORPHIC_ON_DIFFERENTIABLE, the     *)
(* complex power with NORM_CPOW_REAL and CPOW_N, the logarithm with LOG_MUL, *)
(* LOG_LE and LOG_MONO_LE_IMP, the compactness of a closed rectangle with    *)
(* COMPACT_INTERVAL and COMPACT_CONTINUOUS_IMAGE, and the sums with          *)
(* VSUM_UNION and VSUM_NORM_LE.                                              *)
(* Priority: complex.                                                        *)
(* ========================================================================= *)

type_invention_error := false;;
needs "Extras/zeta_logderiv_reflection.ml";;
type_invention_error := false;;
needs "Extras/zero_counting.ml";;
type_invention_error := false;;
needs "Extras/zero_pair_sums.ml";;
type_invention_error := false;;
needs "Extras/lindelof_hypothesis.ml";;
type_invention_error := false;;
needs "Extras/von_koch_contour.ml";;
type_invention_error := false;;
needs "Extras/von_koch_zeta.ml";;
type_invention_error := false;;
needs "RH/rh_primes_zeta.ml";;
type_invention_error := false;;
needs "RH/rh_rational.ml";;
type_invention_error := false;;
needs "Extras/perron_sharp_kernel.ml";;
type_invention_error := false;;
needs "Examples/mangoldt.ml";;
type_invention_error := false;;
needs "Library/floor.ml";;
type_invention_error := false;;
needs "Multivariate/cauchy.ml";;
type_invention_error := false;;
needs "Multivariate/gamma.ml";;
type_invention_error := false;;
needs "Multivariate/zeta.ml";;
type_invention_error := false;;
needs "Multivariate/zeta_functional_equation.ml";;
type_invention_error := false;;
needs "Sieve/dseries.ml";;
type_invention_error := false;;
needs "Sieve/perron.ml";;
prioritize_num();;
prioritize_complex();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* Z has no zero in the closed strip 0 <= Re s < 1/2. For 0 < Re s < 1/2     *)
(* this is the Riemann hypothesis (VK_XI_ZERO_HALF of                        *)
(* Extras/von_koch_zeta.ml). Let Re s = 0. Then s is not the point 1, so     *)
(* that Z(s) = 0 exactly if zeta(s) = 0 (RH_PRIMES_ZETA_XI_ZERO of           *)
(* RH/rh_primes_zeta.ml), and zeta(0) = -1/2 (RIEMANN_ZETA_0). For s other   *)
(* than 0 the functional equation of HOL Light                               *)
(* (RIEMANN_ZETA_FUNCTIONAL_EQUATION) holds at s,                            *)
(*     pi^(-s/2) Gamma(s/2) zeta(s)                                          *)
(*       = pi^(-(1 - s)/2) Gamma((1 - s)/2) zeta(1 - s),                     *)
(* and its right side is not 0: zeta has no zero on the line Re s = 1        *)
(* (RH_PRIMES_ZETA_XI_NONZERO), and the gamma function has none in the       *)
(* half-plane Re s > 0 (CGAMMA_NONZERO_RE_POS).                              *)
(* ------------------------------------------------------------------------- *)

let EF_ZETA_NONZERO_LEFT = prove
 (`!s. &0 <= Re s /\ Re s < &1 / &2 ==> ~(rh_zeta_continuation s = Cx(&0))`,
  GEN_TAC THEN STRIP_TAC THEN
  ASM_CASES_TAC `&0 < Re s` THENL
   [DISCH_TAC THEN MP_TAC(SPEC `s:complex` VK_XI_ZERO_HALF) THEN
    ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `Re s = &0` ASSUME_TAC THENL
   [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `~(s = Cx(&1))` ASSUME_TAC THENL
   [DISCH_THEN(MP_TAC o AP_TERM `Re`) THEN ASM_REWRITE_TAC[RE_CX] THEN
    REAL_ARITH_TAC;
    ALL_TAC] THEN
  ASM_SIMP_TAC[RH_PRIMES_ZETA_XI_ZERO] THEN
  ASM_CASES_TAC `s = Cx(&0)` THENL
   [ASM_REWRITE_TAC[RIEMANN_ZETA_0] THEN CONV_TAC COMPLEX_FIELD; ALL_TAC] THEN
  MP_TAC(SPEC `s:complex` RIEMANN_ZETA_FUNCTIONAL_EQUATION) THEN
  ANTS_TAC THENL
   [CONJ_TAC THEN X_GEN_TAC `n:num` THENL
     [DISCH_THEN(fun th -> MP_TAC th THEN MP_TAC(AP_TERM `Re` th)) THEN
      ASM_REWRITE_TAC[RE_NEG; RE_CX; REAL_ARITH `&0 = --x <=> x = &0`;
                      REAL_OF_NUM_EQ; MULT_EQ_0; ARITH_EQ] THEN
      DISCH_THEN SUBST1_TAC THEN
      ASM_REWRITE_TAC[MULT_CLAUSES; COMPLEX_NEG_0];
      DISCH_THEN(MP_TAC o AP_TERM `Re`) THEN
      ASM_REWRITE_TAC[RE_CX; REAL_OF_NUM_EQ] THEN ARITH_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `~(riemann_zeta(Cx(&1) - s) = Cx(&0)) /\
    ~(cgamma((Cx(&1) - s) / Cx(&2)) = Cx(&0))`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [MP_TAC(SPEC `Cx(&1) - s` RH_PRIMES_ZETA_XI_NONZERO) THEN
      MP_TAC(SPEC `Cx(&1) - s` RH_PRIMES_ZETA_XI_ZERO) THEN
      ASM_REWRITE_TAC[RE_SUB; RE_CX; REAL_SUB_RZERO; REAL_LE_REFL;
                      COMPLEX_RING `Cx(&1) - s = Cx(&1) <=> s = Cx(&0)`] THEN
      MESON_TAC[];
      MATCH_MP_TAC CGAMMA_NONZERO_RE_POS THEN
      ASM_REWRITE_TAC[RE_DIV_CX; RE_SUB; RE_CX] THEN REAL_ARITH_TAC];
    ALL_TAC] THEN
  DISCH_THEN(MP_TAC o AP_TERM `\z:complex. z = Cx(&0)`) THEN
  ASM_REWRITE_TAC[COMPLEX_ENTIRE; CPOW_EQ_0; CX_INJ; PI_NZ] THEN
  MESON_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* L = Z'/Z is bounded on the rectangle 0 <= Re s <= 9/20, |Im s| <= 2. The  *)
(* rectangle is compact (COMPACT_INTERVAL, with IN_INTERVAL_CX_II of         *)
(* Multivariate/cauchy.ml), Z and Z' are continuous, as Z is entire          *)
(* (RH_PRIMES_ZETA_XI_HOLOMORPHIC), and Z has no zero on the rectangle       *)
(* (EF_ZETA_NONZERO_LEFT).                                                   *)
(* ------------------------------------------------------------------------- *)

let EF_LOGDERIV_BOX = prove
 (`?B. !s. &0 <= Re s /\ Re s <= &9 / &20 /\ abs(Im s) <= &2
           ==> norm(rh_primes_zeta_xi_ld s) <= B`,
  REWRITE_TAC[rh_primes_zeta_xi_ld] THEN
  MP_TAC(ISPECL
   [`\s. complex_derivative rh_zeta_continuation s / rh_zeta_continuation s`;
    `interval[Cx(&0) + ii * Cx(-- &2),Cx(&9 / &20) + ii * Cx(&2)]`]
   COMPACT_CONTINUOUS_IMAGE) THEN
  REWRITE_TAC[COMPACT_INTERVAL] THEN ANTS_TAC THENL
   [MATCH_MP_TAC CONTINUOUS_ON_COMPLEX_DIV THEN
    REWRITE_TAC[ETA_AX; IN_INTERVAL_CX_II] THEN REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC HOLOMORPHIC_ON_IMP_CONTINUOUS_ON THEN
      MATCH_MP_TAC HOLOMORPHIC_ON_SUBSET THEN EXISTS_TAC `(:complex)` THEN
      SIMP_TAC[SUBSET_UNIV; HOLOMORPHIC_COMPLEX_DERIVATIVE; OPEN_UNIV;
               RH_PRIMES_ZETA_XI_HOLOMORPHIC];
      MATCH_MP_TAC HOLOMORPHIC_ON_IMP_CONTINUOUS_ON THEN
      MATCH_MP_TAC HOLOMORPHIC_ON_SUBSET THEN EXISTS_TAC `(:complex)` THEN
      REWRITE_TAC[SUBSET_UNIV; RH_PRIMES_ZETA_XI_HOLOMORPHIC];
      X_GEN_TAC `s:complex` THEN STRIP_TAC THEN
      MATCH_MP_TAC EF_ZETA_NONZERO_LEFT THEN ASM_REAL_ARITH_TAC];
    DISCH_THEN(MP_TAC o MATCH_MP COMPACT_IMP_BOUNDED) THEN
    REWRITE_TAC[bounded; FORALL_IN_IMAGE; IN_INTERVAL_CX_II] THEN
    MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `B:real` THEN DISCH_TAC THEN
    X_GEN_TAC `s:complex` THEN STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
    ASM_REAL_ARITH_TAC]);;

(* ------------------------------------------------------------------------- *)
(* L in the strip 0 < Re s <= 9/20: |L(s)| <= C log(|Im s| + 2). Let         *)
(* t = Im s and l = log(|t| + 2) >= log 2 >= 1/2. If |t| <= 2, the bound B   *)
(* of EF_LOGDERIV_BOX is at most 2 |B| l. If |t| > 2, then l >= 1, and by    *)
(* the functional equation in the form LF_LOGDERIV_REFLECT of                *)
(* Extras/zeta_logderiv_reflection.ml,                                       *)
(*     L(s) = -L(1 - s) - A'(1 - s) - A'(s).                                 *)
(* The point 1 - s has a real part of at least 11/20, where LH_LD_BOUND of   *)
(* Extras/lindelof_hypothesis.ml with d = 1/20 (for Z: m = 2, K = 12) gives  *)
(*     |L(1 - s)| <= 63 C1 log(12 (|t| + 2)) <= 315 |C1| l                   *)
(* (VK_LOG_12 of Extras/von_koch_zeta.ml). By LF_GAMMA_FACTOR_DERIV of       *)
(* Extras/zeta_logderiv_reflection.ml, A'(s) + A'(1 - s) differs from        *)
(* log(|t| / 2 pi) by at most C2 / |t| <= |C2|, and                          *)
(* |log(|t| / 2 pi)| <= l + 6, as 0 <= log |t| <= l and                      *)
(* 0 <= log(2 pi) <= 2 pi - 1 <= 6 (LOG_LE, PI_APPROX_32). So the constant   *)
(* 2 |B| + 315 |C1| + |C2| + 7 serves.                                       *)
(* ------------------------------------------------------------------------- *)

let EF_LOGDERIV_STRIP = prove
 (`?C. &0 <= C /\
       !s. &0 < Re s /\ Re s <= &9 / &20
           ==> norm(rh_primes_zeta_xi_ld s) <= C * log(abs(Im s) + &2)`,
  X_CHOOSE_THEN `B:real` (LABEL_TAC "box") EF_LOGDERIV_BOX THEN
  X_CHOOSE_THEN `C1:real`
   (MP_TAC o SPECL [`2`; `&12`; `rh_zeta_continuation`]) LH_LD_BOUND THEN
  REWRITE_TAC[VK_XI_ADMISSIBLE; VK_XI_ZERO_HALF] THEN
  DISCH_THEN(LABEL_TAC "ld" o SPEC `&1 / &20`) THEN
  X_CHOOSE_THEN `C2:real` (LABEL_TAC "gam") LF_GAMMA_FACTOR_DERIV THEN
  EXISTS_TAC `&2 * abs B + &315 * abs C1 + abs C2 + &7` THEN
  CONJ_TAC THENL [REAL_ARITH_TAC; ALL_TAC] THEN
  X_GEN_TAC `s:complex` THEN STRIP_TAC THEN
  ABBREV_TAC `l = log(abs(Im s) + &2)` THEN
  SUBGOAL_THEN `&1 / &2 <= l` ASSUME_TAC THENL
   [EXPAND_TAC "l" THEN TRANS_TAC REAL_LE_TRANS `log(&2)` THEN
    REWRITE_TAC[LOG_2_BOUNDS] THEN MATCH_MP_TAC LOG_MONO_LE_IMP THEN
    REAL_ARITH_TAC;
    ALL_TAC] THEN
  ASM_CASES_TAC `abs(Im s) <= &2` THENL
   [REMOVE_THEN "box" (MP_TAC o SPEC `s:complex`) THEN
    ANTS_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    MP_TAC(SPECL [`&2 * abs B`; `&2 * abs B + &315 * abs C1 + abs C2 + &7`;
                  `&1 / &2`; `l:real`] REAL_LE_MUL2) THEN
    ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `&1 <= l` ASSUME_TAC THENL
   [EXPAND_TAC "l" THEN TRANS_TAC REAL_LE_TRANS `log(&2 * &2)` THEN
    CONJ_TAC THENL
     [SIMP_TAC[LOG_MUL; REAL_ARITH `&0 < &2`] THEN
      MP_TAC LOG_2_BOUNDS THEN REAL_ARITH_TAC;
      MATCH_MP_TAC LOG_MONO_LE_IMP THEN ASM_REAL_ARITH_TAC];
    ALL_TAC] THEN
  REWRITE_TAC[rh_primes_zeta_xi_ld] THEN
  MP_TAC(SPEC `s:complex` LF_LOGDERIV_REFLECT) THEN
  ANTS_TAC THENL [ASM_REAL_ARITH_TAC; DISCH_THEN SUBST1_TAC] THEN
  REMOVE_THEN "ld" (MP_TAC o SPEC `Cx(&1) - s`) THEN
  REWRITE_TAC[RE_SUB; IM_SUB; RE_CX; IM_CX; REAL_SUB_LZERO; REAL_ABS_NEG] THEN
  ANTS_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  CONV_TAC(LAND_CONV REAL_RAT_REDUCE_CONV) THEN
  MP_TAC(SPEC `abs(Im s) + &2` VK_LOG_12) THEN
  ANTS_TAC THENL [REAL_ARITH_TAC; ASM_REWRITE_TAC[]] THEN
  ABBREV_TAC `lg = log(&12 * (abs(Im s) + &2))` THEN
  STRIP_TAC THEN DISCH_TAC THEN
  REMOVE_THEN "gam" (MP_TAC o SPECL [`Re s`; `Im s`]) THEN
  ANTS_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN
   `Cx(Re s) + ii * Cx(Im s) = s /\
    Cx(&1 - Re s) - ii * Cx(Im s) = Cx(&1) - s`
   (CONJUNCTS_THEN SUBST1_TAC)
  THENL
   [REWRITE_TAC[COMPLEX_EQ; RE_ADD; RE_SUB; IM_ADD; IM_SUB; RE_CX; IM_CX;
                RE_MUL_II; IM_MUL_II] THEN
    REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `abs(log(abs(Im s) / (&2 * pi))) <= l + &6` ASSUME_TAC THENL
   [SUBGOAL_THEN
     `log(abs(Im s) / (&2 * pi)) = log(abs(Im s)) - log(&2 * pi)`
    SUBST1_TAC THENL
     [MATCH_MP_TAC LOG_DIV THEN MP_TAC PI_POS THEN ASM_REAL_ARITH_TAC;
      ALL_TAC] THEN
    SUBGOAL_THEN
     `&0 <= log(abs(Im s)) /\ log(abs(Im s)) <= l /\
      &0 <= log(&2 * pi) /\ log(&2 * pi) <= &6`
    MP_TAC THENL
     [REPEAT CONJ_TAC THENL
       [MATCH_MP_TAC LOG_POS THEN ASM_REAL_ARITH_TAC;
        EXPAND_TAC "l" THEN MATCH_MP_TAC LOG_MONO_LE_IMP THEN
        ASM_REAL_ARITH_TAC;
        MATCH_MP_TAC LOG_POS THEN MP_TAC PI_APPROX_32 THEN REAL_ARITH_TAC;
        MP_TAC(SPEC `&2 * pi - &1` LOG_LE) THEN
        REWRITE_TAC[REAL_ARITH `&1 + (x - &1) = x`] THEN
        MP_TAC PI_APPROX_32 THEN REAL_ARITH_TAC];
      REAL_ARITH_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `&0 <= inv(abs(Im s)) /\ inv(abs(Im s)) <= &1`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [REWRITE_TAC[REAL_LE_INV_EQ; REAL_ABS_POS];
      MATCH_MP_TAC REAL_INV_LE_1 THEN ASM_REAL_ARITH_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `&0 <= (abs C1 - C1) * lg /\ &0 <= abs C1 * (&5 * l - lg) /\
    &0 <= (abs C2 - C2) * inv(abs(Im s)) /\
    &0 <= abs C2 * (&1 - inv(abs(Im s))) /\
    &0 <= abs C2 * (l - &1) /\ &0 <= abs B * l`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THEN MATCH_MP_TAC REAL_LE_MUL THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  DISCH_TAC THEN
  MATCH_MP_TAC(NORM_ARITH
   `!z1 z2 z3 w:complex.
        norm z1 + norm(z2 + z3 - w) + norm w <= d
        ==> norm(--z1 - z3 - z2) <= d`) THEN
  EXISTS_TAC `Cx(log(abs(Im s) / (&2 * pi)))` THEN
  REWRITE_TAC[COMPLEX_NORM_CX] THEN
  MP_TAC(SPECL [`C2:real`; `abs(Im s)`] real_div) THEN
  ASM_REAL_ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* The integrand G(s) = (1/(s - 1) - L(s)) x^s / s, the constant             *)
(* ef_integrand x s. It is the integrand of Extras/von_koch_contour.ml for   *)
(* the function Z, e = 1 and the kernel x^s / s (EF_INTEGRAND), which is     *)
(* holomorphic in the half-plane Re s > 0 (PERRON_SHARP_HOLOMORPHIC of       *)
(* Extras/perron_sharp_kernel.ml). So G is differentiable at the points of   *)
(* that half-plane other than 1 and the zeros of Z                           *)
(* (EF_INTEGRAND_DIFFERENTIABLE, from VK_LD_DIFFERENTIABLE).                 *)
(* EF_INTEGRAND_BOUND: let x >= 1, |s - 1| >= 1/2, |L(s)| <= B, Re s <= b    *)
(* and |s| >= d > 0. Then |1/(s - 1) - L(s)| <= B + 2,                       *)
(* |x^s| = exp(Re s log x) <= exp(b log x) (NORM_CPOW_REAL) and              *)
(* 1/|s| <= 1/d, so that |G(s)| <= (B + 2) exp(b log x) / d.                 *)
(* ------------------------------------------------------------------------- *)

let ef_integrand = new_definition
 `ef_integrand x s =
        (Cx(&1) / (s - Cx(&1)) - rh_primes_zeta_xi_ld s) * Cx x cpow s / s`;;

let EF_INTEGRAND = prove
 (`!x. ef_integrand x =
       \s. (Cx(&1) / (s - Cx(&1)) -
            complex_derivative rh_zeta_continuation s /
            rh_zeta_continuation s) * Cx x cpow s / s`,
  REWRITE_TAC[FUN_EQ_THM; ef_integrand; rh_primes_zeta_xi_ld]);;

let EF_INTEGRAND_DIFFERENTIABLE = prove
 (`!x z. &0 < Re z /\ ~(z = Cx(&1)) /\ ~(rh_zeta_continuation z = Cx(&0))
         ==> ef_integrand x complex_differentiable at z`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[EF_INTEGRAND] THEN
  MATCH_MP_TAC VK_LD_DIFFERENTIABLE THEN
  MAP_EVERY EXISTS_TAC [`2`; `&12`] THEN
  ASM_REWRITE_TAC[VK_XI_ADMISSIBLE; PERRON_SHARP_HOLOMORPHIC]);;

let EF_INTEGRAND_BOUND = prove
 (`!x s B b d.
        &1 <= x /\ &1 / &2 <= norm(s - Cx(&1)) /\
        norm(rh_primes_zeta_xi_ld s) <= B /\ Re s <= b /\
        &0 < d /\ d <= norm s
        ==> norm(ef_integrand x s) <= (B + &2) * exp(b * log x) / d`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `&0 < x /\ &0 <= log x` STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [ASM_REAL_ARITH_TAC; MATCH_MP_TAC LOG_POS THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  ASM_SIMP_TAC[ef_integrand; COMPLEX_NORM_MUL; COMPLEX_NORM_DIV;
               NORM_CPOW_REAL; REAL_CX; RE_CX] THEN
  MATCH_MP_TAC REAL_LE_MUL2 THEN REWRITE_TAC[NORM_POS_LE] THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC(NORM_ARITH
     `norm a <= &2 /\ norm b <= B ==> norm(a - b:complex) <= B + &2`) THEN
    ASM_REWRITE_TAC[COMPLEX_NORM_DIV; COMPLEX_NORM_CX; REAL_ABS_NUM] THEN
    ASM_SIMP_TAC[REAL_LE_LDIV_EQ; REAL_ARITH `&1 / &2 <= n ==> &0 < n`] THEN
    ASM_REAL_ARITH_TAC;
    MATCH_MP_TAC REAL_LE_DIV THEN REWRITE_TAC[REAL_EXP_POS_LE; NORM_POS_LE];
    REWRITE_TAC[real_div] THEN MATCH_MP_TAC REAL_LE_MUL2 THEN
    REWRITE_TAC[REAL_EXP_POS_LE; REAL_LE_INV_EQ; NORM_POS_LE;
                REAL_EXP_MONO_LE] THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC REAL_LE_RMUL THEN ASM_REWRITE_TAC[];
      MATCH_MP_TAC REAL_LE_INV2 THEN ASM_REWRITE_TAC[]]]);;

(* ------------------------------------------------------------------------- *)
(* The contour. Let 0 < a < 1/2, 1 < c <= 2 and Th > 0, and let Z have no    *)
(* zero on the segment from 9/20 + i Th to 2 + i Th; then it has none on     *)
(* the segment from 9/20 - i Th to 2 - i Th, as Z commutes with the complex  *)
(* conjugation (VK_HEIGHT_SYM of Extras/von_koch_contour.ml). G is           *)
(* differentiable at the points with Re s > 1, at those with                 *)
(* 0 < Re s < 1/2 (EF_ZETA_NONZERO_LEFT) and at those of the two segments;   *)
(* so it is holomorphic in the half-plane Re s > 1 and in the strip          *)
(* 0 < Re s < 1/2, which are convex, and continuous on the segments.         *)
(* - VK_LD_RESIDUES with VK_RECTANGLE_SIDES (Extras/von_koch_contour.ml):    *)
(*   the integrals of G over the four sides of the rectangle                 *)
(*   [9/20, 2] x [-Th, Th] add up to 2 pi i (x - S), where S is the sum of   *)
(*   m(rho) x^rho / rho over the zeros rho of Z with |Im rho| < Th; the      *)
(*   kernel at the point 1 is x (CPOW_N).                                    *)
(* - RECTANGLE_SHIFT (Sieve/perron.ml of HOL Light) in the half-plane        *)
(*   Re s > 1: the integral from c - i Th to c + i Th is the sum of the      *)
(*   integrals from c - i Th to 2 - i Th, over the right side of that        *)
(*   rectangle, and from 2 + i Th to c + i Th.                               *)
(* - RECTANGLE_SHIFT in the strip: the integral from 9/20 - i Th to          *)
(*   9/20 + i Th is the sum of the integrals from 9/20 - i Th to a - i Th,   *)
(*   from a - i Th to a + i Th and from a + i Th to 9/20 + i Th.             *)
(* - The lower and the upper side of the rectangle are cut at c - i Th and   *)
(*   at c + i Th, which are points of these sides (SEGMENT_HORIZONTAL of     *)
(*   Multivariate/degree.ml, PATH_INTEGRAL_SPLIT_LINEPATH), and the left     *)
(*   side is run through backwards (PATH_INTEGRAL_REVERSE_LINEPATH).         *)
(* The six equations give the formula (COMPLEX_RING, with the sum over the   *)
(* zeros as a variable).                                                     *)
(* ------------------------------------------------------------------------- *)

let EF_CONTOUR = prove
 (`!x a c Th.
        &0 < x /\ &0 < a /\ a < &1 / &2 /\ &1 < c /\ c <= &2 /\ &0 < Th /\
        (!u. &9 / &20 <= u /\ u <= &2
             ==> ~(rh_zeta_continuation(Cx u + ii * Cx Th) = Cx(&0)))
        ==> path_integral (linepath(Cx c - ii * Cx Th,Cx c + ii * Cx Th))
                          (ef_integrand x) =
            Cx(&2) * Cx pi * ii *
            (Cx x -
             vsum {z | rh_zeta_continuation z = Cx(&0) /\ &0 < Re z /\
                       abs(Im z) < Th}
                  (\z. Cx(&(rh_primes_zeta_order z)) * Cx x cpow z / z)) -
            path_integral
             (linepath(Cx(&9 / &20) - ii * Cx Th,Cx c - ii * Cx Th))
             (ef_integrand x) -
            path_integral
             (linepath(Cx c + ii * Cx Th,Cx(&9 / &20) + ii * Cx Th))
             (ef_integrand x) +
            path_integral
             (linepath(Cx(&9 / &20) - ii * Cx Th,Cx a - ii * Cx Th))
             (ef_integrand x) +
            path_integral
             (linepath(Cx a - ii * Cx Th,Cx a + ii * Cx Th))
             (ef_integrand x) +
            path_integral
             (linepath(Cx a + ii * Cx Th,Cx(&9 / &20) + ii * Cx Th))
             (ef_integrand x)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `!u. &9 / &20 <= u /\ u <= &2
        ==> ~(rh_zeta_continuation(Cx u - ii * Cx Th) = Cx(&0))`
  ASSUME_TAC THENL [ASM_SIMP_TAC[VK_HEIGHT_SYM]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!z. &0 < Re z /\
        (Re z < &1 / &2 \/ &1 < Re z \/
         abs(Im z) = Th /\ &9 / &20 <= Re z /\ Re z <= &2)
        ==> ef_integrand x complex_differentiable at z`
  (LABEL_TAC "diff") THENL
   [X_GEN_TAC `z:complex` THEN STRIP_TAC THEN
    MATCH_MP_TAC EF_INTEGRAND_DIFFERENTIABLE THEN ASM_REWRITE_TAC[] THEN
    (CONJ_TAC THENL
      [DISCH_THEN SUBST_ALL_TAC THEN
       RULE_ASSUM_TAC(REWRITE_RULE[RE_CX; IM_CX]) THEN ASM_REAL_ARITH_TAC;
       ALL_TAC]) THENL
     [MATCH_MP_TAC EF_ZETA_NONZERO_LEFT THEN ASM_REAL_ARITH_TAC;
      MATCH_MP_TAC RH_PRIMES_ZETA_XI_NONZERO THEN ASM_REAL_ARITH_TAC;
      SUBGOAL_THEN
       `z = Cx(Re z) + ii * Cx Th \/ z = Cx(Re z) - ii * Cx Th`
      MP_TAC THENL
       [REWRITE_TAC[COMPLEX_EQ; RE_ADD; IM_ADD; RE_SUB; IM_SUB; RE_CX; IM_CX;
                    RE_MUL_II; IM_MUL_II] THEN
        ASM_REAL_ARITH_TAC;
        DISCH_THEN(DISJ_CASES_THEN SUBST1_TAC) THEN ASM_SIMP_TAC[]]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ef_integrand x holomorphic_on {s | Re s > &1} /\
    ef_integrand x holomorphic_on
      ({s | Re s > &0} INTER {s | Re s < &1 / &2})`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[HOLOMORPHIC_ON_DIFFERENTIABLE; IN_INTER; IN_ELIM_THM;
                real_gt] THEN
    CONJ_TAC THEN X_GEN_TAC `z:complex` THEN STRIP_TAC THEN
    MATCH_MP_TAC COMPLEX_DIFFERENTIABLE_AT_WITHIN THEN
    USE_THEN "diff" MATCH_MP_TAC THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!p q. abs(Im p) = Th /\ Im q = Im p /\
          &9 / &20 <= Re p /\ Re p <= &2 /\ &9 / &20 <= Re q /\ Re q <= &2 \/
          Re p = &9 / &20 /\ Re q = &9 / &20
          ==> ef_integrand x continuous_on segment[p,q]`
  (LABEL_TAC "cont") THENL
   [REPEAT GEN_TAC THEN DISCH_TAC THEN
    MATCH_MP_TAC CONTINUOUS_AT_IMP_CONTINUOUS_ON THEN
    X_GEN_TAC `z:complex` THEN
    DISCH_THEN(MP_TAC o MATCH_MP SEGMENT_COMPONENTS) THEN DISCH_TAC THEN
    MATCH_MP_TAC COMPLEX_DIFFERENTIABLE_IMP_CONTINUOUS_AT THEN
    USE_THEN "diff" MATCH_MP_TAC THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`ef_integrand x`; `{s | Re s > &1}`; `c:real`; `&2`; `Th:real`]
   RECTANGLE_SHIFT) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[CONVEX_HALFSPACE_RE_GT] THEN
    REWRITE_TAC[SUBSET; IN_ELIM_THM; real_gt] THEN
    REPEAT CONJ_TAC THEN X_GEN_TAC `z:complex` THEN
    DISCH_THEN(MP_TAC o CONJUNCT1 o MATCH_MP SEGMENT_COMPONENTS) THEN
    REWRITE_TAC[RE_ADD; RE_SUB; RE_CX; RE_MUL_II; IM_CX] THEN
    ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`ef_integrand x`; `{s | Re s > &0} INTER {s | Re s < &1 / &2}`;
    `&9 / &20`; `a:real`; `Th:real`]
   RECTANGLE_SHIFT) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[CONVEX_INTER; CONVEX_HALFSPACE_RE_GT;
                 CONVEX_HALFSPACE_RE_LT] THEN
    REWRITE_TAC[SUBSET; IN_INTER; IN_ELIM_THM; real_gt] THEN
    REPEAT CONJ_TAC THEN X_GEN_TAC `z:complex` THEN
    DISCH_THEN(MP_TAC o CONJUNCT1 o MATCH_MP SEGMENT_COMPONENTS) THEN
    REWRITE_TAC[RE_ADD; RE_SUB; RE_CX; RE_MUL_II; IM_CX] THEN
    ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(BETA_RULE(ISPECL
   [`2`; `&12`; `rh_zeta_continuation`; `&1`; `\s. Cx x cpow s / s`;
    `Th:real`] VK_LD_RESIDUES)) THEN
  ASM_SIMP_TAC[VK_XI_ADMISSIBLE; VK_XI_ZERO_HALF; PERRON_SHARP_HOLOMORPHIC;
               GSYM EF_INTEGRAND; GSYM VK_XI_ORDER; CPOW_N; CX_INJ;
               REAL_LT_IMP_NZ; COMPLEX_POW_1; COMPLEX_DIV_1;
               COMPLEX_MUL_LID] THEN
  DISCH_THEN(MP_TAC o CONJUNCT2 o CONJUNCT2 o CONJUNCT2 o CONJUNCT2 o
    REWRITE_RULE[CX_NEG; COMPLEX_MUL_RNEG; GSYM complex_sub] o
    MATCH_MP VK_RECTANGLE_SIDES) THEN
  MP_TAC(ISPECL
   [`ef_integrand x`; `Cx(&9 / &20) - ii * Cx Th`; `Cx(&2) - ii * Cx Th`;
    `Cx c - ii * Cx Th`] PATH_INTEGRAL_SPLIT_LINEPATH) THEN
  ANTS_TAC THENL
   [CONJ_TAC THENL
     [USE_THEN "cont" MATCH_MP_TAC THEN DISJ1_TAC THEN
      REWRITE_TAC[RE_SUB; IM_SUB; RE_CX; IM_CX; RE_MUL_II; IM_MUL_II] THEN
      ASM_REAL_ARITH_TAC;
      SIMP_TAC[SEGMENT_HORIZONTAL; GSYM RE_DEF; GSYM IM_DEF; RE_SUB; IM_SUB;
               RE_CX; IM_CX; RE_MUL_II; IM_MUL_II] THEN
      ASM_REAL_ARITH_TAC];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`ef_integrand x`; `Cx(&2) + ii * Cx Th`; `Cx(&9 / &20) + ii * Cx Th`;
    `Cx c + ii * Cx Th`] PATH_INTEGRAL_SPLIT_LINEPATH) THEN
  ANTS_TAC THENL
   [CONJ_TAC THENL
     [USE_THEN "cont" MATCH_MP_TAC THEN DISJ1_TAC THEN
      REWRITE_TAC[RE_ADD; IM_ADD; RE_CX; IM_CX; RE_MUL_II; IM_MUL_II] THEN
      ASM_REAL_ARITH_TAC;
      SIMP_TAC[SEGMENT_HORIZONTAL; GSYM RE_DEF; GSYM IM_DEF; RE_ADD; IM_ADD;
               RE_CX; IM_CX; RE_MUL_II; IM_MUL_II] THEN
      ASM_REAL_ARITH_TAC];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`ef_integrand x`; `Cx(&9 / &20) - ii * Cx Th`;
    `Cx(&9 / &20) + ii * Cx Th`] PATH_INTEGRAL_REVERSE_LINEPATH) THEN
  ANTS_TAC THENL
   [USE_THEN "cont" MATCH_MP_TAC THEN DISJ2_TAC THEN
    REWRITE_TAC[RE_ADD; RE_SUB; RE_CX; RE_MUL_II; IM_CX] THEN
    REAL_ARITH_TAC;
    ALL_TAC] THEN
  SPEC_TAC
   (`vsum {z | rh_zeta_continuation z = Cx(&0) /\ &0 < Re z /\
               abs(Im z) < Th}
          (\z. Cx(&(rh_primes_zeta_order z)) * Cx x cpow z / z)`,
    `S:complex`) THEN
  GEN_TAC THEN CONV_TAC COMPLEX_RING);;

(* ------------------------------------------------------------------------- *)
(* A segment of a horizontal line. Let x >= 1, |t| >= 1 and                  *)
(* 0 < u, v <= b <= 2, and let Z have no zero and |L| <= B at the points     *)
(* w + i t with w between u and v. A point s of the segment from u + i t to  *)
(* v + i t is such a point (SEGMENT_COMPONENTS of Sieve/perron.ml of HOL     *)
(* Light); there G is continuous, |s - 1| >= |t| >= 1/2 and |s| >= |t|, so   *)
(* that |G(s)| <= (B + 2) exp(b log x) / |t| (EF_INTEGRAND_BOUND). The       *)
(* segment has a length of at most 2 (SIDE_INTEGRAL_BOUND of                 *)
(* Sieve/perron.ml).                                                         *)
(* ------------------------------------------------------------------------- *)

let EF_HORIZONTAL = prove
 (`!x u v t b B.
        &1 <= x /\ &1 <= abs t /\ &0 < u /\ u <= b /\ &0 < v /\ v <= b /\
        b <= &2 /\
        (!w. u <= w /\ w <= v \/ v <= w /\ w <= u
             ==> ~(rh_zeta_continuation(Cx w + ii * Cx t) = Cx(&0)) /\
                 norm(rh_primes_zeta_xi_ld(Cx w + ii * Cx t)) <= B)
        ==> norm(path_integral (linepath(Cx u + ii * Cx t,Cx v + ii * Cx t))
                               (ef_integrand x))
            <= &2 * (B + &2) * exp(b * log x) / abs t`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!s. s IN segment[Cx u + ii * Cx t,Cx v + ii * Cx t]
        ==> &0 < Re s /\ Re s <= b /\ Im s = t /\
            ~(rh_zeta_continuation s = Cx(&0)) /\
            norm(rh_primes_zeta_xi_ld s) <= B`
  (LABEL_TAC "seg") THENL
   [X_GEN_TAC `s:complex` THEN
    DISCH_THEN(MP_TAC o MATCH_MP SEGMENT_COMPONENTS) THEN
    REWRITE_TAC[RE_ADD; IM_ADD; RE_CX; IM_CX; RE_MUL_II; IM_MUL_II] THEN
    DISCH_TAC THEN
    SUBGOAL_THEN
     `(u <= Re s /\ Re s <= v \/ v <= Re s /\ Re s <= u) /\ Im s = t`
    (CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC) THENL
     [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    SUBGOAL_THEN `s = Cx(Re s) + ii * Cx t` ASSUME_TAC THENL
     [ASM_REWRITE_TAC[COMPLEX_EQ; RE_ADD; IM_ADD; RE_CX; IM_CX; RE_MUL_II;
                      IM_MUL_II] THEN
      REAL_ARITH_TAC;
      ALL_TAC] THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `Re s` o check (is_forall o concl)) THEN
    ASM_REWRITE_TAC[] THEN FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN
    SIMP_TAC[] THEN DISCH_TAC THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 <= B` ASSUME_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o SPEC `u:real`) THEN
    REWRITE_TAC[REAL_LE_REFL; REAL_LE_TOTAL] THEN
    MESON_TAC[NORM_POS_LE; REAL_LE_TRANS];
    ALL_TAC] THEN
  MATCH_MP_TAC SIDE_INTEGRAL_BOUND THEN
  EXISTS_TAC `(B + &2) * exp(b * log x) / abs t` THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC PATH_INTEGRABLE_CONTINUOUS_LINEPATH THEN
    MATCH_MP_TAC CONTINUOUS_AT_IMP_CONTINUOUS_ON THEN
    X_GEN_TAC `s:complex` THEN DISCH_TAC THEN
    MATCH_MP_TAC COMPLEX_DIFFERENTIABLE_IMP_CONTINUOUS_AT THEN
    MATCH_MP_TAC EF_INTEGRAND_DIFFERENTIABLE THEN
    REMOVE_THEN "seg" (MP_TAC o SPEC `s:complex`) THEN ASM_REWRITE_TAC[] THEN
    STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MP_TAC o AP_TERM `Im`) THEN ASM_REWRITE_TAC[IM_CX] THEN
    ASM_REAL_ARITH_TAC;
    MATCH_MP_TAC REAL_LE_MUL THEN
    CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    MATCH_MP_TAC REAL_LE_DIV THEN REWRITE_TAC[REAL_EXP_POS_LE; REAL_ABS_POS];
    X_GEN_TAC `s:complex` THEN DISCH_TAC THEN
    REMOVE_THEN "seg" (MP_TAC o SPEC `s:complex`) THEN ASM_REWRITE_TAC[] THEN
    STRIP_TAC THEN MATCH_MP_TAC EF_INTEGRAND_BOUND THEN ASM_REWRITE_TAC[] THEN
    CONJ_TAC THENL
     [MP_TAC(SPEC `s - Cx(&1)` COMPLEX_NORM_GE_RE_IM) THEN
      ASM_REWRITE_TAC[IM_SUB; IM_CX; REAL_SUB_RZERO] THEN ASM_REAL_ARITH_TAC;
      CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
      MP_TAC(SPEC `s:complex` COMPLEX_NORM_GE_RE_IM) THEN
      ASM_REWRITE_TAC[] THEN REAL_ARITH_TAC];
    REWRITE_TAC[COMPLEX_RING `(v + i) - (u + i) = v - u:complex`; GSYM CX_SUB;
                COMPLEX_NORM_CX] THEN
    MATCH_MP_TAC REAL_LE_TRANS THEN
    EXISTS_TAC `((B + &2) * exp(b * log x) / abs t) * &2` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC REAL_LE_LMUL THEN CONJ_TAC THENL
       [MATCH_MP_TAC REAL_LE_MUL THEN
        CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
        MATCH_MP_TAC REAL_LE_DIV THEN
        REWRITE_TAC[REAL_EXP_POS_LE; REAL_ABS_POS];
        ASM_REAL_ARITH_TAC];
      REAL_ARITH_TAC]]);;

(* ------------------------------------------------------------------------- *)
(* The left side, on the line Re s = a with 0 < a <= 9/20, for x >= 1 and    *)
(* Th >= 1. Let C be the constant of EF_LOGDERIV_STRIP,                      *)
(* E = exp(a log x) and l = log(Th + 2) >= 1/2. At a point s = a + i t,      *)
(* |s - 1| >= 1/2 and |L(s)| <= C log(|t| + 2), so that                      *)
(*     |G(s)| <= (C log(|t| + 2) + 2) E / d   if 0 < d <= |s|                *)
(* (EF_INTEGRAND_BOUND), and G is continuous on the line, where Z has no     *)
(* zero. The segment from a - i Th to a + i Th is cut at the points a - i    *)
(* and a + i (SEGMENT_VERTICAL of Multivariate/degree.ml,                    *)
(* PATH_INTEGRAL_SPLIT_LINEPATH).                                            *)
(* - From a - i to a + i: |s| >= a and log(|t| + 2) <= log 3 <= 2, so        *)
(*   |G| <= (2 C + 2) E / a, on a segment of the length 2.                   *)
(* - From a + i to a + i Th, and from a - i Th to a - i: |s| >= |t| >= 1,    *)
(*   so |G(s)| |t| <= (C l + 2) E, and the integral is at most               *)
(*   (C l + 2) E log Th (LF_VERTICAL_LOG_BOUND of                            *)
(*   Extras/zeta_logderiv_reflection.ml).                                    *)
(* Together this is at most (4 C + 8) E (1/a + l^2), as log Th <= l and      *)
(* 2 l <= 4 l^2.                                                             *)
(* ------------------------------------------------------------------------- *)

let EF_LEFT_SIDE = prove
 (`?C. &0 <= C /\
       !x a Th. &1 <= x /\ &0 < a /\ a <= &9 / &20 /\ &1 <= Th
                ==> norm(path_integral
                          (linepath(Cx a - ii * Cx Th,Cx a + ii * Cx Th))
                          (ef_integrand x))
                    <= C * exp(a * log x) * (inv a + log(Th + &2) pow 2)`,
  X_CHOOSE_THEN `C3:real` STRIP_ASSUME_TAC EF_LOGDERIV_STRIP THEN
  EXISTS_TAC `&4 * C3 + &8` THEN
  CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`x:real`; `a:real`; `Th:real`] THEN STRIP_TAC THEN
  SUBGOAL_THEN `Cx a - ii * Cx Th = Cx a + ii * Cx(--Th)` SUBST1_TAC THENL
   [REWRITE_TAC[CX_NEG] THEN CONV_TAC COMPLEX_RING; ALL_TAC] THEN
  ABBREV_TAC `E = exp(a * log x)` THEN
  ABBREV_TAC `L = log(Th + &2)` THEN
  SUBGOAL_THEN
   `&0 <= E /\ &1 / &2 <= L /\ &0 <= log Th /\ log Th <= L /\
    log(&3) <= &2 /\ &0 < inv a`
  STRIP_ASSUME_TAC THENL
   [MAP_EVERY EXPAND_TAC ["E"; "L"] THEN REWRITE_TAC[REAL_EXP_POS_LE] THEN
    REPEAT CONJ_TAC THENL
     [TRANS_TAC REAL_LE_TRANS `log(&2)` THEN REWRITE_TAC[LOG_2_BOUNDS] THEN
      MATCH_MP_TAC LOG_MONO_LE_IMP THEN ASM_REAL_ARITH_TAC;
      MATCH_MP_TAC LOG_POS THEN ASM_REWRITE_TAC[];
      MATCH_MP_TAC LOG_MONO_LE_IMP THEN ASM_REAL_ARITH_TAC;
      MP_TAC(SPEC `&2` LOG_LE) THEN CONV_TAC REAL_RAT_REDUCE_CONV THEN
      REWRITE_TAC[];
      MATCH_MP_TAC REAL_LT_INV THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!t d. &0 < d /\ d <= norm(Cx a + ii * Cx t)
          ==> norm(ef_integrand x (Cx a + ii * Cx t))
              <= (C3 * log(abs t + &2) + &2) * E / d`
  (LABEL_TAC "pt") THENL
   [REPEAT STRIP_TAC THEN EXPAND_TAC "E" THEN
    MATCH_MP_TAC EF_INTEGRAND_BOUND THEN
    ASM_REWRITE_TAC[RE_ADD; RE_CX; RE_MUL_II; IM_CX; REAL_NEG_0;
                    REAL_ADD_RID; REAL_LE_REFL] THEN
    CONJ_TAC THENL
     [MP_TAC(SPEC `(Cx a + ii * Cx t) - Cx(&1)` COMPLEX_NORM_GE_RE_IM) THEN
      REWRITE_TAC[RE_SUB; RE_ADD; RE_CX; RE_MUL_II; IM_CX] THEN
      ASM_REAL_ARITH_TAC;
      FIRST_X_ASSUM(MP_TAC o SPEC `Cx a + ii * Cx t`) THEN
      REWRITE_TAC[RE_ADD; IM_ADD; RE_CX; IM_CX; RE_MUL_II; IM_MUL_II;
                  REAL_NEG_0; REAL_ADD_RID; REAL_ADD_LID] THEN
      DISCH_THEN MATCH_MP_TAC THEN ASM_REAL_ARITH_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!p q. ef_integrand x continuous_on
          segment[Cx a + ii * Cx p,Cx a + ii * Cx q]`
  (LABEL_TAC "cont") THENL
   [REPEAT GEN_TAC THEN MATCH_MP_TAC CONTINUOUS_AT_IMP_CONTINUOUS_ON THEN
    X_GEN_TAC `z:complex` THEN
    DISCH_THEN(MP_TAC o CONJUNCT1 o MATCH_MP SEGMENT_COMPONENTS) THEN
    REWRITE_TAC[RE_ADD; RE_CX; RE_MUL_II; IM_CX] THEN DISCH_TAC THEN
    MATCH_MP_TAC COMPLEX_DIFFERENTIABLE_IMP_CONTINUOUS_AT THEN
    MATCH_MP_TAC EF_INTEGRAND_DIFFERENTIABLE THEN REPEAT CONJ_TAC THENL
     [ASM_REAL_ARITH_TAC;
      DISCH_THEN SUBST_ALL_TAC THEN
      RULE_ASSUM_TAC(REWRITE_RULE[RE_CX]) THEN ASM_REAL_ARITH_TAC;
      MATCH_MP_TAC EF_ZETA_NONZERO_LEFT THEN ASM_REAL_ARITH_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 <= C3 * L /\ &0 <= (C3 * L + &2) * E` STRIP_ASSUME_TAC THENL
   [MATCH_MP_TAC(TAUT `p /\ (p ==> q) ==> p /\ q`) THEN CONJ_TAC THENL
     [MATCH_MP_TAC REAL_LE_MUL THEN ASM_REAL_ARITH_TAC;
      DISCH_TAC THEN MATCH_MP_TAC REAL_LE_MUL THEN ASM_REAL_ARITH_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!c d. &0 < c * d /\ abs c <= Th /\ abs d <= Th /\
          (&1 <= c /\ &1 <= d \/ c <= -- &1 /\ d <= -- &1)
          ==> norm(path_integral
                    (linepath(Cx a + ii * Cx c,Cx a + ii * Cx d))
                    (ef_integrand x))
              <= ((C3 * L + &2) * E) * abs(log(d / c))`
  (LABEL_TAC "outer") THENL
   [REPEAT GEN_TAC THEN
    DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
    MP_TAC(ISPECL
     [`ef_integrand x`;
      `path_integral (linepath(Cx a + ii * Cx c,Cx a + ii * Cx d))
                     (ef_integrand x)`;
      `a:real`; `c:real`; `d:real`; `(C3 * L + &2) * E`]
     LF_VERTICAL_LOG_BOUND) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN CONJ_TAC THENL
     [MATCH_MP_TAC HAS_PATH_INTEGRAL_INTEGRAL THEN
      MATCH_MP_TAC PATH_INTEGRABLE_CONTINUOUS_LINEPATH THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    X_GEN_TAC `t:real` THEN DISCH_TAC THEN
    SUBGOAL_THEN `&1 <= abs t /\ abs t <= Th` STRIP_ASSUME_TAC THENL
     [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    USE_THEN "pt" (MP_TAC o SPECL [`t:real`; `abs(t:real)`]) THEN
    ANTS_TAC THENL
     [CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
      MP_TAC(SPEC `Cx a + ii * Cx t` COMPLEX_NORM_GE_RE_IM) THEN
      REWRITE_TAC[IM_ADD; IM_CX; IM_MUL_II; RE_CX] THEN REAL_ARITH_TAC;
      DISCH_TAC] THEN
    MATCH_MP_TAC REAL_LE_TRANS THEN
    EXISTS_TAC
     `((C3 * log(abs t + &2) + &2) * E / abs t) * abs t` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC REAL_LE_RMUL THEN ASM_REWRITE_TAC[REAL_ABS_POS];
      ALL_TAC] THEN
    REWRITE_TAC[GSYM REAL_MUL_ASSOC] THEN
    ASM_SIMP_TAC[REAL_DIV_RMUL; REAL_ARITH `&1 <= x ==> ~(x = &0)`] THEN
    REWRITE_TAC[REAL_MUL_ASSOC] THEN
    MATCH_MP_TAC REAL_LE_RMUL THEN ASM_REWRITE_TAC[REAL_LE_RADD] THEN
    MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REWRITE_TAC[] THEN
    EXPAND_TAC "L" THEN MATCH_MP_TAC LOG_MONO_LE_IMP THEN
    ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`ef_integrand x`; `Cx a + ii * Cx(--Th)`; `Cx a + ii * Cx Th`;
    `Cx a + ii * Cx(-- &1)`] PATH_INTEGRAL_SPLIT_LINEPATH) THEN
  MP_TAC(ISPECL
   [`ef_integrand x`; `Cx a + ii * Cx(-- &1)`; `Cx a + ii * Cx Th`;
    `Cx a + ii * Cx(&1)`] PATH_INTEGRAL_SPLIT_LINEPATH) THEN
  ASM_SIMP_TAC[SEGMENT_VERTICAL; GSYM RE_DEF; GSYM IM_DEF; RE_ADD; IM_ADD;
               RE_CX; IM_CX; RE_MUL_II; IM_MUL_II] THEN
  ANTS_TAC THENL [ASM_REAL_ARITH_TAC; DISCH_THEN SUBST1_TAC] THEN
  ANTS_TAC THENL [ASM_REAL_ARITH_TAC; DISCH_THEN SUBST1_TAC] THEN
  MATCH_MP_TAC(NORM_ARITH
   `!a b c:complex.
        norm a + norm b + norm c <= r ==> norm(a + b + c) <= r`) THEN
  USE_THEN "outer" (MP_TAC o SPECL [`--(Th:real)`; `-- &1`]) THEN
  ANTS_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  USE_THEN "outer" (MP_TAC o SPECL [`&1`; `Th:real`]) THEN
  ANTS_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `-- &1 / --Th = inv Th` SUBST1_TAC THENL
   [REWRITE_TAC[real_div; REAL_INV_NEG; REAL_MUL_LNEG; REAL_MUL_RNEG;
                REAL_NEG_NEG; REAL_MUL_LID];
    ALL_TAC] THEN
  SUBGOAL_THEN `log(inv Th) = --log Th` SUBST1_TAC THENL
   [MATCH_MP_TAC LOG_INV THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  REWRITE_TAC[REAL_DIV_1; REAL_ABS_NEG] THEN
  SUBGOAL_THEN
   `norm(path_integral
          (linepath(Cx a + ii * Cx(-- &1),Cx a + ii * Cx(&1)))
          (ef_integrand x))
    <= ((C3 * &2 + &2) * E / a) * &2`
  MP_TAC THENL
   [MATCH_MP_TAC SIDE_INTEGRAL_BOUND THEN
    EXISTS_TAC `(C3 * &2 + &2) * E / a` THEN REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC PATH_INTEGRABLE_CONTINUOUS_LINEPATH THEN
      ASM_REWRITE_TAC[];
      MATCH_MP_TAC REAL_LE_MUL THEN
      CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
      MATCH_MP_TAC REAL_LE_DIV THEN ASM_REAL_ARITH_TAC;
      X_GEN_TAC `s:complex` THEN
      DISCH_THEN(MP_TAC o MATCH_MP SEGMENT_COMPONENTS) THEN
      REWRITE_TAC[RE_ADD; IM_ADD; RE_CX; IM_CX; RE_MUL_II; IM_MUL_II] THEN
      DISCH_TAC THEN
      SUBGOAL_THEN `s = Cx a + ii * Cx(Im s) /\ abs(Im s) <= &1`
      STRIP_ASSUME_TAC THENL
       [REWRITE_TAC[COMPLEX_EQ; RE_ADD; IM_ADD; RE_CX; IM_CX; RE_MUL_II;
                    IM_MUL_II] THEN
        ASM_REAL_ARITH_TAC;
        ALL_TAC] THEN
      USE_THEN "pt" (MP_TAC o SPECL [`Im s`; `a:real`]) THEN
      FIRST_X_ASSUM(SUBST1_TAC o SYM o check (is_eq o concl)) THEN
      ANTS_TAC THENL
       [ASM_REWRITE_TAC[] THEN
        MP_TAC(SPEC `s:complex` COMPLEX_NORM_GE_RE_IM) THEN
        ASM_REAL_ARITH_TAC;
        ALL_TAC] THEN
      MATCH_MP_TAC(REAL_ARITH `b <= c ==> a <= b ==> a <= c`) THEN
      REWRITE_TAC[real_div; REAL_MUL_ASSOC] THEN
      MATCH_MP_TAC REAL_LE_RMUL THEN
      CONJ_TAC THENL [ALL_TAC; ASM_REAL_ARITH_TAC] THEN
      MATCH_MP_TAC REAL_LE_RMUL THEN ASM_REWRITE_TAC[REAL_LE_RADD] THEN
      MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REWRITE_TAC[] THEN
      TRANS_TAC REAL_LE_TRANS `log(&3)` THEN ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC LOG_MONO_LE_IMP THEN ASM_REAL_ARITH_TAC;
      REWRITE_TAC[COMPLEX_RING
                   `(a + ii * p) - (a + ii * q) = ii * (p - q)`;
                  COMPLEX_NORM_MUL; COMPLEX_NORM_II; GSYM CX_SUB;
                  COMPLEX_NORM_CX] THEN
      REAL_ARITH_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `&0 <= E * (L * (&2 * L - &1)) /\ &0 <= C3 * (E * (L * L)) /\
    &0 <= E * inv a /\
    &0 <= ((C3 * L + &2) * E) * (L - abs(log Th))`
  MP_TAC THENL
   [REPEAT CONJ_TAC THEN
    REPEAT(MATCH_MP_TAC REAL_LE_MUL THEN CONJ_TAC) THEN
    ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  REAL_ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* The two abscissas. Let x >= 2; then log x >= log 2 >= 1/2 (LOG_2_BOUNDS   *)
(* of Examples/mangoldt.ml of HOL Light), so that 0 < 1/(2 log x) <= 1 and   *)
(* 0 < 1/(8 log x) <= 1/4. The powers of x are written exp(u log x). With    *)
(* c = 1 + 1/(2 log x), c log x = log x + 1/2, so x^c = x exp(1/2) <= 2 x;   *)
(* with a = 1/(8 log x), a log x = 1/8, so x^a = exp(1/8) <= 2               *)
(* (REAL_EXP_BOUND_LEMMA); and sqrt x <= x.                                  *)
(* ------------------------------------------------------------------------- *)

let EF_ABSCISSAS = prove
 (`!x. &2 <= x
       ==> &1 / &2 <= log x /\
           &0 < inv(&2 * log x) /\ inv(&2 * log x) <= &1 /\
           &0 < inv(&8 * log x) /\ inv(&8 * log x) <= &1 / &4 /\
           exp((&1 + inv(&2 * log x)) * log x) <= &2 * x /\
           exp(inv(&8 * log x) * log x) <= &2 /\
           exp(&1 / &2 * log x) <= x`,
  GEN_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN `&1 / &2 <= log x` ASSUME_TAC THENL
   [TRANS_TAC REAL_LE_TRANS `log(&2)` THEN REWRITE_TAC[LOG_2_BOUNDS] THEN
    MATCH_MP_TAC LOG_MONO_LE_IMP THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 < x /\ exp(log x) = x` STRIP_ASSUME_TAC THENL
   [MATCH_MP_TAC(TAUT `p /\ (p ==> q) ==> p /\ q`) THEN
    SIMP_TAC[EXP_LOG] THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC REAL_LT_INV THEN ASM_REAL_ARITH_TAC;
    MATCH_MP_TAC REAL_INV_LE_1 THEN ASM_REAL_ARITH_TAC;
    MATCH_MP_TAC REAL_LT_INV THEN ASM_REAL_ARITH_TAC;
    TRANS_TAC REAL_LE_TRANS `inv(&4)` THEN CONJ_TAC THENL
     [MATCH_MP_TAC REAL_LE_INV2 THEN ASM_REAL_ARITH_TAC;
      CONV_TAC REAL_RAT_REDUCE_CONV];
    SUBGOAL_THEN `(&1 + inv(&2 * log x)) * log x = log x + &1 / &2`
    SUBST1_TAC THENL
     [UNDISCH_TAC `&1 / &2 <= log x` THEN CONV_TAC REAL_FIELD; ALL_TAC] THEN
    ASM_REWRITE_TAC[REAL_EXP_ADD] THEN
    MP_TAC(SPEC `&1 / &2` REAL_EXP_BOUND_LEMMA) THEN
    CONV_TAC REAL_RAT_REDUCE_CONV THEN REWRITE_TAC[] THEN DISCH_TAC THEN
    GEN_REWRITE_TAC RAND_CONV [REAL_MUL_SYM] THEN
    MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REAL_ARITH_TAC;
    SUBGOAL_THEN `inv(&8 * log x) * log x = &1 / &8` SUBST1_TAC THENL
     [UNDISCH_TAC `&1 / &2 <= log x` THEN CONV_TAC REAL_FIELD; ALL_TAC] THEN
    MP_TAC(SPEC `&1 / &8` REAL_EXP_BOUND_LEMMA) THEN
    CONV_TAC REAL_RAT_REDUCE_CONV THEN REAL_ARITH_TAC;
    FIRST_ASSUM(fun th ->
      GEN_REWRITE_TAC RAND_CONV [SYM th]) THEN
    REWRITE_TAC[REAL_EXP_MONO_LE] THEN ASM_REAL_ARITH_TAC]);;

(* ------------------------------------------------------------------------- *)
(* The right side, on the line Re s = c = 1 + 1/(2 log x), for x >= 2 and    *)
(* Th >= 4. On that line 1/(s - 1) - L(s) is the Dirichlet series of         *)
(* Lambda (VK_XI_LD_DSERIES of Extras/von_koch_contour.ml), so G is the      *)
(* integrand of PERRON_SHARP_MANGOLDT of Extras/perron_sharp_kernel.ml for   *)
(* the sequence Lambda, and 2 c <= 4 <= Th. Its bound,                       *)
(*     C1 (x^c / ((c - 1) Th) + x log^2 x / Th + log x),                     *)
(* is at most 9 |C1| (x log^2 x / Th + log x): 1/(c - 1) = 2 log x,          *)
(* x^c <= 2 x (EF_ABSCISSAS) and log x <= 2 log^2 x.                         *)
(* ------------------------------------------------------------------------- *)

let EF_RIGHT_SIDE = prove
 (`?C. &0 <= C /\
       !x Th. &2 <= x /\ &4 <= Th
              ==> norm(path_integral
                        (linepath(Cx(&1 + inv(&2 * log x)) - ii * Cx Th,
                                  Cx(&1 + inv(&2 * log x)) + ii * Cx Th))
                        (ef_integrand x) -
                       Cx(&2) * Cx pi * ii *
                       Cx(sum {n | 1 <= n /\ &n <= x} mangoldt))
                  <= C * (x / Th * log x pow 2 + log x)`,
  X_CHOOSE_TAC `C1:real` PERRON_SHARP_MANGOLDT THEN
  EXISTS_TAC `abs C1 * &9` THEN
  CONJ_TAC THENL [REAL_ARITH_TAC; ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`x:real`; `Th:real`] THEN STRIP_TAC THEN
  MP_TAC(SPEC `x:real` EF_ABSCISSAS) THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  ABBREV_TAC `c = &1 + inv(&2 * log x)` THEN
  SUBGOAL_THEN `&1 < c /\ c <= &2 /\ c - &1 = inv(&2 * log x)`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "c" THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o
    SPECL [`\n. Cx(mangoldt n)`; `x:real`; `c:real`; `Th:real`] o
    check (is_forall o concl)) THEN
  ASM_REWRITE_TAC[COMPLEX_NORM_CX; VSUM_CX] THEN ANTS_TAC THENL
   [CONJ_TAC THENL
     [GEN_TAC THEN DISCH_TAC THEN
      MATCH_MP_TAC(REAL_ARITH `&0 <= x ==> abs x <= x`) THEN
      REWRITE_TAC[MANGOLDT_POS_LE];
      ASM_REAL_ARITH_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `path_integral (linepath(Cx c - ii * Cx Th,Cx c + ii * Cx Th))
                  (\s. dseries (\n. Cx(mangoldt n)) s * Cx x cpow s / s) =
    path_integral (linepath(Cx c - ii * Cx Th,Cx c + ii * Cx Th))
                  (ef_integrand x)`
  SUBST1_TAC THENL
   [MATCH_MP_TAC PATH_INTEGRAL_EQ THEN REWRITE_TAC[PATH_IMAGE_LINEPATH] THEN
    X_GEN_TAC `s:complex` THEN
    DISCH_THEN(MP_TAC o CONJUNCT1 o MATCH_MP SEGMENT_COMPONENTS) THEN
    REWRITE_TAC[RE_ADD; RE_SUB; RE_CX; RE_MUL_II; IM_CX] THEN DISCH_TAC THEN
    REWRITE_TAC[ef_integrand; rh_primes_zeta_xi_ld] THEN
    AP_THM_TAC THEN AP_TERM_TAC THEN CONV_TAC SYM_CONV THEN
    MATCH_MP_TAC VK_XI_LD_DSERIES THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  MATCH_MP_TAC(REAL_ARITH `b <= c ==> a <= b ==> a <= c`) THEN
  SUBGOAL_THEN `&0 < x` ASSUME_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  ASM_SIMP_TAC[rpow; real_div; REAL_INV_MUL; REAL_INV_INV] THEN
  ABBREV_TAC `E = exp(c * log x)` THEN
  SUBGOAL_THEN `&0 <= E /\ &0 <= inv Th` STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "E" THEN REWRITE_TAC[REAL_EXP_POS_LE; REAL_LE_INV_EQ] THEN
    ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `&0 <= (&2 * x - E) * (log x * inv Th) /\
    &0 <= (x * inv Th) * (log x * (&2 * log x - &1)) /\
    &0 <= E * (log x * inv Th) /\
    &0 <= (x * inv Th) * (log x * log x)`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THEN
    REPEAT(MATCH_MP_TAC REAL_LE_MUL THEN CONJ_TAC) THEN
    ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `&0 <= (abs C1 - C1) *
          (E * (&2 * log x) * inv Th + x * log x pow 2 * inv Th + log x) /\
    &0 <= abs C1 *
          (&9 * (x * inv Th * log x pow 2 + log x) -
           (E * (&2 * log x) * inv Th + x * log x pow 2 * inv Th + log x))`
  MP_TAC THENL
   [CONJ_TAC THEN MATCH_MP_TAC REAL_LE_MUL THEN CONJ_TAC THEN
    ASM_REAL_ARITH_TAC;
    REAL_ARITH_TAC]);;

(* ------------------------------------------------------------------------- *)
(* The formula at a height Th >= 4 without zeros, for x >= 2.                *)
(* EF_TWO_PI_NORM: |w| <= |2 pi i w|.                                        *)
(* EF_CUT_HEIGHT. Let Z have no zero and |L| <= B on the segment from        *)
(* 9/20 + i Th to 2 + i Th, let c and a be the abscissas of EF_ABSCISSAS     *)
(* and l = log(Th + 2), and let CR, C3 and CL be the constants of            *)
(* EF_RIGHT_SIDE, EF_LOGDERIV_STRIP and EF_LEFT_SIDE.                        *)
(* - At the points w + i t with a <= w <= c and |t| = Th, Z has no zero and  *)
(*   |L| <= B + C3 l: for w <= 9/20 by EF_ZETA_NONZERO_LEFT and              *)
(*   EF_LOGDERIV_STRIP, for w >= 9/20 by the hypothesis, and for t = -Th as  *)
(*   for t = Th (VK_HEIGHT_SYM of Extras/von_koch_contour.ml).               *)
(* - So the integral of G over a segment of one of the lines Im s = Th and   *)
(*   Im s = -Th between two points with real parts in [a, c] is at most      *)
(*   2 (B + C3 l + 2) x^c / Th <= 4 (B + C3 l + 2) x / Th (EF_HORIZONTAL):   *)
(*   the four horizontal integrals of EF_CONTOUR.                            *)
(* - The left side is at most 2 CL (8 log x + l^2) (EF_LEFT_SIDE, with       *)
(*   1/a = 8 log x and x^a <= 2), and the right side is 2 pi i psi(x) up to  *)
(*   CR (x log^2 x / Th + log x) (EF_RIGHT_SIDE).                            *)
(* By EF_CONTOUR, 2 pi i (psi(x) - x + S), where S is the sum of             *)
(* m(rho) x^rho / rho over the zeros with |Im rho| < Th, is the sum of       *)
(* these six terms with signs. With log^2 x >= 1/4 the constant              *)
(* CR + 16 C3 + 16 CL + 128 serves.                                          *)
(* ------------------------------------------------------------------------- *)

let EF_TWO_PI_NORM = prove
 (`!w. norm w <= norm(Cx(&2) * Cx pi * ii * w)`,
  GEN_TAC THEN
  REWRITE_TAC[COMPLEX_NORM_MUL; COMPLEX_NORM_CX; COMPLEX_NORM_II;
              REAL_ABS_NUM; REAL_ABS_PI; REAL_MUL_LID] THEN
  MP_TAC(SPECL [`&2 * pi - &1`; `norm(w:complex)`] REAL_LE_MUL) THEN
  REWRITE_TAC[NORM_POS_LE] THEN MP_TAC PI_APPROX_32 THEN REAL_ARITH_TAC);;

let EF_CUT_HEIGHT = prove
 (`?C. &0 <= C /\
       !x Th B.
          &2 <= x /\ &4 <= Th /\
          (!u. &9 / &20 <= u /\ u <= &2
               ==> ~(rh_zeta_continuation(Cx u + ii * Cx Th) = Cx(&0)) /\
                   norm(rh_primes_zeta_xi_ld(Cx u + ii * Cx Th)) <= B)
          ==> norm(Cx(sum {n | 1 <= n /\ &n <= x} mangoldt) - Cx x +
                   vsum {z | rh_zeta_continuation z = Cx(&0) /\ &0 < Re z /\
                             abs(Im z) < Th}
                        (\z. Cx(&(rh_primes_zeta_order z)) *
                             Cx x cpow z / z))
              <= C * (x / Th * (B + log x pow 2 + log(Th + &2)) + log x +
                      log(Th + &2) pow 2)`,
  X_CHOOSE_THEN `CR:real` (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "right"))
    EF_RIGHT_SIDE THEN
  X_CHOOSE_THEN `C3:real` (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "strip"))
    EF_LOGDERIV_STRIP THEN
  X_CHOOSE_THEN `CL:real` (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "left"))
    EF_LEFT_SIDE THEN
  EXISTS_TAC `CR + &16 * C3 + &16 * CL + &128` THEN
  CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`x:real`; `Th:real`; `B:real`] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "hyp"))) THEN
  MP_TAC(SPEC `x:real` EF_ABSCISSAS) THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `&0 <= B` ASSUME_TAC THENL
   [USE_THEN "hyp" (MP_TAC o SPEC `&2`) THEN
    CONV_TAC REAL_RAT_REDUCE_CONV THEN
    MESON_TAC[NORM_POS_LE; REAL_LE_TRANS];
    ALL_TAC] THEN
  ASSUME_TAC(SPEC `&8 * log x` REAL_INV_INV) THEN
  ABBREV_TAC `c = &1 + inv(&2 * log x)` THEN
  ABBREV_TAC `a = inv(&8 * log x)` THEN
  ABBREV_TAC `L = log(Th + &2)` THEN
  SUBGOAL_THEN `&1 < c /\ c <= &2` STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "c" THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `&1 / &2 <= L /\ &0 <= C3 * L` STRIP_ASSUME_TAC THENL
   [MATCH_MP_TAC(TAUT `p /\ (p ==> q) ==> p /\ q`) THEN CONJ_TAC THENL
     [EXPAND_TAC "L" THEN TRANS_TAC REAL_LE_TRANS `log(&2)` THEN
      REWRITE_TAC[LOG_2_BOUNDS] THEN MATCH_MP_TAC LOG_MONO_LE_IMP THEN
      ASM_REAL_ARITH_TAC;
      DISCH_TAC THEN MATCH_MP_TAC REAL_LE_MUL THEN ASM_REAL_ARITH_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 <= inv Th /\ abs Th = Th` STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[REAL_LE_INV_EQ] THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN
   `!w t. a <= w /\ w <= c /\ abs t = Th
          ==> ~(rh_zeta_continuation(Cx w + ii * Cx t) = Cx(&0)) /\
              norm(rh_primes_zeta_xi_ld(Cx w + ii * Cx t)) <= B + C3 * L`
  (LABEL_TAC "side") THENL
   [REPEAT GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN `(t:real) = Th \/ t = --Th`
     (DISJ_CASES_THEN SUBST1_TAC) THENL
     [ASM_REAL_ARITH_TAC; ALL_TAC; ALL_TAC] THEN
    REWRITE_TAC[CX_NEG; COMPLEX_MUL_RNEG; GSYM complex_sub; VK_HEIGHT_SYM] THEN
    (ASM_CASES_TAC `w <= &9 / &20` THENL
      [CONJ_TAC THENL
        [MATCH_MP_TAC EF_ZETA_NONZERO_LEFT THEN
         REWRITE_TAC[RE_ADD; RE_CX; RE_MUL_II; IM_CX] THEN
         ASM_REAL_ARITH_TAC;
         USE_THEN "strip" (MP_TAC o SPEC `Cx w + ii * Cx Th`) THEN
         REWRITE_TAC[RE_ADD; IM_ADD; RE_CX; IM_CX; RE_MUL_II; IM_MUL_II;
                     REAL_NEG_0; REAL_ADD_RID; REAL_ADD_LID] THEN
         ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC];
       USE_THEN "hyp" (MP_TAC o SPEC `w:real`) THEN
       ANTS_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
       MATCH_MP_TAC MONO_AND THEN REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC]);
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!u v t. a <= u /\ u <= c /\ a <= v /\ v <= c /\ abs t = Th
            ==> norm(path_integral
                      (linepath(Cx u + ii * Cx t,Cx v + ii * Cx t))
                      (ef_integrand x))
                <= &4 * (B + C3 * L + &2) * x / Th`
  (LABEL_TAC "hor") THENL
   [REPEAT STRIP_TAC THEN
    MP_TAC(SPECL [`x:real`; `u:real`; `v:real`; `t:real`; `c:real`;
                  `(B:real) + C3 * L`] EF_HORIZONTAL) THEN
    ANTS_TAC THENL
     [REPEAT CONJ_TAC THEN TRY ASM_REAL_ARITH_TAC THEN
      X_GEN_TAC `w:real` THEN DISCH_TAC THEN
      USE_THEN "side" MATCH_MP_TAC THEN ASM_REAL_ARITH_TAC;
      ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN
    MP_TAC(SPECL [`B + C3 * L + &2`; `(&2 * x - exp(c * log x)) * inv Th`]
      REAL_LE_MUL) THEN
    ANTS_TAC THENL
     [CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
      MATCH_MP_TAC REAL_LE_MUL THEN ASM_REAL_ARITH_TAC;
      REAL_ARITH_TAC];
    ALL_TAC] THEN
  REMOVE_THEN "right" (MP_TAC o SPECL [`x:real`; `Th:real`]) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  REMOVE_THEN "left" (MP_TAC o SPECL [`x:real`; `a:real`; `Th:real`]) THEN
  ANTS_TAC THENL [ASM_REAL_ARITH_TAC; ASM_REWRITE_TAC[]] THEN
  MP_TAC(SPECL [`CL:real`; `(&2 - exp(a * log x)) * (&8 * log x + L pow 2)`]
    REAL_LE_MUL) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN MATCH_MP_TAC REAL_LE_MUL THEN
    CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    MATCH_MP_TAC REAL_LE_ADD THEN REWRITE_TAC[REAL_LE_POW_2] THEN
    ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  MAP_EVERY (fun l -> USE_THEN "hor" (MP_TAC o SPECL l))
   [[`&9 / &20`; `c:real`; `--(Th:real)`];
    [`c:real`; `&9 / &20`; `Th:real`];
    [`&9 / &20`; `a:real`; `--(Th:real)`];
    [`a:real`; `&9 / &20`; `Th:real`]] THEN
  REWRITE_TAC[CX_NEG; COMPLEX_MUL_RNEG; GSYM complex_sub] THEN
  REPEAT(ANTS_TAC THENL [ASM_REAL_ARITH_TAC; DISCH_TAC]) THEN
  MP_TAC(SPECL [`x:real`; `a:real`; `c:real`; `Th:real`] EF_CONTOUR) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN TRY ASM_REAL_ARITH_TAC THEN
    X_GEN_TAC `u:real` THEN DISCH_TAC THEN
    USE_THEN "hyp" (MP_TAC o SPEC `u:real`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; SIMP_TAC[]];
    ALL_TAC] THEN
  ABBREV_TAC
   `h1 = path_integral
          (linepath(Cx(&9 / &20) - ii * Cx Th,Cx c - ii * Cx Th))
          (ef_integrand x)` THEN
  ABBREV_TAC
   `h2 = path_integral
          (linepath(Cx c + ii * Cx Th,Cx(&9 / &20) + ii * Cx Th))
          (ef_integrand x)` THEN
  ABBREV_TAC
   `h3 = path_integral
          (linepath(Cx(&9 / &20) - ii * Cx Th,Cx a - ii * Cx Th))
          (ef_integrand x)` THEN
  ABBREV_TAC
   `h4 = path_integral
          (linepath(Cx a + ii * Cx Th,Cx(&9 / &20) + ii * Cx Th))
          (ef_integrand x)` THEN
  ABBREV_TAC
   `v = path_integral
          (linepath(Cx a - ii * Cx Th,Cx a + ii * Cx Th))
          (ef_integrand x)` THEN
  ABBREV_TAC
   `S = vsum {z | rh_zeta_continuation z = Cx(&0) /\ &0 < Re z /\
                  abs(Im z) < Th}
             (\z. Cx(&(rh_primes_zeta_order z)) * Cx x cpow z / z)` THEN
  ABBREV_TAC `psi = sum {n | 1 <= n /\ &n <= x} mangoldt` THEN
  DISCH_THEN SUBST_ALL_TAC THEN
  ABBREV_TAC
   `d1 = (Cx(&2) * Cx pi * ii * (Cx x - S) - h1 - h2 + h3 + v + h4) -
         Cx(&2) * Cx pi * ii * Cx psi` THEN
  REPEAT DISCH_TAC THEN
  MATCH_MP_TAC REAL_LE_TRANS THEN
  EXISTS_TAC `norm(Cx(&2) * Cx pi * ii * (Cx psi - Cx x + S))` THEN
  REWRITE_TAC[EF_TWO_PI_NORM] THEN
  SUBGOAL_THEN
   `Cx(&2) * Cx pi * ii * (Cx psi - Cx x + S) = --d1 - h1 - h2 + h3 + v + h4`
  SUBST1_TAC THENL
   [EXPAND_TAC "d1" THEN CONV_TAC COMPLEX_RING; ALL_TAC] THEN
  MATCH_MP_TAC(NORM_ARITH
   `!d h1 h2 h3 v h4:complex.
        norm d + norm h1 + norm h2 + norm h3 + norm v + norm h4 <= r
        ==> norm(--d - h1 - h2 + h3 + v + h4) <= r`) THEN
  SUBGOAL_THEN `&1 / &4 <= log x pow 2 /\ &0 <= L pow 2` STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[REAL_LE_POW_2] THEN
    MP_TAC(SPECL [`2`; `&1 / &2`; `log x`] REAL_POW_LE2) THEN
    CONV_TAC REAL_RAT_REDUCE_CONV THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `&0 <= x * inv Th /\ &0 <= (x * inv Th) * B /\ &0 <= (x * inv Th) * L /\
    &0 <= (x * inv Th) * (log x pow 2 - &1 / &4)`
  STRIP_ASSUME_TAC THENL
   [MATCH_MP_TAC(TAUT `p /\ (p ==> q) ==> p /\ q`) THEN CONJ_TAC THENL
     [MATCH_MP_TAC REAL_LE_MUL THEN ASM_REAL_ARITH_TAC;
      DISCH_TAC THEN REPEAT CONJ_TAC THEN MATCH_MP_TAC REAL_LE_MUL THEN
      ASM_REAL_ARITH_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `&0 <= CR * ((x * inv Th) * (B + L)) /\ &0 <= CR * L pow 2 /\
    &0 <= C3 * ((x * inv Th) * (B + log x pow 2)) /\
    &0 <= C3 * (log x + L pow 2) /\
    &0 <= CL * ((x * inv Th) * (B + log x pow 2 + L)) /\
    &0 <= CL * L pow 2`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THEN MATCH_MP_TAC REAL_LE_MUL THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  ASM_REAL_ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* The zeros between two heights.                                            *)
(* EF_LOG_BOUNDS: for t >= 2, log t >= 1/2, log 12 <= 4 log t, and           *)
(* log u <= 3 log t for 0 < u <= t + 6, as 12 <= t^4 and t + 6 <= t^3        *)
(* (VK_LOG_LE of Extras/von_koch_contour.ml).                                *)
(* EF_ZEROS_BETWEEN: for t >= 2 and Th <= t + 3 the zeros rho of Z in the    *)
(* half-plane Re s > 0 with t < |Im rho| < Th are finitely many, and the     *)
(* sum of the m(rho) / |rho| over them is at most C log t / t. Let M be the  *)
(* integer part of t (FLOOR, Library/floor.ml of HOL Light). These zeros     *)
(* are among those with M <= |Im rho| < M + 4, the zeros of the four rings   *)
(* k <= |Im rho| < k + 1 with M <= k < M + 4. In the ring k the sum of the   *)
(* m(rho) / |rho| is at most C0 (log 12 + 3 log(k + 3)) / (k + 1)            *)
(* (VK_LD_ZERO_RING of Extras/von_koch_contour.ml for Z, and VK_LD_RING_SUM  *)
(* for the four rings), and k + 1 > t, k + 3 <= t + 6: each ring gives at    *)
(* most 13 C0 log t / t.                                                     *)
(* ------------------------------------------------------------------------- *)

let EF_LOG_BOUNDS = prove
 (`!t. &2 <= t
       ==> &1 / &2 <= log t /\ log(&12) <= &4 * log t /\
           !u. &0 < u /\ u <= t + &6 ==> log u <= &3 * log t`,
  GEN_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN `&12 <= t pow 4 /\ t + &6 <= t pow 3` STRIP_ASSUME_TAC THENL
   [MP_TAC(SPECL [`2`; `&2`; `t:real`] REAL_POW_LE2) THEN
    MP_TAC(SPECL [`4`; `&2`; `t:real`] REAL_POW_LE2) THEN
    CONV_TAC REAL_RAT_REDUCE_CONV THEN ASM_REWRITE_TAC[] THEN
    REPEAT DISCH_TAC THEN
    MP_TAC(SPECL [`t:real`; `&4`; `(t:real) pow 2`] REAL_LE_LMUL) THEN
    ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [TRANS_TAC REAL_LE_TRANS `log(&2)` THEN REWRITE_TAC[LOG_2_BOUNDS] THEN
    MATCH_MP_TAC LOG_MONO_LE_IMP THEN ASM_REAL_ARITH_TAC;
    MATCH_MP_TAC VK_LOG_LE THEN ASM_REAL_ARITH_TAC;
    REPEAT STRIP_TAC THEN MATCH_MP_TAC VK_LOG_LE THEN ASM_REAL_ARITH_TAC]);;

let EF_ZEROS_BETWEEN = prove
 (`?C. &0 <= C /\
       !t Th. &2 <= t /\ Th <= t + &3
              ==> FINITE {z | rh_zeta_continuation z = Cx(&0) /\ &0 < Re z /\
                              t < abs(Im z) /\ abs(Im z) < Th} /\
                  sum {z | rh_zeta_continuation z = Cx(&0) /\ &0 < Re z /\
                           t < abs(Im z) /\ abs(Im z) < Th}
                      (\z. &(rh_primes_zeta_order z) / norm z)
                  <= C * log t / t`,
  X_CHOOSE_THEN `C:real` (CONJUNCTS_THEN2 ASSUME_TAC
    (MP_TAC o SPECL [`2`; `&12`; `rh_zeta_continuation`])) VK_LD_ZERO_RING THEN
  REWRITE_TAC[VK_XI_ADMISSIBLE; VK_XI_ZERO_HALF; GSYM VK_XI_ORDER] THEN
  DISCH_THEN(LABEL_TAC "ring") THEN
  EXISTS_TAC `&4 * C * &13` THEN
  CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`t:real`; `Th:real`] THEN STRIP_TAC THEN
  MP_TAC(SPEC `t:real` FLOOR_POS) THEN
  ANTS_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_TAC `M:num`) THEN
  MP_TAC(SPEC `t:real` FLOOR) THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`rh_zeta_continuation`; `\z:complex. &(rh_primes_zeta_order z) / norm z`;
    `\n. C * (log(&12) + (&2 + &1) * log(&n + &2)) / &n`; `M:num`; `M + 4`]
   VK_LD_RING_SUM) THEN
  ANTS_TAC THENL
   [X_GEN_TAC `k:num` THEN DISCH_TAC THEN
    REMOVE_THEN "ring" (MP_TAC o SPEC `k:num`) THEN
    REWRITE_TAC[GSYM REAL_OF_NUM_ADD; REAL_ARITH `(k + &1) + &2 = k + &3`] THEN
    SIMP_TAC[];
    ALL_TAC] THEN
  ABBREV_TAC
   `R = {z | rh_zeta_continuation z = Cx(&0) /\ &0 < Re z /\
             &M <= abs(Im z) /\ abs(Im z) < &(M + 4)}` THEN
  STRIP_TAC THEN
  SUBGOAL_THEN
   `{z | rh_zeta_continuation z = Cx(&0) /\ &0 < Re z /\
         t < abs(Im z) /\ abs(Im z) < Th} SUBSET R`
  ASSUME_TAC THENL
   [EXPAND_TAC "R" THEN
    REWRITE_TAC[SUBSET; IN_ELIM_THM; GSYM REAL_OF_NUM_ADD] THEN
    GEN_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  CONJ_TAC THENL [ASM_MESON_TAC[FINITE_SUBSET]; ALL_TAC] THEN
  TRANS_TAC REAL_LE_TRANS
   `sum R (\z:complex. &(rh_primes_zeta_order z) / norm z)` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC SUM_SUBSET_SIMPLE THEN ASM_REWRITE_TAC[] THEN
    REPEAT STRIP_TAC THEN REWRITE_TAC[] THEN MATCH_MP_TAC REAL_LE_DIV THEN
    REWRITE_TAC[REAL_POS; NORM_POS_LE];
    ALL_TAC] THEN
  FIRST_X_ASSUM(MATCH_MP_TAC o MATCH_MP
   (REAL_ARITH `a <= b ==> b <= c ==> a <= c`)) THEN
  MATCH_MP_TAC REAL_LE_TRANS THEN
  EXISTS_TAC `&(CARD(M + 1..M + 4)) * C * (&13 * log t) / t` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC SUM_BOUND THEN REWRITE_TAC[FINITE_NUMSEG; IN_NUMSEG] THEN
    X_GEN_TAC `n:num` THEN
    REWRITE_TAC[GSYM REAL_OF_NUM_LE; GSYM REAL_OF_NUM_ADD] THEN STRIP_TAC THEN
    MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REWRITE_TAC[] THEN
    MP_TAC(SPEC `t:real` EF_LOG_BOUNDS) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (MP_TAC o SPEC `&n + &2`))) THEN
    ANTS_TAC THENL [ASM_REAL_ARITH_TAC; DISCH_TAC] THEN
    SUBGOAL_THEN `&0 <= log(&12) /\ &0 <= log(&n + &2)` STRIP_ASSUME_TAC THENL
     [CONJ_TAC THEN MATCH_MP_TAC LOG_POS THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    REWRITE_TAC[real_div] THEN MATCH_MP_TAC REAL_LE_MUL2 THEN
    REWRITE_TAC[REAL_LE_INV_EQ; REAL_POS] THEN REPEAT CONJ_TAC THENL
     [ASM_REAL_ARITH_TAC;
      ASM_REAL_ARITH_TAC;
      MATCH_MP_TAC REAL_LE_INV2 THEN ASM_REAL_ARITH_TAC];
    REWRITE_TAC[CARD_NUMSEG; ARITH_RULE `((M + 4) + 1) - (M + 1) = 4`] THEN
    REWRITE_TAC[real_div] THEN REAL_ARITH_TAC]);;

(* ------------------------------------------------------------------------- *)
(* The theorem. Let x >= 2 and T >= 2, and l = log(x T) = log x + log T,     *)
(* which is at least 1. VK_XI_LD_GOOD_HEIGHT of Extras/von_koch_zeta.ml      *)
(* gives a height Th between T + 2 and T + 3 such that Z has no zero on the  *)
(* segment from 9/20 + i Th to 2 + i Th and |L| <= C2 log^2(T + 4) there,    *)
(* which is at most 9 |C2| l^2 (EF_LOG_BOUNDS). With log(Th + 2) <= 3 l,     *)
(* EF_CUT_HEIGHT gives for the sum S over the zeros with |Im rho| < Th       *)
(*     |psi(x) - x + S|                                                      *)
(*       <= C0 (x / Th (9 |C2| l^2 + log^2 x + log(Th + 2)) + log x          *)
(*              + log^2(Th + 2))                                             *)
(*       <= C0 (9 |C2| + 13) (x / T + 1) l^2.                                *)
(* S is the sum over the zeros with |Im rho| <= T and the sum W over those   *)
(* with T < |Im rho| < Th (VSUM_UNION). In W, |x^rho| = exp(log x / 2) <= x, *)
(* as Re rho = 1/2 (VK_XI_ZERO_HALF), so that                                *)
(* |W| <= x C5 log T / T <= C5 (x / T + 1) l^2 (EF_ZEROS_BETWEEN). The       *)
(* first sum is the sum of the statement: the zeros of Z in the half-plane   *)
(* Re s > 0 with |Im rho| <= T are the points 1/2 + i g for the ordinates g  *)
(* with |g| <= T, with the orders of the statement (CM_ZERO_SUM_ORDINATES    *)
(* of Extras/zero_pair_sums.ml). The real part of a complex number is at     *)
(* most its absolute value.                                                  *)
(* ------------------------------------------------------------------------- *)

let EXPLICIT_FORMULA_CUT = prove
 (`?C. !x T. &2 <= x /\ &2 <= T
             ==> abs(sum {n | 1 <= n /\ &n <= x} mangoldt - x +
                     Re(vsum {t | abs t <= T /\
                                  riemann_zeta(Cx(&1 / &2) + ii * Cx t) =
                                  Cx(&0)}
                             (\t. Cx(&(minimal k.
                                         ~(higher_complex_derivative k
                                             riemann_zeta
                                             (Cx(&1 / &2) + ii * Cx t) =
                                           Cx(&0)))) *
                                  Cx x cpow (Cx(&1 / &2) + ii * Cx t) /
                                  (Cx(&1 / &2) + ii * Cx t))))
                 <= C * (x / T + &1) * log(x * T) pow 2`,
  X_CHOOSE_THEN `C0:real` (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "cut"))
    EF_CUT_HEIGHT THEN
  X_CHOOSE_THEN `C2:real` (LABEL_TAC "good") VK_XI_LD_GOOD_HEIGHT THEN
  X_CHOOSE_THEN `C5:real` (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "mid"))
    EF_ZEROS_BETWEEN THEN
  EXISTS_TAC `C0 * (&9 * abs C2 + &13) + C5` THEN
  MAP_EVERY X_GEN_TAC [`x:real`; `t:real`] THEN STRIP_TAC THEN
  MP_TAC(SPEC `x:real` EF_ABSCISSAS) THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `&0 < x /\ &0 < t` STRIP_ASSUME_TAC THENL
   [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  ASM_SIMP_TAC[LOG_MUL] THEN
  USE_THEN "good" (MP_TAC o SPEC `t + &2`) THEN
  ANTS_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `Th:real` (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "gh")))) THEN
  MP_TAC(SPEC `t:real` EF_LOG_BOUNDS) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (fun th -> MP_TAC(SPEC `(t + &2) + &2` th) THEN
              MP_TAC(SPEC `Th + &2` th)))) THEN
  ANTS_TAC THENL [ASM_REAL_ARITH_TAC; DISCH_TAC] THEN
  ANTS_TAC THENL [ASM_REAL_ARITH_TAC; DISCH_TAC] THEN
  ABBREV_TAC `l = log x + log t` THEN
  ABBREV_TAC `L = log(Th + &2)` THEN
  SUBGOAL_THEN `&1 <= l /\ log x <= l /\ log t <= l /\ &0 <= L`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "l" THEN REPEAT CONJ_TAC THEN TRY ASM_REAL_ARITH_TAC THEN
    EXPAND_TAC "L" THEN MATCH_MP_TAC LOG_POS THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `&1 <= l pow 2 /\ l <= l pow 2 /\ log x pow 2 <= l pow 2 /\
    L pow 2 <= &9 * l pow 2 /\
    log((t + &2) + &2) pow 2 <= &9 * l pow 2`
  STRIP_ASSUME_TAC THENL
   [SUBGOAL_THEN `&0 <= log x /\ &0 <= log((t + &2) + &2)`
    STRIP_ASSUME_TAC THENL
     [CONJ_TAC THENL
       [ASM_REAL_ARITH_TAC;
        MATCH_MP_TAC LOG_POS THEN ASM_REAL_ARITH_TAC];
      ALL_TAC] THEN
    MP_TAC(SPECL [`2`; `&1`; `l:real`] REAL_POW_LE2) THEN
    MP_TAC(SPECL [`2`; `log x`; `l:real`] REAL_POW_LE2) THEN
    MP_TAC(SPECL [`2`; `L:real`; `&3 * l`] REAL_POW_LE2) THEN
    MP_TAC(SPECL [`2`; `log((t + &2) + &2)`; `&3 * l`] REAL_POW_LE2) THEN
    MP_TAC(SPECL [`l:real`; `&1`; `l:real`] REAL_LE_LMUL) THEN
    REWRITE_TAC[REAL_POW_MUL; REAL_POW_ONE] THEN
    CONV_TAC REAL_RAT_REDUCE_CONV THEN REWRITE_TAC[REAL_POW_2] THEN
    ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  ABBREV_TAC `lq = (l:real) pow 2` THEN
  SUBGOAL_THEN `&0 <= log x pow 2` ASSUME_TAC THENL
   [REWRITE_TAC[REAL_LE_POW_2]; ALL_TAC] THEN
  REMOVE_THEN "cut"
   (MP_TAC o SPECL [`x:real`; `Th:real`; `&9 * abs C2 * lq`]) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    X_GEN_TAC `u:real` THEN DISCH_TAC THEN
    USE_THEN "gh" (MP_TAC o SPEC `u:real`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC(REAL_ARITH `b <= c ==> a <= b ==> a <= c`) THEN
    MP_TAC(SPECL [`abs(C2:real) - C2`; `log((t + &2) + &2) pow 2`]
      REAL_LE_MUL) THEN
    MP_TAC(SPECL [`abs(C2:real)`; `&9 * lq - log((t + &2) + &2) pow 2`]
      REAL_LE_MUL) THEN
    REWRITE_TAC[REAL_LE_POW_2] THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  USE_THEN "mid" (MP_TAC o SPECL [`t:real`; `Th:real`]) THEN
  ANTS_TAC THENL [ASM_REAL_ARITH_TAC; STRIP_TAC] THEN
  SUBGOAL_THEN
   `vsum {z | rh_zeta_continuation z = Cx(&0) /\ &0 < Re z /\
              abs(Im z) < Th}
         (\z. Cx(&(rh_primes_zeta_order z)) * Cx x cpow z / z) =
    vsum {z | rh_zeta_continuation z = Cx(&0) /\ &0 < Re z /\
              abs(Im z) <= t}
         (\z. Cx(&(rh_primes_zeta_order z)) * Cx x cpow z / z) +
    vsum {z | rh_zeta_continuation z = Cx(&0) /\ &0 < Re z /\
              t < abs(Im z) /\ abs(Im z) < Th}
         (\z. Cx(&(rh_primes_zeta_order z)) * Cx x cpow z / z)`
  SUBST1_TAC THENL
   [SUBGOAL_THEN
     `{z | rh_zeta_continuation z = Cx(&0) /\ &0 < Re z /\ abs(Im z) < Th} =
      {z | rh_zeta_continuation z = Cx(&0) /\ &0 < Re z /\ abs(Im z) <= t}
      UNION
      {z | rh_zeta_continuation z = Cx(&0) /\ &0 < Re z /\
           t < abs(Im z) /\ abs(Im z) < Th}`
    SUBST1_TAC THENL
     [REWRITE_TAC[EXTENSION; IN_UNION; IN_ELIM_THM] THEN
      X_GEN_TAC `z:complex` THEN
      ASM_CASES_TAC `rh_zeta_continuation z = Cx(&0)` THEN
      ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC;
      ALL_TAC] THEN
    MATCH_MP_TAC VSUM_UNION THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [MATCH_MP_TAC RVM_ZEROS_FINITE THEN
      MAP_EVERY EXISTS_TAC [`2`; `&12`] THEN
      REWRITE_TAC[VK_XI_ADMISSIBLE; VK_XI_ZERO_HALF];
      REWRITE_TAC[DISJOINT; EXTENSION; IN_INTER; NOT_IN_EMPTY;
                  IN_ELIM_THM] THEN
      GEN_TAC THEN REAL_ARITH_TAC];
    ALL_TAC] THEN
  REWRITE_TAC[BETA_RULE(ISPECL
   [`\g:real. abs g <= t`; `\z. Cx x cpow z / z`] CM_ZERO_SUM_ORDINATES)] THEN
  ABBREV_TAC
   `U = vsum {g | abs g <= t /\
                  riemann_zeta(Cx(&1 / &2) + ii * Cx g) = Cx(&0)}
             (\g. Cx(&(minimal k.
                         ~(higher_complex_derivative k riemann_zeta
                             (Cx(&1 / &2) + ii * Cx g) = Cx(&0)))) *
                  Cx x cpow (Cx(&1 / &2) + ii * Cx g) /
                  (Cx(&1 / &2) + ii * Cx g))` THEN
  ABBREV_TAC
   `W = vsum {z | rh_zeta_continuation z = Cx(&0) /\ &0 < Re z /\
                  t < abs(Im z) /\ abs(Im z) < Th}
             (\z. Cx(&(rh_primes_zeta_order z)) * Cx x cpow z / z)` THEN
  ABBREV_TAC `psi = sum {n | 1 <= n /\ &n <= x} mangoldt` THEN
  SUBGOAL_THEN `norm(W:complex) <= x * C5 * log t / t` ASSUME_TAC THENL
   [EXPAND_TAC "W" THEN
    TRANS_TAC REAL_LE_TRANS
     `sum {z | rh_zeta_continuation z = Cx(&0) /\ &0 < Re z /\
               t < abs(Im z) /\ abs(Im z) < Th}
          (\z. x * &(rh_primes_zeta_order z) / norm z)` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC VSUM_NORM_LE THEN ASM_REWRITE_TAC[IN_ELIM_THM] THEN
      X_GEN_TAC `z:complex` THEN STRIP_TAC THEN
      MP_TAC(SPEC `z:complex` VK_XI_ZERO_HALF) THEN ASM_REWRITE_TAC[] THEN
      DISCH_TAC THEN
      ASM_SIMP_TAC[COMPLEX_NORM_MUL; COMPLEX_NORM_DIV; COMPLEX_NORM_CX;
                   REAL_ABS_NUM; NORM_CPOW_REAL; REAL_CX; RE_CX] THEN
      MP_TAC(SPECL [`x - exp(&1 / &2 * log x)`;
                    `&(rh_primes_zeta_order z) * inv(norm(z:complex))`]
        REAL_LE_MUL) THEN
      ANTS_TAC THENL
       [CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
        MATCH_MP_TAC REAL_LE_MUL THEN
        REWRITE_TAC[REAL_POS; REAL_LE_INV_EQ; NORM_POS_LE];
        REAL_ARITH_TAC];
      REWRITE_TAC[SUM_LMUL] THEN MATCH_MP_TAC REAL_LE_LMUL THEN
      ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC];
    ALL_TAC] THEN
  DISCH_TAC THEN
  MATCH_MP_TAC REAL_LE_TRANS THEN
  EXISTS_TAC `norm(Cx psi - Cx x + U)` THEN CONJ_TAC THENL
   [MP_TAC(SPEC `Cx psi - Cx x + U` COMPLEX_NORM_GE_RE_IM) THEN
    REWRITE_TAC[RE_ADD; RE_SUB; RE_CX] THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  MATCH_MP_TAC(NORM_ARITH
   `!a z w:complex. norm(a + z + w) + norm w <= r ==> norm(a + z) <= r`) THEN
  EXISTS_TAC `W:complex` THEN
  SUBGOAL_THEN
   `&0 <= x * inv t /\ x * inv Th <= x * inv t /\ &0 <= x * inv Th /\
    &0 <= inv t`
  STRIP_ASSUME_TAC THENL
   [SUBGOAL_THEN `&0 <= inv t /\ &0 <= inv Th /\ inv Th <= inv t`
    STRIP_ASSUME_TAC THENL
     [REWRITE_TAC[REAL_LE_INV_EQ] THEN REPEAT CONJ_TAC THEN
      TRY ASM_REAL_ARITH_TAC THEN
      MATCH_MP_TAC REAL_LE_INV2 THEN ASM_REAL_ARITH_TAC;
      ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC REAL_LE_MUL THEN ASM_REAL_ARITH_TAC;
      MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REAL_ARITH_TAC;
      MATCH_MP_TAC REAL_LE_MUL THEN ASM_REAL_ARITH_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 <= abs C2 * lq` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_LE_MUL THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN
   `x / Th * (&9 * abs C2 * lq + log x pow 2 + L) + log x + L pow 2
    <= (&9 * abs C2 + &13) * ((x / t + &1) * lq)`
  ASSUME_TAC THENL
   [MP_TAC(SPECL [`(x:real) * inv Th`; `(x:real) * inv t`;
                  `&9 * abs C2 * lq + log x pow 2 + L`;
                  `(&9 * abs C2 + &4) * lq`] REAL_LE_MUL2) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC; DISCH_TAC] THEN
    SUBGOAL_THEN
     `&0 <= (x * inv t) * lq /\ &0 <= (x * inv t) * (abs C2 * lq)`
    STRIP_ASSUME_TAC THENL
     [CONJ_TAC THEN MATCH_MP_TAC REAL_LE_MUL THEN ASM_REAL_ARITH_TAC;
      ALL_TAC] THEN
    ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `C0 * (x / Th * (&9 * abs C2 * lq + log x pow 2 + L) + log x + L pow 2)
    <= C0 * (&9 * abs C2 + &13) * ((x / t + &1) * lq) /\
    x * C5 * log t / t <= C5 * ((x / t + &1) * lq)`
  MP_TAC THENL
   [CONJ_TAC THENL
     [MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REWRITE_TAC[];
      MP_TAC(SPECL [`C5:real`; `(x * inv t) * (lq - log t) + lq`]
        REAL_LE_MUL) THEN
      ANTS_TAC THENL
       [ASM_REWRITE_TAC[] THEN MATCH_MP_TAC REAL_LE_ADD THEN
        CONJ_TAC THENL
         [MATCH_MP_TAC REAL_LE_MUL THEN ASM_REAL_ARITH_TAC;
          ASM_REAL_ARITH_TAC];
        REAL_ARITH_TAC]];
    ALL_TAC] THEN
  ASM_REAL_ARITH_TAC);;

prioritize_real();;
prioritize_num();;
