(* ========================================================================= *)
(* An inequality of Selberg's type for the logarithmic derivative of an      *)
(* entire function of polynomial growth whose zeros in Re s > 0 lie on the   *)
(* critical line, at a real point sg with 1/2 < sg <= 1: if |g'/g| <= M on   *)
(* the line Re w = 1 + eta, x >= 1, y > 1 and                                *)
(* 4 x^(1/2 - sg) <= (sg - 1/2) log y, then |g'/g(sg)| is at most            *)
(*    2 M (x y)^(1 + eta - sg) / ((1 + eta - sg) log y)                      *)
(*      + C x^(1/2 - sg) / ((sg - 1/2) log y) (log K + m + 1).               *)
(* This is the second step to Littlewood's theorems of 1924 near the         *)
(* critical line.                                                            *)
(*                                                                           *)
(*   LWK_SELBERG                                                             *)
(*     |- ?C. !m K g sg x y eta M.                                           *)
(*          vk_admissible m K g /\                                           *)
(*          (!s. g s = Cx(&0) /\ &0 < Re s ==> Re s = &1 / &2) /\            *)
(*          &1 / &2 < sg /\ sg <= &1 /\ &1 <= x /\ &1 < y /\                 *)
(*          &0 < eta /\ eta <= &1 /\                                         *)
(*          (!w. Re w = &1 + eta                                             *)
(*               ==> norm(complex_derivative g w / g w) <= M) /\             *)
(*          &4 * x rpow (&1 / &2 - sg) <= (sg - &1 / &2) * log y             *)
(*          ==> norm(complex_derivative g (Cx sg) / g(Cx sg))                *)
(*              <= &2 * M * (x * y) rpow (&1 + eta - sg) /                   *)
(*                 ((&1 + eta - sg) * log y) +                               *)
(*                 C * x rpow (&1 / &2 - sg) / ((sg - &1 / &2) * log y) *    *)
(*                 (log K + &m + &1)                                         *)
(*   LWK_ZERO_SUM_POISSON                                                    *)
(*     |- ?C. !m K g sg Th.                                                  *)
(*          vk_admissible m K g /\                                           *)
(*          (!s. g s = Cx(&0) /\ &0 < Re s ==> Re s = &1 / &2) /\            *)
(*          &1 / &2 < sg /\ sg <= &2                                         *)
(*          ==> sum {z | g z = Cx(&0) /\ &0 < Re z /\ abs(Im z) < Th}        *)
(*                  (\z. &(vk_order g z) / norm(z - Cx sg) pow 2)            *)
(*              <= (Re(complex_derivative g (Cx sg) / g(Cx sg)) +            *)
(*                  C * (log K + &m + &1)) / (sg - &1 / &2) +                *)
(*                 C * (log K + &m + &1)                                     *)
(*   LWK_RIGHT_SHIFT                                                         *)
(*     |- ?C. !m K g E eta M c0 a R Th.                                      *)
(*          vk_admissible m K g /\                                           *)
(*          (!s. g s = Cx(&0) /\ &0 < Re s ==> Re s = &1 / &2) /\            *)
(*          E holomorphic_on {w | Re w > &1} /\                              *)
(*          &0 < eta /\ eta <= &1 /\ &0 < a /\ &0 <= c0 /\ &0 <= M /\        *)
(*          &0 <= R /\ &1 <= Th /\                                           *)
(*          (!w. Re w = &1 + eta                                             *)
(*               ==> norm(complex_derivative g w / g w) <= M) /\             *)
(*          (!w. Re w = &1 + eta                                             *)
(*               ==> norm(E w) <= c0 / (a pow 2 + Im w pow 2)) /\            *)
(*          (!w. &1 < Re w /\ Re w <= &2 /\ abs(Im w) = Th                   *)
(*               ==> norm(E w) <= R / Th pow 2)                              *)
(*          ==> norm(path_integral                                           *)
(*                    (linepath(Cx(&2) + ii * Cx(--Th),Cx(&2) + ii * Cx Th)) *)
(*                    (\w. --(complex_derivative g w / g w) * E w))          *)
(*              <= pi * M * c0 / a +                                         *)
(*                 C * (&m + &1) * log(K * (Th + &2)) * R / Th pow 2         *)
(*                                                                           *)
(* In the three theorems g is an admissible function in the sense of         *)
(* Extras/von_koch_zeta.ml (vk_admissible m K g: g is entire,                *)
(* |g(s)| <= K (|s| + 1)^m for Re s >= 1/10, K >= 1, and |g(2 + i u)| >= 1/4 *)
(* for all real u) whose zeros in Re s > 0 have the real part 1/2, and       *)
(* vk_order g z is the order m(z) of the zero z. The first theorem bounds    *)
(* the logarithmic derivative of g at a real point sg of the interval        *)
(* 1/2 < sg <= 1 by its size M on a line Re w = 1 + eta to the right of 1    *)
(* and by log K + m + 1, for all x >= 1 and y > 1 with                       *)
(* 4 x^(1/2 - sg) <= (sg - 1/2) log y; the constant C, which is only said to *)
(* exist, does not depend on g, m, K, sg, x, y, eta or M. The bound of       *)
(* Extras/lindelof_hypothesis.ml (LH_LD_BOUND) has the factor 1/(sg - 1/2)   *)
(* with the full logarithm; here that factor comes with                      *)
(* x^(1/2 - sg) / log y, which the choice of x and y makes small. It is a    *)
(* statement about one function at one real point: for a point sg + i t it   *)
(* is applied to the function w |-> f(w + i t) (LW_SHIFT_ADMISSIBLE,         *)
(* LW_SHIFT_ZEROS of Extras/littlewood_cesaro.ml), and the choice of x, y    *)
(* and eta that gives Littlewood's bounds at the distance 2 / log log |t|    *)
(* from the critical line is made in Extras/littlewood_critical_line.ml.     *)
(*                                                                           *)
(* The second theorem is where the hypothesis on the zeros acts. For a zero  *)
(* z on the critical line 1/|z - sg|^2 is Re(1/(sg - z)) / (sg - 1/2), and   *)
(* the sum of the 1/(sg - z) over the zeros near sg is g'/g(sg) up to a      *)
(* multiple of log K + m + 1. So the sum of the m(z)/|z - sg|^2 over the     *)
(* zeros with |Im z| < Th is bounded by the logarithmic derivative at sg     *)
(* itself, divided by sg - 1/2, uniformly in Th. The third theorem moves an  *)
(* integral of -g'/g E over the segment from 2 - i Th to 2 + i Th to the     *)
(* line Re w = 1 + eta, for a function E that is holomorphic in Re w > 1, at *)
(* most c0 / (a^2 + (Im w)^2) on that line and at most R / Th^2 on the two   *)
(* horizontal segments at the heights Th and -Th: the integral is at most    *)
(* pi M c0 / a up to a term that tends to 0 as Th grows.                     *)
(*                                                                           *)
(* All of them are statements about a function g and numbers m, K, sg, x, y, *)
(* eta, M, Th, with the hypotheses written out, and their proofs use no      *)
(* proof of a Riemann hypothesis. The zeta function is the case              *)
(* g(w) = Z(w + i t), Z(s) = (s - 1) zeta(s), in which the hypothesis on the *)
(* zeros is the Riemann hypothesis, the theorem RH_MAIN_RIEMANN_HYPOTHESIS   *)
(* of RH/riemann_hypothesis.ml (VK_XI_ZERO_HALF of Extras/von_koch_zeta.ml). *)
(*                                                                           *)
(* The inequality is the device of A. Selberg ("On the remainder in the      *)
(* formula for N(T), the number of zeros of zeta(s) in the strip 0 < t < T", *)
(* Avh. Norske Vid. Akad. Oslo, 1944), in the form of H. L. Montgomery and   *)
(* R. C. Vaughan, Multiplicative number theory I, chapter 13: a kernel with  *)
(* a simple pole at the point sg and quadratic decay at the zeros, for which *)
(* the sum over the zeros is bounded by the quantity that is to be           *)
(* estimated, with a factor less than 1. It gives the theorems of            *)
(* J. E. Littlewood, "On the zeros of the Riemann zeta-function",            *)
(* Proceedings of the Cambridge Philosophical Society 22 (1924); see         *)
(* E. C. Titchmarsh, The theory of the Riemann zeta-function, chapter XIV.   *)
(* The books integrate the kernel against the Dirichlet series of zeta'/zeta *)
(* and obtain a sum over the prime powers up to x y. Here no Dirichlet       *)
(* series occurs: the integral over the line Re w = 2 is moved to the line   *)
(* Re w = 1 + eta and bounded there by M times the integral of the modulus   *)
(* of the kernel. This is cruder than the sum over the prime powers, and it  *)
(* is enough for the bounds at the distance 2 / log log |t| from the         *)
(* critical line; it needs no Perron formula for this kernel. The sum over   *)
(* the prime powers, and the exponent 2 - 2 sg of log |t| that the books     *)
(* draw from it for zeta'/zeta, are not proved here.                         *)
(*                                                                           *)
(* Notation. d = sg - 1/2; a = 1 + eta - sg; l0 = log K + m + 1;             *)
(* D = g'/g(sg). The kernel is                                               *)
(*    k(w) = ((x y)^(w - sg) - x^(w - sg)) / ((w - sg) log y),  k(sg) = 1,   *)
(* the constant lwk_kernel x y (Cx sg), where x^u is written                 *)
(* cexp(Cx(log x) * u); and E(w) = k(w)/(w - sg). Th is the height of the    *)
(* rectangle, S the sum of the m(z) E(z) over the zeros z with |Im z| < Th,  *)
(* and I the integral of -g'/g E from 2 - i Th to 2 + i Th.                  *)
(*                                                                           *)
(* The route.                                                                *)
(* - kernel. The function k is entire, by POLE_LEMMA_OPEN for the function   *)
(*   (x y)^(w - sg) - x^(w - sg), which vanishes at sg and has the           *)
(*   derivative log y there (LWK_KERNEL_HOLOMORPHIC, LWK_KERNEL_POLE). As    *)
(*   |x^u| = x^(Re u), for w other than sg                                   *)
(*      |E(w)| <= ((x y)^(Re w - sg) + x^(Re w - sg)) / (log y |w - sg|^2)   *)
(*   (LWK_KERNEL_BOUND). For Re w <= 1/2 the numerator is at most            *)
(*   2 x^(1/2 - sg) (LWK_KERNEL_BOUND_LEFT), and for Re w <= sg + b, where   *)
(*   b >= 0, it is at most 2 (x y)^b (LWK_KERNEL_BOUND_RIGHT). So on the     *)
(*   line Re w = 9/20 the kernel E is at most                                *)
(*   (1600 x^(1/2 - sg) / log y) / (1 + |t|)^2 (LWK_KERNEL_LEFT_LINE), on    *)
(*   the critical line at most (2 x^(1/2 - sg) / log y) / |w - sg|^2, on the *)
(*   line Re w = 1 + eta at most (2 (x y)^a / log y) / (a^2 + (Im w)^2), and *)
(*   in the strip 0 <= Re w <= 2 at the heights |Im w| >= 1 at most          *)
(*   (10 (x y)^2 / log y) / |w|^2 (LWK_KERNEL_STRIP).                        *)
(* - zeros (LWK_ZERO_SUM_POISSON, LWK_SELBERG_ZEROS). The local formula      *)
(*   VK_LOCAL of Extras/von_koch_zeta.ml about the point 2 gives a list of   *)
(*   zeros of g in which every zero of the disc |s - 2| <= 33/20 occurs as   *)
(*   often as its order says, such that g'/g(sg) is the sum of the           *)
(*   1/(sg - rho) over the list up to C l0. Every term has the real part     *)
(*   d / |rho - sg|^2 >= 0, and the zeros with |Im z| <= 1/2 are in the      *)
(*   list: the sum of the m(z)/|z - sg|^2 over them is at most               *)
(*   (Re D + C l0) / d. For the other zeros                                  *)
(*   1/|z - sg|^2 <= 16 / (1 + |z|)^2, and VK_LD_ZERO_DECAY of               *)
(*   Extras/von_koch_cesaro.ml with N = 1 bounds their sum by C l0. With the *)
(*   bound of the kernel on the critical line,                               *)
(*   |S| <= (2 x^(1/2 - sg) / log y) ((|D| + C l0)/d + C l0).                *)
(* - right side (LWK_RIGHT_SHIFT, LWK_SELBERG_RIGHT). The function -g'/g E   *)
(*   is holomorphic in the half-plane Re w > 1, where g has no zero and E no *)
(*   pole, as sg <= 1. By RECTANGLE_SHIFT of Sieve/perron.ml the integral I  *)
(*   is the sum of the integrals over the segments from 2 - i Th to          *)
(*   1 + eta - i Th, from there to 1 + eta + i Th, and from there to         *)
(*   2 + i Th. On the two horizontal segments |g'/g| is at most              *)
(*   3 C (m + 1) log(K (Th + 2)) (LH_LD_BOUND of                             *)
(*   Extras/lindelof_hypothesis.ml) and |E| at most R / Th^2. On the line    *)
(*   Re w = 1 + eta the integrand is at most M c0 / (a^2 + v^2) at the       *)
(*   height v, and the integral of 1/(a^2 + v^2) over a segment is at most   *)
(*   pi / a (VK_LINE_INTEGRAL_BOUND of Extras/von_koch_contour.ml with the   *)
(*   primitive atn(v/a)/a, and ATN_BOUNDS). For the kernel E of this file    *)
(*   c0 = 2 (x y)^a / log y, and the horizontal segments vanish as Th grows: *)
(*   for every e > 0 and all large Th,                                       *)
(*   |I| <= 2 pi M (x y)^a / (a log y) + e.                                  *)
(* - inequality before the absorption (LWK_SELBERG_EXPLICIT). The explicit   *)
(*   formula LWK_POLE_EXPLICIT of Extras/littlewood_pole_kernel.ml, for the  *)
(*   kernel k and the pole sg, with N = 1, A = 1600 x^(1/2 - sg) / log y and *)
(*   R = 10 (x y)^2 / log y, says that for every e > 0 and every T0 there is *)
(*   a height Th >= T0 at which                                              *)
(*   |I + 2 pi i (D + S)| <= C A (log K + (m + 1) log 2) + e, as k(sg) = 1.  *)
(*   With the right side and the zeros at that height, and e to 0,           *)
(*      |D| <= M (x y)^a / (a log y)                                         *)
(*             + (2 x^(1/2 - sg) / log y) ((|D| + C1 l0)/d + C1 l0)          *)
(*             + C2 x^(1/2 - sg) / log y l0.                                 *)
(* - absorption (LWK_SELBERG). Let q = x^(1/2 - sg) / (d log y); the         *)
(*   hypothesis says that q <= 1/4. On the right of the last inequality |D|  *)
(*   has the factor 2 q <= 1/2, and the other terms with x^(1/2 - sg) are at *)
(*   most (3 C1 + C2/2) q l0, as d <= 1/2. So                                *)
(*   |D| <= 2 M (x y)^a / (a log y) + (6 C1 + C2) q l0.                      *)
(*                                                                           *)
(* The file needs Extras/littlewood_pole_kernel.ml (LWK_POLE_EXPLICIT),      *)
(* Extras/lindelof_hypothesis.ml (LH_LD_BOUND), Extras/von_koch_zeta.ml      *)
(* (vk_admissible, vk_order, VK_LOCAL, VK_XI_WINDOW_DISC),                   *)
(* Extras/von_koch_cesaro.ml (VK_LD_ZERO_DECAY) and                          *)
(* Extras/von_koch_contour.ml (VK_LD_ZEROS_FINITE, VK_LINE_INTEGRAL_BOUND).  *)
(* Of HOL Light it uses POLE_LEMMA_OPEN and the lemmas on path integrals of  *)
(* Multivariate/cauchy.ml, the lemmas on rpow, log and atn of                *)
(* Multivariate/transcendentals.ml, SEGMENT_SUBSET_CONVEX                    *)
(* (Multivariate/convex.ml), RECTANGLE_SHIFT, SIDE_INTEGRAL_BOUND and        *)
(* SEGMENT_COMPONENTS (Sieve/perron.ml), REAL_LE_DIV_BOTH (Sieve/nt.ml) and  *)
(* LOG_2_BOUNDS (Examples/mangoldt.ml); and LIB_PF_LE_EPS of                 *)
(* Tensor/lib_positive_functional.ml. All of these are read by the load of   *)
(* Extras/lindelof_hypothesis.ml and Extras/von_koch_cesaro.ml, which read   *)
(* the proof of the Riemann hypothesis first.                                *)
(* ========================================================================= *)

type_invention_error := false;;
needs "Extras/littlewood_pole_kernel.ml";;
type_invention_error := false;;
needs "Extras/lindelof_hypothesis.ml";;
type_invention_error := false;;
needs "Extras/von_koch_zeta.ml";;
type_invention_error := false;;
needs "Extras/von_koch_cesaro.ml";;
type_invention_error := false;;
needs "Extras/von_koch_contour.ml";;
type_invention_error := false;;
needs "Tensor/lib_positive_functional.ml";;
type_invention_error := false;;
needs "Multivariate/cauchy.ml";;
type_invention_error := false;;
needs "Multivariate/realanalysis.ml";;
type_invention_error := false;;
needs "Examples/mangoldt.ml";;
type_invention_error := false;;
needs "Sieve/nt.ml";;
type_invention_error := false;;
needs "Sieve/perron.ml";;
prioritize_num();;
prioritize_complex();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* The kernel. For real numbers x > 0 and y > 1 and a complex number a,      *)
(* lwk_kernel x y a is the function                                          *)
(*    w |-> ((x y)^(w - a) - x^(w - a)) / (log y (w - a)),                   *)
(* with the value 1 at a, where x^u is written cexp(Cx(log x) * u).          *)
(* LWK_KERNEL_HOLOMORPHIC: it is holomorphic on every set. For the function  *)
(* h(w) = (x y)^(w - a) - x^(w - a) is entire with h(a) = 0 and the          *)
(* derivative log(x y) - log x = log y at a, so that its difference quotient *)
(* at a, with the value log y at a, is entire (POLE_LEMMA_OPEN of            *)
(* Multivariate/cauchy.ml); the kernel is that quotient divided by log y.    *)
(* LWK_KERNEL_POLE: its value at a is 1.                                     *)
(* ------------------------------------------------------------------------- *)

let lwk_kernel = new_definition
 `lwk_kernel x y a w =
    if w = a then Cx(&1)
    else (cexp(Cx(log(x * y)) * (w - a)) - cexp(Cx(log x) * (w - a))) /
         (Cx(log y) * (w - a))`;;

let LWK_KERNEL_HOLOMORPHIC = prove
 (`!x y a s. &0 < x /\ &1 < y ==> lwk_kernel x y a holomorphic_on s`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC HOLOMORPHIC_ON_SUBSET THEN
  EXISTS_TAC `(:complex)` THEN REWRITE_TAC[SUBSET_UNIV] THEN
  SUBGOAL_THEN `&0 < y /\ &0 < log y` STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[LOG_POS_LT] THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  ABBREV_TAC
   `h = \w. cexp(Cx(log(x * y)) * (w - a)) - cexp(Cx(log x) * (w - a))` THEN
  SUBGOAL_THEN
   `(h:complex->complex) holomorphic_on (:complex) /\
    h a = Cx(&0) /\ complex_derivative h a = Cx(log y)`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "h" THEN
    REWRITE_TAC[COMPLEX_SUB_REFL; COMPLEX_MUL_RZERO; CEXP_0] THEN
    REPEAT CONJ_TAC THENL
     [REWRITE_TAC[HOLOMORPHIC_ON_DIFFERENTIABLE] THEN REPEAT STRIP_TAC THEN
      MATCH_MP_TAC COMPLEX_DIFFERENTIABLE_AT_WITHIN THEN
      COMPLEX_DIFFERENTIABLE_TAC;
      MATCH_MP_TAC HAS_COMPLEX_DERIVATIVE_DERIVATIVE THEN
      COMPLEX_DIFF_TAC THEN
      REWRITE_TAC[COMPLEX_SUB_REFL; COMPLEX_MUL_RZERO; CEXP_0] THEN
      ASM_SIMP_TAC[LOG_MUL; CX_ADD] THEN CONV_TAC COMPLEX_RING];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`h:complex->complex`; `(:complex)`; `a:complex`]
    POLE_LEMMA_OPEN) THEN
  ASM_REWRITE_TAC[OPEN_UNIV; COMPLEX_SUB_RZERO] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `lwk_kernel x y a =
    \w. inv(Cx(log y)) * (if w = a then Cx(log y) else h w / (w - a))`
  SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM; lwk_kernel] THEN X_GEN_TAC `w:complex` THEN
    EXPAND_TAC "h" THEN COND_CASES_TAC THEN ASM_REWRITE_TAC[] THENL
     [CONV_TAC SYM_CONV THEN MATCH_MP_TAC COMPLEX_MUL_LINV THEN
      REWRITE_TAC[CX_INJ] THEN ASM_REAL_ARITH_TAC;
      REWRITE_TAC[complex_div; COMPLEX_INV_MUL] THEN CONV_TAC COMPLEX_RING];
    MATCH_MP_TAC HOLOMORPHIC_ON_MUL THEN
    ASM_REWRITE_TAC[HOLOMORPHIC_ON_CONST]]);;

let LWK_KERNEL_POLE = prove
 (`!x y a. lwk_kernel x y a a = Cx(&1)`,
  REWRITE_TAC[lwk_kernel]);;

(* ------------------------------------------------------------------------- *)
(* The bounds of the kernel divided by w - a.                                *)
(* LWK_KERNEL_BOUND: for w other than a its modulus is at most               *)
(* ((x y)^r + x^r) / log y / |w - a|^2, where r = Re(w - a). For the modulus *)
(* of cexp(Cx(log x) * u) is exp(log x Re u) = x^(Re u) (NORM_CEXP).         *)
(* LWK_KERNEL_BOUND_LEFT: for x >= 1, a = sg > 1/2 and Re w <= 1/2 it is at  *)
(* most (2 x^(1/2 - sg) / log y) / |w - sg|^2. For then r <= 1/2 - sg < 0,   *)
(* so that x^r <= x^(1/2 - sg) and (x y)^r = x^r y^r <= x^r                  *)
(* (RPOW_MONO_LE, RPOW_MUL).                                                 *)
(* LWK_KERNEL_BOUND_RIGHT: for x >= 1, a = sg, b >= 0 and Re w <= sg + b it  *)
(* is at most (2 (x y)^b / log y) / |w - sg|^2. For then r <= b, so that     *)
(* (x y)^r <= (x y)^b and x^r <= x^b <= (x y)^b (RPOW_MONO_LE, RPOW_LE2).    *)
(* ------------------------------------------------------------------------- *)

let LWK_KERNEL_BOUND = prove
 (`!x y a w. &0 < x /\ &1 < y /\ ~(w = a)
             ==> norm(lwk_kernel x y a w / (w - a))
                 <= (((x * y) rpow Re(w - a) + x rpow Re(w - a)) / log y) /
                    norm(w - a) pow 2`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `&0 < y /\ &0 < log y /\ &0 < x * y /\ &0 < norm(w - a:complex)`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[LOG_POS_LT; COMPLEX_NORM_NZ; COMPLEX_SUB_0] THEN
    SUBGOAL_THEN `&0 < y` ASSUME_TAC THENL
     [ASM_REAL_ARITH_TAC; ASM_SIMP_TAC[REAL_LT_MUL]];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[lwk_kernel; COMPLEX_NORM_DIV; COMPLEX_NORM_MUL;
                  COMPLEX_NORM_CX] THEN
  ASM_SIMP_TAC[REAL_ARITH `&0 < l ==> abs l = l`] THEN
  REWRITE_TAC[real_div; REAL_INV_MUL; REAL_POW_2; GSYM REAL_MUL_ASSOC] THEN
  MATCH_MP_TAC REAL_LE_RMUL THEN CONJ_TAC THENL
   [ALL_TAC;
    REPEAT(MATCH_MP_TAC REAL_LE_MUL THEN CONJ_TAC) THEN
    ASM_SIMP_TAC[REAL_LE_INV_EQ; REAL_LT_IMP_LE]] THEN
  MATCH_MP_TAC(NORM_ARITH
   `norm(p:complex) = a /\ norm(q:complex) = b ==> norm(p - q) <= a + b`) THEN
  ASM_REWRITE_TAC[NORM_CEXP; RE_MUL_CX; rpow] THEN
  REWRITE_TAC[REAL_MUL_SYM]);;

let LWK_KERNEL_BOUND_LEFT = prove
 (`!x y sg w. &1 <= x /\ &1 < y /\ &1 / &2 < sg /\ Re w <= &1 / &2
              ==> norm(lwk_kernel x y (Cx sg) w / (w - Cx sg))
                  <= (&2 * x rpow (&1 / &2 - sg) / log y) /
                     norm(w - Cx sg) pow 2`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `~(w = Cx sg)` ASSUME_TAC THENL
   [DISCH_THEN SUBST_ALL_TAC THEN
    UNDISCH_TAC `Re(Cx sg) <= &1 / &2` THEN REWRITE_TAC[RE_CX] THEN
    ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 < x /\ &1 <= y /\ &0 < log y` STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[LOG_POS_LT] THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  MP_TAC(SPECL [`x:real`; `y:real`; `Cx sg`; `w:complex`]
    LWK_KERNEL_BOUND) THEN
  ASM_REWRITE_TAC[RE_SUB; RE_CX] THEN
  MATCH_MP_TAC(REAL_ARITH `(a:real) <= b ==> n <= a ==> n <= b`) THEN
  SUBGOAL_THEN `&0 < norm(w - Cx sg) pow 2` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_POW_LT THEN
    ASM_REWRITE_TAC[COMPLEX_NORM_NZ; COMPLEX_SUB_0];
    ALL_TAC] THEN
  REWRITE_TAC[REAL_ARITH `&2 * a / b = (&2 * a) / b`] THEN
  ASM_SIMP_TAC[REAL_LE_DIV2_EQ] THEN
  SUBGOAL_THEN
   `x rpow (Re w - sg) <= x rpow (&1 / &2 - sg) /\
    &0 <= x rpow (Re w - sg) /\ &0 <= y rpow (Re w - sg) /\
    y rpow (Re w - sg) <= &1`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[RPOW_POS_LE; REAL_LT_IMP_LE;
                 REAL_ARITH `&1 <= y ==> &0 <= y`] THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC RPOW_MONO_LE THEN ASM_REAL_ARITH_TAC;
      GEN_REWRITE_TAC RAND_CONV [GSYM(SPEC `y:real` RPOW_0)] THEN
      MATCH_MP_TAC RPOW_MONO_LE THEN ASM_REAL_ARITH_TAC];
    ALL_TAC] THEN
  REWRITE_TAC[RPOW_MUL] THEN
  MATCH_MP_TAC(REAL_ARITH
   `a * b <= a * &1 /\ a <= c ==> a * b + a <= &2 * c`) THEN
  ASM_SIMP_TAC[REAL_LE_LMUL]);;

let LWK_KERNEL_BOUND_RIGHT = prove
 (`!x y sg b w. &1 <= x /\ &1 < y /\ &0 <= b /\ Re w <= sg + b /\
                ~(w = Cx sg)
                ==> norm(lwk_kernel x y (Cx sg) w / (w - Cx sg))
                    <= (&2 * (x * y) rpow b / log y) /
                       norm(w - Cx sg) pow 2`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `&0 < x /\ &1 <= y /\ &0 < log y` STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[LOG_POS_LT] THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `&1 <= x * y /\ x <= x * y` STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [MATCH_MP_TAC(REAL_ARITH `&1 * &1 <= p ==> &1 <= p`) THEN
      MATCH_MP_TAC REAL_LE_MUL2 THEN ASM_REAL_ARITH_TAC;
      GEN_REWRITE_TAC LAND_CONV [GSYM REAL_MUL_RID] THEN
      MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REAL_ARITH_TAC];
    ALL_TAC] THEN
  MP_TAC(SPECL [`x:real`; `y:real`; `Cx sg`; `w:complex`]
    LWK_KERNEL_BOUND) THEN
  ASM_REWRITE_TAC[RE_SUB; RE_CX] THEN
  MATCH_MP_TAC(REAL_ARITH `(a:real) <= b ==> n <= a ==> n <= b`) THEN
  SUBGOAL_THEN `&0 < norm(w - Cx sg) pow 2` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_POW_LT THEN
    ASM_REWRITE_TAC[COMPLEX_NORM_NZ; COMPLEX_SUB_0];
    ALL_TAC] THEN
  REWRITE_TAC[REAL_ARITH `&2 * a / b = (&2 * a) / b`] THEN
  ASM_SIMP_TAC[REAL_LE_DIV2_EQ] THEN
  MATCH_MP_TAC(REAL_ARITH
   `!r. p <= c /\ q <= r /\ r <= c ==> p + q <= &2 * c`) THEN
  EXISTS_TAC `x rpow b` THEN REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC RPOW_MONO_LE THEN ASM_REAL_ARITH_TAC;
    MATCH_MP_TAC RPOW_MONO_LE THEN ASM_REAL_ARITH_TAC;
    MATCH_MP_TAC RPOW_LE2 THEN ASM_REAL_ARITH_TAC]);;

(* ------------------------------------------------------------------------- *)
(* The two bounds that the explicit formula asks of the kernel.              *)
(* LWK_KERNEL_LEFT_LINE: at the point 9/20 + i t the kernel divided by       *)
(* w - sg is at most (1600 x^(1/2 - sg) / log y) / (1 + |t|)^2. By           *)
(* LWK_KERNEL_BOUND_LEFT, as |9/20 + i t - sg|^2 >= 1/400 + t^2 and          *)
(* (1 + |t|)^2 <= 800 (1/400 + t^2).                                         *)
(* LWK_KERNEL_STRIP: for 0 <= Re s <= 2 and |Im s| >= 1 it is at most        *)
(* (10 (x y)^2 / log y) / |s|^2. By LWK_KERNEL_BOUND_RIGHT with b = 2, as    *)
(* |s|^2 <= 4 + (Im s)^2 <= 5 (Im s)^2 <= 5 |s - sg|^2. The two divisions    *)
(* are compared by REAL_LE_DIV_BOTH of Sieve/nt.ml.                          *)
(* ------------------------------------------------------------------------- *)

let LWK_KERNEL_LEFT_LINE = prove
 (`!x y sg t.
         &1 <= x /\ &1 < y /\ &1 / &2 < sg
         ==> norm(lwk_kernel x y (Cx sg) (Cx(&9 / &20) + ii * Cx t) /
                  ((Cx(&9 / &20) + ii * Cx t) - Cx sg))
             <= (&1600 * x rpow (&1 / &2 - sg) / log y) *
                &1 / (&1 + abs t) pow 2`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`x:real`; `y:real`; `sg:real`; `Cx(&9 / &20) + ii * Cx t`]
    LWK_KERNEL_BOUND_LEFT) THEN
  ASM_REWRITE_TAC[RE_ADD; RE_CX; RE_MUL_II; IM_CX; REAL_NEG_0;
                  REAL_ADD_RID] THEN
  ANTS_TAC THENL [CONV_TAC REAL_RAT_REDUCE_CONV; ALL_TAC] THEN
  MATCH_MP_TAC(REAL_ARITH `(a:real) <= b ==> n <= a ==> n <= b`) THEN
  ABBREV_TAC `B = &2 * x rpow (&1 / &2 - sg) / log y` THEN
  SUBGOAL_THEN `&0 <= B` ASSUME_TAC THENL
   [EXPAND_TAC "B" THEN MATCH_MP_TAC REAL_LE_MUL THEN
    REWRITE_TAC[REAL_POS] THEN MATCH_MP_TAC REAL_LE_DIV THEN CONJ_TAC THENL
     [MATCH_MP_TAC RPOW_POS_LE; MATCH_MP_TAC LOG_POS] THEN
    ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(&1600 * x rpow (&1 / &2 - sg) / log y) * &1 / (&1 + abs t) pow 2 =
    (&800 * B) / (&1 + abs t) pow 2`
  SUBST1_TAC THENL
   [EXPAND_TAC "B" THEN REWRITE_TAC[real_div] THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  REWRITE_TAC[COMPLEX_SQNORM; RE_SUB; IM_SUB; RE_ADD; IM_ADD; RE_CX; IM_CX;
              RE_MUL_II; IM_MUL_II; REAL_NEG_0; REAL_ADD_RID; REAL_ADD_LID;
              REAL_SUB_RZERO] THEN
  ABBREV_TAC `n = (&9 / &20 - sg) pow 2 + t pow 2` THEN
  SUBGOAL_THEN `B / n = (&800 * B) / (&800 * n)` SUBST1_TAC THENL
   [REWRITE_TAC[real_div; REAL_INV_MUL] THEN
    CONV_TAC REAL_RAT_REDUCE_CONV THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  MATCH_MP_TAC REAL_LE_DIV_BOTH THEN
  REWRITE_TAC[REAL_LE_REFL] THEN REPEAT CONJ_TAC THENL
   [ASM_REAL_ARITH_TAC;
    MATCH_MP_TAC REAL_POW_LT THEN REAL_ARITH_TAC;
    EXPAND_TAC "n" THEN
    SUBGOAL_THEN `(&1 / &20) pow 2 <= (&9 / &20 - sg) pow 2` MP_TAC THENL
     [REWRITE_TAC[GSYM REAL_LE_SQUARE_ABS] THEN ASM_REAL_ARITH_TAC;
      ALL_TAC] THEN
    SPEC_TAC(`(&9 / &20 - sg) pow 2`,`s2:real`) THEN GEN_TAC THEN
    ONCE_REWRITE_TAC[GSYM REAL_POW2_ABS] THEN
    MP_TAC(SPEC `&1 - abs t` REAL_LE_POW_2) THEN
    MP_TAC(SPEC `abs t` REAL_LE_POW_2) THEN
    REWRITE_TAC[REAL_ABS_ABS; REAL_ABS_NUM] THEN
    CONV_TAC REAL_RAT_REDUCE_CONV THEN REWRITE_TAC[REAL_POW_2] THEN
    REAL_ARITH_TAC]);;

let LWK_KERNEL_STRIP = prove
 (`!x y sg s.
         &1 <= x /\ &1 < y /\ &0 <= sg /\
         &0 <= Re s /\ Re s <= &2 /\ &1 <= abs(Im s)
         ==> norm(lwk_kernel x y (Cx sg) s / (s - Cx sg))
             <= (&10 * (x * y) rpow &2 / log y) / norm s pow 2`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`x:real`; `y:real`; `sg:real`; `&2`; `s:complex`]
    LWK_KERNEL_BOUND_RIGHT) THEN
  ASM_REWRITE_TAC[REAL_POS] THEN ANTS_TAC THENL
   [CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    DISCH_THEN SUBST_ALL_TAC THEN
    UNDISCH_TAC `&1 <= abs(Im(Cx sg))` THEN REWRITE_TAC[IM_CX] THEN
    REAL_ARITH_TAC;
    ALL_TAC] THEN
  MATCH_MP_TAC(REAL_ARITH `(a:real) <= b ==> n <= a ==> n <= b`) THEN
  ABBREV_TAC `B = &2 * (x * y) rpow &2 / log y` THEN
  SUBGOAL_THEN `&0 <= B` ASSUME_TAC THENL
   [EXPAND_TAC "B" THEN MATCH_MP_TAC REAL_LE_MUL THEN
    REWRITE_TAC[REAL_POS] THEN MATCH_MP_TAC REAL_LE_DIV THEN CONJ_TAC THENL
     [MATCH_MP_TAC RPOW_POS_LE THEN MATCH_MP_TAC REAL_LE_MUL;
      MATCH_MP_TAC LOG_POS] THEN
    ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `&10 * (x * y) rpow &2 / log y = &5 * B` SUBST1_TAC THENL
   [EXPAND_TAC "B" THEN REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN
   `B / norm(s - Cx sg) pow 2 = (&5 * B) / (&5 * norm(s - Cx sg) pow 2)`
  SUBST1_TAC THENL
   [REWRITE_TAC[real_div; REAL_INV_MUL] THEN
    CONV_TAC REAL_RAT_REDUCE_CONV THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  MATCH_MP_TAC REAL_LE_DIV_BOTH THEN
  REWRITE_TAC[REAL_LE_REFL] THEN
  SUBGOAL_THEN `&1 pow 2 <= Im s pow 2 /\ Re s pow 2 <= &2 pow 2`
  MP_TAC THENL
   [REWRITE_TAC[GSYM REAL_LE_SQUARE_ABS] THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  REWRITE_TAC[COMPLEX_SQNORM; RE_SUB; IM_SUB; RE_CX; IM_CX;
              REAL_SUB_RZERO] THEN
  MP_TAC(SPEC `Re s - sg` REAL_LE_POW_2) THEN
  MP_TAC(SPEC `Re s` REAL_LE_POW_2) THEN
  CONV_TAC REAL_RAT_REDUCE_CONV THEN ASM_REAL_ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* Where the hypothesis on the zeros acts: the sum of the m(z)/|z - sg|^2    *)
(* over the zeros z of g with |Im z| < Th is at most                         *)
(* (Re g'/g(sg) + C l0)/(sg - 1/2) + C l0, where l0 = log K + m + 1, for     *)
(* 1/2 < sg <= 2 and every Th. The local formula VK_LOCAL of                 *)
(* Extras/von_koch_zeta.ml at the height 0 gives a list rho(1), ..., rho(n)  *)
(* of zeros of g in the disc |s - 2| <= 7/4 such that every zero of the disc *)
(* |s - 2| <= 33/20 occurs in it as often as its order says, and g'/g(s) is  *)
(* the sum of the 1/(s - rho(i)) up to C0 (log K + (m + 1) log 2) at the     *)
(* points s of the smaller disc that are no zeros. The point sg is in the    *)
(* smaller disc, and so is every zero with |Im z| <= 1/2                     *)
(* (VK_XI_WINDOW_DISC). The members of the list lie on the critical line, so *)
(* that Re(1/(sg - rho(i))) = (sg - 1/2)/|rho(i) - sg|^2, which is not       *)
(* negative. The sum over the list is the sum over its image, each zero with *)
(* its multiplicity in the list (SUM_IMAGE_GEN), and the zeros with          *)
(* |Im z| <= 1/2 are a part of the image: the sum of the m(z)/|z - sg|^2     *)
(* over them is at most the sum of the Re(1/(sg - rho(i)))/(sg - 1/2) over   *)
(* the list, which is at most (Re g'/g(sg) + |C0| l0)/(sg - 1/2). For a zero *)
(* z with |Im z| > 1/2, 1 + |z| <= 4 |z - sg|, so that                       *)
(* 1/|z - sg|^2 <= 16/(1 + |z|)^2; and VK_LD_ZERO_DECAY of                   *)
(* Extras/von_koch_cesaro.ml with N = 1 bounds the sum of the                *)
(* m(z)/(1 + |z|)^2 over all the zeros with |Im z| < Th by                   *)
(* C3 (log K + (m + 1) log 2). The set of these zeros is finite              *)
(* (VK_LD_ZEROS_FINITE of Extras/von_koch_contour.ml). The constant is       *)
(* |C0| + 16 |C3|.                                                           *)
(* ------------------------------------------------------------------------- *)

let LWK_ZERO_SUM_POISSON = prove
 (`?C. !m K g sg Th.
         vk_admissible m K g /\
         (!s. g s = Cx(&0) /\ &0 < Re s ==> Re s = &1 / &2) /\
         &1 / &2 < sg /\ sg <= &2
         ==> sum {z | g z = Cx(&0) /\ &0 < Re z /\ abs(Im z) < Th}
                 (\z. &(vk_order g z) / norm(z - Cx sg) pow 2)
             <= (Re(complex_derivative g (Cx sg) / g(Cx sg)) +
                 C * (log K + &m + &1)) / (sg - &1 / &2) +
                C * (log K + &m + &1)`,
  X_CHOOSE_TAC `C0:real` VK_LOCAL THEN
  X_CHOOSE_TAC `C3:real` VK_LD_ZERO_DECAY THEN
  EXISTS_TAC `abs C0 + &16 * abs C3` THEN
  MAP_EVERY X_GEN_TAC
   [`m:num`; `K:real`; `g:complex->complex`; `sg:real`; `Th:real`] THEN
  INTRO_TAC "adm zh s1 s2" THEN
  USE_THEN "adm" (ASSUME_TAC o CONJUNCT1 o CONJUNCT2 o
    GEN_REWRITE_RULE I [vk_admissible]) THEN
  ABBREV_TAC `l0 = log K + &m + &1` THEN
  ABBREV_TAC `l1 = log K + (&m + &1) * log(&2)` THEN
  ABBREV_TAC `dl = sg - &1 / &2` THEN
  SUBGOAL_THEN `&0 < dl` ASSUME_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `&0 <= l1 /\ l1 <= l0` STRIP_ASSUME_TAC THENL
   [MAP_EVERY EXPAND_TAC ["l1"; "l0"] THEN
    SUBGOAL_THEN `&0 <= log K` ASSUME_TAC THENL
     [MATCH_MP_TAC LOG_POS THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN
     `&0 <= (&m + &1) * log(&2) /\ (&m + &1) * log(&2) <= (&m + &1) * &1`
    MP_TAC THENL
     [CONJ_TAC THENL
       [MATCH_MP_TAC REAL_LE_MUL; MATCH_MP_TAC REAL_LE_LMUL] THEN
      MP_TAC LOG_2_BOUNDS THEN MP_TAC(SPEC `m:num` REAL_POS) THEN
      REAL_ARITH_TAC;
      ASM_REAL_ARITH_TAC];
    ALL_TAC] THEN
  USE_THEN "adm" (fun th ->
    FIRST_X_ASSUM(MP_TAC o SPEC `&0` o C MATCH_MP th)) THEN
  ASM_REWRITE_TAC[REAL_ABS_NUM; REAL_ADD_LID] THEN
  INTRO_TAC "@n rho. r1 r2 r3 r4 r5" THEN
  ABBREV_TAC `s0 = Cx sg` THEN
  SUBGOAL_THEN `!i. 1 <= i /\ i <= n ==> Re(rho i) = &1 / &2`
  (LABEL_TAC "line") THENL
   [X_GEN_TAC `i:num` THEN STRIP_TAC THEN
    USE_THEN "zh" MATCH_MP_TAC THEN
    USE_THEN "r1" (MP_TAC o SPEC `i:num`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    MP_TAC(SPEC `(rho:num->complex) i - (Cx(&2) + ii * Cx(&0))`
      COMPLEX_NORM_GE_RE_IM) THEN
    REWRITE_TAC[RE_SUB; RE_ADD; RE_CX; RE_MUL_II; IM_CX] THEN
    ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!z. Re z = &1 / &2 ==> Re(inv(s0 - z)) = dl / norm(z - s0) pow 2`
  (LABEL_TAC "poisson") THENL
   [X_GEN_TAC `z:complex` THEN DISCH_TAC THEN EXPAND_TAC "s0" THEN
    REWRITE_TAC[complex_inv; RE; COMPLEX_SQNORM; RE_SUB; IM_SUB; RE_CX;
                IM_CX] THEN
    ASM_REWRITE_TAC[] THEN AP_TERM_TAC THEN EXPAND_TAC "dl" THEN
    CONV_TAC REAL_RING;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `~(g(s0:complex) = Cx(&0)) /\
    norm(s0 - (Cx(&2) + ii * Cx(&0))) <= &33 / &20`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [DISCH_TAC THEN USE_THEN "zh" (MP_TAC o SPEC `s0:complex`) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
      EXPAND_TAC "s0" THEN REWRITE_TAC[RE_CX] THEN ASM_REAL_ARITH_TAC;
      MATCH_MP_TAC VK_XI_WINDOW_DISC THEN EXPAND_TAC "s0" THEN
      REWRITE_TAC[RE_CX; IM_CX] THEN ASM_REAL_ARITH_TAC];
    ALL_TAC] THEN
  USE_THEN "r4" (MP_TAC o SPEC `s0:complex`) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
  SUBGOAL_THEN
   `sum(1..n) (\i. Re(inv(s0 - rho i)))
    <= Re(complex_derivative g s0 / g s0) + abs C0 * l0`
  ASSUME_TAC THENL
   [SIMP_TAC[GSYM RE_VSUM; FINITE_NUMSEG] THEN
    MATCH_MP_TAC(REAL_ARITH `abs(a - b) <= c ==> b <= a + c`) THEN
    REWRITE_TAC[GSYM RE_SUB] THEN
    TRANS_TAC REAL_LE_TRANS
     `norm(complex_derivative g s0 / g s0 -
           vsum(1..n) (\i. inv(s0 - rho i)))` THEN
    REWRITE_TAC[COMPLEX_NORM_GE_RE_IM] THEN
    TRANS_TAC REAL_LE_TRANS `(C0:real) * l1` THEN ASM_REWRITE_TAC[] THEN
    TRANS_TAC REAL_LE_TRANS `abs C0 * l1` THEN CONJ_TAC THENL
     [MATCH_MP_TAC REAL_LE_RMUL THEN ASM_REWRITE_TAC[REAL_ABS_LE];
      MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REWRITE_TAC[REAL_ABS_POS]];
    ALL_TAC] THEN
  ABBREV_TAC `Zs = {z | g z = Cx(&0) /\ &0 < Re z /\ abs(Im z) < Th}` THEN
  SUBGOAL_THEN `FINITE(Zs:complex->bool)` ASSUME_TAC THENL
   [EXPAND_TAC "Zs" THEN MATCH_MP_TAC VK_LD_ZEROS_FINITE THEN
    MAP_EVERY EXISTS_TAC [`m:num`; `K:real`] THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!z. z IN Zs ==> (g:complex->complex) z = Cx(&0) /\ Re z = &1 / &2`
  (LABEL_TAC "zs") THENL
   [EXPAND_TAC "Zs" THEN REWRITE_TAC[IN_ELIM_THM] THEN ASM_MESON_TAC[];
    ALL_TAC] THEN
  ABBREV_TAC `Z1 = {z | z IN Zs /\ abs(Im z) <= &1 / &2}` THEN
  SUBGOAL_THEN
   `sum Z1 (\z. &(vk_order g z) / norm(z - s0) pow 2)
    <= sum(1..n) (\i. Re(inv(s0 - rho i))) / dl`
  ASSUME_TAC THENL
   [SUBGOAL_THEN
     `!z. z IN Z1
          ==> norm(z - (Cx(&2) + ii * Cx(&0))) <= &33 / &20 /\
              (g:complex->complex) z = Cx(&0) /\ Re z = &1 / &2`
    ASSUME_TAC THENL
     [EXPAND_TAC "Z1" THEN REWRITE_TAC[IN_ELIM_THM] THEN
      X_GEN_TAC `z:complex` THEN STRIP_TAC THEN
      USE_THEN "zs" (MP_TAC o SPEC `z:complex`) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
      STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC VK_XI_WINDOW_DISC THEN ASM_REWRITE_TAC[] THEN
      ASM_REAL_ARITH_TAC;
      ALL_TAC] THEN
    SUBGOAL_THEN `Z1 SUBSET IMAGE (rho:num->complex) (1..n)` ASSUME_TAC THENL
     [REWRITE_TAC[SUBSET; IN_IMAGE; IN_NUMSEG] THEN X_GEN_TAC `z:complex` THEN
      DISCH_TAC THEN USE_THEN "r3" (MP_TAC o SPEC `z:complex`) THEN
      ANTS_TAC THENL
       [FIRST_ASSUM(MP_TAC o SPEC `z:complex`) THEN
        ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
        STRIP_TAC THEN ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC;
        MESON_TAC[]];
      ALL_TAC] THEN
    SUBGOAL_THEN `FINITE(IMAGE (rho:num->complex) (1..n))` ASSUME_TAC THENL
     [SIMP_TAC[FINITE_IMAGE; FINITE_NUMSEG]; ALL_TAC] THEN
    TRANS_TAC REAL_LE_TRANS
     `sum (IMAGE (rho:num->complex) (1..n))
          (\z. &(CARD {i | 1 <= i /\ i <= n /\ rho i = z}) *
               Re(inv(s0 - z)) / dl)` THEN
    CONJ_TAC THENL
     [TRANS_TAC REAL_LE_TRANS
       `sum Z1 (\z. &(CARD {i | 1 <= i /\ i <= n /\
                               (rho:num->complex) i = z}) *
                    Re(inv(s0 - z)) / dl)` THEN
      CONJ_TAC THENL
       [MATCH_MP_TAC REAL_EQ_IMP_LE THEN MATCH_MP_TAC SUM_EQ THEN
        X_GEN_TAC `z:complex` THEN DISCH_TAC THEN REWRITE_TAC[] THEN
        FIRST_ASSUM(MP_TAC o SPEC `z:complex`) THEN
        ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
        STRIP_TAC THEN ASM_SIMP_TAC[] THEN REWRITE_TAC[real_div] THEN
        SPEC_TAC(`inv(norm(z - s0:complex) pow 2)`,`w:real`) THEN GEN_TAC THEN
        UNDISCH_TAC `&0 < dl` THEN CONV_TAC REAL_FIELD;
        MATCH_MP_TAC SUM_SUBSET_SIMPLE THEN ASM_REWRITE_TAC[] THEN
        REWRITE_TAC[IN_DIFF; IN_IMAGE; IN_NUMSEG] THEN
        X_GEN_TAC `z:complex` THEN
        DISCH_THEN(CONJUNCTS_THEN2
         (X_CHOOSE_THEN `i:num` (CONJUNCTS_THEN2 SUBST_ALL_TAC
            STRIP_ASSUME_TAC)) ASSUME_TAC) THEN
        MATCH_MP_TAC REAL_LE_MUL THEN REWRITE_TAC[REAL_POS] THEN
        MATCH_MP_TAC REAL_LE_DIV THEN
        CONJ_TAC THENL [ALL_TAC; ASM_REAL_ARITH_TAC] THEN
        REWRITE_TAC[RE_COMPLEX_INV_GE_0] THEN EXPAND_TAC "s0" THEN
        REWRITE_TAC[RE_SUB; RE_CX] THEN
        USE_THEN "line" (MP_TAC o SPEC `i:num`) THEN
        ANTS_TAC THENL [ASM_REWRITE_TAC[]; ASM_REAL_ARITH_TAC]];
      MATCH_MP_TAC REAL_EQ_IMP_LE THEN
      SUBGOAL_THEN
       `sum(1..n) (\i. Re(inv(s0 - rho i))) / dl =
        sum(1..n) (\i. Re(inv(s0 - (rho:num->complex) i)) / dl)`
      SUBST1_TAC THENL [REWRITE_TAC[real_div; SUM_RMUL]; ALL_TAC] THEN
      MP_TAC(ISPECL [`rho:num->complex`;
                     `\i:num. Re(inv(s0 - (rho:num->complex) i)) / dl`;
                     `1..n`] SUM_IMAGE_GEN) THEN
      REWRITE_TAC[FINITE_NUMSEG] THEN DISCH_THEN SUBST1_TAC THEN
      MATCH_MP_TAC SUM_EQ THEN X_GEN_TAC `z:complex` THEN DISCH_TAC THEN
      REWRITE_TAC[] THEN
      TRANS_TAC EQ_TRANS
       `sum {i | i IN 1..n /\ (rho:num->complex) i = z}
            (\i. Re(inv(s0 - z)) / dl)` THEN
      CONJ_TAC THENL
       [SIMP_TAC[SUM_CONST; FINITE_RESTRICT; FINITE_NUMSEG] THEN
        REWRITE_TAC[IN_NUMSEG; CONJ_ASSOC];
        MATCH_MP_TAC SUM_EQ THEN REWRITE_TAC[IN_ELIM_THM] THEN
        SIMP_TAC[]]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `sum Zs (\z. &(vk_order g z) * &1 / (&1 + norm z) pow 2) <= abs C3 * l0`
  ASSUME_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o SPECL
     [`m:num`; `K:real`; `g:complex->complex`]) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o SPECL [`&1`; `Th:real`]) THEN
    REWRITE_TAC[REAL_LE_REFL] THEN CONV_TAC REAL_RAT_REDUCE_CONV THEN
    ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC(REAL_ARITH `(a:real) <= b ==> x <= a ==> x <= b`) THEN
    TRANS_TAC REAL_LE_TRANS `abs C3 * l1` THEN CONJ_TAC THENL
     [MATCH_MP_TAC REAL_LE_RMUL THEN ASM_REWRITE_TAC[REAL_ABS_LE];
      MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REWRITE_TAC[REAL_ABS_POS]];
    ALL_TAC] THEN
  TRANS_TAC REAL_LE_TRANS
   `sum Z1 (\z. &(vk_order g z) / norm(z - s0) pow 2) +
    &16 * sum Zs (\z. &(vk_order g z) * &1 / (&1 + norm z) pow 2)` THEN
  CONJ_TAC THENL
   [EXPAND_TAC "Z1" THEN REWRITE_TAC[SUM_RESTRICT_SET; GSYM SUM_LMUL] THEN
    ASM_SIMP_TAC[GSYM SUM_ADD] THEN MATCH_MP_TAC SUM_LE THEN
    ASM_REWRITE_TAC[] THEN X_GEN_TAC `z:complex` THEN DISCH_TAC THEN
    REWRITE_TAC[] THEN COND_CASES_TAC THENL
     [MATCH_MP_TAC(REAL_ARITH `&0 <= y ==> x <= x + y`) THEN
      REPEAT(MATCH_MP_TAC REAL_LE_MUL THEN CONJ_TAC) THEN
      REWRITE_TAC[REAL_POS] THEN MATCH_MP_TAC REAL_LE_DIV THEN
      REWRITE_TAC[REAL_POS] THEN MATCH_MP_TAC REAL_POW_LE THEN
      MP_TAC(ISPEC `z:complex` NORM_POS_LE) THEN REAL_ARITH_TAC;
      ALL_TAC] THEN
    REWRITE_TAC[REAL_ADD_LID; real_div; REAL_MUL_LID] THEN
    GEN_REWRITE_TAC RAND_CONV [REAL_ARITH `&16 * m * i = m * &16 * i`] THEN
    MATCH_MP_TAC REAL_LE_LMUL THEN REWRITE_TAC[REAL_POS] THEN
    SUBGOAL_THEN `&0 < norm(z - s0:complex) /\
                  &1 + norm(z:complex) <= &4 * norm(z - s0)`
    STRIP_ASSUME_TAC THENL
     [USE_THEN "zs" (MP_TAC o SPEC `z:complex`) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
      STRIP_TAC THEN
      MP_TAC(SPEC `z - s0:complex` COMPLEX_NORM_GE_RE_IM) THEN
      MP_TAC(SPEC `z:complex` COMPLEX_NORM_LE_RE_IM) THEN
      EXPAND_TAC "s0" THEN REWRITE_TAC[IM_SUB; IM_CX; REAL_SUB_RZERO] THEN
      ASM_REAL_ARITH_TAC;
      ALL_TAC] THEN
    SUBGOAL_THEN
     `&0 < (&1 + norm(z:complex)) pow 2 /\
      (&1 + norm(z:complex)) pow 2 <= &16 * norm(z - s0:complex) pow 2`
    MP_TAC THENL
     [CONJ_TAC THENL
       [MATCH_MP_TAC REAL_POW_LT THEN
        MP_TAC(ISPEC `z:complex` NORM_POS_LE) THEN
        REAL_ARITH_TAC;
        TRANS_TAC REAL_LE_TRANS `(&4 * norm(z - s0:complex)) pow 2` THEN
        CONJ_TAC THENL
         [MATCH_MP_TAC REAL_POW_LE2 THEN ASM_REWRITE_TAC[] THEN
          MP_TAC(ISPEC `z:complex` NORM_POS_LE) THEN REAL_ARITH_TAC;
          REWRITE_TAC[REAL_POW_MUL] THEN REAL_ARITH_TAC]];
      ALL_TAC] THEN
    SPEC_TAC(`(&1 + norm(z:complex)) pow 2`,`b:real`) THEN
    SPEC_TAC(`norm(z - s0:complex) pow 2`,`a:real`) THEN
    REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `&16 * inv b = inv(b / &16)` SUBST1_TAC THENL
     [REWRITE_TAC[REAL_INV_DIV; real_div]; ALL_TAC] THEN
    MATCH_MP_TAC REAL_LE_INV2 THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `sum(1..n) (\i. Re(inv(s0 - rho i))) / dl
    <= (Re(complex_derivative g s0 / g s0) + abs C0 * l0) / dl`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[REAL_LE_DIV2_EQ]; ALL_TAC] THEN
  SUBGOAL_THEN
   `(Re(complex_derivative g s0 / g s0) + abs C0 * l0) / dl
    <= (Re(complex_derivative g s0 / g s0) +
        (abs C0 + &16 * abs C3) * l0) / dl`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[REAL_LE_DIV2_EQ] THEN
    MATCH_MP_TAC(REAL_ARITH
     `&0 <= c * l ==> r + a * l <= r + (a + c) * l`) THEN
    MATCH_MP_TAC REAL_LE_MUL THEN CONJ_TAC THENL
     [REAL_ARITH_TAC; ASM_REAL_ARITH_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 <= abs C0 * l0` MP_TAC THENL
   [MATCH_MP_TAC REAL_LE_MUL THEN CONJ_TAC THENL
     [REAL_ARITH_TAC; ASM_REAL_ARITH_TAC];
    ALL_TAC] THEN
  ASM_REAL_ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* The sum over the zeros for the kernel: the sum S of the                   *)
(* m(z) k(z)/(z - sg) over the zeros z with |Im z| < Th is at most           *)
(* (2 x^(1/2 - sg) / log y) ((|g'/g(sg)| + C l0)/(sg - 1/2) + C l0) in       *)
(* modulus, with a constant C >= 0. For the zeros have the real part 1/2, so *)
(* that each term is at most m(z) (2 x^(1/2 - sg) / log y) / |z - sg|^2      *)
(* (LWK_KERNEL_BOUND_LEFT), and the sum of the m(z)/|z - sg|^2 is bounded by *)
(* LWK_ZERO_SUM_POISSON, where Re g'/g(sg) <= |g'/g(sg)|.                    *)
(* ------------------------------------------------------------------------- *)

let LWK_SELBERG_ZEROS = prove
 (`?C. &0 <= C /\
       !m K g sg x y Th.
         vk_admissible m K g /\
         (!s. g s = Cx(&0) /\ &0 < Re s ==> Re s = &1 / &2) /\
         &1 / &2 < sg /\ sg <= &2 /\ &1 <= x /\ &1 < y
         ==> norm(vsum {z | g z = Cx(&0) /\ &0 < Re z /\ abs(Im z) < Th}
                       (\z. Cx(&(vk_order g z)) *
                            lwk_kernel x y (Cx sg) z / (z - Cx sg)))
             <= (&2 * x rpow (&1 / &2 - sg) / log y) *
                ((norm(complex_derivative g (Cx sg) / g(Cx sg)) +
                  C * (log K + &m + &1)) / (sg - &1 / &2) +
                 C * (log K + &m + &1))`,
  X_CHOOSE_TAC `C5:real` LWK_ZERO_SUM_POISSON THEN
  EXISTS_TAC `abs C5` THEN REWRITE_TAC[REAL_ABS_POS] THEN
  REPEAT GEN_TAC THEN INTRO_TAC "adm zh s1 s2 x y" THEN
  USE_THEN "adm" (ASSUME_TAC o CONJUNCT1 o CONJUNCT2 o
    GEN_REWRITE_RULE I [vk_admissible]) THEN
  FIRST_X_ASSUM(MP_TAC o SPECL
   [`m:num`; `K:real`; `g:complex->complex`; `sg:real`; `Th:real`]) THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC `B = &2 * x rpow (&1 / &2 - sg) / log y` THEN
  ABBREV_TAC `l0 = log K + &m + &1` THEN
  ABBREV_TAC `D = complex_derivative g (Cx sg) / g(Cx sg)` THEN
  DISCH_TAC THEN
  SUBGOAL_THEN `&0 <= B /\ &0 <= l0` STRIP_ASSUME_TAC THENL
   [MAP_EVERY EXPAND_TAC ["B"; "l0"] THEN CONJ_TAC THENL
     [MATCH_MP_TAC REAL_LE_MUL THEN REWRITE_TAC[REAL_POS] THEN
      MATCH_MP_TAC REAL_LE_DIV THEN CONJ_TAC THENL
       [MATCH_MP_TAC RPOW_POS_LE; MATCH_MP_TAC LOG_POS] THEN
      ASM_REAL_ARITH_TAC;
      SUBGOAL_THEN `&0 <= log K` MP_TAC THENL
       [MATCH_MP_TAC LOG_POS THEN ASM_REWRITE_TAC[]; REAL_ARITH_TAC]];
    ALL_TAC] THEN
  TRANS_TAC REAL_LE_TRANS
   `sum {z | g z = Cx(&0) /\ &0 < Re z /\ abs(Im z) < Th}
        (\z. B * &(vk_order g z) / norm(z - Cx sg) pow 2)` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC VSUM_NORM_LE THEN CONJ_TAC THENL
     [MATCH_MP_TAC VK_LD_ZEROS_FINITE THEN
      MAP_EVERY EXISTS_TAC [`m:num`; `K:real`] THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    X_GEN_TAC `z:complex` THEN REWRITE_TAC[IN_ELIM_THM] THEN STRIP_TAC THEN
    SUBGOAL_THEN `Re z = &1 / &2` ASSUME_TAC THENL
     [USE_THEN "zh" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    REWRITE_TAC[COMPLEX_NORM_MUL; COMPLEX_NORM_CX; REAL_ABS_NUM] THEN
    GEN_REWRITE_TAC RAND_CONV [REAL_ARITH `(B:real) * m / n = m * B / n`] THEN
    MATCH_MP_TAC REAL_LE_LMUL THEN REWRITE_TAC[REAL_POS] THEN
    EXPAND_TAC "B" THEN MATCH_MP_TAC LWK_KERNEL_BOUND_LEFT THEN
    ASM_REWRITE_TAC[REAL_LE_REFL];
    ALL_TAC] THEN
  REWRITE_TAC[SUM_LMUL] THEN MATCH_MP_TAC REAL_LE_LMUL THEN
  ASM_REWRITE_TAC[] THEN
  FIRST_X_ASSUM(MATCH_MP_TAC o MATCH_MP (REAL_ARITH
   `(s:real) <= a ==> a <= b ==> s <= b`)) THEN
  SUBGOAL_THEN `C5 * l0 <= abs C5 * l0` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_LE_RMUL THEN ASM_REWRITE_TAC[REAL_ABS_LE]; ALL_TAC] THEN
  MATCH_MP_TAC REAL_LE_ADD2 THEN ASM_REWRITE_TAC[] THEN
  ASM_SIMP_TAC[REAL_LE_DIV2_EQ; REAL_SUB_LT] THEN
  MP_TAC(SPEC `D:complex` COMPLEX_NORM_GE_RE_IM) THEN ASM_REAL_ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* The right side: for a function E holomorphic in Re w > 1 the integral of  *)
(* -g'/g E from 2 - i Th to 2 + i Th is at most pi M c0 / a                  *)
(* + C (m + 1) log(K (Th + 2)) R / Th^2, if |g'/g| <= M and                  *)
(* |E(w)| <= c0/(a^2 + (Im w)^2) on the line Re w = 1 + eta and              *)
(* |E| <= R/Th^2 on the segments of the heights Th and -Th between that line *)
(* and the line Re w = 2. The function -g'/g E is holomorphic in the convex  *)
(* half-plane Re w > 1, where g has no zero; a segment between two points of *)
(* that half-plane lies in it (SEGMENT_SUBSET_CONVEX); and RECTANGLE_SHIFT   *)
(* of Sieve/perron.ml gives the integral as the sum of the integrals over    *)
(* the segments from 2 - i Th to 1 + eta - i Th, from there to               *)
(* 1 + eta + i Th, and from there to 2 + i Th; this is the use of that lemma *)
(* in MF_CONTOUR of Extras/mertens_function.ml, for another integrand. On    *)
(* the two horizontal segments, of a length of at most 1, |g'/g| is at most  *)
(* 3 |C1| (m + 1) log(K (Th + 2)) by LH_LD_BOUND of                          *)
(* Extras/lindelof_hypothesis.ml with d = 1/2, and the integrals are bounded *)
(* by SIDE_INTEGRAL_BOUND. At the point 1 + eta + i Th (2 t - 1) of the      *)
(* vertical segment, 0 <= t <= 1, the integrand times the length 2 Th of the *)
(* segment is at most M c0 2 Th / (a^2 + (Th (2 t - 1))^2), which is the     *)
(* derivative of (M c0 / a) atn(Th (2 t - 1)/a); so the integral is at most  *)
(* the difference of the values of this primitive at 1 and at 0              *)
(* (VK_LINE_INTEGRAL_BOUND of Extras/von_koch_contour.ml), which is less     *)
(* than pi M c0 / a (ATN_BOUNDS). The constant is 6 |C1|.                    *)
(* ------------------------------------------------------------------------- *)

let LWK_RIGHT_SHIFT = prove
 (`?C. !m K g E eta M c0 a R Th.
         vk_admissible m K g /\
         (!s. g s = Cx(&0) /\ &0 < Re s ==> Re s = &1 / &2) /\
         E holomorphic_on {w | Re w > &1} /\
         &0 < eta /\ eta <= &1 /\ &0 < a /\ &0 <= c0 /\ &0 <= M /\ &0 <= R /\
         &1 <= Th /\
         (!w. Re w = &1 + eta
              ==> norm(complex_derivative g w / g w) <= M) /\
         (!w. Re w = &1 + eta
              ==> norm(E w) <= c0 / (a pow 2 + Im w pow 2)) /\
         (!w. &1 < Re w /\ Re w <= &2 /\ abs(Im w) = Th
              ==> norm(E w) <= R / Th pow 2)
         ==> norm(path_integral
                   (linepath(Cx(&2) + ii * Cx(--Th),Cx(&2) + ii * Cx Th))
                   (\w. --(complex_derivative g w / g w) * E w))
             <= pi * M * c0 / a +
                C * (&m + &1) * log(K * (Th + &2)) * R / Th pow 2`,
  X_CHOOSE_TAC `C1:real` LH_LD_BOUND THEN EXISTS_TAC `&6 * abs C1` THEN
  REPEAT GEN_TAC THEN
  INTRO_TAC "adm zh E e1 e2 a c0 M R th line1 line2 hor" THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`m:num`; `K:real`; `g:complex->complex`]) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o SPEC `&1 / &2`) THEN
  CONV_TAC REAL_RAT_REDUCE_CONV THEN DISCH_THEN(LABEL_TAC "ld") THEN
  USE_THEN "adm" (STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [vk_admissible]) THEN
  ABBREV_TAC `lg = (&m + &1) * log(K * (Th + &2))` THEN
  SUBGOAL_THEN `&0 <= lg` ASSUME_TAC THENL
   [EXPAND_TAC "lg" THEN MATCH_MP_TAC REAL_LE_MUL THEN
    CONJ_TAC THENL [REAL_ARITH_TAC; ALL_TAC] THEN
    MATCH_MP_TAC LOG_POS THEN
    MATCH_MP_TAC(REAL_ARITH `&1 * &1 <= x ==> &1 <= x`) THEN
    MATCH_MP_TAC REAL_LE_MUL2 THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  ABBREV_TAC
   `FF = \w. --(complex_derivative g w / g w) * (E:complex->complex) w` THEN
  SUBGOAL_THEN `(FF:complex->complex) holomorphic_on {w | Re w > &1}`
  ASSUME_TAC THENL
   [EXPAND_TAC "FF" THEN MATCH_MP_TAC HOLOMORPHIC_ON_MUL THEN
    ASM_REWRITE_TAC[ETA_AX] THEN MATCH_MP_TAC HOLOMORPHIC_ON_NEG THEN
    MATCH_MP_TAC HOLOMORPHIC_ON_DIV THEN REWRITE_TAC[ETA_AX] THEN
    REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC HOLOMORPHIC_ON_SUBSET THEN EXISTS_TAC `(:complex)` THEN
      REWRITE_TAC[SUBSET_UNIV] THEN
      MATCH_MP_TAC HOLOMORPHIC_COMPLEX_DERIVATIVE THEN
      ASM_REWRITE_TAC[OPEN_UNIV];
      ASM_MESON_TAC[HOLOMORPHIC_ON_SUBSET; SUBSET_UNIV];
      REWRITE_TAC[IN_ELIM_THM] THEN X_GEN_TAC `w:complex` THEN
      REPEAT STRIP_TAC THEN USE_THEN "zh" (MP_TAC o SPEC `w:complex`) THEN
      ANTS_TAC THENL
       [ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC; ASM_REAL_ARITH_TAC]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!p q. &1 < Re p /\ &1 < Re q
          ==> (FF:complex->complex) path_integrable_on linepath(p,q)`
  (LABEL_TAC "int") THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC PATH_INTEGRABLE_CONTINUOUS_LINEPATH THEN
    MATCH_MP_TAC CONTINUOUS_ON_SUBSET THEN EXISTS_TAC `{w | Re w > &1}` THEN
    ASM_SIMP_TAC[HOLOMORPHIC_ON_IMP_CONTINUOUS_ON] THEN
    MATCH_MP_TAC SEGMENT_SUBSET_CONVEX THEN
    ASM_REWRITE_TAC[CONVEX_HALFSPACE_RE_GT; IN_ELIM_THM; real_gt];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`FF:complex->complex`; `{w | Re w > &1}`; `&2`; `&1 + eta`; `Th:real`]
   RECTANGLE_SHIFT) THEN
  ASM_REWRITE_TAC[CONVEX_HALFSPACE_RE_GT] THEN ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN MATCH_MP_TAC SEGMENT_SUBSET_CONVEX THEN
    REWRITE_TAC[CONVEX_HALFSPACE_RE_GT; IN_ELIM_THM; real_gt] THEN
    REWRITE_TAC[RE_ADD; RE_SUB; RE_CX; RE_MUL_II; IM_CX] THEN
    ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  REWRITE_TAC[CX_NEG; COMPLEX_MUL_RNEG; GSYM complex_sub] THEN
  DISCH_THEN SUBST1_TAC THEN
  MATCH_MP_TAC(NORM_ARITH
   `!x. norm a <= x /\ norm b <= y /\ norm c <= x /\ &2 * x <= z
        ==> norm(a + b + c:complex) <= y + z`) THEN
  EXISTS_TAC `(&3 * abs C1 * lg) * R / Th pow 2` THEN
  SUBGOAL_THEN
   `!w. &1 + eta <= Re w /\ Re w <= &2 /\ abs(Im w) = Th
        ==> norm((FF:complex->complex) w) <= (&3 * abs C1 * lg) * R / Th pow 2`
  (LABEL_TAC "horb") THENL
   [X_GEN_TAC `w:complex` THEN STRIP_TAC THEN EXPAND_TAC "FF" THEN
    REWRITE_TAC[COMPLEX_NORM_MUL; NORM_NEG] THEN
    MATCH_MP_TAC REAL_LE_MUL2 THEN REWRITE_TAC[NORM_POS_LE] THEN
    CONJ_TAC THENL
     [USE_THEN "ld" (MP_TAC o SPEC `w:complex`) THEN
      ANTS_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
      ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC(REAL_ARITH `(a:real) <= b ==> x <= a ==> x <= b`) THEN
      REWRITE_TAC[REAL_ARITH `C1 * &3 * l = &3 * C1 * l`] THEN
      MATCH_MP_TAC REAL_LE_LMUL THEN CONJ_TAC THENL
       [REAL_ARITH_TAC; ALL_TAC] THEN
      MATCH_MP_TAC REAL_LE_RMUL THEN ASM_REWRITE_TAC[REAL_ABS_LE];
      USE_THEN "hor" MATCH_MP_TAC THEN ASM_REAL_ARITH_TAC];
    ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC SIDE_INTEGRAL_BOUND THEN
    EXISTS_TAC `(&3 * abs C1 * lg) * R / Th pow 2` THEN
    REPEAT CONJ_TAC THENL
     [USE_THEN "int" MATCH_MP_TAC THEN
      REWRITE_TAC[RE_ADD; RE_SUB; RE_CX; RE_MUL_II; IM_CX] THEN
      ASM_REAL_ARITH_TAC;
      MATCH_MP_TAC REAL_LE_MUL THEN CONJ_TAC THENL
       [REPEAT(MATCH_MP_TAC REAL_LE_MUL THEN CONJ_TAC) THEN
        ASM_REAL_ARITH_TAC;
        MATCH_MP_TAC REAL_LE_DIV THEN ASM_REWRITE_TAC[] THEN
        MATCH_MP_TAC REAL_POW_LE THEN ASM_REAL_ARITH_TAC];
      X_GEN_TAC `w:complex` THEN
      DISCH_THEN(MP_TAC o MATCH_MP SEGMENT_COMPONENTS) THEN
      REWRITE_TAC[RE_ADD; RE_SUB; IM_ADD; IM_SUB; RE_CX; IM_CX; RE_MUL_II;
                  IM_MUL_II] THEN
      DISCH_TAC THEN USE_THEN "horb" MATCH_MP_TAC THEN ASM_REAL_ARITH_TAC;
      REWRITE_TAC[COMPLEX_RING `(a - i) - (b - i) = a - b:complex`;
                  GSYM CX_SUB; COMPLEX_NORM_CX] THEN
      MATCH_MP_TAC(REAL_ARITH
       `&0 <= b /\ b * n <= b * &1 ==> b * n <= b`) THEN
      CONJ_TAC THENL
       [MATCH_MP_TAC REAL_LE_MUL THEN CONJ_TAC THENL
         [REPEAT(MATCH_MP_TAC REAL_LE_MUL THEN CONJ_TAC) THEN
          ASM_REAL_ARITH_TAC;
          MATCH_MP_TAC REAL_LE_DIV THEN ASM_REWRITE_TAC[] THEN
          MATCH_MP_TAC REAL_POW_LE THEN ASM_REAL_ARITH_TAC];
        MATCH_MP_TAC REAL_LE_LMUL THEN CONJ_TAC THENL
         [MATCH_MP_TAC REAL_LE_MUL THEN CONJ_TAC THENL
           [REPEAT(MATCH_MP_TAC REAL_LE_MUL THEN CONJ_TAC) THEN
            ASM_REAL_ARITH_TAC;
            MATCH_MP_TAC REAL_LE_DIV THEN ASM_REWRITE_TAC[] THEN
            MATCH_MP_TAC REAL_POW_LE THEN ASM_REAL_ARITH_TAC];
          ASM_REAL_ARITH_TAC]]];
    MP_TAC(ISPECL
     [`FF:complex->complex`; `Cx(&1 + eta) - ii * Cx Th`;
      `Cx(&1 + eta) + ii * Cx Th`;
      `\t. M * c0 * (&2 * Th) / (a pow 2 + (Th * (&2 * t - &1)) pow 2)`;
      `\t. M * c0 / a * atn(Th * (&2 * t - &1) / a)`]
     VK_LINE_INTEGRAL_BOUND) THEN
    REWRITE_TAC[] THEN ANTS_TAC THENL
     [CONJ_TAC THENL
       [USE_THEN "int" MATCH_MP_TAC THEN
        REWRITE_TAC[RE_ADD; RE_SUB; RE_CX; RE_MUL_II; IM_CX] THEN
        ASM_REAL_ARITH_TAC;
        ALL_TAC] THEN
      X_GEN_TAC `t:real` THEN STRIP_TAC THEN CONJ_TAC THENL
       [SUBGOAL_THEN
         `linepath(Cx(&1 + eta) - ii * Cx Th,Cx(&1 + eta) + ii * Cx Th)
                  (lift t) =
          Cx(&1 + eta) + ii * Cx(Th * (&2 * t - &1))`
        SUBST1_TAC THENL
         [REWRITE_TAC[linepath; LIFT_DROP; COMPLEX_CMUL; CX_MUL; CX_SUB] THEN
          CONV_TAC COMPLEX_RING;
          ALL_TAC] THEN
        SUBGOAL_THEN
         `norm((Cx(&1 + eta) + ii * Cx Th) - (Cx(&1 + eta) - ii * Cx Th)) =
          &2 * Th`
        SUBST1_TAC THENL
         [REWRITE_TAC[COMPLEX_RING
           `(a + i * t) - (a - i * t) = Cx(&2) * i * t`] THEN
          REWRITE_TAC[COMPLEX_NORM_MUL; COMPLEX_NORM_CX; COMPLEX_NORM_II] THEN
          ASM_REAL_ARITH_TAC;
          ALL_TAC] THEN
        EXPAND_TAC "FF" THEN REWRITE_TAC[COMPLEX_NORM_MUL; NORM_NEG] THEN
        ABBREV_TAC `w = Cx(&1 + eta) + ii * Cx(Th * (&2 * t - &1))` THEN
        SUBGOAL_THEN `Re w = &1 + eta /\ Im w = Th * (&2 * t - &1)`
        STRIP_ASSUME_TAC THENL
         [EXPAND_TAC "w" THEN
          REWRITE_TAC[RE_ADD; IM_ADD; RE_CX; IM_CX; RE_MUL_II; IM_MUL_II] THEN
          REAL_ARITH_TAC;
          ALL_TAC] THEN
        SUBGOAL_THEN
         `M * c0 * (&2 * Th) / (a pow 2 + (Th * (&2 * t - &1)) pow 2) =
          (M * c0 / (a pow 2 + (Th * (&2 * t - &1)) pow 2)) * (&2 * Th)`
        SUBST1_TAC THENL
         [REWRITE_TAC[real_div] THEN REAL_ARITH_TAC; ALL_TAC] THEN
        MATCH_MP_TAC REAL_LE_RMUL THEN
        CONJ_TAC THENL [ALL_TAC; ASM_REAL_ARITH_TAC] THEN
        MATCH_MP_TAC REAL_LE_MUL2 THEN REWRITE_TAC[NORM_POS_LE] THEN
        CONJ_TAC THENL
         [USE_THEN "line1" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
          USE_THEN "line2" (MP_TAC o SPEC `w:complex`) THEN
          ANTS_TAC THENL [ASM_REWRITE_TAC[]; ASM_REWRITE_TAC[]]];
        MATCH_MP_TAC HAS_REAL_DERIVATIVE_ATREAL_WITHIN THEN
        REAL_DIFF_TAC THEN
        SUBGOAL_THEN
         `~(a = &0) /\ ~(a pow 2 + (Th * (&2 * t - &1)) pow 2 = &0)`
        MP_TAC THENL
         [CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
          MATCH_MP_TAC REAL_LT_IMP_NZ THEN
          MATCH_MP_TAC(REAL_ARITH `&0 < x /\ &0 <= y ==> &0 < x + y`) THEN
          ASM_SIMP_TAC[REAL_POW_LT; REAL_LE_POW_2];
          CONV_TAC REAL_FIELD]];
      ALL_TAC] THEN
    MATCH_MP_TAC(REAL_ARITH `(a:real) <= b ==> x <= a ==> x <= b`) THEN
    REWRITE_TAC[REAL_ARITH
     `(m:real) * c / a * x - m * c / a * y = (m * c / a) * (x - y)`] THEN
    GEN_REWRITE_TAC RAND_CONV
     [REAL_ARITH `pi * m * c / a = (m * c / a) * pi`] THEN
    MATCH_MP_TAC REAL_LE_LMUL THEN CONJ_TAC THENL
     [MATCH_MP_TAC REAL_LE_MUL THEN ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC REAL_LE_DIV THEN ASM_REAL_ARITH_TAC;
      MP_TAC(SPEC `Th * (&2 * &1 - &1) / a` ATN_BOUNDS) THEN
      MP_TAC(SPEC `Th * (&2 * &0 - &1) / a` ATN_BOUNDS) THEN
      REAL_ARITH_TAC];
    MATCH_MP_TAC SIDE_INTEGRAL_BOUND THEN
    EXISTS_TAC `(&3 * abs C1 * lg) * R / Th pow 2` THEN
    REPEAT CONJ_TAC THENL
     [USE_THEN "int" MATCH_MP_TAC THEN
      REWRITE_TAC[RE_ADD; RE_SUB; RE_CX; RE_MUL_II; IM_CX] THEN
      ASM_REAL_ARITH_TAC;
      MATCH_MP_TAC REAL_LE_MUL THEN CONJ_TAC THENL
       [REPEAT(MATCH_MP_TAC REAL_LE_MUL THEN CONJ_TAC) THEN
        ASM_REAL_ARITH_TAC;
        MATCH_MP_TAC REAL_LE_DIV THEN ASM_REWRITE_TAC[] THEN
        MATCH_MP_TAC REAL_POW_LE THEN ASM_REAL_ARITH_TAC];
      X_GEN_TAC `w:complex` THEN
      DISCH_THEN(MP_TAC o MATCH_MP SEGMENT_COMPONENTS) THEN
      REWRITE_TAC[RE_ADD; RE_SUB; IM_ADD; IM_SUB; RE_CX; IM_CX; RE_MUL_II;
                  IM_MUL_II] THEN
      DISCH_TAC THEN USE_THEN "horb" MATCH_MP_TAC THEN ASM_REAL_ARITH_TAC;
      REWRITE_TAC[COMPLEX_RING `(a + i) - (b + i) = a - b:complex`;
                  GSYM CX_SUB; COMPLEX_NORM_CX] THEN
      MATCH_MP_TAC(REAL_ARITH
       `&0 <= b /\ b * n <= b * &1 ==> b * n <= b`) THEN
      CONJ_TAC THENL
       [MATCH_MP_TAC REAL_LE_MUL THEN CONJ_TAC THENL
         [REPEAT(MATCH_MP_TAC REAL_LE_MUL THEN CONJ_TAC) THEN
          ASM_REAL_ARITH_TAC;
          MATCH_MP_TAC REAL_LE_DIV THEN ASM_REWRITE_TAC[] THEN
          MATCH_MP_TAC REAL_POW_LE THEN ASM_REAL_ARITH_TAC];
        MATCH_MP_TAC REAL_LE_LMUL THEN CONJ_TAC THENL
         [MATCH_MP_TAC REAL_LE_MUL THEN CONJ_TAC THENL
           [REPEAT(MATCH_MP_TAC REAL_LE_MUL THEN CONJ_TAC) THEN
            ASM_REAL_ARITH_TAC;
            MATCH_MP_TAC REAL_LE_DIV THEN ASM_REWRITE_TAC[] THEN
            MATCH_MP_TAC REAL_POW_LE THEN ASM_REAL_ARITH_TAC];
          ASM_REAL_ARITH_TAC]]];
    EXPAND_TAC "lg" THEN REAL_ARITH_TAC]);;

(* ------------------------------------------------------------------------- *)
(* The right side for the kernel: for every e > 0 there is a T0 such that    *)
(* for all Th >= T0 the integral of -g'/g(w) k(w)/(w - sg) from 2 - i Th to  *)
(* 2 + i Th is at most 2 pi M (x y)^a / (a log y) + e in modulus, where      *)
(* a = 1 + eta - sg. This is LWK_RIGHT_SHIFT for E(w) = k(w)/(w - sg), which *)
(* is holomorphic in Re w > 1 as sg <= 1, with c0 = 2 (x y)^a / log y        *)
(* (LWK_KERNEL_BOUND_RIGHT with b = a; on the line Re w = 1 + eta,           *)
(* |w - sg|^2 = a^2 + (Im w)^2) and R = 10 (x y)^2 / log y                   *)
(* (LWK_KERNEL_STRIP, and |w| >= Th on the horizontal segments). As          *)
(* log(K (Th + 2)) <= K (Th + 2) <= 3 K Th for Th >= 1, the second term of   *)
(* LWK_RIGHT_SHIFT is at most W / Th with W = 3 |C| (m + 1) K R, which is at *)
(* most e for Th >= 1 + W / e.                                               *)
(* ------------------------------------------------------------------------- *)

let LWK_SELBERG_RIGHT = prove
 (`!m K g sg x y eta M e.
         vk_admissible m K g /\
         (!s. g s = Cx(&0) /\ &0 < Re s ==> Re s = &1 / &2) /\
         &1 / &2 < sg /\ sg <= &1 /\ &1 <= x /\ &1 < y /\
         &0 < eta /\ eta <= &1 /\
         (!w. Re w = &1 + eta ==> norm(complex_derivative g w / g w) <= M) /\
         &0 < e
         ==> ?T0. !Th. T0 <= Th
                       ==> norm(path_integral
                                 (linepath(Cx(&2) + ii * Cx(--Th),
                                           Cx(&2) + ii * Cx Th))
                                 (\s. --(complex_derivative g s / g s) *
                                      lwk_kernel x y (Cx sg) s /
                                      (s - Cx sg)))
                           <= &2 * pi * M * (x * y) rpow (&1 + eta - sg) /
                              ((&1 + eta - sg) * log y) + e`,
  X_CHOOSE_TAC `C0:real` LWK_RIGHT_SHIFT THEN REPEAT GEN_TAC THEN
  INTRO_TAC "adm zh s1 s2 x y e1 e2 line e" THEN
  USE_THEN "adm" (ASSUME_TAC o CONJUNCT1 o CONJUNCT2 o
    GEN_REWRITE_RULE I [vk_admissible]) THEN
  ABBREV_TAC `a = &1 + eta - sg` THEN
  ABBREV_TAC `ly = log y` THEN
  ABBREV_TAC `P = (x * y) rpow a` THEN
  ABBREV_TAC `R = &10 * (x * y) rpow &2 / ly` THEN
  SUBGOAL_THEN `&0 < x /\ &0 <= x * y` STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL [ALL_TAC; MATCH_MP_TAC REAL_LE_MUL] THEN
    ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 < a /\ &0 < ly /\ &0 <= P /\ &0 <= M`
  STRIP_ASSUME_TAC THENL
   [MAP_EVERY EXPAND_TAC ["P"; "ly"; "a"] THEN REPEAT CONJ_TAC THENL
     [ASM_REAL_ARITH_TAC;
      MATCH_MP_TAC LOG_POS_LT THEN ASM_REWRITE_TAC[];
      MATCH_MP_TAC RPOW_POS_LE THEN ASM_REWRITE_TAC[];
      USE_THEN "line" (MP_TAC o SPEC `Cx(&1 + eta)`) THEN
      REWRITE_TAC[RE_CX] THEN MESON_TAC[NORM_POS_LE; REAL_LE_TRANS]];
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 <= R` ASSUME_TAC THENL
   [EXPAND_TAC "R" THEN MATCH_MP_TAC REAL_LE_MUL THEN
    REWRITE_TAC[REAL_POS] THEN MATCH_MP_TAC REAL_LE_DIV THEN
    ASM_SIMP_TAC[RPOW_POS_LE; REAL_LT_IMP_LE];
    ALL_TAC] THEN
  ABBREV_TAC `W = &3 * abs C0 * (&m + &1) * K * R` THEN
  SUBGOAL_THEN `&0 <= W` ASSUME_TAC THENL
   [EXPAND_TAC "W" THEN
    REPEAT(MATCH_MP_TAC REAL_LE_MUL THEN CONJ_TAC) THEN
    ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  EXISTS_TAC `&1 + W / e` THEN X_GEN_TAC `Th:real` THEN DISCH_TAC THEN
  SUBGOAL_THEN `&1 <= Th /\ &0 < Th /\ W <= e * Th` STRIP_ASSUME_TAC THENL
   [SUBGOAL_THEN `&0 <= W / e /\ e * W / e = W` STRIP_ASSUME_TAC THENL
     [ASM_SIMP_TAC[REAL_LE_DIV; REAL_LT_IMP_LE; REAL_DIV_LMUL;
                   REAL_LT_IMP_NZ];
      ALL_TAC] THEN
    REPEAT(CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC]) THEN
    FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN MATCH_MP_TAC REAL_LE_LMUL THEN
    ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPECL
   [`m:num`; `K:real`; `g:complex->complex`;
    `\w. lwk_kernel x y (Cx sg) w / (w - Cx sg)`;
    `eta:real`; `M:real`; `&2 * P / ly`; `a:real`; `R:real`; `Th:real`]) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC HOLOMORPHIC_ON_DIV THEN REWRITE_TAC[ETA_AX] THEN
      REPEAT CONJ_TAC THENL
       [MATCH_MP_TAC LWK_KERNEL_HOLOMORPHIC THEN ASM_REWRITE_TAC[];
        SIMP_TAC[HOLOMORPHIC_ON_SUB; HOLOMORPHIC_ON_ID;
                 HOLOMORPHIC_ON_CONST];
        REWRITE_TAC[IN_ELIM_THM; COMPLEX_SUB_0] THEN GEN_TAC THEN
        DISCH_TAC THEN DISCH_THEN SUBST_ALL_TAC THEN
        UNDISCH_TAC `Re(Cx sg) > &1` THEN REWRITE_TAC[RE_CX] THEN
        ASM_REAL_ARITH_TAC];
      MATCH_MP_TAC REAL_LE_MUL THEN REWRITE_TAC[REAL_POS] THEN
      MATCH_MP_TAC REAL_LE_DIV THEN ASM_SIMP_TAC[REAL_LT_IMP_LE];
      X_GEN_TAC `w:complex` THEN DISCH_TAC THEN
      MP_TAC(SPECL [`x:real`; `y:real`; `sg:real`; `a:real`; `w:complex`]
        LWK_KERNEL_BOUND_RIGHT) THEN
      ASM_SIMP_TAC[REAL_LT_IMP_LE] THEN
      SUBGOAL_THEN `(&1 + eta) - sg = a` ASSUME_TAC THENL
       [EXPAND_TAC "a" THEN REAL_ARITH_TAC; ALL_TAC] THEN
      ANTS_TAC THENL
       [CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
        DISCH_THEN SUBST_ALL_TAC THEN
        UNDISCH_TAC `Re(Cx sg) = &1 + eta` THEN REWRITE_TAC[RE_CX] THEN
        ASM_REAL_ARITH_TAC;
        ASM_REWRITE_TAC[COMPLEX_SQNORM; RE_SUB; IM_SUB; RE_CX; IM_CX;
                        REAL_SUB_RZERO]];
      X_GEN_TAC `w:complex` THEN STRIP_TAC THEN
      TRANS_TAC REAL_LE_TRANS `R / norm(w:complex) pow 2` THEN
      CONJ_TAC THENL
       [EXPAND_TAC "R" THEN EXPAND_TAC "ly" THEN
        MATCH_MP_TAC LWK_KERNEL_STRIP THEN ASM_REAL_ARITH_TAC;
        MATCH_MP_TAC REAL_LE_DIV_BOTH THEN
        ASM_SIMP_TAC[REAL_LE_REFL; REAL_POW_LT] THEN
        MATCH_MP_TAC REAL_POW_LE2 THEN
        MP_TAC(SPEC `w:complex` COMPLEX_NORM_GE_RE_IM) THEN
        ASM_REAL_ARITH_TAC]];
    ALL_TAC] THEN
  MATCH_MP_TAC(REAL_ARITH
   `(a1:real) = a2 /\ t <= e ==> n <= a1 + t ==> n <= a2 + e`) THEN
  CONJ_TAC THENL
   [REWRITE_TAC[real_div; REAL_INV_MUL] THEN REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN
   `&0 <= log(K * (Th + &2)) /\ log(K * (Th + &2)) <= &3 * K * Th /\
    &0 <= R / Th pow 2`
  STRIP_ASSUME_TAC THENL
   [SUBGOAL_THEN `&1 <= K * (Th + &2) /\ K * (Th + &2) <= K * &3 * Th`
    STRIP_ASSUME_TAC THENL
     [CONJ_TAC THENL
       [MATCH_MP_TAC(REAL_ARITH `&1 * &1 <= p ==> &1 <= p`) THEN
        MATCH_MP_TAC REAL_LE_MUL2;
        MATCH_MP_TAC REAL_LE_LMUL] THEN
      ASM_REAL_ARITH_TAC;
      ALL_TAC] THEN
    ASM_SIMP_TAC[LOG_POS; REAL_LE_DIV; REAL_POW_LE; REAL_LT_IMP_LE] THEN
    MP_TAC(SPEC `K * (Th + &2)` LOG_LT_X) THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  TRANS_TAC REAL_LE_TRANS `(W:real) / Th` THEN CONJ_TAC THENL
   [ALL_TAC; ASM_SIMP_TAC[REAL_LE_LDIV_EQ]] THEN
  TRANS_TAC REAL_LE_TRANS
   `abs C0 * (&m + &1) * (&3 * K * Th) * R / Th pow 2` THEN
  CONJ_TAC THENL
   [TRANS_TAC REAL_LE_TRANS
     `abs C0 * (&m + &1) * log(K * (Th + &2)) * R / Th pow 2` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC REAL_LE_RMUL THEN REWRITE_TAC[REAL_ABS_LE] THEN
      REPEAT(MATCH_MP_TAC REAL_LE_MUL THEN CONJ_TAC) THEN
      ASM_REAL_ARITH_TAC;
      MATCH_MP_TAC REAL_LE_LMUL THEN REWRITE_TAC[REAL_ABS_POS] THEN
      MATCH_MP_TAC REAL_LE_LMUL THEN
      CONJ_TAC THENL [REAL_ARITH_TAC; ALL_TAC] THEN
      MATCH_MP_TAC REAL_LE_RMUL THEN ASM_REWRITE_TAC[]];
    EXPAND_TAC "W" THEN MATCH_MP_TAC REAL_EQ_IMP_LE THEN
    UNDISCH_TAC `&0 < Th` THEN CONV_TAC REAL_FIELD]);;

(* ------------------------------------------------------------------------- *)
(* The inequality before the absorption: with constants C1 >= 0 and C2 >= 0  *)
(*    |D| <= M (x y)^a / (a log y)                                           *)
(*           + (2 x^(1/2 - sg) / log y) ((|D| + C1 l0)/d + C1 l0)            *)
(*           + C2 x^(1/2 - sg) / log y l0,                                   *)
(* where D = g'/g(sg), a = 1 + eta - sg, d = sg - 1/2 and                    *)
(* l0 = log K + m + 1. It is enough to prove this up to e, for every e > 0   *)
(* (LIB_PF_LE_EPS of Tensor/lib_positive_functional.ml). Let T0 be the       *)
(* height of LWK_SELBERG_RIGHT for e. The explicit formula LWK_POLE_EXPLICIT *)
(* of Extras/littlewood_pole_kernel.ml is applied to the kernel              *)
(* k = lwk_kernel x y (Cx sg) and the point sg, with N = 1,                  *)
(* A = 1600 x^(1/2 - sg) / log y (LWK_KERNEL_LEFT_LINE) and                  *)
(* R = 10 (x y)^2 / log y (LWK_KERNEL_STRIP), and with e and T0: it gives a  *)
(* height Th >= T0 with                                                      *)
(*  |I - 2 pi i (-D - S)| <= C3 A (log K + (m + 1) log 2) + e,               *)
(* as k(sg) = 1, where I is the integral over the right side and S the sum   *)
(* over the zeros. So 2 pi |D + S| <= |I| + C3 A                             *)
(* (log K + (m + 1) log 2) + e. Here |I| <= 2 pi M (x y)^a / (a log y) + e   *)
(* (LWK_SELBERG_RIGHT), log 2 <= 1 (LOG_2_BOUNDS of Examples/mangoldt.ml),   *)
(* 1600 <= 600 pi and 2 e <= 2 pi e, so that                                 *)
(*  |D + S| <= M (x y)^a / (a log y) + 300 |C3| x^(1/2 - sg) / log y l0 + e; *)
(* and |D| <= |D + S| + |S| with the bound of LWK_SELBERG_ZEROS for |S|. The *)
(* constants are C1 of LWK_SELBERG_ZEROS and C2 = 300 |C3|.                  *)
(* ------------------------------------------------------------------------- *)

let LWK_SELBERG_EXPLICIT = prove
 (`?C1 C2.
       &0 <= C1 /\ &0 <= C2 /\
       !m K g sg x y eta M.
         vk_admissible m K g /\
         (!s. g s = Cx(&0) /\ &0 < Re s ==> Re s = &1 / &2) /\
         &1 / &2 < sg /\ sg <= &1 /\ &1 <= x /\ &1 < y /\
         &0 < eta /\ eta <= &1 /\
         (!w. Re w = &1 + eta ==> norm(complex_derivative g w / g w) <= M)
         ==> norm(complex_derivative g (Cx sg) / g(Cx sg))
             <= M * (x * y) rpow (&1 + eta - sg) / ((&1 + eta - sg) * log y) +
                (&2 * x rpow (&1 / &2 - sg) / log y) *
                ((norm(complex_derivative g (Cx sg) / g(Cx sg)) +
                  C1 * (log K + &m + &1)) / (sg - &1 / &2) +
                 C1 * (log K + &m + &1)) +
                C2 * x rpow (&1 / &2 - sg) / log y * (log K + &m + &1)`,
  X_CHOOSE_THEN `C3:real` (LABEL_TAC "explicit") LWK_POLE_EXPLICIT THEN
  X_CHOOSE_THEN `C5:real` (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "zeros"))
    LWK_SELBERG_ZEROS THEN
  MAP_EVERY EXISTS_TAC [`C5:real`; `&300 * abs C3`] THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL [REAL_ARITH_TAC; ALL_TAC] THEN
  REPEAT GEN_TAC THEN INTRO_TAC "adm zh s1 s2 x y e1 e2 line" THEN
  USE_THEN "adm" (ASSUME_TAC o CONJUNCT1 o CONJUNCT2 o
    GEN_REWRITE_RULE I [vk_admissible]) THEN
  MATCH_MP_TAC LIB_PF_LE_EPS THEN X_GEN_TAC `e:real` THEN DISCH_TAC THEN
  MP_TAC(SPECL
   [`m:num`; `K:real`; `g:complex->complex`; `sg:real`; `x:real`; `y:real`;
    `eta:real`; `M:real`; `e:real`] LWK_SELBERG_RIGHT) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `T0:real` (LABEL_TAC "right")) THEN
  SUBGOAL_THEN
   `&0 < x /\ &0 < log y /\ &0 < x rpow (&1 / &2 - sg) /\
    &0 <= log K + &m + &1`
  STRIP_ASSUME_TAC THENL
   [SUBGOAL_THEN `&0 < x` ASSUME_TAC THENL
     [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    ASM_SIMP_TAC[LOG_POS_LT; RPOW_POS_LT] THEN
    SUBGOAL_THEN `&0 <= log K` MP_TAC THENL
     [MATCH_MP_TAC LOG_POS THEN ASM_REWRITE_TAC[]; REAL_ARITH_TAC];
    ALL_TAC] THEN
  REMOVE_THEN "explicit" (MP_TAC o SPECL
   [`m:num`; `K:real`; `g:complex->complex`; `lwk_kernel x y (Cx sg)`;
    `Cx sg`; `&1600 * x rpow (&1 / &2 - sg) / log y`; `&1`;
    `&10 * (x * y) rpow &2 / log y`]) THEN
  ASM_REWRITE_TAC[RE_CX; IM_CX; REAL_ABS_NUM; REAL_ADD_LID; REAL_LE_REFL;
                  LWK_KERNEL_POLE; COMPLEX_MUL_RID] THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC LWK_KERNEL_HOLOMORPHIC THEN ASM_REWRITE_TAC[];
      ASM_REAL_ARITH_TAC;
      MATCH_MP_TAC REAL_LE_MUL THEN REWRITE_TAC[REAL_POS] THEN
      MATCH_MP_TAC REAL_LE_DIV THEN ASM_SIMP_TAC[REAL_LT_IMP_LE];
      X_GEN_TAC `t:real` THEN MATCH_MP_TAC LWK_KERNEL_LEFT_LINE THEN
      ASM_REWRITE_TAC[];
      X_GEN_TAC `s:complex` THEN STRIP_TAC THEN
      MATCH_MP_TAC LWK_KERNEL_STRIP THEN ASM_REAL_ARITH_TAC];
    ALL_TAC] THEN
  DISCH_THEN(MP_TAC o SPECL [`e:real`; `T0:real`]) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `Th:real` STRIP_ASSUME_TAC) THEN
  FIRST_X_ASSUM(MP_TAC o MATCH_MP (NORM_ARITH
   `norm(i - z:complex) <= b ==> norm z <= norm i + b`)) THEN
  REWRITE_TAC[COMPLEX_NORM_MUL; COMPLEX_NORM_CX; COMPLEX_NORM_II;
              REAL_ABS_NUM; REAL_ABS_PI; REAL_MUL_LID] THEN
  CONV_TAC(ONCE_DEPTH_CONV(REAL_RAT_REDUCE_CONV)) THEN
  REMOVE_THEN "right" (MP_TAC o SPEC `Th:real`) THEN ASM_REWRITE_TAC[] THEN
  REMOVE_THEN "zeros" (MP_TAC o SPECL
   [`m:num`; `K:real`; `g:complex->complex`; `sg:real`; `x:real`; `y:real`;
    `Th:real`]) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `&3 < pi /\ &0 < &2 * pi` STRIP_ASSUME_TAC THENL
   [MP_TAC PI_APPROX_32 THEN REAL_ARITH_TAC; ALL_TAC] THEN
  ABBREV_TAC
   `w = abs C3 * x rpow (&1 / &2 - sg) / log y * (log K + &m + &1)` THEN
  SUBGOAL_THEN
   `&0 <= w /\
    C3 * (&1600 * x rpow (&1 / &2 - sg) / log y) *
    (log K + (&m + &1) * log(&2)) <= &1600 * w`
  STRIP_ASSUME_TAC THENL
   [SUBGOAL_THEN `&0 <= x rpow (&1 / &2 - sg) / log y` ASSUME_TAC THENL
     [MATCH_MP_TAC REAL_LE_DIV THEN ASM_SIMP_TAC[REAL_LT_IMP_LE];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `&0 <= log K + (&m + &1) * log(&2) /\
      log K + (&m + &1) * log(&2) <= log K + &m + &1`
    STRIP_ASSUME_TAC THENL
     [SUBGOAL_THEN
       `&0 <= log K /\ &0 <= (&m + &1) * log(&2) /\
        (&m + &1) * log(&2) <= (&m + &1) * &1`
      MP_TAC THENL [ALL_TAC; REAL_ARITH_TAC] THEN
      ASM_SIMP_TAC[LOG_POS] THEN CONJ_TAC THENL
       [MATCH_MP_TAC REAL_LE_MUL; MATCH_MP_TAC REAL_LE_LMUL] THEN
      MP_TAC LOG_2_BOUNDS THEN REAL_ARITH_TAC;
      ALL_TAC] THEN
    EXPAND_TAC "w" THEN CONJ_TAC THENL
     [REPEAT(MATCH_MP_TAC REAL_LE_MUL THEN CONJ_TAC) THEN
      ASM_REWRITE_TAC[REAL_ABS_POS];
      ALL_TAC] THEN
    TRANS_TAC REAL_LE_TRANS
     `abs C3 * (&1600 * x rpow (&1 / &2 - sg) / log y) *
      (log K + (&m + &1) * log(&2))` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC REAL_LE_RMUL THEN REWRITE_TAC[REAL_ABS_LE] THEN
      MATCH_MP_TAC REAL_LE_MUL THEN ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC REAL_LE_MUL THEN ASM_REWRITE_TAC[REAL_POS];
      ALL_TAC] THEN
    REWRITE_TAC[REAL_ARITH
     `&1600 * c * u * l = c * (&1600 * u) * l`] THEN
    MATCH_MP_TAC REAL_LE_LMUL THEN REWRITE_TAC[REAL_ABS_POS] THEN
    MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC REAL_LE_MUL THEN ASM_REWRITE_TAC[REAL_POS];
    ALL_TAC] THEN
  SUBGOAL_THEN `&3 * w <= pi * w /\ &3 * e <= pi * e` STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN MATCH_MP_TAC REAL_LE_RMUL THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  DISCH_TAC THEN REWRITE_TAC[IMP_IMP] THEN
  DISCH_THEN(MP_TAC o MATCH_MP (REAL_ARITH
   `nI <= &2 * pi * t + e /\ &2 * pi * z <= nI + b1 + e
    ==> b1 <= &1600 * w /\ &3 * w <= pi * w /\ &3 * e <= pi * e /\
        &0 <= w /\ &0 < e
        ==> (&2 * pi) * z <= (&2 * pi) * (t + e + &300 * w)`)) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  ASM_SIMP_TAC[REAL_LE_LMUL_EQ] THEN
  MATCH_MP_TAC(NORM_ARITH
   `norm(s:complex) <= v /\ w3 = &300 * w
    ==> norm(--d - s) <= t + e + &300 * w
        ==> norm d <= (t + v + w3) + e`) THEN
  ASM_REWRITE_TAC[] THEN EXPAND_TAC "w" THEN REAL_ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* The inequality of Selberg's type. Let q = x^(1/2 - sg) / (d log y), where *)
(* d = sg - 1/2; the hypothesis 4 x^(1/2 - sg) <= d log y says that          *)
(* q <= 1/4, and x^(1/2 - sg) / log y = q d. The inequality of               *)
(* LWK_SELBERG_EXPLICIT is                                                   *)
(* |D| <= T + 2 q (|D| + C1 l0) + 2 q d C1 l0 + C2 q d l0 with               *)
(* T = M (x y)^a / (a log y). As 2 q |D| <= |D|/2 and d <= 1/2, it gives     *)
(* |D|/2 <= T + 3 q C1 l0 + q C2 l0 / 2, that is                             *)
(* |D| <= 2 T + (6 C1 + C2) q l0.                                            *)
(* ------------------------------------------------------------------------- *)

let LWK_SELBERG = prove
 (`?C. !m K g sg x y eta M.
         vk_admissible m K g /\
         (!s. g s = Cx(&0) /\ &0 < Re s ==> Re s = &1 / &2) /\
         &1 / &2 < sg /\ sg <= &1 /\ &1 <= x /\ &1 < y /\
         &0 < eta /\ eta <= &1 /\
         (!w. Re w = &1 + eta ==> norm(complex_derivative g w / g w) <= M) /\
         &4 * x rpow (&1 / &2 - sg) <= (sg - &1 / &2) * log y
         ==> norm(complex_derivative g (Cx sg) / g(Cx sg))
             <= &2 * M * (x * y) rpow (&1 + eta - sg) /
                ((&1 + eta - sg) * log y) +
                C * x rpow (&1 / &2 - sg) / ((sg - &1 / &2) * log y) *
                (log K + &m + &1)`,
  X_CHOOSE_THEN `C1:real` (X_CHOOSE_THEN `C2:real` STRIP_ASSUME_TAC)
    LWK_SELBERG_EXPLICIT THEN
  EXISTS_TAC `&6 * C1 + C2` THEN REPEAT GEN_TAC THEN
  INTRO_TAC "adm zh s1 s2 x y e1 e2 line hyp" THEN
  USE_THEN "adm" (ASSUME_TAC o CONJUNCT1 o CONJUNCT2 o
    GEN_REWRITE_RULE I [vk_admissible]) THEN
  FIRST_X_ASSUM(MP_TAC o SPECL
   [`m:num`; `K:real`; `g:complex->complex`; `sg:real`; `x:real`; `y:real`;
    `eta:real`; `M:real`]) THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `&0 < log y /\ &0 < x rpow (&1 / &2 - sg) /\ &0 <= log K + &m + &1`
  STRIP_ASSUME_TAC THENL
   [SUBGOAL_THEN `&0 < x` ASSUME_TAC THENL
     [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    ASM_SIMP_TAC[LOG_POS_LT; RPOW_POS_LT] THEN
    SUBGOAL_THEN `&0 <= log K` MP_TAC THENL
     [MATCH_MP_TAC LOG_POS THEN ASM_REWRITE_TAC[]; REAL_ARITH_TAC];
    ALL_TAC] THEN
  REMOVE_THEN "hyp" MP_TAC THEN
  ABBREV_TAC
   `T1 = M * (x * y) rpow (&1 + eta - sg) / ((&1 + eta - sg) * log y)` THEN
  ABBREV_TAC `U = norm(complex_derivative g (Cx sg) / g(Cx sg))` THEN
  ABBREV_TAC `X = x rpow (&1 / &2 - sg)` THEN
  ABBREV_TAC `ly = log y` THEN
  ABBREV_TAC `l0 = log K + &m + &1` THEN
  ABBREV_TAC `dl = sg - &1 / &2` THEN
  SUBGOAL_THEN `&0 < dl /\ dl <= &1 / &2 /\ &0 <= U` STRIP_ASSUME_TAC THENL
   [MAP_EVERY EXPAND_TAC ["dl"; "U"] THEN REWRITE_TAC[NORM_POS_LE] THEN
    ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  ABBREV_TAC `q = (X:real) / (dl * ly)` THEN
  SUBGOAL_THEN `&0 <= q /\ X / ly = q * dl` STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "q" THEN CONJ_TAC THENL
     [MATCH_MP_TAC REAL_LE_DIV THEN CONJ_TAC THENL
       [ALL_TAC; MATCH_MP_TAC REAL_LE_MUL] THEN
      ASM_REAL_ARITH_TAC;
      UNDISCH_TAC `&0 < dl` THEN UNDISCH_TAC `&0 < ly` THEN
      CONV_TAC REAL_FIELD];
    ALL_TAC] THEN
  DISCH_TAC THEN
  SUBGOAL_THEN `q <= &1 / &4` ASSUME_TAC THENL
   [EXPAND_TAC "q" THEN ASM_SIMP_TAC[REAL_LE_LDIV_EQ; REAL_LT_MUL] THEN
    ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC `V = ((U:real) + C1 * l0) / dl` THEN
  SUBGOAL_THEN `(q:real) * dl * V = q * U + q * C1 * l0`
  (LABEL_TAC "qv") THENL
   [EXPAND_TAC "V" THEN UNDISCH_TAC `&0 < dl` THEN CONV_TAC REAL_FIELD;
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 <= q * C1 * l0 /\ &0 <= C2 * q * l0` STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN REPEAT(MATCH_MP_TAC REAL_LE_MUL THEN CONJ_TAC) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `q * U <= &1 / &4 * U /\
    (q * C1 * l0) * dl <= (q * C1 * l0) * &1 / &2 /\
    (C2 * q * l0) * dl <= (C2 * q * l0) * &1 / &2`
  MP_TAC THENL
   [ASM_SIMP_TAC[REAL_LE_RMUL; REAL_LE_LMUL]; ALL_TAC] THEN
  USE_THEN "qv" MP_TAC THEN REAL_ARITH_TAC);;

prioritize_real();;
prioritize_num();;
