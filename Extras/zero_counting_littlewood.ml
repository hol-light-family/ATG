(* ========================================================================= *)
(* The Riemann-von Mangoldt formula with Littlewood's remainder: the number  *)
(* N(T) of the zeros of the Riemann zeta function in the critical strip with *)
(* 0 < Im z <= T, counted with their orders, is                              *)
(* (T / 2 pi) log(T / 2 pi) - T / 2 pi + O(log T / log log T); and the same  *)
(* for the zeros 1/2 + i t on the critical line. Both are cases of a theorem *)
(* that counts the zeros of a function with a functional equation, which is  *)
(* proved here first.                                                        *)
(*                                                                           *)
(*   RIEMANN_VON_MANGOLDT_LITTLEWOOD                                         *)
(*     |- ?C. !T. &3 <= T                                                    *)
(*                ==> abs(sum {z | riemann_zeta z = Cx(&0) /\ &0 < Re z /\   *)
(*                                 Re z < &1 /\ &0 < Im z /\ Im z <= T}      *)
(*                            (\z. &(minimal k.                              *)
(*                                     ~(higher_complex_derivative k         *)
(*                                         riemann_zeta z = Cx(&0)))) -      *)
(*                        (T / (&2 * pi) * log(T / (&2 * pi)) -              *)
(*                         T / (&2 * pi)))                                   *)
(*                    <= C * log T / log(log T)                              *)
(*   RIEMANN_VON_MANGOLDT_LITTLEWOOD_LINE                                    *)
(*     |- ?C. !T. &3 <= T                                                    *)
(*                ==> abs(sum {t | &0 < t /\ t <= T /\                       *)
(*                                 riemann_zeta(Cx(&1 / &2) + ii * Cx t) =   *)
(*                                 Cx(&0)}                                   *)
(*                            (\t. &(minimal k.                              *)
(*                                     ~(higher_complex_derivative k         *)
(*                                         riemann_zeta                      *)
(*                                         (Cx(&1 / &2) + ii * Cx t) =       *)
(*                                       Cx(&0)))) -                         *)
(*                        (T / (&2 * pi) * log(T / (&2 * pi)) -              *)
(*                         T / (&2 * pi)))                                   *)
(*                    <= C * log T / log(log T)                              *)
(*                                                                           *)
(* In the usual notation: for T >= 3,                                        *)
(*   N(T) = (T / 2 pi) log(T / 2 pi) - T / 2 pi + O(log T / log log T),      *)
(* where N(T) is the number of the zeros rho of zeta with 0 < Re rho < 1     *)
(* and 0 < Im rho <= T, a zero of order m counted m times. The books write   *)
(*   N(T) = (T / 2 pi) log(T / 2 pi) - T / 2 pi + 7/8 + S(T) + O(1/T),       *)
(* and the theorem is S(T) = O(log T / log log T). It is a theorem of J. E.  *)
(* Littlewood under the Riemann hypothesis ("On the zeros of the Riemann     *)
(* zeta-function", Proceedings of the Cambridge Philosophical Society 22,    *)
(* 1924); see E. C. Titchmarsh, The theory of the Riemann zeta-function,     *)
(* chapter XIV, and H. L. Montgomery and R. C. Vaughan, Multiplicative       *)
(* number theory I, chapter 13. The Riemann hypothesis is a theorem of this  *)
(* repository (RH_MAIN_RIEMANN_HYPOTHESIS, RH/riemann_hypothesis.ml), so     *)
(* the statements have no hypothesis; Extras/zero_counting.ml has the        *)
(* formula with the remainder O(log T), which the classical proofs give      *)
(* without the hypothesis. In the statements:                                *)
(*                                                                           *)
(* - riemann_zeta is the zeta function of HOL Light (Multivariate/zeta.ml),  *)
(*   and the two sums are those of RIEMANN_VON_MANGOLDT and                  *)
(*   RIEMANN_VON_MANGOLDT_LINE of Extras/zero_counting.ml: the summand at a  *)
(*   zero is its order, written as the least k such that the k-th            *)
(*   derivative of zeta is not 0 there. No constant is defined for the       *)
(*   statements.                                                             *)
(* - The condition T >= 3 makes log log T positive (log log 3 is about       *)
(*   0.094). The constant C is absolute; no value is proved for it.          *)
(* - The second theorem counts the ordinates t in (0,T] of the zeros         *)
(*   1/2 + i t on the critical line. By the Riemann hypothesis these are     *)
(*   all the zeros of the first theorem, and the two sums are equal          *)
(*   (RVM_ZETA_LINE_SUM of Extras/zero_counting.ml).                         *)
(* - What the books have beyond this is not proved here: no constant in the  *)
(*   remainder and nothing on the mean S_1(T) of S(T). The count for the     *)
(*   L-functions of the Dirichlet characters with this remainder is in       *)
(*   Extras/lfunction_zero_gaps.ml.                                          *)
(*                                                                           *)
(* The general theorem is for a function f that a functional equation ties   *)
(* to a second function g:                                                   *)
(*                                                                           *)
(*   RVM_COUNT_LITTLEWOOD_GENERAL                                            *)
(*     |- ?C. !m K f g e a e' a' A w Q B.                                    *)
(*             vk_admissible m K f /\ vk_admissible m K g /\                 *)
(*             (!s. f s = Cx(&0) /\ &0 < Re s ==> Re s = &1 / &2) /\         *)
(*             (!s. g s = Cx(&0) /\ &0 < Re s ==> Re s = &1 / &2) /\         *)
(*             (!n. 1 <= n ==> norm(a n) <= mangoldt n) /\ abs e <= &1 /\    *)
(*             (!s. &1 < Re s                                                *)
(*                  ==> Cx e / (s - Cx(&1)) -                                *)
(*                      complex_derivative g s / g s =                       *)
(*                      dseries a s) /\                                      *)
(*             A holomorphic_on {s | Re s > &0} /\ ~(w = Cx(&0)) /\          *)
(*             (!s. &0 < Re s /\ Re s < &1                                   *)
(*                  ==> cexp(A s) * f s =                                    *)
(*                      w * cexp(A(Cx(&1) - s)) * g(Cx(&1) - s)) /\          *)
(*             &1 <= Q /\                                                    *)
(*             (!x t. &9 / &20 <= x /\ x <= &11 / &20 /\ &2 <= abs t         *)
(*                    ==> abs(Im(A(Cx x + ii * Cx t)) -                      *)
(*                            (t / &2 * log(Q * abs t / (&2 * pi)) -         *)
(*                             t / &2))                                      *)
(*                        <= B) /\                                           *)
(*             (!n. 1 <= n ==> norm(a' n) <= mangoldt n) /\ abs e' <= &1 /\  *)
(*             (!s. &1 < Re s                                                *)
(*                  ==> Cx e' / (s - Cx(&1)) -                               *)
(*                      complex_derivative f s / f s =                       *)
(*                      dseries a' s)                                        *)
(*             ==> !T. &2 <= T                                               *)
(*                     ==> abs(sum {z | f z = Cx(&0) /\ &0 < Re z /\         *)
(*                                      abs(Im z) <= T}                      *)
(*                                 (\z. &(vk_order f z)) -                   *)
(*                             (T / pi * log(Q * T / (&2 * pi)) - T / pi))   *)
(*                         <= C * (((&m + &1) * log(K * T) + log Q) /        *)
(*                                 log((&m + &1) * log(K * T) + &2) + B +    *)
(*                                 &1)                                       *)
(*                                                                           *)
(* In words. The hypotheses are those of RVM_COUNT_GENERAL of                *)
(* Extras/zero_counting.ml, but for one. The functions f and g are           *)
(* admissible in the sense of Extras/von_koch_zeta.ml with the same m and    *)
(* K (entire, at most K (|s| + 1)^m in absolute value for Re s >= 1/10,      *)
(* K >= 1, and at least 1/4 in absolute value on the line Re s = 2), their   *)
(* zeros in the half-plane Re s > 0 lie on the line Re s = 1/2, and          *)
(*   e/(s - 1) - g'/g(s) = the sum of the a(n) n^(-s)   for Re s > 1,        *)
(* with a real number e, |e| <= 1, and with |a(n)| <= Lambda(n), Lambda the  *)
(* function of von Mangoldt; the same for f with e' and a'. They are tied    *)
(* by the functional equation                                                *)
(*   exp(A(s)) f(s) = w exp(A(1 - s)) g(1 - s)   for 0 < Re s < 1,           *)
(* where w is not 0 and A is holomorphic in the half-plane Re s > 0 with     *)
(*   |Im A(x + i t) - ((t/2) log(Q |t| / 2 pi) - t/2)| <= B                  *)
(* for all x with 9/20 <= x <= 11/20 and all real t with |t| >= 2, for a     *)
(* number Q >= 1: here on all these vertical lines, in RVM_COUNT_GENERAL on  *)
(* the first and the last of them only. Then for every T >= 2, with          *)
(* l = (m + 1) log(K T),                                                     *)
(*   N(T,f) = (T / pi) log(Q T / 2 pi) - T / pi                              *)
(*            + O((l + log Q) / log(l + 2) + B + 1),                         *)
(* where N(T,f) is the number of the zeros z of f with Re z > 0 and          *)
(* |Im z| <= T, a zero of order k counted k times (vk_order f z, the order   *)
(* of f at z). The constant of the O is absolute. The Riemann zeta function  *)
(* is the case f = g = Z, Z(s) = (s - 1) zeta(s) (rh_zeta_continuation of    *)
(* RH/rh_rational.ml), with m = 2, K = 12, e = e' = 1, a = a' = Lambda,      *)
(* w = 1, Q = 1 and the logarithm A = rvm_gamma_log of the factor            *)
(* (s/2) pi^(-s/2) Gamma(s/2) (RVM_ZETA_HYPOTHESES, RVM_GAMMA_LOG_IM of      *)
(* Extras/zero_counting.ml).                                                 *)
(*                                                                           *)
(* The Riemann hypothesis enters as the hypothesis on the zeros of f and     *)
(* of g: in the estimate near the critical line that the file takes from     *)
(* Extras/littlewood_critical_line.ml, in the count of the zeros by a        *)
(* contour integral and in the logarithm of g to the right of the line (as   *)
(* in Extras/zero_counting.ml), and here in that the zeros of the local      *)
(* formula have the real part 1/2. For Z it is VK_XI_ZERO_HALF of            *)
(* Extras/von_koch_zeta.ml.                                                  *)
(*                                                                           *)
(* The route. For a height t let l(t) = (m + 1) log(K (|t| + 2)) + 2, let L  *)
(* be any number with L >= l(t), and d = 2 / log L. Two theorems of          *)
(* Extras/littlewood_critical_line.ml are the ground, both for f as above:   *)
(*   |f'/f(s)| <= C L^(3/2 - Re s)   for 1/2 + d <= Re s <= 1, Im s = t      *)
(* (LWC_LOGDERIV_NEAR_LINE), and the integral of f'/f over the segment       *)
(* from x + i t to 2 + i t is at most C L / log L in absolute value for      *)
(* 1/2 + d <= x <= 2 (LWC_LOG_SEGMENT). So the argument of f changes by      *)
(* O(L / log L) along the horizontal segment at the height t down to the     *)
(* distance d from the critical line. What is added here is the passage      *)
(* across the line and the count.                                            *)
(*                                                                           *)
(* - The local formula at the edge (LWC_LOCAL_NEAR_LINE). The formula        *)
(*   VK_LOCAL of Extras/von_koch_zeta.ml gives a list rho_1, ..., rho_n of   *)
(*   the zeros of f near 2 + i t, each as often as its order, with           *)
(*       |f'/f(s) - the sum of the 1/(s - rho_i)| <= C l(t)                  *)
(*   in the disc of radius 33/20 about 2 + i t. The rho_i lie on the line:   *)
(*   rho_i = 1/2 + i g_i. At the point s1 = 1/2 + d + i t the first          *)
(*   estimate gives |f'/f(s1)| <= C L, so that the real part of the sum is   *)
(*   at most C L there:                                                      *)
(*       the sum of the d / (d^2 + (t - g_i)^2) <= C L.                      *)
(*   Every term is positive: the sum measures the zeros near the height t    *)
(*   at the scale d.                                                         *)
(* - Across the line (LWC_ARG_ZERO, LWC_ARG_CROSSING). Let f have no zero    *)
(*   at 1/2 + i t. On the segment from 1/2 - d + i t to 1/2 + d + i t, of    *)
(*   the length 2 d, write                                                   *)
(*       f'/f(s) = R(s) + the sum of (1/(s - rho_i) - 1/(s1 - rho_i)),       *)
(*   where |R(s)| <= 3 C L by the local formula at s and at s1 and by the    *)
(*   bound for f'/f(s1). The integral of R is at most 6 d C L. For one       *)
(*   zero rho = 1/2 + i g the imaginary part of the integral of              *)
(*   1/(s - rho) - 1/(s1 - rho) over the segment is at most                  *)
(*       (2 pi + 4) d^2 / (d^2 + (t - g)^2)                                  *)
(*   in absolute value: for |t - g| >= d the integrand is at most            *)
(*   2 d / (t - g)^2 <= 4 d / (d^2 + (t - g)^2) in absolute value, and for   *)
(*   |t - g| < d the first term contributes less than pi (RVM_ARG_POLE of    *)
(*   Extras/zero_counting.ml) and the second at most                         *)
(*   2 d^2 / (d^2 + (t - g)^2), where d^2 / (d^2 + (t - g)^2) > 1/2. The     *)
(*   sum of these bounds over the list is (2 pi + 4) d times the sum of      *)
(*   the first item, at most (2 pi + 4) d C L. Together the                  *)
(*   argument of f changes by at most (2 pi + 10) d C L = O(L / log L)       *)
(*   across the line. The subtraction of the value at s1 is the device of    *)
(*   A. Selberg ("On the remainder in the formula for N(T), the number of    *)
(*   zeros of zeta(s) in the strip 0 < t < T", Avhandlinger Norske           *)
(*   Videnskaps-Akademi Oslo, 1944): the far zeros are then summable, and    *)
(*   nothing is asked of the spacing of the near ones.                       *)
(* - The horizontal segment (LWC_HORIZONTAL_NONZERO, LWC_HORIZONTAL_SPLIT,   *)
(*   LWC_ARG_HORIZONTAL). The segment from 1/2 - d + i t to 2 + i t is that  *)
(*   across the line followed by that of LWC_LOG_SEGMENT: the imaginary      *)
(*   part of the integral of f'/f over it is O(L / log L), if d <= 1/20      *)
(*   and f has no zero at 1/2 + i t.                                         *)
(* - The count at a height (RVM_COUNT_LITTLEWOOD_HEIGHT). Let b >= 2 be a    *)
(*   height such that f has no zero at 1/2 + i b and at 1/2 - i b, and let   *)
(*   L >= l(b) with d <= 1/20. As in Extras/zero_counting.ml, 2 pi times     *)
(*   the number N of the zeros with |Im z| < b is the change of the          *)
(*   argument of f around the rectangle [9/20,2] x [-b,b]                    *)
(*   (RVM_COUNT_SIDES). The right side contributes at most pi + 2, the       *)
(*   lower and the upper side from 1/2 - d to 2 contribute O(L / log L)      *)
(*   each. What is left is the integral of f'/f from 1/2 - d - i b to the    *)
(*   left along the lower side, up the left side and back along the upper    *)
(*   side to 1/2 - d + i b, taken backwards. In the strip 0 < Re s < 1/2     *)
(*   the functional equation gives f = exp(F) with                           *)
(*   F(s) = clog w + h(1 - s) + A(1 - s) - A(s), h a logarithm of g to the   *)
(*   right of the critical line (RVM_LEFT_SEGMENT), so the three pieces      *)
(*   add up to F(1/2 - d - i b) - F(1/2 - d + i b), that is                  *)
(*       h(1/2 + d + i b) - h(1/2 + d - i b)                                 *)
(*         + A(1/2 + d + i b) - A(1/2 - d - i b)                             *)
(*         - A(1/2 + d - i b) + A(1/2 - d + i b).                            *)
(*   The first difference is the integral of g'/g over the segments from     *)
(*   1/2 + d - i b by way of 2 - i b and 2 + i b to 1/2 + d + i b            *)
(*   (RVM_RIGHT_LOG_SEGMENT), with an imaginary part O(L / log L) by         *)
(*   LWC_LOG_SEGMENT for g; the four values of A have the imaginary parts    *)
(*   (b/2) log(Q b / 2 pi) - b/2 and its negative, each up to B. This is     *)
(*   where the hypothesis on A is used on the lines Re s = 1/2 - d and       *)
(*   Re s = 1/2 + d. So N = (b / pi) log(Q b / 2 pi) - b / pi                *)
(*   + O(L / log L + B + 1) (RVM_COUNT_NORMALIZE).                           *)
(* - Every T (RVM_ZERO_FREE_ABOVE, RVM_LITTLEWOOD_LOGS,                      *)
(*   RVM_COUNT_LITTLEWOOD_GENERAL). The zeros of f up to a height are        *)
(*   finitely many, so there is a b with T < b <= T + d such that f has no   *)
(*   zero z with T < |Im z| <= b: the zeros with |Im z| < b are those with   *)
(*   |Im z| <= T, and f has no zero at 1/2 + i b and 1/2 - i b. Here         *)
(*   L = l(T + 1). The main term moves by at most d (log Q + 6 log T)        *)
(*   between T and b (RVM_MAIN_TERM_SHORT_STEP), and with                    *)
(*   l = (m + 1) log(K T) one has l + 2 <= L <= 3 l + 2, so that the         *)
(*   remainder is O((l + log Q) / log(l + 2) + B + 1). This is for           *)
(*   d <= 1/20. For the other L, which are less than e^40, the theorem       *)
(*   RVM_COUNT_GENERAL with its remainder O(l + log Q + B + 1) is enough.    *)
(* - The zeta function (RVM_COUNT_LITTLEWOOD_ZETA and the two theorems).     *)
(*   For f = g = Z the count of the zeros with |Im z| <= T is twice that     *)
(*   of the zeros with 0 < Im z <= T, up to the order of Z at 1/2            *)
(*   (RVM_COUNT_SYMMETRIC), l = 3 log(12 T) <= 15 log T (VK_LOG_12), and     *)
(*   log T / log log T > 1 for T >= 3; the sums of the statements are        *)
(*   those of the zeros of Z (RVM_ZETA_STRIP_SUM, RVM_ZETA_LINE_SUM).        *)
(*                                                                           *)
(* Lemmas:                                                                   *)
(*   LWC_HEIGHT_LOG         0 <= log K + (m + 1) log(|t| + 2) <= L - 2, if   *)
(*                          l(t) <= L                                        *)
(*   LWC_LOCAL_NEAR_LINE    the local formula with the zeros on the line     *)
(*                          and the sum at 1/2 + d + i t                     *)
(*   LWC_ARG_ZERO           the integral of 1/(s - rho) - 1/(s1 - rho)       *)
(*                          across the line                                  *)
(*   LWC_ARG_CROSSING       the argument of f across the line                *)
(*   LWC_HORIZONTAL_NONZERO no zero on a horizontal line off the critical    *)
(*                          line                                             *)
(*   LWC_HORIZONTAL_SPLIT   the integral of f'/f over a horizontal segment   *)
(*                          in two parts                                     *)
(*   LWC_ARG_HORIZONTAL     the argument of f from 1/2 - d + i t to 2 + i t  *)
(*   RVM_COUNT_LITTLEWOOD_HEIGHT   the count at a height without a zero      *)
(*   RVM_ZERO_FREE_ABOVE    a height above t with no zero in between         *)
(*   RVM_LITTLEWOOD_LOGS    the logarithms l and L of the remainder          *)
(*   RVM_COUNT_LITTLEWOOD_ZETA     the formula for the zeros of Z            *)
(*                                                                           *)
(* Needs: Extras/zero_counting.ml (RVM_COUNT_SIDES, RVM_LEFT_SEGMENT,        *)
(* RVM_RIGHT_LOG_SEGMENT, RVM_MAIN_TERM_SHORT_STEP, RVM_ZETA_HYPOTHESES,     *)
(* RVM_ZETA_STRIP_SUM, RVM_ZETA_LINE_SUM, RVM_SIDE_CONTINUOUS,               *)
(* RVM_SIDE_RIGHT_BOUND, RVM_ARG_POLE, RVM_ABSORB, RVM_COUNT_NORMALIZE,      *)
(* RVM_ZEROS_FINITE, RVM_COUNT_GENERAL, RVM_GAMMA_LOG_IM,                    *)
(* RVM_COUNT_SYMMETRIC, rvm_gamma_log),                                      *)
(* Extras/littlewood_critical_line.ml (LWC_LOGDERIV_NEAR_LINE,               *)
(* LWC_LOG_SEGMENT, LWC_HEIGHT, LWC_ZETA_HEIGHT), Extras/von_koch_zeta.ml    *)
(* (vk_admissible, vk_order, VK_LOCAL, VK_LOG_12, VK_XI_ORDER),              *)
(* Extras/lindelof_hypothesis.ml (LH_LOG), RH/rh_rational.ml                 *)
(* (rh_zeta_continuation) and RH/rh_primes_zeta.ml (rh_primes_zeta_order).   *)
(* Of HOL Light: Examples/mangoldt.ml (mangoldt, LOG_2_BOUNDS),              *)
(* Sieve/dseries.ml (dseries), Sieve/perron.ml (SEGMENT_COMPONENTS) and      *)
(* Multivariate/cauchy.ml with the files below it: the path integrals with   *)
(* PATH_INTEGRAL_SPLIT, PATH_INTEGRAL_VSUM, PATH_INTEGRABLE_VSUM,            *)
(* HAS_PATH_INTEGRAL_BOUND_LINEPATH and HAS_PATH_INTEGRAL_CONST_LINEPATH,    *)
(* FINITE_SET_AVOID (topology.ml), the inverse of a complex number with      *)
(* complex_inv and the norm with COMPLEX_NORM_GE_RE_IM and                   *)
(* COMPLEX_NORM_LE_RE_IM (complex_algebra.ml), and the logarithms and        *)
(* powers with LOG_MUL, LOG_MONO_LE_IMP, LOG_LT_X, RPOW_MONO_LE and RPOW_POW *)
(* (transcendentals.ml). The files of Multivariate/ are all read by the      *)
(* load of RH/riemann_hypothesis.ml, which the first file needed here        *)
(* reads.                                                                    *)
(* Priority: complex.                                                        *)
(* ========================================================================= *)

type_invention_error := false;;
needs "Extras/zero_counting.ml";;
type_invention_error := false;;
needs "Extras/littlewood_critical_line.ml";;
type_invention_error := false;;
needs "Extras/von_koch_zeta.ml";;
type_invention_error := false;;
needs "Extras/lindelof_hypothesis.ml";;
type_invention_error := false;;
needs "RH/rh_rational.ml";;
type_invention_error := false;;
needs "RH/rh_primes_zeta.ml";;
type_invention_error := false;;
needs "Multivariate/cauchy.ml";;
type_invention_error := false;;
needs "Examples/mangoldt.ml";;
type_invention_error := false;;
needs "Sieve/dseries.ml";;
type_invention_error := false;;
needs "Sieve/perron.ml";;
prioritize_num();;
prioritize_complex();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* The logarithm of the height. The lemmas are stated for a real number L    *)
(* with (m + 1) log(K (|t| + 2)) + 2 <= L, so that one L serves a range of   *)
(* heights; for such an L, LWC_HEIGHT of Extras/littlewood_critical_line.ml  *)
(* has L > 2 and log L > 0. As K >= 1, it is also at least                   *)
(* log K + (m + 1) log(|t| + 2) + 2, the logarithm of the local formula      *)
(* VK_LOCAL plus 2, and that logarithm is not negative.                      *)
(* ------------------------------------------------------------------------- *)

let LWC_HEIGHT_LOG = prove
 (`!m K t L.
        &1 <= K /\ (&m + &1) * log(K * (abs t + &2)) + &2 <= L
        ==> &0 <= log K + (&m + &1) * log(abs t + &2) /\
            (log K + (&m + &1) * log(abs t + &2)) + &2 <= L`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN
  SUBGOAL_THEN `log(K * (abs t + &2)) = log K + log(abs t + &2)`
  SUBST1_TAC THENL
   [MATCH_MP_TAC LOG_MUL THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  MP_TAC(SPEC `K:real` LOG_POS) THEN
  MP_TAC(SPEC `abs t + &2` LOG_POS) THEN
  MP_TAC(SPECL [`&m`; `log K`] REAL_LE_MUL) THEN
  MP_TAC(SPECL [`&m`; `log(abs t + &2)`] REAL_LE_MUL) THEN
  REWRITE_TAC[REAL_POS] THEN ASM_REAL_ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* The local formula at the edge. Let f be admissible with its zeros in      *)
(* Re s > 0 on the line Re s = 1/2 and with a Dirichlet series for its       *)
(* logarithmic derivative, let L be as above with d = 2 / log L <= 1/2, and  *)
(* s1 = 1/2 + d + i t. The formula VK_LOCAL of Extras/von_koch_zeta.ml       *)
(* gives the list rho_1, ..., rho_n of the zeros of f in the disc of radius  *)
(* 7/4 about 2 + i t. They have real parts >= 1/4, so they lie on the line   *)
(* Re s = 1/2. The point s1 is in the disc of radius 33/20 and is no zero    *)
(* of f, and |f'/f(s1)| <= C L^(1 - d) <= C L by LWC_LOGDERIV_NEAR_LINE of   *)
(* Extras/littlewood_critical_line.ml at its edge Re s = 1/2 + d. So the     *)
(* real part of the sum of the 1/(s1 - rho_i), which is the sum of the       *)
(* real parts (RE_VSUM), is at most |f'/f(s1)| plus the error of the         *)
(* formula. The statement has the formula of VK_LOCAL with L in the place    *)
(* of its logarithm, and the two bounds at s1.                               *)
(* ------------------------------------------------------------------------- *)

let LWC_LOCAL_NEAR_LINE = prove
 (`?C. !m K f e a t L.
        vk_admissible m K f /\
        (!s. f s = Cx(&0) /\ &0 < Re s ==> Re s = &1 / &2) /\
        abs e <= &1 /\
        (!n. 1 <= n ==> norm(a n) <= mangoldt n) /\
        (!s. &1 < Re s
             ==> Cx e / (s - Cx(&1)) - complex_derivative f s / f s =
                 dseries a s) /\
        (&m + &1) * log(K * (abs t + &2)) + &2 <= L /\
        &2 / log L <= &1 / &2
        ==> ?n rho.
              (!i. 1 <= i /\ i <= n
                   ==> f(rho i) = Cx(&0) /\ Re(rho i) = &1 / &2) /\
              (!s. norm(s - (Cx(&2) + ii * Cx t)) <= &7 / &4 /\
                   f s = Cx(&0)
                   ==> ?i. 1 <= i /\ i <= n /\ rho i = s) /\
              (!s. norm(s - (Cx(&2) + ii * Cx t)) <= &33 / &20 /\
                   ~(f s = Cx(&0))
                   ==> norm(complex_derivative f s / f s -
                            vsum(1..n) (\i. inv(s - rho i)))
                       <= C * L) /\
              (!p. norm(p - (Cx(&2) + ii * Cx t)) <= &33 / &20
                   ==> vk_order f p =
                       CARD {i | 1 <= i /\ i <= n /\ rho i = p}) /\
              norm(complex_derivative f
                     (Cx(&1 / &2 + &2 / log L) + ii * Cx t) /
                   f(Cx(&1 / &2 + &2 / log L) + ii * Cx t)) <= C * L /\
              sum(1..n)
                 (\i. Re(inv((Cx(&1 / &2 + &2 / log L) + ii * Cx t) -
                             rho i))) <= C * L`,
  X_CHOOSE_THEN `C0:real` (LABEL_TAC "loc") VK_LOCAL THEN
  X_CHOOSE_THEN `C1:real` (LABEL_TAC "edge") LWC_LOGDERIV_NEAR_LINE THEN
  EXISTS_TAC `abs C0 + abs C1` THEN REPEAT GEN_TAC THEN
  INTRO_TAC "adm zh e an ds L d" THEN
  USE_THEN "adm" (STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [vk_admissible]) THEN
  MP_TAC(SPECL [`m:num`; `K:real`; `t:real`; `L:real`] LWC_HEIGHT_LOG) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(SPECL [`m:num`; `K:real`; `t:real`; `L:real`] LWC_HEIGHT) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (ASSUME_TAC o CONJUNCT1)) THEN
  ABBREV_TAC `d = &2 / log L` THEN
  SUBGOAL_THEN `&0 < d` ASSUME_TAC THENL
   [EXPAND_TAC "d" THEN MATCH_MP_TAC REAL_LT_DIV THEN
    ASM_REWRITE_TAC[] THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  ABBREV_TAC `s1 = Cx(&1 / &2 + d) + ii * Cx t` THEN
  SUBGOAL_THEN `Re s1 = &1 / &2 + d /\ Im s1 = t` STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "s1" THEN
    REWRITE_TAC[RE_ADD; IM_ADD; RE_CX; IM_CX; RE_MUL_II; IM_MUL_II] THEN
    REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `norm(complex_derivative f s1 / f s1) <= abs C1 * L`
  ASSUME_TAC THENL
   [REMOVE_THEN "edge" (MP_TAC o SPECL
     [`m:num`; `K:real`; `f:complex->complex`; `e:real`; `a:num->complex`;
      `s1:complex`; `L:real`]) THEN
    ASM_REWRITE_TAC[] THEN
    ANTS_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    MATCH_MP_TAC(REAL_ARITH
     `c * x <= a * l ==> n <= c * x ==> n <= a * l`) THEN
    TRANS_TAC REAL_LE_TRANS `abs C1 * L rpow (&3 / &2 - (&1 / &2 + d))` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC REAL_LE_RMUL THEN
      CONJ_TAC THENL [REAL_ARITH_TAC; ALL_TAC] THEN
      MATCH_MP_TAC RPOW_POS_LE THEN ASM_REAL_ARITH_TAC;
      MATCH_MP_TAC REAL_LE_LMUL THEN REWRITE_TAC[REAL_ABS_POS] THEN
      TRANS_TAC REAL_LE_TRANS `L rpow &1` THEN CONJ_TAC THENL
       [MATCH_MP_TAC RPOW_MONO_LE THEN ASM_REAL_ARITH_TAC;
        REWRITE_TAC[RPOW_POW; REAL_POW_1; REAL_LE_REFL]]];
    ALL_TAC] THEN
  REMOVE_THEN "loc" (MP_TAC o SPECL
   [`m:num`; `K:real`; `f:complex->complex`]) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o SPEC `t:real`) THEN
  INTRO_TAC "@n rho. r1 r2 r3 r4 r5" THEN
  ABBREV_TAC `l0 = log K + (&m + &1) * log(abs t + &2)` THEN
  MAP_EVERY EXISTS_TAC [`n:num`; `rho:num->complex`] THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `C0 * l0 <= abs C0 * L /\ &0 <= abs C1 * L /\ &0 <= abs C0 * L`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THENL
     [TRANS_TAC REAL_LE_TRANS `abs C0 * l0` THEN CONJ_TAC THENL
       [MATCH_MP_TAC REAL_LE_RMUL THEN ASM_REAL_ARITH_TAC;
        MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REAL_ARITH_TAC];
      MATCH_MP_TAC REAL_LE_MUL THEN ASM_REAL_ARITH_TAC;
      MATCH_MP_TAC REAL_LE_MUL THEN ASM_REAL_ARITH_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `norm(s1 - (Cx(&2) + ii * Cx t)) <= &33 / &20 /\ ~(f(s1:complex) = Cx(&0))`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [EXPAND_TAC "s1" THEN
      REWRITE_TAC[COMPLEX_RING `(a + b) - (c + b):complex = a - c`;
                  GSYM CX_SUB; COMPLEX_NORM_CX] THEN
      ASM_REAL_ARITH_TAC;
      DISCH_TAC THEN REMOVE_THEN "zh" (MP_TAC o SPEC `s1:complex`) THEN
      ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC];
    ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [X_GEN_TAC `i:num` THEN DISCH_TAC THEN
    REMOVE_THEN "r1" (MP_TAC o SPEC `i:num`) THEN ASM_REWRITE_TAC[] THEN
    STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    USE_THEN "zh" MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
    MP_TAC(SPEC `(rho:num->complex) i - (Cx(&2) + ii * Cx t)`
      COMPLEX_NORM_GE_RE_IM) THEN
    REWRITE_TAC[RE_SUB; RE_ADD; RE_CX; RE_MUL_II; IM_CX] THEN
    ASM_REAL_ARITH_TAC;
    X_GEN_TAC `s:complex` THEN DISCH_TAC THEN
    REMOVE_THEN "r4" (MP_TAC o SPEC `s:complex`) THEN ASM_REWRITE_TAC[] THEN
    ASM_REAL_ARITH_TAC;
    ASM_REAL_ARITH_TAC;
    REMOVE_THEN "r4" (MP_TAC o SPEC `s1:complex`) THEN ASM_REWRITE_TAC[] THEN
    SIMP_TAC[GSYM RE_VSUM; FINITE_NUMSEG] THEN
    MP_TAC(SPEC `complex_derivative f s1 / f s1` COMPLEX_NORM_GE_RE_IM) THEN
    MP_TAC(SPEC `complex_derivative f s1 / f s1 -
                 vsum(1..n) (\i. inv(s1 - (rho:num->complex) i))`
      COMPLEX_NORM_GE_RE_IM) THEN
    REWRITE_TAC[RE_SUB] THEN ASM_REAL_ARITH_TAC]);;

(* ------------------------------------------------------------------------- *)
(* One zero across the line. Let rho = 1/2 + i g with g other than t, let    *)
(* d > 0, and let the segment run from p = 1/2 - d + i t to                  *)
(* q = 1/2 + d + i t. Then the imaginary part of the integral of             *)
(* 1/(s - rho) - 1/(q - rho) over the segment is at most                     *)
(* (2 pi + 4) d Re(1/(q - rho)) = (2 pi + 4) d^2 / (d^2 + (t - g)^2) in      *)
(* absolute value.                                                           *)
(*                                                                           *)
(* The integral is that of 1/(s - rho) minus 2 d / (q - rho)                 *)
(* (HAS_PATH_INTEGRAL_CONST_LINEPATH). If |t - g| < d, the first has an      *)
(* imaginary part of less than pi in absolute value (RVM_ARG_POLE of         *)
(* Extras/zero_counting.ml: rho is not on the segment), the second one of    *)
(* at most 2 d |t - g| / (d^2 + (t - g)^2) <= 2 d^2 / (d^2 + (t - g)^2),     *)
(* and d^2 / (d^2 + (t - g)^2) > 1/2. If |t - g| >= d, then on the segment   *)
(*   |1/(s - rho) - 1/(q - rho)| = |q - s| / (|s - rho| |q - rho|)           *)
(*                               <= 2 d / (t - g)^2                          *)
(*                               <= 4 d / (d^2 + (t - g)^2),                 *)
(* and the integral is at most 2 d times that                                *)
(* (HAS_PATH_INTEGRAL_BOUND_LINEPATH), where 8 <= 2 pi + 4.                  *)
(* ------------------------------------------------------------------------- *)

let LWC_ARG_ZERO = prove
 (`!t d rho.
        &0 < d /\ Re rho = &1 / &2 /\ ~(Im rho = t)
        ==> (\s. inv(s - rho) - inv((Cx(&1 / &2 + d) + ii * Cx t) - rho))
            path_integrable_on
            linepath(Cx(&1 / &2 - d) + ii * Cx t,
                     Cx(&1 / &2 + d) + ii * Cx t) /\
            abs(Im(path_integral
                    (linepath(Cx(&1 / &2 - d) + ii * Cx t,
                              Cx(&1 / &2 + d) + ii * Cx t))
                    (\s. inv(s - rho) -
                         inv((Cx(&1 / &2 + d) + ii * Cx t) - rho))))
            <= (&2 * pi + &4) * d *
               Re(inv((Cx(&1 / &2 + d) + ii * Cx t) - rho))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ABBREV_TAC `p = Cx(&1 / &2 - d) + ii * Cx t` THEN
  ABBREV_TAC `q = Cx(&1 / &2 + d) + ii * Cx t` THEN
  ABBREV_TAC `g = t - Im rho` THEN
  SUBGOAL_THEN
   `Re p = &1 / &2 - d /\ Im p = t /\ Re q = &1 / &2 + d /\ Im q = t /\
    q - p = Cx(&2 * d)`
  STRIP_ASSUME_TAC THENL
   [MAP_EVERY EXPAND_TAC ["p"; "q"] THEN
    REWRITE_TAC[RE_ADD; IM_ADD; RE_CX; IM_CX; RE_MUL_II; IM_MUL_II;
                CX_SUB; CX_ADD; CX_MUL] THEN
    REPEAT(CONJ_TAC THENL [REAL_ARITH_TAC; ALL_TAC]) THEN
    CONV_TAC COMPLEX_RING;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `~(g = &0) /\ &0 < g pow 2 /\ &0 < d pow 2 /\
    &0 < d pow 2 + g pow 2`
  STRIP_ASSUME_TAC THENL
   [SUBGOAL_THEN `~(g = &0) /\ ~(d = &0)` STRIP_ASSUME_TAC THENL
     [EXPAND_TAC "g" THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    MP_TAC(SPEC `g:real` REAL_LT_POW_2) THEN
    MP_TAC(SPEC `d:real` REAL_LT_POW_2) THEN
    ASM_REWRITE_TAC[] THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `Re(inv(q - rho)) = d / (d pow 2 + g pow 2) /\
    Im(inv(q - rho)) = --g / (d pow 2 + g pow 2)`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[complex_inv; RE; IM; RE_SUB; IM_SUB] THEN
    ASM_REWRITE_TAC[REAL_ARITH `(&1 / &2 + d) - &1 / &2 = d`];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!s. s IN segment[p,q]
        ==> Im s = t /\ &1 / &2 - d <= Re s /\ Re s <= &1 / &2 + d`
  (LABEL_TAC "seg") THENL
   [GEN_TAC THEN DISCH_THEN(MP_TAC o MATCH_MP SEGMENT_COMPONENTS) THEN
    ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `~(rho IN segment[p:complex,q])` ASSUME_TAC THENL
   [DISCH_TAC THEN USE_THEN "seg" (fun th ->
      FIRST_ASSUM(MP_TAC o MATCH_MP th)) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`rho:complex`; `p:complex`; `q:complex`] RVM_ARG_POLE) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `((\s. inv(s - rho) - inv(q - rho)) has_path_integral
     (path_integral (linepath(p,q)) (\s. inv(s - rho)) -
      inv(q - rho) * Cx(&2 * d))) (linepath(p,q))`
  (LABEL_TAC "int") THENL
   [MATCH_MP_TAC HAS_PATH_INTEGRAL_SUB THEN
    ASM_SIMP_TAC[HAS_PATH_INTEGRAL_INTEGRAL] THEN
    MP_TAC(ISPECL [`p:complex`; `q:complex`; `inv(q - rho:complex)`]
      HAS_PATH_INTEGRAL_CONST_LINEPATH) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [REWRITE_TAC[path_integrable_on] THEN ASM_MESON_TAC[]; ALL_TAC] THEN
  ASM_CASES_TAC `abs g < d` THENL
   [REMOVE_THEN "int" (SUBST1_TAC o MATCH_MP PATH_INTEGRAL_UNIQUE) THEN
    ASM_REWRITE_TAC[IM_SUB; IM_MUL_CX] THEN
    UNDISCH_TAC
     `abs(Im(path_integral (linepath(p,q)) (\s. inv(s - rho)))) < pi` THEN
    SPEC_TAC(`Im(path_integral (linepath(p,q)) (\s. inv(s - rho)))`,
             `i:real`) THEN
    GEN_TAC THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `&1 / &2 < d pow 2 / (d pow 2 + g pow 2) /\
      abs(--g / (d pow 2 + g pow 2) * &2 * d)
      <= &2 * d pow 2 / (d pow 2 + g pow 2)`
    STRIP_ASSUME_TAC THENL
     [CONJ_TAC THENL
       [ASM_SIMP_TAC[REAL_LT_RDIV_EQ] THEN
        SUBGOAL_THEN `(g:real) pow 2 < d pow 2` MP_TAC THENL
         [REWRITE_TAC[GSYM REAL_LT_SQUARE_ABS] THEN ASM_REAL_ARITH_TAC;
          REAL_ARITH_TAC];
        REWRITE_TAC[REAL_ABS_MUL; REAL_ABS_DIV; REAL_ABS_NEG;
                    REAL_ABS_NUM] THEN
        ASM_SIMP_TAC[REAL_ARITH `&0 < x ==> abs x = x`] THEN
        REWRITE_TAC[REAL_ARITH
         `a / q * &2 * d = (a * &2 * d) / q /\
          &2 * x / q = (&2 * x) / q`] THEN
        ASM_SIMP_TAC[REAL_LE_DIV2_EQ] THEN
        MP_TAC(SPECL [`d - abs g`; `d:real`] REAL_LE_MUL) THEN
        ASM_REAL_ARITH_TAC];
      MP_TAC(SPECL [`pi`; `&2 * d pow 2 / (d pow 2 + g pow 2) - &1`]
        REAL_LT_MUL) THEN
      MP_TAC PI_POS THEN ASM_REAL_ARITH_TAC];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`\s. inv(s - rho) - inv(q - rho:complex)`;
    `path_integral (linepath(p,q)) (\s. inv(s - rho)) -
     inv(q - rho) * Cx(&2 * d)`;
    `p:complex`; `q:complex`; `&4 * d / (d pow 2 + g pow 2)`]
   HAS_PATH_INTEGRAL_BOUND_LINEPATH) THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `&0 <= d pow 2 / (d pow 2 + g pow 2)` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_LE_DIV THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  ANTS_TAC THENL
   [CONJ_TAC THENL
     [MATCH_MP_TAC REAL_LE_MUL THEN CONJ_TAC THENL
       [REAL_ARITH_TAC; MATCH_MP_TAC REAL_LE_DIV THEN ASM_REAL_ARITH_TAC];
      ALL_TAC] THEN
    X_GEN_TAC `s:complex` THEN DISCH_TAC THEN
    USE_THEN "seg" (fun th ->
      FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP th)) THEN
    SUBGOAL_THEN
     `norm((q - rho) - (s - rho):complex) <= &2 * d /\
      abs g <= norm(s - rho:complex) /\ abs g <= norm(q - rho:complex)`
    STRIP_ASSUME_TAC THENL
     [REPEAT CONJ_TAC THENL
       [MP_TAC(SPEC `(q - rho) - (s - rho):complex`
          COMPLEX_NORM_LE_RE_IM) THEN
        ASM_REWRITE_TAC[RE_SUB; IM_SUB] THEN ASM_REAL_ARITH_TAC;
        MP_TAC(SPEC `s - rho:complex` COMPLEX_NORM_GE_RE_IM) THEN
        ASM_REWRITE_TAC[IM_SUB] THEN REAL_ARITH_TAC;
        MP_TAC(SPEC `q - rho:complex` COMPLEX_NORM_GE_RE_IM) THEN
        ASM_REWRITE_TAC[IM_SUB] THEN REAL_ARITH_TAC];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `inv(s - rho) - inv(q - rho) =
      ((q - rho) - (s - rho)) / ((s - rho) * (q - rho):complex)`
    SUBST1_TAC THENL
     [SUBGOAL_THEN
       `~(s - rho = Cx(&0)) /\ ~(q - rho:complex = Cx(&0))`
      MP_TAC THENL
       [REWRITE_TAC[GSYM COMPLEX_NORM_NZ] THEN ASM_REAL_ARITH_TAC;
        CONV_TAC COMPLEX_FIELD];
      ALL_TAC] THEN
    REWRITE_TAC[COMPLEX_NORM_DIV; COMPLEX_NORM_MUL] THEN
    TRANS_TAC REAL_LE_TRANS `(&2 * d) / g pow 2` THEN CONJ_TAC THENL
     [REWRITE_TAC[real_div] THEN MATCH_MP_TAC REAL_LE_MUL2 THEN
      ASM_REWRITE_TAC[NORM_POS_LE; REAL_LE_INV_EQ] THEN CONJ_TAC THENL
       [MATCH_MP_TAC REAL_LE_MUL THEN REWRITE_TAC[NORM_POS_LE];
        MATCH_MP_TAC REAL_LE_INV2 THEN ASM_REWRITE_TAC[] THEN
        GEN_REWRITE_TAC LAND_CONV [GSYM REAL_POW2_ABS] THEN
        REWRITE_TAC[REAL_POW_2] THEN
        MATCH_MP_TAC REAL_LE_MUL2 THEN ASM_REWRITE_TAC[REAL_ABS_POS]];
      ASM_SIMP_TAC[REAL_LE_LDIV_EQ] THEN
      REWRITE_TAC[REAL_ARITH `(&4 * d / q) * g = (&4 * d * g) / q`] THEN
      ASM_SIMP_TAC[REAL_LE_RDIV_EQ] THEN
      SUBGOAL_THEN `(d:real) pow 2 <= g pow 2` ASSUME_TAC THENL
       [REWRITE_TAC[GSYM REAL_LE_SQUARE_ABS] THEN ASM_REAL_ARITH_TAC;
        ALL_TAC] THEN
      MP_TAC(SPECL [`&2 * d`; `(g:real) pow 2 - d pow 2`] REAL_LE_MUL) THEN
      ASM_REAL_ARITH_TAC];
    ALL_TAC] THEN
  REMOVE_THEN "int" (SUBST1_TAC o MATCH_MP PATH_INTEGRAL_UNIQUE) THEN
  REWRITE_TAC[COMPLEX_NORM_CX] THEN
  ASM_SIMP_TAC[REAL_ARITH `&0 < d ==> abs(&2 * d) = &2 * d`] THEN
  MP_TAC(SPEC
   `path_integral (linepath(p,q)) (\s. inv(s - rho)) -
    inv(q - rho) * Cx(&2 * d)` COMPLEX_NORM_GE_RE_IM) THEN
  MP_TAC(SPECL [`&2 * pi - &4`; `(d:real) pow 2 / (d pow 2 + g pow 2)`]
    REAL_LE_MUL) THEN
  MP_TAC PI_APPROX_32 THEN ASM_REAL_ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* The argument of f across the line. Let f be as in LWC_LOCAL_NEAR_LINE,    *)
(* with d = 2 / log L <= 1/20 and without a zero at 1/2 + i t. Then the      *)
(* imaginary part of the integral of f'/f over the segment from              *)
(* p = 1/2 - d + i t to q = 1/2 + d + i t is at most (4 pi + 20) C L / log L *)
(* in absolute value, C the constant of LWC_LOCAL_NEAR_LINE.                 *)
(*                                                                           *)
(* The segment lies in the disc of radius 33/20 about 2 + i t and has no     *)
(* zero of f: a zero on it has the real part 1/2. With the list rho_i of     *)
(* the local formula, no rho_i has the imaginary part t. Let                 *)
(*   G(s) = the sum of the 1/(s - rho_i) - 1/(q - rho_i).                    *)
(* On the segment f'/f - G is the error of the formula at s plus the sum     *)
(* of the 1/(q - rho_i), which is f'/f(q) minus the error at q: at most      *)
(* 3 C L in absolute value, so that the integral of f'/f - G is at most      *)
(* 3 C L times 2 d (HAS_PATH_INTEGRAL_BOUND_LINEPATH). The integral of G is  *)
(* the sum of the integrals of its terms (PATH_INTEGRAL_VSUM), with          *)
(* imaginary parts at most (2 pi + 4) d Re(1/(q - rho_i)) by LWC_ARG_ZERO,   *)
(* and the sum of the Re(1/(q - rho_i)) is at most C L. Together:            *)
(* (2 pi + 10) d C L.                                                        *)
(* ------------------------------------------------------------------------- *)

let LWC_ARG_CROSSING = prove
 (`?C. !m K f e a t L.
        vk_admissible m K f /\
        (!s. f s = Cx(&0) /\ &0 < Re s ==> Re s = &1 / &2) /\
        abs e <= &1 /\
        (!n. 1 <= n ==> norm(a n) <= mangoldt n) /\
        (!s. &1 < Re s
             ==> Cx e / (s - Cx(&1)) - complex_derivative f s / f s =
                 dseries a s) /\
        (&m + &1) * log(K * (abs t + &2)) + &2 <= L /\
        &2 / log L <= &1 / &20 /\
        ~(f(Cx(&1 / &2) + ii * Cx t) = Cx(&0))
        ==> abs(Im(path_integral
                    (linepath(Cx(&1 / &2 - &2 / log L) + ii * Cx t,
                              Cx(&1 / &2 + &2 / log L) + ii * Cx t))
                    (\s. complex_derivative f s / f s)))
            <= C * L / log L`,
  X_CHOOSE_THEN `C0:real` (LABEL_TAC "P") LWC_LOCAL_NEAR_LINE THEN
  EXISTS_TAC `(&4 * pi + &20) * C0` THEN
  REPEAT GEN_TAC THEN INTRO_TAC "adm zh e an ds L d nz" THEN
  USE_THEN "adm" (STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [vk_admissible]) THEN
  MP_TAC(SPECL [`m:num`; `K:real`; `t:real`; `L:real`] LWC_HEIGHT) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (ASSUME_TAC o CONJUNCT1)) THEN
  REMOVE_THEN "P" (MP_TAC o SPECL
   [`m:num`; `K:real`; `f:complex->complex`; `e:real`; `a:num->complex`;
    `t:real`; `L:real`]) THEN
  ASM_REWRITE_TAC[] THEN
  ANTS_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  INTRO_TAC "@n rho. c1 c2 c3 c4 c5 c6" THEN
  SUBGOAL_THEN
   `((&4 * pi + &20) * C0) * L / log L =
    (&2 * pi + &10) * &2 / log L * C0 * L`
  SUBST1_TAC THENL [REWRITE_TAC[real_div] THEN REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `&0 < &2 / log L` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_LT_DIV THEN ASM_REWRITE_TAC[] THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  ABBREV_TAC `d = &2 / log L` THEN
  ABBREV_TAC `p = Cx(&1 / &2 - d) + ii * Cx t` THEN
  ABBREV_TAC `q = Cx(&1 / &2 + d) + ii * Cx t` THEN
  SUBGOAL_THEN
   `Re p = &1 / &2 - d /\ Im p = t /\ Re q = &1 / &2 + d /\ Im q = t /\
    q - p = Cx(&2 * d)`
  STRIP_ASSUME_TAC THENL
   [MAP_EVERY EXPAND_TAC ["p"; "q"] THEN
    REWRITE_TAC[RE_ADD; IM_ADD; RE_CX; IM_CX; RE_MUL_II; IM_MUL_II;
                CX_SUB; CX_ADD; CX_MUL] THEN
    REPEAT(CONJ_TAC THENL [REAL_ARITH_TAC; ALL_TAC]) THEN
    CONV_TAC COMPLEX_RING;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!z. Re z = &1 / &2 /\ Im z = t ==> ~((f:complex->complex) z = Cx(&0))`
  (LABEL_TAC "half") THENL
   [REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `z = Cx(&1 / &2) + ii * Cx t` SUBST_ALL_TAC THENL
     [ASM_REWRITE_TAC[COMPLEX_EQ; RE_ADD; IM_ADD; RE_CX; IM_CX; RE_MUL_II;
                      IM_MUL_II] THEN
      REAL_ARITH_TAC;
      ASM_MESON_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!s. s IN segment[p,q]
        ==> norm(s - (Cx(&2) + ii * Cx t)) <= &33 / &20 /\
            ~((f:complex->complex) s = Cx(&0))`
  (LABEL_TAC "seg") THENL
   [GEN_TAC THEN DISCH_THEN(MP_TAC o MATCH_MP SEGMENT_COMPONENTS) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    (CONJ_TAC THENL
      [MP_TAC(SPEC `s - (Cx(&2) + ii * Cx t)` COMPLEX_NORM_LE_RE_IM) THEN
       REWRITE_TAC[RE_SUB; IM_SUB; RE_ADD; IM_ADD; RE_CX; IM_CX; RE_MUL_II;
                   IM_MUL_II] THEN
       ASM_REAL_ARITH_TAC;
       DISCH_TAC THEN USE_THEN "zh" (MP_TAC o SPEC `s:complex`) THEN
       ANTS_TAC THENL
        [ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC; DISCH_TAC] THEN
       USE_THEN "half" (MP_TAC o SPEC `s:complex`) THEN
       ANTS_TAC THENL [ASM_REAL_ARITH_TAC; ASM_REWRITE_TAC[]]]);
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(\s. complex_derivative f s / f s) path_integrable_on linepath(p,q)`
  ASSUME_TAC THENL [ASM_SIMP_TAC[RVM_SIDE_CONTINUOUS]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!i. 1 <= i /\ i <= n
        ==> (\s. inv(s - rho i) - inv(q - rho i)) path_integrable_on
            linepath(p,q) /\
            abs(Im(path_integral (linepath(p,q))
                     (\s. inv(s - rho i) - inv(q - rho i))))
            <= (&2 * pi + &4) * d * Re(inv(q - (rho:num->complex) i))`
  (LABEL_TAC "zero") THENL
   [X_GEN_TAC `i:num` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`t:real`; `d:real`; `(rho:num->complex) i`]
      LWC_ARG_ZERO) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
    USE_THEN "c1" (MP_TAC o SPEC `i:num`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    USE_THEN "half" (MP_TAC o SPEC `(rho:num->complex) i`) THEN
    ANTS_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ABBREV_TAC
   `G = \s. vsum(1..n)
               (\i. inv(s - rho i) - inv(q - (rho:num->complex) i))` THEN
  SUBGOAL_THEN
   `(G:complex->complex) path_integrable_on linepath(p,q) /\
    path_integral (linepath(p,q)) G =
    vsum(1..n)
     (\i. path_integral (linepath(p,q))
            (\s. inv(s - rho i) - inv(q - (rho:num->complex) i)))`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "G" THEN
    MP_TAC(ISPECL
     [`\i s. inv(s - rho i) - inv(q - (rho:num->complex) i)`;
      `linepath(p:complex,q)`; `1..n`] PATH_INTEGRAL_VSUM) THEN
    MP_TAC(ISPECL
     [`\i s. inv(s - rho i) - inv(q - (rho:num->complex) i)`;
      `linepath(p:complex,q)`; `1..n`] PATH_INTEGRABLE_VSUM) THEN
    ASM_SIMP_TAC[FINITE_NUMSEG; IN_NUMSEG];
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 <= C0 * L` ASSUME_TAC THENL
   [USE_THEN "c5" MP_TAC THEN
    MATCH_MP_TAC(REAL_ARITH `&0 <= n ==> n <= c ==> &0 <= c`) THEN
    REWRITE_TAC[NORM_POS_LE];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`\s. complex_derivative f s / f s - (G:complex->complex) s`;
    `path_integral (linepath(p,q)) (\s. complex_derivative f s / f s) -
     path_integral (linepath(p,q)) G`;
    `p:complex`; `q:complex`; `&3 * C0 * L`]
   HAS_PATH_INTEGRAL_BOUND_LINEPATH) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC HAS_PATH_INTEGRAL_SUB THEN
      ASM_SIMP_TAC[HAS_PATH_INTEGRAL_INTEGRAL];
      ASM_REAL_ARITH_TAC;
      X_GEN_TAC `s:complex` THEN DISCH_TAC THEN EXPAND_TAC "G" THEN
      SIMP_TAC[VSUM_SUB; FINITE_NUMSEG] THEN
      USE_THEN "seg" (fun th ->
        MP_TAC(MATCH_MP th (ASSUME `s IN segment[p:complex,q]`)) THEN
        MP_TAC(SPEC `q:complex` th)) THEN
      REWRITE_TAC[ENDS_IN_SEGMENT] THEN
      DISCH_THEN(fun th1 -> DISCH_THEN(fun th2 ->
        USE_THEN "c3" (fun th ->
          MP_TAC(MATCH_MP th th1) THEN MP_TAC(MATCH_MP th th2)))) THEN
      USE_THEN "c5" MP_TAC THEN SPEC_TAC(`C0 * L:real`,`c:real`) THEN
      GEN_TAC THEN CONV_TAC NORM_ARITH];
    ALL_TAC] THEN
  REWRITE_TAC[ASSUME `q - p = Cx(&2 * d)`; COMPLEX_NORM_CX] THEN
  SUBGOAL_THEN `abs(&2 * d) = &2 * d` SUBST1_TAC THENL
   [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN
   `abs(Im(path_integral (linepath(p,q)) (G:complex->complex)))
    <= (&2 * pi + &4) * d * C0 * L`
  MP_TAC THENL
   [ASM_SIMP_TAC[IM_VSUM; FINITE_NUMSEG] THEN
    TRANS_TAC REAL_LE_TRANS
     `sum(1..n) (\i. (&2 * pi + &4) * d *
                     Re(inv(q - (rho:num->complex) i)))` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC SUM_ABS_LE THEN
      ASM_SIMP_TAC[FINITE_NUMSEG; IN_NUMSEG];
      REWRITE_TAC[SUM_LMUL] THEN
      MATCH_MP_TAC REAL_LE_LMUL THEN CONJ_TAC THENL
       [MP_TAC PI_POS THEN REAL_ARITH_TAC; ALL_TAC] THEN
      MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REWRITE_TAC[] THEN
      ASM_REAL_ARITH_TAC];
    ALL_TAC] THEN
  MP_TAC(SPEC
   `path_integral (linepath(p,q)) (\s. complex_derivative f s / f s) -
    path_integral (linepath(p,q)) G` COMPLEX_NORM_GE_RE_IM) THEN
  REWRITE_TAC[IM_SUB] THEN REAL_ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* A horizontal line through no zero on the critical line. If the zeros of   *)
(* f in Re s > 0 lie on the line Re s = 1/2 and 1/2 + i t is no zero, then   *)
(* f has no zero u + i t with u > 0.                                         *)
(* ------------------------------------------------------------------------- *)

let LWC_HORIZONTAL_NONZERO = prove
 (`!f t. (!s. f s = Cx(&0) /\ &0 < Re s ==> Re s = &1 / &2) /\
         ~(f(Cx(&1 / &2) + ii * Cx t) = Cx(&0))
         ==> !u. &0 < u ==> ~(f(Cx u + ii * Cx t) = Cx(&0))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN X_GEN_TAC `u:real` THEN
  DISCH_TAC THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `Cx u + ii * Cx t`) THEN
  ASM_REWRITE_TAC[RE_ADD; RE_CX; RE_MUL_II; IM_CX; REAL_NEG_0;
                  REAL_ADD_RID] THEN
  DISCH_THEN SUBST_ALL_TAC THEN ASM_MESON_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The integral of f'/f over a horizontal segment without a zero of f is     *)
(* the sum of the integrals over its two parts (PATH_INTEGRAL_SPLIT; the     *)
(* integrand is continuous on the segment by RVM_SIDE_CONTINUOUS of          *)
(* Extras/zero_counting.ml).                                                 *)
(* ------------------------------------------------------------------------- *)

let LWC_HORIZONTAL_SPLIT = prove
 (`!f x y z t.
        f holomorphic_on (:complex) /\ x <= y /\ y <= z /\
        (!u. x <= u /\ u <= z ==> ~(f(Cx u + ii * Cx t) = Cx(&0)))
        ==> path_integral (linepath(Cx x + ii * Cx t,Cx z + ii * Cx t))
                          (\s. complex_derivative f s / f s) =
            path_integral (linepath(Cx x + ii * Cx t,Cx y + ii * Cx t))
                          (\s. complex_derivative f s / f s) +
            path_integral (linepath(Cx y + ii * Cx t,Cx z + ii * Cx t))
                          (\s. complex_derivative f s / f s)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `?k. &0 <= k /\ k <= &1 /\ y - x = k * (z - x)`
  STRIP_ASSUME_TAC THENL
   [ASM_CASES_TAC `z:real = x` THENL
     [EXISTS_TAC `&0` THEN ASM_REAL_ARITH_TAC;
      EXISTS_TAC `(y - x) / (z - x):real` THEN
      SUBGOAL_THEN `&0 < z - x` ASSUME_TAC THENL
       [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
      ASM_SIMP_TAC[REAL_LE_RDIV_EQ; REAL_LE_LDIV_EQ; REAL_DIV_RMUL;
                   REAL_LT_IMP_NZ] THEN
      ASM_REAL_ARITH_TAC];
    ALL_TAC] THEN
  MATCH_MP_TAC PATH_INTEGRAL_SPLIT THEN EXISTS_TAC `k:real` THEN
  ASM_REWRITE_TAC[COMPLEX_CMUL; GSYM CX_SUB; GSYM CX_MUL;
                  COMPLEX_RING `(a + b) - (c + b):complex = a - c`] THEN
  MP_TAC(ISPECL [`f:complex->complex`; `Cx x + ii * Cx t`;
                 `Cx z + ii * Cx t`] RVM_SIDE_CONTINUOUS) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL [ALL_TAC; SIMP_TAC[]] THEN
  X_GEN_TAC `s:complex` THEN
  DISCH_THEN(MP_TAC o MATCH_MP SEGMENT_COMPONENTS) THEN
  REWRITE_TAC[RE_ADD; IM_ADD; RE_CX; IM_CX; RE_MUL_II; IM_MUL_II] THEN
  DISCH_TAC THEN
  SUBGOAL_THEN `s = Cx(Re s) + ii * Cx t` SUBST1_TAC THENL
   [REWRITE_TAC[COMPLEX_EQ; RE_ADD; IM_ADD; RE_CX; IM_CX; RE_MUL_II;
                IM_MUL_II] THEN
    ASM_REAL_ARITH_TAC;
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REAL_ARITH_TAC]);;

(* ------------------------------------------------------------------------- *)
(* The argument of f along the segment from 1/2 - d + i t to 2 + i t,        *)
(* d = 2 / log L <= 1/20, if 1/2 + i t is no zero of f: the segment across   *)
(* the line (LWC_ARG_CROSSING) and the segment from 1/2 + d + i t to         *)
(* 2 + i t (LWC_LOG_SEGMENT of Extras/littlewood_critical_line.ml, with its  *)
(* condition e = 0 or |t| >= 1), each O(L / log L).                          *)
(* ------------------------------------------------------------------------- *)

let LWC_ARG_HORIZONTAL = prove
 (`?C. !m K f e a t L.
        vk_admissible m K f /\
        (!s. f s = Cx(&0) /\ &0 < Re s ==> Re s = &1 / &2) /\
        abs e <= &1 /\
        (!n. 1 <= n ==> norm(a n) <= mangoldt n) /\
        (!s. &1 < Re s
             ==> Cx e / (s - Cx(&1)) - complex_derivative f s / f s =
                 dseries a s) /\
        (e = &0 \/ &1 <= abs t) /\
        (&m + &1) * log(K * (abs t + &2)) + &2 <= L /\
        &2 / log L <= &1 / &20 /\
        ~(f(Cx(&1 / &2) + ii * Cx t) = Cx(&0))
        ==> abs(Im(path_integral
                    (linepath(Cx(&1 / &2 - &2 / log L) + ii * Cx t,
                              Cx(&2) + ii * Cx t))
                    (\s. complex_derivative f s / f s)))
            <= C * L / log L`,
  X_CHOOSE_THEN `C1:real` (LABEL_TAC "seg") LWC_LOG_SEGMENT THEN
  X_CHOOSE_THEN `C2:real` (LABEL_TAC "cross") LWC_ARG_CROSSING THEN
  EXISTS_TAC `C1 + C2:real` THEN
  REPEAT GEN_TAC THEN INTRO_TAC "adm zh e an ds et L d nz" THEN
  USE_THEN "adm" (STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [vk_admissible]) THEN
  MP_TAC(SPECL [`m:num`; `K:real`; `t:real`; `L:real`] LWC_HEIGHT) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (ASSUME_TAC o CONJUNCT1)) THEN
  SUBGOAL_THEN `&0 < &2 / log L` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_LT_DIV THEN ASM_REWRITE_TAC[] THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`f:complex->complex`; `&1 / &2 - &2 / log L`; `&1 / &2 + &2 / log L`;
    `&2`; `t:real`] LWC_HORIZONTAL_SPLIT) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN
    REPEAT(CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC]) THEN
    X_GEN_TAC `u:real` THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`f:complex->complex`; `t:real`]
      LWC_HORIZONTAL_NONZERO) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_REAL_ARITH_TAC;
    DISCH_THEN SUBST1_TAC] THEN
  REMOVE_THEN "cross" (MP_TAC o SPECL
   [`m:num`; `K:real`; `f:complex->complex`; `e:real`; `a:num->complex`;
    `t:real`; `L:real`]) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  REMOVE_THEN "seg" (MP_TAC o SPECL
   [`m:num`; `K:real`; `f:complex->complex`; `e:real`; `a:num->complex`;
    `t:real`; `&1 / &2 + &2 / log L`; `L:real`]) THEN
  ASM_REWRITE_TAC[REAL_LE_REFL] THEN
  ANTS_TAC THENL [ASM_REAL_ARITH_TAC; DISCH_TAC] THEN
  REWRITE_TAC[IM_ADD] THEN
  MP_TAC(SPEC
   `path_integral
     (linepath(Cx(&1 / &2 + &2 / log L) + ii * Cx t,Cx(&2) + ii * Cx t))
     (\s. complex_derivative f s / f s)` COMPLEX_NORM_GE_RE_IM) THEN
  ASM_REAL_ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* The count at a height without a zero. Let f and g be as in the theorem    *)
(* below, let b >= 2 be a height such that f has no zero at 1/2 + i b and    *)
(* at 1/2 - i b, and let L >= (m + 1) log(K (b + 2)) + 2 with                *)
(* d = 2 / log L <= 1/20. Then the zeros z of f in Re s > 0 with             *)
(* |Im z| < b, counted with their orders, are                                *)
(*   (b / pi) log(Q b / 2 pi) - b / pi + O(L / log L + B + 1).               *)
(*                                                                           *)
(* By RVM_COUNT_SIDES of Extras/zero_counting.ml, 2 pi times their number    *)
(* is the sum of the imaginary parts of the integrals of f'/f over the       *)
(* four sides of the rectangle [9/20,2] x [-b,b]. The lower and the upper    *)
(* side are split at 1/2 - d (LWC_HORIZONTAL_SPLIT). To the right of it      *)
(* they are O(L / log L) (LWC_ARG_HORIZONTAL at the heights -b and b), and   *)
(* the right side is at most pi + 2 (RVM_SIDE_RIGHT_BOUND). The two parts    *)
(* to the left of 1/2 - d and the left side lie in the strip                 *)
(* 0 < Re s < 1/2, where RVM_LEFT_SEGMENT gives each of the three            *)
(* integrals by a logarithm h of g in the half-plane Re s > 1/2 (LH_LOG of   *)
(* Extras/lindelof_hypothesis.ml) and by A; in their sum the values at       *)
(* 9/20 and 11/20 cancel, and what is left is                                *)
(*   h(1/2 + d + i b) - h(1/2 + d - i b)                                     *)
(*     + A(1/2 + d + i b) - A(1/2 - d - i b)                                 *)
(*     - A(1/2 + d - i b) + A(1/2 - d + i b).                                *)
(* The difference of the two values of h is the integral of g'/g over the    *)
(* segments from 1/2 + d - i b to 2 - i b, from there to 2 + i b and back    *)
(* to 1/2 + d + i b (RVM_RIGHT_LOG_SEGMENT): at most C L / log L for the     *)
(* two horizontal ones (LWC_LOG_SEGMENT for g) and pi + 2 for the vertical   *)
(* one. The four values of A have the imaginary parts                        *)
(* (b/2) log(Q b / 2 pi) - b/2 and its negative, each up to B, which makes   *)
(* 2 b log(Q b / 2 pi) - 2 b up to 4 B. RVM_COUNT_NORMALIZE divides by       *)
(* 2 pi.                                                                     *)
(* ------------------------------------------------------------------------- *)

let RVM_COUNT_LITTLEWOOD_HEIGHT = prove
 (`?C. !m K f g e a e' a' A w Q B b L.
        vk_admissible m K f /\ vk_admissible m K g /\
        (!s. f s = Cx(&0) /\ &0 < Re s ==> Re s = &1 / &2) /\
        (!s. g s = Cx(&0) /\ &0 < Re s ==> Re s = &1 / &2) /\
        (!n. 1 <= n ==> norm(a n) <= mangoldt n) /\ abs e <= &1 /\
        (!s. &1 < Re s
             ==> Cx e / (s - Cx(&1)) - complex_derivative g s / g s =
                 dseries a s) /\
        A holomorphic_on {s | Re s > &0} /\ ~(w = Cx(&0)) /\
        (!s. &0 < Re s /\ Re s < &1
             ==> cexp(A s) * f s =
                 w * cexp(A(Cx(&1) - s)) * g(Cx(&1) - s)) /\
        (!x t. &9 / &20 <= x /\ x <= &11 / &20 /\ &2 <= abs t
               ==> abs(Im(A(Cx x + ii * Cx t)) -
                       (t / &2 * log(Q * abs t / (&2 * pi)) - t / &2))
                   <= B) /\
        (!n. 1 <= n ==> norm(a' n) <= mangoldt n) /\ abs e' <= &1 /\
        (!s. &1 < Re s
             ==> Cx e' / (s - Cx(&1)) - complex_derivative f s / f s =
                 dseries a' s) /\
        &2 <= b /\ (&m + &1) * log(K * (b + &2)) + &2 <= L /\
        &2 / log L <= &1 / &20 /\
        ~(f(Cx(&1 / &2) + ii * Cx b) = Cx(&0)) /\
        ~(f(Cx(&1 / &2) - ii * Cx b) = Cx(&0))
        ==> abs(sum {z | f z = Cx(&0) /\ &0 < Re z /\ abs(Im z) < b}
                    (\z. &(vk_order f z)) -
                (b / pi * log(Q * b / (&2 * pi)) - b / pi))
            <= C * (L / log L + B + &1)`,
  X_CHOOSE_THEN `C1:real` (LABEL_TAC "H") LWC_ARG_HORIZONTAL THEN
  X_CHOOSE_THEN `C2:real` (LABEL_TAC "S") LWC_LOG_SEGMENT THEN
  EXISTS_TAC `&2 * abs C1 + &2 * abs C2 + &2 * pi + &4` THEN
  REPEAT GEN_TAC THEN
  INTRO_TAC "af ag zf zg an e ds A w fe im an2 e2 ds2 b L d nzp nzm" THEN
  USE_THEN "af" (STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [vk_admissible]) THEN
  SUBGOAL_THEN `g holomorphic_on (:complex)` ASSUME_TAC THENL
   [USE_THEN "ag" MP_TAC THEN SIMP_TAC[vk_admissible]; ALL_TAC] THEN
  SUBGOAL_THEN `abs b = b /\ &1 <= b` STRIP_ASSUME_TAC THENL
   [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  MP_TAC(SPECL [`m:num`; `K:real`; `b:real`; `L:real`] LWC_HEIGHT) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (ASSUME_TAC o CONJUNCT1)) THEN
  SUBGOAL_THEN `&0 < &2 / log L /\ &0 < L / log L` STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN MATCH_MP_TAC REAL_LT_DIV THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  REMOVE_THEN "H" (fun th ->
    MP_TAC(SPECL [`m:num`; `K:real`; `f:complex->complex`; `e':real`;
                  `a':num->complex`; `--b:real`; `L:real`] th) THEN
    MP_TAC(SPECL [`m:num`; `K:real`; `f:complex->complex`; `e':real`;
                  `a':num->complex`; `b:real`; `L:real`] th)) THEN
  ASM_REWRITE_TAC[REAL_ABS_NEG; CX_NEG; COMPLEX_MUL_RNEG;
                  GSYM complex_sub] THEN
  DISCH_THEN(LABEL_TAC "up") THEN DISCH_THEN(LABEL_TAC "low") THEN
  REMOVE_THEN "S" (fun th ->
    MP_TAC(SPECL [`m:num`; `K:real`; `g:complex->complex`; `e:real`;
                  `a:num->complex`; `--b:real`; `&1 / &2 + &2 / log L`;
                  `L:real`] th) THEN
    MP_TAC(SPECL [`m:num`; `K:real`; `g:complex->complex`; `e:real`;
                  `a:num->complex`; `b:real`; `&1 / &2 + &2 / log L`;
                  `L:real`] th)) THEN
  SUBGOAL_THEN `&1 / &2 + &2 / log L <= &2` ASSUME_TAC THENL
   [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  ASM_REWRITE_TAC[REAL_ABS_NEG; CX_NEG; COMPLEX_MUL_RNEG;
                  GSYM complex_sub; REAL_LE_REFL] THEN
  DISCH_THEN(LABEL_TAC "gup") THEN DISCH_THEN(LABEL_TAC "glow") THEN
  MP_TAC(ISPECL [`f:complex->complex`; `e':real`; `a':num->complex`]
    RVM_SIDE_RIGHT_BOUND) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o SPECL [`--b:real`; `b:real`]) THEN
  REWRITE_TAC[CX_NEG; COMPLEX_MUL_RNEG; GSYM complex_sub] THEN
  DISCH_THEN(LABEL_TAC "fr") THEN
  MP_TAC(ISPECL [`g:complex->complex`; `e:real`; `a:num->complex`]
    RVM_SIDE_RIGHT_BOUND) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o SPECL [`--b:real`; `b:real`]) THEN
  REWRITE_TAC[CX_NEG; COMPLEX_MUL_RNEG; GSYM complex_sub] THEN
  DISCH_THEN(LABEL_TAC "gr") THEN
  SUBGOAL_THEN
   `abs(Im(A(Cx(&1 / &2 + &2 / log L) + ii * Cx b)) -
        (b / &2 * log(Q * b / (&2 * pi)) - b / &2)) <= B /\
    abs(Im(A(Cx(&1 / &2 - &2 / log L) + ii * Cx b)) -
        (b / &2 * log(Q * b / (&2 * pi)) - b / &2)) <= B /\
    abs(Im(A(Cx(&1 / &2 + &2 / log L) - ii * Cx b)) +
        (b / &2 * log(Q * b / (&2 * pi)) - b / &2)) <= B /\
    abs(Im(A(Cx(&1 / &2 - &2 / log L) - ii * Cx b)) +
        (b / &2 * log(Q * b / (&2 * pi)) - b / &2)) <= B`
  STRIP_ASSUME_TAC THENL
   [REMOVE_THEN "im" (fun th ->
      MP_TAC(SPECL [`&1 / &2 - &2 / log L`; `--b:real`] th) THEN
      MP_TAC(SPECL [`&1 / &2 + &2 / log L`; `--b:real`] th) THEN
      MP_TAC(SPECL [`&1 / &2 - &2 / log L`; `b:real`] th) THEN
      MP_TAC(SPECL [`&1 / &2 + &2 / log L`; `b:real`] th)) THEN
    ASM_REWRITE_TAC[REAL_ABS_NEG; CX_NEG; COMPLEX_MUL_RNEG;
                    GSYM complex_sub] THEN
    REPEAT(ANTS_TAC THENL [ASM_REAL_ARITH_TAC; DISCH_TAC]) THEN
    ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  ABBREV_TAC `d = &2 / log L` THEN ABBREV_TAC `X = L / log L` THEN
  MP_TAC(ISPECL [`f:complex->complex`; `b:real`] LWC_HORIZONTAL_NONZERO) THEN
  MP_TAC(ISPECL [`f:complex->complex`; `--b:real`]
    LWC_HORIZONTAL_NONZERO) THEN
  ASM_REWRITE_TAC[CX_NEG; COMPLEX_MUL_RNEG; GSYM complex_sub] THEN
  DISCH_THEN(LABEL_TAC "nm") THEN DISCH_THEN(LABEL_TAC "np") THEN
  MP_TAC(ISPECL [`m:num`; `K:real`; `f:complex->complex`; `b:real`]
    RVM_COUNT_SIDES) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN X_GEN_TAC `u:real` THEN STRIP_TAC THEN
    CONJ_TAC THENL
     [USE_THEN "np" MATCH_MP_TAC; USE_THEN "nm" MATCH_MP_TAC] THEN
    ASM_REAL_ARITH_TAC;
    DISCH_THEN(LABEL_TAC "count")] THEN
  MP_TAC(ISPECL [`f:complex->complex`; `&9 / &20`; `&1 / &2 - d`; `&2`;
                 `b:real`] LWC_HORIZONTAL_SPLIT) THEN
  MP_TAC(ISPECL [`f:complex->complex`; `&9 / &20`; `&1 / &2 - d`; `&2`;
                 `--b:real`] LWC_HORIZONTAL_SPLIT) THEN
  REWRITE_TAC[CX_NEG; COMPLEX_MUL_RNEG; GSYM complex_sub] THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN
    REPEAT(CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC]) THEN
    X_GEN_TAC `u:real` THEN STRIP_TAC THEN USE_THEN "nm" MATCH_MP_TAC THEN
    ASM_REAL_ARITH_TAC;
    DISCH_THEN(fun th -> REMOVE_THEN "count" (LABEL_TAC "count" o
      REWRITE_RULE[th]))] THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN
    REPEAT(CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC]) THEN
    X_GEN_TAC `u:real` THEN STRIP_TAC THEN USE_THEN "np" MATCH_MP_TAC THEN
    ASM_REAL_ARITH_TAC;
    DISCH_THEN(fun th -> REMOVE_THEN "count" (LABEL_TAC "count" o
      REWRITE_RULE[th]))] THEN
  MP_TAC(SPEC `g:complex->complex` LH_LOG) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `h:complex->complex` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL [`f:complex->complex`; `g:complex->complex`;
                 `A:complex->complex`; `w:complex`; `h:complex->complex`]
    RVM_LEFT_SEGMENT) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(fun th ->
    MP_TAC(SPECL [`Cx(&9 / &20) + ii * Cx b`; `Cx(&9 / &20) - ii * Cx b`]
      th) THEN
    MP_TAC(SPECL [`Cx(&9 / &20) + ii * Cx b`; `Cx(&1 / &2 - d) + ii * Cx b`]
      th) THEN
    MP_TAC(SPECL [`Cx(&9 / &20) - ii * Cx b`; `Cx(&1 / &2 - d) - ii * Cx b`]
      th)) THEN
  REWRITE_TAC[RE_ADD; RE_SUB; RE_CX; RE_MUL_II; IM_CX; REAL_NEG_0;
              REAL_ADD_RID; REAL_SUB_RZERO] THEN
  REWRITE_TAC[COMPLEX_RING
    `Cx(&1) - (x - y) = (Cx(&1) - x) + y /\
     Cx(&1) - (x + y) = (Cx(&1) - x) - y`; GSYM CX_SUB;
    REAL_ARITH `&1 - (&1 / &2 - d) = &1 / &2 + d`] THEN
  CONV_TAC REAL_RAT_REDUCE_CONV THEN
  ASM_SIMP_TAC[REAL_ARITH
   `&0 < d /\ d <= &1 / &20
    ==> &0 < &1 / &2 - d /\ &1 / &2 - d < &1 / &2`] THEN
  REPEAT(DISCH_THEN(fun th -> REMOVE_THEN "count" (LABEL_TAC "count" o
    REWRITE_RULE[th]))) THEN
  MP_TAC(ISPECL [`g:complex->complex`; `h:complex->complex`]
    RVM_RIGHT_LOG_SEGMENT) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(fun th ->
    MP_TAC(SPECL [`Cx(&1 / &2 + d) + ii * Cx b`; `Cx(&2) + ii * Cx b`]
      th) THEN
    MP_TAC(SPECL [`Cx(&2) - ii * Cx b`; `Cx(&2) + ii * Cx b`] th) THEN
    MP_TAC(SPECL [`Cx(&1 / &2 + d) - ii * Cx b`; `Cx(&2) - ii * Cx b`]
      th)) THEN
  REWRITE_TAC[RE_ADD; RE_SUB; RE_CX; RE_MUL_II; IM_CX; REAL_NEG_0;
              REAL_ADD_RID; REAL_SUB_RZERO; real_gt] THEN
  CONV_TAC REAL_RAT_REDUCE_CONV THEN
  ASM_SIMP_TAC[REAL_ARITH `&0 < d ==> &1 / &2 < &1 / &2 + d`] THEN
  REPEAT(DISCH_THEN SUBST_ALL_TAC) THEN
  SUBGOAL_THEN
   `abs(Im(h(Cx(&1 / &2 + d) + ii * Cx b)) -
        Im(h(Cx(&1 / &2 + d) - ii * Cx b)))
    <= &2 * C2 * X + pi + &2`
  (LABEL_TAC "hd") THENL
   [MAP_EVERY (fun s -> REMOVE_THEN s MP_TAC) ["gup"; "glow"; "gr"] THEN
    MP_TAC(SPEC `h(Cx(&2) + ii * Cx b) - h(Cx(&1 / &2 + d) + ii * Cx b)`
      COMPLEX_NORM_GE_RE_IM) THEN
    MP_TAC(SPEC `h(Cx(&2) - ii * Cx b) - h(Cx(&1 / &2 + d) - ii * Cx b)`
      COMPLEX_NORM_GE_RE_IM) THEN
    REWRITE_TAC[IM_SUB] THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `abs((Im(A(Cx(&1 / &2 + d) + ii * Cx b)) -
         Im(A(Cx(&1 / &2 - d) - ii * Cx b)) -
         Im(A(Cx(&1 / &2 + d) - ii * Cx b)) +
         Im(A(Cx(&1 / &2 - d) + ii * Cx b))) -
        (&2 * b * log(Q * b / (&2 * pi)) - &2 * b))
    <= &4 * B`
  (LABEL_TAC "Ad") THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  MP_TAC(SPECL
   [`sum {z | f z = Cx(&0) /\ &0 < Re z /\ abs(Im z) < b}
         (\z. &(vk_order f z))`;
    `&2 * b * log(Q * b / (&2 * pi)) - &2 * b`; `b:real`;
    `log(Q * b / (&2 * pi))`;
    `(&2 * C1 + &2 * C2) * X + &2 * pi + &4 + &4 * B`; `&0`]
   RVM_COUNT_NORMALIZE) THEN
  ANTS_TAC THENL
   [CONJ_TAC THENL [ALL_TAC; REAL_ARITH_TAC] THEN
    USE_THEN "count" SUBST1_TAC THEN
    MAP_EVERY (fun s -> USE_THEN s MP_TAC)
     ["up"; "low"; "fr"; "hd"; "Ad"] THEN
    REWRITE_TAC[IM_ADD; IM_SUB] THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `C1 * X <= abs C1 * X /\ C2 * X <= abs C2 * X /\
    &0 <= (&2 * abs C1 + &2 * abs C2 + &2 * pi) * B /\
    &0 <= (&2 * pi + &4) * X`
  MP_TAC THENL
   [SUBGOAL_THEN `&0 <= B /\ &0 < pi` STRIP_ASSUME_TAC THENL
     [REWRITE_TAC[PI_POS] THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC REAL_LE_RMUL THEN ASM_REAL_ARITH_TAC;
      MATCH_MP_TAC REAL_LE_RMUL THEN ASM_REAL_ARITH_TAC;
      MATCH_MP_TAC REAL_LE_MUL THEN ASM_REAL_ARITH_TAC;
      MATCH_MP_TAC REAL_LE_MUL THEN ASM_REAL_ARITH_TAC];
    REAL_ARITH_TAC]);;

(* ------------------------------------------------------------------------- *)
(* Above every height there is a strip without zeros: for d > 0 there is a   *)
(* b with t < b <= t + d such that no zero z of f in Re s > 0 has            *)
(* t < |Im z| <= b. The zeros with |Im z| <= t + 1 are finitely many         *)
(* (RVM_ZEROS_FINITE of Extras/zero_counting.ml), so those of them other     *)
(* than 1/2 + i t keep a distance d1 > 0 from that point, and those other    *)
(* than 1/2 - i t a distance d2 > 0 from that one (FINITE_SET_AVOID); a      *)
(* zero has the real part 1/2, so that these distances are differences of    *)
(* imaginary parts. The height b = t + min(d, 1, min(d1, d2) / 2) serves.    *)
(* ------------------------------------------------------------------------- *)

let RVM_ZERO_FREE_ABOVE = prove
 (`!m K f t d.
        vk_admissible m K f /\
        (!s. f s = Cx(&0) /\ &0 < Re s ==> Re s = &1 / &2) /\
        &0 < d
        ==> ?b. t < b /\ b <= t + d /\
                !z. f z = Cx(&0) /\ &0 < Re z /\ t < abs(Im z)
                    ==> b < abs(Im z)`,
  REPEAT GEN_TAC THEN INTRO_TAC "adm zh d" THEN
  MP_TAC(ISPECL [`m:num`; `K:real`; `f:complex->complex`; `t + &1`]
    RVM_ZEROS_FINITE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL
   [`Cx(&1 / &2) + ii * Cx t`;
    `{z | f z = Cx(&0) /\ &0 < Re z /\ abs(Im z) <= t + &1}`]
   FINITE_SET_AVOID) THEN
  MP_TAC(ISPECL
   [`Cx(&1 / &2) - ii * Cx t`;
    `{z | f z = Cx(&0) /\ &0 < Re z /\ abs(Im z) <= t + &1}`]
   FINITE_SET_AVOID) THEN
  ASM_REWRITE_TAC[IN_ELIM_THM] THEN
  DISCH_THEN(X_CHOOSE_THEN `d2:real`
   (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "low"))) THEN
  DISCH_THEN(X_CHOOSE_THEN `d1:real`
   (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "up"))) THEN
  EXISTS_TAC `t + min d (min (&1) (min d1 d2 / &2))` THEN
  REPEAT(CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC]) THEN
  X_GEN_TAC `z:complex` THEN STRIP_TAC THEN
  MATCH_MP_TAC(REAL_ARITH `~(x <= b) ==> b < x`) THEN DISCH_TAC THEN
  SUBGOAL_THEN `Re z = &1 / &2` ASSUME_TAC THENL
   [USE_THEN "zh" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISJ_CASES_TAC(REAL_ARITH `&0 <= Im z \/ Im z < &0`) THENL
   [REMOVE_THEN "up" (MP_TAC o SPEC `z:complex`) THEN
    MP_TAC(SPEC `(Cx(&1 / &2) + ii * Cx t) - z` COMPLEX_NORM_LE_RE_IM);
    REMOVE_THEN "low" (MP_TAC o SPEC `z:complex`) THEN
    MP_TAC(SPEC `(Cx(&1 / &2) - ii * Cx t) - z` COMPLEX_NORM_LE_RE_IM)] THEN
  ASM_REWRITE_TAC[dist; RE_SUB; IM_SUB; RE_ADD; IM_ADD; RE_CX; IM_CX;
                  RE_MUL_II; IM_MUL_II] THEN
  MATCH_MP_TAC(TAUT
   `p /\ ~e /\ (n ==> ~d) ==> n ==> ~(p /\ ~e ==> d)`) THEN
  (REPEAT CONJ_TAC THENL
    [ASM_REAL_ARITH_TAC;
     DISCH_THEN(MP_TAC o AP_TERM `Im`) THEN
     REWRITE_TAC[IM_ADD; IM_SUB; IM_CX; IM_MUL_II; RE_CX] THEN
     ASM_REAL_ARITH_TAC;
     ASM_REAL_ARITH_TAC]));;

(* ------------------------------------------------------------------------- *)
(* The logarithms of the remainder, for K >= 1 and t >= 2: with              *)
(* l = (m + 1) log(K t) and L = (m + 1) log(K (t + 3)) + 2 one has           *)
(* log t <= l, 0 <= log K + (m + 1) log t <= l, l + 2 <= L <= 3 l + 2 (as    *)
(* t + 3 <= t^3: RVM_ABSORB of Extras/zero_counting.ml) and                  *)
(* 1/2 <= log(l + 2) <= log L.                                               *)
(* ------------------------------------------------------------------------- *)

let RVM_LITTLEWOOD_LOGS = prove
 (`!m K t.
        &1 <= K /\ &2 <= t
        ==> &0 <= log t /\ log t <= (&m + &1) * log(K * t) /\
            &0 <= log K + (&m + &1) * log t /\
            log K + (&m + &1) * log t <= (&m + &1) * log(K * t) /\
            (&m + &1) * log(K * t) + &2
            <= (&m + &1) * log(K * (t + &3)) + &2 /\
            (&m + &1) * log(K * (t + &3)) + &2
            <= &3 * (&m + &1) * log(K * t) + &2 /\
            &1 / &2 <= log((&m + &1) * log(K * t) + &2) /\
            log((&m + &1) * log(K * t) + &2)
            <= log((&m + &1) * log(K * (t + &3)) + &2)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `log(K * t) = log K + log t /\
    log(K * (t + &3)) = log K + log(t + &3)`
  (CONJUNCTS_THEN SUBST1_TAC) THENL
   [CONJ_TAC THEN MATCH_MP_TAC LOG_MUL THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN
   `&0 <= log K /\ &1 / &2 <= log t /\ log t <= log(t + &3) /\
    log(t + &3) <= &3 * log t`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC LOG_POS THEN ASM_REWRITE_TAC[];
      TRANS_TAC REAL_LE_TRANS `log(&2)` THEN REWRITE_TAC[LOG_2_BOUNDS] THEN
      MATCH_MP_TAC LOG_MONO_LE_IMP THEN ASM_REAL_ARITH_TAC;
      MATCH_MP_TAC LOG_MONO_LE_IMP THEN ASM_REAL_ARITH_TAC;
      MP_TAC(SPECL [`&1`; `&0`; `0`; `&1`; `t:real`; `t + &3`]
        RVM_ABSORB) THEN
      REWRITE_TAC[LOG_1] THEN ASM_REAL_ARITH_TAC];
    ALL_TAC] THEN
  MP_TAC(SPECL [`&m`; `log K`] REAL_LE_MUL) THEN
  MP_TAC(SPECL [`&m`; `log t`] REAL_LE_MUL) THEN
  MP_TAC(SPECL [`&m`; `log(t + &3) - log t`] REAL_LE_MUL) THEN
  MP_TAC(SPECL [`&m`; `&3 * log t - log(t + &3)`] REAL_LE_MUL) THEN
  REWRITE_TAC[REAL_POS] THEN
  REPEAT(ANTS_TAC THENL [ASM_REAL_ARITH_TAC; DISCH_TAC]) THEN
  MATCH_MP_TAC(TAUT
   `(a /\ b /\ c /\ d /\ e /\ p) /\
    (a /\ b /\ c /\ d /\ e /\ p ==> f /\ g)
    ==> a /\ b /\ c /\ d /\ e /\ p /\ f /\ g`) THEN
  CONJ_TAC THENL [ASM_REAL_ARITH_TAC; STRIP_TAC] THEN CONJ_TAC THENL
   [TRANS_TAC REAL_LE_TRANS `log(&2)` THEN REWRITE_TAC[LOG_2_BOUNDS] THEN
    MATCH_MP_TAC LOG_MONO_LE_IMP THEN ASM_REAL_ARITH_TAC;
    MATCH_MP_TAC LOG_MONO_LE_IMP THEN ASM_REAL_ARITH_TAC]);;

(* ------------------------------------------------------------------------- *)
(* The zeros of a function with a functional equation, counted with the      *)
(* remainder O((l + log Q) / log(l + 2) + B + 1), l = (m + 1) log(K T).      *)
(*                                                                           *)
(* Let L = (m + 1) log(K (T + 3)) + 2 and d = 2 / log L, and let             *)
(* Y = (l + log Q) / log(l + 2). If d > 1/20, then log(l + 2) <= log L < 40, *)
(* so that l + log Q <= 40 Y, and RVM_COUNT_GENERAL of                       *)
(* Extras/zero_counting.ml gives the formula with the remainder              *)
(* O(l + log Q + B + 1). If d <= 1/20, take the height b of                  *)
(* RVM_ZERO_FREE_ABOVE with T < b <= T + d: the zeros with |Im z| < b are    *)
(* those with |Im z| <= T, f has no zero at 1/2 + i b and 1/2 - i b, and     *)
(* L >= (m + 1) log(K (b + 2)) + 2. By RVM_COUNT_LITTLEWOOD_HEIGHT their     *)
(* number is the main term at b up to O(L / log L + B + 1), where            *)
(* L / log L <= (3 l + 2) / log(l + 2) <= 3 Y + 4. The main term moves by at *)
(* most (b - T) (log Q + 6 log T) <= 12 Y between T and b                    *)
(* (RVM_MAIN_TERM_SHORT_STEP).                                               *)
(* ------------------------------------------------------------------------- *)

let RVM_COUNT_LITTLEWOOD_GENERAL = prove
 (`?C. !m K f g e a e' a' A w Q B.
        vk_admissible m K f /\ vk_admissible m K g /\
        (!s. f s = Cx(&0) /\ &0 < Re s ==> Re s = &1 / &2) /\
        (!s. g s = Cx(&0) /\ &0 < Re s ==> Re s = &1 / &2) /\
        (!n. 1 <= n ==> norm(a n) <= mangoldt n) /\ abs e <= &1 /\
        (!s. &1 < Re s
             ==> Cx e / (s - Cx(&1)) - complex_derivative g s / g s =
                 dseries a s) /\
        A holomorphic_on {s | Re s > &0} /\ ~(w = Cx(&0)) /\
        (!s. &0 < Re s /\ Re s < &1
             ==> cexp(A s) * f s =
                 w * cexp(A(Cx(&1) - s)) * g(Cx(&1) - s)) /\
        &1 <= Q /\
        (!x t. &9 / &20 <= x /\ x <= &11 / &20 /\ &2 <= abs t
               ==> abs(Im(A(Cx x + ii * Cx t)) -
                       (t / &2 * log(Q * abs t / (&2 * pi)) - t / &2))
                   <= B) /\
        (!n. 1 <= n ==> norm(a' n) <= mangoldt n) /\ abs e' <= &1 /\
        (!s. &1 < Re s
             ==> Cx e' / (s - Cx(&1)) - complex_derivative f s / f s =
                 dseries a' s)
        ==> !T. &2 <= T
                ==> abs(sum {z | f z = Cx(&0) /\ &0 < Re z /\
                                 abs(Im z) <= T}
                            (\z. &(vk_order f z)) -
                        (T / pi * log(Q * T / (&2 * pi)) - T / pi))
                    <= C * (((&m + &1) * log(K * T) + log Q) /
                            log((&m + &1) * log(K * T) + &2) + B + &1)`,
  X_CHOOSE_THEN `C1:real` (LABEL_TAC "G") RVM_COUNT_GENERAL THEN
  X_CHOOSE_THEN `C2:real` (LABEL_TAC "H") RVM_COUNT_LITTLEWOOD_HEIGHT THEN
  EXISTS_TAC `&40 * abs C1 + &5 * abs C2 + &12` THEN
  REPEAT GEN_TAC THEN
  INTRO_TAC "af ag zf zg an e ds A w fe Q im an2 e2 ds2" THEN
  X_GEN_TAC `t:real` THEN DISCH_TAC THEN
  USE_THEN "af" (STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [vk_admissible]) THEN
  SUBGOAL_THEN `&0 <= B /\ &0 <= log Q` STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[LOG_POS] THEN
    USE_THEN "im" (MP_TAC o SPECL [`&9 / &20`; `&2`]) THEN
    CONV_TAC REAL_RAT_REDUCE_CONV THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(SPECL [`m:num`; `K:real`; `t:real`] RVM_LITTLEWOOD_LOGS) THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC `l = (&m + &1) * log(K * t)` THEN
  ABBREV_TAC `L = (&m + &1) * log(K * (t + &3)) + &2` THEN STRIP_TAC THEN
  ABBREV_TAC `y = log(l + &2)` THEN
  ABBREV_TAC `Y = (l + log Q) / y` THEN
  SUBGOAL_THEN `&0 < y /\ &0 < log L /\ &0 <= Y /\ &0 <= l` STRIP_ASSUME_TAC
  THENL
   [REPEAT(CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC]) THEN
    CONJ_TAC THENL [ALL_TAC; ASM_REAL_ARITH_TAC] THEN
    EXPAND_TAC "Y" THEN MATCH_MP_TAC REAL_LE_DIV THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  ASM_CASES_TAC `&2 / log L <= &1 / &20` THENL
   [ALL_TAC;
    SUBGOAL_THEN `l + log Q <= &40 * Y` ASSUME_TAC THENL
     [EXPAND_TAC "Y" THEN
      REWRITE_TAC[REAL_ARITH `&40 * x / y = (&40 * x) / y`] THEN
      ASM_SIMP_TAC[REAL_LE_RDIV_EQ] THEN
      GEN_REWRITE_TAC RAND_CONV [REAL_MUL_SYM] THEN
      MATCH_MP_TAC REAL_LE_LMUL THEN
      CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
      UNDISCH_TAC `~(&2 / log L <= &1 / &20)` THEN
      ASM_SIMP_TAC[REAL_LE_LDIV_EQ] THEN ASM_REAL_ARITH_TAC;
      ALL_TAC] THEN
    REMOVE_THEN "G" (MP_TAC o SPECL
     [`m:num`; `K:real`; `f:complex->complex`; `g:complex->complex`;
      `e:real`; `a:num->complex`; `e':real`; `a':num->complex`;
      `A:complex->complex`; `w:complex`; `Q:real`; `B:real`]) THEN
    ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
     [REPEAT STRIP_TAC THEN USE_THEN "im" MATCH_MP_TAC THEN
      ASM_REAL_ARITH_TAC;
      DISCH_THEN(MP_TAC o SPEC `t:real`)] THEN
    ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN
     `C1 * (log K + (&m + &1) * log t + log Q + B + &1)
      <= abs C1 * (&40 * (Y + B + &1)) /\
      &0 <= (&5 * abs C2 + &12) * (Y + B + &1)`
    MP_TAC THENL
     [CONJ_TAC THENL
       [TRANS_TAC REAL_LE_TRANS
         `abs C1 * (log K + (&m + &1) * log t + log Q + B + &1)` THEN
        CONJ_TAC THENL
         [MATCH_MP_TAC REAL_LE_RMUL; MATCH_MP_TAC REAL_LE_LMUL] THEN
        ASM_REAL_ARITH_TAC;
        MATCH_MP_TAC REAL_LE_MUL THEN ASM_REAL_ARITH_TAC];
      REAL_ARITH_TAC]] THEN
  MP_TAC(ISPECL [`m:num`; `K:real`; `f:complex->complex`; `t:real`;
                 `&2 / log L`] RVM_ZERO_FREE_ABOVE) THEN
  ASM_SIMP_TAC[REAL_LT_DIV; REAL_ARITH `&0 < &2`] THEN
  DISCH_THEN(X_CHOOSE_THEN `b:real` (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "free")))) THEN
  SUBGOAL_THEN
   `{z | f z = Cx(&0) /\ &0 < Re z /\ abs(Im z) <= t} =
    {z | f z = Cx(&0) /\ &0 < Re z /\ abs(Im z) < b}`
  SUBST1_TAC THENL
   [REWRITE_TAC[EXTENSION; IN_ELIM_THM] THEN X_GEN_TAC `z:complex` THEN
    REMOVE_THEN "free" (MP_TAC o SPEC `z:complex`) THEN
    ASM_CASES_TAC `(f:complex->complex) z = Cx(&0)` THEN
    ASM_REWRITE_TAC[] THEN ASM_CASES_TAC `&0 < Re z` THEN
    ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  REMOVE_THEN "H" (MP_TAC o SPECL
   [`m:num`; `K:real`; `f:complex->complex`; `g:complex->complex`;
    `e:real`; `a:num->complex`; `e':real`; `a':num->complex`;
    `A:complex->complex`; `w:complex`; `Q:real`; `B:real`; `b:real`;
    `L:real`]) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [ASM_REAL_ARITH_TAC;
      EXPAND_TAC "L" THEN REWRITE_TAC[REAL_LE_RADD] THEN
      MATCH_MP_TAC REAL_LE_LMUL THEN
      CONJ_TAC THENL [REAL_ARITH_TAC; ALL_TAC] THEN
      MATCH_MP_TAC LOG_MONO_LE_IMP THEN CONJ_TAC THENL
       [MATCH_MP_TAC REAL_LT_MUL THEN ASM_REAL_ARITH_TAC;
        MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REAL_ARITH_TAC];
      DISCH_TAC THEN
      REMOVE_THEN "free" (MP_TAC o SPEC `Cx(&1 / &2) + ii * Cx b`) THEN
      ASM_REWRITE_TAC[RE_ADD; IM_ADD; RE_CX; IM_CX; RE_MUL_II; IM_MUL_II] THEN
      ASM_REAL_ARITH_TAC;
      DISCH_TAC THEN
      REMOVE_THEN "free" (MP_TAC o SPEC `Cx(&1 / &2) - ii * Cx b`) THEN
      ASM_REWRITE_TAC[RE_SUB; IM_SUB; RE_CX; IM_CX; RE_MUL_II; IM_MUL_II] THEN
      ASM_REAL_ARITH_TAC];
    ALL_TAC] THEN
  MP_TAC(SPECL [`Q:real`; `t:real`; `b:real`] RVM_MAIN_TERM_SHORT_STEP) THEN
  ANTS_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN
   `C2 * (L / log L + B + &1) <= abs C2 * (&5 * (Y + B + &1)) /\
    (b - t) * (log Q + &6 * log t) <= &12 * Y /\
    &0 <= abs C1 * (Y + B + &1)`
  MP_TAC THENL [ALL_TAC; ASM_REAL_ARITH_TAC] THEN
  SUBGOAL_THEN `inv(log L) <= inv y` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_LE_INV2 THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [TRANS_TAC REAL_LE_TRANS `abs C2 * (L / log L + B + &1)` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC REAL_LE_RMUL THEN CONJ_TAC THENL
       [REAL_ARITH_TAC; ALL_TAC] THEN
      MP_TAC(SPECL [`L:real`; `log L`] REAL_LE_DIV) THEN ASM_REAL_ARITH_TAC;
      MATCH_MP_TAC REAL_LE_LMUL THEN REWRITE_TAC[REAL_ABS_POS] THEN
      SUBGOAL_THEN `L / log L <= &3 * Y + &4` MP_TAC THENL
       [ALL_TAC; ASM_REAL_ARITH_TAC] THEN
      TRANS_TAC REAL_LE_TRANS `(&3 * l + &2) / y` THEN CONJ_TAC THENL
       [REWRITE_TAC[real_div] THEN MATCH_MP_TAC REAL_LE_MUL2 THEN
        ASM_SIMP_TAC[REAL_LE_INV_EQ; REAL_LT_IMP_LE] THEN
        ASM_REAL_ARITH_TAC;
        ASM_SIMP_TAC[REAL_LE_LDIV_EQ] THEN EXPAND_TAC "Y" THEN
        SUBGOAL_THEN
         `(&3 * (l + log Q) / y + &4) * y = &3 * (l + log Q) + &4 * y`
        SUBST1_TAC THENL
         [UNDISCH_TAC `&0 < y` THEN CONV_TAC REAL_FIELD;
          ASM_REAL_ARITH_TAC]]];
    TRANS_TAC REAL_LE_TRANS `(&2 / y) * (&6 * (l + log Q))` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC REAL_LE_MUL2 THEN ASM_REAL_ARITH_TAC;
      EXPAND_TAC "Y" THEN REWRITE_TAC[real_div] THEN REAL_ARITH_TAC];
    MATCH_MP_TAC REAL_LE_MUL THEN ASM_REAL_ARITH_TAC]);;

(* ------------------------------------------------------------------------- *)
(* The count for the zeros of Z in the half-plane Re s > 0 with              *)
(* 0 < Im z <= T, for T >= 3. By RVM_ZETA_HYPOTHESES and RVM_GAMMA_LOG_IM of *)
(* Extras/zero_counting.ml the theorem applies with f = g = Z, m = 2,        *)
(* K = 12, w = 1, Q = 1 and A = rvm_gamma_log: the zeros with |Im z| <= T    *)
(* are (T / pi) log(T / 2 pi) - T / pi + O(V + 1),                           *)
(* V = 3 log(12 T) / log(3 log(12 T) + 2). By RVM_COUNT_SYMMETRIC this is    *)
(* twice the count of the zeros with 0 < Im z <= T, up to the order of Z     *)
(* at 1/2. For T >= 3 one has log T > 1 and log log T > 0 (LWC_ZETA_HEIGHT   *)
(* of Extras/littlewood_critical_line.ml), so log log T < log T, and         *)
(* 3 log(12 T) <= 15 log T (VK_LOG_12 of Extras/von_koch_zeta.ml) with       *)
(* log(3 log(12 T) + 2) >= log log T: both V and 1 are at most               *)
(* 15 log T / log log T.                                                     *)
(* ------------------------------------------------------------------------- *)

let RVM_COUNT_LITTLEWOOD_ZETA = prove
 (`?C. !T. &3 <= T
           ==> abs(sum {z | rh_zeta_continuation z = Cx(&0) /\ &0 < Re z /\
                            &0 < Im z /\ Im z <= T}
                       (\z. &(rh_primes_zeta_order z)) -
                   (T / (&2 * pi) * log(T / (&2 * pi)) - T / (&2 * pi)))
               <= C * log T / log(log T)`,
  X_CHOOSE_THEN `C1:real` (LABEL_TAC "G") RVM_COUNT_LITTLEWOOD_GENERAL THEN
  X_CHOOSE_THEN `C2:real` (LABEL_TAC "A") RVM_GAMMA_LOG_IM THEN
  EXISTS_TAC
   `abs C1 * (&16 + abs C2) + &(rh_primes_zeta_order(Cx(&1 / &2)))` THEN
  X_GEN_TAC `t:real` THEN DISCH_TAC THEN
  REMOVE_THEN "G" (MP_TAC o ISPECL
   [`2`; `&12`; `rh_zeta_continuation`; `rh_zeta_continuation`; `&1`;
    `\n. Cx(mangoldt n)`; `&1`; `\n. Cx(mangoldt n)`; `rvm_gamma_log`;
    `Cx(&1)`; `&1`; `C2:real`]) THEN
  REWRITE_TAC[RVM_ZETA_HYPOTHESES; REAL_ABS_NUM; REAL_LE_REFL; CX_INJ;
              REAL_OF_NUM_EQ; ARITH_EQ; COMPLEX_MUL_LID; REAL_MUL_LID;
              LOG_1; REAL_ADD_RID; GSYM VK_XI_ORDER] THEN
  ANTS_TAC THENL
   [REPEAT STRIP_TAC THEN REMOVE_THEN "A" MATCH_MP_TAC THEN
    ASM_REAL_ARITH_TAC;
    DISCH_THEN(MP_TAC o SPEC `t:real`)] THEN
  ANTS_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  MP_TAC(ISPEC `\y:real. y <= t` RVM_COUNT_SYMMETRIC) THEN REWRITE_TAC[] THEN
  ANTS_TAC THENL
   [MATCH_MP_TAC RVM_ZEROS_FINITE THEN MAP_EVERY EXISTS_TAC [`2`; `&12`] THEN
    REWRITE_TAC[RVM_ZETA_HYPOTHESES];
    ALL_TAC] THEN
  SUBGOAL_THEN `t / (&2 * pi) = t / pi / &2` SUBST1_TAC THENL
   [REWRITE_TAC[real_div; REAL_INV_MUL] THEN REAL_ARITH_TAC; ALL_TAC] THEN
  MP_TAC(SPEC `t:real` LWC_ZETA_HEIGHT) THEN
  ASM_SIMP_TAC[REAL_ARITH `&3 <= t ==> abs t = t`] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (ASSUME_TAC o CONJUNCT1)) THEN
  SUBGOAL_THEN `log(log t) < log t` ASSUME_TAC THENL
   [MATCH_MP_TAC LOG_LT_X THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  ABBREV_TAC `W = log t / log(log t)` THEN
  ABBREV_TAC
   `V = ((&2 + &1) * log(&12 * t)) /
        log((&2 + &1) * log(&12 * t) + &2)` THEN
  SUBGOAL_THEN `&1 <= W /\ &0 <= V /\ V <= &15 * W` STRIP_ASSUME_TAC THENL
   [MP_TAC(SPEC `t:real` VK_LOG_12) THEN
    ANTS_TAC THENL [ASM_REAL_ARITH_TAC; STRIP_TAC] THEN
    SUBGOAL_THEN
     `log(log t) <= log((&2 + &1) * log(&12 * t) + &2)`
    ASSUME_TAC THENL
     [MATCH_MP_TAC LOG_MONO_LE_IMP THEN
      MP_TAC(SPECL [`t:real`; `&12 * t`] LOG_MONO_LE_IMP) THEN
      ASM_REAL_ARITH_TAC;
      ALL_TAC] THEN
    MAP_EVERY EXPAND_TAC ["W"; "V"] THEN REPEAT CONJ_TAC THENL
     [ASM_SIMP_TAC[REAL_LE_RDIV_EQ] THEN ASM_REAL_ARITH_TAC;
      MATCH_MP_TAC REAL_LE_DIV THEN ASM_REAL_ARITH_TAC;
      REWRITE_TAC[REAL_ARITH `&15 * z / w = (&15 * z) * inv w`] THEN
      REWRITE_TAC[real_div] THEN
      MATCH_MP_TAC REAL_LE_MUL2 THEN REPEAT CONJ_TAC THENL
       [ASM_REAL_ARITH_TAC;
        ASM_REAL_ARITH_TAC;
        REWRITE_TAC[REAL_LE_INV_EQ] THEN ASM_REAL_ARITH_TAC;
        MATCH_MP_TAC REAL_LE_INV2 THEN ASM_REWRITE_TAC[]]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `C1 * (V + C2 + &1) <= abs C1 * ((&16 + abs C2) * W) /\
    &(rh_primes_zeta_order(Cx(&1 / &2)))
    <= &(rh_primes_zeta_order(Cx(&1 / &2))) * W`
  MP_TAC THENL [ALL_TAC; REAL_ARITH_TAC] THEN CONJ_TAC THENL
   [TRANS_TAC REAL_LE_TRANS `abs C1 * abs(V + C2 + &1)` THEN CONJ_TAC THENL
     [REWRITE_TAC[GSYM REAL_ABS_MUL] THEN REAL_ARITH_TAC;
      MATCH_MP_TAC REAL_LE_LMUL THEN REWRITE_TAC[REAL_ABS_POS] THEN
      MP_TAC(SPECL [`abs C2`; `W - &1`] REAL_LE_MUL) THEN
      ASM_REAL_ARITH_TAC];
    MP_TAC(SPECL [`&(rh_primes_zeta_order(Cx(&1 / &2)))`; `W - &1`]
      REAL_LE_MUL) THEN
    REWRITE_TAC[REAL_POS] THEN ASM_REAL_ARITH_TAC]);;

(* ------------------------------------------------------------------------- *)
(* The Riemann-von Mangoldt formula with the remainder                       *)
(* O(log T / log log T), for the zeros of zeta in the critical strip with    *)
(* 0 < Im z <= T: RVM_COUNT_LITTLEWOOD_ZETA with the sum written as in       *)
(* RVM_ZETA_STRIP_SUM of Extras/zero_counting.ml.                            *)
(* ------------------------------------------------------------------------- *)

let RIEMANN_VON_MANGOLDT_LITTLEWOOD = prove
 (`?C. !T. &3 <= T
           ==> abs(sum {z | riemann_zeta z = Cx(&0) /\ &0 < Re z /\
                            Re z < &1 /\ &0 < Im z /\ Im z <= T}
                       (\z. &(minimal k. ~(higher_complex_derivative k
                                             riemann_zeta z = Cx(&0)))) -
                   (T / (&2 * pi) * log(T / (&2 * pi)) - T / (&2 * pi)))
               <= C * log T / log(log T)`,
  REWRITE_TAC[RVM_ZETA_STRIP_SUM; RVM_COUNT_LITTLEWOOD_ZETA]);;

(* ------------------------------------------------------------------------- *)
(* The same for the zeros 1/2 + i t on the critical line, 0 < t <= T: the    *)
(* sum is that of the first theorem (RVM_ZETA_LINE_SUM).                     *)
(* ------------------------------------------------------------------------- *)

let RIEMANN_VON_MANGOLDT_LITTLEWOOD_LINE = prove
 (`?C. !T. &3 <= T
           ==> abs(sum {t | &0 < t /\ t <= T /\
                            riemann_zeta(Cx(&1 / &2) + ii * Cx t) = Cx(&0)}
                       (\t. &(minimal k. ~(higher_complex_derivative k
                                             riemann_zeta
                                             (Cx(&1 / &2) + ii * Cx t) =
                                           Cx(&0)))) -
                   (T / (&2 * pi) * log(T / (&2 * pi)) - T / (&2 * pi)))
               <= C * log T / log(log T)`,
  REWRITE_TAC[RVM_ZETA_LINE_SUM; RIEMANN_VON_MANGOLDT_LITTLEWOOD]);;

prioritize_real();;
prioritize_num();;
