(* ========================================================================= *)
(* The Riemann-von Mangoldt formula: the number N(T) of the zeros of the     *)
(* Riemann zeta function in the critical strip with 0 < Im z <= T, counted   *)
(* with their orders, is (T / 2 pi) log(T / 2 pi) - T / 2 pi + O(log T);     *)
(* and the same for the zeros 1/2 + i t on the critical line.                *)
(*                                                                           *)
(*   RIEMANN_VON_MANGOLDT                                                    *)
(*     |- ?C. !T. &2 <= T                                                    *)
(*                ==> abs(sum {z | riemann_zeta z = Cx(&0) /\ &0 < Re z /\   *)
(*                                 Re z < &1 /\ &0 < Im z /\ Im z <= T}      *)
(*                            (\z. &(minimal k.                              *)
(*                                     ~(higher_complex_derivative k         *)
(*                                         riemann_zeta z = Cx(&0)))) -      *)
(*                        (T / (&2 * pi) * log(T / (&2 * pi)) -              *)
(*                         T / (&2 * pi)))                                   *)
(*                    <= C * log T                                           *)
(*   RIEMANN_VON_MANGOLDT_LINE                                               *)
(*     |- ?C. !T. &2 <= T                                                    *)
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
(*                    <= C * log T                                           *)
(*                                                                           *)
(* In the usual notation: for T >= 2,                                        *)
(*   N(T) = (T / 2 pi) log(T / 2 pi) - T / 2 pi + O(log T),                  *)
(* where N(T) is the number of the zeros rho of zeta with 0 < Re rho < 1     *)
(* and 0 < Im rho <= T, a zero of order m counted m times. B. Riemann        *)
(* stated the formula in 1859, and H. von Mangoldt proved it ("Zur           *)
(* Verteilung der Nullstellen der Riemannschen Funktion xi(t)",              *)
(* Mathematische Annalen 60 (1905)); see H. Davenport, Multiplicative        *)
(* number theory, chapter 15, and E. C. Titchmarsh, The theory of the        *)
(* Riemann zeta-function, chapter IX. In the statements:                     *)
(*                                                                           *)
(* - riemann_zeta is the zeta function of HOL Light (Multivariate/zeta.ml),  *)
(*   a function on the whole plane; Cx embeds the real numbers in the        *)
(*   complex numbers, ii is the imaginary unit, and the constant C is        *)
(*   absolute.                                                               *)
(* - The order of a zero is written out. minimal k. P k is the least         *)
(*   natural number k with P k, and higher_complex_derivative k f z is the   *)
(*   k-th derivative of f at z: the summand at z is the least k such that    *)
(*   the k-th derivative of zeta at z is not 0, as a real number. At every   *)
(*   point z other than 1 there is such a k; it is the order of              *)
(*   Z(s) = (s - 1) zeta(s) at z (RVM_ORDER_DERIVATIVE), and at a zero it is *)
(*   positive. No constant is defined for the statements; the constant       *)
(*   rvm_gamma_log below serves the proofs only.                             *)
(* - The set of the first theorem is finite (RVM_ZERO_STRIP,                 *)
(*   RVM_ZEROS_FINITE), and t |-> 1/2 + i t maps the set of the second       *)
(*   theorem one-to-one onto it; so the sums are sums over the zeros.        *)
(* - The second theorem counts the ordinates t in (0,T] of the zeros         *)
(*   1/2 + i t of zeta on the critical line, each with the order of its      *)
(*   zero. By the Riemann hypothesis these are all the zeros of the first    *)
(*   theorem, and the two sums are equal.                                    *)
(* - The books have two more terms,                                          *)
(*     N(T) = (T / 2 pi) log(T / 2 pi) - T / 2 pi + 7/8 + S(T) + O(1/T)      *)
(*   with S(T) = O(log T); the statements here have the remainder O(log T)   *)
(*   and say nothing more of S(T).                                           *)
(*                                                                           *)
(* The statements have no hypothesis, and the classical proofs need none.    *)
(* The proof here uses the Riemann hypothesis, which is a theorem of this    *)
(* repository (RH_MAIN_RIEMANN_HYPOTHESIS, RH/riemann_hypothesis.ml), in     *)
(* the form VK_XI_ZERO_HALF of Extras/von_koch_zeta.ml: a zero of            *)
(* Z(s) = (s - 1) zeta(s) in the half-plane Re s > 0 has the real part 1/2.  *)
(* It enters                                                                 *)
(* - in the count of the zeros by a contour integral (RVM_COUNT_INTEGRAL):   *)
(*   the residue theorem VK_LD_RESIDUES of Extras/von_koch_contour.ml is     *)
(*   stated for functions whose zeros lie on the line, and the left side of  *)
(*   the contour is on the line Re s = 9/20, to the left of all the zeros;   *)
(* - in the left side (RVM_LEFT_SIDE): Z has a logarithm in the half-plane   *)
(*   Re s > 1/2 (LH_LOG of Extras/lindelof_hypothesis.ml), and no zero on    *)
(*   the segments from 11/20 + i T and from 11/20 - i T to the line          *)
(*   Re s = 2 (RVM_RIGHT_LOG_IM);                                            *)
(* - in the passage from the contour to N(T): a real zero of Z in Re s > 0   *)
(*   can only be the point 1/2 (RVM_COUNT_SYMMETRIC); if 1/2 + i b is no     *)
(*   zero of Z, then no point of the half-plane with the imaginary part b    *)
(*   is one (RVM_COUNT_GOOD_HEIGHT, RVM_COUNT_ZETA); and the zeros of zeta   *)
(*   in the strip are the zeros of Z in the half-plane (RVM_ZERO_STRIP);     *)
(* - in the second theorem, which is the first with the zeros written as     *)
(*   1/2 + i t.                                                              *)
(*                                                                           *)
(* The route. Z(s) = (s - 1) zeta(s) is the entire function                  *)
(* rh_zeta_continuation of RH/rh_rational.ml, Z'/Z is rh_primes_zeta_xi_ld   *)
(* and the order of Z at a point is rh_primes_zeta_order                     *)
(* (RH/rh_primes_zeta.ml); off the point 1 the zeros of Z are the zeros of   *)
(* zeta (RH_PRIMES_ZETA_XI_ZERO). The path rh_rectangle_path a b c d of      *)
(* RH/rh_rectangle.ml is the boundary of the rectangle [a,b] x [c,d], run    *)
(* through counterclockwise from its lower left corner, and linepath(p,q)    *)
(* is the segment from p to q.                                               *)
(*                                                                           *)
(* The count is by the argument principle. Let b >= 2 be a height such       *)
(* that Z has no zero with the imaginary part b in the half-plane            *)
(* Re s > 0. The integral of Z'/Z over the boundary of the rectangle         *)
(* [9/20,2] x [-b,b] is 2 pi i N2, where N2 is the number of the zeros of    *)
(* Z in Re s > 0 with |Im s| < b, each counted with its order. Its           *)
(* imaginary part is the change of the argument of Z around the rectangle,   *)
(* the sum of four parts:                                                    *)
(*     the lower and the upper side    O(log b)                              *)
(*     the right side                  at most pi + 2 in absolute value      *)
(*     the left side                   2 b log(b / 2 pi) - 2 b + O(log b)    *)
(* The zeros of Z come in conjugate pairs, so that N2 is twice the number    *)
(* of the zeros with 0 < Im s < b, up to the order of Z at 1/2: this is the  *)
(* formula at the height b. For an arbitrary T >= 2 there is such a b in     *)
(* [T,T + 1], and the zeros between the heights T and b are O(log T).        *)
(*                                                                           *)
(* The first section of the file has the count as an integral, the right     *)
(* side and the horizontal sides.                                            *)
(* - The count (RVM_COUNT_INTEGRAL). The residue theorem for a logarithmic   *)
(*   derivative on this rectangle is VK_LD_RESIDUES: for an admissible       *)
(*   function f whose zeros in Re s > 0 lie on the line Re s = 1/2, a        *)
(*   number e and a kernel k it gives the integral of                        *)
(*   (e/(s - 1) - f'/f(s)) k(s). With f = Z, e = 1 and k = 1 the integral    *)
(*   is 2 pi i (1 - N2); with the constant function 1 for f, which has no    *)
(*   zero, it is 2 pi i. The difference is the integral of Z'/Z. The         *)
(*   condition on the height is that Z has no zero on the segment from       *)
(*   9/20 + i b to 2 + i b; then it has none on the segment from 9/20 - i b  *)
(*   to 2 - i b either (VK_HEIGHT_SYM).                                      *)
(* - The right side (RVM_SIDE_PRIMITIVE, RVM_SIDE_RIGHT_BOUND). In the       *)
(*   half-plane Re s > 1, Z'/Z(s) is 1/(s - 1) minus the Dirichlet series    *)
(*   of the von Mangoldt function Lambda (VK_XI_LD_DSERIES). Let G be the    *)
(*   Dirichlet series of Lambda(n) / log n. Then clog(s - 1) + G(s), with    *)
(*   the principal logarithm clog, is a primitive of Z'/Z there. At a point  *)
(*   s = 2 + i t the imaginary part of clog(s - 1) is less than pi/2 in      *)
(*   absolute value, as Re(s - 1) = 1 > 0, and |G(s)| <= 1, as the           *)
(*   coefficients of G are at most 1 and the first is 0. So the imaginary    *)
(*   part of the integral of Z'/Z from 2 + i c to 2 + i d is at most         *)
(*   pi + 2 in absolute value, for all real c and d.                         *)
(* - One zero (RVM_ARG_POLE). The integral of 1/(s - w) over a segment that  *)
(*   does not pass through w is 2 pi i times the winding number of the       *)
(*   segment about w, whose real part is less than 1/2 in absolute value     *)
(*   (WINDING_NUMBER_LT_HALF_LINEPATH): the segment is seen from w under an  *)
(*   angle of less than pi. So the imaginary part of the integral is less    *)
(*   than pi in absolute value.                                              *)
(* - A segment near the line Re s = 2 (RVM_ARG_SEGMENT). Let the segment     *)
(*   from p to q lie in the disc of radius 33/20 about 2 + i t0 and contain  *)
(*   no zero of Z. The local formula VK_XI_LOCAL of                          *)
(*   Extras/von_koch_zeta.ml gives a list rho_1, ..., rho_n of the zeros of  *)
(*   Z near 2 + i t0, with n <= L = C log(|t0| + 2), such that on the        *)
(*   segment                                                                 *)
(*       |Z'/Z(s) - sum of the 1/(s - rho_i)| <= L.                          *)
(*   No rho_i is on the segment. So the integral of Z'/Z over the segment    *)
(*   is the sum of the integrals of the 1/(s - rho_i), each with an          *)
(*   imaginary part of less than pi in absolute value, and of an integral    *)
(*   that is at most L |q - p| <= (33/10) L in absolute value:               *)
(*       |Im(integral of Z'/Z)| <= n pi + (33/10) L <= (pi + 33/10) L.       *)
(* - A horizontal segment (RVM_HORIZONTAL_ARG). For 9/20 <= a <= b <= 2      *)
(*   the segment from a + i T to b + i T lies within 31/20 of 2 + i T; if    *)
(*   it has no zero of Z, the imaginary part of the integral of Z'/Z over    *)
(*   it is O(log(|T| + 2)). The lower side of the rectangle is such a        *)
(*   segment, and the upper side is one run through backwards.               *)
(* The last is the estimate that the books state as S(T) = O(log T), for     *)
(* the change of the argument of zeta along the segment from 2 + i T to      *)
(* 1/2 + i T (Davenport, chapter 15; Titchmarsh, chapter IX; R. J.           *)
(* Backlund, "Ueber die Nullstellen der Riemannschen Zetafunktion", Acta     *)
(* Mathematica 41 (1918)). It is proved here by the partial fractions of     *)
(* the logarithmic derivative near the height T, in which each zero changes  *)
(* the argument by less than pi. Of the lemmas of this section only the      *)
(* count uses the Riemann hypothesis.                                        *)
(*                                                                           *)
(* The second section has the left side, by the functional equation and      *)
(* Stirling's formula, the passage to N(T), and the theorems.                *)
(* - The functional equation (RVM_XI_FACTOR, RVM_XI_REFLECT). HOL Light has  *)
(*   Riemann's function xi with xi(1 - s) = xi(s) (RIEMANN_XI_REFLECT of     *)
(*   Multivariate/zeta_functional_equation.ml). In the half-plane Re s > 0   *)
(*   it is G(s) Z(s) with the factor G(s) = (s/2) pi^(-s/2) Gamma(s/2)       *)
(*   (RIEMANN_XI_RE_POS), so that G(s) Z(s) = G(1 - s) Z(1 - s) in the       *)
(*   strip 0 < Re s < 1.                                                     *)
(* - A logarithm of the factor (rvm_gamma_log, RVM_GAMMA_LOG_EXP,            *)
(*   RVM_GAMMA_LOG_HOLOMORPHIC). The function                                *)
(*       A(s) = clog(s/2) - (s/2) log pi + lgamma(s/2),                      *)
(*   with HOL Light's logarithm lgamma of the gamma function                 *)
(*   (Multivariate/gamma.ml), is holomorphic in the half-plane Re s > 0,     *)
(*   and exp(A) = G there.                                                   *)
(* - Its imaginary part (RVM_GAMMA_LOG_IM). Stirling's formula gives         *)
(*   Im lgamma(x + i y) = y log |y| - y + O(1) for 0 <= x <= 1 and           *)
(*   |y| >= 1: this is GARG_IM_LGAMMA of Extras/gamma_argument.ml. So        *)
(*   Im A(x + i t) = (t/2) log(|t| / 2 pi) - t/2 + O(1) for 0 < x <= 2 and   *)
(*   |t| >= 2.                                                               *)
(* - The left side (RVM_PRIMITIVE_SEGMENT, RVM_LEFT_LOG, RVM_RIGHT_LOG_IM,   *)
(*   RVM_LEFT_SIDE). Let h be a logarithm of Z in the half-plane             *)
(*   Re s > 1/2. Then F(s) = h(1 - s) + A(1 - s) - A(s) is holomorphic in    *)
(*   the strip 0 < Re s < 1/2, and exp(F) = Z there by the functional        *)
(*   equation; so F' = Z'/Z (LH_LOG_DERIV), and the integral of Z'/Z from    *)
(*   9/20 + i T down to 9/20 - i T is                                        *)
(*       F(9/20 - i T) - F(9/20 + i T)                                       *)
(*         = h(11/20 + i T) - h(11/20 - i T)                                 *)
(*           + A(11/20 + i T) - A(11/20 - i T)                               *)
(*           + A(9/20 + i T) - A(9/20 - i T).                                *)
(*   The first difference is the integral of Z'/Z = h' over the three        *)
(*   segments from 11/20 - i T by way of 2 - i T and 2 + i T to              *)
(*   11/20 + i T, with an imaginary part O(log T) by the first section;      *)
(*   each of the other two has the imaginary part                            *)
(*   T log(T / 2 pi) - T + O(1). This holds for every T >= 2: no height      *)
(*   has to be avoided.                                                      *)
(* - The count at a good height (RVM_COUNT_SYMMETRIC, RVM_COUNT_NORMALIZE,   *)
(*   RVM_COUNT_GOOD_HEIGHT). If b >= 2 and 1/2 + i b is no zero of Z, the    *)
(*   four sides (VK_RECTANGLE_SIDES of Extras/von_koch_contour.ml) give      *)
(*   2 pi N2 = 2 b log(b / 2 pi) - 2 b + O(log b). Conjugation maps the      *)
(*   zeros with -b < Im s < 0 onto those with 0 < Im s < b and keeps the     *)
(*   orders (RH_PRIMES_ZETA_XI_CNJ, RH_PRIMES_ZETA_ORDER_CNJ), and the real  *)
(*   zeros contribute at most the order of Z at 1/2.                         *)
(* - Every T (RVM_MAIN_TERM_STEP, RVM_ZEROS_FINITE, RVM_COUNT_ZETA). There   *)
(*   is a b in [T,T + 1] such that Z has no zero at the height b             *)
(*   (VK_XI_LD_GOOD_HEIGHT of Extras/von_koch_zeta.ml). The zeros with       *)
(*   T < Im s < b lie in the window |Im s - (T + 1/2)| <= 1/2, where the     *)
(*   sum of the orders is O(log T) (VK_ZEROS_WINDOW), and the main term      *)
(*   moves by at most 6 log T between T and b, by the mean value theorem.    *)
(* - The order (RVM_ORDER_FACTOR, RVM_ORDER_DERIVATIVE).                     *)
(*   rh_primes_zeta_order z is the limit of (w - z) Z'(w) / Z(w) at z. At    *)
(*   a point z other than 1 let k be the least number such that the k-th     *)
(*   derivative of zeta at z is not 0. If k = 0, z is no zero of Z, and the  *)
(*   limit is 0. Otherwise zeta(w) = (w - z)^k g(w) near z with a            *)
(*   holomorphic g without zero there (HOLOMORPHIC_FACTOR_ORDER_OF_ZERO),    *)
(*   so Z(w) = (w - z)^k (w - 1) g(w), and the limit is k.                   *)
(* - The theorems (RVM_ZERO_STRIP, RIEMANN_VON_MANGOLDT,                     *)
(*   RIEMANN_VON_MANGOLDT_LINE): the sum over the zeros of zeta in the       *)
(*   strip is the sum over the zeros of Z, with the orders written by        *)
(*   derivatives; and the zeros of the strip are the points 1/2 + i t.       *)
(*                                                                           *)
(* Lemmas:                                                                   *)
(*   RVM_COUNT_INTEGRAL     the integral of Z'/Z over the boundary of the    *)
(*                          rectangle is 2 pi i times the number of zeros    *)
(*   RVM_SIDE_CONTINUOUS    Z'/Z is continuous on a segment without a zero   *)
(*                          of Z, and can be integrated over it              *)
(*   RVM_SIDE_PRIMITIVE     a primitive of Z'/Z in the half-plane Re s > 1   *)
(*   RVM_SIDE_RIGHT_BOUND   between two points of the line Re s = 2 the      *)
(*                          integral has an imaginary part <= pi + 2         *)
(*   RVM_ARG_POLE           the integral of 1/(s - w) over a segment         *)
(*   RVM_ARG_SEGMENT        a segment in the disc of the local formula       *)
(*   RVM_HORIZONTAL_ARG     a horizontal segment between Re s = 9/20 and 2   *)
(*   RVM_XI_FACTOR          xi(s) = G(s) Z(s) in the half-plane Re s > 0     *)
(*   RVM_XI_REFLECT         G(s) Z(s) = G(1 - s) Z(1 - s) for 0 < Re s < 1   *)
(*   rvm_gamma_log          the logarithm A of the factor G (a definition)   *)
(*   RVM_GAMMA_LOG_EXP      exp(A) = G in the half-plane Re s > 0            *)
(*   RVM_GAMMA_LOG_HOLOMORPHIC   A is holomorphic there                      *)
(*   RVM_GAMMA_LOG_IM       the imaginary part of A on vertical lines        *)
(*   RVM_PRIMITIVE_SEGMENT  the integral over a segment in a convex set on   *)
(*                          which the integrand has a primitive              *)
(*   RVM_LEFT_LOG           the logarithm F of Z in the strip 0 < Re s < 1/2 *)
(*   RVM_RIGHT_LOG_IM       Im(h(11/20 + i t) - h(11/20 - i t)) is           *)
(*                          O(log(|t| + 2))                                  *)
(*   RVM_ABSORB             a log u + b is O(log t) for 1 <= u <= t + 3      *)
(*   RVM_LEFT_SIDE          the left side of the rectangle                   *)
(*   RVM_ORDER_FACTOR       the limit of (w - p) f'(w) / f(w) for            *)
(*                          f(w) = (w - p)^n g(w)                            *)
(*   RVM_ORDER_DERIVATIVE   the order as the least derivative that is not 0  *)
(*   RVM_MAIN_TERM_STEP     the main term between T and T + 1                *)
(*   RVM_COUNT_SYMMETRIC    the zeros with |Im s| < b and with 0 < Im s < b  *)
(*   RVM_COUNT_NORMALIZE    from 2 pi N2 to the count of the theorem         *)
(*   RVM_COUNT_GOOD_HEIGHT  the formula at a height without a zero           *)
(*   RVM_ZEROS_FINITE       the zeros up to a height are finitely many       *)
(*   RVM_COUNT_ZETA         the formula for every T, for the zeros of Z      *)
(*   RVM_ZERO_STRIP         the zeros of zeta in the strip and those of Z    *)
(*                                                                           *)
(* Needs: RH/riemann_hypothesis.ml (RH_MAIN_RIEMANN_HYPOTHESIS),             *)
(* RH/rh_rational.ml (rh_zeta_continuation, rh_riemann_hypothesis),          *)
(* RH/rh_primes_zeta.ml (rh_primes_zeta_xi_ld, rh_primes_zeta_order,         *)
(* RH_PRIMES_ZETA_ORDER, RH_PRIMES_ZETA_ORDER_CNJ, RH_PRIMES_ZETA_XI_CNJ,    *)
(* RH_PRIMES_ZETA_XI_HOLOMORPHIC, RH_PRIMES_ZETA_XI_ZERO,                    *)
(* RH_PRIMES_ZETA_XI_LD_DIFFERENTIABLE), RH/rh_rectangle.ml                  *)
(* (rh_rectangle_path), Sieve/zeta_window.ml of this repository              *)
(* (LOG_DERIVATIVE_SIMPLE_POLE_LEMMA_1), Extras/von_koch_zeta.ml             *)
(* (vk_admissible, VK_XI_ADMISSIBLE, VK_XI_ZERO_HALF, VK_XI_ORDER,           *)
(* VK_XI_LOCAL, VK_XI_LD_GOOD_HEIGHT, VK_ZEROS_WINDOW),                      *)
(* Extras/von_koch_contour.ml (VK_LD_RESIDUES, VK_XI_LD_DSERIES,             *)
(* VK_MANGOLDT_BOUND, VK_RECTANGLE_SIDES, VK_HEIGHT_SYM, VK_ZEROS_FINITE,    *)
(* VK_SUM_UNION_LE), Extras/lindelof_hypothesis.ml (LH_LOG, LH_LOG_DERIV)    *)
(* and Extras/gamma_argument.ml (GARG_IM_LGAMMA). Of HOL Light:              *)
(* Multivariate/zeta_functional_equation.ml (riemann_xi, RIEMANN_XI_RE_POS,  *)
(* RIEMANN_XI_REFLECT), Multivariate/gamma.ml (lgamma, CGAMMA_LGAMMA,        *)
(* COMPLEX_DIFFERENTIABLE_AT_LGAMMA), Multivariate/zeta.ml                   *)
(* (HOLOMORPHIC_ON_RIEMANN_ZETA, RIEMANN_ZETA_NONZERO_RE_GT_1),              *)
(* Sieve/dseries.ml (HAS_COMPLEX_DERIVATIVE_DSERIES, DSERIES_EQ,             *)
(* DSERIES_NEG, DSERIES_NEAR_ONE, MANGOLDT_DIV_LOG_BOUNDS), Sieve/perron.ml  *)
(* (SEGMENT_COMPONENTS), Examples/mangoldt.ml (MANGOLDT_1, LOG_2_BOUNDS)     *)
(* and Multivariate/cauchy.ml with the files below it: the path integrals    *)
(* with PATH_INTEGRAL_PRIMITIVE, HAS_PATH_INTEGRAL_BOUND_LINEPATH,           *)
(* PATH_INTEGRAL_VSUM and HAS_PATH_INTEGRAL_REVERSE_LINEPATH, the winding    *)
(* numbers with WINDING_NUMBER_VALID_PATH and                                *)
(* WINDING_NUMBER_LT_HALF_LINEPATH, the zeros of holomorphic functions with  *)
(* HOLOMORPHIC_FACTOR_ORDER_OF_ZERO and HOLOMORPHIC_FUN_EQ_0_ON_CONNECTED,   *)
(* the complex logarithm with RE_CLOG_POS_LT_IMP and CLOG_WORKS              *)
(* (transcendentals.ml), and the mean value theorem REAL_MVT_VERY_SIMPLE     *)
(* with REAL_DIFF_TAC (realanalysis.ml).                                     *)
(* Priority: complex.                                                        *)
(* ========================================================================= *)

type_invention_error := false;;
needs "RH/riemann_hypothesis.ml";;
type_invention_error := false;;
needs "RH/rh_rational.ml";;
type_invention_error := false;;
needs "RH/rh_primes_zeta.ml";;
type_invention_error := false;;
needs "RH/rh_rectangle.ml";;
type_invention_error := false;;
needs "Sieve/zeta_window.ml";;
type_invention_error := false;;
needs "Extras/von_koch_zeta.ml";;
type_invention_error := false;;
needs "Extras/von_koch_contour.ml";;
type_invention_error := false;;
needs "Extras/lindelof_hypothesis.ml";;
type_invention_error := false;;
needs "Examples/mangoldt.ml";;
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
type_invention_error := false;;
needs "Extras/gamma_argument.ml";;
prioritize_num();;
prioritize_complex();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* The zeros of Z below a height as a contour integral. Let Th > 0 be such   *)
(* that Z has no zero on the segment from 9/20 + i Th to 2 + i Th. Then it   *)
(* has none on the segment from 9/20 - i Th to 2 - i Th either: Z has a      *)
(* zero at u - i Th exactly if it has one at u + i Th (VK_HEIGHT_SYM of      *)
(* Extras/von_koch_contour.ml). The residue theorem for a logarithmic        *)
(* derivative, VK_LD_RESIDUES of the same file, is applied twice with e = 1  *)
(* and the kernel 1. For Z, whose zeros in Re s > 0 lie on the line          *)
(* Re s = 1/2 by the Riemann hypothesis (VK_XI_ZERO_HALF), it says           *)
(* that the integral of 1/(s - 1) - Z'/Z over the boundary of the rectangle  *)
(* [9/20,2] x [-Th,Th] is 2 pi i (1 - N), where N is the sum of the orders   *)
(* of the zeros of Z with Re s > 0 and |Im s| < Th. For the constant         *)
(* function 1, which is admissible and has no zero, it says that the         *)
(* integral of 1/(s - 1) is 2 pi i. The difference of the two: the integral  *)
(* of Z'/Z is 2 pi i N.                                                      *)
(* ------------------------------------------------------------------------- *)

let RVM_COUNT_INTEGRAL = prove
 (`!Th. &0 < Th /\
        (!u. &9 / &20 <= u /\ u <= &2
             ==> ~(rh_zeta_continuation(Cx u + ii * Cx Th) = Cx(&0)))
        ==> (rh_primes_zeta_xi_ld has_path_integral
             Cx(&2) * Cx pi * ii *
             Cx(sum {z | rh_zeta_continuation z = Cx(&0) /\ &0 < Re z /\
                         abs(Im z) < Th}
                    (\z. &(rh_primes_zeta_order z))))
            (rh_rectangle_path (&9 / &20) (&2) (--Th) Th)`,
  GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`2`; `&12`; `rh_zeta_continuation`; `&1`;
                 `\s:complex. Cx(&1)`; `Th:real`] VK_LD_RESIDUES) THEN
  ASM_REWRITE_TAC[VK_XI_ADMISSIBLE; VK_XI_ZERO_HALF; VK_HEIGHT_SYM;
                  HOLOMORPHIC_ON_CONST] THEN
  DISCH_TAC THEN
  MP_TAC(ISPECL [`0`; `&1`; `\s:complex. Cx(&1)`; `&1`;
                 `\s:complex. Cx(&1)`; `Th:real`] VK_LD_RESIDUES) THEN
  ASM_REWRITE_TAC[vk_admissible; HOLOMORPHIC_ON_CONST; COMPLEX_NORM_CX;
                  real_pow; CX_INJ; REAL_OF_NUM_EQ; ARITH_EQ; REAL_LE_REFL;
                  COMPLEX_DERIVATIVE_CONST; EMPTY_GSPEC; VSUM_CLAUSES;
                  COMPLEX_VEC_0] THEN
  CONV_TAC REAL_RAT_REDUCE_CONV THEN REWRITE_TAC[] THEN
  DISCH_THEN(fun th2 -> FIRST_X_ASSUM(fun th1 ->
    MP_TAC(MATCH_MP HAS_PATH_INTEGRAL_SUB (CONJ th2 th1)))) THEN
  MATCH_MP_TAC EQ_IMP THEN AP_THM_TAC THEN BINOP_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM; rh_primes_zeta_xi_ld] THEN GEN_TAC THEN
    REWRITE_TAC[complex_div; COMPLEX_MUL_LZERO] THEN
    CONV_TAC COMPLEX_RING;
    REWRITE_TAC[COMPLEX_MUL_RID; GSYM VK_XI_ORDER; VSUM_CX] THEN
    CONV_TAC COMPLEX_RING]);;

(* ------------------------------------------------------------------------- *)
(* Z'/Z is differentiable at every point that is no zero of Z                *)
(* (RH_PRIMES_ZETA_XI_LD_DIFFERENTIABLE of RH/rh_primes_zeta.ml). So it is   *)
(* continuous on a segment that contains no zero of Z, and can be            *)
(* integrated over it.                                                       *)
(* ------------------------------------------------------------------------- *)

let RVM_SIDE_CONTINUOUS = prove
 (`!p q. (!s. s IN segment[p,q] ==> ~(rh_zeta_continuation s = Cx(&0)))
         ==> rh_primes_zeta_xi_ld continuous_on segment[p,q] /\
             rh_primes_zeta_xi_ld path_integrable_on linepath(p,q)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  MATCH_MP_TAC(TAUT `a /\ (a ==> b) ==> a /\ b`) THEN
  REWRITE_TAC[PATH_INTEGRABLE_CONTINUOUS_LINEPATH] THEN
  MATCH_MP_TAC CONTINUOUS_AT_IMP_CONTINUOUS_ON THEN
  ASM_SIMP_TAC[COMPLEX_DIFFERENTIABLE_IMP_CONTINUOUS_AT;
               RH_PRIMES_ZETA_XI_LD_DIFFERENTIABLE]);;

(* ------------------------------------------------------------------------- *)
(* The right side: a primitive of Z'/Z in the half-plane Re s > 1. There     *)
(*   Z'/Z(s) = 1/(s - 1) - D(s),                                             *)
(* where D is the Dirichlet series of the von Mangoldt function Lambda       *)
(* (VK_XI_LD_DSERIES of Extras/von_koch_contour.ml). Let G be the Dirichlet  *)
(* series with the coefficients Lambda(n) / log n, which lie between 0 and 1 *)
(* (MANGOLDT_DIV_LOG_BOUNDS of Sieve/dseries.ml). Its derivative is the      *)
(* Dirichlet series with the coefficients -log n (Lambda(n) / log n)         *)
(* (HAS_COMPLEX_DERIVATIVE_DSERIES), and these are -Lambda(n): for n = 1     *)
(* both are 0, and log n > 0 for n >= 2. So G' = -D (DSERIES_EQ,             *)
(* DSERIES_NEG), and as the principal logarithm clog(s - 1) has the          *)
(* derivative 1/(s - 1) where Re s > 1, the function clog(s - 1) + G(s) has  *)
(* the derivative Z'/Z(s).                                                   *)
(* ------------------------------------------------------------------------- *)

let RVM_SIDE_PRIMITIVE = prove
 (`!s. &1 < Re s
       ==> ((\s. clog(s - Cx(&1)) +
                 dseries (\n. Cx(mangoldt n / log(&n))) s)
            has_complex_derivative rh_primes_zeta_xi_ld s) (at s)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`\n. Cx(mangoldt n / log(&n))`; `&1`; `0`; `s:complex`]
    HAS_COMPLEX_DERIVATIVE_DSERIES) THEN
  ASM_REWRITE_TAC[real_pow; REAL_MUL_RID; COMPLEX_NORM_CX] THEN
  ANTS_TAC THENL
   [GEN_TAC THEN DISCH_THEN(MP_TAC o MATCH_MP MANGOLDT_DIV_LOG_BOUNDS) THEN
    REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `dseries (\n. --(Cx(log(&n)) * Cx(mangoldt n / log(&n)))) s =
    rh_primes_zeta_xi_ld s - inv(s - Cx(&1))`
  SUBST1_TAC THENL
   [TRANS_TAC EQ_TRANS `dseries (\n. --(Cx(mangoldt n))) s` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC DSERIES_EQ THEN X_GEN_TAC `n:num` THEN DISCH_TAC THEN
      REWRITE_TAC[GSYM CX_MUL; GSYM CX_NEG; CX_INJ; REAL_EQ_NEG2] THEN
      ASM_CASES_TAC `n = 1` THENL
       [ASM_REWRITE_TAC[MANGOLDT_1; LOG_1] THEN REAL_ARITH_TAC;
        MATCH_MP_TAC REAL_DIV_LMUL THEN
        MATCH_MP_TAC(REAL_ARITH `&0 < x ==> ~(x = &0)`) THEN
        MATCH_MP_TAC LOG_POS_LT THEN REWRITE_TAC[REAL_OF_NUM_LT] THEN
        ASM_ARITH_TAC];
      MP_TAC(ISPECL [`\n. Cx(mangoldt n)`; `&1`; `1`; `s:complex`]
        DSERIES_NEG) THEN
      ASM_REWRITE_TAC[VK_MANGOLDT_BOUND] THEN DISCH_THEN SUBST1_TAC THEN
      ASM_SIMP_TAC[GSYM VK_XI_LD_DSERIES; rh_primes_zeta_xi_ld] THEN
      REWRITE_TAC[complex_div; COMPLEX_MUL_LID] THEN CONV_TAC COMPLEX_RING];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `((\s. clog(s - Cx(&1))) has_complex_derivative inv(s - Cx(&1))) (at s)`
  MP_TAC THENL
   [COMPLEX_DIFF_TAC THEN REWRITE_TAC[RE_SUB; RE_CX] THEN
    CONJ_TAC THENL [ASM_REAL_ARITH_TAC; CONV_TAC COMPLEX_RING];
    ALL_TAC] THEN
  REWRITE_TAC[IMP_IMP] THEN
  DISCH_THEN(MP_TAC o MATCH_MP HAS_COMPLEX_DERIVATIVE_ADD) THEN
  REWRITE_TAC[] THEN MATCH_MP_TAC EQ_IMP THEN AP_THM_TAC THEN AP_TERM_TAC THEN
  CONV_TAC COMPLEX_RING);;

(* ------------------------------------------------------------------------- *)
(* The right side: the integral of Z'/Z from 2 + i c to 2 + i d. The segment *)
(* lies in the half-plane Re s > 1, so the integral is the difference of the *)
(* values of the primitive clog(s - 1) + G(s) of RVM_SIDE_PRIMITIVE at its   *)
(* two ends (PATH_INTEGRAL_PRIMITIVE). At s = 2 + i t the real part of       *)
(* s - 1 is 1, so that the imaginary part of clog(s - 1) is less than pi/2   *)
(* in absolute value (RE_CLOG_POS_LT_IMP); and |G(s)| <= 1, because the      *)
(* coefficients of G are at most 1 in absolute value, the first is 0 and     *)
(* Re s = 2 (DSERIES_NEAR_ONE of Sieve/dseries.ml). So the imaginary part of *)
(* the primitive is less than pi/2 + 1 in absolute value at both ends, and   *)
(* that of the integral is less than pi + 2.                                 *)
(*                                                                           *)
(* The case c = -T, d = T is the right side of the rectangle                 *)
(* [9/20,2] x [-T,T], from the bottom to the top.                            *)
(* ------------------------------------------------------------------------- *)

let RVM_SIDE_RIGHT_BOUND = prove
 (`!c d. abs(Im(path_integral
                 (linepath(Cx(&2) + ii * Cx c,Cx(&2) + ii * Cx d))
                 rh_primes_zeta_xi_ld)) <= pi + &2`,
  REPEAT GEN_TAC THEN
  MP_TAC(ISPECL
   [`\s. clog(s - Cx(&1)) + dseries (\n. Cx(mangoldt n / log(&n))) s`;
    `rh_primes_zeta_xi_ld`;
    `linepath(Cx(&2) + ii * Cx c,Cx(&2) + ii * Cx d)`;
    `{s | &1 < Re s}`] PATH_INTEGRAL_PRIMITIVE) THEN
  REWRITE_TAC[VALID_PATH_LINEPATH; PATH_IMAGE_LINEPATH; PATHSTART_LINEPATH;
              PATHFINISH_LINEPATH; IN_ELIM_THM; SUBSET] THEN
  ANTS_TAC THENL
   [CONJ_TAC THEN X_GEN_TAC `s:complex` THENL
     [DISCH_TAC THEN MATCH_MP_TAC HAS_COMPLEX_DERIVATIVE_AT_WITHIN THEN
      MATCH_MP_TAC RVM_SIDE_PRIMITIVE THEN ASM_REWRITE_TAC[];
      DISCH_THEN(MP_TAC o MATCH_MP SEGMENT_COMPONENTS) THEN
      REWRITE_TAC[RE_ADD; RE_CX; RE_MUL_II; IM_CX] THEN REAL_ARITH_TAC];
    DISCH_THEN(SUBST1_TAC o MATCH_MP PATH_INTEGRAL_UNIQUE)] THEN
  SUBGOAL_THEN
   `!t. abs(Im(clog((Cx(&2) + ii * Cx t) - Cx(&1)) +
               dseries (\n. Cx(mangoldt n / log(&n))) (Cx(&2) + ii * Cx t)))
        < pi / &2 + &1`
   (fun th -> MP_TAC(CONJ (SPEC `c:real` th) (SPEC `d:real` th)) THEN
              REWRITE_TAC[IM_SUB] THEN REAL_ARITH_TAC) THEN
  X_GEN_TAC `t:real` THEN REWRITE_TAC[IM_ADD] THEN
  MATCH_MP_TAC(REAL_ARITH
   `abs x < p /\ abs y <= &1 ==> abs(x + y) < p + &1`) THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC RE_CLOG_POS_LT_IMP THEN
    REWRITE_TAC[RE_SUB; RE_ADD; RE_CX; RE_MUL_II; IM_CX] THEN
    REAL_ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(ISPECL [`\n. Cx(mangoldt n / log(&n))`; `Cx(&2) + ii * Cx t`]
    DSERIES_NEAR_ONE) THEN
  REWRITE_TAC[RE_ADD; RE_CX; RE_MUL_II; IM_CX; MANGOLDT_1; COMPLEX_NORM_CX;
              real_div; REAL_MUL_LZERO; COMPLEX_SUB_RZERO] THEN
  CONV_TAC REAL_RAT_REDUCE_CONV THEN REWRITE_TAC[RPOW_0] THEN
  ANTS_TAC THENL
   [GEN_TAC THEN DISCH_THEN(MP_TAC o MATCH_MP MANGOLDT_DIV_LOG_BOUNDS) THEN
    REWRITE_TAC[real_div] THEN REAL_ARITH_TAC;
    MATCH_MP_TAC(REAL_ARITH `a <= n ==> n <= &1 ==> a <= &1`) THEN
    REWRITE_TAC[COMPLEX_NORM_GE_RE_IM]]);;

(* ------------------------------------------------------------------------- *)
(* The integral of 1/(s - w) over a segment that does not pass through w.    *)
(* It is 2 pi i times the winding number of the segment about w              *)
(* (WINDING_NUMBER_VALID_PATH), and the real part of that number is less     *)
(* than 1/2 in absolute value (WINDING_NUMBER_LT_HALF_LINEPATH): the         *)
(* segment is seen from w under an angle of less than pi. So the imaginary   *)
(* part of the integral, which is the change of the argument of s - w along  *)
(* the segment, is less than pi in absolute value.                           *)
(* ------------------------------------------------------------------------- *)

let RVM_ARG_POLE = prove
 (`!w p q. ~(w IN segment[p,q])
           ==> (\s. inv(s - w)) path_integrable_on linepath(p,q) /\
               abs(Im(path_integral (linepath(p,q)) (\s. inv(s - w)))) < pi`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`linepath(p:complex,q)`; `w:complex`]
    PATH_INTEGRABLE_INVERSEDIFF) THEN
  MP_TAC(ISPECL [`linepath(p:complex,q)`; `w:complex`]
    WINDING_NUMBER_VALID_PATH) THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP WINDING_NUMBER_LT_HALF_LINEPATH) THEN
  ASM_REWRITE_TAC[VALID_PATH_LINEPATH; PATH_IMAGE_LINEPATH; complex_div;
                  COMPLEX_MUL_LID] THEN
  SPEC_TAC(`path_integral (linepath(p,q)) (\s. inv(s - w))`,`i:complex`) THEN
  GEN_TAC THEN DISCH_TAC THEN
  DISCH_THEN(fun th ->
    SUBGOAL_THEN
     `i = Cx(&2) * Cx pi * ii * winding_number(linepath(p,q),w)`
    SUBST1_TAC THENL
     [MP_TAC th THEN MP_TAC CX_2PII_NZ THEN CONV_TAC COMPLEX_FIELD;
      ALL_TAC]) THEN
  DISCH_THEN(fun th -> REWRITE_TAC[th; IM_MUL_CX; IM_MUL_II]) THEN
  REWRITE_TAC[REAL_ABS_MUL; REAL_ABS_NUM; REAL_ABS_PI] THEN
  MATCH_MP_TAC(REAL_ARITH `&0 < p * (&1 / &2 - a) ==> &2 * p * a < p`) THEN
  MATCH_MP_TAC REAL_LT_MUL THEN REWRITE_TAC[PI_POS] THEN
  ASM_REAL_ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* The argument of Z along a segment near the line Re s = 2. Let the         *)
(* segment from p to q lie in the disc of radius 33/20 about 2 + i t0 and    *)
(* contain no zero of Z. The local formula VK_XI_LOCAL of                    *)
(* Extras/von_koch_zeta.ml gives a list rho_1, ..., rho_n of the zeros of Z  *)
(* in the disc of radius 7/4, with n <= L = C log(|t0| + 2), such that       *)
(*   |Z'/Z(s) - g(s)| <= L,   g(s) = the sum of the 1/(s - rho_i),           *)
(* at the points s of the segment. No rho_i is on the segment, as Z has no   *)
(* zero there. So g can be integrated over the segment, and its integral is  *)
(* the sum of the integrals of the 1/(s - rho_i) (PATH_INTEGRAL_VSUM), each  *)
(* with an imaginary part of less than pi in absolute value (RVM_ARG_POLE):  *)
(* the imaginary part of the integral of g is at most n pi <= L pi. The      *)
(* integral of Z'/Z - g is at most L |q - p| in absolute value               *)
(* (HAS_PATH_INTEGRAL_BOUND_LINEPATH), and |q - p| <= 33/10, as p and q are  *)
(* in the disc. Together:                                                    *)
(*   |Im(integral of Z'/Z)| <= (pi + 33/10) L.                               *)
(* The Riemann hypothesis is not used.                                       *)
(* ------------------------------------------------------------------------- *)

let RVM_ARG_SEGMENT = prove
 (`?C. !t0 p q.
        (!s. s IN segment[p,q]
             ==> norm(s - (Cx(&2) + ii * Cx t0)) <= &33 / &20 /\
                 ~(rh_zeta_continuation s = Cx(&0)))
        ==> abs(Im(path_integral (linepath(p,q)) rh_primes_zeta_xi_ld))
            <= C * log(abs t0 + &2)`,
  X_CHOOSE_TAC `C:real` VK_XI_LOCAL THEN
  EXISTS_TAC `(pi + &33 / &10) * C` THEN
  MAP_EVERY X_GEN_TAC [`t0:real`; `p:complex`; `q:complex`] THEN
  DISCH_THEN(LABEL_TAC "seg") THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `t0:real`) THEN
  INTRO_TAC "@n rho. r1 r2 r3 r4 r5" THEN
  REWRITE_TAC[GSYM REAL_MUL_ASSOC] THEN
  ABBREV_TAC `L = C * log(abs t0 + &2)` THEN
  ABBREV_TAC `g = \s. vsum(1..n) (\i. inv(s - (rho:num->complex) i))` THEN
  SUBGOAL_THEN
   `!i. 1 <= i /\ i <= n ==> ~((rho:num->complex) i IN segment[p,q])`
  ASSUME_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `rh_primes_zeta_xi_ld path_integrable_on linepath(p,q)`
  ASSUME_TAC THENL [ASM_SIMP_TAC[RVM_SIDE_CONTINUOUS]; ALL_TAC] THEN
  SUBGOAL_THEN
   `(g:complex->complex) path_integrable_on linepath(p,q) /\
    path_integral (linepath(p,q)) g =
    vsum(1..n) (\i. path_integral (linepath(p,q)) (\s. inv(s - rho i)))`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "g" THEN
    MP_TAC(ISPECL [`\i s. inv(s - (rho:num->complex) i)`;
                   `linepath(p:complex,q)`; `1..n`] PATH_INTEGRAL_VSUM) THEN
    MP_TAC(ISPECL [`\i s. inv(s - (rho:num->complex) i)`;
                   `linepath(p:complex,q)`; `1..n`] PATH_INTEGRABLE_VSUM) THEN
    ASM_SIMP_TAC[FINITE_NUMSEG; IN_NUMSEG; RVM_ARG_POLE];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`\s. rh_primes_zeta_xi_ld s - (g:complex->complex) s`;
    `path_integral (linepath(p,q)) rh_primes_zeta_xi_ld -
     path_integral (linepath(p,q)) g`;
    `p:complex`; `q:complex`; `L:real`] HAS_PATH_INTEGRAL_BOUND_LINEPATH) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC HAS_PATH_INTEGRAL_SUB THEN
      ASM_SIMP_TAC[HAS_PATH_INTEGRAL_INTEGRAL];
      MP_TAC(SPEC `n:num` REAL_POS) THEN ASM_REAL_ARITH_TAC;
      X_GEN_TAC `s:complex` THEN DISCH_TAC THEN EXPAND_TAC "g" THEN
      REWRITE_TAC[] THEN USE_THEN "r4" MATCH_MP_TAC THEN ASM_SIMP_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN `norm(q - p:complex) <= &33 / &10` ASSUME_TAC THENL
   [USE_THEN "seg" (fun th ->
      MP_TAC(SPEC `p:complex` th) THEN MP_TAC(SPEC `q:complex` th)) THEN
    REWRITE_TAC[ENDS_IN_SEGMENT] THEN CONV_TAC NORM_ARITH;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `abs(Im(path_integral (linepath(p,q)) g)) <= &n * pi`
  MP_TAC THENL
   [ASM_SIMP_TAC[IM_VSUM; FINITE_NUMSEG] THEN
    MP_TAC(ISPECL [`1..n`;
      `\i. Im(path_integral (linepath(p,q))
                            (\s. inv(s - (rho:num->complex) i)))`; `pi`]
      SUM_ABS_BOUND) THEN
    REWRITE_TAC[FINITE_NUMSEG; CARD_NUMSEG_1; IN_NUMSEG] THEN
    DISCH_THEN MATCH_MP_TAC THEN
    ASM_SIMP_TAC[RVM_ARG_POLE; REAL_LT_IMP_LE];
    ALL_TAC] THEN
  MP_TAC(SPECL [`L:real`; `norm(q - p:complex)`; `&33 / &10`]
    REAL_LE_LMUL) THEN
  MP_TAC(SPECL [`&n`; `L:real`; `pi`] REAL_LE_RMUL) THEN
  MP_TAC(SPEC `path_integral (linepath(p,q)) rh_primes_zeta_xi_ld -
               path_integral (linepath(p,q)) g` COMPLEX_NORM_GE_RE_IM) THEN
  MP_TAC PI_POS THEN MP_TAC(SPEC `n:num` REAL_POS) THEN
  REWRITE_TAC[IM_SUB] THEN ASM_REAL_ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* The argument of Z along a horizontal segment. For 9/20 <= a <= b <= 2 a   *)
(* point of the segment from a + i T to b + i T is u + i T with a <= u <= b, *)
(* at the distance 2 - u <= 31/20 from 2 + i T. So if Z has no zero on the   *)
(* segment, RVM_ARG_SEGMENT with t0 = T gives                                *)
(*   |Im(integral of Z'/Z from a + i T to b + i T)| <= C log(|T| + 2).       *)
(* The height T is any real number; the lower side of a rectangle is the     *)
(* case of a negative T.                                                     *)
(* ------------------------------------------------------------------------- *)

let RVM_HORIZONTAL_ARG = prove
 (`?C. !a b T.
        &9 / &20 <= a /\ a <= b /\ b <= &2 /\
        (!u. a <= u /\ u <= b
             ==> ~(rh_zeta_continuation(Cx u + ii * Cx T) = Cx(&0)))
        ==> abs(Im(path_integral
                    (linepath(Cx a + ii * Cx T,Cx b + ii * Cx T))
                    rh_primes_zeta_xi_ld)) <= C * log(abs T + &2)`,
  X_CHOOSE_TAC `C:real` RVM_ARG_SEGMENT THEN EXISTS_TAC `C:real` THEN
  MAP_EVERY X_GEN_TAC [`a:real`; `b:real`; `t:real`] THEN STRIP_TAC THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN X_GEN_TAC `s:complex` THEN
  DISCH_THEN(MP_TAC o MATCH_MP SEGMENT_COMPONENTS) THEN
  REWRITE_TAC[RE_ADD; IM_ADD; RE_CX; IM_CX; RE_MUL_II; IM_MUL_II] THEN
  DISCH_TAC THEN
  SUBGOAL_THEN `s = Cx(Re s) + ii * Cx t` SUBST1_TAC THENL
   [REWRITE_TAC[COMPLEX_EQ; RE_ADD; IM_ADD; RE_CX; IM_CX; RE_MUL_II;
                IM_MUL_II] THEN
    ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  CONJ_TAC THENL
   [REWRITE_TAC[COMPLEX_RING `(a + b) - (c + b):complex = a - c`;
                GSYM CX_SUB; COMPLEX_NORM_CX] THEN
    ASM_REAL_ARITH_TAC;
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REAL_ARITH_TAC]);;

(* ------------------------------------------------------------------------- *)
(* The second section. The functional equation in the form for Z: in the     *)
(* half-plane Re s > 0 Riemann's function xi is the factor                   *)
(* G(s) = (s/2) pi^(-s/2) Gamma(s/2) times Z(s) (RIEMANN_XI_RE_POS of        *)
(* Multivariate/zeta_functional_equation.ml), and xi(1 - s) = xi(s)          *)
(* (RIEMANN_XI_REFLECT), so that G(s) Z(s) = G(1 - s) Z(1 - s) in the strip  *)
(* 0 < Re s < 1.                                                             *)
(* ------------------------------------------------------------------------- *)

let RVM_XI_FACTOR = prove
 (`!s. &0 < Re s
       ==> riemann_xi s =
           s / Cx(&2) * Cx pi cpow (--(s / Cx(&2))) * cgamma(s / Cx(&2)) *
           rh_zeta_continuation s`,
  SIMP_TAC[RIEMANN_XI_RE_POS; rh_zeta_continuation]);;

let RVM_XI_REFLECT = prove
 (`!s. &0 < Re s /\ Re s < &1
       ==> s / Cx(&2) * Cx pi cpow (--(s / Cx(&2))) * cgamma(s / Cx(&2)) *
           rh_zeta_continuation s =
           (Cx(&1) - s) / Cx(&2) *
           Cx pi cpow (--((Cx(&1) - s) / Cx(&2))) *
           cgamma((Cx(&1) - s) / Cx(&2)) * rh_zeta_continuation(Cx(&1) - s)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPEC `s:complex` RIEMANN_XI_REFLECT) THEN
  MP_TAC(SPEC `s:complex` RVM_XI_FACTOR) THEN
  MP_TAC(SPEC `Cx(&1) - s` RVM_XI_FACTOR) THEN
  ASM_REWRITE_TAC[RE_SUB; RE_CX] THEN
  ANTS_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  REPEAT(DISCH_THEN SUBST1_TAC) THEN REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* A logarithm of the factor G in the half-plane Re s > 0:                   *)
(*     A(s) = clog(s/2) - (s/2) log pi + lgamma(s/2),                        *)
(* with the principal logarithm clog and HOL Light's logarithm lgamma of the *)
(* gamma function (Multivariate/gamma.ml). It is holomorphic there           *)
(* (COMPLEX_DIFFERENTIABLE_AT_CLOG, COMPLEX_DIFFERENTIABLE_AT_LGAMMA), and   *)
(* exp(A) = G (CGAMMA_LGAMMA).                                               *)
(* ------------------------------------------------------------------------- *)

let rvm_gamma_log = new_definition
 `rvm_gamma_log (s:complex) =
        clog(s / Cx(&2)) - s / Cx(&2) * Cx(log pi) + lgamma(s / Cx(&2))`;;

let RVM_GAMMA_LOG_EXP = prove
 (`!s. &0 < Re s
       ==> cexp(rvm_gamma_log s) =
           s / Cx(&2) * Cx pi cpow (--(s / Cx(&2))) * cgamma(s / Cx(&2))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `~(s / Cx(&2) = Cx(&0)) /\
                ~(?n. s / Cx(&2) + Cx(&n) = Cx(&0))`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[NOT_EXISTS_THM] THEN CONJ_TAC THEN REPEAT GEN_TAC THEN
    DISCH_THEN(MP_TAC o AP_TERM `Re`) THEN
    REWRITE_TAC[RE_ADD; RE_DIV_CX; RE_CX] THEN
    MP_TAC(SPEC `n:num` REAL_POS) THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  ASM_SIMP_TAC[rvm_gamma_log; CGAMMA_LGAMMA; cpow; CX_INJ; PI_NZ; CX_LOG;
               PI_POS; CEXP_ADD; CEXP_SUB; CEXP_CLOG; COMPLEX_MUL_LNEG;
               CEXP_NEG] THEN
  REWRITE_TAC[complex_div; COMPLEX_MUL_AC]);;

let RVM_GAMMA_LOG_HOLOMORPHIC = prove
 (`rvm_gamma_log holomorphic_on {s | Re s > &0}`,
  SIMP_TAC[HOLOMORPHIC_ON_OPEN; OPEN_HALFSPACE_RE_GT; IN_ELIM_THM; real_gt;
           GSYM complex_differentiable] THEN
  X_GEN_TAC `s:complex` THEN DISCH_TAC THEN
  GEN_REWRITE_TAC LAND_CONV [GSYM ETA_AX] THEN REWRITE_TAC[rvm_gamma_log] THEN
  MATCH_MP_TAC COMPLEX_DIFFERENTIABLE_ADD THEN CONJ_TAC THENL
   [MATCH_MP_TAC COMPLEX_DIFFERENTIABLE_SUB THEN CONJ_TAC THENL
     [ALL_TAC;
      REWRITE_TAC[complex_div] THEN
      SIMP_TAC[COMPLEX_DIFFERENTIABLE_MUL_AT; COMPLEX_DIFFERENTIABLE_ID;
               COMPLEX_DIFFERENTIABLE_CONST]];
    ALL_TAC] THEN
  GEN_REWRITE_TAC LAND_CONV [GSYM o_DEF] THEN
  MATCH_MP_TAC COMPLEX_DIFFERENTIABLE_COMPOSE_AT THEN
  (CONJ_TAC THENL
    [REWRITE_TAC[complex_div] THEN
     SIMP_TAC[COMPLEX_DIFFERENTIABLE_MUL_AT; COMPLEX_DIFFERENTIABLE_ID;
              COMPLEX_DIFFERENTIABLE_CONST];
     ALL_TAC]) THENL
   [MATCH_MP_TAC COMPLEX_DIFFERENTIABLE_AT_CLOG;
    MATCH_MP_TAC COMPLEX_DIFFERENTIABLE_AT_LGAMMA] THEN
  REWRITE_TAC[RE_DIV_CX] THEN ASM_REAL_ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* The imaginary part of A at x + i t: for 0 < x <= 2 and |t| >= 2 it is     *)
(* (t/2) log(|t| / (2 pi)) - t/2 + O(1). The term clog(s/2) contributes at   *)
(* most pi in absolute value, the term -(s/2) log pi exactly                 *)
(* -(t/2) log pi, and lgamma(x/2 + i t/2) is (t/2) log |t/2| - t/2 + O(1)    *)
(* (GARG_IM_LGAMMA).                                                         *)
(* ------------------------------------------------------------------------- *)

let RVM_GAMMA_LOG_IM = prove
 (`?C. !x T. &0 < x /\ x <= &2 /\ &2 <= abs T
             ==> abs(Im(rvm_gamma_log(Cx x + ii * Cx T)) -
                     (T / &2 * log(abs T / (&2 * pi)) - T / &2)) <= C`,
  X_CHOOSE_TAC `C:real` GARG_IM_LGAMMA THEN EXISTS_TAC `C + pi` THEN
  MAP_EVERY X_GEN_TAC [`x:real`; `t:real`] THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`x / &2`; `t / &2`]) THEN
  ANTS_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN
   `(Cx x + ii * Cx t) / Cx(&2) = Cx(x / &2) + ii * Cx(t / &2)`
  ASSUME_TAC THENL
   [REWRITE_TAC[CX_DIV; complex_div] THEN CONV_TAC COMPLEX_RING; ALL_TAC] THEN
  MP_TAC(SPEC `Cx(x / &2) + ii * Cx(t / &2)` CLOG_WORKS) THEN
  ANTS_TAC THENL
   [DISCH_THEN(MP_TAC o AP_TERM `Re`) THEN
    REWRITE_TAC[RE_ADD; RE_CX; RE_MUL_II; IM_CX] THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  ASM_REWRITE_TAC[rvm_gamma_log; IM_ADD; IM_SUB; IM_MUL_CX; IM_CX;
                  IM_MUL_II; RE_CX] THEN
  SUBGOAL_THEN `log(abs t / (&2 * pi)) = log(abs(t / &2)) - log pi`
  SUBST1_TAC THENL
   [REWRITE_TAC[REAL_ABS_DIV; REAL_ABS_NUM; real_div; REAL_INV_MUL;
                REAL_MUL_ASSOC] THEN
    REWRITE_TAC[GSYM real_div] THEN MATCH_MP_TAC LOG_DIV THEN
    REWRITE_TAC[PI_POS] THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  REAL_ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* The integral over a segment in a convex set on which the integrand has    *)
(* a primitive (PATH_INTEGRAL_PRIMITIVE for a segment).                      *)
(* ------------------------------------------------------------------------- *)

let RVM_PRIMITIVE_SEGMENT = prove
 (`!f f' s a b.
        convex s /\ a IN s /\ b IN s /\
        (!z. z IN s ==> (f has_complex_derivative f' z) (at z))
        ==> (f' has_path_integral (f b - f a)) (linepath(a,b))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`f:complex->complex`; `f':complex->complex`;
                 `linepath(a:complex,b)`; `s:complex->bool`]
    PATH_INTEGRAL_PRIMITIVE) THEN
  REWRITE_TAC[PATHSTART_LINEPATH; PATHFINISH_LINEPATH; VALID_PATH_LINEPATH;
              PATH_IMAGE_LINEPATH] THEN
  DISCH_THEN MATCH_MP_TAC THEN
  ASM_SIMP_TAC[CONVEX_CONTAINS_SEGMENT_IMP;
               HAS_COMPLEX_DERIVATIVE_AT_WITHIN]);;

(* ------------------------------------------------------------------------- *)
(* A logarithm of Z in the strip 0 < Re s < 1/2. If h is a logarithm of Z in *)
(* the half-plane Re s > 1/2, then by the functional equation                *)
(* F(s) = h(1 - s) + A(1 - s) - A(s) is one in the strip, so its derivative  *)
(* there is Z'/Z (LH_LOG_DERIV).                                             *)
(* ------------------------------------------------------------------------- *)

let RVM_LEFT_LOG = prove
 (`!h. h holomorphic_on {s | Re s > &1 / &2} /\
       (!s. Re s > &1 / &2 ==> rh_zeta_continuation s = cexp(h s))
       ==> !s. &0 < Re s /\ Re s < &1 / &2
               ==> ((\s. h(Cx(&1) - s) + rvm_gamma_log(Cx(&1) - s) -
                         rvm_gamma_log s)
                    has_complex_derivative rh_primes_zeta_xi_ld s) (at s)`,
  GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`rh_zeta_continuation`;
    `\s. h(Cx(&1) - s) + rvm_gamma_log(Cx(&1) - s) - rvm_gamma_log s`;
    `{s | Re s > &0} INTER {s | Re s < &1 / &2}`] LH_LOG_DERIV) THEN
  REWRITE_TAC[rh_primes_zeta_xi_ld; IN_INTER; IN_ELIM_THM] THEN
  MATCH_MP_TAC(TAUT `(q ==> r) /\ p ==> (p ==> q) ==> r`) THEN
  CONJ_TAC THENL [SIMP_TAC[real_gt]; ALL_TAC] THEN
  SIMP_TAC[OPEN_INTER; OPEN_HALFSPACE_RE_GT; OPEN_HALFSPACE_RE_LT] THEN
  SUBGOAL_THEN
   `!g. g holomorphic_on {s | Re s > &1 / &2}
        ==> (\s. g(Cx(&1) - s)) holomorphic_on
            ({s | Re s > &0} INTER {s | Re s < &1 / &2})`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL
     [`\s. Cx(&1) - s`; `g:complex->complex`;
      `{s | Re s > &0} INTER {s | Re s < &1 / &2}`;
      `{s | Re s > &1 / &2}`] HOLOMORPHIC_ON_COMPOSE_GEN) THEN
    ASM_REWRITE_TAC[o_DEF] THEN DISCH_THEN MATCH_MP_TAC THEN
    SIMP_TAC[HOLOMORPHIC_ON_SUB; HOLOMORPHIC_ON_CONST; HOLOMORPHIC_ON_ID] THEN
    REWRITE_TAC[IN_INTER; IN_ELIM_THM; RE_SUB; RE_CX] THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [MESON_TAC[RH_PRIMES_ZETA_XI_HOLOMORPHIC; HOLOMORPHIC_ON_SUBSET;
              SUBSET_UNIV];
    MATCH_MP_TAC HOLOMORPHIC_ON_ADD THEN ASM_SIMP_TAC[] THEN
    MATCH_MP_TAC HOLOMORPHIC_ON_SUB THEN
    (CONJ_TAC THENL [FIRST_X_ASSUM MATCH_MP_TAC; REWRITE_TAC[ETA_AX]]) THEN
    MATCH_MP_TAC HOLOMORPHIC_ON_SUBSET THEN
    EXISTS_TAC `{s | Re s > &0}` THEN
    REWRITE_TAC[RVM_GAMMA_LOG_HOLOMORPHIC; SUBSET; IN_INTER; IN_ELIM_THM] THEN
    REAL_ARITH_TAC;
    X_GEN_TAC `s:complex` THEN REWRITE_TAC[real_gt] THEN STRIP_TAC THEN
    MP_TAC(SPEC `s:complex` RVM_XI_REFLECT) THEN
    MP_TAC(SPEC `s:complex` RVM_GAMMA_LOG_EXP) THEN
    MP_TAC(SPEC `Cx(&1) - s` RVM_GAMMA_LOG_EXP) THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `Cx(&1) - s`) THEN
    REWRITE_TAC[RE_SUB; RE_CX; COMPLEX_MUL_ASSOC; CEXP_ADD; CEXP_SUB;
                real_gt] THEN
    ANTS_TAC THENL [ASM_REAL_ARITH_TAC; DISCH_THEN(SUBST1_TAC o SYM)] THEN
    ANTS_TAC THENL [ASM_REAL_ARITH_TAC; DISCH_THEN(SUBST1_TAC o SYM)] THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    ANTS_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    MP_TAC(SPEC `rvm_gamma_log s` CEXP_NZ) THEN CONV_TAC COMPLEX_FIELD]);;

(* ------------------------------------------------------------------------- *)
(* The variation of the argument of Z between 11/20 - i t and 11/20 + i t,   *)
(* measured by a logarithm h of Z in the half-plane Re s > 1/2: it is        *)
(* O(log(|t| + 2)). The difference of the two values of h is the integral of *)
(* Z'/Z over the three segments through 2 - i t and 2 + i t, which lie in    *)
(* the half-plane, where Z has no zero (the Riemann hypothesis); the two     *)
(* horizontal ones are bounded by RVM_HORIZONTAL_ARG, the vertical one by    *)
(* RVM_SIDE_RIGHT_BOUND.                                                     *)
(* ------------------------------------------------------------------------- *)

let RVM_RIGHT_LOG_IM = prove
 (`?C. !h. h holomorphic_on {s | Re s > &1 / &2} /\
           (!s. Re s > &1 / &2 ==> rh_zeta_continuation s = cexp(h s))
           ==> !T. abs(Im(h(Cx(&11 / &20) + ii * Cx T) -
                          h(Cx(&11 / &20) - ii * Cx T)))
                   <= C * log(abs T + &2)`,
  X_CHOOSE_THEN `C1:real` (LABEL_TAC "E3") RVM_HORIZONTAL_ARG THEN
  EXISTS_TAC `&2 * C1 + &2 * (pi + &2)` THEN
  X_GEN_TAC `h:complex->complex` THEN
  STRIP_TAC THEN X_GEN_TAC `t:real` THEN
  MP_TAC(ISPECL [`rh_zeta_continuation`; `h:complex->complex`;
                 `{s | Re s > &1 / &2}`] LH_LOG_DERIV) THEN
  ASM_REWRITE_TAC[OPEN_HALFSPACE_RE_GT; IN_ELIM_THM;
                  GSYM rh_primes_zeta_xi_ld] THEN
  ANTS_TAC THENL
   [MESON_TAC[RH_PRIMES_ZETA_XI_HOLOMORPHIC; HOLOMORPHIC_ON_SUBSET;
              SUBSET_UNIV];
    DISCH_TAC] THEN
  SUBGOAL_THEN
   `!a b. Re a > &1 / &2 /\ Re b > &1 / &2
          ==> path_integral (linepath(a,b)) rh_primes_zeta_xi_ld = h b - h a`
  (LABEL_TAC "P") THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC PATH_INTEGRAL_UNIQUE THEN
    MATCH_MP_TAC RVM_PRIMITIVE_SEGMENT THEN
    EXISTS_TAC `{s | Re s > &1 / &2}` THEN
    ASM_REWRITE_TAC[CONVEX_HALFSPACE_RE_GT; IN_ELIM_THM];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!u v. &11 / &20 <= u
          ==> ~(rh_zeta_continuation(Cx u + ii * Cx v) = Cx(&0))`
  ASSUME_TAC THENL
   [REPEAT GEN_TAC THEN DISCH_TAC THEN
    DISCH_THEN(MP_TAC o MATCH_MP (REWRITE_RULE[IMP_CONJ] VK_XI_ZERO_HALF)) THEN
    REWRITE_TAC[RE_ADD; RE_CX; RE_MUL_II; IM_CX] THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(SPECL [`--t:real`; `t:real`] RVM_SIDE_RIGHT_BOUND) THEN
  REMOVE_THEN "E3" (fun th ->
    MP_TAC(SPECL [`&11 / &20:real`; `&2:real`; `t:real`] th) THEN
    MP_TAC(SPECL [`&11 / &20:real`; `&2:real`; `--t:real`] th)) THEN
  ASM_SIMP_TAC[] THEN CONV_TAC REAL_RAT_REDUCE_CONV THEN
  REMOVE_THEN "P" (fun th ->
    MP_TAC(SPECL [`Cx(&11 / &20) + ii * Cx t`; `Cx(&2) + ii * Cx t`] th) THEN
    MP_TAC(SPECL [`Cx(&2) - ii * Cx t`; `Cx(&2) + ii * Cx t`] th) THEN
    MP_TAC(SPECL [`Cx(&11 / &20) + ii * Cx(--t)`;
                  `Cx(&2) + ii * Cx(--t)`] th)) THEN
  REWRITE_TAC[RE_ADD; RE_SUB; RE_CX; RE_MUL_II; IM_CX] THEN
  CONV_TAC REAL_RAT_REDUCE_CONV THEN
  REWRITE_TAC[CX_NEG; COMPLEX_MUL_RNEG; GSYM complex_sub; REAL_ABS_NEG] THEN
  REPEAT(DISCH_THEN SUBST1_TAC) THEN REWRITE_TAC[IM_SUB] THEN
  SUBGOAL_THEN `&1 / &2 <= log(abs t + &2)` MP_TAC THENL
   [TRANS_TAC REAL_LE_TRANS `log(&2)` THEN REWRITE_TAC[LOG_2_BOUNDS] THEN
    MATCH_MP_TAC LOG_MONO_LE_IMP THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  SPEC_TAC(`log(abs t + &2)`,`l:real`) THEN GEN_TAC THEN REPEAT DISCH_TAC THEN
  SUBGOAL_THEN `&0 <= (pi + &2) * (&2 * l - &1)` MP_TAC THENL
   [MATCH_MP_TAC REAL_LE_MUL THEN MP_TAC PI_POS THEN ASM_REAL_ARITH_TAC;
    ASM_REAL_ARITH_TAC]);;

(* ------------------------------------------------------------------------- *)
(* Remainders a log u + b with 1 <= u <= t + 3 are O(log t) for t >= 2:      *)
(* log t >= log 2 >= 1/2 and u <= t + 3 <= t^3.                              *)
(* ------------------------------------------------------------------------- *)

let RVM_ABSORB = prove
 (`!a b t u. &2 <= t /\ &1 <= u /\ u <= t + &3
             ==> a * log u + b <= (&3 * abs a + &2 * abs b) * log t`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `&1 / &2 <= log t /\ &0 <= log u /\ log u <= &3 * log t`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THENL
     [TRANS_TAC REAL_LE_TRANS `log(&2)` THEN REWRITE_TAC[LOG_2_BOUNDS] THEN
      MATCH_MP_TAC LOG_MONO_LE_IMP THEN ASM_REAL_ARITH_TAC;
      MATCH_MP_TAC LOG_POS THEN ASM_REWRITE_TAC[];
      TRANS_TAC REAL_LE_TRANS `log(t pow 3)` THEN CONJ_TAC THENL
       [MATCH_MP_TAC LOG_MONO_LE_IMP THEN
        MP_TAC(SPECL [`t - &2`; `t pow 2 + &2 * t + &3`] REAL_LE_MUL) THEN
        MP_TAC(SPEC `t:real` REAL_LE_POW_2) THEN ASM_REAL_ARITH_TAC;
        MATCH_MP_TAC REAL_EQ_IMP_LE THEN MATCH_MP_TAC LOG_POW THEN
        ASM_REAL_ARITH_TAC]];
    ALL_TAC] THEN
  MATCH_MP_TAC(REAL_ARITH
   `a * x <= abs a * &3 * l /\ b * &1 <= abs b * &2 * l
    ==> a * x + b <= (&3 * abs a + &2 * abs b) * l`) THEN
  CONJ_TAC THEN
  MATCH_MP_TAC(REAL_ARITH `abs(a * x) <= c ==> a * x <= c`) THEN
  REWRITE_TAC[REAL_ABS_MUL] THEN MATCH_MP_TAC REAL_LE_LMUL THEN
  ASM_REAL_ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* The left side of the rectangle: for every T >= 2 the imaginary part of    *)
(* the integral of Z'/Z down the line Re s = 9/20, from 9/20 + i T to        *)
(* 9/20 - i T, is 2 T log(T / (2 pi)) - 2 T + O(log T). With the logarithm   *)
(* F of RVM_LEFT_LOG the integral is F(9/20 - i T) - F(9/20 + i T), that is  *)
(*   h(11/20 + i T) - h(11/20 - i T) + A(11/20 + i T) - A(11/20 - i T)       *)
(*                                   + A(9/20 + i T) - A(9/20 - i T);        *)
(* the first difference is O(log T) (RVM_RIGHT_LOG_IM), and each of the      *)
(* other two has the imaginary part T log(T / (2 pi)) - T + O(1)             *)
(* (RVM_GAMMA_LOG_IM). No condition on the height T is needed: Z has no zero *)
(* on the line Re s = 9/20.                                                  *)
(* ------------------------------------------------------------------------- *)

let RVM_LEFT_SIDE = prove
 (`?C. !T. &2 <= T
           ==> abs(Im(path_integral
                       (linepath(Cx(&9 / &20) + ii * Cx T,
                                 Cx(&9 / &20) - ii * Cx T))
                       rh_primes_zeta_xi_ld) -
                   (&2 * T * log(T / (&2 * pi)) - &2 * T)) <= C * log T`,
  MP_TAC(SPEC `rh_zeta_continuation` LH_LOG) THEN
  REWRITE_TAC[RH_PRIMES_ZETA_XI_HOLOMORPHIC; VK_XI_ZERO_HALF] THEN
  DISCH_THEN(X_CHOOSE_THEN `h:complex->complex` STRIP_ASSUME_TAC) THEN
  X_CHOOSE_THEN `C1:real` (MP_TAC o SPEC `h:complex->complex`)
    RVM_RIGHT_LOG_IM THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(LABEL_TAC "H") THEN
  X_CHOOSE_THEN `C2:real` (LABEL_TAC "G") RVM_GAMMA_LOG_IM THEN
  EXISTS_TAC `&3 * abs C1 + &2 * abs(&4 * C2)` THEN
  X_GEN_TAC `t:real` THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `path_integral
     (linepath(Cx(&9 / &20) + ii * Cx t,Cx(&9 / &20) - ii * Cx t))
     rh_primes_zeta_xi_ld =
    (h(Cx(&11 / &20) + ii * Cx t) - h(Cx(&11 / &20) - ii * Cx t)) +
    (rvm_gamma_log(Cx(&11 / &20) + ii * Cx t) -
     rvm_gamma_log(Cx(&11 / &20) + ii * Cx(--t))) +
    (rvm_gamma_log(Cx(&9 / &20) + ii * Cx t) -
     rvm_gamma_log(Cx(&9 / &20) + ii * Cx(--t)))`
  SUBST1_TAC THENL
   [MATCH_MP_TAC PATH_INTEGRAL_UNIQUE THEN
    MP_TAC(ISPECL
     [`\s. h(Cx(&1) - s) + rvm_gamma_log(Cx(&1) - s) - rvm_gamma_log s`;
      `rh_primes_zeta_xi_ld`;
      `{s | Re s > &0} INTER {s | Re s < &1 / &2}`;
      `Cx(&9 / &20) + ii * Cx t`; `Cx(&9 / &20) - ii * Cx t`]
     RVM_PRIMITIVE_SEGMENT) THEN
    ANTS_TAC THENL
     [SIMP_TAC[CONVEX_INTER; CONVEX_HALFSPACE_RE_GT;
               CONVEX_HALFSPACE_RE_LT] THEN
      REWRITE_TAC[IN_INTER; IN_ELIM_THM; RE_ADD; RE_SUB; RE_CX; RE_MUL_II;
                  IM_CX; real_gt] THEN
      CONV_TAC REAL_RAT_REDUCE_CONV THEN
      MATCH_MP_TAC RVM_LEFT_LOG THEN ASM_REWRITE_TAC[];
      MATCH_MP_TAC EQ_IMP THEN AP_THM_TAC THEN AP_TERM_TAC THEN
      SUBGOAL_THEN
       `Cx(&1) - (Cx(&9 / &20) - ii * Cx t) = Cx(&11 / &20) + ii * Cx t /\
        Cx(&1) - (Cx(&9 / &20) + ii * Cx t) = Cx(&11 / &20) - ii * Cx t`
      (fun th -> REWRITE_TAC[th]) THENL
       [REWRITE_TAC[COMPLEX_EQ; RE_ADD; RE_SUB; IM_ADD; IM_SUB; RE_CX;
                    IM_CX; RE_MUL_II; IM_MUL_II] THEN
        REAL_ARITH_TAC;
        REWRITE_TAC[CX_NEG; COMPLEX_MUL_RNEG; GSYM complex_sub] THEN
        CONV_TAC COMPLEX_RING]];
    ALL_TAC] THEN
  REMOVE_THEN "G" (fun th ->
    MP_TAC(SPECL [`&11 / &20:real`; `t:real`] th) THEN
    MP_TAC(SPECL [`&11 / &20:real`; `--t:real`] th) THEN
    MP_TAC(SPECL [`&9 / &20:real`; `t:real`] th) THEN
    MP_TAC(SPECL [`&9 / &20:real`; `--t:real`] th)) THEN
  REMOVE_THEN "H" (MP_TAC o SPEC `t:real`) THEN
  SUBGOAL_THEN `abs t = t` ASSUME_TAC THENL
   [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  ASM_REWRITE_TAC[REAL_ABS_NEG; IM_ADD; IM_SUB] THEN
  CONV_TAC REAL_RAT_REDUCE_CONV THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(SPECL [`C1:real`; `&4 * C2`; `t:real`; `t + &2`] RVM_ABSORB) THEN
  ANTS_TAC THENL [ASM_REAL_ARITH_TAC; REAL_ARITH_TAC]);;

(* ------------------------------------------------------------------------- *)
(* The order of a zero. If f(w) = (w - p)^n g(w) near p with g holomorphic   *)
(* and without zero there, then (w - p) f'(w) / f(w) tends to n at p: the    *)
(* quotient is n + (w - p) g'(w) / g(w), and the second term tends to 0      *)
(* (LOG_DERIVATIVE_SIMPLE_POLE_LEMMA_1).                                     *)
(* ------------------------------------------------------------------------- *)

let RVM_ORDER_FACTOR = prove
 (`!f g u p n.
        open u /\ p IN u /\ g holomorphic_on u /\
        (!w. w IN u ==> ~(g w = Cx(&0))) /\
        (!w. w IN u ==> f w = (w - p) pow n * g w)
        ==> ((\w. (w - p) * complex_derivative f w / f w) --> Cx(&n)) (at p)`,
  REPEAT STRIP_TAC THEN
  MATCH_MP_TAC LIM_TRANSFORM_WITHIN_OPEN THEN
  EXISTS_TAC `\w. Cx(&n) + (w - p) * complex_derivative g w / g w` THEN
  EXISTS_TAC `u:complex->bool` THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [X_GEN_TAC `w:complex` THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `complex_derivative f w =
      (w - p) pow n * complex_derivative g w +
      (Cx(&n) * (w - p) pow (n - 1) * Cx(&1)) * g w`
    SUBST1_TAC THENL
     [MATCH_MP_TAC HAS_COMPLEX_DERIVATIVE_DERIVATIVE THEN
      MATCH_MP_TAC HAS_COMPLEX_DERIVATIVE_TRANSFORM_WITHIN_OPEN THEN
      MAP_EVERY EXISTS_TAC
       [`\w. (w - p) pow n * (g:complex->complex) w`; `u:complex->bool`] THEN
      ASM_SIMP_TAC[] THEN
      MATCH_MP_TAC HAS_COMPLEX_DERIVATIVE_MUL_AT THEN CONJ_TAC THENL
       [MATCH_MP_TAC HAS_COMPLEX_DERIVATIVE_POW_AT THEN
        COMPLEX_DIFF_TAC THEN REWRITE_TAC[COMPLEX_SUB_RZERO];
        REWRITE_TAC[HAS_COMPLEX_DERIVATIVE_DIFFERENTIABLE] THEN
        ASM_MESON_TAC[HOLOMORPHIC_ON_IMP_DIFFERENTIABLE_AT]];
      ALL_TAC] THEN
    ASM_SIMP_TAC[] THEN
    SUBGOAL_THEN `~(w - p = Cx(&0)) /\ ~((g:complex->complex) w = Cx(&0))`
    MP_TAC THENL [ASM_SIMP_TAC[COMPLEX_SUB_0]; ALL_TAC] THEN
    DISJ_CASES_THEN2 SUBST1_TAC (X_CHOOSE_THEN `m:num` SUBST1_TAC)
     (SPEC `n:num` num_CASES) THEN
    REWRITE_TAC[SUC_SUB1; complex_pow] THEN CONV_TAC NUM_REDUCE_CONV THEN
    REWRITE_TAC[complex_pow] THENL
     [CONV_TAC COMPLEX_FIELD; ALL_TAC] THEN
    ASM_CASES_TAC `(w - p) pow m = Cx(&0)` THENL
     [ASM_MESON_TAC[COMPLEX_POW_EQ_0]; ALL_TAC] THEN
    POP_ASSUM MP_TAC THEN CONV_TAC COMPLEX_FIELD;
    GEN_REWRITE_TAC LAND_CONV [GSYM COMPLEX_ADD_RID] THEN
    MATCH_MP_TAC LIM_ADD THEN REWRITE_TAC[LIM_CONST] THEN
    MATCH_MP_TAC LOG_DERIVATIVE_SIMPLE_POLE_LEMMA_1 THEN
    EXISTS_TAC `u:complex->bool` THEN ASM_SIMP_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* At every point z other than 1 the order rh_primes_zeta_order z of Z at z  *)
(* (the limit of (w - z) Z'(w) / Z(w) at z) is the least k such that the     *)
(* k-th derivative of zeta at z is not 0. Such a k exists, as zeta is        *)
(* holomorphic and not identically 0 on the plane without the point 1, which *)
(* is connected (HOLOMORPHIC_FUN_EQ_0_ON_CONNECTED). If k = 0, the point z   *)
(* is no zero of zeta nor of Z, and the order is 0 (RH_PRIMES_ZETA_ORDER).   *)
(* Otherwise zeta(z) = 0 and zeta(w) = (w - z)^k g(w) near z with g without  *)
(* zero there (HOLOMORPHIC_FACTOR_ORDER_OF_ZERO), so that                    *)
(* Z(w) = (w - z)^k (w - 1) g(w), and RVM_ORDER_FACTOR gives the limit k.    *)
(* ------------------------------------------------------------------------- *)

let RVM_ORDER_DERIVATIVE = prove
 (`!z. ~(z = Cx(&1))
       ==> rh_primes_zeta_order z =
           minimal k. ~(higher_complex_derivative k riemann_zeta z = Cx(&0))`,
  X_GEN_TAC `z:complex` THEN DISCH_TAC THEN
  ABBREV_TAC
   `n = minimal k. ~(higher_complex_derivative k riemann_zeta z = Cx(&0))` THEN
  MP_TAC(SPEC `\k. ~(higher_complex_derivative k riemann_zeta z = Cx(&0))`
    MINIMAL) THEN
  ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC(TAUT `p /\ (q ==> r) ==> (p <=> q) ==> r`) THEN CONJ_TAC THENL
   [REWRITE_TAC[GSYM NOT_FORALL_THM] THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`riemann_zeta`; `(:complex) DELETE Cx(&1)`; `z:complex`]
      HOLOMORPHIC_FUN_EQ_0_ON_CONNECTED) THEN
    ASM_SIMP_TAC[OPEN_DELETE; OPEN_UNIV; CONNECTED_OPEN_DELETE;
                 CONNECTED_UNIV; DIMINDEX_2; LE_REFL;
                 HOLOMORPHIC_ON_RIEMANN_ZETA; IN_DELETE; IN_UNIV] THEN
    DISCH_THEN(MP_TAC o SPEC `Cx(&2)`) THEN REWRITE_TAC[CX_INJ] THEN
    CONV_TAC REAL_RAT_REDUCE_CONV THEN
    MATCH_MP_TAC RIEMANN_ZETA_NONZERO_RE_GT_1 THEN REWRITE_TAC[RE_CX] THEN
    REAL_ARITH_TAC;
    ALL_TAC] THEN
  STRIP_TAC THEN ASM_CASES_TAC `n = 0` THENL
   [UNDISCH_TAC
     `~(higher_complex_derivative n riemann_zeta z = Cx(&0))` THEN
    ASM_REWRITE_TAC[higher_complex_derivative] THEN DISCH_TAC THEN
    X_CHOOSE_THEN `d:real` (MP_TAC o last o CONJUNCTS)
     (SPEC `z:complex` RH_PRIMES_ZETA_ORDER) THEN
    ASM_SIMP_TAC[RH_PRIMES_ZETA_XI_ZERO];
    ALL_TAC] THEN
  SUBGOAL_THEN `0 < n /\ riemann_zeta z = Cx(&0)` STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `0`) THEN
    REWRITE_TAC[higher_complex_derivative] THEN DISCH_THEN MATCH_MP_TAC THEN
    ASM_ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(ISPECL [`riemann_zeta`; `(:complex) DELETE Cx(&1)`; `n:num`]
    HOLOMORPHIC_FACTOR_ORDER_OF_ZERO) THEN
  ASM_SIMP_TAC[OPEN_DELETE; OPEN_UNIV; HOLOMORPHIC_ON_RIEMANN_ZETA;
               IN_DELETE; IN_UNIV; COMPLEX_SUB_RZERO] THEN
  DISCH_THEN(X_CHOOSE_THEN `g:complex->complex`
   (X_CHOOSE_THEN `r:real` STRIP_ASSUME_TAC)) THEN
  MP_TAC(ISPECL
   [`rh_zeta_continuation`; `\w. (w - Cx(&1)) * g w`;
    `ball(z:complex,r) DELETE Cx(&1)`; `z:complex`; `n:num`]
   RVM_ORDER_FACTOR) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[OPEN_DELETE; OPEN_BALL; IN_DELETE; CENTRE_IN_BALL;
                 COMPLEX_ENTIRE; COMPLEX_SUB_0] THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC HOLOMORPHIC_ON_MUL THEN
      SIMP_TAC[HOLOMORPHIC_ON_SUB; HOLOMORPHIC_ON_ID;
               HOLOMORPHIC_ON_CONST] THEN
      MATCH_MP_TAC HOLOMORPHIC_ON_SUBSET THEN
      EXISTS_TAC `ball(z:complex,r)` THEN ASM_REWRITE_TAC[] THEN SET_TAC[];
      X_GEN_TAC `w:complex` THEN STRIP_TAC THEN
      ASM_SIMP_TAC[rh_zeta_continuation] THEN
      UNDISCH_TAC `~(w = Cx(&1))` THEN CONV_TAC COMPLEX_FIELD];
    DISCH_TAC] THEN
  X_CHOOSE_THEN `d:real` STRIP_ASSUME_TAC
   (SPEC `z:complex` RH_PRIMES_ZETA_ORDER) THEN
  MP_TAC(ISPECL
   [`at (z:complex)`;
    `\w. (w - z) * complex_derivative rh_zeta_continuation w /
         rh_zeta_continuation w`;
    `Cx(&(rh_primes_zeta_order z))`; `Cx(&n)`] LIM_UNIQUE) THEN
  ASM_REWRITE_TAC[TRIVIAL_LIMIT_AT; CX_INJ; REAL_OF_NUM_EQ]);;

(* ------------------------------------------------------------------------- *)
(* The main term M(t) = (t / (2 pi)) log(t / (2 pi)) - t / (2 pi) moves by   *)
(* at most 6 log t between t and u, for 2 <= t <= u <= t + 1: its derivative *)
(* at v is log(v / (2 pi)) / (2 pi), and |log v - log(2 pi)| is at most      *)
(* max(3 log t, 3) as v <= t + 3 and 2 pi <= 2^3 (REAL_MVT_VERY_SIMPLE).     *)
(* ------------------------------------------------------------------------- *)

let RVM_MAIN_TERM_STEP = prove
 (`!t u. &2 <= t /\ t <= u /\ u <= t + &1
         ==> abs((u / (&2 * pi) * log(u / (&2 * pi)) - u / (&2 * pi)) -
                 (t / (&2 * pi) * log(t / (&2 * pi)) - t / (&2 * pi)))
             <= &6 * log t`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `&3 < pi /\ pi < &4` STRIP_ASSUME_TAC THENL
   [MP_TAC PI_APPROX_32 THEN REAL_ARITH_TAC; ALL_TAC] THEN
  MP_TAC(ISPECL
   [`\v. v / (&2 * pi) * log(v / (&2 * pi)) - v / (&2 * pi)`;
    `\v. inv(&2 * pi) * log(v / (&2 * pi))`; `t:real`; `u:real`]
   REAL_MVT_VERY_SIMPLE) THEN
  ASM_REWRITE_TAC[IN_REAL_INTERVAL] THEN
  ANTS_TAC THENL
   [X_GEN_TAC `v:real` THEN STRIP_TAC THEN
    MATCH_MP_TAC HAS_REAL_DERIVATIVE_ATREAL_WITHIN THEN
    REAL_DIFF_TAC THEN CONJ_TAC THENL
     [MATCH_MP_TAC REAL_LT_DIV THEN ASM_REAL_ARITH_TAC;
      SUBGOAL_THEN `&0 < v` MP_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
      UNDISCH_TAC `&3 < pi` THEN CONV_TAC REAL_FIELD];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `v:real`
   (CONJUNCTS_THEN2 STRIP_ASSUME_TAC SUBST1_TAC)) THEN
  REWRITE_TAC[REAL_ABS_MUL] THEN
  SUBGOAL_THEN
   `abs(inv(&2 * pi)) <= &1 /\ abs(log(v / (&2 * pi))) <= &6 * log t /\
    abs(u - t) <= &1`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THENL
     [REWRITE_TAC[REAL_ABS_INV] THEN MATCH_MP_TAC REAL_INV_LE_1 THEN
      ASM_REAL_ARITH_TAC;
      SUBGOAL_THEN `log(v / (&2 * pi)) = log v - log(&2 * pi)`
      SUBST1_TAC THENL
       [MATCH_MP_TAC LOG_DIV THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
      MP_TAC(SPECL [`&1`; `&0`; `t:real`; `v:real`] RVM_ABSORB) THEN
      MP_TAC(SPECL [`&0`; `&1`; `t:real`; `&1`] RVM_ABSORB) THEN
      MP_TAC(SPEC `v:real` LOG_POS) THEN
      MP_TAC(SPEC `&2 * pi` LOG_POS) THEN
      SUBGOAL_THEN `log(&2 * pi) <= &3` MP_TAC THENL
       [TRANS_TAC REAL_LE_TRANS `log(&2 pow 3)` THEN CONJ_TAC THENL
         [MATCH_MP_TAC LOG_MONO_LE_IMP THEN ASM_REAL_ARITH_TAC;
          SIMP_TAC[LOG_POW; REAL_ARITH `&0 < &2`] THEN
          MP_TAC LOG_2_BOUNDS THEN REAL_ARITH_TAC];
        ASM_REAL_ARITH_TAC];
      ASM_REAL_ARITH_TAC];
    ALL_TAC] THEN
  TRANS_TAC REAL_LE_TRANS `(&1 * (&6 * log t)) * &1` THEN
  CONJ_TAC THENL [ALL_TAC; REAL_ARITH_TAC] THEN
  MATCH_MP_TAC REAL_LE_MUL2 THEN ASM_REWRITE_TAC[REAL_ABS_POS] THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC REAL_LE_MUL THEN REWRITE_TAC[REAL_ABS_POS];
    MATCH_MP_TAC REAL_LE_MUL2 THEN ASM_REWRITE_TAC[REAL_ABS_POS]]);;

(* ------------------------------------------------------------------------- *)
(* The zeros of Z come in conjugate pairs with equal orders                  *)
(* (RH_PRIMES_ZETA_XI_CNJ, RH_PRIMES_ZETA_ORDER_CNJ), and a real zero in the *)
(* half-plane Re s > 0 can only be the point 1/2 (the Riemann hypothesis).   *)
(* So the sum of the orders over the zeros with |Im z| < b is twice the sum  *)
(* over those with 0 < Im z < b, up to the order of Z at 1/2.                *)
(* ------------------------------------------------------------------------- *)

let RVM_COUNT_SYMMETRIC = prove
 (`!b. abs(sum {z | rh_zeta_continuation z = Cx(&0) /\ &0 < Re z /\
                    abs(Im z) < b}
               (\z. &(rh_primes_zeta_order z)) -
           &2 * sum {z | rh_zeta_continuation z = Cx(&0) /\ &0 < Re z /\
                         &0 < Im z /\ Im z < b}
                    (\z. &(rh_primes_zeta_order z)))
       <= &(rh_primes_zeta_order(Cx(&1 / &2)))`,
  GEN_TAC THEN
  SUBGOAL_THEN
   `{z | rh_zeta_continuation z = Cx(&0) /\ &0 < Re z /\
         &0 < Im z /\ Im z < b} =
    {z | z IN {z | rh_zeta_continuation z = Cx(&0) /\ &0 < Re z /\
                   abs(Im z) < b} /\
         &0 < Im z}`
  SUBST1_TAC THENL
   [REWRITE_TAC[EXTENSION; IN_ELIM_THM] THEN X_GEN_TAC `z:complex` THEN
    ASM_CASES_TAC `rh_zeta_continuation z = Cx(&0)` THEN
    ASM_REWRITE_TAC[] THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(SPEC `b:real` VK_ZEROS_FINITE) THEN
  ABBREV_TAC
   `s = {z | rh_zeta_continuation z = Cx(&0) /\ &0 < Re z /\
             abs(Im z) < b}` THEN
  DISCH_TAC THEN REWRITE_TAC[SUM_RESTRICT_SET] THEN
  SUBGOAL_THEN
   `sum s (\z. if &0 < Im z then &(rh_primes_zeta_order z) else &0) =
    sum s (\z. if Im z < &0 then &(rh_primes_zeta_order z) else &0)`
  MP_TAC THENL
   [MATCH_MP_TAC SUM_EQ_GENERAL_INVERSES THEN
    MAP_EVERY EXISTS_TAC [`cnj`; `cnj`] THEN EXPAND_TAC "s" THEN
    REWRITE_TAC[IN_ELIM_THM; RH_PRIMES_ZETA_XI_CNJ; CNJ_EQ_0; RE_CNJ; IM_CNJ;
                CNJ_CNJ; RH_PRIMES_ZETA_ORDER_CNJ; REAL_ABS_NEG;
                REAL_NEG_LT0] THEN
    SIMP_TAC[];
    ALL_TAC] THEN
  MATCH_MP_TAC(REAL_ARITH
   `abs(f - (g + g')) <= m ==> g = g' ==> abs(f - &2 * g) <= m`) THEN
  ASM_SIMP_TAC[GSYM SUM_ADD; GSYM SUM_SUB] THEN
  SUBGOAL_THEN
   `sum s (\z. &(rh_primes_zeta_order z) -
               ((if &0 < Im z then &(rh_primes_zeta_order z) else &0) +
                (if Im z < &0 then &(rh_primes_zeta_order z) else &0))) =
    sum {z | z IN s /\ Im z = &0} (\z. &(rh_primes_zeta_order z))`
  SUBST1_TAC THENL
   [REWRITE_TAC[SUM_RESTRICT_SET] THEN MATCH_MP_TAC SUM_EQ THEN
    X_GEN_TAC `z:complex` THEN DISCH_TAC THEN REWRITE_TAC[] THEN
    REPEAT COND_CASES_TAC THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  MATCH_MP_TAC(REAL_ARITH `&0 <= x /\ x <= m ==> abs x <= m`) THEN
  SIMP_TAC[SUM_POS_LE; REAL_POS] THEN
  TRANS_TAC REAL_LE_TRANS
   `sum {Cx(&1 / &2)} (\z. &(rh_primes_zeta_order z))` THEN
  CONJ_TAC THENL [ALL_TAC; REWRITE_TAC[SUM_SING; REAL_LE_REFL]] THEN
  MATCH_MP_TAC SUM_SUBSET_SIMPLE THEN EXPAND_TAC "s" THEN
  REWRITE_TAC[FINITE_SING; REAL_POS; SUBSET; IN_ELIM_THM; IN_SING] THEN
  X_GEN_TAC `z:complex` THEN STRIP_TAC THEN
  MP_TAC(SPEC `z:complex` VK_XI_ZERO_HALF) THEN
  ASM_REWRITE_TAC[COMPLEX_EQ; RE_CX; IM_CX]);;

(* ------------------------------------------------------------------------- *)
(* From the normalization of the contour integral to that of the theorem: if *)
(* n2 is 2 np up to m and 2 pi n2 is 2 b l - 2 b up to e, then np is         *)
(* (b / (2 pi)) l - b / (2 pi) up to e + 2 pi m (divide by 4 pi >= 1).       *)
(* ------------------------------------------------------------------------- *)

let RVM_COUNT_NORMALIZE = prove
 (`!n2 np m b l e.
        abs(n2 - &2 * np) <= m /\
        abs(&2 * pi * n2 - (&2 * b * l - &2 * b)) <= e
        ==> abs(np - (b / (&2 * pi) * l - b / (&2 * pi))) <= e + &2 * pi * m`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `&3 < pi` ASSUME_TAC THENL
   [MP_TAC PI_APPROX_32 THEN REAL_ARITH_TAC; ALL_TAC] THEN
  TRANS_TAC REAL_LE_TRANS
   `abs(&4 * pi * (np - (b / (&2 * pi) * l - b / (&2 * pi))))` THEN
  CONJ_TAC THENL
   [REWRITE_TAC[REAL_ABS_MUL; REAL_ABS_NUM; REAL_ABS_PI] THEN
    MATCH_MP_TAC(REAL_ARITH
     `&0 <= (&4 * pi - &1) * a ==> a <= &4 * pi * a`) THEN
    MATCH_MP_TAC REAL_LE_MUL THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `&4 * pi * (np - (b / (&2 * pi) * l - b / (&2 * pi))) =
    (&2 * pi * n2 - (&2 * b * l - &2 * b)) - &2 * pi * (n2 - &2 * np)`
  SUBST1_TAC THENL
   [UNDISCH_TAC `&3 < pi` THEN CONV_TAC REAL_FIELD; ALL_TAC] THEN
  MATCH_MP_TAC(REAL_ARITH
   `abs x <= e /\ abs y <= k ==> abs(x - y) <= e + k`) THEN
  ASM_REWRITE_TAC[REAL_ABS_MUL; REAL_ABS_NUM; REAL_ABS_PI] THEN
  REWRITE_TAC[REAL_ARITH `&2 * p * a <= &2 * p * m <=> p * a <= p * m`] THEN
  MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REWRITE_TAC[PI_POS_LE]);;

(* ------------------------------------------------------------------------- *)
(* The count at a height b >= 2 such that 1/2 + i b is no zero of Z:         *)
(* the sum of the orders of the zeros with 0 < Im z < b is                   *)
(* (b / (2 pi)) log(b / (2 pi)) - b / (2 pi) + O(log b). By the Riemann      *)
(* hypothesis Z has then no zero on the upper side of the rectangle          *)
(* [9/20,2] x [-b,b], and so none on the lower side (VK_HEIGHT_SYM).         *)
(* RVM_COUNT_INTEGRAL gives 2 pi times the sum over the zeros with           *)
(* |Im z| < b as the imaginary part of the integral of Z'/Z over the four    *)
(* sides (VK_RECTANGLE_SIDES): O(log b) for the lower and the upper side     *)
(* (RVM_HORIZONTAL_ARG), at most pi + 2 for the right side                   *)
(* (RVM_SIDE_RIGHT_BOUND), 2 b log(b / (2 pi)) - 2 b + O(log b) for the left *)
(* side (RVM_LEFT_SIDE). Then RVM_COUNT_SYMMETRIC and RVM_COUNT_NORMALIZE.   *)
(* ------------------------------------------------------------------------- *)

let RVM_COUNT_GOOD_HEIGHT = prove
 (`?C. !b. &2 <= b /\
           ~(rh_zeta_continuation(Cx(&1 / &2) + ii * Cx b) = Cx(&0))
           ==> abs(sum {z | rh_zeta_continuation z = Cx(&0) /\ &0 < Re z /\
                            &0 < Im z /\ Im z < b}
                       (\z. &(rh_primes_zeta_order z)) -
                   (b / (&2 * pi) * log(b / (&2 * pi)) - b / (&2 * pi)))
               <= C * log b`,
  X_CHOOSE_THEN `C1:real` (LABEL_TAC "E3") RVM_HORIZONTAL_ARG THEN
  X_CHOOSE_THEN `C3:real` (LABEL_TAC "L") RVM_LEFT_SIDE THEN
  EXISTS_TAC
   `&3 * abs(&2 * C1) +
    &2 * abs((pi + &2) +
             &2 * pi * &(rh_primes_zeta_order(Cx(&1 / &2)))) +
    &3 * abs C3` THEN
  X_GEN_TAC `b:real` THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!u. &9 / &20 <= u /\ u <= &2
        ==> ~(rh_zeta_continuation(Cx u + ii * Cx b) = Cx(&0))`
  ASSUME_TAC THENL
   [GEN_TAC THEN STRIP_TAC THEN DISCH_TAC THEN
    MP_TAC(SPEC `Cx u + ii * Cx b` VK_XI_ZERO_HALF) THEN
    ASM_REWRITE_TAC[RE_ADD; RE_CX; RE_MUL_II; IM_CX] THEN
    ASM_CASES_TAC `u = &1 / &2` THENL
     [ASM_MESON_TAC[]; ASM_REAL_ARITH_TAC];
    ALL_TAC] THEN
  MP_TAC(SPEC `b:real` RVM_COUNT_INTEGRAL) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  DISCH_THEN(MP_TAC o MATCH_MP VK_RECTANGLE_SIDES) THEN
  REWRITE_TAC[CX_NEG; COMPLEX_MUL_RNEG; GSYM complex_sub] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (K ALL_TAC) (CONJUNCTS_THEN2 (K ALL_TAC)
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (K ALL_TAC)
     (MP_TAC o AP_TERM `Im`))))) THEN
  REWRITE_TAC[IM_ADD; IM_MUL_CX; IM_MUL_II; RE_CX] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `path_integral (linepath(Cx(&9 / &20) + ii * Cx b,Cx(&2) + ii * Cx b))
                  rh_primes_zeta_xi_ld =
    --path_integral (linepath(Cx(&2) + ii * Cx b,Cx(&9 / &20) + ii * Cx b))
                    rh_primes_zeta_xi_ld`
  ASSUME_TAC THENL
   [MATCH_MP_TAC PATH_INTEGRAL_UNIQUE THEN
    MATCH_MP_TAC HAS_PATH_INTEGRAL_REVERSE_LINEPATH THEN
    MATCH_MP_TAC HAS_PATH_INTEGRAL_INTEGRAL THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  REMOVE_THEN "E3" (fun th ->
    MP_TAC(SPECL [`&9 / &20:real`; `&2:real`; `b:real`] th) THEN
    MP_TAC(SPECL [`&9 / &20:real`; `&2:real`; `--b:real`] th)) THEN
  MP_TAC(SPECL [`--b:real`; `b:real`] RVM_SIDE_RIGHT_BOUND) THEN
  REMOVE_THEN "L" (MP_TAC o SPEC `b:real`) THEN
  MP_TAC(SPEC `b:real` RVM_COUNT_SYMMETRIC) THEN
  SUBGOAL_THEN `abs b = b` ASSUME_TAC THENL
   [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  ASM_SIMP_TAC[CX_NEG; COMPLEX_MUL_RNEG; GSYM complex_sub; REAL_ABS_NEG;
               IM_NEG; VK_HEIGHT_SYM] THEN
  CONV_TAC REAL_RAT_REDUCE_CONV THEN REPEAT DISCH_TAC THEN
  MATCH_MP_TAC REAL_LE_TRANS THEN
  EXISTS_TAC
   `(&2 * C1 * log(b + &2) + (pi + &2) + C3 * log b) +
    &2 * pi * &(rh_primes_zeta_order(Cx(&1 / &2)))` THEN
  CONJ_TAC THENL
   [FIRST_ASSUM(MATCH_MP_TAC o MATCH_MP
     (ONCE_REWRITE_RULE[IMP_CONJ] RVM_COUNT_NORMALIZE)) THEN
    ASM_REAL_ARITH_TAC;
    MP_TAC(SPECL
     [`&2 * C1`;
      `(pi + &2) + &2 * pi * &(rh_primes_zeta_order(Cx(&1 / &2)))`;
      `b:real`; `b + &2`] RVM_ABSORB) THEN
    MP_TAC(SPECL [`C3:real`; `&0`; `b:real`; `b:real`] RVM_ABSORB) THEN
    ASM_REAL_ARITH_TAC]);;

(* ------------------------------------------------------------------------- *)
(* The zeros of Z in the half-plane Re s > 0 with imaginary part in (0,t],   *)
(* or in (0,t), are finitely many (VK_ZEROS_FINITE).                         *)
(* ------------------------------------------------------------------------- *)

let RVM_ZEROS_FINITE = prove
 (`!t. FINITE {z | rh_zeta_continuation z = Cx(&0) /\ &0 < Re z /\
                   &0 < Im z /\ Im z <= t} /\
       FINITE {z | rh_zeta_continuation z = Cx(&0) /\ &0 < Re z /\
                   &0 < Im z /\ Im z < t}`,
  GEN_TAC THEN CONJ_TAC THEN MATCH_MP_TAC FINITE_SUBSET THEN
  EXISTS_TAC
   `{z | rh_zeta_continuation z = Cx(&0) /\ &0 < Re z /\
         abs(Im z) < t + &1}` THEN
  REWRITE_TAC[VK_ZEROS_FINITE; SUBSET; IN_ELIM_THM] THEN
  GEN_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* The count for every T >= 2, for the zeros of Z in the half-plane          *)
(* Re s > 0. There is a height b in [T,T + 1] at which Z has no zero         *)
(* (VK_XI_LD_GOOD_HEIGHT); the zeros with 0 < Im z <= T are among those with *)
(* 0 < Im z < b, and the others of these lie in the window                   *)
(* |Im z - (T + 1/2)| <= 1/2, whose zeros have O(log T) as the sum of their  *)
(* orders (VK_ZEROS_WINDOW); the count at b is RVM_COUNT_GOOD_HEIGHT, and    *)
(* the main term moves by O(log T) between T and b (RVM_MAIN_TERM_STEP).     *)
(* ------------------------------------------------------------------------- *)

let RVM_COUNT_ZETA = prove
 (`?C. !T. &2 <= T
           ==> abs(sum {z | rh_zeta_continuation z = Cx(&0) /\ &0 < Re z /\
                            &0 < Im z /\ Im z <= T}
                       (\z. &(rh_primes_zeta_order z)) -
                   (T / (&2 * pi) * log(T / (&2 * pi)) - T / (&2 * pi)))
               <= C * log T`,
  X_CHOOSE_THEN `C1:real` (LABEL_TAC "G") RVM_COUNT_GOOD_HEIGHT THEN
  X_CHOOSE_THEN `C2:real`
   (MP_TAC o SPECL [`2`; `&12`; `rh_zeta_continuation`]) VK_ZEROS_WINDOW THEN
  REWRITE_TAC[VK_XI_ADMISSIBLE; GSYM VK_XI_ORDER] THEN
  DISCH_THEN(LABEL_TAC "W") THEN
  X_CHOOSE_THEN `C0:real` (LABEL_TAC "H") VK_XI_LD_GOOD_HEIGHT THEN
  EXISTS_TAC
   `&3 * abs C1 + (&3 * abs(&3 * C2) + &2 * abs(C2 * log(&12))) + &6` THEN
  X_GEN_TAC `t:real` THEN DISCH_TAC THEN
  REMOVE_THEN "H" (MP_TAC o SPEC `t:real`) THEN
  ANTS_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `b:real` (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (MP_TAC o SPEC `&1 / &2`)))) THEN
  CONV_TAC REAL_RAT_REDUCE_CONV THEN
  DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  REMOVE_THEN "G" (MP_TAC o SPEC `b:real`) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC; DISCH_TAC] THEN
  REMOVE_THEN "W" (MP_TAC o SPEC `t + &1 / &2`) THEN
  SUBGOAL_THEN `abs(t + &1 / &2) = t + &1 / &2` SUBST1_TAC THENL
   [ASM_REAL_ARITH_TAC; STRIP_TAC] THEN
  MP_TAC(SPECL [`t:real`; `b:real`] RVM_MAIN_TERM_STEP) THEN
  ANTS_TAC THENL [ASM_REAL_ARITH_TAC; DISCH_TAC] THEN
  SUBGOAL_THEN
   `!z. rh_zeta_continuation z = Cx(&0) /\ &0 < Re z
        ==> Re z = &1 / &2 /\ ~(Im z = b)`
  ASSUME_TAC THENL
   [X_GEN_TAC `z:complex` THEN STRIP_TAC THEN
    MP_TAC(SPEC `z:complex` VK_XI_ZERO_HALF) THEN ASM_REWRITE_TAC[] THEN
    DISCH_TAC THEN ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    UNDISCH_TAC
     `~(rh_zeta_continuation(Cx(&1 / &2) + ii * Cx b) = Cx(&0))` THEN
    REWRITE_TAC[] THEN
    FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN
    ASM_REWRITE_TAC[GSYM COMPLEX_EXPAND];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `sum {z | rh_zeta_continuation z = Cx(&0) /\ &0 < Re z /\
             &0 < Im z /\ Im z <= t}
        (\z. &(rh_primes_zeta_order z)) <=
    sum {z | rh_zeta_continuation z = Cx(&0) /\ &0 < Re z /\
             &0 < Im z /\ Im z < b}
        (\z. &(rh_primes_zeta_order z)) /\
    sum {z | rh_zeta_continuation z = Cx(&0) /\ &0 < Re z /\
             &0 < Im z /\ Im z < b}
        (\z. &(rh_primes_zeta_order z)) <=
    sum {z | rh_zeta_continuation z = Cx(&0) /\ &0 < Re z /\
             &0 < Im z /\ Im z <= t}
        (\z. &(rh_primes_zeta_order z)) +
    sum {z | rh_zeta_continuation z = Cx(&0) /\ &9 / &20 <= Re z /\
             Re z <= &2 /\ abs(Im z - (t + &1 / &2)) <= &1 / &2}
        (\z. &(rh_primes_zeta_order z))`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [MATCH_MP_TAC SUM_SUBSET_SIMPLE THEN
      REWRITE_TAC[RVM_ZEROS_FINITE; REAL_POS; SUBSET; IN_ELIM_THM] THEN
      X_GEN_TAC `z:complex` THEN STRIP_TAC THEN
      FIRST_X_ASSUM(MP_TAC o SPEC `z:complex`) THEN ASM_REWRITE_TAC[] THEN
      ASM_REAL_ARITH_TAC;
      ALL_TAC] THEN
    W(MP_TAC o PART_MATCH (rand o rand) VK_SUM_UNION_LE o rand o snd) THEN
    ASM_REWRITE_TAC[RVM_ZEROS_FINITE; REAL_POS] THEN
    MATCH_MP_TAC(REAL_ARITH `a <= b ==> b <= c ==> a <= c`) THEN
    MATCH_MP_TAC SUM_SUBSET_SIMPLE THEN
    ASM_REWRITE_TAC[FINITE_UNION; RVM_ZEROS_FINITE; REAL_POS; SUBSET;
                    IN_UNION; IN_ELIM_THM] THEN
    X_GEN_TAC `z:complex` THEN STRIP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `z:complex`) THEN ASM_REWRITE_TAC[] THEN
    ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(SPECL [`C1:real`; `&0`; `t:real`; `b:real`] RVM_ABSORB) THEN
  MP_TAC(SPECL [`&3 * C2`; `C2 * log(&12)`; `t:real`; `(t + &1 / &2) + &2`]
    RVM_ABSORB) THEN
  ASM_REAL_ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* The zeros of zeta in the critical strip with imaginary part in (0,t] are  *)
(* the zeros of Z in the half-plane Re s > 0 with imaginary part in (0,t]:   *)
(* such a point is not the point 1, so that Z(s) = (s - 1) zeta(s) there     *)
(* (RH_PRIMES_ZETA_XI_ZERO), and a zero of Z in the half-plane has the real  *)
(* part 1/2 < 1.                                                             *)
(* ------------------------------------------------------------------------- *)

let RVM_ZERO_STRIP = prove
 (`!z t. riemann_zeta z = Cx(&0) /\ &0 < Re z /\ Re z < &1 /\
         &0 < Im z /\ Im z <= t <=>
         rh_zeta_continuation z = Cx(&0) /\ &0 < Re z /\
         &0 < Im z /\ Im z <= t`,
  REPEAT GEN_TAC THEN ASM_CASES_TAC `&0 < Im z` THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `~(z = Cx(&1))` ASSUME_TAC THENL
   [DISCH_THEN SUBST_ALL_TAC THEN POP_ASSUM MP_TAC THEN
    REWRITE_TAC[IM_CX; REAL_LT_REFL];
    ALL_TAC] THEN
  ASM_SIMP_TAC[RH_PRIMES_ZETA_XI_ZERO] THEN
  EQ_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(SPEC `z:complex` VK_XI_ZERO_HALF) THEN
  ASM_SIMP_TAC[RH_PRIMES_ZETA_XI_ZERO] THEN REAL_ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* The Riemann-von Mangoldt formula: the number N(T) of the zeros of zeta in *)
(* the critical strip with 0 < Im z <= T, each counted with its order, is    *)
(* (T / (2 pi)) log(T / (2 pi)) - T / (2 pi) + O(log T).                     *)
(* ------------------------------------------------------------------------- *)

let RIEMANN_VON_MANGOLDT = prove
 (`?C. !T. &2 <= T
           ==> abs(sum {z | riemann_zeta z = Cx(&0) /\ &0 < Re z /\
                            Re z < &1 /\ &0 < Im z /\ Im z <= T}
                       (\z. &(minimal k. ~(higher_complex_derivative k
                                             riemann_zeta z = Cx(&0)))) -
                   (T / (&2 * pi) * log(T / (&2 * pi)) - T / (&2 * pi)))
               <= C * log T`,
  MP_TAC RVM_COUNT_ZETA THEN MATCH_MP_TAC MONO_EXISTS THEN GEN_TAC THEN
  MATCH_MP_TAC MONO_FORALL THEN X_GEN_TAC `t:real` THEN
  MATCH_MP_TAC MONO_IMP THEN REWRITE_TAC[RVM_ZERO_STRIP] THEN
  MATCH_MP_TAC(REAL_ARITH
   `s' = s ==> abs(s - m) <= c ==> abs(s' - m) <= c`) THEN
  MATCH_MP_TAC SUM_EQ THEN REWRITE_TAC[IN_ELIM_THM] THEN
  X_GEN_TAC `z:complex` THEN DISCH_TAC THEN AP_TERM_TAC THEN
  CONV_TAC SYM_CONV THEN MATCH_MP_TAC RVM_ORDER_DERIVATIVE THEN
  DISCH_THEN SUBST_ALL_TAC THEN POP_ASSUM MP_TAC THEN
  REWRITE_TAC[IM_CX; REAL_LT_REFL]);;

(* ------------------------------------------------------------------------- *)
(* The same for the zeros 1/2 + i t on the critical line, 0 < t <= T: by the *)
(* Riemann hypothesis (RH_MAIN_RIEMANN_HYPOTHESIS) these are all the zeros   *)
(* of the strip with 0 < Im z <= T, and t |-> 1/2 + i t is injective         *)
(* (SUM_IMAGE).                                                              *)
(* ------------------------------------------------------------------------- *)

let RIEMANN_VON_MANGOLDT_LINE = prove
 (`?C. !T. &2 <= T
           ==> abs(sum {t | &0 < t /\ t <= T /\
                            riemann_zeta(Cx(&1 / &2) + ii * Cx t) = Cx(&0)}
                       (\t. &(minimal k. ~(higher_complex_derivative k
                                             riemann_zeta
                                             (Cx(&1 / &2) + ii * Cx t) =
                                           Cx(&0)))) -
                   (T / (&2 * pi) * log(T / (&2 * pi)) - T / (&2 * pi)))
               <= C * log T`,
  MP_TAC RIEMANN_VON_MANGOLDT THEN MATCH_MP_TAC MONO_EXISTS THEN GEN_TAC THEN
  MATCH_MP_TAC MONO_FORALL THEN X_GEN_TAC `b:real` THEN
  MATCH_MP_TAC MONO_IMP THEN REWRITE_TAC[] THEN
  MATCH_MP_TAC(REAL_ARITH
   `s' = s ==> abs(s - m) <= c ==> abs(s' - m) <= c`) THEN
  MP_TAC(ISPECL
   [`\t. Cx(&1 / &2) + ii * Cx t`;
    `\z. &(minimal k. ~(higher_complex_derivative k riemann_zeta z =
                        Cx(&0)))`;
    `{t | &0 < t /\ t <= b /\
          riemann_zeta(Cx(&1 / &2) + ii * Cx t) = Cx(&0)}`] SUM_IMAGE) THEN
  REWRITE_TAC[o_DEF] THEN ANTS_TAC THENL
   [REPEAT GEN_TAC THEN
    DISCH_THEN(MP_TAC o AP_TERM `Im` o CONJUNCT2 o CONJUNCT2) THEN
    REWRITE_TAC[IM_ADD; IM_CX; IM_MUL_II; RE_CX] THEN REAL_ARITH_TAC;
    DISCH_THEN(SUBST1_TAC o SYM)] THEN
  AP_THM_TAC THEN AP_TERM_TAC THEN
  REWRITE_TAC[EXTENSION; IN_IMAGE; IN_ELIM_THM] THEN
  X_GEN_TAC `z:complex` THEN EQ_TAC THENL
   [DISCH_THEN(X_CHOOSE_THEN `t:real`
     (CONJUNCTS_THEN2 SUBST1_TAC STRIP_ASSUME_TAC)) THEN
    ASM_REWRITE_TAC[RE_ADD; IM_ADD; RE_CX; IM_CX; RE_MUL_II; IM_MUL_II] THEN
    ASM_REAL_ARITH_TAC;
    STRIP_TAC THEN EXISTS_TAC `Im z` THEN ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `Cx(&1 / &2) + ii * Cx(Im z) = z`
     (fun th -> ASM_REWRITE_TAC[th]) THEN
    GEN_REWRITE_TAC RAND_CONV [COMPLEX_EXPAND] THEN
    AP_THM_TAC THEN AP_TERM_TAC THEN AP_TERM_TAC THEN
    CONV_TAC SYM_CONV THEN
    MP_TAC RH_MAIN_RIEMANN_HYPOTHESIS THEN
    REWRITE_TAC[rh_riemann_hypothesis] THEN DISCH_THEN MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[]]);;

prioritize_real();;
prioritize_num();;
