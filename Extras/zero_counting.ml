(* ========================================================================= *)
(* The Riemann-von Mangoldt formula: the number N(T) of the zeros of the     *)
(* Riemann zeta function in the critical strip with 0 < Im z <= T, counted   *)
(* with their orders, is (T / 2 pi) log(T / 2 pi) - T / 2 pi + O(log T);     *)
(* and the same for the zeros 1/2 + i t on the critical line. Both are       *)
(* cases of a theorem that counts the zeros of a function with a             *)
(* functional equation, which is proved here first.                          *)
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
(*   with S(T) = O(log T); the statements here have the remainder O(log T).  *)
(*   By the Riemann hypothesis S(T) = O(log T / log log T), a theorem of     *)
(*   Littlewood: Extras/zero_counting_littlewood.ml has the two statements   *)
(*   with that remainder (RIEMANN_VON_MANGOLDT_LITTLEWOOD,                   *)
(*   RIEMANN_VON_MANGOLDT_LITTLEWOOD_LINE), from the lemmas of this file.    *)
(*                                                                           *)
(* The general theorem is for a function f that a functional equation ties   *)
(* to a second function g:                                                   *)
(*                                                                           *)
(*   RVM_COUNT_GENERAL                                                       *)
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
(*             (!x t. (x = &9 / &20 \/ x = &11 / &20) /\ &2 <= abs t         *)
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
(*                         <= C * (log K + (&m + &1) * log T + log Q + B +   *)
(*                                 &1)                                       *)
(*                                                                           *)
(* In words. Let f and g be admissible in the sense of                       *)
(* Extras/von_koch_zeta.ml, with the same exponent m and the same constant   *)
(* K: entire, at most K (|s| + 1)^m in absolute value in the half-plane      *)
(* Re s >= 1/10, with K >= 1, and at least 1/4 in absolute value on the      *)
(* line Re s = 2 (vk_admissible m K f). Let the zeros of f and of g in the   *)
(* half-plane Re s > 0 lie on the line Re s = 1/2. Let                       *)
(*   e/(s - 1) - g'/g(s) = the sum of the a(n) n^(-s)   for Re s > 1,        *)
(* with a real number e, |e| <= 1, and complex numbers a(n) that are at      *)
(* most Lambda(n) in absolute value, where Lambda is the von Mangoldt        *)
(* function (dseries a s is the Dirichlet series of Sieve/dseries.ml); and   *)
(* the same for f with e' and a'. Let                                        *)
(*   exp(A(s)) f(s) = w exp(A(1 - s)) g(1 - s)   for 0 < Re s < 1,           *)
(* where w is a complex number other than 0 and A is holomorphic in the      *)
(* half-plane Re s > 0 with                                                  *)
(*   |Im A(x + i t) - ((t/2) log(Q |t| / 2 pi) - t/2)| <= B                  *)
(* for x = 9/20 and for x = 11/20 and all real t with |t| >= 2, for a        *)
(* number Q >= 1. Then for every T >= 2                                      *)
(*   N(T,f) = (T / pi) log(Q T / 2 pi) - T / pi                              *)
(*            + O(log K + (m + 1) log T + log Q + B + 1),                    *)
(* where N(T,f) is the number of the zeros z of f with Re z > 0 and          *)
(* |Im z| <= T, a zero of order k counted k times. The constant of the O     *)
(* is absolute: it is chosen before m, K, the two functions and all the      *)
(* other parameters. The order of f at z is vk_order f z, the limit of       *)
(* (w - z) f'(w) / f(w) at z (VK_ORDER of Extras/von_koch_zeta.ml); it is    *)
(* the least k such that the k-th derivative of f at z is not 0              *)
(* (RVM_ORDER_ENTIRE).                                                       *)
(*                                                                           *)
(* The Riemann zeta function is the case f = g = Z, where                    *)
(* Z(s) = (s - 1) zeta(s) is the entire function rh_zeta_continuation of     *)
(* RH/rh_rational.ml: with m = 2, K = 12, e = e' = 1, a = a' = Lambda,       *)
(* w = 1, Q = 1 and exp(A(s)) = (s/2) pi^(-s/2) Gamma(s/2). The zeros of Z   *)
(* come in conjugate pairs, which halves the count and the main term. The    *)
(* general theorem claims no such symmetry and counts the zeros on both      *)
(* sides of the real axis; Extras/lfunction_zero_counting.ml applies it to   *)
(* the L-function of a primitive Dirichlet character modulo q and to that    *)
(* of the conjugate character, with Q = q (Davenport, chapter 16, has that   *)
(* count).                                                                   *)
(*                                                                           *)
(* The two statements for zeta have no hypothesis, and the classical proofs  *)
(* need none. The proof here uses the Riemann hypothesis, which is a         *)
(* theorem of this repository (RH_MAIN_RIEMANN_HYPOTHESIS,                   *)
(* RH/riemann_hypothesis.ml), in the form VK_XI_ZERO_HALF of                 *)
(* Extras/von_koch_zeta.ml: a zero of Z in the half-plane Re s > 0 has the   *)
(* real part 1/2. In the general theorem this is the hypothesis on the       *)
(* zeros of f and of g. It enters                                            *)
(* - in the count of the zeros by a contour integral (RVM_COUNT_INTEGRAL):   *)
(*   the residue theorem VK_LD_RESIDUES of Extras/von_koch_contour.ml is     *)
(*   stated for functions whose zeros lie on the line, and the left side of  *)
(*   the contour is on the line Re s = 9/20, to the left of all the zeros;   *)
(* - in the left side (RVM_LEFT_SIDE): g has a logarithm in the half-plane   *)
(*   Re s > 1/2 (LH_LOG of Extras/lindelof_hypothesis.ml), and so no zero    *)
(*   on the segments from 11/20 + i T and from 11/20 - i T to the line       *)
(*   Re s = 2 (RVM_RIGHT_LOG_IM);                                            *)
(* - in the passage from the contour to the count: a zero of f in the        *)
(*   half-plane has the real part 1/2, so that its imaginary part is not b   *)
(*   or -b if f has no zero on the upper and on the lower side of the        *)
(*   rectangle (RVM_COUNT_WINDOW); a real zero of Z in Re s > 0 can only be  *)
(*   the point 1/2 (RVM_COUNT_SYMMETRIC); and the zeros of zeta in the       *)
(*   strip are the zeros of Z in the half-plane (RVM_ZERO_STRIP);            *)
(* - in the second theorem, which is the first with the zeros written as     *)
(*   1/2 + i t.                                                              *)
(*                                                                           *)
(* The route. The path rh_rectangle_path a b c d of RH/rh_rectangle.ml is    *)
(* the boundary of the rectangle [a,b] x [c,d], run through                  *)
(* counterclockwise from its lower left corner, and linepath(p,q) is the     *)
(* segment from p to q.                                                      *)
(*                                                                           *)
(* The count is by the argument principle. Let b >= 2 be a height such       *)
(* that f has no zero on the segment from 9/20 + i b to 2 + i b nor on the   *)
(* segment from 9/20 - i b to 2 - i b. The integral of f'/f over the         *)
(* boundary of the rectangle [9/20,2] x [-b,b] is 2 pi i N, where N is the   *)
(* number of the zeros of f in Re s > 0 with |Im s| < b, each counted with   *)
(* its order. Its imaginary part is the change of the argument of f around   *)
(* the rectangle, the sum of four parts; with L = log K + (m + 1) log b:     *)
(*     the lower and the upper side    O(L)                                  *)
(*     the right side                  at most pi + 2 in absolute value      *)
(*     the left side                   2 b log(Q b / 2 pi) - 2 b + O(L),     *)
(*                                     up to 4 B                             *)
(* This is the formula at the height b. For an arbitrary T >= 2 there is     *)
(* such a b in [T,T + 1], the zeros between the heights T and b are          *)
(* O(log K + (m + 1) log T) with their orders, and the main term moves by    *)
(* at most log Q + 6 log T between T and b. The zeros of Z come in           *)
(* conjugate pairs, so that their number with |Im s| <= T is twice the       *)
(* number of those with 0 < Im s <= T, up to the order of Z at 1/2.          *)
(*                                                                           *)
(* The first section of the file has the count as an integral, the right     *)
(* side and the horizontal sides, for an admissible function f.              *)
(* - The count (RVM_COUNT_INTEGRAL). The residue theorem for a logarithmic   *)
(*   derivative on this rectangle is VK_LD_RESIDUES: for an admissible       *)
(*   function f whose zeros in Re s > 0 lie on the line Re s = 1/2, a        *)
(*   number e and a kernel k it gives the integral of                        *)
(*   (e/(s - 1) - f'/f(s)) k(s). With e = 0 and k = 1 the integrand is       *)
(*   -f'/f and the integral is -2 pi i N, where N is the sum of the orders   *)
(*   of the zeros of f with Re s > 0 and |Im s| < T. An admissible function  *)
(*   is entire: no pole has to be removed, as the factor s - 1 in Z has      *)
(*   removed that of zeta. The condition on the height is that f has no zero *)
(*   on the segment from 9/20 + i T to 2 + i T nor on the segment from       *)
(*   9/20 - i T to 2 - i T.                                                  *)
(* - The right side (RVM_SIDE_COEFFICIENTS, RVM_SIDE_PRIMITIVE,              *)
(*   RVM_SIDE_RIGHT_BOUND). Here f'/f(s) is e/(s - 1) - D(s) in the          *)
(*   half-plane Re s > 1, with a real number e, |e| <= 1, and the Dirichlet  *)
(*   series D of a sequence a with |a(n)| <= Lambda(n); for Z this holds     *)
(*   with e = 1 and a = Lambda (VK_XI_LD_DSERIES). Let G be the Dirichlet    *)
(*   series of a(n) / log n. Then e clog(s - 1) + G(s), with the principal   *)
(*   logarithm clog, is a primitive of f'/f there. At a point s = 2 + i t    *)
(*   the imaginary part of clog(s - 1) is less than pi/2 in absolute value,  *)
(*   as Re(s - 1) = 1 > 0, and |G(s)| <= 1, as the coefficients of G are at  *)
(*   most 1 in absolute value and the first is 0. So the imaginary part of   *)
(*   the integral of f'/f from 2 + i c to 2 + i d is at most pi + 2 in       *)
(*   absolute value, for all real c and d. Nothing else is used of f.        *)
(* - One zero (RVM_ARG_POLE). The integral of 1/(s - w) over a segment that  *)
(*   does not pass through w is 2 pi i times the winding number of the       *)
(*   segment about w, whose real part is less than 1/2 in absolute value     *)
(*   (WINDING_NUMBER_LT_HALF_LINEPATH): the segment is seen from w under an  *)
(*   angle of less than pi. So the imaginary part of the integral is less    *)
(*   than pi in absolute value.                                              *)
(* - A segment near the line Re s = 2 (RVM_SIDE_CONTINUOUS,                  *)
(*   RVM_ARG_SEGMENT). Let the segment from p to q lie in the disc of        *)
(*   radius 33/20 about 2 + i t0 and contain no zero of f; then f'/f is      *)
(*   continuous on it and can be integrated over it. The local formula       *)
(*   VK_LOCAL of Extras/von_koch_zeta.ml gives a list rho_1, ..., rho_n of   *)
(*   the zeros of f near 2 + i t0, with                                      *)
(*   n <= L = C (log K + (m + 1) log(|t0| + 2)), such that on the segment    *)
(*       |f'/f(s) - sum of the 1/(s - rho_i)| <= L.                          *)
(*   No rho_i is on the segment. So the integral of f'/f over the segment    *)
(*   is the sum of the integrals of the 1/(s - rho_i), each with an          *)
(*   imaginary part of less than pi in absolute value, and of an integral    *)
(*   that is at most L |q - p| <= (33/10) L in absolute value:               *)
(*       |Im(integral of f'/f)| <= n pi + (33/10) L <= (pi + 33/10) L.       *)
(* - A horizontal segment (RVM_HORIZONTAL_ARG). For 9/20 <= a <= b <= 2      *)
(*   the segment from a + i t to b + i t lies within 31/20 of 2 + i t; if    *)
(*   it has no zero of f, the imaginary part of the integral of f'/f over    *)
(*   it is at most C (log K + (m + 1) log(|t| + 2)) in absolute value. The   *)
(*   lower side of the rectangle is such a segment, and the upper side is    *)
(*   one run through backwards.                                              *)
(* The last is the estimate that the books state as S(T) = O(log T), for     *)
(* the change of the argument of zeta along the segment from 2 + i T to      *)
(* 1/2 + i T (Davenport, chapter 15; Titchmarsh, chapter IX; R. J.           *)
(* Backlund, "Ueber die Nullstellen der Riemannschen Zetafunktion", Acta     *)
(* Mathematica 41 (1918)). It is proved here by the partial fractions of     *)
(* the logarithmic derivative near the height t, in which each zero changes  *)
(* the argument by less than pi. Of the lemmas of this section only the      *)
(* count has the hypothesis on the zeros, and the constant of the last two   *)
(* is chosen before m, K and f.                                              *)
(*                                                                           *)
(* The second section has the left side, by the functional equation, the     *)
(* passage from the contour to the count, the theorem, and the order.        *)
(* - The left side (RVM_PRIMITIVE_SEGMENT, RVM_LEFT_LOG, RVM_LEFT_SEGMENT,   *)
(*   RVM_RIGHT_LOG_SEGMENT, RVM_RIGHT_LOG_IM, RVM_LEFT_SIDE). Let h be a     *)
(*   logarithm of g in the half-plane Re s > 1/2. Then                       *)
(*   F(s) = clog w + h(1 - s) + A(1 - s) - A(s) is holomorphic in the strip  *)
(*   0 < Re s < 1/2, and exp(F) = f there by the functional equation; so     *)
(*   F' = f'/f (LH_LOG_DERIV of Extras/lindelof_hypothesis.ml), and the      *)
(*   integral of f'/f over a segment from p to q in the strip is             *)
(*   F(q) - F(p) (RVM_LEFT_SEGMENT). From 9/20 + i T down to 9/20 - i T it   *)
(*   is                                                                      *)
(*       F(9/20 - i T) - F(9/20 + i T)                                       *)
(*         = h(11/20 + i T) - h(11/20 - i T)                                 *)
(*           + A(11/20 + i T) - A(11/20 - i T)                               *)
(*           + A(9/20 + i T) - A(9/20 - i T).                                *)
(*   The first difference is the integral of g'/g = h' over the three        *)
(*   segments from 11/20 - i T by way of 2 - i T and 2 + i T to              *)
(*   11/20 + i T (RVM_RIGHT_LOG_SEGMENT), with an imaginary part             *)
(*   O(log K + (m + 1) log T) by the first section; the four values of A     *)
(*   have the imaginary parts (T/2) log(Q T / 2 pi) - T/2 and its negative,  *)
(*   each up to B. This holds for every T >= 2: no height has to be          *)
(*   avoided. Of f the lemma uses that it is entire; g is admissible with    *)
(*   its zeros on the line and with its Dirichlet series.                    *)
(* - The remainders (RVM_ABSORB): a (log K + (m + 1) log u) + b is           *)
(*   O(log K + (m + 1) log t) for K >= 1, t >= 2 and 1 <= u <= t + 3.        *)
(* - The count at a good height (RVM_COUNT_SIDES, RVM_COUNT_GOOD_HEIGHT,     *)
(*   RVM_COUNT_NORMALIZE). If b >= 2 and f has no zero on the upper and on   *)
(*   the lower side of the rectangle, 2 pi N is the sum of the imaginary     *)
(*   parts of the integrals over the four sides (VK_RECTANGLE_SIDES of       *)
(*   Extras/von_koch_contour.ml), the upper side taken from the left to      *)
(*   the right and with the sign minus (RVM_COUNT_SIDES): this is the        *)
(*   imaginary part of the integral over the left side, up to                *)
(*   O(log K + (m + 1) log b); so N is (b / pi) log(Q b / 2 pi) - b / pi up  *)
(*   to the two remainders.                                                  *)
(* - Every T (RVM_ZEROS_FINITE, RVM_SUM_SUBSET_UNION, RVM_COUNT_WINDOW,      *)
(*   RVM_MAIN_TERM_SHORT_STEP, RVM_MAIN_TERM_STEP, RVM_COUNT_GENERAL).       *)
(*   There is a b in [T,T + 1] such that f has no zero on the two sides at   *)
(*   the heights b and -b (VK_LD_GOOD_HEIGHT of Extras/von_koch_zeta.ml;     *)
(*   one height serves both, so that no symmetry of f is needed). The        *)
(*   zeros with T < |Im s| < b lie in the windows                            *)
(*   |Im s - (T + 1/2)| <= 1/2 and |Im s + (T + 1/2)| <= 1/2, in each of     *)
(*   which the sum of the orders is O(log K + (m + 1) log T)                 *)
(*   (VK_ZEROS_WINDOW), and the main term moves by at most                   *)
(*   (b - T) (log Q + 6 log T) <= log Q + 6 log T between T and b, by the    *)
(*   mean value theorem.                                                     *)
(* - The order (RVM_ORDER_FACTOR, RVM_ORDER_MINIMAL, RVM_ORDER_ENTIRE). The  *)
(*   order of an admissible f at z is the limit of (w - z) f'(w) / f(w) at   *)
(*   z. Let f = q g on an open connected set that contains z, with q and g   *)
(*   holomorphic there, q without zero and g not identically 0, and let k    *)
(*   be the least number such that the k-th derivative of g at z is not 0.   *)
(*   If k = 0, z is no zero of f, and the limit is 0. Otherwise              *)
(*   g(w) = (w - z)^k g1(w) near z with a holomorphic g1 without zero there  *)
(*   (HOLOMORPHIC_FACTOR_ORDER_OF_ZERO), so f(w) = (w - z)^k q(w) g1(w),     *)
(*   and the limit is k. With q = 1 on the whole plane: the order of f at    *)
(*   z is the least k such that the k-th derivative of f at z is not 0.      *)
(*                                                                           *)
(* The third section has the Riemann zeta function.                          *)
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
(* - The count (RVM_ZETA_HYPOTHESES, RVM_COUNT_SYMMETRIC, RVM_COUNT_ZETA).   *)
(*   Z is admissible with m = 2 and K = 12 (VK_XI_ADMISSIBLE), its zeros in  *)
(*   Re s > 0 lie on the line Re s = 1/2 (VK_XI_ZERO_HALF), and              *)
(*   1/(s - 1) - Z'/Z(s) is the Dirichlet series of Lambda for Re s > 1      *)
(*   (VK_XI_LD_DSERIES of Extras/von_koch_contour.ml); with the logarithm A  *)
(*   of G the functional equation is exp(A(s)) Z(s) = exp(A(1 - s)) Z(1 - s) *)
(*   (RVM_ZETA_HYPOTHESES has these together). So the general theorem holds  *)
(*   for f = g = Z with w = 1, Q = 1 and the logarithm A of G: the zeros of  *)
(*   Z in Re s > 0 with |Im s| <= T, counted with their orders, are          *)
(*   (T / pi) log(T / 2 pi) - T / pi + O(log T). Conjugation maps the zeros  *)
(*   with -T <= Im s < 0 onto those with 0 < Im s <= T and keeps the         *)
(*   orders (RH_PRIMES_ZETA_XI_CNJ, RH_PRIMES_ZETA_ORDER_CNJ), and the real  *)
(*   zeros contribute at most the order of Z at 1/2.                         *)
(* - The order (RVM_ORDER_DERIVATIVE). The order of Z at z is                *)
(*   rh_primes_zeta_order z of RH/rh_primes_zeta.ml (VK_XI_ORDER). Off the   *)
(*   point 1, Z(w) = (w - 1) zeta(w), and the zeros of Z are the zeros of    *)
(*   zeta (RH_PRIMES_ZETA_XI_ZERO); so at a point z other than 1 the order   *)
(*   of Z is the least k such that the k-th derivative of zeta at z is not   *)
(*   0 (RVM_ORDER_MINIMAL on the plane without the point 1).                 *)
(* - The theorems (RVM_ZERO_STRIP, RVM_ZETA_STRIP_SUM, RVM_ZETA_LINE_SUM,    *)
(*   RIEMANN_VON_MANGOLDT, RIEMANN_VON_MANGOLDT_LINE): the sum over the      *)
(*   zeros of zeta in the strip is the sum over the zeros of Z, with the     *)
(*   orders written by derivatives (RVM_ZETA_STRIP_SUM); and the zeros of    *)
(*   the strip are the points 1/2 + i t, so that it is the sum over their    *)
(*   ordinates (RVM_ZETA_LINE_SUM).                                          *)
(*                                                                           *)
(* Lemmas:                                                                   *)
(*   RVM_COUNT_INTEGRAL     the integral of f'/f over the boundary of the    *)
(*                          rectangle is 2 pi i times the number of zeros    *)
(*   RVM_SIDE_CONTINUOUS    f'/f is continuous on a segment without a zero   *)
(*                          of f, and can be integrated over it              *)
(*   RVM_SIDE_COEFFICIENTS  a(1) = 0, |a(n)| <= 1 + log n and                *)
(*                          |a(n) / log n| <= 1, if |a(n)| <= Lambda(n)      *)
(*   RVM_SIDE_PRIMITIVE     a primitive of f'/f in the half-plane Re s > 1   *)
(*   RVM_SIDE_RIGHT_BOUND   between two points of the line Re s = 2 the      *)
(*                          integral has an imaginary part <= pi + 2         *)
(*   RVM_ARG_POLE           the integral of 1/(s - w) over a segment         *)
(*   RVM_ARG_SEGMENT        a segment in the disc of the local formula       *)
(*   RVM_HORIZONTAL_ARG     a horizontal segment between Re s = 9/20 and 2   *)
(*   RVM_PRIMITIVE_SEGMENT  the integral over a segment in a convex set on   *)
(*                          which the integrand has a primitive              *)
(*   RVM_LEFT_LOG           the logarithm F of f in the strip 0 < Re s < 1/2 *)
(*   RVM_LEFT_SEGMENT       the integral of f'/f over a segment in that      *)
(*                          strip, by the functional equation                *)
(*   RVM_ABSORB             a (log K + (m + 1) log u) + b is                 *)
(*                          O(log K + (m + 1) log t) for 1 <= u <= t + 3     *)
(*   RVM_RIGHT_LOG_SEGMENT  the integral of g'/g over a segment in the       *)
(*                          half-plane Re s > 1/2 is h(q) - h(p)             *)
(*   RVM_RIGHT_LOG_IM       Im(h(11/20 + i t) - h(11/20 - i t)) is           *)
(*                          O(log K + (m + 1) log(|t| + 2))                  *)
(*   RVM_LEFT_SIDE          the left side of the rectangle                   *)
(*   RVM_COUNT_SIDES        at a height without a zero, 2 pi times the count *)
(*                          as the four sides                                *)
(*   RVM_COUNT_GOOD_HEIGHT  at such a height, 2 pi times the count against   *)
(*                          the left side                                    *)
(*   RVM_COUNT_NORMALIZE    from 2 pi N to the count of the theorem          *)
(*   RVM_ZEROS_FINITE       the zeros up to a height are finitely many       *)
(*   RVM_SUM_SUBSET_UNION   a sum over a subset of the union of three sets   *)
(*   RVM_COUNT_WINDOW       the zeros between the heights t and b            *)
(*   RVM_MAIN_TERM_SHORT_STEP   the main term between t and u <= t + 1:      *)
(*                          at most (u - t) (log Q + 6 log t)                *)
(*   RVM_MAIN_TERM_STEP     the main term between T and T + 1                *)
(*   RVM_COUNT_GENERAL      the theorem for f and g                          *)
(*   RVM_ORDER_FACTOR       the limit of (w - p) f'(w) / f(w) for            *)
(*                          f(w) = (w - p)^n g(w)                            *)
(*   RVM_ORDER_MINIMAL      the order of f = q g as the least derivative of  *)
(*                          g that is not 0                                  *)
(*   RVM_ORDER_ENTIRE       the order as the least derivative that is not 0  *)
(*   RVM_XI_FACTOR          xi(s) = G(s) Z(s) in the half-plane Re s > 0     *)
(*   RVM_XI_REFLECT         G(s) Z(s) = G(1 - s) Z(1 - s) for 0 < Re s < 1   *)
(*   rvm_gamma_log          the logarithm A of the factor G (a definition)   *)
(*   RVM_GAMMA_LOG_EXP      exp(A) = G in the half-plane Re s > 0            *)
(*   RVM_GAMMA_LOG_HOLOMORPHIC   A is holomorphic there                      *)
(*   RVM_GAMMA_LOG_IM       the imaginary part of A on vertical lines        *)
(*   RVM_COUNT_SYMMETRIC    the zeros of Z under a condition on |Im s|, and  *)
(*                          those of them with Im s > 0                      *)
(*   RVM_ZETA_HYPOTHESES    the hypotheses of the theorem for f = g = Z      *)
(*   RVM_COUNT_ZETA         the formula for every T, for the zeros of Z      *)
(*   RVM_ORDER_DERIVATIVE   the order of Z as the least derivative of zeta   *)
(*                          that is not 0                                    *)
(*   RVM_ZERO_STRIP         the zeros of zeta in the strip and those of Z    *)
(*   RVM_ZETA_STRIP_SUM     the sum of the first theorem as the sum of the   *)
(*                          orders of the zeros of Z                         *)
(*   RVM_ZETA_LINE_SUM      the sum of the second theorem as that of the     *)
(*                          first                                            *)
(*                                                                           *)
(* Needs: RH/riemann_hypothesis.ml (RH_MAIN_RIEMANN_HYPOTHESIS),             *)
(* RH/rh_rational.ml (rh_zeta_continuation, rh_riemann_hypothesis),          *)
(* RH/rh_primes_zeta.ml (rh_primes_zeta_order, RH_PRIMES_ZETA_ORDER_CNJ,     *)
(* RH_PRIMES_ZETA_XI_CNJ, RH_PRIMES_ZETA_XI_ZERO), RH/rh_rectangle.ml        *)
(* (rh_rectangle_path), Sieve/zeta_window.ml of this repository              *)
(* (LOG_DERIVATIVE_SIMPLE_POLE_LEMMA_1), Extras/von_koch_zeta.ml             *)
(* (vk_admissible, vk_order, VK_ORDER, VK_LOCAL, VK_LD_GOOD_HEIGHT,          *)
(* VK_ZEROS_WINDOW, VK_XI_ADMISSIBLE, VK_XI_ZERO_HALF, VK_XI_ORDER),         *)
(* Extras/von_koch_contour.ml (VK_LD_RESIDUES, VK_LD_ZEROS_FINITE,           *)
(* VK_RECTANGLE_SIDES, VK_SUM_UNION_LE, VK_MANGOLDT_BOUND,                   *)
(* VK_XI_LD_DSERIES), Extras/lindelof_hypothesis.ml (LH_LOG, LH_LOG_DERIV)   *)
(* and Extras/gamma_argument.ml (GARG_IM_LGAMMA). Of HOL Light:              *)
(* Multivariate/zeta_functional_equation.ml (riemann_xi, RIEMANN_XI_RE_POS,  *)
(* RIEMANN_XI_REFLECT), Multivariate/gamma.ml (lgamma, CGAMMA_LGAMMA,        *)
(* COMPLEX_DIFFERENTIABLE_AT_LGAMMA), Multivariate/zeta.ml                   *)
(* (HOLOMORPHIC_ON_RIEMANN_ZETA, RIEMANN_ZETA_NONZERO_RE_GT_1),              *)
(* Sieve/dseries.ml (dseries, HAS_COMPLEX_DERIVATIVE_DSERIES, DSERIES_EQ,    *)
(* DSERIES_NEG, DSERIES_NEAR_ONE, MANGOLDT_DIV_LOG_BOUNDS), Sieve/perron.ml  *)
(* (SEGMENT_COMPONENTS), Examples/mangoldt.ml (mangoldt, MANGOLDT_1,         *)
(* MANGOLDT_POS_LE, LOG_2_BOUNDS) and Multivariate/cauchy.ml with the        *)
(* files below it: the path integrals with PATH_INTEGRAL_PRIMITIVE,          *)
(* HAS_PATH_INTEGRAL_BOUND_LINEPATH, PATH_INTEGRAL_VSUM and                  *)
(* HAS_PATH_INTEGRAL_REVERSE_LINEPATH, the winding numbers with              *)
(* WINDING_NUMBER_VALID_PATH and WINDING_NUMBER_LT_HALF_LINEPATH, the        *)
(* derivative of a holomorphic function with                                 *)
(* HOLOMORPHIC_COMPLEX_DERIVATIVE, the zeros of holomorphic functions with   *)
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
(* The zeros of f below a height as a contour integral. Let f be admissible  *)
(* with its zeros in the half-plane Re s > 0 on the line Re s = 1/2, and     *)
(* let Th > 0 be such that f has no zero on the segment from 9/20 + i Th to  *)
(* 2 + i Th nor on the segment from 9/20 - i Th to 2 - i Th. The residue     *)
(* theorem for a logarithmic derivative, VK_LD_RESIDUES of                   *)
(* Extras/von_koch_contour.ml, gives for a number e and a kernel k the       *)
(* integral of (e/(s - 1) - f'/f(s)) k(s) over the boundary of the           *)
(* rectangle [9/20,2] x [-Th,Th]. With e = 0 and k = 1 the integrand is      *)
(* -f'/f, and the integral is -2 pi i N, where N is the sum of the orders    *)
(* (vk_order of Extras/von_koch_zeta.ml) of the zeros of f with Re s > 0     *)
(* and |Im s| < Th. So the integral of f'/f is 2 pi i N.                     *)
(* ------------------------------------------------------------------------- *)

let RVM_COUNT_INTEGRAL = prove
 (`!m K f Th.
        vk_admissible m K f /\
        (!s. f s = Cx(&0) /\ &0 < Re s ==> Re s = &1 / &2) /\
        &0 < Th /\
        (!u. &9 / &20 <= u /\ u <= &2
             ==> ~(f(Cx u + ii * Cx Th) = Cx(&0)) /\
                 ~(f(Cx u - ii * Cx Th) = Cx(&0)))
        ==> ((\s. complex_derivative f s / f s) has_path_integral
             Cx(&2) * Cx pi * ii *
             Cx(sum {z | f z = Cx(&0) /\ &0 < Re z /\ abs(Im z) < Th}
                    (\z. &(vk_order f z))))
            (rh_rectangle_path (&9 / &20) (&2) (--Th) Th)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`m:num`; `K:real`; `f:complex->complex`; `&0`;
                 `\s:complex. Cx(&1)`; `Th:real`] VK_LD_RESIDUES) THEN
  ASM_REWRITE_TAC[HOLOMORPHIC_ON_CONST] THEN
  DISCH_THEN(MP_TAC o MATCH_MP HAS_PATH_INTEGRAL_NEG) THEN
  MATCH_MP_TAC EQ_IMP THEN AP_THM_TAC THEN BINOP_TAC THEN
  REWRITE_TAC[FUN_EQ_THM; complex_div; COMPLEX_MUL_LZERO; COMPLEX_MUL_RID;
              VSUM_CX] THEN
  CONV_TAC COMPLEX_RING);;

(* ------------------------------------------------------------------------- *)
(* For an entire function f the quotient f'/f is differentiable at every     *)
(* point that is no zero of f (HOLOMORPHIC_COMPLEX_DERIVATIVE,               *)
(* COMPLEX_DIFFERENTIABLE_DIV_AT). So it is continuous on a segment that     *)
(* contains no zero of f, and can be integrated over it.                     *)
(* ------------------------------------------------------------------------- *)

let RVM_SIDE_CONTINUOUS = prove
 (`!f p q. f holomorphic_on (:complex) /\
           (!s. s IN segment[p,q] ==> ~(f s = Cx(&0)))
           ==> (\s. complex_derivative f s / f s) continuous_on
               segment[p,q] /\
               (\s. complex_derivative f s / f s) path_integrable_on
               linepath(p,q)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MATCH_MP_TAC(TAUT `a /\ (a ==> b) ==> a /\ b`) THEN
  REWRITE_TAC[PATH_INTEGRABLE_CONTINUOUS_LINEPATH] THEN
  MATCH_MP_TAC CONTINUOUS_AT_IMP_CONTINUOUS_ON THEN
  X_GEN_TAC `s:complex` THEN DISCH_TAC THEN
  MATCH_MP_TAC COMPLEX_DIFFERENTIABLE_IMP_CONTINUOUS_AT THEN
  MATCH_MP_TAC COMPLEX_DIFFERENTIABLE_DIV_AT THEN
  ASM_SIMP_TAC[ETA_AX] THEN CONJ_TAC THEN
  MATCH_MP_TAC HOLOMORPHIC_ON_IMP_DIFFERENTIABLE_AT THEN
  EXISTS_TAC `(:complex)` THEN
  ASM_SIMP_TAC[HOLOMORPHIC_COMPLEX_DERIVATIVE; OPEN_UNIV; IN_UNIV]);;

(* ------------------------------------------------------------------------- *)
(* The right side. Here the logarithmic derivative of f is given by a        *)
(* Dirichlet series in the half-plane Re s > 1:                              *)
(*   f'/f(s) = e/(s - 1) - D(s),   D(s) = the sum of the a(n) n^(-s),        *)
(* with a real number e and with |a(n)| <= Lambda(n) for n >= 1, where       *)
(* Lambda is the von Mangoldt function. For Z(s) = (s - 1) zeta(s) this      *)
(* holds with e = 1 and a = Lambda, for the L-function of a non-principal    *)
(* Dirichlet character chi with e = 0 and a = chi Lambda. Three things are   *)
(* used of the coefficients: a(1) = 0, as Lambda(1) = 0; |a(n)| <= 1 + log n *)
(* (VK_MANGOLDT_BOUND of Extras/von_koch_contour.ml); and                    *)
(* |a(n) / log n| <= 1, as Lambda(n) / log n lies between 0 and 1            *)
(* (MANGOLDT_DIV_LOG_BOUNDS of Sieve/dseries.ml; for n = 1 the quotient is   *)
(* 0, as x / 0 = 0 in HOL Light).                                            *)
(* ------------------------------------------------------------------------- *)

let RVM_SIDE_COEFFICIENTS = prove
 (`!a. (!n. 1 <= n ==> norm(a n) <= mangoldt n)
       ==> a 1 = Cx(&0) /\
           (!n. 1 <= n ==> norm(a n) <= &1 * (&1 + log(&n)) pow 1) /\
           (!n. 1 <= n ==> norm(a n / Cx(log(&n))) <= &1)`,
  GEN_TAC THEN DISCH_TAC THEN REPEAT CONJ_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o SPEC `1`) THEN
    REWRITE_TAC[LE_REFL; MANGOLDT_1; NORM_LE_0; COMPLEX_VEC_0];
    X_GEN_TAC `n:num` THEN DISCH_TAC THEN
    MP_TAC(SPEC `n:num` VK_MANGOLDT_BOUND) THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `n:num`) THEN
    ASM_REWRITE_TAC[COMPLEX_NORM_CX] THEN REAL_ARITH_TAC;
    X_GEN_TAC `n:num` THEN DISCH_TAC THEN
    REWRITE_TAC[COMPLEX_NORM_DIV; COMPLEX_NORM_CX] THEN
    TRANS_TAC REAL_LE_TRANS `mangoldt n / log(&n)` THEN
    ASM_SIMP_TAC[MANGOLDT_DIV_LOG_BOUNDS] THEN
    SUBGOAL_THEN `&0 <= log(&n)` ASSUME_TAC THENL
     [MATCH_MP_TAC LOG_POS THEN ASM_REWRITE_TAC[REAL_OF_NUM_LE];
      ASM_SIMP_TAC[real_abs; real_div; REAL_LE_RMUL; REAL_LE_INV_EQ]]]);;

(* ------------------------------------------------------------------------- *)
(* A primitive of f'/f in the half-plane Re s > 1. Let G be the Dirichlet    *)
(* series with the coefficients a(n) / log n. Its derivative is the          *)
(* Dirichlet series with the coefficients -log n (a(n) / log n)              *)
(* (HAS_COMPLEX_DERIVATIVE_DSERIES of Sieve/dseries.ml), and these are       *)
(* -a(n): for n = 1 both are 0, and log n > 0 for n >= 2. So G' = -D         *)
(* (DSERIES_EQ, DSERIES_NEG), and as the principal logarithm clog(s - 1)     *)
(* has the derivative 1/(s - 1) where Re s > 1, the function                 *)
(* e clog(s - 1) + G(s) has the derivative e/(s - 1) - D(s) = f'/f(s).       *)
(* The identity for f'/f is all that is used of f.                           *)
(* ------------------------------------------------------------------------- *)

let RVM_SIDE_PRIMITIVE = prove
 (`!f e a s.
        (!n. 1 <= n ==> norm(a n) <= mangoldt n) /\
        (!s. &1 < Re s
             ==> Cx e / (s - Cx(&1)) - complex_derivative f s / f s =
                 dseries a s) /\
        &1 < Re s
        ==> ((\s. Cx e * clog(s - Cx(&1)) +
                  dseries (\n. a n / Cx(log(&n))) s)
             has_complex_derivative complex_derivative f s / f s) (at s)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP RVM_SIDE_COEFFICIENTS) THEN
  MP_TAC(ISPECL [`\n. (a:num->complex) n / Cx(log(&n))`; `&1`; `0`;
                 `s:complex`] HAS_COMPLEX_DERIVATIVE_DSERIES) THEN
  ASM_REWRITE_TAC[real_pow; REAL_MUL_RID] THEN
  SUBGOAL_THEN
   `dseries (\n. --(Cx(log(&n)) * a n / Cx(log(&n)))) s =
    complex_derivative f s / f s - Cx e / (s - Cx(&1))`
  SUBST1_TAC THENL
   [TRANS_TAC EQ_TRANS `dseries (\n. --(a n)) s` THEN CONJ_TAC THENL
     [MATCH_MP_TAC DSERIES_EQ THEN X_GEN_TAC `n:num` THEN DISCH_TAC THEN
      REWRITE_TAC[] THEN AP_TERM_TAC THEN ASM_CASES_TAC `n = 1` THENL
       [ASM_REWRITE_TAC[LOG_1; COMPLEX_MUL_LZERO];
        MATCH_MP_TAC COMPLEX_DIV_LMUL THEN REWRITE_TAC[CX_INJ] THEN
        MATCH_MP_TAC(REAL_ARITH `&0 < x ==> ~(x = &0)`) THEN
        MATCH_MP_TAC LOG_POS_LT THEN REWRITE_TAC[REAL_OF_NUM_LT] THEN
        ASM_ARITH_TAC];
      MP_TAC(ISPECL [`a:num->complex`; `&1`; `1`; `s:complex`]
        DSERIES_NEG) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
      FIRST_X_ASSUM(MP_TAC o SPEC `s:complex`) THEN ASM_REWRITE_TAC[] THEN
      CONV_TAC COMPLEX_RING];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `((\s. Cx e * clog(s - Cx(&1))) has_complex_derivative
     Cx e * inv(s - Cx(&1))) (at s)`
  MP_TAC THENL
   [COMPLEX_DIFF_TAC THEN REWRITE_TAC[RE_SUB; RE_CX] THEN
    CONJ_TAC THENL [ASM_REAL_ARITH_TAC; CONV_TAC COMPLEX_RING];
    ALL_TAC] THEN
  REWRITE_TAC[IMP_IMP] THEN
  DISCH_THEN(MP_TAC o MATCH_MP HAS_COMPLEX_DERIVATIVE_ADD) THEN
  REWRITE_TAC[] THEN MATCH_MP_TAC EQ_IMP THEN AP_THM_TAC THEN AP_TERM_TAC THEN
  REWRITE_TAC[complex_div] THEN CONV_TAC COMPLEX_RING);;

(* ------------------------------------------------------------------------- *)
(* The right side: the integral of f'/f from 2 + i c to 2 + i d. The segment *)
(* lies in the half-plane Re s > 1, so the integral is the difference of the *)
(* values of the primitive e clog(s - 1) + G(s) of RVM_SIDE_PRIMITIVE at its *)
(* two ends (PATH_INTEGRAL_PRIMITIVE). At s = 2 + i t the real part of       *)
(* s - 1 is 1, so that the imaginary part of clog(s - 1) is less than pi/2   *)
(* in absolute value (RE_CLOG_POS_LT_IMP), and |e| <= 1; and |G(s)| <= 1,    *)
(* because the coefficients of G are at most 1 in absolute value, the first  *)
(* is 0 and Re s = 2 (DSERIES_NEAR_ONE of Sieve/dseries.ml). So the          *)
(* imaginary part of the primitive is less than pi/2 + 1 in absolute value   *)
(* at both ends, and that of the integral is less than pi + 2.               *)
(*                                                                           *)
(* The case c = -T, d = T is the right side of the rectangle                 *)
(* [9/20,2] x [-T,T], from the bottom to the top.                            *)
(* ------------------------------------------------------------------------- *)

let RVM_SIDE_RIGHT_BOUND = prove
 (`!f e a.
        (!n. 1 <= n ==> norm(a n) <= mangoldt n) /\ abs e <= &1 /\
        (!s. &1 < Re s
             ==> Cx e / (s - Cx(&1)) - complex_derivative f s / f s =
                 dseries a s)
        ==> !c d. abs(Im(path_integral
                          (linepath(Cx(&2) + ii * Cx c,Cx(&2) + ii * Cx d))
                          (\s. complex_derivative f s / f s))) <= pi + &2`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`\s. Cx e * clog(s - Cx(&1)) + dseries (\n. a n / Cx(log(&n))) s`;
    `\s. complex_derivative f s / f s`;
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
   `!t. abs(Im(Cx e * clog((Cx(&2) + ii * Cx t) - Cx(&1)) +
               dseries (\n. a n / Cx(log(&n))) (Cx(&2) + ii * Cx t)))
        < pi / &2 + &1`
   (fun th -> MP_TAC(CONJ (SPEC `c:real` th) (SPEC `d:real` th)) THEN
              REWRITE_TAC[IM_SUB] THEN REAL_ARITH_TAC) THEN
  X_GEN_TAC `t:real` THEN REWRITE_TAC[IM_ADD; IM_MUL_CX] THEN
  MATCH_MP_TAC(REAL_ARITH
   `abs(e * x) <= &1 * abs x /\ abs x < p /\ abs y <= &1
    ==> abs(e * x + y) < p + &1`) THEN
  REPEAT CONJ_TAC THENL
   [REWRITE_TAC[REAL_ABS_MUL] THEN MATCH_MP_TAC REAL_LE_RMUL THEN
    ASM_REWRITE_TAC[REAL_ABS_POS];
    MATCH_MP_TAC RE_CLOG_POS_LT_IMP THEN
    REWRITE_TAC[RE_SUB; RE_ADD; RE_CX; RE_MUL_II; IM_CX] THEN
    REAL_ARITH_TAC;
    ALL_TAC] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP RVM_SIDE_COEFFICIENTS) THEN
  MP_TAC(ISPECL [`\n. (a:num->complex) n / Cx(log(&n))`;
                 `Cx(&2) + ii * Cx t`] DSERIES_NEAR_ONE) THEN
  ASM_REWRITE_TAC[RE_ADD; RE_CX; RE_MUL_II; IM_CX] THEN
  REWRITE_TAC[LOG_1; complex_div; COMPLEX_INV_0; COMPLEX_MUL_RZERO;
              COMPLEX_SUB_RZERO] THEN
  CONV_TAC REAL_RAT_REDUCE_CONV THEN REWRITE_TAC[RPOW_0] THEN
  MATCH_MP_TAC(REAL_ARITH `a <= n ==> n <= &1 ==> a <= &1`) THEN
  REWRITE_TAC[COMPLEX_NORM_GE_RE_IM]);;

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
(* The argument of an admissible f along a segment near the line Re s = 2.   *)
(* Let the segment from p to q lie in the disc of radius 33/20 about         *)
(* 2 + i t0 and contain no zero of f. The local formula VK_LOCAL of          *)
(* Extras/von_koch_zeta.ml gives a list rho_1, ..., rho_n of the zeros of f  *)
(* in the disc of radius 7/4, with                                           *)
(*   n <= L = C (log K + (m + 1) log(|t0| + 2)),                             *)
(* such that                                                                 *)
(*   |f'/f(s) - g(s)| <= L,   g(s) = the sum of the 1/(s - rho_i),           *)
(* at the points s of the segment. No rho_i is on the segment, as f has no   *)
(* zero there. So g can be integrated over the segment, and its integral is  *)
(* the sum of the integrals of the 1/(s - rho_i) (PATH_INTEGRAL_VSUM), each  *)
(* with an imaginary part of less than pi in absolute value (RVM_ARG_POLE):  *)
(* the imaginary part of the integral of g is at most n pi <= L pi. The      *)
(* integral of f'/f - g is at most L |q - p| in absolute value               *)
(* (HAS_PATH_INTEGRAL_BOUND_LINEPATH), and |q - p| <= 33/10, as p and q are  *)
(* in the disc. Together:                                                    *)
(*   |Im(integral of f'/f)| <= (pi + 33/10) L.                               *)
(* The constant is chosen before m, K and f, and nothing is asked of the     *)
(* zeros of f.                                                               *)
(* ------------------------------------------------------------------------- *)

let RVM_ARG_SEGMENT = prove
 (`?C. !m K f t0 p q.
        vk_admissible m K f /\
        (!s. s IN segment[p,q]
             ==> norm(s - (Cx(&2) + ii * Cx t0)) <= &33 / &20 /\
                 ~(f s = Cx(&0)))
        ==> abs(Im(path_integral (linepath(p,q))
                                 (\s. complex_derivative f s / f s)))
            <= C * (log K + (&m + &1) * log(abs t0 + &2))`,
  X_CHOOSE_TAC `C:real` VK_LOCAL THEN
  EXISTS_TAC `(pi + &33 / &10) * C` THEN
  MAP_EVERY X_GEN_TAC
   [`m:num`; `K:real`; `f:complex->complex`; `t0:real`; `p:complex`;
    `q:complex`] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "seg")) THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`m:num`; `K:real`; `f:complex->complex`]) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o SPEC `t0:real`) THEN
  FIRST_X_ASSUM(ASSUME_TAC o CONJUNCT1 o
                GEN_REWRITE_RULE I [vk_admissible]) THEN
  INTRO_TAC "@n rho. r1 r2 r3 r4 r5" THEN
  REWRITE_TAC[GSYM REAL_MUL_ASSOC] THEN
  ABBREV_TAC `L = C * (log K + (&m + &1) * log(abs t0 + &2))` THEN
  ABBREV_TAC `g = \s. vsum(1..n) (\i. inv(s - (rho:num->complex) i))` THEN
  SUBGOAL_THEN
   `!i. 1 <= i /\ i <= n ==> ~((rho:num->complex) i IN segment[p,q])`
  ASSUME_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `(\s. complex_derivative f s / f s) path_integrable_on linepath(p,q)`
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
   [`\s. complex_derivative f s / f s - (g:complex->complex) s`;
    `path_integral (linepath(p,q)) (\s. complex_derivative f s / f s) -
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
  MP_TAC(SPEC
   `path_integral (linepath(p,q)) (\s. complex_derivative f s / f s) -
    path_integral (linepath(p,q)) g` COMPLEX_NORM_GE_RE_IM) THEN
  MP_TAC PI_POS THEN MP_TAC(SPEC `n:num` REAL_POS) THEN
  REWRITE_TAC[IM_SUB] THEN ASM_REAL_ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* The argument of f along a horizontal segment. For 9/20 <= a <= b <= 2 a   *)
(* point of the segment from a + i t to b + i t is u + i t with a <= u <= b, *)
(* at the distance 2 - u <= 31/20 from 2 + i t. So if f has no zero on the   *)
(* segment, RVM_ARG_SEGMENT with t0 = t gives                                *)
(*   |Im(integral of f'/f from a + i t to b + i t)|                          *)
(*     <= C (log K + (m + 1) log(|t| + 2)).                                  *)
(* The height t is any real number; the lower side of a rectangle is the     *)
(* case of a negative t.                                                     *)
(* ------------------------------------------------------------------------- *)

let RVM_HORIZONTAL_ARG = prove
 (`?C. !m K f a b t.
        vk_admissible m K f /\ &9 / &20 <= a /\ a <= b /\ b <= &2 /\
        (!u. a <= u /\ u <= b ==> ~(f(Cx u + ii * Cx t) = Cx(&0)))
        ==> abs(Im(path_integral
                    (linepath(Cx a + ii * Cx t,Cx b + ii * Cx t))
                    (\s. complex_derivative f s / f s)))
            <= C * (log K + (&m + &1) * log(abs t + &2))`,
  X_CHOOSE_TAC `C:real` RVM_ARG_SEGMENT THEN EXISTS_TAC `C:real` THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `s:complex` THEN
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
(* The second section: the left side of the rectangle by a functional        *)
(* equation, the count at a good height, and the theorem for a pair of       *)
(* functions. First the integral over a segment in a convex set on which the *)
(* integrand has a primitive (PATH_INTEGRAL_PRIMITIVE for a segment).        *)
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
(* A logarithm of f in the strip 0 < Re s < 1/2. Let f and g be tied by the  *)
(* functional equation                                                       *)
(*   exp(A(s)) f(s) = w exp(A(1 - s)) g(1 - s)   for 0 < Re s < 1,           *)
(* with a number w other than 0 and a function A that is holomorphic in the  *)
(* half-plane Re s > 0, and let h be a logarithm of g in the half-plane      *)
(* Re s > 1/2. Then in the strip                                             *)
(*   f(s) = exp(F(s)),   F(s) = clog w + h(1 - s) + A(1 - s) - A(s),         *)
(* and F is holomorphic there, so that F' = f'/f (LH_LOG_DERIV of            *)
(* Extras/lindelof_hypothesis.ml). In particular f has no zero in the strip. *)
(* ------------------------------------------------------------------------- *)

let RVM_LEFT_LOG = prove
 (`!f g A w h.
        f holomorphic_on (:complex) /\
        A holomorphic_on {s | Re s > &0} /\ ~(w = Cx(&0)) /\
        (!s. &0 < Re s /\ Re s < &1
             ==> cexp(A s) * f s =
                 w * cexp(A(Cx(&1) - s)) * g(Cx(&1) - s)) /\
        h holomorphic_on {s | Re s > &1 / &2} /\
        (!s. Re s > &1 / &2 ==> g s = cexp(h s))
        ==> !s. &0 < Re s /\ Re s < &1 / &2
                ==> ((\s. clog w + h(Cx(&1) - s) + A(Cx(&1) - s) - A s)
                     has_complex_derivative
                     complex_derivative f s / f s) (at s)`,
  REPEAT GEN_TAC THEN INTRO_TAC "f A w fe h gh" THEN
  MP_TAC(ISPECL
   [`f:complex->complex`;
    `\s. clog w + h(Cx(&1) - s) + A(Cx(&1) - s) - A s`;
    `{s | Re s > &0} INTER {s | Re s < &1 / &2}`] LH_LOG_DERIV) THEN
  REWRITE_TAC[IN_INTER; IN_ELIM_THM] THEN
  MATCH_MP_TAC(TAUT `(q ==> r) /\ p ==> (p ==> q) ==> r`) THEN
  CONJ_TAC THENL [SIMP_TAC[real_gt]; ALL_TAC] THEN
  SIMP_TAC[OPEN_INTER; OPEN_HALFSPACE_RE_GT; OPEN_HALFSPACE_RE_LT] THEN
  SUBGOAL_THEN
   `!k. k holomorphic_on {s | Re s > &1 / &2}
        ==> (\s. k(Cx(&1) - s)) holomorphic_on
            ({s | Re s > &0} INTER {s | Re s < &1 / &2})`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL
     [`\s. Cx(&1) - s`; `k:complex->complex`;
      `{s | Re s > &0} INTER {s | Re s < &1 / &2}`;
      `{s | Re s > &1 / &2}`] HOLOMORPHIC_ON_COMPOSE_GEN) THEN
    ASM_REWRITE_TAC[o_DEF] THEN DISCH_THEN MATCH_MP_TAC THEN
    SIMP_TAC[HOLOMORPHIC_ON_SUB; HOLOMORPHIC_ON_CONST; HOLOMORPHIC_ON_ID] THEN
    REWRITE_TAC[IN_INTER; IN_ELIM_THM; RE_SUB; RE_CX] THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [ASM_MESON_TAC[HOLOMORPHIC_ON_SUBSET; SUBSET_UNIV];
    MATCH_MP_TAC HOLOMORPHIC_ON_ADD THEN
    REWRITE_TAC[HOLOMORPHIC_ON_CONST] THEN
    MATCH_MP_TAC HOLOMORPHIC_ON_ADD THEN ASM_SIMP_TAC[] THEN
    MATCH_MP_TAC HOLOMORPHIC_ON_SUB THEN
    (CONJ_TAC THENL [FIRST_X_ASSUM MATCH_MP_TAC; REWRITE_TAC[ETA_AX]]) THEN
    MATCH_MP_TAC HOLOMORPHIC_ON_SUBSET THEN
    EXISTS_TAC `{s | Re s > &0}` THEN
    ASM_REWRITE_TAC[SUBSET; IN_INTER; IN_ELIM_THM] THEN REAL_ARITH_TAC;
    X_GEN_TAC `s:complex` THEN REWRITE_TAC[real_gt] THEN STRIP_TAC THEN
    REMOVE_THEN "fe" (MP_TAC o SPEC `s:complex`) THEN
    REMOVE_THEN "gh" (MP_TAC o SPEC `Cx(&1) - s`) THEN
    ASM_SIMP_TAC[RE_SUB; RE_CX; real_gt; CEXP_ADD; CEXP_SUB; CEXP_CLOG] THEN
    ANTS_TAC THENL [ASM_REAL_ARITH_TAC; DISCH_THEN(SUBST1_TAC o SYM)] THEN
    ANTS_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    MP_TAC(SPEC `(A:complex->complex) s` CEXP_NZ) THEN
    CONV_TAC COMPLEX_FIELD]);;

(* ------------------------------------------------------------------------- *)
(* The integral of f'/f over a segment in the strip 0 < Re s < 1/2, by the   *)
(* functional equation. The strip is convex and the logarithm F of           *)
(* RVM_LEFT_LOG is a primitive of f'/f in it, so the integral from p to q is *)
(* F(q) - F(p) (RVM_PRIMITIVE_SEGMENT), in which the constant clog w         *)
(* cancels:                                                                  *)
(*   (h(1 - q) + A(1 - q) - A(q)) - (h(1 - p) + A(1 - p) - A(p)).            *)
(* The points 1 - p and 1 - q lie in the half-plane Re s > 1/2.              *)
(* ------------------------------------------------------------------------- *)

let RVM_LEFT_SEGMENT = prove
 (`!f g A w h p q.
        f holomorphic_on (:complex) /\
        A holomorphic_on {s | Re s > &0} /\ ~(w = Cx(&0)) /\
        (!s. &0 < Re s /\ Re s < &1
             ==> cexp(A s) * f s =
                 w * cexp(A(Cx(&1) - s)) * g(Cx(&1) - s)) /\
        h holomorphic_on {s | Re s > &1 / &2} /\
        (!s. Re s > &1 / &2 ==> g s = cexp(h s)) /\
        &0 < Re p /\ Re p < &1 / &2 /\ &0 < Re q /\ Re q < &1 / &2
        ==> path_integral (linepath(p,q))
                          (\s. complex_derivative f s / f s) =
            (h(Cx(&1) - q) + A(Cx(&1) - q) - A q) -
            (h(Cx(&1) - p) + A(Cx(&1) - p) - A p)`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC PATH_INTEGRAL_UNIQUE THEN
  MP_TAC(ISPECL
   [`\s. clog w + h(Cx(&1) - s) + A(Cx(&1) - s) - A s`;
    `\s. complex_derivative f s / f s`;
    `{s | Re s > &0} INTER {s | Re s < &1 / &2}`;
    `p:complex`; `q:complex`]
   RVM_PRIMITIVE_SEGMENT) THEN
  ANTS_TAC THENL
   [SIMP_TAC[CONVEX_INTER; CONVEX_HALFSPACE_RE_GT; CONVEX_HALFSPACE_RE_LT] THEN
    REWRITE_TAC[IN_INTER; IN_ELIM_THM; real_gt] THEN ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`f:complex->complex`; `g:complex->complex`;
                   `A:complex->complex`; `w:complex`; `h:complex->complex`]
      RVM_LEFT_LOG) THEN
    ASM_REWRITE_TAC[];
    REWRITE_TAC[] THEN MATCH_MP_TAC EQ_IMP THEN AP_THM_TAC THEN
    AP_TERM_TAC THEN CONV_TAC COMPLEX_RING]);;

(* ------------------------------------------------------------------------- *)
(* The remainders. Let L(x) = log K + (m + 1) log x, with K >= 1. A          *)
(* remainder a L(u) + b with 1 <= u <= t + 3 is O(L(t)) for t >= 2, as       *)
(* log t >= log 2 >= 1/2 and u <= t + 3 <= t^3, so that 0 <= L(u) <= 3 L(t)  *)
(* and L(t) >= 1/2. The case m = 0, K = 1 is: a log u + b is O(log t).       *)
(* ------------------------------------------------------------------------- *)

let RVM_ABSORB = prove
 (`!a b m K t u.
        &1 <= K /\ &2 <= t /\ &1 <= u /\ u <= t + &3
        ==> a * (log K + (&m + &1) * log u) + b
            <= (&3 * abs a + &2 * abs b) * (log K + (&m + &1) * log t)`,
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
  SUBGOAL_THEN
   `&0 <= log K + (&m + &1) * log u /\
    log K + (&m + &1) * log u <= &3 * (log K + (&m + &1) * log t) /\
    &1 / &2 <= log K + (&m + &1) * log t`
  STRIP_ASSUME_TAC THENL
   [MP_TAC(SPEC `K:real` LOG_POS) THEN
    MP_TAC(SPECL [`&m`; `log u`] REAL_LE_MUL) THEN
    MP_TAC(SPECL [`&m`; `&3 * log t - log u`] REAL_LE_MUL) THEN
    MP_TAC(SPECL [`&m`; `log t`] REAL_LE_MUL) THEN
    ASM_REWRITE_TAC[REAL_POS] THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  MATCH_MP_TAC(REAL_ARITH
   `a * x <= abs a * &3 * l /\ b * &1 <= abs b * &2 * l
    ==> a * x + b <= (&3 * abs a + &2 * abs b) * l`) THEN
  CONJ_TAC THEN
  MATCH_MP_TAC(REAL_ARITH `abs(a * x) <= c ==> a * x <= c`) THEN
  REWRITE_TAC[REAL_ABS_MUL] THEN MATCH_MP_TAC REAL_LE_LMUL THEN
  ASM_REAL_ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* A logarithm h of an entire function g in the half-plane Re s > 1/2 is a   *)
(* primitive of g'/g there (LH_LOG_DERIV of Extras/lindelof_hypothesis.ml),  *)
(* and the half-plane is convex: the integral of g'/g over a segment from p  *)
(* to q in it is h(q) - h(p) (RVM_PRIMITIVE_SEGMENT).                        *)
(* ------------------------------------------------------------------------- *)

let RVM_RIGHT_LOG_SEGMENT = prove
 (`!g h. g holomorphic_on (:complex) /\
         h holomorphic_on {s | Re s > &1 / &2} /\
         (!s. Re s > &1 / &2 ==> g s = cexp(h s))
         ==> !p q. Re p > &1 / &2 /\ Re q > &1 / &2
                   ==> path_integral (linepath(p,q))
                                     (\s. complex_derivative g s / g s) =
                       h q - h p`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC PATH_INTEGRAL_UNIQUE THEN
  MATCH_MP_TAC RVM_PRIMITIVE_SEGMENT THEN
  EXISTS_TAC `{s | Re s > &1 / &2}` THEN
  ASM_REWRITE_TAC[CONVEX_HALFSPACE_RE_GT; IN_ELIM_THM] THEN
  MP_TAC(ISPECL [`g:complex->complex`; `h:complex->complex`;
                 `{s | Re s > &1 / &2}`] LH_LOG_DERIV) THEN
  ASM_REWRITE_TAC[OPEN_HALFSPACE_RE_GT; IN_ELIM_THM] THEN
  DISCH_THEN MATCH_MP_TAC THEN
  ASM_MESON_TAC[HOLOMORPHIC_ON_SUBSET; SUBSET_UNIV]);;

(* ------------------------------------------------------------------------- *)
(* The variation of the argument of g between 11/20 - i t and 11/20 + i t,   *)
(* measured by a logarithm h of g in the half-plane Re s > 1/2: it is        *)
(* O(log K + (m + 1) log(|t| + 2)) for an admissible g whose logarithmic     *)
(* derivative is a Dirichlet series as in RVM_SIDE_RIGHT_BOUND. The          *)
(* difference of the two values of h is the integral of g'/g over the three  *)
(* segments through 2 - i t and 2 + i t, which lie in the half-plane         *)
(* (RVM_RIGHT_LOG_SEGMENT), where g = exp(h) has no zero; the two horizontal *)
(* ones are bounded by RVM_HORIZONTAL_ARG, the vertical one by               *)
(* RVM_SIDE_RIGHT_BOUND.                                                     *)
(* ------------------------------------------------------------------------- *)

let RVM_RIGHT_LOG_IM = prove
 (`?C. !m K g e a h.
        vk_admissible m K g /\
        (!n. 1 <= n ==> norm(a n) <= mangoldt n) /\ abs e <= &1 /\
        (!s. &1 < Re s
             ==> Cx e / (s - Cx(&1)) - complex_derivative g s / g s =
                 dseries a s) /\
        h holomorphic_on {s | Re s > &1 / &2} /\
        (!s. Re s > &1 / &2 ==> g s = cexp(h s))
        ==> !t. abs(Im(h(Cx(&11 / &20) + ii * Cx t) -
                       h(Cx(&11 / &20) - ii * Cx t)))
                <= C * (log K + (&m + &1) * log(abs t + &2))`,
  X_CHOOSE_THEN `C1:real` (LABEL_TAC "E3") RVM_HORIZONTAL_ARG THEN
  EXISTS_TAC `&2 * C1 + &2 * (pi + &2)` THEN
  REPEAT GEN_TAC THEN INTRO_TAC "adm an e ds h gh" THEN
  X_GEN_TAC `t:real` THEN
  USE_THEN "adm" (STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [vk_admissible]) THEN
  MP_TAC(ISPECL [`g:complex->complex`; `h:complex->complex`]
    RVM_RIGHT_LOG_SEGMENT) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(LABEL_TAC "P") THEN
  SUBGOAL_THEN
   `!u v. &11 / &20 <= u ==> ~(g(Cx u + ii * Cx v) = Cx(&0))`
  ASSUME_TAC THENL
   [REPEAT GEN_TAC THEN DISCH_TAC THEN
    USE_THEN "gh" (MP_TAC o SPEC `Cx u + ii * Cx v`) THEN
    REWRITE_TAC[RE_ADD; RE_CX; RE_MUL_II; IM_CX] THEN
    ANTS_TAC THENL [ASM_REAL_ARITH_TAC; SIMP_TAC[CEXP_NZ]];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`g:complex->complex`; `e:real`; `a:num->complex`]
    RVM_SIDE_RIGHT_BOUND) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SPECL [`--t:real`; `t:real`]) THEN
  REMOVE_THEN "E3" (fun th ->
    MP_TAC(ISPECL [`m:num`; `K:real`; `g:complex->complex`; `&11 / &20`;
                   `&2`; `t:real`] th) THEN
    MP_TAC(ISPECL [`m:num`; `K:real`; `g:complex->complex`; `&11 / &20`;
                   `&2`; `--t:real`] th)) THEN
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
  MP_TAC(SPECL [`&0`; `&1 / &2`; `m:num`; `K:real`; `abs t + &2`; `&1`]
    RVM_ABSORB) THEN
  ANTS_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SPEC_TAC(`log K + (&m + &1) * log(abs t + &2)`,`l:real`) THEN
  GEN_TAC THEN REPEAT DISCH_TAC THEN
  SUBGOAL_THEN `&0 <= (pi + &2) * (&2 * l - &1)` MP_TAC THENL
   [MATCH_MP_TAC REAL_LE_MUL THEN MP_TAC PI_POS THEN ASM_REAL_ARITH_TAC;
    ASM_REAL_ARITH_TAC]);;

(* ------------------------------------------------------------------------- *)
(* The left side of the rectangle. Let f be entire, let g be admissible with *)
(* its zeros in Re s > 0 on the line Re s = 1/2 and with a Dirichlet series  *)
(* for its logarithmic derivative, and let f and g be tied by the functional *)
(* equation of RVM_LEFT_LOG, where on the lines Re s = 9/20 and Re s = 11/20 *)
(*   Im A(x + i t) = (t/2) log(Q |t| / (2 pi)) - t/2   up to B,  |t| >= 2.   *)
(* Then for every T >= 2 the imaginary part of the integral of f'/f down the *)
(* line Re s = 9/20, from 9/20 + i T to 9/20 - i T, is                       *)
(*   2 T log(Q T / (2 pi)) - 2 T + O(log K + (m + 1) log T) + 4 B.           *)
(* With a logarithm h of g in the half-plane Re s > 1/2 (LH_LOG) the         *)
(* integral is, by RVM_LEFT_SEGMENT for p = 9/20 + i T and q = 9/20 - i T,   *)
(*   h(11/20 + i T) - h(11/20 - i T) + A(11/20 + i T) - A(11/20 - i T)       *)
(*                                   + A(9/20 + i T) - A(9/20 - i T);        *)
(* the first difference is bounded by RVM_RIGHT_LOG_IM, and each of the four *)
(* values of A is within B of its main term. No condition on the height T is *)
(* needed: f has no zero on the line Re s = 9/20.                            *)
(* ------------------------------------------------------------------------- *)

let RVM_LEFT_SIDE = prove
 (`?C. !m K f g e a A w Q B.
        f holomorphic_on (:complex) /\ vk_admissible m K g /\
        (!s. g s = Cx(&0) /\ &0 < Re s ==> Re s = &1 / &2) /\
        (!n. 1 <= n ==> norm(a n) <= mangoldt n) /\ abs e <= &1 /\
        (!s. &1 < Re s
             ==> Cx e / (s - Cx(&1)) - complex_derivative g s / g s =
                 dseries a s) /\
        A holomorphic_on {s | Re s > &0} /\ ~(w = Cx(&0)) /\
        (!s. &0 < Re s /\ Re s < &1
             ==> cexp(A s) * f s =
                 w * cexp(A(Cx(&1) - s)) * g(Cx(&1) - s)) /\
        (!x t. (x = &9 / &20 \/ x = &11 / &20) /\ &2 <= abs t
               ==> abs(Im(A(Cx x + ii * Cx t)) -
                       (t / &2 * log(Q * abs t / (&2 * pi)) - t / &2))
                   <= B)
        ==> !T. &2 <= T
                ==> abs(Im(path_integral
                            (linepath(Cx(&9 / &20) + ii * Cx T,
                                      Cx(&9 / &20) - ii * Cx T))
                            (\s. complex_derivative f s / f s)) -
                        (&2 * T * log(Q * T / (&2 * pi)) - &2 * T))
                    <= C * (log K + (&m + &1) * log T) + &4 * B`,
  X_CHOOSE_THEN `C1:real` (LABEL_TAC "H") RVM_RIGHT_LOG_IM THEN
  EXISTS_TAC `&3 * abs C1` THEN
  REPEAT GEN_TAC THEN INTRO_TAC "f adm zh an e ds A w fe im" THEN
  X_GEN_TAC `t:real` THEN DISCH_TAC THEN
  USE_THEN "adm" (STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [vk_admissible]) THEN
  MP_TAC(SPEC `g:complex->complex` LH_LOG) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `h:complex->complex` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL
   [`f:complex->complex`; `g:complex->complex`; `A:complex->complex`;
    `w:complex`; `h:complex->complex`;
    `Cx(&9 / &20) + ii * Cx t`; `Cx(&9 / &20) - ii * Cx t`]
   RVM_LEFT_SEGMENT) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[RE_ADD; RE_SUB; RE_CX; RE_MUL_II; IM_CX] THEN
    CONV_TAC REAL_RAT_REDUCE_CONV;
    DISCH_THEN SUBST1_TAC] THEN
  SUBGOAL_THEN
   `Cx(&1) - (Cx(&9 / &20) - ii * Cx t) = Cx(&11 / &20) + ii * Cx t /\
    Cx(&1) - (Cx(&9 / &20) + ii * Cx t) = Cx(&11 / &20) - ii * Cx t`
  (fun th -> REWRITE_TAC[th]) THENL
   [REWRITE_TAC[COMPLEX_EQ; RE_ADD; RE_SUB; IM_ADD; IM_SUB; RE_CX; IM_CX;
                RE_MUL_II; IM_MUL_II] THEN
    REAL_ARITH_TAC;
    ALL_TAC] THEN
  REMOVE_THEN "im" (fun th ->
    MP_TAC(SPECL [`&11 / &20:real`; `t:real`] th) THEN
    MP_TAC(SPECL [`&11 / &20:real`; `--t:real`] th) THEN
    MP_TAC(SPECL [`&9 / &20:real`; `t:real`] th) THEN
    MP_TAC(SPECL [`&9 / &20:real`; `--t:real`] th)) THEN
  REMOVE_THEN "H" (MP_TAC o SPEC_ALL) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o SPEC `t:real`) THEN
  SUBGOAL_THEN `abs t = t` ASSUME_TAC THENL
   [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  ASM_REWRITE_TAC[REAL_ABS_NEG; IM_ADD; IM_SUB; CX_NEG; COMPLEX_MUL_RNEG;
                  GSYM complex_sub] THEN
  CONV_TAC REAL_RAT_REDUCE_CONV THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(SPECL [`C1:real`; `&0`; `m:num`; `K:real`; `t:real`; `t + &2`]
    RVM_ABSORB) THEN
  ANTS_TAC THENL [ASM_REAL_ARITH_TAC; REAL_ARITH_TAC]);;

(* ------------------------------------------------------------------------- *)
(* The count as the four sides. Let f be admissible with its zeros in        *)
(* Re s > 0 on the line Re s = 1/2, and let b >= 2 be a height such that f   *)
(* has no zero on the upper and on the lower side of the rectangle           *)
(* [9/20,2] x [-b,b]. RVM_COUNT_INTEGRAL gives 2 pi times the sum N of the   *)
(* orders of the zeros with |Im z| < b as the imaginary part of the integral *)
(* of f'/f over the four sides (VK_RECTANGLE_SIDES of                        *)
(* Extras/von_koch_contour.ml). The upper side is run through from the right *)
(* to the left; its integral is minus that from the left to the right        *)
(* (HAS_PATH_INTEGRAL_REVERSE_LINEPATH). So                                  *)
(*   2 pi N = Im(lower side) + Im(right side) - Im(upper side) + Im(left     *)
(*            side),                                                         *)
(* where the lower and the upper side are run through from the left to the   *)
(* right, the right side from the bottom to the top and the left side from   *)
(* the top to the bottom.                                                    *)
(* ------------------------------------------------------------------------- *)

let RVM_COUNT_SIDES = prove
 (`!m K f b.
        vk_admissible m K f /\
        (!s. f s = Cx(&0) /\ &0 < Re s ==> Re s = &1 / &2) /\
        &2 <= b /\
        (!u. &9 / &20 <= u /\ u <= &2
             ==> ~(f(Cx u + ii * Cx b) = Cx(&0)) /\
                 ~(f(Cx u - ii * Cx b) = Cx(&0)))
        ==> &2 * pi *
            sum {z | f z = Cx(&0) /\ &0 < Re z /\ abs(Im z) < b}
                (\z. &(vk_order f z)) =
            Im(path_integral
                (linepath(Cx(&9 / &20) - ii * Cx b,Cx(&2) - ii * Cx b))
                (\s. complex_derivative f s / f s)) +
            Im(path_integral
                (linepath(Cx(&2) - ii * Cx b,Cx(&2) + ii * Cx b))
                (\s. complex_derivative f s / f s)) -
            Im(path_integral
                (linepath(Cx(&9 / &20) + ii * Cx b,Cx(&2) + ii * Cx b))
                (\s. complex_derivative f s / f s)) +
            Im(path_integral
                (linepath(Cx(&9 / &20) + ii * Cx b,Cx(&9 / &20) - ii * Cx b))
                (\s. complex_derivative f s / f s))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`m:num`; `K:real`; `f:complex->complex`; `b:real`]
    RVM_COUNT_INTEGRAL) THEN
  ASM_SIMP_TAC[REAL_ARITH `&2 <= b ==> &0 < b`] THEN
  DISCH_THEN(MP_TAC o MATCH_MP VK_RECTANGLE_SIDES) THEN
  REWRITE_TAC[CX_NEG; COMPLEX_MUL_RNEG; GSYM complex_sub] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `path_integral (linepath(Cx(&9 / &20) + ii * Cx b,Cx(&2) + ii * Cx b))
                  (\s. complex_derivative f s / f s) =
    --(path_integral (linepath(Cx(&2) + ii * Cx b,Cx(&9 / &20) + ii * Cx b))
                     (\s. complex_derivative f s / f s))`
  SUBST1_TAC THENL
   [MATCH_MP_TAC PATH_INTEGRAL_UNIQUE THEN
    MATCH_MP_TAC HAS_PATH_INTEGRAL_REVERSE_LINEPATH THEN
    MATCH_MP_TAC HAS_PATH_INTEGRAL_INTEGRAL THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o AP_TERM `Im`) THEN
  REWRITE_TAC[IM_ADD; IM_NEG; IM_MUL_CX; IM_MUL_II; RE_CX] THEN
  REAL_ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* The count at a good height. Let f be as in RVM_COUNT_SIDES, with a        *)
(* Dirichlet series for its logarithmic derivative. Of the four sides the    *)
(* lower and the upper one are O(log K + (m + 1) log b)                      *)
(* (RVM_HORIZONTAL_ARG) and the right one is at most pi + 2                  *)
(* (RVM_SIDE_RIGHT_BOUND). So 2 pi N is the imaginary part of the integral   *)
(* over the left side, from 9/20 + i b down to 9/20 - i b, up to             *)
(* O(log K + (m + 1) log b).                                                 *)
(* ------------------------------------------------------------------------- *)

let RVM_COUNT_GOOD_HEIGHT = prove
 (`?C. !m K f e a b.
        vk_admissible m K f /\
        (!s. f s = Cx(&0) /\ &0 < Re s ==> Re s = &1 / &2) /\
        (!n. 1 <= n ==> norm(a n) <= mangoldt n) /\ abs e <= &1 /\
        (!s. &1 < Re s
             ==> Cx e / (s - Cx(&1)) - complex_derivative f s / f s =
                 dseries a s) /\
        &2 <= b /\
        (!u. &9 / &20 <= u /\ u <= &2
             ==> ~(f(Cx u + ii * Cx b) = Cx(&0)) /\
                 ~(f(Cx u - ii * Cx b) = Cx(&0)))
        ==> abs(&2 * pi *
                sum {z | f z = Cx(&0) /\ &0 < Re z /\ abs(Im z) < b}
                    (\z. &(vk_order f z)) -
                Im(path_integral
                    (linepath(Cx(&9 / &20) + ii * Cx b,
                              Cx(&9 / &20) - ii * Cx b))
                    (\s. complex_derivative f s / f s)))
            <= C * (log K + (&m + &1) * log b)`,
  X_CHOOSE_THEN `C1:real` (LABEL_TAC "E3") RVM_HORIZONTAL_ARG THEN
  EXISTS_TAC `&3 * abs(&2 * C1) + &2 * abs(pi + &2)` THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [vk_admissible]) THEN
  MP_TAC(ISPECL [`m:num`; `K:real`; `f:complex->complex`; `b:real`]
    RVM_COUNT_SIDES) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  REMOVE_THEN "E3" (fun th ->
    MP_TAC(ISPECL [`m:num`; `K:real`; `f:complex->complex`; `&9 / &20`;
                   `&2`; `b:real`] th) THEN
    MP_TAC(ISPECL [`m:num`; `K:real`; `f:complex->complex`; `&9 / &20`;
                   `&2`; `--b:real`] th)) THEN
  MP_TAC(ISPECL [`f:complex->complex`; `e:real`; `a:num->complex`]
    RVM_SIDE_RIGHT_BOUND) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SPECL [`--b:real`; `b:real`]) THEN
  SUBGOAL_THEN `abs b = b` ASSUME_TAC THENL
   [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  ASM_SIMP_TAC[CX_NEG; COMPLEX_MUL_RNEG; GSYM complex_sub; REAL_ABS_NEG;
               IM_NEG] THEN
  CONV_TAC REAL_RAT_REDUCE_CONV THEN REPEAT DISCH_TAC THEN
  MP_TAC(SPECL [`&2 * C1`; `pi + &2`; `m:num`; `K:real`; `b:real`; `b + &2`]
    RVM_ABSORB) THEN
  ANTS_TAC THENL [ASM_REAL_ARITH_TAC; ASM_REAL_ARITH_TAC]);;

(* ------------------------------------------------------------------------- *)
(* From the normalization of the contour integral to that of the theorem: if *)
(* 2 pi n is i up to d and i is 2 b l - 2 b up to e, then n is               *)
(* (b / pi) l - b / pi up to d + e (divide by 2 pi >= 1).                    *)
(* ------------------------------------------------------------------------- *)

let RVM_COUNT_NORMALIZE = prove
 (`!n i b l d e.
        abs(&2 * pi * n - i) <= d /\ abs(i - (&2 * b * l - &2 * b)) <= e
        ==> abs(n - (b / pi * l - b / pi)) <= d + e`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `&3 < pi` ASSUME_TAC THENL
   [MP_TAC PI_APPROX_32 THEN REAL_ARITH_TAC; ALL_TAC] THEN
  TRANS_TAC REAL_LE_TRANS
   `abs(&2 * pi * (n - (b / pi * l - b / pi)))` THEN
  CONJ_TAC THENL
   [REWRITE_TAC[REAL_ABS_MUL; REAL_ABS_NUM; REAL_ABS_PI] THEN
    MATCH_MP_TAC(REAL_ARITH
     `&0 <= (&2 * pi - &1) * a ==> a <= &2 * pi * a`) THEN
    MATCH_MP_TAC REAL_LE_MUL THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `&2 * pi * (n - (b / pi * l - b / pi)) =
    (&2 * pi * n - i) + (i - (&2 * b * l - &2 * b))`
  SUBST1_TAC THENL
   [UNDISCH_TAC `&3 < pi` THEN CONV_TAC REAL_FIELD; ASM_REAL_ARITH_TAC]);;

(* ------------------------------------------------------------------------- *)
(* The zeros of f in the half-plane Re s > 0 up to a height are finitely     *)
(* many, if they lie on the line Re s = 1/2 (VK_LD_ZEROS_FINITE of           *)
(* Extras/von_koch_contour.ml, which has the heights |Im z| < t).            *)
(* ------------------------------------------------------------------------- *)

let RVM_ZEROS_FINITE = prove
 (`!m K f t.
        vk_admissible m K f /\
        (!s. f s = Cx(&0) /\ &0 < Re s ==> Re s = &1 / &2)
        ==> FINITE {z | f z = Cx(&0) /\ &0 < Re z /\ abs(Im z) <= t}`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC FINITE_SUBSET THEN
  EXISTS_TAC `{z | f z = Cx(&0) /\ &0 < Re z /\ abs(Im z) < t + &1}` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC VK_LD_ZEROS_FINITE THEN
    MAP_EVERY EXISTS_TAC [`m:num`; `K:real`] THEN ASM_REWRITE_TAC[];
    REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN GEN_TAC THEN STRIP_TAC THEN
    ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC]);;

(* ------------------------------------------------------------------------- *)
(* A sum over a subset of the union of three finite sets is at most the sum  *)
(* of the three sums, for a function without negative values                 *)
(* (VK_SUM_UNION_LE of Extras/von_koch_contour.ml, twice).                   *)
(* ------------------------------------------------------------------------- *)

let RVM_SUM_SUBSET_UNION = prove
 (`!f:A->real s t u v.
        FINITE t /\ FINITE u /\ FINITE v /\ s SUBSET t UNION u UNION v /\
        (!x. &0 <= f x)
        ==> sum s f <= sum t f + sum u f + sum v f`,
  REPEAT STRIP_TAC THEN
  TRANS_TAC REAL_LE_TRANS `sum (t UNION u UNION v) (f:A->real)` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC SUM_SUBSET_SIMPLE THEN ASM_REWRITE_TAC[FINITE_UNION];
    MP_TAC(ISPECL [`f:A->real`; `u:A->bool`; `v:A->bool`]
      VK_SUM_UNION_LE) THEN
    MP_TAC(ISPECL [`f:A->real`; `t:A->bool`; `u UNION v:A->bool`]
      VK_SUM_UNION_LE) THEN
    ASM_REWRITE_TAC[FINITE_UNION] THEN REAL_ARITH_TAC]);;

(* ------------------------------------------------------------------------- *)
(* The zeros between two heights. Let t <= b <= t + 1, and let f have no     *)
(* zero on the upper and on the lower side of the rectangle                  *)
(* [9/20,2] x [-b,b]. A zero z of f in Re s > 0 has the real part 1/2, so    *)
(* that |Im z| is not b. The zeros with |Im z| <= t are therefore among      *)
(* those with |Im z| < b, and the others of these lie in the windows         *)
(* |Im z - (t + 1/2)| <= 1/2 and |Im z + (t + 1/2)| <= 1/2, in each of which *)
(* the orders add up to O(log K + (m + 1) log(t + 5/2)) (VK_ZEROS_WINDOW of  *)
(* Extras/von_koch_zeta.ml).                                                 *)
(* ------------------------------------------------------------------------- *)

let RVM_COUNT_WINDOW = prove
 (`?C. !m K f t b.
        vk_admissible m K f /\
        (!s. f s = Cx(&0) /\ &0 < Re s ==> Re s = &1 / &2) /\
        &0 <= t /\ t <= b /\ b <= t + &1 /\
        (!u. &9 / &20 <= u /\ u <= &2
             ==> ~(f(Cx u + ii * Cx b) = Cx(&0)) /\
                 ~(f(Cx u - ii * Cx b) = Cx(&0)))
        ==> abs(sum {z | f z = Cx(&0) /\ &0 < Re z /\ abs(Im z) < b}
                    (\z. &(vk_order f z)) -
                sum {z | f z = Cx(&0) /\ &0 < Re z /\ abs(Im z) <= t}
                    (\z. &(vk_order f z)))
            <= C * (log K + (&m + &1) * log(t + &5 / &2))`,
  X_CHOOSE_THEN `C:real` (LABEL_TAC "W") VK_ZEROS_WINDOW THEN
  EXISTS_TAC `&2 * C` THEN
  REPEAT GEN_TAC THEN INTRO_TAC "adm zh t0 tb bt nz" THEN
  SUBGOAL_THEN
   `!z. f z = Cx(&0) /\ &0 < Re z ==> Re z = &1 / &2 /\ ~(abs(Im z) = b)`
  (LABEL_TAC "half") THENL
   [X_GEN_TAC `z:complex` THEN
    DISCH_THEN(fun th -> STRIP_ASSUME_TAC th THEN
      USE_THEN "zh" (ASSUME_TAC o C MATCH_MP th)) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    REMOVE_THEN "nz" (MP_TAC o SPEC `&1 / &2`) THEN
    CONV_TAC REAL_RAT_REDUCE_CONV THEN
    SUBGOAL_THEN
     `z = Cx(&1 / &2) + ii * Cx b \/ z = Cx(&1 / &2) - ii * Cx b`
    (DISJ_CASES_THEN (SUBST1_TAC o SYM)) THENL
     [REWRITE_TAC[COMPLEX_EQ; RE_ADD; RE_SUB; IM_ADD; IM_SUB; RE_CX; IM_CX;
                  RE_MUL_II; IM_MUL_II] THEN
      ASM_REAL_ARITH_TAC;
      ASM_REWRITE_TAC[];
      ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  REMOVE_THEN "W" (MP_TAC o SPEC_ALL) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(fun th ->
    MP_TAC(SPEC `--(t + &1 / &2)` th) THEN MP_TAC(SPEC `t + &1 / &2` th)) THEN
  REWRITE_TAC[REAL_ABS_NEG] THEN
  SUBGOAL_THEN `abs(t + &1 / &2) + &2 = t + &5 / &2` SUBST1_TAC THENL
   [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN
  DISCH_THEN(fun th -> DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (MP_TAC o CONJ th))) THEN
  MATCH_MP_TAC(REAL_ARITH
   `x <= y /\ y <= x + p + q
    ==> p <= k * l /\ q <= k * l ==> abs(y - x) <= (&2 * k) * l`) THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC SUM_SUBSET_SIMPLE THEN
    REWRITE_TAC[REAL_POS; SUBSET; IN_ELIM_THM] THEN CONJ_TAC THENL
     [MATCH_MP_TAC VK_LD_ZEROS_FINITE THEN
      MAP_EVERY EXISTS_TAC [`m:num`; `K:real`] THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    X_GEN_TAC `z:complex` THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    REMOVE_THEN "half" (MP_TAC o SPEC `z:complex`) THEN
    ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC;
    MATCH_MP_TAC RVM_SUM_SUBSET_UNION THEN
    ASM_REWRITE_TAC[REAL_POS; SUBSET; IN_UNION; IN_ELIM_THM] THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC RVM_ZEROS_FINITE THEN
      MAP_EVERY EXISTS_TAC [`m:num`; `K:real`] THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    X_GEN_TAC `z:complex` THEN STRIP_TAC THEN
    REMOVE_THEN "half" (MP_TAC o SPEC `z:complex`) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    CONV_TAC REAL_RAT_REDUCE_CONV THEN ASM_REAL_ARITH_TAC]);;

(* ------------------------------------------------------------------------- *)
(* The main term M(t) = (t / pi) log(Q t / (2 pi)) - t / pi moves by at most *)
(* (u - t) (log Q + 6 log t) between t and u, for Q >= 1 and                 *)
(* 2 <= t <= u <= t + 1: its derivative at v is log(Q v / (2 pi)) / pi, and  *)
(* log(Q v / (2 pi)) = log Q + log v - log(2 pi), where log Q >= 0 and       *)
(* |log v - log(2 pi)| is at most max(3 log t, 3), as v <= t + 3 and         *)
(* 2 pi <= 2^3 (REAL_MVT_VERY_SIMPLE). As u - t <= 1, it moves by at most    *)
(* log Q + 6 log t (RVM_MAIN_TERM_STEP).                                     *)
(* ------------------------------------------------------------------------- *)

let RVM_MAIN_TERM_SHORT_STEP = prove
 (`!Q t u. &1 <= Q /\ &2 <= t /\ t <= u /\ u <= t + &1
           ==> abs((u / pi * log(Q * u / (&2 * pi)) - u / pi) -
                   (t / pi * log(Q * t / (&2 * pi)) - t / pi))
               <= (u - t) * (log Q + &6 * log t)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `&3 < pi /\ pi < &4` STRIP_ASSUME_TAC THENL
   [MP_TAC PI_APPROX_32 THEN REAL_ARITH_TAC; ALL_TAC] THEN
  MP_TAC(ISPECL
   [`\v. v / pi * log(Q * v / (&2 * pi)) - v / pi`;
    `\v. inv pi * log(Q * v / (&2 * pi))`; `t:real`; `u:real`]
   REAL_MVT_VERY_SIMPLE) THEN
  ASM_REWRITE_TAC[IN_REAL_INTERVAL] THEN
  ANTS_TAC THENL
   [X_GEN_TAC `v:real` THEN STRIP_TAC THEN
    MATCH_MP_TAC HAS_REAL_DERIVATIVE_ATREAL_WITHIN THEN
    REAL_DIFF_TAC THEN CONJ_TAC THENL
     [MATCH_MP_TAC REAL_LT_MUL THEN CONJ_TAC THENL
       [ALL_TAC; MATCH_MP_TAC REAL_LT_DIV] THEN
      ASM_REAL_ARITH_TAC;
      SUBGOAL_THEN `&0 < v /\ &0 < Q` MP_TAC THENL
       [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
      UNDISCH_TAC `&3 < pi` THEN CONV_TAC REAL_FIELD];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `v:real`
   (CONJUNCTS_THEN2 STRIP_ASSUME_TAC SUBST1_TAC)) THEN
  REWRITE_TAC[REAL_ABS_MUL] THEN
  SUBGOAL_THEN
   `abs(inv pi) <= &1 /\
    abs(log(Q * v / (&2 * pi))) <= log Q + &6 * log t /\
    abs(u - t) = u - t`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THENL
     [REWRITE_TAC[REAL_ABS_INV] THEN MATCH_MP_TAC REAL_INV_LE_1 THEN
      ASM_REAL_ARITH_TAC;
      SUBGOAL_THEN `&0 < Q /\ &0 < v /\ &0 < &2 * pi` STRIP_ASSUME_TAC THENL
       [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
      ASM_SIMP_TAC[LOG_MUL; LOG_DIV; REAL_LT_DIV] THEN
      MP_TAC(SPECL [`&1`; `&0`; `0`; `&1`; `t:real`; `v:real`] RVM_ABSORB) THEN
      MP_TAC(SPECL [`&0`; `&1`; `0`; `&1`; `t:real`; `&1`] RVM_ABSORB) THEN
      MP_TAC(SPEC `v:real` LOG_POS) THEN MP_TAC(SPEC `Q:real` LOG_POS) THEN
      MP_TAC(SPEC `&2 * pi` LOG_POS) THEN
      SUBGOAL_THEN `log(&2 * pi) <= &3` MP_TAC THENL
       [TRANS_TAC REAL_LE_TRANS `log(&2 pow 3)` THEN CONJ_TAC THENL
         [MATCH_MP_TAC LOG_MONO_LE_IMP THEN ASM_REAL_ARITH_TAC;
          SIMP_TAC[LOG_POW; REAL_ARITH `&0 < &2`] THEN
          MP_TAC LOG_2_BOUNDS THEN REAL_ARITH_TAC];
        REWRITE_TAC[LOG_1] THEN ASM_REAL_ARITH_TAC];
      ASM_REAL_ARITH_TAC];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  GEN_REWRITE_TAC LAND_CONV [REAL_MUL_SYM] THEN
  MATCH_MP_TAC REAL_LE_LMUL THEN
  CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  TRANS_TAC REAL_LE_TRANS `&1 * (log Q + &6 * log t)` THEN
  CONJ_TAC THENL [ALL_TAC; REAL_ARITH_TAC] THEN
  MATCH_MP_TAC REAL_LE_MUL2 THEN ASM_REWRITE_TAC[REAL_ABS_POS]);;

let RVM_MAIN_TERM_STEP = prove
 (`!Q t u. &1 <= Q /\ &2 <= t /\ t <= u /\ u <= t + &1
           ==> abs((u / pi * log(Q * u / (&2 * pi)) - u / pi) -
                   (t / pi * log(Q * t / (&2 * pi)) - t / pi))
               <= log Q + &6 * log t`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`Q:real`; `t:real`; `u:real`] RVM_MAIN_TERM_SHORT_STEP) THEN
  ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC(REAL_ARITH
   `&0 <= (&1 - d) * l ==> a <= d * l ==> a <= l`) THEN
  MATCH_MP_TAC REAL_LE_MUL THEN
  MP_TAC(SPEC `Q:real` LOG_POS) THEN MP_TAC(SPEC `t:real` LOG_POS) THEN
  ASM_REAL_ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* The zeros of a function with a functional equation, counted. Let f and g  *)
(* be admissible with the same exponent m and the same constant K, with      *)
(* their zeros in the half-plane Re s > 0 on the line Re s = 1/2, and with   *)
(* Dirichlet series for their logarithmic derivatives:                       *)
(*   e/(s - 1) - g'/g(s) = the Dirichlet series of a,   |a(n)| <= Lambda(n), *)
(* for Re s > 1, with a real number e, |e| <= 1, and the same for f with e'  *)
(* and a'. Let them be tied by the functional equation                       *)
(*   exp(A(s)) f(s) = w exp(A(1 - s)) g(1 - s)   for 0 < Re s < 1,           *)
(* where w is not 0, A is holomorphic in the half-plane Re s > 0, and on the *)
(* lines Re s = 9/20 and Re s = 11/20                                        *)
(*   Im A(x + i t) = (t/2) log(Q |t| / (2 pi)) - t/2   up to B,  |t| >= 2,   *)
(* with Q >= 1. Then for every T >= 2 the zeros of f in Re s > 0 with        *)
(* |Im z| <= T, counted with their orders, are                               *)
(*   (T / pi) log(Q T / (2 pi)) - T / pi                                     *)
(*     + O(log K + (m + 1) log T + log Q + B + 1),                           *)
(* with an absolute constant.                                                *)
(*                                                                           *)
(* There is a height b in [T,T + 1] such that f has no zero on the upper and *)
(* on the lower side of the rectangle [9/20,2] x [-b,b] (VK_LD_GOOD_HEIGHT   *)
(* of Extras/von_koch_zeta.ml). At that height 2 pi times the count is the   *)
(* imaginary part of the integral over the left side                         *)
(* (RVM_COUNT_GOOD_HEIGHT), which is 2 b log(Q b / (2 pi)) - 2 b             *)
(* (RVM_LEFT_SIDE), both up to the remainder; so the count at b is the main  *)
(* term at b (RVM_COUNT_NORMALIZE). The zeros between the heights T and b    *)
(* are within the remainder (RVM_COUNT_WINDOW), and the main term moves by   *)
(* at most log Q + 6 log T between T and b (RVM_MAIN_TERM_STEP).             *)
(* ------------------------------------------------------------------------- *)

let RVM_COUNT_GENERAL = prove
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
        (!x t. (x = &9 / &20 \/ x = &11 / &20) /\ &2 <= abs t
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
                    <= C * (log K + (&m + &1) * log T + log Q + B + &1)`,
  X_CHOOSE_THEN `C0:real` (LABEL_TAC "H") VK_LD_GOOD_HEIGHT THEN
  X_CHOOSE_THEN `C1:real` (LABEL_TAC "G") RVM_COUNT_GOOD_HEIGHT THEN
  X_CHOOSE_THEN `C2:real` (LABEL_TAC "L") RVM_LEFT_SIDE THEN
  X_CHOOSE_THEN `C3:real` (LABEL_TAC "W") RVM_COUNT_WINDOW THEN
  EXISTS_TAC `(&3 * abs(C1 + C2) + &3 * abs C3 + &6) + &4` THEN
  REPEAT GEN_TAC THEN
  INTRO_TAC "af ag zf zg an e ds A w fe Q im an2 e2 ds2" THEN
  X_GEN_TAC `t:real` THEN DISCH_TAC THEN
  USE_THEN "af" (STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [vk_admissible]) THEN
  SUBGOAL_THEN `&0 <= B` ASSUME_TAC THENL
   [USE_THEN "im" (MP_TAC o SPECL [`&9 / &20`; `&2`]) THEN
    CONV_TAC REAL_RAT_REDUCE_CONV THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  REMOVE_THEN "H" (MP_TAC o SPEC_ALL) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o SPEC `t:real`) THEN
  ANTS_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `b:real` (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC
     (ASSUME_TAC o GEN `u:real` o
      MATCH_MP (TAUT `(p ==> a /\ b /\ c) ==> p ==> a /\ b`) o
      SPEC `u:real`)))) THEN
  REMOVE_THEN "L" (MP_TAC o SPEC_ALL) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SPEC `b:real`) THEN
  ANTS_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  REMOVE_THEN "G" (MP_TAC o SPECL
   [`m:num`; `K:real`; `f:complex->complex`; `e':real`; `a':num->complex`;
    `b:real`]) THEN
  ASM_REWRITE_TAC[] THEN
  ANTS_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  REWRITE_TAC[IMP_IMP] THEN
  DISCH_THEN(MP_TAC o MATCH_MP RVM_COUNT_NORMALIZE) THEN
  REMOVE_THEN "W" (MP_TAC o SPEC_ALL) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  MP_TAC(SPECL [`Q:real`; `t:real`; `b:real`] RVM_MAIN_TERM_STEP) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  MATCH_MP_TAC(REAL_ARITH
   `w + s + e <= r
    ==> abs(mb - mt) <= s ==> abs(nb - nt) <= w ==> abs(nb - mb) <= e
        ==> abs(nt - mt) <= r`) THEN
  SUBGOAL_THEN
   `&0 <= log Q /\ &0 <= log t /\ log t <= log K + (&m + &1) * log t`
  STRIP_ASSUME_TAC THENL
   [MP_TAC(SPEC `Q:real` LOG_POS) THEN MP_TAC(SPEC `K:real` LOG_POS) THEN
    MP_TAC(SPEC `t:real` LOG_POS) THEN
    MP_TAC(SPECL [`&m`; `log t`] REAL_LE_MUL) THEN
    REWRITE_TAC[REAL_POS] THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(SPECL [`C1 + C2:real`; `&0`; `m:num`; `K:real`; `t:real`; `b:real`]
    RVM_ABSORB) THEN
  MP_TAC(SPECL [`C3:real`; `&0`; `m:num`; `K:real`; `t:real`; `t + &5 / &2`]
    RVM_ABSORB) THEN
  MP_TAC(SPECL [`&3 * abs(C1 + C2) + &3 * abs C3 + &6`; `log Q + B + &1`]
    REAL_LE_MUL) THEN
  REPEAT(ANTS_TAC THENL [ASM_REAL_ARITH_TAC; DISCH_TAC]) THEN
  ASM_REAL_ARITH_TAC);;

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
(* The order by derivatives. Let f be admissible, and let f = q g on an open *)
(* connected set u, where q and g are holomorphic on u, q has no zero there  *)
(* and g is not identically 0. Then at every point z of u the order of f at  *)
(* z (the limit of (w - z) f'(w) / f(w) at z: VK_ORDER of                    *)
(* Extras/von_koch_zeta.ml) is the least k such that the k-th derivative of  *)
(* g at z is not 0. Such a k exists (HOLOMORPHIC_FUN_EQ_0_ON_CONNECTED). If  *)
(* k = 0, the point z is no zero of g nor of f, and the order is 0.          *)
(* Otherwise g(z) = 0 and g(w) = (w - z)^k g1(w) near z with g1 without zero *)
(* there (HOLOMORPHIC_FACTOR_ORDER_OF_ZERO), so that                         *)
(* f(w) = (w - z)^k q(w) g1(w), and RVM_ORDER_FACTOR gives the limit k.      *)
(* ------------------------------------------------------------------------- *)

let RVM_ORDER_MINIMAL = prove
 (`!m K f g q u z.
        vk_admissible m K f /\ open u /\ connected u /\ z IN u /\
        g holomorphic_on u /\ q holomorphic_on u /\
        (?w. w IN u /\ ~(g w = Cx(&0))) /\
        (!w. w IN u ==> ~(q w = Cx(&0)) /\ f w = q w * g w)
        ==> vk_order f z =
            minimal k. ~(higher_complex_derivative k g z = Cx(&0))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ABBREV_TAC
   `n = minimal k. ~(higher_complex_derivative k g z = Cx(&0))` THEN
  MP_TAC(SPEC `\k. ~(higher_complex_derivative k g z = Cx(&0))` MINIMAL) THEN
  ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC(TAUT `p /\ (q ==> r) ==> (p <=> q) ==> r`) THEN CONJ_TAC THENL
   [REWRITE_TAC[GSYM NOT_FORALL_THM] THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`g:complex->complex`; `u:complex->bool`; `z:complex`]
      HOLOMORPHIC_FUN_EQ_0_ON_CONNECTED) THEN
    ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[];
    ALL_TAC] THEN
  STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o SPEC `z:complex` o MATCH_MP VK_ORDER) THEN
  DISCH_THEN(X_CHOOSE_THEN `d:real` STRIP_ASSUME_TAC) THEN
  ASM_CASES_TAC `n = 0` THENL
   [UNDISCH_TAC `~(higher_complex_derivative n g z = Cx(&0))` THEN
    ASM_REWRITE_TAC[higher_complex_derivative] THEN DISCH_TAC THEN
    ASM_SIMP_TAC[COMPLEX_ENTIRE];
    ALL_TAC] THEN
  SUBGOAL_THEN `0 < n /\ (g:complex->complex) z = Cx(&0)`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `0`) THEN
    REWRITE_TAC[higher_complex_derivative] THEN DISCH_THEN MATCH_MP_TAC THEN
    ASM_ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(ISPECL [`g:complex->complex`; `u:complex->bool`; `n:num`]
    HOLOMORPHIC_FACTOR_ORDER_OF_ZERO) THEN
  ASM_SIMP_TAC[COMPLEX_SUB_RZERO] THEN
  DISCH_THEN(X_CHOOSE_THEN `g1:complex->complex`
   (X_CHOOSE_THEN `r:real` STRIP_ASSUME_TAC)) THEN
  MP_TAC(ISPECL
   [`f:complex->complex`; `\w. (q:complex->complex) w * g1 w`;
    `ball(z:complex,r) INTER u`; `z:complex`; `n:num`]
   RVM_ORDER_FACTOR) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[OPEN_INTER; OPEN_BALL; IN_INTER; CENTRE_IN_BALL;
                 COMPLEX_ENTIRE] THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC HOLOMORPHIC_ON_MUL THEN CONJ_TAC THEN
      MATCH_MP_TAC HOLOMORPHIC_ON_SUBSET THENL
       [EXISTS_TAC `u:complex->bool`; EXISTS_TAC `ball(z:complex,r)`] THEN
      ASM_REWRITE_TAC[ETA_AX; INTER_SUBSET];
      REPEAT STRIP_TAC THEN CONV_TAC COMPLEX_RING];
    DISCH_TAC] THEN
  MP_TAC(ISPECL
   [`at (z:complex)`;
    `\w. (w - z) * complex_derivative f w / f w`;
    `Cx(&(vk_order f z))`; `Cx(&n)`] LIM_UNIQUE) THEN
  ASM_REWRITE_TAC[TRIVIAL_LIMIT_AT; CX_INJ; REAL_OF_NUM_EQ]);;

(* ------------------------------------------------------------------------- *)
(* For an admissible f, at every point z, the order of f at z is the least k *)
(* such that the k-th derivative of f at z is not 0: RVM_ORDER_MINIMAL with  *)
(* q = 1 on the whole plane, where f is not identically 0, as                *)
(* |f(2)| >= 1/4.                                                            *)
(* ------------------------------------------------------------------------- *)

let RVM_ORDER_ENTIRE = prove
 (`!m K f z.
        vk_admissible m K f
        ==> vk_order f z =
            minimal k. ~(higher_complex_derivative k f z = Cx(&0))`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC RVM_ORDER_MINIMAL THEN
  MAP_EVERY EXISTS_TAC
   [`m:num`; `K:real`; `\w:complex. Cx(&1)`; `(:complex)`] THEN
  ASM_REWRITE_TAC[OPEN_UNIV; CONNECTED_UNIV; IN_UNIV; HOLOMORPHIC_ON_CONST;
                  COMPLEX_MUL_LID; CX_INJ; REAL_OF_NUM_EQ; ARITH_EQ] THEN
  FIRST_X_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [vk_admissible]) THEN
  ASM_REWRITE_TAC[] THEN EXISTS_TAC `Cx(&2) + ii * Cx(&0)` THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `&0`) THEN
  DISCH_THEN(fun th -> DISCH_THEN(fun th' ->
    MP_TAC th THEN REWRITE_TAC[th'; COMPLEX_NORM_0])) THEN
  REAL_ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* The third section: the Riemann zeta function, as the case f = g = Z of    *)
(* the theorem, with Z(s) = (s - 1) zeta(s). The functional equation in the  *)
(* form for Z: in the half-plane Re s > 0 Riemann's function xi is the       *)
(* factor G(s) = (s/2) pi^(-s/2) Gamma(s/2) times Z(s) (RIEMANN_XI_RE_POS of *)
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
(* The zeros of Z come in conjugate pairs with equal orders                  *)
(* (RH_PRIMES_ZETA_XI_CNJ, RH_PRIMES_ZETA_ORDER_CNJ), and a real zero in the *)
(* half-plane Re s > 0 can only be the point 1/2 (the Riemann hypothesis).   *)
(* So for a condition P on the heights that finitely many zeros z of Z in    *)
(* Re s > 0 meet with |Im z|, the sum of their orders is twice the sum over  *)
(* those of them with Im z > 0, up to the order of Z at 1/2. With the        *)
(* condition y <= b: the zeros with |Im z| <= b against those with           *)
(* 0 < Im z <= b.                                                            *)
(* ------------------------------------------------------------------------- *)

let RVM_COUNT_SYMMETRIC = prove
 (`!P. FINITE {z | rh_zeta_continuation z = Cx(&0) /\ &0 < Re z /\
                   P(abs(Im z))}
       ==> abs(sum {z | rh_zeta_continuation z = Cx(&0) /\ &0 < Re z /\
                        P(abs(Im z))}
                   (\z. &(rh_primes_zeta_order z)) -
               &2 * sum {z | rh_zeta_continuation z = Cx(&0) /\ &0 < Re z /\
                             &0 < Im z /\ P(Im z)}
                        (\z. &(rh_primes_zeta_order z)))
           <= &(rh_primes_zeta_order(Cx(&1 / &2)))`,
  GEN_TAC THEN
  SUBGOAL_THEN
   `{z | rh_zeta_continuation z = Cx(&0) /\ &0 < Re z /\
         &0 < Im z /\ P(Im z)} =
    {z | z IN {z | rh_zeta_continuation z = Cx(&0) /\ &0 < Re z /\
                   P(abs(Im z))} /\
         &0 < Im z}`
  SUBST1_TAC THENL
   [REWRITE_TAC[EXTENSION; IN_ELIM_THM] THEN X_GEN_TAC `z:complex` THEN
    ASM_CASES_TAC `&0 < Im z` THEN
    ASM_SIMP_TAC[REAL_ARITH `&0 < y ==> abs y = y`] THEN CONV_TAC TAUT;
    ALL_TAC] THEN
  ABBREV_TAC
   `s = {z | rh_zeta_continuation z = Cx(&0) /\ &0 < Re z /\
             P(abs(Im z))}` THEN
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
(* The hypotheses of the count for f = g = Z. The function Z is admissible   *)
(* with m = 2 and K = 12 (VK_XI_ADMISSIBLE), its zeros in Re s > 0 lie on    *)
(* the line Re s = 1/2 (VK_XI_ZERO_HALF, the Riemann hypothesis), and        *)
(* 1/(s - 1) - Z'/Z(s) is the Dirichlet series of the von Mangoldt function  *)
(* (VK_XI_LD_DSERIES of Extras/von_koch_contour.ml), whose values are not    *)
(* negative; the logarithm A = rvm_gamma_log of the factor G is holomorphic  *)
(* in the half-plane Re s > 0, and with it the functional equation           *)
(* RVM_XI_REFLECT reads exp(A(s)) Z(s) = exp(A(1 - s)) Z(1 - s) in the strip *)
(* 0 < Re s < 1 (RVM_GAMMA_LOG_EXP). These are the hypotheses of             *)
(* RVM_COUNT_GENERAL for f = g = Z with m = 2, K = 12, e = e' = 1,           *)
(* a = a' = Lambda, w = 1 and Q = 1, but for the one on the imaginary part   *)
(* of A, which is RVM_GAMMA_LOG_IM.                                          *)
(* ------------------------------------------------------------------------- *)

let RVM_ZETA_HYPOTHESES = prove
 (`vk_admissible 2 (&12) rh_zeta_continuation /\
   (!s. rh_zeta_continuation s = Cx(&0) /\ &0 < Re s ==> Re s = &1 / &2) /\
   (!n. 1 <= n ==> norm(Cx(mangoldt n)) <= mangoldt n) /\
   (!s. &1 < Re s
        ==> Cx(&1) / (s - Cx(&1)) -
            complex_derivative rh_zeta_continuation s /
            rh_zeta_continuation s =
            dseries (\n. Cx(mangoldt n)) s) /\
   rvm_gamma_log holomorphic_on {s | Re s > &0} /\
   (!s. &0 < Re s /\ Re s < &1
        ==> cexp(rvm_gamma_log s) * rh_zeta_continuation s =
            cexp(rvm_gamma_log(Cx(&1) - s)) *
            rh_zeta_continuation(Cx(&1) - s))`,
  REWRITE_TAC[VK_XI_ADMISSIBLE; VK_XI_ZERO_HALF; VK_XI_LD_DSERIES;
              RVM_GAMMA_LOG_HOLOMORPHIC; COMPLEX_NORM_CX; MANGOLDT_POS_LE;
              REAL_ARITH `abs x <= x <=> &0 <= x`] THEN
  X_GEN_TAC `s:complex` THEN STRIP_TAC THEN
  MP_TAC(SPEC `s:complex` RVM_XI_REFLECT) THEN
  MP_TAC(SPEC `s:complex` RVM_GAMMA_LOG_EXP) THEN
  MP_TAC(SPEC `Cx(&1) - s` RVM_GAMMA_LOG_EXP) THEN
  ASM_REWRITE_TAC[RE_SUB; RE_CX; REAL_SUB_LT] THEN
  DISCH_THEN SUBST1_TAC THEN DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[GSYM COMPLEX_MUL_ASSOC]);;

(* ------------------------------------------------------------------------- *)
(* The count for every T >= 2, for the zeros of Z in the half-plane          *)
(* Re s > 0 with 0 < Im z <= T. By RVM_ZETA_HYPOTHESES and RVM_GAMMA_LOG_IM, *)
(* RVM_COUNT_GENERAL applies with f = g = Z, w = 1, Q = 1 and the logarithm  *)
(* A = rvm_gamma_log of the factor G: the zeros with |Im z| <= T, counted    *)
(* with their orders, are (T / pi) log(T / (2 pi)) - T / pi + O(log T). By   *)
(* RVM_COUNT_SYMMETRIC this is twice the count of the zeros with             *)
(* 0 < Im z <= T, up to the order of Z at 1/2.                               *)
(* ------------------------------------------------------------------------- *)

let RVM_COUNT_ZETA = prove
 (`?C. !T. &2 <= T
           ==> abs(sum {z | rh_zeta_continuation z = Cx(&0) /\ &0 < Re z /\
                            &0 < Im z /\ Im z <= T}
                       (\z. &(rh_primes_zeta_order z)) -
                   (T / (&2 * pi) * log(T / (&2 * pi)) - T / (&2 * pi)))
               <= C * log T`,
  X_CHOOSE_THEN `C1:real` (LABEL_TAC "G") RVM_COUNT_GENERAL THEN
  X_CHOOSE_THEN `C2:real` (LABEL_TAC "A") RVM_GAMMA_LOG_IM THEN
  EXISTS_TAC
   `&3 * abs(&3 * C1) +
    &2 * abs(C1 * (log(&12) + C2 + &1) +
             &(rh_primes_zeta_order(Cx(&1 / &2))))` THEN
  X_GEN_TAC `t:real` THEN DISCH_TAC THEN
  REMOVE_THEN "G" (MP_TAC o ISPECL
   [`2`; `&12`; `rh_zeta_continuation`; `rh_zeta_continuation`; `&1`;
    `\n. Cx(mangoldt n)`; `&1`; `\n. Cx(mangoldt n)`; `rvm_gamma_log`;
    `Cx(&1)`; `&1`; `C2:real`]) THEN
  REWRITE_TAC[RVM_ZETA_HYPOTHESES; REAL_ABS_NUM; REAL_LE_REFL; CX_INJ;
              REAL_OF_NUM_EQ; ARITH_EQ; COMPLEX_MUL_LID; REAL_MUL_LID;
              LOG_1; GSYM VK_XI_ORDER] THEN
  ANTS_TAC THENL
   [REPEAT STRIP_TAC THEN REMOVE_THEN "A" MATCH_MP_TAC THEN
    ASM_REAL_ARITH_TAC;
    DISCH_THEN(MP_TAC o SPEC `t:real`)] THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPEC `\y:real. y <= t` RVM_COUNT_SYMMETRIC) THEN REWRITE_TAC[] THEN
  ANTS_TAC THENL
   [MATCH_MP_TAC RVM_ZEROS_FINITE THEN MAP_EVERY EXISTS_TAC [`2`; `&12`] THEN
    REWRITE_TAC[VK_XI_ADMISSIBLE; VK_XI_ZERO_HALF];
    ALL_TAC] THEN
  MP_TAC(SPECL
   [`&3 * C1`;
    `C1 * (log(&12) + C2 + &1) + &(rh_primes_zeta_order(Cx(&1 / &2)))`;
    `0`; `&1`; `t:real`; `t:real`] RVM_ABSORB) THEN
  REWRITE_TAC[LOG_1] THEN
  ANTS_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `t / (&2 * pi) = t / pi / &2` SUBST1_TAC THENL
   [REWRITE_TAC[real_div; REAL_INV_MUL] THEN REAL_ARITH_TAC; ALL_TAC] THEN
  REAL_ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* At every point z other than 1 the order rh_primes_zeta_order z of Z at z  *)
(* (the limit of (w - z) Z'(w) / Z(w) at z) is the least k such that the     *)
(* k-th derivative of zeta at z is not 0: RVM_ORDER_MINIMAL on the plane     *)
(* without the point 1, which is connected, where Z(w) = (w - 1) zeta(w)     *)
(* and zeta is holomorphic and not identically 0.                            *)
(* ------------------------------------------------------------------------- *)

let RVM_ORDER_DERIVATIVE = prove
 (`!z. ~(z = Cx(&1))
       ==> rh_primes_zeta_order z =
           minimal k. ~(higher_complex_derivative k riemann_zeta z = Cx(&0))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[VK_XI_ORDER] THEN
  MATCH_MP_TAC RVM_ORDER_MINIMAL THEN
  MAP_EVERY EXISTS_TAC
   [`2`; `&12`; `\w. w - Cx(&1)`; `(:complex) DELETE Cx(&1)`] THEN
  ASM_SIMP_TAC[VK_XI_ADMISSIBLE; OPEN_DELETE; OPEN_UNIV;
               CONNECTED_OPEN_DELETE; CONNECTED_UNIV; DIMINDEX_2; LE_REFL;
               HOLOMORPHIC_ON_RIEMANN_ZETA; IN_DELETE; IN_UNIV;
               COMPLEX_SUB_0; HOLOMORPHIC_ON_SUB; HOLOMORPHIC_ON_ID;
               HOLOMORPHIC_ON_CONST] THEN
  CONJ_TAC THENL
   [EXISTS_TAC `Cx(&2)` THEN REWRITE_TAC[CX_INJ] THEN
    CONV_TAC REAL_RAT_REDUCE_CONV THEN
    MATCH_MP_TAC RIEMANN_ZETA_NONZERO_RE_GT_1 THEN REWRITE_TAC[RE_CX] THEN
    REAL_ARITH_TAC;
    REWRITE_TAC[rh_zeta_continuation] THEN CONV_TAC COMPLEX_FIELD]);;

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
(* The sums of the two theorems. The sum, over the zeros z of zeta in the    *)
(* critical strip with 0 < Im z <= t, of the least k such that the k-th      *)
(* derivative of zeta at z is not 0 is the sum of the orders of Z over the   *)
(* zeros of Z in the half-plane Re s > 0 with 0 < Im z <= t (RVM_ZERO_STRIP, *)
(* RVM_ORDER_DERIVATIVE: no such z is the point 1).                          *)
(* ------------------------------------------------------------------------- *)

let RVM_ZETA_STRIP_SUM = prove
 (`!t. sum {z | riemann_zeta z = Cx(&0) /\ &0 < Re z /\ Re z < &1 /\
                &0 < Im z /\ Im z <= t}
           (\z. &(minimal k. ~(higher_complex_derivative k
                                 riemann_zeta z = Cx(&0)))) =
       sum {z | rh_zeta_continuation z = Cx(&0) /\ &0 < Re z /\
                &0 < Im z /\ Im z <= t}
           (\z. &(rh_primes_zeta_order z))`,
  GEN_TAC THEN REWRITE_TAC[RVM_ZERO_STRIP] THEN
  MATCH_MP_TAC SUM_EQ THEN REWRITE_TAC[IN_ELIM_THM] THEN
  X_GEN_TAC `z:complex` THEN DISCH_TAC THEN AP_TERM_TAC THEN
  CONV_TAC SYM_CONV THEN MATCH_MP_TAC RVM_ORDER_DERIVATIVE THEN
  DISCH_THEN SUBST_ALL_TAC THEN POP_ASSUM MP_TAC THEN
  REWRITE_TAC[IM_CX; REAL_LT_REFL]);;

(* ------------------------------------------------------------------------- *)
(* The same sum over the ordinates t in (0,b] of the zeros 1/2 + i t on the  *)
(* critical line: by the Riemann hypothesis (RH_MAIN_RIEMANN_HYPOTHESIS)     *)
(* these are all the zeros of the strip with 0 < Im z <= b, and              *)
(* t |-> 1/2 + i t is injective (SUM_IMAGE).                                 *)
(* ------------------------------------------------------------------------- *)

let RVM_ZETA_LINE_SUM = prove
 (`!b. sum {t | &0 < t /\ t <= b /\
                riemann_zeta(Cx(&1 / &2) + ii * Cx t) = Cx(&0)}
           (\t. &(minimal k. ~(higher_complex_derivative k
                                 riemann_zeta
                                 (Cx(&1 / &2) + ii * Cx t) =
                               Cx(&0)))) =
       sum {z | riemann_zeta z = Cx(&0) /\ &0 < Re z /\ Re z < &1 /\
                &0 < Im z /\ Im z <= b}
           (\z. &(minimal k. ~(higher_complex_derivative k
                                 riemann_zeta z = Cx(&0))))`,
  GEN_TAC THEN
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

(* ------------------------------------------------------------------------- *)
(* The Riemann-von Mangoldt formula: the number N(T) of the zeros of zeta in *)
(* the critical strip with 0 < Im z <= T, each counted with its order, is    *)
(* (T / (2 pi)) log(T / (2 pi)) - T / (2 pi) + O(log T): RVM_COUNT_ZETA with *)
(* the sum written as in RVM_ZETA_STRIP_SUM.                                 *)
(* ------------------------------------------------------------------------- *)

let RIEMANN_VON_MANGOLDT = prove
 (`?C. !T. &2 <= T
           ==> abs(sum {z | riemann_zeta z = Cx(&0) /\ &0 < Re z /\
                            Re z < &1 /\ &0 < Im z /\ Im z <= T}
                       (\z. &(minimal k. ~(higher_complex_derivative k
                                             riemann_zeta z = Cx(&0)))) -
                   (T / (&2 * pi) * log(T / (&2 * pi)) - T / (&2 * pi)))
               <= C * log T`,
  REWRITE_TAC[RVM_ZETA_STRIP_SUM; RVM_COUNT_ZETA]);;

(* ------------------------------------------------------------------------- *)
(* The same for the zeros 1/2 + i t on the critical line, 0 < t <= T: the    *)
(* sum is that of the first theorem (RVM_ZETA_LINE_SUM).                     *)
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
  REWRITE_TAC[RVM_ZETA_LINE_SUM; RIEMANN_VON_MANGOLDT]);;

prioritize_real();;
prioritize_num();;
