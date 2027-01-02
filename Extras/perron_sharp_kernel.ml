(* ========================================================================= *)
(* Perron's formula with a sharp cut, from HOL Light's library alone: the    *)
(* integral of y^s / s over the segment from c - i T to c + i T is 2 pi i    *)
(* for y > 1 and 0 for y < 1, up to 8 y^c / (T |log y|); a Dirichlet series  *)
(* integrated term by term against this kernel; and the formula for a        *)
(* sequence bounded by the von Mangoldt function.                            *)
(*                                                                           *)
(*   PERRON_SHARP_KERNEL                                                     *)
(*     |- !y c T. &0 < y /\ ~(y = &1) /\ &0 < c /\ c <= &2 /\ &4 <= T        *)
(*                ==> norm(path_integral                                     *)
(*                          (linepath(Cx c - ii * Cx T,Cx c + ii * Cx T))    *)
(*                          (\s. Cx y cpow s / s) -                          *)
(*                         (if &1 < y then Cx(&2) * Cx pi * ii               *)
(*                          else Cx(&0)))                                    *)
(*                    <= &8 * y rpow c / (T * abs(log y))                    *)
(*   PERRON_SHARP_KERNEL_GE1                                                 *)
(*     |- !y c T. &1 <= y /\ &0 < c /\ &2 * c <= T                           *)
(*                ==> norm(path_integral                                     *)
(*                          (linepath(Cx c - ii * Cx T,Cx c + ii * Cx T))    *)
(*                          (\s. Cx y cpow s / s) - Cx(&2) * Cx pi * ii)     *)
(*                    <= &8 * y rpow c / max (&1) (T * abs(log y))           *)
(*   PERRON_SHARP_KERNEL_LE1                                                 *)
(*     |- !y c T. &0 < y /\ y <= &1 /\ &0 < c /\ &2 * c <= T                 *)
(*                ==> norm(path_integral                                     *)
(*                          (linepath(Cx c - ii * Cx T,Cx c + ii * Cx T))    *)
(*                          (\s. Cx y cpow s / s))                           *)
(*                    <= &8 * y rpow c / max (&1) (T * abs(log y))           *)
(*   PERRON_SHARP_SERIES                                                     *)
(*     |- !a B k x c T S.                                                    *)
(*            (!n. 1 <= n ==> norm(a n) <= B * (&1 + log(&n)) pow k) /\      *)
(*            &0 < x /\ &1 < c /\ &2 * c <= T /\                             *)
(*            (!N. sum(1..N) (\n. norm(a n) * (x / &n) rpow c /              *)
(*                                max (&1) (T * abs(log(x / &n)))) <= S)     *)
(*            ==> norm(path_integral                                         *)
(*                      (linepath(Cx c - ii * Cx T,Cx c + ii * Cx T))        *)
(*                      (\s. dseries a s * Cx x cpow s / s) -                *)
(*                     Cx(&2) * Cx pi * ii *                                 *)
(*                     vsum {n | 1 <= n /\ &n <= x} a)                       *)
(*                <= &8 * S                                                  *)
(*   PERRON_SHARP_MANGOLDT                                                   *)
(*     |- ?C. !a x c T.                                                      *)
(*            (!n. 1 <= n ==> norm(a n) <= mangoldt n) /\                    *)
(*            &2 <= x /\ &1 < c /\ c <= &2 /\ &2 * c <= T                    *)
(*            ==> norm(path_integral                                         *)
(*                      (linepath(Cx c - ii * Cx T,Cx c + ii * Cx T))        *)
(*                      (\s. dseries a s * Cx x cpow s / s) -                *)
(*                     Cx(&2) * Cx pi * ii *                                 *)
(*                     vsum {n | 1 <= n /\ &n <= x} a)                       *)
(*                <= C * (x rpow c / ((c - &1) * T) +                        *)
(*                        x * log x pow 2 / T + log x)                       *)
(*                                                                           *)
(* In the usual notation: let c > 0 and T >= 2 c, and for y > 0 let I(y) be  *)
(* the integral of y^s / s over the vertical segment from c - i T to         *)
(* c + i T. Then                                                             *)
(*   |I(y) - 2 pi i| <= 8 y^c min(1, 1 / (T log y))       for y >= 1,        *)
(*   |I(y)| <= 8 y^c min(1, 1 / (T |log y|))              for 0 < y <= 1,    *)
(* where the minimum is 1 at y = 1 (there both hold). Let A(s) be the sum    *)
(* of the a(n) / n^s over n >= 1, a Dirichlet series with                    *)
(* |a(n)| <= B (1 + log n)^k. For x > 0, c > 1 and T >= 2 c the integral of  *)
(* A(s) x^s / s over the same segment is 2 pi i times the sum of the a(n)    *)
(* over the n <= x, up to 8 times the sum over all n >= 1 of                 *)
(*   |a(n)| (x / n)^c min(1, 1 / (T |log(x / n)|)).                          *)
(* If |a(n)| <= Lambda(n), the von Mangoldt function, and x >= 2,            *)
(* 1 < c <= 2, then this error is at most                                    *)
(*   C (x^c / ((c - 1) T) + x log^2 x / T + log x)                           *)
(* with an absolute constant C. On the line c = 1 + 1 / log x, where         *)
(* x^c = e x and 1 / (c - 1) = log x, that is O(x log^2 x / T + log x): the  *)
(* truncated formula for psi(x), the sum of Lambda(n) over the n <= x, from  *)
(* which the explicit formula for psi(x) with a cut at the height T starts.  *)
(* The formula goes back to O. Perron (1908); for the lemma on I(y) and the  *)
(* formula for psi(x) see H. Davenport, Multiplicative number theory,        *)
(* chapter 17. No hypothesis is used, and this file needs HOL Light's        *)
(* library alone: its load reads no other proof of this repository.          *)
(* Sieve/perron.ml of HOL Light has the formula for the kernel               *)
(* y^s / (s (s + 1)), whose integral over the whole line converges           *)
(* absolutely, with the error 32 y^c / T (PERRON_KERNEL, PERRON_SERIES);     *)
(* that kernel gives the sum of the a(n) (1 - n / x). The sharp cut, the     *)
(* weight 1 for n <= x and 0 for n > x, needs the kernel y^s / s, and its    *)
(* error depends on the distance of y from 1. In the statements:             *)
(*                                                                           *)
(* - y, c, T, x, B and S are real numbers, s is a complex number, n, N       *)
(*   and k are natural numbers, and & embeds the natural numbers in the      *)
(*   real numbers. Cx embeds the real numbers in the complex numbers and ii  *)
(*   is the imaginary unit. linepath(a,b) is the segment from a to b as a    *)
(*   path and path_integral the integral along a path                        *)
(*   (Multivariate/cauchy.ml).                                               *)
(* - Cx y cpow s is y^s = exp(s log y) for y > 0, and y rpow c is the power  *)
(*   of a real number with a real exponent.                                  *)
(* - max (&1) (T * abs(log y)) in a denominator gives the bound 8 y^c at     *)
(*   y = 1 and near it, with no division by 0. PERRON_SHARP_KERNEL is the    *)
(*   common statement of the two cases for y /= 1, with the bound that is    *)
(*   usually written.                                                        *)
(* - dseries a s is the sum of the a(n) / n^s over n >= 1                    *)
(*   (Sieve/dseries.ml); under the bound B (1 + log n)^k for the             *)
(*   coefficients the series converges absolutely for Re s > 1               *)
(*   (DSERIES_SUMS_ABS there). vsum is a finite sum of complex numbers.      *)
(* - In PERRON_SHARP_SERIES the number S bounds the partial sums of the      *)
(*   series of the errors of the terms, as in PERRON_SERIES of               *)
(*   Sieve/perron.ml. A term with n = x, if x is a natural number, is        *)
(*   counted in full; its integral is neither 2 pi i nor 0, but within 8     *)
(*   of both.                                                                *)
(* - mangoldt is the von Mangoldt function of Examples/mangoldt.ml. The      *)
(*   sequence a of PERRON_SHARP_MANGOLDT is any sequence of complex numbers  *)
(*   with |a(n)| <= Lambda(n), so that the theorem serves for Lambda(n)      *)
(*   times a character as well.                                              *)
(* - The constant 8 and the condition T >= 2 c come from the triangles of    *)
(*   the proof and are not the best ones. The constant C is only said to     *)
(*   exist (the proof gives 768).                                            *)
(*                                                                           *)
(* The route. Let 0 < 2 c <= T.                                              *)
(* (a) If the integrand of a path integral over the segment from p to q,     *)
(*     times the length |q - p|, is at most K exp(-m u) at the point of      *)
(*     parameter u, with m >= 0, then the integral is at most K / max(1,m)   *)
(*     in absolute value (PERRON_SHARP_DECAY): the integral of K exp(-m u)   *)
(*     over [0,1] is K (1 - exp(-m)) / m for m > 0.                          *)
(* (b) On the segment from c + i T or c - i T to the real point c - k,       *)
(*     where |k| = T and k log y >= 0, the point s of parameter u has        *)
(*     Re s = c - u k and |s| >= T / (2 sqrt 2), and the segment has the     *)
(*     length sqrt 2 T. So |y^s / s| times the length is at most             *)
(*     4 y^c exp(-u T |log y|) there, and by (a) the integral of y^s / s     *)
(*     over the segment is at most 4 y^c / max(1, T |log y|)                 *)
(*     (PERRON_SHARP_SIDE).                                                  *)
(* (c) For y >= 1 take k = T. The triangle with the corners c - i T,         *)
(*     c + i T and c - T winds once around 0 (TRIANGLE_WINDING_LEFT of       *)
(*     Sieve/perron.ml), and Cauchy's integral formula for the entire        *)
(*     function y^s gives 2 pi i for the integral of y^s / s around it       *)
(*     (PERRON_SHARP_KERNEL_GE1). For 0 < y <= 1 take k = -T. The triangle   *)
(*     with the corners c - i T, c + i T and c + T lies in the half-plane    *)
(*     Re s > 0, where y^s / s is holomorphic, and the integral around it    *)
(*     is 0 (PERRON_SHARP_KERNEL_LE1). In both cases the two slanting        *)
(*     sides are bounded by (b) (PERRON_SHARP_TRIANGLE).                     *)
(* (d) For c > 1 the partial sums of the Dirichlet series converge           *)
(*     uniformly on the line Re s = c (DSERIES_UNIFORM_TAIL of               *)
(*     Sieve/perron.ml). So for a kernel g that is continuous on the         *)
(*     segment, the integral of A(s) g(s) over it is the limit of the sums   *)
(*     over n <= N of a(n) times the integral of g(s) / n^s                  *)
(*     (PERRON_SHARP_TERMWISE). For g(s) = x^s / s that integral is          *)
(*     I(x / n) (PERRON_SHARP_CPOW_DIV), and (c) gives PERRON_SHARP_SERIES.  *)
(* (e) The sums of the Lambda(n) / n^c over n <= N are at most               *)
(*     18 c / (c - 1) (PERRON_SHARP_MANGOLDT_SERIES): by partial summation   *)
(*     (PERRON_SHARP_ABEL) from Chebyshev's bound psi(n) <= 18 n (PSI_BOUND  *)
(*     of Examples/mangoldt.ml) they are at most 18 times the sums of the    *)
(*     1 / n^c, which are at most 1 + 1 / (c - 1) (SUM_RPOW_TAIL of          *)
(*     Sieve/dseries.ml).                                                    *)
(* (f) Let |a(n)| <= Lambda(n), x >= 2 and 1 < c <= 2. If n <= x / 2 or      *)
(*     n >= 2 x, then |log(x / n)| >= log 2, and the term of the error sum   *)
(*     is at most Lambda(n) (x / n)^c / (T log 2). If x / 2 < n < 2 x, then  *)
(*     Lambda(n) <= log n <= 2 log x, (x / n)^c <= 4 and                     *)
(*     |log(x / n)| >= |x - n| / (2 x) (PERRON_SHARP_LOG_LOWER), and the     *)
(*     term is at most 8 log x min(1, r / |x - n|) with r = 2 x / T          *)
(*     (PERRON_SHARP_MANGOLDT_TERM).                                         *)
(* (g) The sum of min(1, r / |x - n|) over the natural numbers n < 2 x is    *)
(*     at most 2 + 2 r (1 + log x) (PERRON_SHARP_NEAR_SUM). Let m be the     *)
(*     integer part of x. The n < m have |x - n| >= m - n and the n > m + 1  *)
(*     have |x - n| >= n - (m + 1): two sums of r / j over j <= m, each at   *)
(*     most r (1 + log m) (HARMONIC_LE_LOG of Sieve/nt.ml). The numbers m    *)
(*     and m + 1 give at most 1 each.                                        *)
(* (h) By (d) to (g) the error is at most 8 times                            *)
(*       72 x^c / ((c - 1) T) + 16 log x + 32 (x / T) log x (1 + log x),     *)
(*     where 1 / log 2 <= 2 (LOG_2_BOUNDS of Examples/mangoldt.ml) and       *)
(*     1 + log x <= 3 log x were used (PERRON_SHARP_MANGOLDT).               *)
(*                                                                           *)
(* Lemmas:                                                                   *)
(*   PERRON_SHARP_DECAY            a path integral over a segment along      *)
(*                                 which the integrand decays exponentially  *)
(*   PERRON_SHARP_SIDE             the integral of y^s / s over a slanting   *)
(*                                 side of the triangle                      *)
(*   PERRON_SHARP_HOLOMORPHIC      y^s / s is holomorphic in Re s > 0        *)
(*   PERRON_SHARP_TRIANGLE         from the integral around the triangle to  *)
(*                                 the integral over its vertical side       *)
(*   PERRON_SHARP_INTEGRABLE       the integrand A(s) x^s / s is path        *)
(*                                 integrable on the segment, for c > 1      *)
(*   PERRON_SHARP_TERMWISE         a Dirichlet series times a continuous     *)
(*                                 kernel, integrated term by term           *)
(*   PERRON_SHARP_CPOW_DIV         x^s / s / n^s = (x / n)^s / s             *)
(*   PERRON_SHARP_ABEL             if the partial sums of a are at most      *)
(*                                 those of b, the same holds with           *)
(*                                 decreasing weights w(n) >= 0              *)
(*   PERRON_SHARP_MANGOLDT_SERIES  the sums of Lambda(n) / n^c are at most   *)
(*                                 18 c / (c - 1)                            *)
(*   PERRON_SHARP_LOG_LOWER        |log(x / y)| >= |x - y| / (2 x) for       *)
(*                                 0 < y <= 2 x                              *)
(*   PERRON_SHARP_NEAR_SUM         the sum of min(1, r / |x - n|) over the   *)
(*                                 n < 2 x                                   *)
(*   PERRON_SHARP_MANGOLDT_TERM    the two bounds for a term of the error    *)
(*                                 sum                                       *)
(*                                                                           *)
(* Needs, of HOL Light only: Library/floor.ml (FLOOR, FLOOR_POS),            *)
(* Multivariate/transcendentals.ml (cpow, rpow, CEXP_SUB,                    *)
(* CONTINUOUS_ON_CPOW_RIGHT, CPOW_N, CX_LOG, EXP_LOG,                        *)
(* HOLOMORPHIC_ON_CPOW_RIGHT, LOG_1, LOG_DIV, LOG_EXP, LOG_MONO_LE_IMP,      *)
(* LOG_MUL, LOG_POS, NORM_CPOW_REAL, REAL_EXP_0, REAL_EXP_ADD,               *)
(* REAL_EXP_LE_X, REAL_EXP_POS_LE, REAL_EXP_POS_LT, RPOW_DIV, RPOW_LE2,      *)
(* RPOW_MONO_LE, RPOW_NEG, RPOW_ONE, RPOW_POS_LE, RPOW_POW),                 *)
(* Multivariate/realanalysis.ml (REAL_DIFF_TAC, HAS_REAL_INTEGRAL,           *)
(* REAL_FUNDAMENTAL_THEOREM_OF_CALCULUS), Multivariate/cauchy.ml             *)
(* (path_integral, has_path_integral, path_integrable_on,                    *)
(* CAUCHY_INTEGRAL_FORMULA_CONVEX_SIMPLE, CAUCHY_THEOREM_TRIANGLE,           *)
(* HAS_PATH_INTEGRAL_INTEGRABLE, HAS_PATH_INTEGRAL_INTEGRAL,                 *)
(* HAS_PATH_INTEGRAL_JOIN, HAS_PATH_INTEGRAL_LINEPATH,                       *)
(* HAS_PATH_INTEGRAL_REVERSE_LINEPATH, HAS_PATH_INTEGRAL_UNIQUE,             *)
(* PATH_INTEGRABLE_COMPLEX_LMUL, PATH_INTEGRABLE_CONTINUOUS_LINEPATH,        *)
(* PATH_INTEGRABLE_JOIN, PATH_INTEGRAL_COMPLEX_LMUL,                         *)
(* PATH_INTEGRAL_UNIFORM_LIMIT, PATH_INTEGRAL_VSUM, VALID_PATH_JOIN,         *)
(* VALID_PATH_LINEPATH, VECTOR_DERIVATIVE_LINEPATH_AT), Examples/mangoldt.ml *)
(* (mangoldt, LOG_2_BOUNDS, MANGOLDT_POS_LE, PSI_BOUND), Sieve/nt.ml         *)
(* (HARMONIC_LE_LOG, MANGOLDT_LE_LOG), Sieve/dseries.ml (dseries,            *)
(* CPOW_NUM_NZ, HOLOMORPHIC_DSERIES_ABS, HOLOMORPHIC_DSERIES_PARTIAL,        *)
(* RPOW_NEG_EVENTUALLY_LT, RPOW_NUM_MONO, SUM_RPOW_TAIL) and Sieve/perron.ml *)
(* (DSERIES_UNIFORM_TAIL, SEGMENT_GEOM_LEFT, SEGMENT_VERTICAL_LINE,          *)
(* TRIANGLE_WINDING_LEFT); and of the files that these read,                 *)
(* Multivariate/misc.ml (HULL_MINIMAL), Multivariate/metric.ml               *)
(* (ALWAYS_EVENTUALLY, EVENTUALLY_SEQUENTIALLY, TRIVIAL_LIMIT_SEQUENTIALLY), *)
(* Multivariate/vectors.ml (DROP_VEC, LIFT_DROP, LIFT_NUM, NORM_NEG,         *)
(* NORM_POS_LE, NORM_POS_LT, NORM_SUB, VSUM_EQ, VSUM_EQ_NUMSEG,              *)
(* VSUM_NORM_LE, VSUM_RESTRICT_SET, VSUM_SUB), Multivariate/topology.ml      *)
(* (BOUNDED_POS, COMPACT_CONTINUOUS_IMAGE, COMPACT_IMP_BOUNDED,              *)
(* CONTINUOUS_ON_ID, INTERIOR_UNIV, IN_INTERVAL_1, LIM_CONST,                *)
(* LIM_NORM_UBOUND, LIM_SUB), Multivariate/convex.ml (COMPACT_SEGMENT,       *)
(* CONVEX_UNIV), Multivariate/paths.ml (linepath, PATHFINISH_JOIN,           *)
(* PATHFINISH_LINEPATH, PATHSTART_JOIN, PATHSTART_LINEPATH, PATH_IMAGE_JOIN, *)
(* PATH_IMAGE_LINEPATH), Multivariate/integration.ml (integrable_on,         *)
(* INTEGRAL_NORM_BOUND_INTEGRAL, INTEGRAL_UNIQUE),                           *)
(* Multivariate/complex_algebra.ml (complex_div, complex_pow, complex_sub,   *)
(* COMPLEX_CMUL, COMPLEX_MUL_RID, COMPLEX_MUL_RNEG, COMPLEX_MUL_RZERO,       *)
(* COMPLEX_NORM_0, COMPLEX_NORM_DIV, COMPLEX_NORM_MUL, COMPLEX_SQNORM,       *)
(* COMPLEX_SUB_LDISTRIB, COMPLEX_SUB_RDISTRIB, COMPLEX_SUB_RZERO,            *)
(* COMPLEX_VEC_0, CX_INJ, CX_NEG, CX_SUB, IM_ADD, IM_CX, IM_MUL_CX,          *)
(* IM_MUL_II, IM_SUB, REAL_CX, RE_ADD, RE_CX, RE_MUL_CX, RE_MUL_II, RE_SUB,  *)
(* VSUM_COMPLEX_LMUL, VSUM_COMPLEX_RMUL) and Multivariate/canal.ml           *)
(* (CONTINUOUS_ON_COMPLEX_DIV, CONTINUOUS_ON_COMPLEX_MUL,                    *)
(* CONVEX_HALFSPACE_RE_GT, HOLOMORPHIC_ON_DIV, HOLOMORPHIC_ON_ID,            *)
(* HOLOMORPHIC_ON_IMP_CONTINUOUS_ON, HOLOMORPHIC_ON_MUL,                     *)
(* HOLOMORPHIC_ON_SUBSET).                                                   *)
(* Priority: real.                                                           *)
(* ========================================================================= *)

(* This file reads no file of the repository. A file that needs it beside    *)
(* files of the repository names those first: they read the proof of the     *)
(* Riemann hypothesis and with it Multivariate/make_complex.ml of HOL Light, *)
(* which must be read before the files that need parts of it.                *)

type_invention_error := false;;
needs "Library/floor.ml";;
type_invention_error := false;;
needs "Multivariate/transcendentals.ml";;
type_invention_error := false;;
needs "Multivariate/realanalysis.ml";;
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
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* A path integral over a segment along which the integrand decays           *)
(* exponentially.                                                            *)
(*                                                                           *)
(* PERRON_SHARP_DECAY: if the integrand, times the length |q - p| of the     *)
(* segment from p to q, is at most K exp(-m u) at the point of parameter u,  *)
(* with m >= 0, then the integral is at most K / max(1,m) in absolute        *)
(* value. The integral over [0,1] of the parametrized integrand is at most   *)
(* that of the bound (INTEGRAL_NORM_BOUND_INTEGRAL), and K exp(-m u) has     *)
(* the primitive -(K / m) exp(-m u) for m > 0 and K u for m = 0              *)
(* (REAL_FUNDAMENTAL_THEOREM_OF_CALCULUS). So the integral is at most        *)
(* K (1 - exp(-m)) / m for m > 0, where 1 - exp(-m) is at most m and at      *)
(* most 1, and at most K for m = 0. (VK_LINE_INTEGRAL_BOUND of               *)
(* Extras/von_koch_contour.ml is this comparison for any bound with a        *)
(* primitive; that file reads the proof of the Riemann hypothesis, which a   *)
(* file on HOL Light's library alone does not read.)                         *)
(* ------------------------------------------------------------------------- *)

let PERRON_SHARP_DECAY = prove
 (`!f p q i K m.
        (f has_path_integral i) (linepath(p,q)) /\ &0 <= m /\
        (!u. &0 <= u /\ u <= &1
             ==> norm(f(linepath(p,q) (lift u))) * norm(q - p)
                 <= K * exp(--(m * u)))
        ==> norm i <= K / max (&1) m`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `&0 <= K` ASSUME_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o SPEC `&0`) THEN
    REWRITE_TAC[REAL_POS; REAL_LE_REFL; REAL_MUL_RZERO; REAL_NEG_0;
                REAL_EXP_0; REAL_MUL_RID] THEN
    MATCH_MP_TAC(REAL_ARITH `&0 <= a ==> a <= K ==> &0 <= K`) THEN
    SIMP_TAC[REAL_LE_MUL; NORM_POS_LE];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`\u. if m = &0 then K * u else --(K / m) * exp(--(m * u))`;
    `\u. K * exp(--(m * u))`; `&0`; `&1`]
   REAL_FUNDAMENTAL_THEOREM_OF_CALCULUS) THEN
  REWRITE_TAC[REAL_POS] THEN ANTS_TAC THENL
   [X_GEN_TAC `u:real` THEN DISCH_TAC THEN ASM_CASES_TAC `m = &0` THEN
    ASM_REWRITE_TAC[] THEN REAL_DIFF_TAC THEN
    REWRITE_TAC[REAL_MUL_LZERO; REAL_NEG_0; REAL_EXP_0] THEN
    TRY(UNDISCH_TAC `~(m = &0)`) THEN CONV_TAC REAL_FIELD;
    ALL_TAC] THEN
  REWRITE_TAC[HAS_REAL_INTEGRAL; LIFT_NUM] THEN DISCH_TAC THEN
  FIRST_X_ASSUM(ASSUME_TAC o
    GEN_REWRITE_RULE I [HAS_PATH_INTEGRAL_LINEPATH]) THEN
  MP_TAC(ISPECL [`\x. (f:complex->complex)(linepath(p,q) x) * (q - p)`;
                 `lift o (\u. K * exp(--(m * u))) o drop`;
                 `interval[vec 0:real^1,vec 1]`]
        INTEGRAL_NORM_BOUND_INTEGRAL) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [ASM_MESON_TAC[integrable_on];
      ASM_MESON_TAC[integrable_on];
      X_GEN_TAC `x:real^1` THEN
      REWRITE_TAC[IN_INTERVAL_1; DROP_VEC; o_THM; LIFT_DROP;
                  COMPLEX_NORM_MUL] THEN
      STRIP_TAC THEN FIRST_X_ASSUM(MP_TAC o SPEC `drop x`) THEN
      ASM_REWRITE_TAC[LIFT_DROP]];
    ALL_TAC] THEN
  REPEAT(FIRST_X_ASSUM(SUBST1_TAC o MATCH_MP INTEGRAL_UNIQUE)) THEN
  REWRITE_TAC[LIFT_DROP] THEN
  MATCH_MP_TAC(REAL_ARITH `a <= b ==> x <= a ==> x <= b`) THEN
  COND_CASES_TAC THENL
   [ASM_REWRITE_TAC[real_max; REAL_OF_NUM_LE; ARITH] THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 < m` ASSUME_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  REWRITE_TAC[REAL_MUL_RID; REAL_MUL_RZERO; REAL_NEG_0; REAL_EXP_0] THEN
  MP_TAC(SPEC `--m` REAL_EXP_LE_X) THEN MP_TAC(SPEC `--m` REAL_EXP_POS_LT) THEN
  SPEC_TAC(`exp(--m)`,`e:real`) THEN GEN_TAC THEN REPEAT DISCH_TAC THEN
  MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `K * (&1 - e) / m` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC REAL_EQ_IMP_LE THEN UNDISCH_TAC `&0 < m` THEN
    CONV_TAC REAL_FIELD;
    ALL_TAC] THEN
  REWRITE_TAC[real_div] THEN MATCH_MP_TAC REAL_LE_LMUL THEN
  ASM_REWRITE_TAC[GSYM real_div] THEN ASM_SIMP_TAC[REAL_LE_LDIV_EQ] THEN
  REWRITE_TAC[real_max] THEN COND_CASES_TAC THENL
   [ASM_SIMP_TAC[REAL_MUL_LINV; REAL_LT_IMP_NZ] THEN ASM_REAL_ARITH_TAC;
    REWRITE_TAC[REAL_INV_1; REAL_MUL_LID] THEN ASM_REAL_ARITH_TAC]);;

(* ------------------------------------------------------------------------- *)
(* The kernel y^s / s on a slanting side of a triangle.                      *)
(*                                                                           *)
(* PERRON_SHARP_SIDE: the segment from c + i t to the real point c - k,      *)
(* where |t| = |k| >= 2 c > 0 and k log y >= 0: it goes to the left for      *)
(* y >= 1 and to the right for y <= 1, from above or from below. At its      *)
(* point s of parameter u, Re s = c - u k and Im s = (1 - u) t, so that      *)
(* |y^s| = y^c exp(-u |k| |log y|) and                                       *)
(*   8 |s|^2 = 4 (Re s + (1 - u) k)^2 + 4 (k - c)^2 >= 4 (k - c)^2 >= k^2,   *)
(* as |k - c| >= |k| / 2. The segment has the length sqrt 2 |k|, which is    *)
(* therefore at most 4 |s|. So |y^s / s| times the length is at most         *)
(* 4 y^c exp(-u |k| |log y|), and PERRON_SHARP_DECAY gives the bound         *)
(* 4 y^c / max(1, |k| |log y|) for the integral.                             *)
(* ------------------------------------------------------------------------- *)

let PERRON_SHARP_SIDE = prove
 (`!y c t k i.
        &0 < y /\ &0 < c /\ &2 * c <= abs k /\ abs t = abs k /\
        &0 <= k * log y /\
        ((\s. Cx y cpow s / s) has_path_integral i)
        (linepath(Cx c + ii * Cx t,Cx(c - k)))
        ==> norm i <= &4 * y rpow c / max (&1) (abs k * abs(log y))`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[REAL_ARITH `&4 * x / y = (&4 * x) / y`] THEN
  MATCH_MP_TAC PERRON_SHARP_DECAY THEN
  MAP_EVERY EXISTS_TAC
   [`\s. Cx y cpow s / s`; `Cx c + ii * Cx t`; `Cx(c - k)`] THEN
  ASM_SIMP_TAC[REAL_LE_MUL; REAL_ABS_POS] THEN
  X_GEN_TAC `u:real` THEN STRIP_TAC THEN
  ABBREV_TAC `s = linepath(Cx c + ii * Cx t,Cx(c - k)) (lift u)` THEN
  SUBGOAL_THEN
   `Re s = c - u * k /\ k pow 2 <= &8 * norm(s:complex) pow 2 /\
    norm(Cx(c - k) - (Cx c + ii * Cx t)) pow 2 = &2 * k pow 2`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "s" THEN
    REWRITE_TAC[linepath; LIFT_DROP; COMPLEX_CMUL; COMPLEX_SQNORM; RE_ADD;
                IM_ADD; RE_SUB; IM_SUB; RE_MUL_CX; IM_MUL_CX; RE_CX; IM_CX;
                RE_MUL_II; IM_MUL_II] THEN
    FIRST_X_ASSUM(ASSUME_TAC o GEN_REWRITE_RULE I [REAL_EQ_SQUARE_ABS]) THEN
    REPEAT CONJ_TAC THENL
     [REAL_ARITH_TAC;
      REWRITE_TAC[REAL_ADD_LID; REAL_MUL_RZERO; REAL_ADD_RID;
                  REAL_POW_MUL] THEN
      ASM_REWRITE_TAC[] THEN
      MP_TAC(SPEC `(c - u * k) + (&1 - u) * k` REAL_LE_POW_2) THEN
      MP_TAC(SPECL [`k / &2`; `k - c:real`] REAL_LE_SQUARE_ABS) THEN
      ASM_SIMP_TAC[REAL_ARITH
       `&0 < c /\ &2 * c <= abs k ==> abs(k / &2) <= abs(k - c)`] THEN
      REAL_ARITH_TAC;
      ASM_REAL_ARITH_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 < norm(s:complex) /\
                norm(Cx(c - k) - (Cx c + ii * Cx t)) <= &4 * norm(s:complex)`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [REWRITE_TAC[NORM_POS_LT; COMPLEX_VEC_0] THEN
      DISCH_THEN SUBST_ALL_TAC THEN
      UNDISCH_TAC `k pow 2 <= &8 * norm(Cx(&0)) pow 2` THEN
      REWRITE_TAC[COMPLEX_NORM_0; REAL_NOT_LE] THEN
      CONV_TAC REAL_RAT_REDUCE_CONV THEN REWRITE_TAC[REAL_LT_POW_2] THEN
      ASM_REAL_ARITH_TAC;
      MATCH_MP_TAC REAL_POW_LE2_REV THEN EXISTS_TAC `2` THEN
      ASM_SIMP_TAC[ARITH; REAL_LE_MUL; REAL_POS; NORM_POS_LE;
                   REAL_POW_MUL] THEN
      ASM_REAL_ARITH_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `norm(Cx y cpow s) = y rpow c * exp(--((abs k * abs(log y)) * u))`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[NORM_CPOW_REAL; REAL_CX; RE_CX; rpow; GSYM REAL_EXP_ADD;
                 GSYM REAL_ABS_MUL] THEN
    AP_TERM_TAC THEN
    ASM_SIMP_TAC[REAL_ARITH `&0 <= x ==> abs x = x`] THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  ASM_REWRITE_TAC[COMPLEX_NORM_DIV] THEN
  MP_TAC(ISPECL [`y rpow c * exp(--((abs k * abs(log y)) * u))`;
                 `norm(Cx(c - k) - (Cx c + ii * Cx t)) / norm(s:complex)`;
                 `&4`] REAL_LE_LMUL) THEN
  ASM_SIMP_TAC[REAL_LE_LDIV_EQ; REAL_LE_MUL; RPOW_POS_LE; REAL_EXP_POS_LE;
               REAL_LT_IMP_LE] THEN
  REWRITE_TAC[real_div] THEN REAL_ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* The kernel on the vertical segment from c - i T to c + i T, for           *)
(* 0 < 2 c <= T.                                                             *)
(*                                                                           *)
(* PERRON_SHARP_HOLOMORPHIC: y^s / s is holomorphic in the half-plane        *)
(* Re s > 0.                                                                 *)
(*                                                                           *)
(* PERRON_SHARP_TRIANGLE: the triangle with the corners c - i t, c + i t     *)
(* and c - k, where |k| = t and k log y >= 0. If the integral of y^s / s     *)
(* around it is w, then the integral over the vertical side differs from w   *)
(* by the integrals over the two slanting sides, each of which is at most    *)
(* 4 y^c / max(1, t |log y|) (PERRON_SHARP_SIDE; the lower side with its     *)
(* direction reversed).                                                      *)
(*                                                                           *)
(* PERRON_SHARP_KERNEL_GE1, for y >= 1: the third corner is c - T. The       *)
(* triangle winds once around 0 (TRIANGLE_WINDING_LEFT of Sieve/perron.ml)   *)
(* and does not pass through it (SEGMENT_VERTICAL_LINE, SEGMENT_GEOM_LEFT    *)
(* there), so that Cauchy's integral formula for the entire function y^s     *)
(* gives w = 2 pi i y^0 = 2 pi i.                                            *)
(*                                                                           *)
(* PERRON_SHARP_KERNEL_LE1, for 0 < y <= 1: the third corner is c + T. The   *)
(* triangle lies in the half-plane Re s > 0 and w = 0 by Cauchy's theorem.   *)
(*                                                                           *)
(* At y = 1 both hold, and near y = 1 the bound is 8 y^c, whatever T is.     *)
(* PERRON_SHARP_KERNEL is the common statement for y /= 1, 0 < c <= 2 and    *)
(* T >= 4, where 2 c <= T and max(1, T |log y|) >= T |log y| > 0.            *)
(* ------------------------------------------------------------------------- *)

let PERRON_SHARP_HOLOMORPHIC = prove
 (`!y. (\s. Cx y cpow s / s) holomorphic_on {s | Re s > &0}`,
  GEN_TAC THEN MATCH_MP_TAC HOLOMORPHIC_ON_DIV THEN
  SIMP_TAC[HOLOMORPHIC_ON_CPOW_RIGHT; HOLOMORPHIC_ON_ID; IN_ELIM_THM;
           real_gt] THEN
  GEN_TAC THEN REWRITE_TAC[TAUT `p ==> ~q <=> q ==> ~p`] THEN
  DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[RE_CX; REAL_LT_REFL]);;

let PERRON_SHARP_TRIANGLE = prove
 (`!y c t k w.
        &0 < y /\ &0 < c /\ &2 * c <= t /\ abs k = t /\ &0 <= k * log y /\
        ((\s. Cx y cpow s / s) has_path_integral w)
        (linepath(Cx c - ii * Cx t,Cx c + ii * Cx t) ++
         linepath(Cx c + ii * Cx t,Cx(c - k)) ++
         linepath(Cx(c - k),Cx c - ii * Cx t))
        ==> norm(path_integral (linepath(Cx c - ii * Cx t,Cx c + ii * Cx t))
                               (\s. Cx y cpow s / s) - w)
            <= &8 * y rpow c / max (&1) (t * abs(log y))`,
  REPEAT STRIP_TAC THEN
  FIRST_X_ASSUM(SUBST_ALL_TAC o SYM o check (is_eq o concl)) THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP HAS_PATH_INTEGRAL_INTEGRABLE) THEN
  SIMP_TAC[PATH_INTEGRABLE_JOIN; VALID_PATH_JOIN; VALID_PATH_LINEPATH;
           PATHSTART_LINEPATH; PATHFINISH_LINEPATH] THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN
   (ASSUME_TAC o MATCH_MP HAS_PATH_INTEGRAL_INTEGRAL)) THEN
  SUBGOAL_THEN
   `w = path_integral (linepath(Cx c - ii * Cx(abs k),Cx c + ii * Cx(abs k)))
                      (\s. Cx y cpow s / s) +
        path_integral (linepath(Cx c + ii * Cx(abs k),Cx(c - k)))
                      (\s. Cx y cpow s / s) +
        path_integral (linepath(Cx(c - k),Cx c - ii * Cx(abs k)))
                      (\s. Cx y cpow s / s)`
  SUBST1_TAC THENL
   [MATCH_MP_TAC HAS_PATH_INTEGRAL_UNIQUE THEN
    MAP_EVERY EXISTS_TAC
     [`\s. Cx y cpow s / s`;
      `linepath(Cx c - ii * Cx(abs k),Cx c + ii * Cx(abs k)) ++
       linepath(Cx c + ii * Cx(abs k),Cx(c - k)) ++
       linepath(Cx(c - k),Cx c - ii * Cx(abs k))`] THEN
    ASM_REWRITE_TAC[] THEN
    REPEAT(MATCH_MP_TAC HAS_PATH_INTEGRAL_JOIN THEN
           ASM_SIMP_TAC[VALID_PATH_JOIN; VALID_PATH_LINEPATH;
                        PATHSTART_LINEPATH; PATHFINISH_LINEPATH]);
    ALL_TAC] THEN
  REWRITE_TAC[COMPLEX_RING `a - (a + b + c):complex = --(b + c)`; NORM_NEG;
              REAL_ARITH `&8 * x = &2 * &4 * x`] THEN
  MATCH_MP_TAC(NORM_ARITH
   `norm x <= e /\ norm(--y) <= e ==> norm(x + y:complex) <= &2 * e`) THEN
  CONJ_TAC THEN MATCH_MP_TAC PERRON_SHARP_SIDE THENL
   [EXISTS_TAC `abs k`; EXISTS_TAC `--(abs k)`] THEN
  ASM_REWRITE_TAC[REAL_ABS_ABS; REAL_ABS_NEG; CX_NEG; COMPLEX_MUL_RNEG;
                  GSYM complex_sub] THEN
  MATCH_MP_TAC HAS_PATH_INTEGRAL_REVERSE_LINEPATH THEN ASM_REWRITE_TAC[]);;

let PERRON_SHARP_KERNEL_GE1 = prove
 (`!y c T. &1 <= y /\ &0 < c /\ &2 * c <= T
           ==> norm(path_integral
                     (linepath(Cx c - ii * Cx T,Cx c + ii * Cx T))
                     (\s. Cx y cpow s / s) - Cx(&2) * Cx pi * ii)
               <= &8 * y rpow c / max (&1) (T * abs(log y))`,
  MAP_EVERY X_GEN_TAC [`y:real`; `c:real`; `t:real`] THEN STRIP_TAC THEN
  MATCH_MP_TAC PERRON_SHARP_TRIANGLE THEN
  EXISTS_TAC `t:real` THEN
  ASM_SIMP_TAC[REAL_LE_MUL; LOG_POS; REAL_ARITH `&1 <= y ==> &0 < y`;
    REAL_ARITH `&0 < c /\ &2 * c <= t ==> abs t = t /\ &0 <= t`] THEN
  MP_TAC(ISPECL
   [`\s. Cx y cpow s`; `(:complex)`;
    `linepath(Cx c - ii * Cx t,Cx c + ii * Cx t) ++
     linepath(Cx c + ii * Cx t,Cx(c - t)) ++
     linepath(Cx(c - t),Cx c - ii * Cx t)`; `Cx(&0)`]
   CAUCHY_INTEGRAL_FORMULA_CONVEX_SIMPLE) THEN
  MP_TAC(SPECL [`c:real`; `t:real`; `&0`] TRIANGLE_WINDING_LEFT) THEN
  ANTS_TAC THENL [ASM_REAL_ARITH_TAC; DISCH_THEN SUBST1_TAC] THEN
  ASM_SIMP_TAC[CONVEX_UNIV; INTERIOR_UNIV; IN_UNIV; COMPLEX_SUB_RZERO;
               HOLOMORPHIC_ON_CPOW_RIGHT; HOLOMORPHIC_ON_ID; CPOW_N; CX_INJ;
               complex_pow; COMPLEX_MUL_RID; VALID_PATH_JOIN;
               VALID_PATH_LINEPATH; PATHSTART_JOIN; PATHFINISH_JOIN;
               PATHSTART_LINEPATH; PATHFINISH_LINEPATH; PATH_IMAGE_JOIN;
               PATH_IMAGE_LINEPATH; REAL_ARITH `&1 <= y ==> ~(y = &0)`] THEN
  DISCH_THEN MATCH_MP_TAC THEN
  REWRITE_TAC[SUBSET; IN_UNION; IN_DELETE; IN_UNIV] THEN
  X_GEN_TAC `u:complex` THEN
  DISCH_THEN(DISJ_CASES_THEN2
   (MP_TAC o MATCH_MP SEGMENT_VERTICAL_LINE) ASSUME_TAC)
  THENL
   [DISCH_TAC THEN DISCH_THEN SUBST_ALL_TAC THEN
    FIRST_X_ASSUM(MP_TAC o check (is_eq o concl)) THEN
    REWRITE_TAC[RE_CX] THEN ASM_REAL_ARITH_TAC;
    MP_TAC(SPECL [`c:real`; `t:real`; `u:complex`] SEGMENT_GEOM_LEFT) THEN
    ASM_REWRITE_TAC[] THEN
    ANTS_TAC THENL [ASM_REAL_ARITH_TAC; DISCH_TAC] THEN
    DISCH_THEN SUBST_ALL_TAC THEN FIRST_X_ASSUM(MP_TAC o CONJUNCT1) THEN
    REWRITE_TAC[COMPLEX_NORM_0] THEN
    MATCH_MP_TAC(REAL_ARITH `&0 < x ==> ~(x <= &2 * (&0:real) pow 2)`) THEN
    MATCH_MP_TAC REAL_POW_LT THEN ASM_REAL_ARITH_TAC]);;

let PERRON_SHARP_KERNEL_LE1 = prove
 (`!y c T. &0 < y /\ y <= &1 /\ &0 < c /\ &2 * c <= T
           ==> norm(path_integral
                     (linepath(Cx c - ii * Cx T,Cx c + ii * Cx T))
                     (\s. Cx y cpow s / s))
               <= &8 * y rpow c / max (&1) (T * abs(log y))`,
  MAP_EVERY X_GEN_TAC [`y:real`; `c:real`; `t:real`] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`y:real`; `c:real`; `t:real`; `--t:real`; `Cx(&0)`]
        PERRON_SHARP_TRIANGLE) THEN
  ASM_REWRITE_TAC[COMPLEX_SUB_RZERO; REAL_ABS_NEG] THEN
  DISCH_THEN MATCH_MP_TAC THEN REPEAT CONJ_TAC THENL
   [ASM_REAL_ARITH_TAC;
    MP_TAC(SPECL [`y:real`; `&1`] LOG_MONO_LE_IMP) THEN
    ASM_REWRITE_TAC[LOG_1; REAL_MUL_LNEG; GSYM REAL_MUL_RNEG] THEN
    DISCH_TAC THEN MATCH_MP_TAC REAL_LE_MUL THEN ASM_REAL_ARITH_TAC;
    MATCH_MP_TAC CAUCHY_THEOREM_TRIANGLE THEN
    MATCH_MP_TAC HOLOMORPHIC_ON_SUBSET THEN
    EXISTS_TAC `{s | Re s > &0}` THEN
    REWRITE_TAC[PERRON_SHARP_HOLOMORPHIC] THEN
    MATCH_MP_TAC HULL_MINIMAL THEN
    REWRITE_TAC[CONVEX_HALFSPACE_RE_GT; INSERT_SUBSET; EMPTY_SUBSET;
                IN_ELIM_THM; RE_ADD; RE_SUB; RE_CX; RE_MUL_II; IM_CX;
                real_gt] THEN
    ASM_REAL_ARITH_TAC]);;

let PERRON_SHARP_KERNEL = prove
 (`!y c T. &0 < y /\ ~(y = &1) /\ &0 < c /\ c <= &2 /\ &4 <= T
           ==> norm(path_integral
                     (linepath(Cx c - ii * Cx T,Cx c + ii * Cx T))
                     (\s. Cx y cpow s / s) -
                    (if &1 < y then Cx(&2) * Cx pi * ii else Cx(&0)))
               <= &8 * y rpow c / (T * abs(log y))`,
  GEN_TAC THEN GEN_TAC THEN X_GEN_TAC `t:real` THEN STRIP_TAC THEN
  MATCH_MP_TAC REAL_LE_TRANS THEN
  EXISTS_TAC `&8 * y rpow c / max (&1) (t * abs(log y))` THEN CONJ_TAC THENL
   [COND_CASES_TAC THENL
     [MATCH_MP_TAC PERRON_SHARP_KERNEL_GE1 THEN ASM_REAL_ARITH_TAC;
      REWRITE_TAC[COMPLEX_SUB_RZERO] THEN
      MATCH_MP_TAC PERRON_SHARP_KERNEL_LE1 THEN ASM_REAL_ARITH_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 < t * abs(log y)` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_LT_MUL THEN
    CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    REWRITE_TAC[GSYM REAL_ABS_NZ] THEN
    DISCH_THEN(MP_TAC o AP_TERM `exp`) THEN
    ASM_SIMP_TAC[EXP_LOG; REAL_EXP_0];
    ALL_TAC] THEN
  REWRITE_TAC[real_div] THEN MATCH_MP_TAC REAL_LE_LMUL THEN
  REWRITE_TAC[REAL_POS] THEN MATCH_MP_TAC REAL_LE_LMUL THEN
  ASM_SIMP_TAC[RPOW_POS_LE; REAL_LT_IMP_LE] THEN
  MATCH_MP_TAC REAL_LE_INV2 THEN ASM_REWRITE_TAC[] THEN REAL_ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* A Dirichlet series integrated term by term, for c > 1 and coefficients    *)
(* with |a(n)| <= B (1 + log n)^k.                                           *)
(*                                                                           *)
(* PERRON_SHARP_INTEGRABLE: the integrand dseries a s x^s / s is continuous  *)
(* on the segment from c - i T to c + i T, which lies in Re s > 1, where     *)
(* the series is holomorphic (HOLOMORPHIC_DSERIES_ABS of Sieve/dseries.ml);  *)
(* so it is path integrable there.                                           *)
(*                                                                           *)
(* PERRON_SHARP_TERMWISE, for a kernel g that is continuous on the segment:  *)
(* the integral of dseries a s g(s) is the limit of the sums over n <= N     *)
(* of a(n) times the integral of g(s) / n^s. On the segment g is bounded,    *)
(* by M say, and the N-th partial sum of the series differs from its sum     *)
(* by at most K N^(-e) / e with e = (c - 1) / 2 and a number K               *)
(* (DSERIES_UNIFORM_TAIL of Sieve/perron.ml), which tends to 0               *)
(* (RPOW_NEG_EVENTUALLY_LT of Sieve/dseries.ml). So the partial sums times   *)
(* g converge uniformly (PATH_INTEGRAL_UNIFORM_LIMIT), and the integral of   *)
(* a finite sum is the sum of the integrals (PATH_INTEGRAL_VSUM). The        *)
(* proof of PERRON_SERIES in Sieve/perron.ml has this argument for its       *)
(* kernel.                                                                   *)
(*                                                                           *)
(* PERRON_SHARP_CPOW_DIV: x^s / s / n^s = (x / n)^s / s for x > 0, n >= 1.   *)
(*                                                                           *)
(* PERRON_SHARP_SERIES: the n-th integral of PERRON_SHARP_TERMWISE for       *)
(* g(s) = x^s / s is the integral of (x / n)^s / s, which differs from       *)
(* 2 pi i for n <= x (PERRON_SHARP_KERNEL_GE1) and from 0 for n > x          *)
(* (PERRON_SHARP_KERNEL_LE1) by at most                                      *)
(* 8 (x / n)^c / max(1, T |log(x / n)|). For N >= x the N-th sum therefore   *)
(* differs from 2 pi i times the sum of the a(n) over n <= x by at most      *)
(* 8 S, and so does the limit (LIM_NORM_UBOUND).                             *)
(* ------------------------------------------------------------------------- *)

let PERRON_SHARP_INTEGRABLE = prove
 (`!a B k x c T.
        (!n. 1 <= n ==> norm(a n) <= B * (&1 + log(&n)) pow k) /\ &1 < c
        ==> (\s. dseries a s * Cx x cpow s / s) path_integrable_on
            linepath(Cx c - ii * Cx T,Cx c + ii * Cx T)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2
   (ASSUME_TAC o MATCH_MP HOLOMORPHIC_DSERIES_ABS) ASSUME_TAC) THEN
  MATCH_MP_TAC PATH_INTEGRABLE_CONTINUOUS_LINEPATH THEN
  MATCH_MP_TAC HOLOMORPHIC_ON_IMP_CONTINUOUS_ON THEN
  MATCH_MP_TAC HOLOMORPHIC_ON_MUL THEN CONJ_TAC THEN
  MATCH_MP_TAC HOLOMORPHIC_ON_SUBSET THENL
   [EXISTS_TAC `{s | Re s > &1}`; EXISTS_TAC `{s | Re s > &0}`] THEN
  ASM_REWRITE_TAC[ETA_AX; PERRON_SHARP_HOLOMORPHIC] THEN
  REWRITE_TAC[SUBSET; IN_ELIM_THM; real_gt] THEN GEN_TAC THEN
  DISCH_THEN(SUBST1_TAC o MATCH_MP SEGMENT_VERTICAL_LINE) THEN
  ASM_REAL_ARITH_TAC);;

let PERRON_SHARP_TERMWISE = prove
 (`!a B k g c t.
        (!n. 1 <= n ==> norm(a n) <= B * (&1 + log(&n)) pow k) /\ &1 < c /\
        g continuous_on segment[Cx c - ii * Cx t,Cx c + ii * Cx t]
        ==> ((\N. vsum(1..N)
                   (\n. a n * path_integral
                          (linepath(Cx c - ii * Cx t,Cx c + ii * Cx t))
                          (\s. g s / Cx(&n) cpow s)))
             --> path_integral (linepath(Cx c - ii * Cx t,Cx c + ii * Cx t))
                               (\s. dseries a s * g s)) sequentially`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`g:complex->complex`;
                 `segment[Cx c - ii * Cx t,Cx c + ii * Cx t]`]
        COMPACT_CONTINUOUS_IMAGE) THEN
  ASM_REWRITE_TAC[COMPACT_SEGMENT] THEN
  DISCH_THEN(MP_TAC o MATCH_MP COMPACT_IMP_BOUNDED) THEN
  REWRITE_TAC[BOUNDED_POS; FORALL_IN_IMAGE] THEN
  DISCH_THEN(X_CHOOSE_THEN `M:real` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL
   [`sequentially`;
    `\N s. vsum(1..N) (\n. (a:num->complex) n / Cx(&n) cpow s) *
           (g:complex->complex) s`;
    `norm((Cx c + ii * Cx t) - (Cx c - ii * Cx t))`;
    `linepath(Cx c - ii * Cx t,Cx c + ii * Cx t)`;
    `\s. dseries a s * (g:complex->complex) s`]
   PATH_INTEGRAL_UNIFORM_LIMIT) THEN
  REWRITE_TAC[TRIVIAL_LIMIT_SEQUENTIALLY; VALID_PATH_LINEPATH;
              VECTOR_DERIVATIVE_LINEPATH_AT; REAL_LE_REFL;
              PATH_IMAGE_LINEPATH] THEN
  ANTS_TAC THENL
   [CONJ_TAC THENL
     [MATCH_MP_TAC ALWAYS_EVENTUALLY THEN X_GEN_TAC `N:num` THEN
      REWRITE_TAC[] THEN MATCH_MP_TAC PATH_INTEGRABLE_CONTINUOUS_LINEPATH THEN
      MATCH_MP_TAC CONTINUOUS_ON_COMPLEX_MUL THEN ASM_REWRITE_TAC[ETA_AX] THEN
      MATCH_MP_TAC HOLOMORPHIC_ON_IMP_CONTINUOUS_ON THEN
      REWRITE_TAC[HOLOMORPHIC_DSERIES_PARTIAL];
      ALL_TAC] THEN
    X_GEN_TAC `e:real` THEN DISCH_TAC THEN
    ABBREV_TAC `ee = (c - &1) / &2` THEN
    SUBGOAL_THEN `&0 < ee` ASSUME_TAC THENL
     [EXPAND_TAC "ee" THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    ABBREV_TAC `C0 = abs(B * (&k / ee) pow k * exp ee) / ee * M + &1` THEN
    SUBGOAL_THEN `&0 < C0` ASSUME_TAC THENL
     [EXPAND_TAC "C0" THEN
      MATCH_MP_TAC(REAL_ARITH `&0 <= x ==> &0 < x + &1`) THEN
      MATCH_MP_TAC REAL_LE_MUL THEN
      ASM_SIMP_TAC[REAL_LE_DIV; REAL_ABS_POS; REAL_LT_IMP_LE];
      ALL_TAC] THEN
    MP_TAC(SPECL [`ee:real`; `e / C0:real`] RPOW_NEG_EVENTUALLY_LT) THEN
    ASM_SIMP_TAC[REAL_LT_DIV] THEN
    DISCH_THEN(X_CHOOSE_THEN `N0:num` STRIP_ASSUME_TAC) THEN
    REWRITE_TAC[EVENTUALLY_SEQUENTIALLY] THEN EXISTS_TAC `N0:num` THEN
    X_GEN_TAC `N:num` THEN DISCH_TAC THEN X_GEN_TAC `s:complex` THEN
    DISCH_TAC THEN
    SUBGOAL_THEN `Re s = c` ASSUME_TAC THENL
     [ASM_MESON_TAC[SEGMENT_VERTICAL_LINE]; ALL_TAC] THEN
    REWRITE_TAC[GSYM COMPLEX_SUB_RDISTRIB; COMPLEX_NORM_MUL] THEN
    MP_TAC(ISPECL [`a:num->complex`; `B:real`; `k:num`; `c:real`;
                   `s:complex`; `N:num`] DSERIES_UNIFORM_TAIL) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[REAL_LE_REFL] THEN ASM_ARITH_TAC; ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN
    GEN_REWRITE_TAC (LAND_CONV o LAND_CONV) [NORM_SUB] THEN DISCH_TAC THEN
    MATCH_MP_TAC REAL_LET_TRANS THEN
    EXISTS_TAC `C0 * &N rpow (--ee)` THEN CONJ_TAC THENL
     [MATCH_MP_TAC REAL_LE_TRANS THEN
      EXISTS_TAC `((B * (&k / ee) pow k * exp ee) * &N rpow (--ee) / ee) *
                  M` THEN
      CONJ_TAC THENL
       [MATCH_MP_TAC REAL_LE_MUL2 THEN ASM_SIMP_TAC[NORM_POS_LE];
        EXPAND_TAC "C0" THEN
        REWRITE_TAC[REAL_ARITH `(K * r / e) * M = (K / e * M) * r`] THEN
        MATCH_MP_TAC REAL_LE_RMUL THEN
        SIMP_TAC[RPOW_POS_LE; REAL_POS] THEN
        MATCH_MP_TAC(REAL_ARITH `x <= y ==> x <= y + &1`) THEN
        MATCH_MP_TAC REAL_LE_RMUL THEN
        ASM_SIMP_TAC[REAL_LT_IMP_LE; REAL_LE_DIV2_EQ] THEN REAL_ARITH_TAC];
      ONCE_REWRITE_TAC[REAL_MUL_SYM] THEN
      ASM_SIMP_TAC[GSYM REAL_LT_RDIV_EQ] THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
      ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  DISCH_THEN(MP_TAC o CONJUNCT2) THEN
  MATCH_MP_TAC EQ_IMP THEN AP_THM_TAC THEN AP_THM_TAC THEN AP_TERM_TAC THEN
  REWRITE_TAC[FUN_EQ_THM] THEN X_GEN_TAC `N:num` THEN
  TRANS_TAC EQ_TRANS
   `path_integral (linepath(Cx c - ii * Cx t,Cx c + ii * Cx t))
      (\s. vsum(1..N) (\n. a n * (g:complex->complex) s / Cx(&n) cpow s))` THEN
  CONJ_TAC THENL
   [AP_TERM_TAC THEN REWRITE_TAC[FUN_EQ_THM] THEN X_GEN_TAC `s:complex` THEN
    SIMP_TAC[GSYM VSUM_COMPLEX_RMUL; FINITE_NUMSEG] THEN
    MATCH_MP_TAC VSUM_EQ_NUMSEG THEN REPEAT STRIP_TAC THEN
    REWRITE_TAC[complex_div] THEN CONV_TAC COMPLEX_RING;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!n. n IN 1..N
        ==> (\s. (g:complex->complex) s / Cx(&n) cpow s) path_integrable_on
            linepath(Cx c - ii * Cx t,Cx c + ii * Cx t)`
  ASSUME_TAC THENL
   [REWRITE_TAC[IN_NUMSEG] THEN REPEAT STRIP_TAC THEN
    MATCH_MP_TAC PATH_INTEGRABLE_CONTINUOUS_LINEPATH THEN
    MATCH_MP_TAC CONTINUOUS_ON_COMPLEX_DIV THEN
    ASM_SIMP_TAC[ETA_AX; CPOW_NUM_NZ; CONTINUOUS_ON_CPOW_RIGHT;
                 CONTINUOUS_ON_ID];
    ALL_TAC] THEN
  W(MP_TAC o PART_MATCH (lhand o rand) PATH_INTEGRAL_VSUM o lhand o snd) THEN
  ASM_SIMP_TAC[FINITE_NUMSEG; PATH_INTEGRABLE_COMPLEX_LMUL] THEN
  DISCH_THEN SUBST1_TAC THEN MATCH_MP_TAC VSUM_EQ THEN
  ASM_SIMP_TAC[PATH_INTEGRAL_COMPLEX_LMUL]);;

let PERRON_SHARP_CPOW_DIV = prove
 (`!x n s. &0 < x /\ 1 <= n
           ==> Cx x cpow s / s / Cx(&n) cpow s = Cx(x / &n) cpow s / s`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `&0 < &n /\ &0 < x / &n` STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[REAL_LT_DIV; REAL_OF_NUM_LT; LE_1]; ALL_TAC] THEN
  ASM_SIMP_TAC[cpow; CX_INJ; REAL_LT_IMP_NZ; GSYM CX_LOG; LOG_DIV; CX_SUB;
               COMPLEX_SUB_LDISTRIB; CEXP_SUB] THEN
  REWRITE_TAC[complex_div] THEN CONV_TAC COMPLEX_RING);;

let PERRON_SHARP_SERIES = prove
 (`!a B k x c T S.
        (!n. 1 <= n ==> norm(a n) <= B * (&1 + log(&n)) pow k) /\
        &0 < x /\ &1 < c /\ &2 * c <= T /\
        (!N. sum(1..N) (\n. norm(a n) * (x / &n) rpow c /
                            max (&1) (T * abs(log(x / &n)))) <= S)
        ==> norm(path_integral (linepath(Cx c - ii * Cx T,Cx c + ii * Cx T))
                               (\s. dseries a s * Cx x cpow s / s) -
                 Cx(&2) * Cx pi * ii * vsum {n | 1 <= n /\ &n <= x} a)
            <= &8 * S`,
  MAP_EVERY X_GEN_TAC
   [`a:num->complex`; `B:real`; `k:num`; `x:real`; `c:real`; `t:real`;
    `S:real`] THEN
  STRIP_TAC THEN
  MP_TAC(ISPECL [`a:num->complex`; `B:real`; `k:num`; `\s. Cx x cpow s / s`;
                 `c:real`; `t:real`] PERRON_SHARP_TERMWISE) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [MATCH_MP_TAC HOLOMORPHIC_ON_IMP_CONTINUOUS_ON THEN
    MATCH_MP_TAC HOLOMORPHIC_ON_SUBSET THEN
    EXISTS_TAC `{s | Re s > &0}` THEN
    REWRITE_TAC[PERRON_SHARP_HOLOMORPHIC] THEN
    REWRITE_TAC[SUBSET; IN_ELIM_THM; real_gt] THEN GEN_TAC THEN
    DISCH_THEN(SUBST1_TAC o MATCH_MP SEGMENT_VERTICAL_LINE) THEN
    ASM_REAL_ARITH_TAC;
    DISCH_TAC] THEN
  MATCH_MP_TAC(ISPEC `sequentially` LIM_NORM_UBOUND) THEN
  EXISTS_TAC
   `\N. vsum(1..N)
          (\n. a n * path_integral
                 (linepath(Cx c - ii * Cx t,Cx c + ii * Cx t))
                 (\s. Cx x cpow s / s / Cx(&n) cpow s)) -
        Cx(&2) * Cx pi * ii * vsum {n | 1 <= n /\ &n <= x} a` THEN
  REWRITE_TAC[TRIVIAL_LIMIT_SEQUENTIALLY] THEN CONJ_TAC THENL
   [MATCH_MP_TAC LIM_SUB THEN ASM_REWRITE_TAC[LIM_CONST]; ALL_TAC] THEN
  REWRITE_TAC[EVENTUALLY_SEQUENTIALLY] THEN
  MP_TAC(SPEC `x:real` REAL_ARCH_SIMPLE) THEN
  DISCH_THEN(X_CHOOSE_TAC `N1:num`) THEN EXISTS_TAC `N1:num` THEN
  X_GEN_TAC `N:num` THEN DISCH_TAC THEN REWRITE_TAC[] THEN
  SUBGOAL_THEN `{n | 1 <= n /\ &n <= x} = {n | n IN 1..N /\ &n <= x}`
  SUBST1_TAC THENL
   [REWRITE_TAC[EXTENSION; IN_ELIM_THM; IN_NUMSEG] THEN
    X_GEN_TAC `n:num` THEN EQ_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[GSYM REAL_OF_NUM_LE] THEN
    RULE_ASSUM_TAC(REWRITE_RULE[GSYM REAL_OF_NUM_LE]) THEN
    ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  SIMP_TAC[VSUM_RESTRICT_SET; GSYM VSUM_COMPLEX_LMUL; GSYM VSUM_SUB;
           FINITE_NUMSEG] THEN
  MATCH_MP_TAC REAL_LE_TRANS THEN
  EXISTS_TAC
   `&8 * sum(1..N) (\n. norm((a:num->complex) n) * (x / &n) rpow c /
                        max (&1) (t * abs(log(x / &n))))` THEN
  CONJ_TAC THENL
   [ALL_TAC; MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REWRITE_TAC[REAL_POS]] THEN
  REWRITE_TAC[GSYM SUM_LMUL] THEN MATCH_MP_TAC VSUM_NORM_LE THEN
  REWRITE_TAC[FINITE_NUMSEG; IN_NUMSEG] THEN X_GEN_TAC `n:num` THEN
  STRIP_TAC THEN
  SUBGOAL_THEN `&0 < &n` ASSUME_TAC THENL
   [ASM_SIMP_TAC[REAL_OF_NUM_LT; LE_1]; ALL_TAC] THEN
  ASM_SIMP_TAC[PERRON_SHARP_CPOW_DIV] THEN
  REWRITE_TAC[REAL_ARITH `&8 * a * b = a * &8 * b`] THEN
  COND_CASES_TAC THEN
  REWRITE_TAC[COMPLEX_VEC_0; COMPLEX_MUL_RZERO; COMPLEX_SUB_RZERO;
              COMPLEX_RING
               `a * p - x * y * z * a:complex = a * (p - x * y * z)`;
              COMPLEX_NORM_MUL] THEN
  MATCH_MP_TAC REAL_LE_LMUL THEN REWRITE_TAC[NORM_POS_LE] THENL
   [MATCH_MP_TAC PERRON_SHARP_KERNEL_GE1;
    MATCH_MP_TAC PERRON_SHARP_KERNEL_LE1] THEN
  ASM_SIMP_TAC[REAL_LE_RDIV_EQ; REAL_LE_LDIV_EQ; REAL_LT_DIV; REAL_MUL_LID]
  THEN ASM_REAL_ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* The Dirichlet series of the von Mangoldt function on the real line.       *)
(*                                                                           *)
(* PERRON_SHARP_ABEL, partial summation as an inequality: if every partial   *)
(* sum of a is at most that of b, and w(n) >= 0 decreases from n = 1 on,     *)
(* then the sums of the a(n) w(n) are at most those of the b(n) w(n). Let    *)
(* D(n) >= 0 be the difference of the partial sums of b and of a up to n.    *)
(* Induction gives that D(n) w(n + 1) is at most the difference of the       *)
(* weighted sums up to n: the step adds (b(n + 1) - a(n + 1)) w(n + 1) to    *)
(* both sides and uses D(n + 1) w(n + 2) <= D(n + 1) w(n + 1).               *)
(*                                                                           *)
(* PERRON_SHARP_MANGOLDT_SERIES: for c > 1 the sum of Lambda(n) / n^c over   *)
(* n <= N is at most 18 c / (c - 1). By PERRON_SHARP_ABEL with b(n) = 18     *)
(* (PSI_BOUND of Examples/mangoldt.ml: the sum of Lambda up to n is at most  *)
(* 18 n) and w(n) = n^(-c), it is at most 18 times the sum of the n^(-c),    *)
(* and that is at most 1 + 1 / (c - 1) (SUM_RPOW_TAIL of Sieve/dseries.ml    *)
(* for the terms after the first). LAMBDA_SERIES_BOUND of Sieve/dseries.ml   *)
(* bounds these sums by a number of the order 1 / (c - 1)^2.                 *)
(* ------------------------------------------------------------------------- *)

let PERRON_SHARP_ABEL = prove
 (`!a b w. (!n. sum(1..n) a <= sum(1..n) b) /\
           (!n. 1 <= n ==> &0 <= w n /\ w(n + 1) <= w n)
           ==> !n. sum(1..n) (\k. a k * w k) <= sum(1..n) (\k. b k * w k)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!n. (sum(1..n) b - sum(1..n) a) * w(n + 1)
        <= sum(1..n) (\k. b k * w k) - sum(1..n) (\k. a k * w k)`
  ASSUME_TAC THENL
   [INDUCT_TAC THEN
    REWRITE_TAC[SUM_CLAUSES_NUMSEG; ARITH_RULE `1 <= SUC n`; ARITH_EQ] THENL
     [REAL_ARITH_TAC; ALL_TAC] THEN
    SUBGOAL_THEN
     `&0 <= sum(1..SUC n) b - sum(1..SUC n) a /\
      w(SUC n + 1) <= (w:num->real)(SUC n)`
    MP_TAC THENL
     [ASM_SIMP_TAC[REAL_SUB_LE; ARITH_RULE `1 <= SUC n`]; ALL_TAC] THEN
    DISCH_THEN(MP_TAC o MATCH_MP REAL_LE_LMUL) THEN
    FIRST_X_ASSUM(MP_TAC o check (is_binary "real_le" o concl)) THEN
    REWRITE_TAC[SUM_CLAUSES_NUMSEG; ARITH_RULE `1 <= SUC n`] THEN
    REWRITE_TAC[ADD1] THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  X_GEN_TAC `n:num` THEN FIRST_X_ASSUM(MP_TAC o SPEC `n:num`) THEN
  MATCH_MP_TAC(REAL_ARITH `&0 <= d ==> d <= x - y ==> y <= x`) THEN
  MATCH_MP_TAC REAL_LE_MUL THEN
  ASM_SIMP_TAC[ARITH_RULE `1 <= n + 1`; REAL_SUB_LE]);;

let PERRON_SHARP_MANGOLDT_SERIES = prove
 (`!c N. &1 < c
         ==> sum(1..N) (\n. mangoldt n * &n rpow (--c)) <= &18 * c / (c - &1)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`mangoldt`; `\n:num. &18`; `\n. &n rpow (--c)`]
        PERRON_SHARP_ABEL) THEN
  REWRITE_TAC[] THEN ANTS_TAC THENL
   [CONJ_TAC THENL
     [GEN_TAC THEN REWRITE_TAC[SUM_CONST_NUMSEG; ADD_SUB] THEN
      MP_TAC(SPEC `n:num` PSI_BOUND) THEN REWRITE_TAC[ETA_AX] THEN
      REAL_ARITH_TAC;
      REPEAT STRIP_TAC THENL
       [MATCH_MP_TAC RPOW_POS_LE THEN REWRITE_TAC[REAL_POS];
        MATCH_MP_TAC RPOW_NUM_MONO THEN ASM_REWRITE_TAC[] THEN
        CONJ_TAC THENL [ARITH_TAC; ASM_REAL_ARITH_TAC]]];
    ALL_TAC] THEN
  DISCH_THEN(MP_TAC o SPEC `N:num`) THEN
  MATCH_MP_TAC(REAL_ARITH `b <= c ==> a <= b ==> a <= c`) THEN
  REWRITE_TAC[SUM_LMUL] THEN MATCH_MP_TAC REAL_LE_LMUL THEN
  REWRITE_TAC[REAL_POS] THEN
  SUBGOAL_THEN `c / (c - &1) = &1 + &1 / (c - &1)` SUBST1_TAC THENL
   [UNDISCH_TAC `&1 < c` THEN CONV_TAC REAL_FIELD; ALL_TAC] THEN
  ASM_CASES_TAC `N = 0` THENL
   [ASM_REWRITE_TAC[SUM_CLAUSES_NUMSEG; ARITH_EQ] THEN
    MATCH_MP_TAC(REAL_ARITH `&0 <= x ==> &0 <= &1 + x`) THEN
    MATCH_MP_TAC REAL_LE_DIV THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  ASM_SIMP_TAC[SUM_CLAUSES_LEFT; LE_1; RPOW_ONE; REAL_LE_LADD] THEN
  MP_TAC(SPECL [`1`; `N:num`; `c - &1`] SUM_RPOW_TAIL) THEN
  ASM_REWRITE_TAC[LE_REFL; REAL_SUB_LT; RPOW_ONE;
                  REAL_ARITH `c - &1 + &1 = c`]);;

(* ------------------------------------------------------------------------- *)
(* The terms with n near x.                                                  *)
(*                                                                           *)
(* PERRON_SHARP_LOG_LOWER: |log(x / y)| >= |x - y| / (2 x) for 0 < y <= 2 x. *)
(* As log u <= u - 1 for u > 0 (REAL_EXP_LE_X), log(x / y) >= 1 - y / x and  *)
(* -log(x / y) >= 1 - x / y. For y <= x the first is                         *)
(* log(x / y) >= (x - y) / x >= (x - y) / (2 x); for x <= y the second is    *)
(* -log(x / y) >= (y - x) / y >= (y - x) / (2 x).                            *)
(*                                                                           *)
(* PERRON_SHARP_NEAR_SUM, for x >= 1 and r > 0: the sum over the n <= N      *)
(* with n < 2 x of 1 / max(1, |x - n| / r) = min(1, r / |x - n|) is at most  *)
(* 2 + 2 r (1 + log x). Let m be the integer part of x (FLOOR, FLOOR_POS of  *)
(* Library/floor.ml), so that m >= 1. For n < m, |x - n| >= m - n >= 1 and   *)
(* the term is at most r / (m - n); for n > m + 1 with n < 2 x,              *)
(* n <= 2 m + 1 and |x - n| >= n - (m + 1) >= 1, and the term is at most     *)
(* r / (n - (m + 1)); for n = m and n = m + 1 it is at most 1. The terms     *)
(* of the first and those of the third kind are each among the r / j with    *)
(* j = 1, ..., m (SUM_LE_INCLUDED, with j = m - n and j = n - (m + 1)),      *)
(* whose sum is at most r (1 + log m) (HARMONIC_LE_LOG of Sieve/nt.ml).      *)
(* ------------------------------------------------------------------------- *)

let PERRON_SHARP_LOG_LOWER = prove
 (`!x y. &0 < x /\ &0 < y /\ y <= &2 * x
         ==> abs(x - y) / (&2 * x) <= abs(log(x / y))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `!u. &0 < u ==> log u <= u - &1` ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    MP_TAC(SPECL [`u:real`; `exp(u - &1)`] LOG_MONO_LE_IMP) THEN
    ASM_REWRITE_TAC[LOG_EXP] THEN DISCH_THEN MATCH_MP_TAC THEN
    MP_TAC(SPEC `u - &1` REAL_EXP_LE_X) THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  FIRST_ASSUM(MP_TAC o SPEC `x / y:real`) THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `y / x:real`) THEN
  ASM_SIMP_TAC[REAL_LT_DIV; LOG_DIV] THEN
  MP_TAC(SPEC `x:real` REAL_MUL_RINV) THEN
  MP_TAC(SPEC `y:real` REAL_MUL_RINV) THEN
  ASM_SIMP_TAC[REAL_LT_IMP_NZ] THEN
  DISJ_CASES_TAC(REAL_ARITH `y <= x \/ x <= y`) THENL
   [MP_TAC(ISPECL [`x - y:real`; `inv(&2 * x)`; `inv x`] REAL_LE_LMUL) THEN
    ANTS_TAC THENL
     [CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
      MATCH_MP_TAC REAL_LE_INV2 THEN ASM_REAL_ARITH_TAC;
      ALL_TAC] THEN
    ASM_SIMP_TAC[REAL_ARITH `y <= x ==> abs(x - y) = x - y`];
    MP_TAC(ISPECL [`y - x:real`; `inv(&2 * x)`; `inv y`] REAL_LE_LMUL) THEN
    ANTS_TAC THENL
     [CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
      MATCH_MP_TAC REAL_LE_INV2 THEN ASM_REAL_ARITH_TAC;
      ALL_TAC] THEN
    ASM_SIMP_TAC[REAL_ARITH `x <= y ==> abs(x - y) = y - x`]] THEN
  REWRITE_TAC[real_div] THEN REAL_ARITH_TAC);;

let PERRON_SHARP_NEAR_SUM = prove
 (`!x r N. &1 <= x /\ &0 < r
           ==> sum(1..N) (\n. if &n < &2 * x
                              then inv(max (&1) (abs(x - &n) / r)) else &0)
               <= &2 + &2 * r * (&1 + log x)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPEC `x:real` FLOOR_POS) THEN
  ANTS_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_TAC `m:num`) THEN
  MP_TAC(SPEC `x:real` FLOOR) THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `1 <= m` ASSUME_TAC THENL
   [REWRITE_TAC[ARITH_RULE `1 <= m <=> ~(m = 0)`] THEN
    DISCH_THEN SUBST_ALL_TAC THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!a d. &0 < d /\ d <= a ==> inv(max (&1) (a / r)) <= r * inv d`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `r * inv d = inv(d / r)` SUBST1_TAC THENL
     [REWRITE_TAC[REAL_INV_DIV; real_div]; ALL_TAC] THEN
    MATCH_MP_TAC REAL_LE_INV2 THEN ASM_SIMP_TAC[REAL_LT_DIV] THEN
    MATCH_MP_TAC(REAL_ARITH `d <= a ==> d <= max (&1) a`) THEN
    ASM_SIMP_TAC[REAL_LE_DIV2_EQ];
    ALL_TAC] THEN
  SUBGOAL_THEN `sum(1..m) (\j. r * inv(&j)) <= r * (&1 + log x)`
  ASSUME_TAC THENL
   [REWRITE_TAC[SUM_LMUL] THEN MATCH_MP_TAC REAL_LE_LMUL THEN
    ASM_SIMP_TAC[REAL_LT_IMP_LE] THEN MATCH_MP_TAC REAL_LE_TRANS THEN
    EXISTS_TAC `&1 + log(&m)` THEN
    ASM_SIMP_TAC[HARMONIC_LE_LOG; REAL_LE_LADD] THEN
    MATCH_MP_TAC LOG_MONO_LE_IMP THEN
    ASM_SIMP_TAC[REAL_OF_NUM_LT; LE_1];
    ALL_TAC] THEN
  MATCH_MP_TAC REAL_LE_TRANS THEN
  EXISTS_TAC
   `sum(1..N) (\n. if n < m then r * inv(&(m - n)) else &0) +
    sum(1..N) (\n. if n = m \/ n = m + 1 then &1 else &0) +
    sum(1..N) (\n. if m + 1 < n /\ n <= 2 * m + 1
                   then r * inv(&(n - (m + 1))) else &0)` THEN
  CONJ_TAC THENL
   [REWRITE_TAC[GSYM SUM_ADD_NUMSEG] THEN MATCH_MP_TAC SUM_LE_NUMSEG THEN
    X_GEN_TAC `n:num` THEN STRIP_TAC THEN REWRITE_TAC[] THEN
    ASM_CASES_TAC `(n:num) < m` THENL
     [ASM_SIMP_TAC[REAL_ADD_RID; ARITH_RULE
       `n < m ==> ~(n = m \/ n = m + 1) /\
                  ~(m + 1 < n /\ n <= 2 * m + 1)`] THEN
      ASM_CASES_TAC `&n < &2 * x` THEN ASM_REWRITE_TAC[] THENL
       [FIRST_X_ASSUM MATCH_MP_TAC THEN
        ASM_SIMP_TAC[GSYM REAL_OF_NUM_SUB; LT_IMP_LE] THEN
        UNDISCH_TAC `(n:num) < m` THEN REWRITE_TAC[GSYM REAL_OF_NUM_LT] THEN
        ASM_REAL_ARITH_TAC;
        MATCH_MP_TAC REAL_LE_MUL THEN
        ASM_SIMP_TAC[REAL_LT_IMP_LE; REAL_LE_INV_EQ; REAL_POS]];
      ALL_TAC] THEN
    ASM_CASES_TAC `n = m \/ n = m + 1` THENL
     [ASM_SIMP_TAC[REAL_ADD_LID; REAL_ADD_RID; ARITH_RULE
       `n = m \/ n = m + 1 ==> ~(m + 1 < n /\ n <= 2 * m + 1)`] THEN
      COND_CASES_TAC THEN REWRITE_TAC[REAL_POS] THEN
      MATCH_MP_TAC REAL_INV_LE_1 THEN REAL_ARITH_TAC;
      ALL_TAC] THEN
    ASM_REWRITE_TAC[REAL_ADD_LID] THEN
    SUBGOAL_THEN `m + 1 < n` ASSUME_TAC THENL
     [ASM_ARITH_TAC; ASM_REWRITE_TAC[]] THEN
    ASM_CASES_TAC `&n < &2 * x` THEN ASM_REWRITE_TAC[] THENL
     [SUBGOAL_THEN `n <= 2 * m + 1` ASSUME_TAC THENL
       [REWRITE_TAC[ARITH_RULE `n <= 2 * m + 1 <=> n < 2 * (m + 1)`] THEN
        REWRITE_TAC[GSYM REAL_OF_NUM_LT; GSYM REAL_OF_NUM_MUL;
                    GSYM REAL_OF_NUM_ADD] THEN
        ASM_REAL_ARITH_TAC;
        ASM_REWRITE_TAC[]] THEN
      FIRST_X_ASSUM MATCH_MP_TAC THEN
      ASM_SIMP_TAC[GSYM REAL_OF_NUM_SUB; LT_IMP_LE] THEN
      UNDISCH_TAC `m + 1 < n` THEN
      REWRITE_TAC[GSYM REAL_OF_NUM_LT; GSYM REAL_OF_NUM_ADD] THEN
      ASM_REAL_ARITH_TAC;
      COND_CASES_TAC THEN REWRITE_TAC[REAL_LE_REFL] THEN
      MATCH_MP_TAC REAL_LE_MUL THEN
      ASM_SIMP_TAC[REAL_LT_IMP_LE; REAL_LE_INV_EQ; REAL_POS]];
    ALL_TAC] THEN
  MATCH_MP_TAC(REAL_ARITH
   `a <= r * l /\ b <= &2 /\ c <= r * l ==> a + b + c <= &2 + &2 * r * l`) THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC REAL_LE_TRANS THEN
    EXISTS_TAC `sum(1..m) (\j. r * inv(&j))` THEN ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[GSYM SUM_RESTRICT_SET] THEN MATCH_MP_TAC SUM_LE_INCLUDED THEN
    EXISTS_TAC `\j:num. m - j` THEN
    SIMP_TAC[FINITE_RESTRICT; FINITE_NUMSEG] THEN
    REWRITE_TAC[IN_ELIM_THM; IN_NUMSEG] THEN CONJ_TAC THENL
     [REPEAT STRIP_TAC THEN MATCH_MP_TAC REAL_LE_MUL THEN
      ASM_SIMP_TAC[REAL_LT_IMP_LE; REAL_LE_INV_EQ; REAL_POS];
      X_GEN_TAC `n:num` THEN STRIP_TAC THEN EXISTS_TAC `m - n:num` THEN
      REWRITE_TAC[REAL_LE_REFL] THEN ASM_ARITH_TAC];
    MATCH_MP_TAC REAL_LE_TRANS THEN
    EXISTS_TAC `sum(m+1..m+2) (\j. &1)` THEN CONJ_TAC THENL
     [REWRITE_TAC[GSYM SUM_RESTRICT_SET] THEN
      MATCH_MP_TAC SUM_LE_INCLUDED THEN EXISTS_TAC `\j:num. j - 1` THEN
      SIMP_TAC[FINITE_RESTRICT; FINITE_NUMSEG] THEN
      REWRITE_TAC[IN_ELIM_THM; IN_NUMSEG; REAL_POS] THEN
      X_GEN_TAC `n:num` THEN STRIP_TAC THEN EXISTS_TAC `n + 1` THEN
      REWRITE_TAC[REAL_LE_REFL] THEN ASM_ARITH_TAC;
      REWRITE_TAC[SUM_CONST_NUMSEG;
                  ARITH_RULE `((m + 2) + 1) - (m + 1) = 2`] THEN
      REAL_ARITH_TAC];
    MATCH_MP_TAC REAL_LE_TRANS THEN
    EXISTS_TAC `sum(1..m) (\j. r * inv(&j))` THEN ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[GSYM SUM_RESTRICT_SET] THEN MATCH_MP_TAC SUM_LE_INCLUDED THEN
    EXISTS_TAC `\j:num. j + (m + 1)` THEN
    SIMP_TAC[FINITE_RESTRICT; FINITE_NUMSEG] THEN
    REWRITE_TAC[IN_ELIM_THM; IN_NUMSEG] THEN CONJ_TAC THENL
     [REPEAT STRIP_TAC THEN MATCH_MP_TAC REAL_LE_MUL THEN
      ASM_SIMP_TAC[REAL_LT_IMP_LE; REAL_LE_INV_EQ; REAL_POS];
      X_GEN_TAC `n:num` THEN STRIP_TAC THEN
      EXISTS_TAC `n - (m + 1):num` THEN
      REWRITE_TAC[REAL_LE_REFL] THEN ASM_ARITH_TAC]]);;

(* ------------------------------------------------------------------------- *)
(* Perron's formula for a sequence bounded by the von Mangoldt function.     *)
(*                                                                           *)
(* PERRON_SHARP_MANGOLDT_TERM: a term of the error sum of                    *)
(* PERRON_SHARP_SERIES, for x >= 2, 0 <= c <= 2, t > 0 and                   *)
(* 0 <= A <= Lambda(n), is at most the sum of                                *)
(*   x^c / (t log 2) Lambda(n) n^(-c)    and                                 *)
(*   8 log x / max(1, |x - n| / (2 x / t)) if n < 2 x, 0 otherwise.          *)
(* If n <= x / 2 or n >= 2 x, then |log(x / n)| >= log 2 and the first       *)
(* bound holds. If x / 2 < n < 2 x, then (x / n)^c <= 2^c <= 4,              *)
(* A <= log n <= log 2 + log x <= 2 log x, and                               *)
(* t |log(x / n)| >= |x - n| / (2 x / t) (PERRON_SHARP_LOG_LOWER), so that   *)
(* the second bound holds.                                                   *)
(*                                                                           *)
(* PERRON_SHARP_MANGOLDT: the coefficients satisfy the hypothesis of         *)
(* PERRON_SHARP_SERIES with B = k = 1 (MANGOLDT_LE_LOG of Sieve/nt.ml). The  *)
(* sum of the first bounds over n <= N is at most                            *)
(* x^c / (T log 2) 18 c / (c - 1) <= 72 x^c / ((c - 1) T)                    *)
(* (PERRON_SHARP_MANGOLDT_SERIES; log 2 >= 1/2 by LOG_2_BOUNDS of            *)
(* Examples/mangoldt.ml), and that of the second bounds is at most           *)
(* 8 log x (2 + 2 (2 x / T) (1 + log x)) <= 16 log x + 96 x log^2 x / T      *)
(* (PERRON_SHARP_NEAR_SUM; 1 + log x <= 3 log x). So S of                    *)
(* PERRON_SHARP_SERIES can be 72 x^c / ((c - 1) T) + 96 x log^2 x / T +      *)
(* 16 log x, and the theorem holds with C = 768.                             *)
(* ------------------------------------------------------------------------- *)

let PERRON_SHARP_MANGOLDT_TERM = prove
 (`!x c t n A.
        &2 <= x /\ &0 <= c /\ c <= &2 /\ &0 < t /\ 1 <= n /\
        &0 <= A /\ A <= mangoldt n
        ==> A * (x / &n) rpow c / max (&1) (t * abs(log(x / &n)))
            <= x rpow c / (t * log(&2)) * (mangoldt n * &n rpow (--c)) +
               (&8 * log x) *
               (if &n < &2 * x
                then inv(max (&1) (abs(x - &n) / (&2 * x / t))) else &0)`,
  REPEAT STRIP_TAC THEN
  STRIP_ASSUME_TAC LOG_2_BOUNDS THEN
  SUBGOAL_THEN `&0 < x /\ &0 < &n` STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[REAL_OF_NUM_LT; LE_1] THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `&0 < x / &n` ASSUME_TAC THENL
   [ASM_SIMP_TAC[REAL_LT_DIV]; ALL_TAC] THEN
  SUBGOAL_THEN `log(&2) <= log x /\ mangoldt n <= log(&n)`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [MATCH_MP_TAC LOG_MONO_LE_IMP THEN ASM_REAL_ARITH_TAC;
      MATCH_MP_TAC MANGOLDT_LE_LOG THEN ASM_ARITH_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `&0 <= x rpow c / (t * log(&2)) * (mangoldt n * &n rpow (--c)) /\
    &0 <= (x / &n) rpow c`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [MATCH_MP_TAC REAL_LE_MUL THEN CONJ_TAC THENL
       [MATCH_MP_TAC REAL_LE_DIV THEN CONJ_TAC THENL
         [MATCH_MP_TAC RPOW_POS_LE THEN ASM_REAL_ARITH_TAC;
          MATCH_MP_TAC REAL_LE_MUL THEN ASM_REAL_ARITH_TAC];
        MATCH_MP_TAC REAL_LE_MUL THEN REWRITE_TAC[MANGOLDT_POS_LE] THEN
        MATCH_MP_TAC RPOW_POS_LE THEN REWRITE_TAC[REAL_POS]];
      MATCH_MP_TAC RPOW_POS_LE THEN ASM_SIMP_TAC[REAL_LT_IMP_LE]];
    ALL_TAC] THEN
  ASM_CASES_TAC `&n < &2 * x /\ x < &2 * &n` THENL
   [POP_ASSUM STRIP_ASSUME_TAC THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC(REAL_ARITH `&0 <= f /\ a <= g ==> a <= f + g`) THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC REAL_LE_TRANS THEN
    EXISTS_TAC
     `(&2 * log x) *
      &4 * inv(max (&1) (abs(x - &n) / (&2 * x / t)))` THEN
    CONJ_TAC THENL [ALL_TAC; REAL_ARITH_TAC] THEN
    MATCH_MP_TAC REAL_LE_MUL2 THEN ASM_REWRITE_TAC[] THEN
    REPEAT CONJ_TAC THENL
     [MP_TAC(SPECL [`&n`; `&2 * x`] LOG_MONO_LE_IMP) THEN
      ASM_SIMP_TAC[LOG_MUL; REAL_LT_IMP_LE; REAL_ARITH `&0 < &2`] THEN
      ASM_REAL_ARITH_TAC;
      MATCH_MP_TAC REAL_LE_DIV THEN ASM_REWRITE_TAC[] THEN REAL_ARITH_TAC;
      GEN_REWRITE_TAC LAND_CONV [real_div] THEN
      MATCH_MP_TAC REAL_LE_MUL2 THEN ASM_REWRITE_TAC[REAL_LE_INV_EQ] THEN
      REPEAT CONJ_TAC THENL
       [MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `&2 rpow c` THEN
        CONJ_TAC THENL
         [MATCH_MP_TAC RPOW_LE2 THEN
          ASM_SIMP_TAC[REAL_LT_IMP_LE; REAL_LE_LDIV_EQ] THEN
          ASM_REAL_ARITH_TAC;
          MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `&2 rpow &2` THEN
          CONJ_TAC THENL
           [MATCH_MP_TAC RPOW_MONO_LE THEN ASM_REAL_ARITH_TAC;
            REWRITE_TAC[RPOW_POW] THEN REAL_ARITH_TAC]];
        REAL_ARITH_TAC;
        MATCH_MP_TAC REAL_LE_INV2 THEN
        CONJ_TAC THENL [REAL_ARITH_TAC; ALL_TAC] THEN
        MATCH_MP_TAC(REAL_ARITH
         `a <= b ==> max (&1) a <= max (&1) b`) THEN
        SUBGOAL_THEN
         `abs(x - &n) / (&2 * x / t) = t * abs(x - &n) / (&2 * x)`
        SUBST1_TAC THENL
         [UNDISCH_TAC `&0 < x` THEN UNDISCH_TAC `&0 < t` THEN
          CONV_TAC REAL_FIELD;
          ALL_TAC] THEN
        MATCH_MP_TAC REAL_LE_LMUL THEN ASM_SIMP_TAC[REAL_LT_IMP_LE] THEN
        MATCH_MP_TAC PERRON_SHARP_LOG_LOWER THEN
        ASM_SIMP_TAC[REAL_LT_IMP_LE]]];
    ALL_TAC] THEN
  MATCH_MP_TAC(REAL_ARITH `a <= f /\ &0 <= g ==> a <= f + g`) THEN
  CONJ_TAC THENL
   [ALL_TAC;
    MATCH_MP_TAC REAL_LE_MUL THEN
    CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    COND_CASES_TAC THEN REWRITE_TAC[REAL_LE_REFL; REAL_LE_INV_EQ] THEN
    REAL_ARITH_TAC] THEN
  SUBGOAL_THEN `log(&2) <= abs(log(x / &n))` ASSUME_TAC THENL
   [ASM_SIMP_TAC[LOG_DIV] THEN
    FIRST_X_ASSUM(DISJ_CASES_TAC o MATCH_MP (REAL_ARITH
     `~(n < &2 * x /\ x < &2 * n) ==> &2 * x <= n \/ &2 * n <= x`)) THENL
     [MP_TAC(SPECL [`&2 * x`; `&n`] LOG_MONO_LE_IMP);
      MP_TAC(SPECL [`&2 * &n`; `x:real`] LOG_MONO_LE_IMP)] THEN
    ASM_SIMP_TAC[LOG_MUL; REAL_LT_MUL; REAL_ARITH `&0 < &2`] THEN
    REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `x rpow c / (t * log(&2)) * (mangoldt n * &n rpow (--c)) =
    mangoldt n * (x / &n) rpow c / (t * log(&2))`
  SUBST1_TAC THENL
   [REWRITE_TAC[RPOW_DIV; RPOW_NEG] THEN REWRITE_TAC[real_div] THEN
    REAL_ARITH_TAC;
    ALL_TAC] THEN
  MATCH_MP_TAC REAL_LE_MUL2 THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [MATCH_MP_TAC REAL_LE_DIV THEN ASM_REWRITE_TAC[] THEN REAL_ARITH_TAC;
    GEN_REWRITE_TAC BINOP_CONV [real_div] THEN
    MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC REAL_LE_INV2 THEN CONJ_TAC THENL
     [MATCH_MP_TAC REAL_LT_MUL THEN ASM_REAL_ARITH_TAC;
      MATCH_MP_TAC(REAL_ARITH `a <= b ==> a <= max (&1) b`) THEN
      MATCH_MP_TAC REAL_LE_LMUL THEN ASM_SIMP_TAC[REAL_LT_IMP_LE]]]);;

let PERRON_SHARP_MANGOLDT = prove
 (`?C. !a x c T.
        (!n. 1 <= n ==> norm(a n) <= mangoldt n) /\
        &2 <= x /\ &1 < c /\ c <= &2 /\ &2 * c <= T
        ==> norm(path_integral (linepath(Cx c - ii * Cx T,Cx c + ii * Cx T))
                               (\s. dseries a s * Cx x cpow s / s) -
                 Cx(&2) * Cx pi * ii * vsum {n | 1 <= n /\ &n <= x} a)
            <= C * (x rpow c / ((c - &1) * T) + x * log x pow 2 / T + log x)`,
  EXISTS_TAC `&768` THEN
  MAP_EVERY X_GEN_TAC [`a:num->complex`; `x:real`; `c:real`; `t:real`] THEN
  STRIP_TAC THEN STRIP_ASSUME_TAC LOG_2_BOUNDS THEN
  SUBGOAL_THEN `&0 < x /\ &0 < t /\ log(&2) <= log x` STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THENL
     [ASM_REAL_ARITH_TAC; ASM_REAL_ARITH_TAC;
      MATCH_MP_TAC LOG_MONO_LE_IMP THEN ASM_REAL_ARITH_TAC];
    ALL_TAC] THEN
  MATCH_MP_TAC REAL_LE_TRANS THEN
  EXISTS_TAC
   `&8 * (&72 * x rpow c / ((c - &1) * t) + &96 * x * log x pow 2 / t +
          &16 * log x)` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC PERRON_SHARP_SERIES THEN
    MAP_EVERY EXISTS_TAC [`&1`; `1`] THEN ASM_REWRITE_TAC[] THEN
    CONJ_TAC THENL
     [X_GEN_TAC `n:num` THEN DISCH_TAC THEN
      FIRST_X_ASSUM(MP_TAC o SPEC `n:num`) THEN
      MP_TAC(SPEC `n:num` MANGOLDT_LE_LOG) THEN
      ASM_SIMP_TAC[ARITH_RULE `1 <= n ==> ~(n = 0)`; REAL_POW_1] THEN
      REAL_ARITH_TAC;
      ALL_TAC] THEN
    X_GEN_TAC `N:num` THEN MATCH_MP_TAC REAL_LE_TRANS THEN
    EXISTS_TAC
     `sum(1..N)
       (\n. x rpow c / (t * log(&2)) * (mangoldt n * &n rpow (--c)) +
            (&8 * log x) *
            (if &n < &2 * x
             then inv(max (&1) (abs(x - &n) / (&2 * x / t))) else &0))` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC SUM_LE_NUMSEG THEN X_GEN_TAC `n:num` THEN STRIP_TAC THEN
      REWRITE_TAC[] THEN MATCH_MP_TAC PERRON_SHARP_MANGOLDT_TERM THEN
      ASM_SIMP_TAC[NORM_POS_LE; REAL_ARITH `&1 < c ==> &0 <= c`];
      ALL_TAC] THEN
    REWRITE_TAC[SUM_ADD_NUMSEG; SUM_LMUL] THEN
    MATCH_MP_TAC REAL_LE_ADD2 THEN CONJ_TAC THENL
     [MATCH_MP_TAC REAL_LE_TRANS THEN
      EXISTS_TAC `x rpow c / (t * log(&2)) * (&18 * c / (c - &1))` THEN
      CONJ_TAC THENL
       [MATCH_MP_TAC REAL_LE_LMUL THEN
        ASM_SIMP_TAC[PERRON_SHARP_MANGOLDT_SERIES] THEN
        MATCH_MP_TAC REAL_LE_DIV THEN CONJ_TAC THENL
         [MATCH_MP_TAC RPOW_POS_LE THEN ASM_REAL_ARITH_TAC;
          MATCH_MP_TAC REAL_LE_MUL THEN ASM_REAL_ARITH_TAC];
        ALL_TAC] THEN
      SUBGOAL_THEN
       `x rpow c / (t * log(&2)) * (&18 * c / (c - &1)) =
        x rpow c / ((c - &1) * t) * (&18 * c / log(&2))`
      SUBST1_TAC THENL
       [REWRITE_TAC[real_div; REAL_INV_MUL] THEN REAL_ARITH_TAC; ALL_TAC] THEN
      GEN_REWRITE_TAC RAND_CONV [REAL_MUL_SYM] THEN
      MATCH_MP_TAC REAL_LE_LMUL THEN CONJ_TAC THENL
       [MATCH_MP_TAC REAL_LE_DIV THEN CONJ_TAC THENL
         [MATCH_MP_TAC RPOW_POS_LE THEN ASM_REAL_ARITH_TAC;
          MATCH_MP_TAC REAL_LE_MUL THEN ASM_REAL_ARITH_TAC];
        MATCH_MP_TAC(REAL_ARITH `x <= &4 ==> &18 * x <= &72`) THEN
        ASM_SIMP_TAC[REAL_LE_LDIV_EQ;
                     REAL_ARITH `&1 / &2 <= l ==> &0 < l`] THEN
        ASM_REAL_ARITH_TAC];
      MATCH_MP_TAC REAL_LE_TRANS THEN
      EXISTS_TAC
       `(&8 * log x) * (&2 + &2 * (&2 * x / t) * (&1 + log x))` THEN
      CONJ_TAC THENL
       [MATCH_MP_TAC REAL_LE_LMUL THEN
        CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
        MATCH_MP_TAC PERRON_SHARP_NEAR_SUM THEN
        ASM_SIMP_TAC[REAL_LT_DIV; REAL_LT_MUL; REAL_ARITH `&0 < &2`] THEN
        ASM_REAL_ARITH_TAC;
        ALL_TAC] THEN
      MP_TAC(ISPECL [`x / t * log x`; `&1 + log x`; `&3 * log x`]
            REAL_LE_LMUL) THEN
      ANTS_TAC THENL
       [CONJ_TAC THENL
         [MATCH_MP_TAC REAL_LE_MUL THEN
          ASM_SIMP_TAC[REAL_LE_DIV; REAL_LT_IMP_LE] THEN ASM_REAL_ARITH_TAC;
          ASM_REAL_ARITH_TAC];
        REWRITE_TAC[real_div] THEN REAL_ARITH_TAC]];
    ALL_TAC] THEN
  MATCH_MP_TAC(REAL_ARITH
   `&0 <= p1 /\ &0 <= p2 /\ &0 <= p3
    ==> &8 * (&72 * p1 + &96 * p2 + &16 * p3) <= &768 * (p1 + p2 + p3)`) THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC REAL_LE_DIV THEN CONJ_TAC THENL
     [MATCH_MP_TAC RPOW_POS_LE THEN ASM_REAL_ARITH_TAC;
      MATCH_MP_TAC REAL_LE_MUL THEN ASM_REAL_ARITH_TAC];
    MATCH_MP_TAC REAL_LE_MUL THEN
    CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    MATCH_MP_TAC REAL_LE_DIV THEN REWRITE_TAC[REAL_LE_POW_2] THEN
    ASM_REAL_ARITH_TAC;
    ASM_REAL_ARITH_TAC]);;

prioritize_real();;
prioritize_num();;
