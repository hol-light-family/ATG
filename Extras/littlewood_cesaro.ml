(* ========================================================================= *)
(* The Cesaro sums of a(n) n^(-i t), uniformly in the real number t, for an  *)
(* entire function of polynomial growth whose zeros in Re s > 0 lie on the   *)
(* critical line: the sum of a(n) n^(-i t) (1 - n/x) over the n <= x is      *)
(* e x^b / (b (b + 1)), b = 1 - i t, with an error of at most                *)
(* C sqrt x (log K + (m + 1) log(|t| + 2)). This is the first step to        *)
(* Littlewood's bounds on the line Re s = 1.                                 *)
(*                                                                           *)
(*   LW_CESARO_TWIST                                                         *)
(*     |- ?C. !m K f e a t x.                                                *)
(*          vk_admissible m K f /\                                           *)
(*          (!s. f s = Cx(&0) /\ &0 < Re s ==> Re s = &1 / &2) /\            *)
(*          abs e <= &1 /\                                                   *)
(*          (!n. 1 <= n ==> norm(a n) <= mangoldt n) /\                      *)
(*          (!s. &1 < Re s                                                   *)
(*               ==> Cx e / (s - Cx(&1)) - complex_derivative f s / f s =    *)
(*                   dseries a s) /\                                         *)
(*          &1 <= x                                                          *)
(*          ==> norm(vsum {n | 1 <= n /\ &n <= x}                            *)
(*                        (\n. a n / Cx(&n) cpow (ii * Cx t) *               *)
(*                             Cx(&1 - &n / x)) -                            *)
(*                   Cx e * Cx x cpow (Cx(&1) - ii * Cx t) /                 *)
(*                   ((Cx(&1) - ii * Cx t) * (Cx(&2) - ii * Cx t)))          *)
(*              <= C * sqrt x * (log K + (&m + &1) * log(abs t + &2))        *)
(*   LW_POLE_PERRON                                                          *)
(*     |- !b x. Re b = &1 /\ &1 <= x                                         *)
(*              ==> ?R. !Th. &6 <= Th                                        *)
(*                           ==> norm(path_integral                          *)
(*                                     (linepath(Cx(&2) + ii * Cx(--Th),     *)
(*                                               Cx(&2) + ii * Cx Th))       *)
(*                                     (\s. cexp(s * Cx(log x)) /            *)
(*                                          (s * (s + Cx(&1))) / (s - b)) -  *)
(*                                    Cx(&2) * Cx pi * ii *                  *)
(*                                    (cexp(b * Cx(log x)) /                 *)
(*                                     (b * (b + Cx(&1))) - inv b +          *)
(*                                     inv(Cx x * (b + Cx(&1)))))            *)
(*                               <= R / Th                                   *)
(*   LW_SHIFT_ADMISSIBLE                                                     *)
(*     |- !m K f t. vk_admissible m K f                                      *)
(*                  ==> vk_admissible m (K * (abs t + &1) pow m)             *)
(*                                    (\s. f(s + ii * Cx t))                 *)
(*   LW_SHIFT_ZEROS                                                          *)
(*     |- !f t. (!s. f s = Cx(&0) /\ &0 < Re s ==> Re s = &1 / &2)           *)
(*              ==> (!s. f(s + ii * Cx t) = Cx(&0) /\ &0 < Re s              *)
(*                       ==> Re s = &1 / &2)                                 *)
(*   LW_SHIFT_DERIVATIVE                                                     *)
(*     |- !f t s. f holomorphic_on (:complex)                                *)
(*                ==> complex_derivative (\s. f(s + ii * Cx t)) s =          *)
(*                    complex_derivative f (s + ii * Cx t)                   *)
(*   LW_SHIFT_DSERIES                                                        *)
(*     |- !f a e t.                                                          *)
(*          f holomorphic_on (:complex) /\                                   *)
(*          (!s. &1 < Re s                                                   *)
(*               ==> Cx e / (s - Cx(&1)) - complex_derivative f s / f s =    *)
(*                   dseries a s)                                            *)
(*          ==> !s. &1 < Re s                                                *)
(*                  ==> Cx e / (s + ii * Cx t - Cx(&1)) -                    *)
(*                      complex_derivative (\s. f(s + ii * Cx t)) s /        *)
(*                      f(s + ii * Cx t) =                                   *)
(*                      dseries (\n. a n / Cx(&n) cpow (ii * Cx t)) s        *)
(*                                                                           *)
(* In the first theorem f is an admissible function in the sense of          *)
(* Extras/von_koch_zeta.ml (vk_admissible m K f: f is entire,                *)
(* |f(s)| <= K (|s| + 1)^m for Re s >= 1/10, K >= 1, and |f(2 + i u)| >= 1/4 *)
(* for all real u) whose zeros in Re s > 0 have the real part 1/2, a is a    *)
(* sequence with |a(n)| <= Lambda(n) (mangoldt, Examples/mangoldt.ml) and e  *)
(* a real number with |e| <= 1 such that e/(s - 1) - f'/f(s) is the          *)
(* Dirichlet series of a (dseries, Sieve/dseries.ml) for Re s > 1: the       *)
(* hypotheses of VON_KOCH_GENERAL_CESARO of Extras/von_koch_cesaro.ml. The   *)
(* conclusion is that theorem with the twist n^(-i t): for every real t and  *)
(* every x >= 1 the sum of the a(n) n^(-i t) (1 - n/x) over the n <= x is    *)
(* e x^b / (b (b + 1)), where b = 1 - i t, with an error of at most          *)
(* C sqrt x (log K + (m + 1) log(|t| + 2)), and C does not depend on f, a,   *)
(* e, m, K, t or x. For t = 0 the main term is e x / 2 and the error is at   *)
(* most C sqrt x (log K + m + 1): this is VON_KOCH_GENERAL_CESARO_SHARP of   *)
(* that file for a sequence with |a(n)| <= Lambda(n), up to the constant.    *)
(* The second theorem is the contribution of the pole that the shift by i t  *)
(* moves from 1 to b: the integral of x^s / (s (s + 1) (s - b)) from         *)
(* 2 - i Th to 2 + i Th is 2 pi i times the sum of the three residues, up to *)
(* R / Th, where R depends on b and x only. The last four theorems say that  *)
(* s |-> f(s + i t) is admissible, with the same m and with K (|t| + 1)^m in *)
(* the place of K; that its zeros in Re s > 0 are on the critical line if    *)
(* those of f are; that its derivative at s is f'(s + i t) if f is entire;   *)
(* and that the Dirichlet series of the a(n) n^(-i t) is                     *)
(* e/(s - b) - g'/g(s), where g(s) = f(s + i t).                             *)
(*                                                                           *)
(* All six are statements about a function f, a sequence a and numbers m,    *)
(* K, e, t, x, b, with the hypotheses written out, and their proofs use no   *)
(* proof of a Riemann hypothesis. The zeta function is the case f = Z,       *)
(* Z(s) = (s - 1) zeta(s), a = Lambda, e = 1, m = 2, K = 12                  *)
(* (VK_XI_ADMISSIBLE, VK_XI_LD_DSERIES), in which the hypothesis on the      *)
(* zeros is the Riemann hypothesis, the theorem RH_MAIN_RIEMANN_HYPOTHESIS   *)
(* of RH/riemann_hypothesis.ml (VK_XI_ZERO_HALF); the L-function of a        *)
(* non-principal character chi modulo q is the case a = chi Lambda, e = 0,   *)
(* m = 2, K = 11 q (Extras/grh_character_sums.ml). These cases are made in   *)
(* Extras/littlewood_line_one.ml and Extras/littlewood_lfunctions.ml: there  *)
(* the sums of this file, by a summation by parts                            *)
(* (Extras/littlewood_summation.ml), bound the logarithmic derivative and    *)
(* then the function itself on the line Re s = 1 by a constant times         *)
(* log log.                                                                  *)
(*                                                                           *)
(* The bounds on the line 1 are due to J. E. Littlewood: on the Riemann      *)
(* hypothesis zeta(1 + i t) and 1 / zeta(1 + i t) are O(log log t), and the  *)
(* upper limits of their quotients by log log t are at most 2 exp(gamma) and *)
(* 12 exp(gamma) / pi^2 (three papers in the Proceedings of the London       *)
(* Mathematical Society, second series, volumes 24 and 27, the last two of   *)
(* 1928, one of them for L(1, chi) and the class number; see                 *)
(* E. C. Titchmarsh, The theory of the Riemann zeta-function, chapter XIV,   *)
(* and H. L. Montgomery and R. C. Vaughan, Multiplicative number theory I,   *)
(* chapter 13). The two constants are not proved in these files. The books   *)
(* smooth the sum over the prime powers with the weight exp(-n/x) and move   *)
(* the contour with the gamma function. Here the weight is 1 - n/x, the one  *)
(* for which Perron's formula and the bounds for the kernel are in           *)
(* Extras/von_koch_cesaro.ml (the explicit formula with this weight is       *)
(* classical for the zeta function: A. E. Ingham, The distribution of prime  *)
(* numbers, 1932, chapter IV, for psi_1), and the contour stays in the       *)
(* half-plane Re s > 0: no functional equation and no gamma function.        *)
(*                                                                           *)
(* Notation. b = 1 - i t; g(s) = f(s + i t); E(s) = x^s / (s (s + 1)) is the *)
(* Cesaro kernel, written cexp(s * Cx(log x)) / (s * (s + Cx(&1))) as        *)
(* Perron's formula writes it; D(s) is the Dirichlet series of the           *)
(* a(n) n^(-i t); W is the sum of the a(n) n^(-i t) (1 - n/x) over the       *)
(* n <= x; P = x^b / (b (b + 1)) - 1/b + 1/(x (b + 1)); and                  *)
(* X = log K + (m + 1) log(|t| + 2). The height of the rectangle is written  *)
(* Th.                                                                       *)
(*                                                                           *)
(* The route.                                                                *)
(* - The shift. As |s + i t| + 1 <= (|t| + 1) (|s| + 1), the function g is   *)
(*   admissible with m and K (|t| + 1)^m (LW_SHIFT_ADMISSIBLE); a zero of g  *)
(*   is a zero of f with the same real part (LW_SHIFT_ZEROS);                *)
(*   g'(s) = f'(s + i t) (LW_SHIFT_DERIVATIVE); and for Re s > 1 the value   *)
(*   of e/(s - b) - g'/g at s is that of e/(s - 1) - f'/f at s + i t, which  *)
(*   is D(s) (LW_SHIFT_DSERIES). So g has the properties that the theorems   *)
(*   of von Koch ask of f, except that the first term has its pole at b and  *)
(*   not at 1.                                                               *)
(* - The theorem for a kernel, VON_KOCH_GENERAL_KERNEL of                    *)
(*   Extras/von_koch_cesaro.ml, asks for no Dirichlet series. It is applied  *)
(*   to g with e = 0, so that the function in it is -g'/g(s), which is       *)
(*   D(s) - e/(s - b) on the line Re s = 2; to the kernel E with N = 1 and   *)
(*   A = 81 sqrt x (VKC_KERNEL_HOLOMORPHIC, VKC_KERNEL_DECAY,                *)
(*   VKC_KERNEL_STRIP); and to S = W - e P. Its hypothesis on S is that the  *)
(*   integral of (D(s) - e/(s - b)) E(s) from 2 - i Th to 2 + i Th is        *)
(*   2 pi i S up to R / Th, for every Th >= 6 (LW_TWIST_RIGHT_EDGE). The     *)
(*   integral of D(s) E(s) is 2 pi i W up to 384 x^2 / Th: this is Perron's  *)
(*   formula VK_PERRON of Extras/von_koch_contour.ml for the sequence        *)
(*   a(n) n^(-i t), which is at most Lambda(n) in absolute value as          *)
(*   |n^(-i t)| = 1 (VK_MANGOLDT_BOUND, VK_LAMBDA_SERIES). The integral of   *)
(*   E(s)/(s - b) is 2 pi i P up to R0 / Th: this is the second theorem.     *)
(* - The pole term (LW_POLE_PERRON). The function                            *)
(*   E(s)/(s - b) = x^s / (s (s + 1) (s - b)) has the simple poles b, 0 and  *)
(*   -1, which are distinct as Re b = 1, with the residues                   *)
(*   x^b / (b (b + 1)), -1/b and 1/(x (b + 1)), whose sum is P. By partial   *)
(*   fractions it is                                                         *)
(*   x^s (1/(b (b + 1) (s - b)) - 1/(b s) + 1/((b + 1) (s + 1))), and        *)
(*   Cauchy's integral formula on the boundary of the rectangle              *)
(*   [-Th,2] x [-Th,Th] (rh_rectangle_path of RH/rh_rectangle.ml, with the   *)
(*   winding number 1 about the inner points) gives the integral of          *)
(*   x^s / (s - z) as 2 pi i x^z for z inside (LW_POLE_CAUCHY). So for       *)
(*   Th > 1 and Th > |Im b| the integral over the boundary is 2 pi i P       *)
(*   (LW_POLE_RECTANGLE). If |s| >= p, |s + 1| >= p, |s - b| >= 1 and        *)
(*   Re s <= 2, then the integrand is at most x^2 / p^2 in absolute value    *)
(*   (LW_POLE_BOUND). For Th >= |Im b| + 1 this holds with p = Th/2 on the   *)
(*   lower, the upper and the left side, each of a length of at most 2 Th:   *)
(*   the three sides give at most 24 x^2 / Th together. For                  *)
(*   6 <= Th < |Im b| + 1 it holds with p = 2 on the right side, and the     *)
(*   integral over that side is at most x^2 (|Im b| + 1). So                 *)
(*   R = 24 x^2 + (|Im b| + 1) (x^2 (|Im b| + 1) + 2 pi |P|) serves for      *)
(*   every Th >= 6. It depends on b and x; the theorem for a kernel does not *)
(*   use R in its bound.                                                     *)
(* - The conclusion (LW_CESARO_TWIST). The theorem for a kernel gives        *)
(*   |S| <= 81 C sqrt x (log K + m log(|t| + 1) + (m + 1) log 2), which is   *)
(*   at most 162 |C| sqrt x X (LW_TWIST_LOG_BOUND). And                      *)
(*   W - e x^b / (b (b + 1)) is S - e (1/(x (b + 1)) - 1/b), where the last  *)
(*   term is at most 3/2 in absolute value, as |e| <= 1, |b| >= 1,           *)
(*   |b + 1| >= 2 and x >= 1; and 3/2 <= 3 sqrt x X, as X >= log 2 >= 1/2.   *)
(*                                                                           *)
(* The file needs Extras/von_koch_cesaro.ml (VON_KOCH_GENERAL_KERNEL,        *)
(* VKC_KERNEL_HOLOMORPHIC, VKC_KERNEL_DECAY, VKC_KERNEL_STRIP),              *)
(* Extras/von_koch_zeta.ml (vk_admissible), Extras/von_koch_contour.ml       *)
(* (VK_PERRON, VK_PERRON_INTEGRABLE, VK_MANGOLDT_BOUND, VK_LAMBDA_SERIES,    *)
(* VK_RECTANGLE_SIDES) and RH/rh_rectangle.ml (rh_rectangle_path,            *)
(* RH_RECTANGLE_PATH). Of HOL Light it uses                                  *)
(* CAUCHY_INTEGRAL_FORMULA_CONVEX_SIMPLE, WINDING_NUMBER_RECTANGLE,          *)
(* IN_INTERVAL_CX_II and the lemmas on path integrals of                     *)
(* Multivariate/cauchy.ml, KERNEL_HOLOMORPHIC, SEGMENT_VERTICAL_LINE,        *)
(* SEGMENT_COMPONENTS and SIDE_INTEGRAL_BOUND (Sieve/perron.ml),             *)
(* NORM_DIV_CPOW_NUM (Sieve/dseries.ml), REAL_LE_DIV_BOTH (Sieve/nt.ml),     *)
(* REAL_LE_LMUL_ABS (ANT/algmisc.ml) and LOG_2_BOUNDS                        *)
(* (Examples/mangoldt.ml). All of these are read by the load of              *)
(* Extras/von_koch_cesaro.ml, which reads the proof of the Riemann           *)
(* hypothesis first.                                                         *)
(* ========================================================================= *)

type_invention_error := false;;
needs "Extras/von_koch_cesaro.ml";;
type_invention_error := false;;
needs "Extras/von_koch_zeta.ml";;
type_invention_error := false;;
needs "Extras/von_koch_contour.ml";;
type_invention_error := false;;
needs "RH/rh_rectangle.ml";;
type_invention_error := false;;
needs "Examples/mangoldt.ml";;
needs "ANT/algmisc.ml";;
needs "Multivariate/cauchy.ml";;
needs "Sieve/nt.ml";;
needs "Sieve/dseries.ml";;
needs "Sieve/perron.ml";;
prioritize_num();;
prioritize_complex();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* The shift by i t, for a real number t. Let g(s) = f(s + i t).             *)
(* LW_SHIFT_ADMISSIBLE: if f is admissible with m and K, then g is           *)
(* admissible with m and K (|t| + 1)^m. For g is entire; K (|t| + 1)^m >= 1; *)
(* for Re s >= 1/10 the point s + i t has the same real part and             *)
(* |s + i t| + 1 <= (|t| + 1) (|s| + 1), so that                             *)
(* |g(s)| <= K (|t| + 1)^m (|s| + 1)^m; and g(2 + i u) = f(2 + i (u + t)).   *)
(* LW_SHIFT_ZEROS: a zero s of g is the zero s + i t of f, with the same     *)
(* real part.                                                                *)
(* LW_SHIFT_DERIVATIVE: if f is entire, then g'(s) = f'(s + i t), by the     *)
(* chain rule. (The chain rule for a shift is also                           *)
(* HAS_COMPLEX_DERIVATIVE_SHIFT of Modular/weierstrass.ml; that file is not  *)
(* read here.)                                                               *)
(* LW_SHIFT_DSERIES: if e/(s - 1) - f'/f(s) is the Dirichlet series of a for *)
(* Re s > 1, then e/(s + i t - 1) - g'/g(s) is the Dirichlet series of the   *)
(* a(n) n^(-i t) there. For g'(s) = f'(s + i t) (LW_SHIFT_DERIVATIVE), and   *)
(* n^(-(s + i t)) = n^(-s) n^(-i t).                                         *)
(* ------------------------------------------------------------------------- *)

let LW_SHIFT_ADMISSIBLE = prove
 (`!m K f t. vk_admissible m K f
             ==> vk_admissible m (K * (abs t + &1) pow m)
                               (\s. f(s + ii * Cx t))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[vk_admissible] THEN STRIP_TAC THEN
  REPEAT CONJ_TAC THENL
   [MP_TAC(ISPECL [`\s:complex. s + ii * Cx t`; `f:complex->complex`;
                   `(:complex)`; `(:complex)`] HOLOMORPHIC_ON_COMPOSE_GEN) THEN
    ASM_REWRITE_TAC[o_DEF; IN_UNIV] THEN DISCH_THEN MATCH_MP_TAC THEN
    SIMP_TAC[HOLOMORPHIC_ON_ADD; HOLOMORPHIC_ON_ID; HOLOMORPHIC_ON_CONST];
    MATCH_MP_TAC(REAL_ARITH `&1 <= K /\ K * &1 <= K * y ==> &1 <= K * y`) THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC REAL_LE_LMUL THEN
    CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    MATCH_MP_TAC REAL_POW_LE_1 THEN REAL_ARITH_TAC;
    X_GEN_TAC `s:complex` THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `s + ii * Cx t`) THEN
    ASM_REWRITE_TAC[RE_ADD; RE_MUL_II; IM_CX; REAL_NEG_0; REAL_ADD_RID] THEN
    MATCH_MP_TAC(REAL_ARITH `b <= c ==> a <= b ==> a <= c`) THEN
    REWRITE_TAC[GSYM REAL_MUL_ASSOC; GSYM REAL_POW_MUL] THEN
    MATCH_MP_TAC REAL_LE_LMUL THEN
    CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    MATCH_MP_TAC REAL_POW_LE2 THEN
    CONJ_TAC THENL [NORM_ARITH_TAC; ALL_TAC] THEN
    MATCH_MP_TAC(REAL_ARITH
     `n <= s + t /\ &0 <= s * t ==> n + &1 <= (t + &1) * (s + &1)`) THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC(NORM_ARITH
       `norm y = t ==> norm(s + y) <= norm s + t`) THEN
      REWRITE_TAC[COMPLEX_NORM_MUL; COMPLEX_NORM_II; COMPLEX_NORM_CX;
                  REAL_MUL_LID];
      MATCH_MP_TAC REAL_LE_MUL THEN REWRITE_TAC[NORM_POS_LE; REAL_ABS_POS]];
    X_GEN_TAC `u:real` THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `u + t:real`) THEN
    REWRITE_TAC[CX_ADD; COMPLEX_ADD_LDISTRIB; COMPLEX_ADD_ASSOC]]);;

let LW_SHIFT_ZEROS = prove
 (`!f t. (!s. f s = Cx(&0) /\ &0 < Re s ==> Re s = &1 / &2)
         ==> (!s. f(s + ii * Cx t) = Cx(&0) /\ &0 < Re s
                  ==> Re s = &1 / &2)`,
  REPEAT STRIP_TAC THEN FIRST_X_ASSUM(MP_TAC o SPEC `s + ii * Cx t`) THEN
  ASM_REWRITE_TAC[RE_ADD; RE_MUL_II; IM_CX; REAL_NEG_0; REAL_ADD_RID]);;

let LW_SHIFT_DERIVATIVE = prove
 (`!f t s. f holomorphic_on (:complex)
           ==> complex_derivative (\s. f(s + ii * Cx t)) s =
               complex_derivative f (s + ii * Cx t)`,
  REPEAT STRIP_TAC THEN
  MATCH_MP_TAC HAS_COMPLEX_DERIVATIVE_DERIVATIVE THEN
  MP_TAC(ISPECL [`\s:complex. s + ii * Cx t`; `f:complex->complex`;
                 `Cx(&1)`; `complex_derivative f (s + ii * Cx t)`;
                 `s:complex`] COMPLEX_DIFF_CHAIN_AT) THEN
  REWRITE_TAC[o_DEF; COMPLEX_MUL_RID] THEN DISCH_THEN MATCH_MP_TAC THEN
  CONJ_TAC THENL
   [COMPLEX_DIFF_TAC THEN REWRITE_TAC[COMPLEX_ADD_RID];
    REWRITE_TAC[HAS_COMPLEX_DERIVATIVE_DIFFERENTIABLE] THEN
    MATCH_MP_TAC HOLOMORPHIC_ON_IMP_DIFFERENTIABLE_AT THEN
    EXISTS_TAC `(:complex)` THEN ASM_REWRITE_TAC[OPEN_UNIV; IN_UNIV]]);;

let LW_SHIFT_DSERIES = prove
 (`!f a e t.
        f holomorphic_on (:complex) /\
        (!s. &1 < Re s
             ==> Cx e / (s - Cx(&1)) - complex_derivative f s / f s =
                 dseries a s)
        ==> !s. &1 < Re s
                ==> Cx e / (s + ii * Cx t - Cx(&1)) -
                    complex_derivative (\s. f(s + ii * Cx t)) s /
                    f(s + ii * Cx t) =
                    dseries (\n. a n / Cx(&n) cpow (ii * Cx t)) s`,
  REPEAT STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `s + ii * Cx t`) THEN
  ASM_SIMP_TAC[LW_SHIFT_DERIVATIVE; RE_ADD; RE_MUL_II; IM_CX; REAL_NEG_0;
               REAL_ADD_RID] THEN
  REWRITE_TAC[COMPLEX_RING `(s + i) - c = s + i - c:complex`] THEN
  DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[dseries] THEN
  AP_TERM_TAC THEN REWRITE_TAC[FUN_EQ_THM] THEN X_GEN_TAC `n:num` THEN
  REWRITE_TAC[CPOW_ADD; complex_div; COMPLEX_INV_MUL] THEN
  CONV_TAC COMPLEX_RING);;

(* ------------------------------------------------------------------------- *)
(* The pole term: the integrand x^s / (s (s + 1) (s - b)), written           *)
(* cexp(s * Cx(log x)) / (s * (s + Cx(&1))) / (s - b), for Re b = 1.         *)
(* LW_POLE_BOUND: for x >= 1, at a point s with Re s <= 2, |s| >= p,         *)
(* |s + 1| >= p and |s - b| >= 1, where p > 0, the integrand is at most      *)
(* x^2 / p^2 in absolute value, as |x^s| = x^(Re s) <= x^2.                  *)
(* LW_POLE_INTEGRABLE: the integrand is integrable over the segment from     *)
(* 2 - i Th to 2 + i Th, the right side of the rectangle, for every Th: it   *)
(* is holomorphic in Re s > 1 (KERNEL_HOLOMORPHIC of Sieve/perron.ml, and    *)
(* s - b is not 0 there).                                                    *)
(* ------------------------------------------------------------------------- *)

let LW_POLE_BOUND = prove
 (`!x b s p. &1 <= x /\ Re s <= &2 /\ &0 < p /\ p <= norm s /\
             p <= norm(s + Cx(&1)) /\ &1 <= norm(s - b)
             ==> norm(cexp(s * Cx(log x)) / (s * (s + Cx(&1))) / (s - b))
                 <= x pow 2 / p pow 2`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[COMPLEX_NORM_DIV; NORM_CEXP; RE_MUL_CX; COMPLEX_NORM_MUL] THEN
  TRANS_TAC REAL_LE_TRANS
   `exp(Re s * log x) / (norm s * norm(s + Cx(&1)))` THEN
  CONJ_TAC THENL
   [GEN_REWRITE_TAC RAND_CONV [GSYM REAL_DIV_1] THEN
    MATCH_MP_TAC REAL_LE_DIV_BOTH THEN
    ASM_SIMP_TAC[REAL_LE_REFL; REAL_LT_01; REAL_LE_DIV; REAL_EXP_POS_LE;
                 REAL_LE_MUL; NORM_POS_LE];
    MATCH_MP_TAC REAL_LE_DIV_BOTH THEN
    ASM_SIMP_TAC[REAL_EXP_POS_LE; REAL_POW_LT] THEN CONJ_TAC THENL
     [SUBGOAL_THEN `x pow 2 = exp(&2 * log x)` SUBST1_TAC THENL
       [ASM_SIMP_TAC[REAL_EXP_N; EXP_LOG; REAL_ARITH `&1 <= x ==> &0 < x`];
        REWRITE_TAC[REAL_EXP_MONO_LE] THEN MATCH_MP_TAC REAL_LE_RMUL THEN
        ASM_SIMP_TAC[LOG_POS]];
      REWRITE_TAC[REAL_POW_2] THEN MATCH_MP_TAC REAL_LE_MUL2 THEN
      ASM_REAL_ARITH_TAC]]);;

let LW_POLE_INTEGRABLE = prove
 (`!x b Th. Re b = &1
            ==> (\s. cexp(s * Cx(log x)) / (s * (s + Cx(&1))) / (s - b))
                path_integrable_on
                linepath(Cx(&2) + ii * Cx(--Th),Cx(&2) + ii * Cx Th)`,
  REPEAT STRIP_TAC THEN
  MATCH_MP_TAC PATH_INTEGRABLE_CONTINUOUS_LINEPATH THEN
  MATCH_MP_TAC CONTINUOUS_ON_SUBSET THEN EXISTS_TAC `{s | Re s > &1}` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC HOLOMORPHIC_ON_IMP_CONTINUOUS_ON THEN
    MATCH_MP_TAC HOLOMORPHIC_ON_DIV THEN REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC KERNEL_HOLOMORPHIC;
      SIMP_TAC[HOLOMORPHIC_ON_SUB; HOLOMORPHIC_ON_ID; HOLOMORPHIC_ON_CONST];
      ALL_TAC] THEN
    REWRITE_TAC[IN_ELIM_THM; real_gt] THEN X_GEN_TAC `s:complex` THEN
    DISCH_TAC THEN TRY CONJ_TAC THEN DISCH_THEN(MP_TAC o AP_TERM `Re`) THEN
    REWRITE_TAC[RE_NEG; RE_CX; RE_SUB] THEN ASM_REAL_ARITH_TAC;
    REWRITE_TAC[CX_NEG; COMPLEX_MUL_RNEG; GSYM complex_sub] THEN
    REWRITE_TAC[SUBSET; IN_ELIM_THM; real_gt] THEN X_GEN_TAC `s:complex` THEN
    DISCH_THEN(SUBST1_TAC o MATCH_MP SEGMENT_VERTICAL_LINE) THEN
    REAL_ARITH_TAC]);;

(* ------------------------------------------------------------------------- *)
(* The integral over the boundary of the rectangle [-Th,2] x [-Th,Th].       *)
(* LW_POLE_CAUCHY: Cauchy's integral formula for the entire function x^s     *)
(* (written cexp(s * Cx l), l any real number) on the boundary of a          *)
(* rectangle [a,b] x [c,d]: for a point z inside, the integral of            *)
(* x^s / (s - z) over rh_rectangle_path a b c d is 2 pi i x^z                *)
(* (CAUCHY_INTEGRAL_FORMULA_CONVEX_SIMPLE on the whole plane; the path is    *)
(* closed and does not meet z by RH_RECTANGLE_PATH, and its winding number   *)
(* about z is 1 by WINDING_NUMBER_RECTANGLE).                                *)
(* LW_POLE_RECTANGLE: for Re b = 1, x > 0, Th > 1 and Th > |Im b| the        *)
(* integral of the integrand over the boundary is 2 pi i P,                  *)
(* P = x^b / (b (b + 1)) - 1/b + 1/(x (b + 1)). The points b, 0 and -1 are   *)
(* inside the rectangle, so they are not on the path, where the integrand is *)
(* x^s / (b (b + 1) (s - b)) - x^s / (b s) + x^s / ((b + 1) (s + 1)); the    *)
(* three integrals are 2 pi i times x^b, x^0 = 1 and x^(-1) = 1/x.           *)
(* ------------------------------------------------------------------------- *)

let LW_POLE_CAUCHY = prove
 (`!l z a b c d.
        a < Re z /\ Re z < b /\ c < Im z /\ Im z < d
        ==> ((\s. cexp(s * Cx l) / (s - z)) has_path_integral
             Cx(&2) * Cx pi * ii * cexp(z * Cx l))
            (rh_rectangle_path a b c d)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`a:real`; `b:real`; `c:real`; `d:real`] RH_RECTANGLE_PATH) THEN
  ANTS_TAC THENL [ASM_REAL_ARITH_TAC; STRIP_TAC] THEN
  MP_TAC(ISPECL
   [`\s. cexp(s * Cx l)`; `(:complex)`; `rh_rectangle_path a b c d`;
    `z:complex`] CAUCHY_INTEGRAL_FORMULA_CONVEX_SIMPLE) THEN
  ASM_REWRITE_TAC[CONVEX_UNIV; INTERIOR_UNIV; IN_UNIV] THEN ANTS_TAC THENL
   [CONJ_TAC THENL
     [GEN_REWRITE_TAC LAND_CONV [GSYM o_DEF] THEN
      MATCH_MP_TAC HOLOMORPHIC_ON_COMPOSE THEN
      SIMP_TAC[HOLOMORPHIC_ON_MUL; HOLOMORPHIC_ON_ID; HOLOMORPHIC_ON_CONST;
               HOLOMORPHIC_ON_CEXP];
      FIRST_X_ASSUM(MATCH_MP_TAC o MATCH_MP (SET_RULE
       `p SUBSET s DIFF t ==> z IN t ==> p SUBSET (:complex) DELETE z`)) THEN
      ASM_REWRITE_TAC[IN_INTERVAL_CX_II]];
    ASM_SIMP_TAC[rh_rectangle_path; WINDING_NUMBER_RECTANGLE;
                 COMPLEX_MUL_LID]]);;

let LW_POLE_RECTANGLE = prove
 (`!b x Th. Re b = &1 /\ &0 < x /\ &1 < Th /\ abs(Im b) < Th
            ==> ((\s. cexp(s * Cx(log x)) / (s * (s + Cx(&1))) / (s - b))
                 has_path_integral
                 Cx(&2) * Cx pi * ii *
                 (cexp(b * Cx(log x)) / (b * (b + Cx(&1))) - inv b +
                  inv(Cx x * (b + Cx(&1)))))
                (rh_rectangle_path (--Th) (&2) (--Th) Th)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `~(b = Cx(&0)) /\ ~(b = --Cx(&1))` STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN DISCH_THEN(MP_TAC o AP_TERM `Re`) THEN
    ASM_REWRITE_TAC[RE_NEG; RE_CX] THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  MATCH_MP_TAC HAS_PATH_INTEGRAL_EQ THEN
  EXISTS_TAC
   `\s. inv(b * (b + Cx(&1))) * cexp(s * Cx(log x)) / (s - b) +
        --inv b * cexp(s * Cx(log x)) / (s - Cx(&0)) +
        inv(b + Cx(&1)) * cexp(s * Cx(log x)) / (s - --Cx(&1))` THEN
  CONJ_TAC THENL
   [X_GEN_TAC `s:complex` THEN DISCH_TAC THEN REWRITE_TAC[] THEN
    SUBGOAL_THEN `~(s = b) /\ ~(s = Cx(&0)) /\ ~(s = --Cx(&1))` MP_TAC THENL
     [MP_TAC(SPECL [`--Th:real`; `&2:real`; `--Th:real`; `Th:real`]
        RH_RECTANGLE_PATH) THEN
      ANTS_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
      DISCH_THEN(MP_TAC o SPEC `s:complex` o REWRITE_RULE[SUBSET] o
                 CONJUNCT2 o CONJUNCT2) THEN
      ASM_REWRITE_TAC[IN_DIFF; IN_INTERVAL_CX_II] THEN
      DISCH_THEN(MP_TAC o CONJUNCT2) THEN
      REWRITE_TAC[GSYM DE_MORGAN_THM; CONTRAPOS_THM] THEN
      DISCH_THEN(REPEAT_TCL DISJ_CASES_THEN SUBST1_TAC) THEN
      ASM_REWRITE_TAC[RE_CX; IM_CX; RE_NEG; IM_NEG] THEN ASM_REAL_ARITH_TAC;
      MAP_EVERY UNDISCH_TAC [`~(b = Cx(&0))`; `~(b = --Cx(&1))`] THEN
      CONV_TAC COMPLEX_FIELD];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `Cx(&2) * Cx pi * ii *
    (cexp(b * Cx(log x)) / (b * (b + Cx(&1))) - inv b +
     inv(Cx x * (b + Cx(&1)))) =
    inv(b * (b + Cx(&1))) * Cx(&2) * Cx pi * ii * cexp(b * Cx(log x)) +
    --inv b * Cx(&2) * Cx pi * ii * cexp(Cx(&0) * Cx(log x)) +
    inv(b + Cx(&1)) * Cx(&2) * Cx pi * ii * cexp(--Cx(&1) * Cx(log x))`
  SUBST1_TAC THENL
   [REWRITE_TAC[COMPLEX_MUL_LZERO; CEXP_0; COMPLEX_MUL_LNEG; COMPLEX_MUL_LID;
                CEXP_NEG; GSYM CX_EXP] THEN
    ASM_SIMP_TAC[EXP_LOG] THEN REWRITE_TAC[complex_div; COMPLEX_INV_MUL] THEN
    CONV_TAC COMPLEX_RING;
    ALL_TAC] THEN
  REPEAT(MATCH_MP_TAC HAS_PATH_INTEGRAL_ADD THEN CONJ_TAC) THEN
  MATCH_MP_TAC HAS_PATH_INTEGRAL_COMPLEX_LMUL THEN
  MATCH_MP_TAC LW_POLE_CAUCHY THEN
  ASM_REWRITE_TAC[RE_CX; IM_CX; RE_NEG; IM_NEG] THEN ASM_REAL_ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* The integral over the right side (LW_POLE_PERRON). Let T1 = |Im b| + 1    *)
(* and v = 2 pi i P. For Th >= T1 the integral over the boundary is v        *)
(* (LW_POLE_RECTANGLE), and it is the sum of the integrals over the four     *)
(* sides (VK_RECTANGLE_SIDES of Extras/von_koch_contour.ml). A point u of    *)
(* the lower or the upper side has |Im u| = Th, so that |u| >= Th,           *)
(* |u + 1| >= Th and |u - b| >= Th - |Im b| >= 1; a point of the left side   *)
(* has Re u = -Th, so that |u| >= Th, |u + 1| >= Th - 1 >= Th/2 and          *)
(* |u - b| >= Th + 1. By LW_POLE_BOUND with p = Th/2 the integrand is at     *)
(* most x^2 / (Th/2)^2 on these sides, each of a length of at most 2 Th      *)
(* (SIDE_INTEGRAL_BOUND of Sieve/perron.ml): the integral over the right     *)
(* side differs from v by at most 3 (x^2 / (Th/2)^2) 2 Th = 24 x^2 / Th. For *)
(* 6 <= Th < T1 a point u of the right side has Re u = 2, so that |u| >= 2,  *)
(* |u + 1| >= 2 and |u - b| >= 1: the integrand is at most x^2 / 4, the      *)
(* integral at most (x^2 / 4) 2 T1 <= x^2 T1, and it differs from v by at    *)
(* most x^2 T1 + |v| <= T1 (x^2 T1 + |v|) / Th. So                           *)
(* R = 24 x^2 + T1 (x^2 T1 + |v|) serves in both cases.                      *)
(* ------------------------------------------------------------------------- *)

let LW_POLE_PERRON = prove
 (`!b x. Re b = &1 /\ &1 <= x
        ==> ?R. !Th. &6 <= Th
                     ==> norm(path_integral
                               (linepath(Cx(&2) + ii * Cx(--Th),
                                         Cx(&2) + ii * Cx Th))
                               (\s. cexp(s * Cx(log x)) /
                                    (s * (s + Cx(&1))) / (s - b)) -
                              Cx(&2) * Cx pi * ii *
                              (cexp(b * Cx(log x)) / (b * (b + Cx(&1))) -
                               inv b + inv(Cx x * (b + Cx(&1)))))
                         <= R / Th`,
  REPEAT STRIP_TAC THEN
  ABBREV_TAC
   `h = \s. cexp(s * Cx(log x)) / (s * (s + Cx(&1))) / (s - b)` THEN
  ABBREV_TAC
   `v = Cx(&2) * Cx pi * ii *
        (cexp(b * Cx(log x)) / (b * (b + Cx(&1))) - inv b +
         inv(Cx x * (b + Cx(&1))))` THEN
  ABBREV_TAC `T1 = abs(Im b) + &1` THEN
  EXISTS_TAC `&24 * x pow 2 + T1 * (x pow 2 * T1 + norm(v:complex))` THEN
  X_GEN_TAC `Th:real` THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `&0 < x /\ &0 < Th /\ &0 <= x pow 2 /\ &0 <= x pow 2 * T1 /\ &0 <= T1`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[REAL_LE_POW_2] THEN REPEAT CONJ_TAC THEN
    TRY(MATCH_MP_TAC REAL_LE_MUL THEN REWRITE_TAC[REAL_LE_POW_2]) THEN
    ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  ASM_CASES_TAC `T1 <= Th` THENL
   [TRANS_TAC REAL_LE_TRANS `&3 * (x pow 2 / (Th / &2) pow 2 * &2 * Th)` THEN
    CONJ_TAC THENL
     [ALL_TAC;
      SUBGOAL_THEN
       `&3 * (x pow 2 / (Th / &2) pow 2 * &2 * Th) = (&24 * x pow 2) / Th`
      SUBST1_TAC THENL
       [UNDISCH_TAC `&0 < Th` THEN CONV_TAC REAL_FIELD; ALL_TAC] THEN
      ASM_SIMP_TAC[REAL_LE_DIV2_EQ; REAL_LE_ADDR] THEN
      MATCH_MP_TAC REAL_LE_MUL THEN ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC REAL_LE_ADD THEN ASM_REWRITE_TAC[NORM_POS_LE]] THEN
    SUBGOAL_THEN
     `!u. Re u <= &2 /\ (abs(Im u) = Th \/ Re u = --Th)
          ==> norm((h:complex->complex) u) <= x pow 2 / (Th / &2) pow 2`
    ASSUME_TAC THENL
     [GEN_TAC THEN STRIP_TAC THEN EXPAND_TAC "h" THEN REWRITE_TAC[] THEN
      MATCH_MP_TAC LW_POLE_BOUND THEN ASM_REWRITE_TAC[] THEN
      MP_TAC(SPEC `u:complex` COMPLEX_NORM_GE_RE_IM) THEN
      MP_TAC(SPEC `u + Cx(&1)` COMPLEX_NORM_GE_RE_IM) THEN
      MP_TAC(SPEC `u - b:complex` COMPLEX_NORM_GE_RE_IM) THEN
      REWRITE_TAC[RE_ADD; IM_ADD; RE_SUB; IM_SUB; RE_CX; IM_CX] THEN
      ASM_REAL_ARITH_TAC;
      ALL_TAC] THEN
    MP_TAC(SPECL [`b:complex`; `x:real`; `Th:real`] LW_POLE_RECTANGLE) THEN
    ASM_REWRITE_TAC[] THEN
    ANTS_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    DISCH_THEN(STRIP_ASSUME_TAC o MATCH_MP VK_RECTANGLE_SIDES) THEN
    FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN
    MATCH_MP_TAC(NORM_ARITH
     `norm ib <= e /\ norm it <= e /\ norm il <= e
      ==> norm(ir - (ib + ir + it + il):complex) <= &3 * e`) THEN
    REPEAT CONJ_TAC THEN MATCH_MP_TAC SIDE_INTEGRAL_BOUND THEN
    EXISTS_TAC `x pow 2 / (Th / &2) pow 2` THEN
    ASM_SIMP_TAC[REAL_LE_DIV; REAL_LE_POW_2] THEN
    (CONJ_TAC THENL
      [GEN_TAC THEN DISCH_THEN(MP_TAC o MATCH_MP SEGMENT_COMPONENTS) THEN
       REWRITE_TAC[RE_ADD; IM_ADD; RE_CX; IM_CX; RE_MUL_II; IM_MUL_II] THEN
       DISCH_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REAL_ARITH_TAC;
       MATCH_MP_TAC REAL_LE_LMUL THEN
       ASM_SIMP_TAC[REAL_LE_DIV; REAL_LE_POW_2] THEN
       W(MP_TAC o PART_MATCH lhand COMPLEX_NORM_LE_RE_IM o lhand o snd) THEN
       REWRITE_TAC[RE_ADD; IM_ADD; RE_SUB; IM_SUB; RE_CX; IM_CX; RE_MUL_II;
                   IM_MUL_II] THEN
       ASM_REAL_ARITH_TAC]);
    MATCH_MP_TAC(NORM_ARITH
     `!a. norm i <= a /\ a + norm v <= r ==> norm(i - v:complex) <= r`) THEN
    EXISTS_TAC `x pow 2 * T1:real` THEN CONJ_TAC THENL
     [MATCH_MP_TAC SIDE_INTEGRAL_BOUND THEN
      EXISTS_TAC `x pow 2 / &2 pow 2` THEN
      ASM_SIMP_TAC[REAL_LE_DIV; REAL_LE_POW_2] THEN REPEAT CONJ_TAC THENL
       [EXPAND_TAC "h" THEN MATCH_MP_TAC LW_POLE_INTEGRABLE THEN
        ASM_REWRITE_TAC[];
        REWRITE_TAC[CX_NEG; COMPLEX_MUL_RNEG; GSYM complex_sub] THEN
        GEN_TAC THEN
        DISCH_THEN(ASSUME_TAC o MATCH_MP SEGMENT_VERTICAL_LINE) THEN
        EXPAND_TAC "h" THEN REWRITE_TAC[] THEN
        MATCH_MP_TAC LW_POLE_BOUND THEN ASM_REWRITE_TAC[] THEN
        MP_TAC(SPEC `u:complex` COMPLEX_NORM_GE_RE_IM) THEN
        MP_TAC(SPEC `u + Cx(&1)` COMPLEX_NORM_GE_RE_IM) THEN
        MP_TAC(SPEC `u - b:complex` COMPLEX_NORM_GE_RE_IM) THEN
        REWRITE_TAC[RE_ADD; IM_ADD; RE_SUB; IM_SUB; RE_CX; IM_CX] THEN
        ASM_REAL_ARITH_TAC;
        TRANS_TAC REAL_LE_TRANS `x pow 2 / &2 pow 2 * &2 * T1` THEN
        CONJ_TAC THENL
         [MATCH_MP_TAC REAL_LE_LMUL THEN
          ASM_SIMP_TAC[REAL_LE_DIV; REAL_LE_POW_2] THEN
          W(MP_TAC o PART_MATCH lhand COMPLEX_NORM_LE_RE_IM o lhand o snd) THEN
          REWRITE_TAC[RE_ADD; IM_ADD; RE_SUB; IM_SUB; RE_CX; IM_CX;
                      RE_MUL_II; IM_MUL_II] THEN
          ASM_REAL_ARITH_TAC;
          ASM_REAL_ARITH_TAC]];
      ASM_SIMP_TAC[REAL_LE_RDIV_EQ] THEN
      MATCH_MP_TAC(REAL_ARITH
       `&0 <= a /\ y * th <= t * y ==> y * th <= &24 * a + t * y`) THEN
      ASM_REWRITE_TAC[] THEN
      GEN_REWRITE_TAC RAND_CONV [REAL_MUL_SYM] THEN
      MATCH_MP_TAC REAL_LE_LMUL THEN CONJ_TAC THENL
       [MATCH_MP_TAC REAL_LE_ADD THEN ASM_REWRITE_TAC[NORM_POS_LE];
        ASM_REAL_ARITH_TAC]]]);;

(* ------------------------------------------------------------------------- *)
(* The right side of the rectangle for the shifted function                  *)
(* g(s) = f(s + i t), with e = 0 in the theorem for a kernel                 *)
(* (LW_TWIST_RIGHT_EDGE): for x >= 1 there is R >= x^2 such that, for every  *)
(* Th >= 6, the integral of (0/(s - 1) - g'/g(s)) E(s) from 2 - i Th to      *)
(* 2 + i Th is 2 pi i (W - e P) up to R / Th. On that segment Re s = 2 > 1,  *)
(* so that by LW_SHIFT_DSERIES the integrand is D(s) E(s) - e E(s)/(s - b),  *)
(* b = 1 - i t. Both parts are integrable (VK_PERRON_INTEGRABLE,             *)
(* LW_POLE_INTEGRABLE). The integral of the first is 2 pi i W up to          *)
(* 32 * 12 x^2 / Th by VK_PERRON: the sequence a(n) n^(-i t) is at most      *)
(* Lambda(n) in absolute value (NORM_DIV_CPOW_NUM of Sieve/dseries.ml:       *)
(* |n^(i t)| = n^0 = 1), so that the two hypotheses of VK_PERRON follow from *)
(* VK_MANGOLDT_BOUND and VK_LAMBDA_SERIES. The integral of E(s)/(s - b) is   *)
(* 2 pi i P up to R0 / Th by LW_POLE_PERRON. So R = 384 x^2 + |e| |R0|       *)
(* serves.                                                                   *)
(* ------------------------------------------------------------------------- *)

let LW_TWIST_RIGHT_EDGE = prove
 (`!f a e t x.
        f holomorphic_on (:complex) /\
        (!n. 1 <= n ==> norm(a n) <= mangoldt n) /\
        (!s. &1 < Re s
             ==> Cx e / (s - Cx(&1)) - complex_derivative f s / f s =
                 dseries a s) /\
        &1 <= x
        ==> ?R. x pow 2 <= R /\
                !Th. &6 <= Th
                     ==> norm(path_integral
                               (linepath(Cx(&2) + ii * Cx(--Th),
                                         Cx(&2) + ii * Cx Th))
                               (\s. (Cx(&0) / (s - Cx(&1)) -
                                     complex_derivative
                                      (\s. f(s + ii * Cx t)) s /
                                     f(s + ii * Cx t)) *
                                    cexp(s * Cx(log x)) /
                                    (s * (s + Cx(&1)))) -
                              Cx(&2) * Cx pi * ii *
                              (vsum {n | 1 <= n /\ &n <= x}
                                    (\n. a n / Cx(&n) cpow (ii * Cx t) *
                                         Cx(&1 - &n / x)) -
                               Cx e *
                               (cexp((Cx(&1) - ii * Cx t) * Cx(log x)) /
                                ((Cx(&1) - ii * Cx t) *
                                 (Cx(&2) - ii * Cx t)) -
                                inv(Cx(&1) - ii * Cx t) +
                                inv(Cx x * (Cx(&2) - ii * Cx t)))))
                         <= R / Th`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `Cx(&2) - ii * Cx t = (Cx(&1) - ii * Cx t) + Cx(&1)`
  SUBST1_TAC THENL [CONV_TAC COMPLEX_RING; ALL_TAC] THEN
  SUBGOAL_THEN `!s. s + ii * Cx t - Cx(&1) = s - (Cx(&1) - ii * Cx t)`
  ASSUME_TAC THENL [CONV_TAC COMPLEX_RING; ALL_TAC] THEN
  ABBREV_TAC `b = Cx(&1) - ii * Cx t` THEN
  SUBGOAL_THEN `Re b = &1 /\ &0 < x` STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "b" THEN REWRITE_TAC[RE_SUB; RE_CX; RE_MUL_II; IM_CX] THEN
    ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(SPECL [`b:complex`; `x:real`] LW_POLE_PERRON) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_TAC `R0:real`) THEN
  EXISTS_TAC `&384 * x pow 2 + abs e * abs R0` THEN CONJ_TAC THENL
   [MP_TAC(SPEC `x:real` REAL_LE_POW_2) THEN
    MP_TAC(SPECL [`abs e`; `abs R0`] REAL_LE_MUL) THEN
    REWRITE_TAC[REAL_ABS_POS] THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  X_GEN_TAC `Th:real` THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `Th:real`) THEN
  MP_TAC(SPECL [`x:real`; `b:complex`; `Th:real`] LW_POLE_INTEGRABLE) THEN
  ASM_REWRITE_TAC[CX_NEG; COMPLEX_MUL_RNEG; GSYM complex_sub] THEN
  ABBREV_TAC `L = linepath(Cx(&2) - ii * Cx Th,Cx(&2) + ii * Cx Th)` THEN
  DISCH_THEN(LABEL_TAC "pint") THEN DISCH_THEN(LABEL_TAC "pbd") THEN
  SUBGOAL_THEN
   `!n. 1 <= n
        ==> norm(a n / Cx(&n) cpow (ii * Cx t)) <= norm(Cx(mangoldt n))`
  ASSUME_TAC THENL
   [X_GEN_TAC `n:num` THEN DISCH_TAC THEN
    ASM_SIMP_TAC[NORM_DIV_CPOW_NUM; RE_MUL_II; IM_CX; REAL_NEG_0; RPOW_0;
                 REAL_MUL_RID; COMPLEX_NORM_CX] THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `n:num`) THEN ASM_REWRITE_TAC[] THEN
    REAL_ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`\n. (a:num->complex) n / Cx(&n) cpow (ii * Cx t)`; `&1`; `1`; `&12`;
    `x:real`; `Th:real`] VK_PERRON) THEN
  MP_TAC(ISPECL
   [`\n. (a:num->complex) n / Cx(&n) cpow (ii * Cx t)`; `&1`; `1`;
    `x:real`; `Th:real`] VK_PERRON_INTEGRABLE) THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `(!n. 1 <= n
         ==> norm(a n / Cx(&n) cpow (ii * Cx t))
             <= &1 * (&1 + log(&n)) pow 1) /\
    (!N. sum(1..N) (\n. norm(a n / Cx(&n) cpow (ii * Cx t)) *
                        &n rpow (-- &2)) <= &12)`
  (fun th -> REWRITE_TAC[th]) THENL
   [CONJ_TAC THENL
     [X_GEN_TAC `n:num` THEN DISCH_TAC THEN
      TRANS_TAC REAL_LE_TRANS `norm(Cx(mangoldt n))` THEN
      ASM_SIMP_TAC[VK_MANGOLDT_BOUND];
      X_GEN_TAC `N:num` THEN
      TRANS_TAC REAL_LE_TRANS
       `sum(1..N) (\n. norm(Cx(mangoldt n)) * &n rpow (-- &2))` THEN
      REWRITE_TAC[VK_LAMBDA_SERIES] THEN MATCH_MP_TAC SUM_LE_NUMSEG THEN
      X_GEN_TAC `n:num` THEN STRIP_TAC THEN REWRITE_TAC[] THEN
      MATCH_MP_TAC REAL_LE_RMUL THEN ASM_SIMP_TAC[RPOW_POS_LE; REAL_POS]];
    ALL_TAC] THEN
  DISCH_THEN(LABEL_TAC "dint") THEN DISCH_THEN(LABEL_TAC "dbd") THEN
  SUBGOAL_THEN
   `((\s. (Cx(&0) / (s - Cx(&1)) -
           complex_derivative (\s. f(s + ii * Cx t)) s / f(s + ii * Cx t)) *
          cexp(s * Cx(log x)) / (s * (s + Cx(&1))))
     has_path_integral
     (path_integral L
       (\s. dseries (\n. a n / Cx(&n) cpow (ii * Cx t)) s *
            cexp(s * Cx(log x)) / (s * (s + Cx(&1)))) -
      Cx e *
      path_integral L
       (\s. cexp(s * Cx(log x)) / (s * (s + Cx(&1))) / (s - b)))) L`
  (SUBST1_TAC o MATCH_MP PATH_INTEGRAL_UNIQUE) THENL
   [MATCH_MP_TAC HAS_PATH_INTEGRAL_EQ THEN
    EXISTS_TAC
     `\s. dseries (\n. a n / Cx(&n) cpow (ii * Cx t)) s *
          cexp(s * Cx(log x)) / (s * (s + Cx(&1))) -
          Cx e * cexp(s * Cx(log x)) / (s * (s + Cx(&1))) / (s - b)` THEN
    CONJ_TAC THENL
     [EXPAND_TAC "L" THEN REWRITE_TAC[PATH_IMAGE_LINEPATH] THEN
      X_GEN_TAC `s:complex` THEN
      DISCH_THEN(ASSUME_TAC o MATCH_MP SEGMENT_VERTICAL_LINE) THEN
      MP_TAC(SPECL [`f:complex->complex`; `a:num->complex`; `e:real`;
                    `t:real`] LW_SHIFT_DSERIES) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o SPEC `s:complex`) THEN
      ASM_REWRITE_TAC[] THEN CONV_TAC REAL_RAT_REDUCE_CONV THEN
      DISCH_THEN(SUBST1_TAC o SYM) THEN
      REWRITE_TAC[complex_div; COMPLEX_MUL_LZERO] THEN
      CONV_TAC COMPLEX_RING;
      MATCH_MP_TAC HAS_PATH_INTEGRAL_SUB THEN CONJ_TAC THENL
       [ALL_TAC; MATCH_MP_TAC HAS_PATH_INTEGRAL_COMPLEX_LMUL] THEN
      MATCH_MP_TAC HAS_PATH_INTEGRAL_INTEGRAL THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  GEN_REWRITE_TAC (LAND_CONV o RAND_CONV) [COMPLEX_RING
   `(i1 - e * i2) - c1 * c2 * c3 * (w - e * p) =
    (i1 - c1 * c2 * c3 * w) - e * (i2 - c1 * c2 * c3 * p)`] THEN
  MATCH_MP_TAC(NORM_ARITH
   `!d q. norm a <= d /\ norm b <= q /\ d + q <= r
          ==> norm(a - b:complex) <= r`) THEN
  MAP_EVERY EXISTS_TAC
   [`&32 * &12 * x pow 2 / Th`; `(abs e * abs R0) / Th`] THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [REWRITE_TAC[COMPLEX_NORM_MUL; COMPLEX_NORM_CX] THEN
    TRANS_TAC REAL_LE_TRANS `abs e * R0 / Th` THEN CONJ_TAC THENL
     [MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REWRITE_TAC[REAL_ABS_POS];
      REWRITE_TAC[real_div; REAL_MUL_ASSOC] THEN MATCH_MP_TAC REAL_LE_RMUL THEN
      REWRITE_TAC[REAL_LE_INV_EQ] THEN CONJ_TAC THENL
       [MATCH_MP_TAC REAL_LE_LMUL THEN REWRITE_TAC[REAL_ABS_POS; REAL_ABS_LE];
        ASM_REAL_ARITH_TAC]];
    REWRITE_TAC[real_div] THEN REAL_ARITH_TAC]);;

(* ------------------------------------------------------------------------- *)
(* The Cesaro sums with the twist.                                           *)
(* LW_TWIST_LOG_BOUND: for K >= 1, with X = log K + (m + 1) log(|t| + 2),    *)
(* the number log(K (|t| + 1)^m) + (m + 1) log 2 is at least 0 and at most   *)
(* 2 X, and X >= 1/2. For it is log K + m log(|t| + 1) + (m + 1) log 2,      *)
(* where log K >= 0, log(|t| + 1) is at least 0 and at most log(|t| + 2),    *)
(* and log 2 is at least 1/2 (LOG_2_BOUNDS of Examples/mangoldt.ml) and at   *)
(* most log(|t| + 2).                                                        *)
(* LW_CESARO_TWIST: VON_KOCH_GENERAL_KERNEL for g, with e = 0, the kernel E, *)
(* A = 81 sqrt x, N = 1, the number R of LW_TWIST_RIGHT_EDGE and             *)
(* S = W - e P. The hypotheses are LW_SHIFT_ADMISSIBLE, LW_SHIFT_ZEROS,      *)
(* VKC_KERNEL_HOLOMORPHIC, VKC_KERNEL_DECAY, VKC_KERNEL_STRIP (and x^2 <= R) *)
(* and LW_TWIST_RIGHT_EDGE. The conclusion is                                *)
(* |S| <= C 81 sqrt x (log(K (|t| + 1)^m) + (m + 1) log 2), which is at most *)
(* 162 |C| sqrt x X by LW_TWIST_LOG_BOUND. The sum minus its main term is    *)
(* W - e x^b / (b (b + 1)) = S - e (1/(x (b + 1)) - 1/b), and                *)
(* |e (1/(x (b + 1)) - 1/b)| <= 1/2 + 1, as |e| <= 1, |b| >= Re b = 1,       *)
(* |b + 1| >= 2 and x >= 1. As sqrt x >= 1 and X >= 1/2, this is at most     *)
(* 3 sqrt x X: the constant is 162 |C| + 3.                                  *)
(* ------------------------------------------------------------------------- *)

let LW_TWIST_LOG_BOUND = prove
 (`!m K t. &1 <= K
          ==> &0 <= log(K * (abs t + &1) pow m) + (&m + &1) * log(&2) /\
              log(K * (abs t + &1) pow m) + (&m + &1) * log(&2)
              <= &2 * (log K + (&m + &1) * log(abs t + &2)) /\
              &1 / &2 <= log K + (&m + &1) * log(abs t + &2)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN `log(K * (abs t + &1) pow m) = log K + &m * log(abs t + &1)`
  SUBST1_TAC THENL
   [ASM_SIMP_TAC[LOG_MUL; LOG_POW; REAL_POW_LT;
                 REAL_ARITH `&0 < abs t + &1`;
                 REAL_ARITH `&1 <= K ==> &0 < K`];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `&0 <= log K /\ &0 <= log(abs t + &1) /\
    log(abs t + &1) <= log(abs t + &2) /\ log(&2) <= log(abs t + &2) /\
    &0 <= &m`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[REAL_POS] THEN REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC LOG_POS THEN ASM_REWRITE_TAC[];
      MATCH_MP_TAC LOG_POS THEN REAL_ARITH_TAC;
      MATCH_MP_TAC LOG_MONO_LE_IMP THEN REAL_ARITH_TAC;
      MATCH_MP_TAC LOG_MONO_LE_IMP THEN REAL_ARITH_TAC];
    ALL_TAC] THEN
  MP_TAC LOG_2_BOUNDS THEN
  MAP_EVERY ABBREV_TAC
   [`l = log K`; `u = log(abs t + &1)`; `v = log(abs t + &2)`;
    `l2 = log(&2)`] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN
   `&0 <= &m * u /\ &m * u <= &m * v /\
    (&m + &1) * l2 <= (&m + &1) * v /\
    (&m + &1) * &1 / &2 <= (&m + &1) * l2`
  MP_TAC THENL
   [REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC REAL_LE_MUL; MATCH_MP_TAC REAL_LE_LMUL;
      MATCH_MP_TAC REAL_LE_LMUL; MATCH_MP_TAC REAL_LE_LMUL] THEN
    ASM_REAL_ARITH_TAC;
    ASM_REAL_ARITH_TAC]);;

let LW_CESARO_TWIST = prove
 (`?C. !m K f e a t x.
        vk_admissible m K f /\
        (!s. f s = Cx(&0) /\ &0 < Re s ==> Re s = &1 / &2) /\
        abs e <= &1 /\
        (!n. 1 <= n ==> norm(a n) <= mangoldt n) /\
        (!s. &1 < Re s
             ==> Cx e / (s - Cx(&1)) - complex_derivative f s / f s =
                 dseries a s) /\
        &1 <= x
        ==> norm(vsum {n | 1 <= n /\ &n <= x}
                      (\n. a n / Cx(&n) cpow (ii * Cx t) * Cx(&1 - &n / x)) -
                 Cx e * Cx x cpow (Cx(&1) - ii * Cx t) /
                 ((Cx(&1) - ii * Cx t) * (Cx(&2) - ii * Cx t)))
            <= C * sqrt x * (log K + (&m + &1) * log(abs t + &2))`,
  X_CHOOSE_TAC `C:real` VON_KOCH_GENERAL_KERNEL THEN
  EXISTS_TAC `&162 * abs C + &3` THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [vk_admissible]) THEN
  MP_TAC(SPECL [`f:complex->complex`; `a:num->complex`; `e:real`; `t:real`;
                `x:real`] LW_TWIST_RIGHT_EDGE) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `R:real` STRIP_ASSUME_TAC) THEN
  FIRST_X_ASSUM(MP_TAC o SPECL
   [`m:num`; `K * (abs t + &1) pow m`;
    `\s:complex. (f:complex->complex)(s + ii * Cx t)`; `&0`;
    `\s. cexp(s * Cx(log x)) / (s * (s + Cx(&1)))`; `&81 * sqrt x`; `&1`;
    `R:real`;
    `vsum {n | 1 <= n /\ &n <= x}
          (\n. a n / Cx(&n) cpow (ii * Cx t) * Cx(&1 - &n / x)) -
     Cx e *
     (cexp((Cx(&1) - ii * Cx t) * Cx(log x)) /
      ((Cx(&1) - ii * Cx t) * (Cx(&2) - ii * Cx t)) -
      inv(Cx(&1) - ii * Cx t) + inv(Cx x * (Cx(&2) - ii * Cx t)))`]) THEN
  ASM_SIMP_TAC[LW_SHIFT_ADMISSIBLE; VKC_KERNEL_HOLOMORPHIC; REAL_ABS_NUM;
               REAL_POS; REAL_LE_REFL; COMPLEX_MUL_LZERO;
               COMPLEX_SUB_RZERO] THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC LW_SHIFT_ZEROS THEN ASM_REWRITE_TAC[];
      MATCH_MP_TAC REAL_LE_MUL THEN CONJ_TAC THENL
       [REAL_ARITH_TAC; MATCH_MP_TAC SQRT_POS_LE THEN ASM_REAL_ARITH_TAC];
      X_GEN_TAC `s:complex` THEN DISCH_TAC THEN
      MATCH_MP_TAC VKC_KERNEL_DECAY THEN ASM_REAL_ARITH_TAC;
      X_GEN_TAC `s:complex` THEN STRIP_TAC THEN
      TRANS_TAC REAL_LE_TRANS `x pow 2 / norm(s:complex) pow 2` THEN
      CONJ_TAC THENL
       [MATCH_MP_TAC VKC_KERNEL_STRIP THEN ASM_REAL_ARITH_TAC;
        REWRITE_TAC[real_div] THEN MATCH_MP_TAC REAL_LE_RMUL THEN
        ASM_REWRITE_TAC[REAL_LE_INV_EQ; REAL_LE_POW_2]]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `Cx x cpow (Cx(&1) - ii * Cx t) =
    cexp((Cx(&1) - ii * Cx t) * Cx(log x))`
  SUBST1_TAC THENL
   [ASM_SIMP_TAC[cpow; CX_INJ; GSYM CX_LOG;
                 REAL_ARITH `&1 <= x ==> &0 < x /\ ~(x = &0)`];
    ALL_TAC] THEN
  SUBGOAL_THEN `Cx(&2) - ii * Cx t = (Cx(&1) - ii * Cx t) + Cx(&1)`
  SUBST1_TAC THENL [CONV_TAC COMPLEX_RING; ALL_TAC] THEN
  ABBREV_TAC `b = Cx(&1) - ii * Cx t` THEN
  SUBGOAL_THEN `Re b = &1` ASSUME_TAC THENL
   [EXPAND_TAC "b" THEN REWRITE_TAC[RE_SUB; RE_CX; RE_MUL_II; IM_CX] THEN
    REAL_ARITH_TAC;
    ALL_TAC] THEN
  GEN_REWRITE_TAC (LAND_CONV o LAND_CONV o RAND_CONV) [COMPLEX_RING
   `w - e * (q - ib + ix) = (w - e * q) - e * (ix - ib)`] THEN
  MATCH_MP_TAC(NORM_ARITH
   `norm v <= &3 / &2 /\ p + &3 / &2 <= r
    ==> norm(y - v) <= p ==> norm(y:complex) <= r`) THEN
  CONJ_TAC THENL
   [REWRITE_TAC[COMPLEX_NORM_MUL; COMPLEX_NORM_CX] THEN
    TRANS_TAC REAL_LE_TRANS `&1 * (&1 / &2 + &1)` THEN
    CONJ_TAC THENL [ALL_TAC; REAL_ARITH_TAC] THEN
    MATCH_MP_TAC REAL_LE_MUL2 THEN
    ASM_REWRITE_TAC[REAL_ABS_POS; NORM_POS_LE] THEN
    MATCH_MP_TAC(NORM_ARITH
     `norm a <= &1 / &2 /\ norm b <= &1
      ==> norm(a - b:complex) <= &1 / &2 + &1`) THEN
    REWRITE_TAC[COMPLEX_NORM_INV; COMPLEX_NORM_MUL; COMPLEX_NORM_CX] THEN
    CONJ_TAC THENL
     [REWRITE_TAC[real_div; REAL_MUL_LID] THEN MATCH_MP_TAC REAL_LE_INV2 THEN
      CONJ_TAC THENL [REAL_ARITH_TAC; ALL_TAC] THEN
      GEN_REWRITE_TAC LAND_CONV [REAL_ARITH `&2 = &1 * &2`] THEN
      MATCH_MP_TAC REAL_LE_MUL2 THEN
      MP_TAC(SPEC `b + Cx(&1)` COMPLEX_NORM_GE_RE_IM) THEN
      ASM_REWRITE_TAC[RE_ADD; RE_CX] THEN ASM_REAL_ARITH_TAC;
      MATCH_MP_TAC REAL_INV_LE_1 THEN
      MP_TAC(SPEC `b:complex` COMPLEX_NORM_GE_RE_IM) THEN
      ASM_REWRITE_TAC[] THEN REAL_ARITH_TAC];
    ALL_TAC] THEN
  CONV_TAC REAL_RAT_REDUCE_CONV THEN
  MP_TAC(SPECL [`m:num`; `K:real`; `t:real`] LW_TWIST_LOG_BOUND) THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC `X = log K + (&m + &1) * log(abs t + &2)` THEN
  ABBREV_TAC `Y = log(K * (abs t + &1) pow m) + (&m + &1) * log(&2)` THEN
  STRIP_TAC THEN
  SUBGOAL_THEN `&1 <= sqrt x` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_LE_RSQRT THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN
   `&0 <= sqrt x * Y /\ sqrt x * Y <= sqrt x * &2 * X /\
    &1 * &1 / &2 <= sqrt x * X`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC REAL_LE_MUL; MATCH_MP_TAC REAL_LE_LMUL;
      MATCH_MP_TAC REAL_LE_MUL2] THEN
    ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(SPECL [`C:real`; `&81 * sqrt x * Y`; `&162 * sqrt x * X`]
    REAL_LE_LMUL_ABS) THEN
  ASM_REAL_ARITH_TAC);;

prioritize_real();;
prioritize_num();;
