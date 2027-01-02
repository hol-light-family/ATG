(* ========================================================================= *)
(* The Riemann-von Mangoldt formula for Dirichlet L-functions: the number    *)
(* N(T, chi) of the zeros of the L-function of a primitive character chi     *)
(* modulo q > 1 in the critical strip with |Im z| <= T, counted with their   *)
(* orders, is (T / pi) log(q T / (2 pi e)) + O(log(q T)), with one constant  *)
(* for all q, chi and T; and the same for the zeros 1/2 + i t on the         *)
(* critical line.                                                            *)
(*                                                                           *)
(*   GRH_LFUNCTION_ZERO_COUNT                                                *)
(*     |- ?C. !q c T.                                                        *)
(*            primitive_character q c /\ ~(c = chi_0 q) /\ &2 <= T           *)
(*            ==> abs(sum {z | dirichlet_lfunction q c z = Cx(&0) /\         *)
(*                             &0 < Re z /\ Re z < &1 /\ abs(Im z) <= T}     *)
(*                        (\z. &(minimal k.                                  *)
(*                                 ~(higher_complex_derivative k             *)
(*                                     (dirichlet_lfunction q c) z =         *)
(*                                   Cx(&0)))) -                             *)
(*                    T / pi * log(&q * T / (&2 * pi * exp(&1))))            *)
(*                <= C * log(&q * T)                                         *)
(*   GRH_LFUNCTION_ZERO_COUNT_LINE                                           *)
(*     |- ?C. !q c T.                                                        *)
(*            primitive_character q c /\ ~(c = chi_0 q) /\ &2 <= T           *)
(*            ==> abs(sum {t | abs t <= T /\                                 *)
(*                             dirichlet_lfunction q c                       *)
(*                               (Cx(&1 / &2) + ii * Cx t) = Cx(&0)}         *)
(*                        (\t. &(minimal k.                                  *)
(*                                 ~(higher_complex_derivative k             *)
(*                                     (dirichlet_lfunction q c)             *)
(*                                     (Cx(&1 / &2) + ii * Cx t) =           *)
(*                                   Cx(&0)))) -                             *)
(*                    T / pi * log(&q * T / (&2 * pi * exp(&1))))            *)
(*                <= C * log(&q * T)                                         *)
(*                                                                           *)
(* In the usual notation: for a primitive character chi modulo q > 1 and     *)
(* T >= 2,                                                                   *)
(*   N(T, chi) = (T / pi) log(q T / (2 pi)) - T / pi + O(log(q T)),          *)
(* where N(T, chi) is the number of the zeros rho of L(s, chi) with          *)
(* 0 < Re rho < 1 and |Im rho| <= T, a zero of order m counted m times, and  *)
(* the constant of the remainder does not depend on q, on chi or on T. The   *)
(* statements have the main term as one logarithm:                           *)
(*   (T / pi) log(q T / (2 pi)) - T / pi = (T / pi) log(q T / (2 pi e)).     *)
(* See H. Davenport, Multiplicative number theory, chapter 16, and H. L.     *)
(* Montgomery and R. C. Vaughan, Multiplicative number theory I, chapter 14. *)
(* For the zeta function the formula is that of Riemann and von Mangoldt     *)
(* (RIEMANN_VON_MANGOLDT of Extras/zero_counting.ml, which counts the zeros  *)
(* with 0 < Im z <= T). In the statements:                                   *)
(*                                                                           *)
(* - dirichlet_character q c (100/dirichlet.ml of HOL Light) says that       *)
(*   c:num->complex is a Dirichlet character modulo q, and chi_0 q is the    *)
(*   principal character. primitive_character q c (Sieve/characters.ml of    *)
(*   HOL Light) says that c is a character modulo q and that for every       *)
(*   divisor r of q other than q there is a number a = 1 (mod r), prime to   *)
(*   q, with c(a) not 1: c is induced by no character of a smaller modulus.  *)
(*   Such a character is the principal one only if q = 1                     *)
(*   (PRIMITIVE_CHARACTER_NONPRINCIPAL), so that ~(c = chi_0 q) says q > 1.  *)
(*   This leaves out the zeta function, which has a pole.                    *)
(* - dirichlet_lfunction q c (Multivariate/zeta.ml of HOL Light) is the      *)
(*   L-function of c, a function on the whole plane. For a character c       *)
(*   other than chi_0 q it is entire                                         *)
(*   (HOLOMORPHIC_ON_DIRICHLET_LFUNCTION_NONPRINCIPAL of                     *)
(*   Sieve/lfun_continuation.ml), and in the half-plane Re s > 0 it is the   *)
(*   sum of the series of the c(n) / n^s (DIRICHLET_LFUNCTION_DSERIES).      *)
(*   Cx embeds the real numbers in the complex numbers, ii is the imaginary  *)
(*   unit, & embeds the natural numbers in the real numbers, and the         *)
(*   constant C is absolute.                                                 *)
(* - The order of a zero is written out. minimal k. P k is the least         *)
(*   natural number k with P k, and higher_complex_derivative k f z is the   *)
(*   k-th derivative of f at z: the summand at z is the least k such that    *)
(*   the k-th derivative of L(s, chi) at z is not 0, as a real number. As    *)
(*   L(s, chi) is entire and not identically 0, there is such a k at every   *)
(*   point z; it is the order of L(s, chi) at z (RVM_ORDER_ENTIRE of         *)
(*   Extras/zero_counting.ml), and at a zero it is positive. No constant     *)
(*   is defined in this file.                                                *)
(* - The sets of the two statements are finite (LZC_ZEROS_FINITE; the        *)
(*   zeros with |Im z| <= T are among those with |Im z| < T + 1), and        *)
(*   t |-> 1/2 + i t maps the set of the second one-to-one onto the set of   *)
(*   the first; so the sums are sums over the zeros.                         *)
(* - The zeros are counted on both sides of the real axis, |Im z| <= T, as   *)
(*   the books count them: for a character chi that is not real the zeros    *)
(*   of L(s, chi) need not lie symmetrically to the real axis (the           *)
(*   conjugate of a zero of L(s, chi) is a zero of the L-function of the     *)
(*   conjugate character).                                                   *)
(* - The second theorem counts the ordinates t in [-T,T] of the zeros        *)
(*   1/2 + i t of L(s, chi) on the critical line, each with the order of     *)
(*   its zero. By the generalized Riemann hypothesis these are all the       *)
(*   zeros of the first theorem, and the two sums are equal.                 *)
(*                                                                           *)
(* For every character other than the principal one, primitive or not, the   *)
(* file has an upper bound, N(T, chi) <= C T log(q T):                       *)
(*                                                                           *)
(*   GRH_LFUNCTION_ZERO_UPPER                                                *)
(*     |- ?C. !q c T.                                                        *)
(*            dirichlet_character q c /\ ~(c = chi_0 q) /\ &2 <= T           *)
(*            ==> sum {z | dirichlet_lfunction q c z = Cx(&0) /\             *)
(*                         &0 < Re z /\ abs(Im z) <= T}                      *)
(*                    (\z. &(minimal k.                                      *)
(*                             ~(higher_complex_derivative k                 *)
(*                                 (dirichlet_lfunction q c) z =             *)
(*                               Cx(&0))))                                   *)
(*                <= C * T * log(&q * T)                                     *)
(*                                                                           *)
(* Its set is that of the zeros in the half-plane Re s > 0 with              *)
(* |Im z| <= T, which are the zeros in the strip (LZC_ZERO_STRIP).           *)
(*                                                                           *)
(* The statements have no hypothesis, and the classical proofs need none.    *)
(* The proof here uses the generalized Riemann hypothesis for Dirichlet      *)
(* L-functions, as the proof of the formula for zeta in                      *)
(* Extras/zero_counting.ml uses the Riemann hypothesis. It is a theorem of   *)
(* this repository (ERH_GRH_DIRICHLET_L_ZEROS of RH/grh_lfun.ml), and it is  *)
(* used in the form GRH_LFUNCTION_ZERO_HALF of                               *)
(* Extras/grh_character_sums.ml: a zero of the L-function of a character     *)
(* other than chi_0 q in the half-plane Re s > 0 has the real part 1/2. It   *)
(* enters                                                                    *)
(* - in the count (LZC_LFUNCTION_HYPOTHESES, LZC_COUNT_ORDER): the general   *)
(*   theorem RVM_COUNT_GENERAL of Extras/zero_counting.ml is stated for two  *)
(*   functions whose zeros in the half-plane Re s > 0 lie on the line        *)
(*   Re s = 1/2, here L(s, chi) and the L-function of the conjugate          *)
(*   character (the head of that file says where its proof uses this);       *)
(* - in the passage to the zeros of the strip (LZC_ZERO_STRIP,               *)
(*   LZC_STRIP_SUM): a zero in the half-plane Re s > 0 has the real part     *)
(*   1/2 < 1;                                                                *)
(* - in the second theorem, which is the first with the zeros written as     *)
(*   1/2 + i t (LZC_LINE_SUM);                                               *)
(* - in the finiteness of the sets and in the upper bound                    *)
(*   (LZC_ZEROS_FINITE, GRH_LFUNCTION_ZERO_UPPER): VK_LD_ZEROS_FINITE and    *)
(*   VK_LD_ZERO_COUNT of Extras/von_koch_contour.ml are stated for a         *)
(*   function whose zeros lie on the line.                                   *)
(*                                                                           *)
(* The route. Extras/zero_counting.ml proves the formula for a general       *)
(* function (RVM_COUNT_GENERAL). Let f and g be admissible with the same     *)
(* exponent m and constant K (vk_admissible m K of Extras/von_koch_zeta.ml:  *)
(* entire, at most K (|s| + 1)^m in absolute value in the half-plane         *)
(* Re s >= 1/10, with K >= 1, and at least 1/4 on the line Re s = 2), let    *)
(* their zeros in the half-plane Re s > 0 lie on the line Re s = 1/2, and    *)
(* let their logarithmic derivatives be Dirichlet series in the half-plane   *)
(* Re s > 1: e / (s - 1) - f'(s) / f(s) is the Dirichlet series of a         *)
(* sequence a(n) with |a(n)| <= Lambda(n), where |e| <= 1 and Lambda is      *)
(* von Mangoldt's function, and the same for g. Let A be holomorphic in the  *)
(* half-plane Re s > 0, w a complex number other than 0, and Q >= 1 and B    *)
(* real numbers such that                                                    *)
(*   exp(A(s)) f(s) = w exp(A(1 - s)) g(1 - s)       for 0 < Re s < 1,       *)
(*   |Im A(x + i t) - ((t/2) log(Q |t| / (2 pi)) - t/2)| <= B                *)
(*                              for x = 9/20, x = 11/20 and |t| >= 2.        *)
(* Then for T >= 2 the orders of the zeros of f with Re z > 0 and            *)
(* |Im z| <= T add up to (T / pi) log(Q T / (2 pi)) - T / pi, with an error  *)
(* of at most C (log K + (m + 1) log T + log Q + B + 1), where C is an       *)
(* absolute constant. Here f = L(s, chi) and g = L(s, conjugate chi) for a   *)
(* primitive character chi modulo q > 1.                                     *)
(* - The two functions. The conjugate of a primitive character modulo q is   *)
(*   one (PRIMITIVE_CHARACTER_CNJ of Sieve/characters.ml), and for q > 1 it  *)
(*   is not principal. The L-function of a character other than chi_0 q is   *)
(*   admissible with m = 2 and K = 11 q, its zeros in the half-plane         *)
(*   Re s > 0 have the real part 1/2, and for Re s > 1 its logarithmic       *)
(*   derivative is minus the Dirichlet series of chi(n) Lambda(n), so that   *)
(*   e = 0 (GCS_LFUNCTION_HYPOTHESES of Extras/grh_character_sums.ml).       *)
(* - The functional equation (LZC_FUNCTIONAL_EQUATION). Let a = 0 if         *)
(*   chi(-1) = 1 and a = 1 if chi(-1) = -1, and                              *)
(*     G(s) = (q / pi)^((s + a)/2) Gamma((s + a)/2).                         *)
(*   Then for 0 < Re s < 1                                                   *)
(*     G(s) L(s, chi) = w G(1 - s) L(1 - s, conjugate chi),                  *)
(*   where w = tau / sqrt q if a = 0 and w = -i tau / sqrt q if a = 1, and   *)
(*   tau is the Gauss sum of chi, which is not 0 (Davenport, chapter 9).     *)
(*   These are the functional equations of Sieve/lfun_continuation.ml for    *)
(*   the two parities, in one statement.                                     *)
(* - A logarithm of the factor (LZC_GAMMA_LOG_EXP,                           *)
(*   LZC_GAMMA_LOG_HOLOMORPHIC). The function                                *)
(*     A(s) = ((s + a)/2) log(q / pi) + lgamma((s + a)/2),                   *)
(*   with HOL Light's logarithm lgamma of the gamma function                 *)
(*   (Multivariate/gamma.ml), is holomorphic in the half-plane Re s > 0,     *)
(*   and exp(A) = G there.                                                   *)
(* - Its imaginary part (LZC_GAMMA_FACTOR_IM). Stirling's formula gives      *)
(*   Im lgamma(x + i y) = y log |y| - y + O(1) for 0 <= x <= 1 and           *)
(*   |y| >= 1: this is GARG_IM_LGAMMA of Extras/gamma_argument.ml. At the    *)
(*   point (x + a)/2 + i t/2, for 0 < x <= 1 and |t| >= 2, it gives          *)
(*     Im A(x + i t) = (t/2) log(q / pi) + (t/2) log |t/2| - t/2 + O(1)      *)
(*                   = (t/2) log(q |t| / (2 pi)) - t/2 + O(1),               *)
(*   with one constant for all q, a, x and t. So Q = q, and B is an          *)
(*   absolute constant.                                                      *)
(* - The hypotheses (LZC_LFUNCTION_HYPOTHESES). So for a primitive character *)
(*   chi modulo q > 1 there are a and w such that f = L(s, chi),             *)
(*   g = L(s, conjugate chi), m = 2, K = 11 q, e = 0 for both, A, w, Q = q   *)
(*   and an absolute constant B satisfy the hypotheses of the general        *)
(*   theorem. The lemma has them in one statement, with q >= 2 and with the  *)
(*   bound for the imaginary part of A on every line Re s = x, 0 < x <= 1.   *)
(*   So it serves every theorem that asks for that bound on some of these    *)
(*   lines: also RVM_COUNT_LITTLEWOOD_GENERAL of                             *)
(*   Extras/zero_counting_littlewood.ml, from which                          *)
(*   Extras/lfunction_zero_gaps.ml has the formula with the remainder        *)
(*   O(log(q T) / log log(q T)).                                             *)
(* - The count (LZC_COUNT_ORDER). The general theorem gives the formula for  *)
(*   the zeros of L(s, chi) with Re z > 0 and |Im z| <= T with an error of   *)
(*   at most C (log(11 q) + 3 log T + log q + B + 1). This is at most        *)
(*   (6 + 2 B) |C| log(q T): log(11 q) <= 5 log q, as 11 <= 2^4 and q >= 2   *)
(*   (GCS_LOG_SCALE of Extras/grh_character_sums.ml), and log T >= 1/2. The  *)
(*   modulus q enters by K = 11 q and Q = q alone, and the general theorem   *)
(*   has one constant for all K and Q: so the constant here does not depend  *)
(*   on q or on chi.                                                         *)
(* - The theorems. The zeros of the count are the zeros of the strip         *)
(*   (LZC_ZERO_STRIP), and their orders are written by derivatives           *)
(*   (RVM_ORDER_ENTIRE): so the sum of the first theorem is that of the      *)
(*   count (LZC_STRIP_SUM), and its main term is written with the number e   *)
(*   (LZC_MAIN_TERM). On the critical line, t |-> 1/2 + i t is one-to-one    *)
(*   from the set of the second theorem onto the set of the first, so that   *)
(*   the two sums are equal (LZC_LINE_SUM). The two lemmas on the sums are   *)
(*   for every character other than chi_0 q.                                 *)
(* - The upper bound. For an admissible function f whose zeros in the        *)
(*   half-plane Re s > 0 lie on the line Re s = 1/2, the zeros there with    *)
(*   |Im z| < N are finitely many, and their orders add up to at most        *)
(*   C N (log K + (m + 1) log(N + 2)), for every natural number N            *)
(*   (VK_LD_ZEROS_FINITE, VK_LD_ZERO_COUNT). For T >= 2 let N be the         *)
(*   integer part of T plus one: then T < N <= 2 T and N + 2 <= T^3, and     *)
(*   with m = 2 and K = 11 q the bound is at most 18 |C| T log(q T).         *)
(*                                                                           *)
(* Lemmas:                                                                   *)
(*   LZC_FUNCTIONAL_EQUATION     G(s) L(s, chi) = w G(1 - s) L(1 - s,        *)
(*                               conjugate chi) in the strip 0 < Re s < 1    *)
(*   LZC_GAMMA_LOG_EXP           exp(A) = G in the half-plane Re s > 0       *)
(*   LZC_GAMMA_LOG_HOLOMORPHIC   A is holomorphic there                      *)
(*   LZC_GAMMA_FACTOR_IM         the imaginary part of A on vertical lines   *)
(*   LZC_LFUNCTION_HYPOTHESES    the hypotheses of the general theorem for   *)
(*                               f = L(s, chi) and g = L(s, conjugate chi)   *)
(*   LZC_COUNT_ORDER             the formula for the zeros in the            *)
(*                               half-plane Re s > 0, with the orders as     *)
(*                               they are defined in Extras/von_koch_zeta.ml *)
(*   LZC_ZERO_STRIP              the zeros in the strip and those in the     *)
(*                               half-plane Re s > 0                         *)
(*   LZC_MAIN_TERM               the main term as one logarithm              *)
(*   LZC_STRIP_SUM               the sum of the first theorem is the sum of  *)
(*                               the orders over the zeros of the count      *)
(*   LZC_LINE_SUM                the sum of the second theorem is the sum of *)
(*                               the first                                   *)
(*   LZC_ZEROS_FINITE            the zeros up to a height are finitely many  *)
(*                                                                           *)
(* Needs: Extras/grh_character_sums.ml (GRH_LFUNCTION_ADMISSIBLE,            *)
(* GRH_LFUNCTION_ZERO_HALF, GCS_LFUNCTION_HYPOTHESES, GCS_LOG_SCALE), which  *)
(* loads RH/grh_lfun.ml, the generalized Riemann hypothesis for Dirichlet    *)
(* L-functions, and Sieve/lfun_continuation.ml of this repository            *)
(* (DIRICHLET_CHARACTER_FUNCTIONAL_EQUATION_EVEN,                            *)
(* DIRICHLET_CHARACTER_FUNCTIONAL_EQUATION_ODD, DIRICHLET_CHARACTER_PARITY,  *)
(* GAUSS_SUM_NONZERO); Extras/von_koch_zeta.ml (vk_admissible, vk_order),    *)
(* Extras/von_koch_contour.ml (VK_LD_ZEROS_FINITE, VK_LD_ZERO_COUNT,         *)
(* VK_LOG_LE), Extras/zero_counting.ml (RVM_COUNT_GENERAL,                   *)
(* RVM_ORDER_ENTIRE) and Extras/gamma_argument.ml (GARG_IM_LGAMMA). Of HOL   *)
(* Light: 100/dirichlet.ml (dirichlet_character, chi_0,                      *)
(* DIRICHLET_CHARACTER_CNJ, DIRICHLET_CHARACTER_NONPRINCIPAL_NONTRIVIAL),    *)
(* Sieve/characters.ml (primitive_character, PRIMITIVE_CHARACTER_CNJ,        *)
(* PRIMITIVE_CHARACTER_IMP_NZ, PRIMITIVE_CHARACTER_NONPRINCIPAL),            *)
(* Sieve/gauss.ml (gauss_sum),                                               *)
(* Multivariate/zeta.ml (dirichlet_lfunction), Multivariate/gamma.ml         *)
(* (lgamma, cgamma, CGAMMA_LGAMMA, COMPLEX_DIFFERENTIABLE_AT_LGAMMA),        *)
(* Multivariate/transcendentals.ml (cpow, CX_LOG, LOG_MUL, LOG_DIV),         *)
(* Examples/mangoldt.ml (mangoldt, LOG_2_BOUNDS), ANT/algmisc.ml             *)
(* (REAL_LE_LMUL_ABS), Library/floor.ml (FLOOR, FLOOR_POS) and               *)
(* Multivariate/cauchy.ml with the files below it (the holomorphic           *)
(* functions with HOLOMORPHIC_ON_OPEN and                                    *)
(* COMPLEX_DIFFERENTIABLE_COMPOSE_AT).                                       *)
(* Priority: complex.                                                        *)
(* ========================================================================= *)

type_invention_error := false;;
needs "Extras/grh_character_sums.ml";;
type_invention_error := false;;
needs "Sieve/lfun_continuation.ml";;
type_invention_error := false;;
needs "Extras/von_koch_zeta.ml";;
type_invention_error := false;;
needs "Extras/von_koch_contour.ml";;
type_invention_error := false;;
needs "Extras/zero_counting.ml";;
type_invention_error := false;;
needs "Library/floor.ml";;
type_invention_error := false;;
needs "Examples/mangoldt.ml";;
type_invention_error := false;;
needs "100/dirichlet.ml";;
type_invention_error := false;;
needs "ANT/algmisc.ml";;
type_invention_error := false;;
needs "Multivariate/cauchy.ml";;
type_invention_error := false;;
needs "Multivariate/gamma.ml";;
type_invention_error := false;;
needs "Multivariate/zeta.ml";;
type_invention_error := false;;
needs "Sieve/characters.ml";;
type_invention_error := false;;
needs "Sieve/gauss.ml";;
type_invention_error := false;;
needs "Extras/gamma_argument.ml";;
prioritize_num();;
prioritize_complex();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* The functional equation of the L-function of a primitive character c      *)
(* modulo q, in the form in which the zeros are counted. The modulus of a    *)
(* primitive character is not 0 (PRIMITIVE_CHARACTER_IMP_NZ of               *)
(* Sieve/characters.ml). With the Gauss sum tau = gauss_sum q c 1,           *)
(* Sieve/lfun_continuation.ml has                                            *)
(*   Gamma((1 - s)/2) (q/pi)^((1 - s)/2) tau L(1 - s, cnj c)                 *)
(*     = sqrt q Gamma(s/2) (q/pi)^(s/2) L(s, c)                              *)
(* if c(q - 1) = 1 (DIRICHLET_CHARACTER_FUNCTIONAL_EQUATION_EVEN), and       *)
(*   Gamma((2 - s)/2) (q/pi)^((2 - s)/2) (-i tau) L(1 - s, cnj c)            *)
(*     = sqrt q Gamma((s + 1)/2) (q/pi)^((s + 1)/2) L(s, c)                  *)
(* if c(q - 1) = -1 (DIRICHLET_CHARACTER_FUNCTIONAL_EQUATION_ODD), for all s *)
(* that are no poles of the gamma factors: none of 0, -2, -4, ... and        *)
(* 1, 3, 5, ... in the first case, none of -1, -3, -5, ... and 2, 4, 6, ...  *)
(* in the second. None of these points has its real part strictly between    *)
(* 0 and 1. One of the two cases holds (DIRICHLET_CHARACTER_PARITY). So      *)
(* with a = 0 in the first case and a = 1 in the second, and with the factor *)
(*   G(s) = (q/pi)^((s + a)/2) Gamma((s + a)/2),                             *)
(* the equation is G(s) L(s, c) = w G(1 - s) L(1 - s, cnj c) in the strip    *)
(* 0 < Re s < 1, where w = tau / sqrt q or w = -i tau / sqrt q; and w is     *)
(* not 0, as tau is not 0 (GAUSS_SUM_NONZERO).                               *)
(* ------------------------------------------------------------------------- *)

let LZC_FUNCTIONAL_EQUATION = prove
 (`!q c. primitive_character q c
         ==> ?a w. a <= 1 /\ ~(w = Cx(&0)) /\
                   !s. &0 < Re s /\ Re s < &1
                       ==> (Cx(&q / pi) cpow ((s + Cx(&a)) / Cx(&2)) *
                            cgamma((s + Cx(&a)) / Cx(&2))) *
                           dirichlet_lfunction q c s =
                           w * (Cx(&q / pi) cpow
                                  ((Cx(&1) - s + Cx(&a)) / Cx(&2)) *
                                cgamma((Cx(&1) - s + Cx(&a)) / Cx(&2))) *
                           dirichlet_lfunction q (\n. cnj(c n)) (Cx(&1) - s)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP PRIMITIVE_CHARACTER_IMP_NZ) THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o
    GEN_REWRITE_RULE I [primitive_character]) THEN
  SUBGOAL_THEN `~(Cx(sqrt(&q)) = Cx(&0))` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[CX_INJ; SQRT_EQ_0; REAL_OF_NUM_EQ]; ALL_TAC] THEN
  MP_TAC(SPECL [`q:num`; `c:num->complex`] GAUSS_SUM_NONZERO) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(SPECL [`q:num`; `c:num->complex`] DIRICHLET_CHARACTER_PARITY) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THENL
   [MAP_EVERY EXISTS_TAC [`0`; `gauss_sum q c 1 / Cx(sqrt(&q))`] THEN
    MP_TAC(SPECL [`q:num`; `c:num->complex`]
      DIRICHLET_CHARACTER_FUNCTIONAL_EQUATION_EVEN);
    MAP_EVERY EXISTS_TAC [`1`; `(--ii * gauss_sum q c 1) / Cx(sqrt(&q))`] THEN
    MP_TAC(SPECL [`q:num`; `c:num->complex`]
      DIRICHLET_CHARACTER_FUNCTIONAL_EQUATION_ODD)] THEN
  ASM_SIMP_TAC[LE_0; LE_REFL; COMPLEX_DIV_EQ_0; COMPLEX_ENTIRE;
               COMPLEX_NEG_EQ_0; II_NZ; COMPLEX_ADD_RID] THEN
  MATCH_MP_TAC MONO_FORALL THEN X_GEN_TAC `s:complex` THEN
  DISCH_THEN(fun th -> STRIP_TAC THEN MP_TAC th) THEN
  (ANTS_TAC THENL
    [CONJ_TAC THEN X_GEN_TAC `n:num` THEN
     DISCH_THEN(MP_TAC o AP_TERM `Re`) THEN
     REWRITE_TAC[RE_NEG; RE_CX; GSYM REAL_OF_NUM_ADD;
                 GSYM REAL_OF_NUM_MUL] THEN
     MP_TAC(SPEC `n:num` REAL_POS) THEN ASM_REAL_ARITH_TAC;
     ALL_TAC]) THEN
  REWRITE_TAC[COMPLEX_RING `Cx(&1) - s + Cx(&1) = Cx(&2) - s`] THEN
  UNDISCH_TAC `~(Cx(sqrt(&q)) = Cx(&0))` THEN CONV_TAC COMPLEX_FIELD);;

(* ------------------------------------------------------------------------- *)
(* A logarithm of the factor G in the half-plane Re s > 0:                   *)
(*   A(s) = ((s + a)/2) log(q/pi) + lgamma((s + a)/2),                       *)
(* with HOL Light's logarithm lgamma of the gamma function                   *)
(* (Multivariate/gamma.ml). There exp(A) = G (LZC_GAMMA_LOG_EXP): the first  *)
(* term is the logarithm of the power, as q/pi > 0 (cpow, CX_LOG), and       *)
(* exp(lgamma z) = Gamma(z) unless z is one of 0, -1, -2, ...                *)
(* (CGAMMA_LGAMMA), which (s + a)/2 with its positive real part is not.      *)
(* And A is holomorphic there (LZC_GAMMA_LOG_HOLOMORPHIC), as lgamma is      *)
(* differentiable at every point that is no real number z <= 0               *)
(* (COMPLEX_DIFFERENTIABLE_AT_LGAMMA).                                       *)
(* ------------------------------------------------------------------------- *)

let LZC_GAMMA_LOG_EXP = prove
 (`!q a s. 1 <= q /\ &0 < Re s
           ==> cexp((s + Cx(&a)) / Cx(&2) * Cx(log(&q / pi)) +
                    lgamma((s + Cx(&a)) / Cx(&2))) =
               Cx(&q / pi) cpow ((s + Cx(&a)) / Cx(&2)) *
               cgamma((s + Cx(&a)) / Cx(&2))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `&0 < &q / pi` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_LT_DIV THEN REWRITE_TAC[PI_POS; REAL_OF_NUM_LT] THEN
    ASM_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `~(?n. (s + Cx(&a)) / Cx(&2) + Cx(&n) = Cx(&0))`
  ASSUME_TAC THENL
   [REWRITE_TAC[NOT_EXISTS_THM] THEN GEN_TAC THEN
    DISCH_THEN(MP_TAC o AP_TERM `Re`) THEN
    REWRITE_TAC[RE_ADD; RE_DIV_CX; RE_CX] THEN
    MP_TAC(SPEC `n:num` REAL_POS) THEN MP_TAC(SPEC `a:num` REAL_POS) THEN
    ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  ASM_SIMP_TAC[CGAMMA_LGAMMA; cpow; CX_INJ; REAL_LT_IMP_NZ; CX_LOG;
               CEXP_ADD]);;

let LZC_GAMMA_LOG_HOLOMORPHIC = prove
 (`!q a. (\s. (s + Cx(&a)) / Cx(&2) * Cx(log(&q / pi)) +
              lgamma((s + Cx(&a)) / Cx(&2)))
         holomorphic_on {s | Re s > &0}`,
  REPEAT GEN_TAC THEN
  SIMP_TAC[HOLOMORPHIC_ON_OPEN; OPEN_HALFSPACE_RE_GT; IN_ELIM_THM; real_gt;
           GSYM complex_differentiable] THEN
  X_GEN_TAC `s:complex` THEN DISCH_TAC THEN
  MATCH_MP_TAC COMPLEX_DIFFERENTIABLE_ADD THEN
  REWRITE_TAC[complex_div] THEN
  SIMP_TAC[COMPLEX_DIFFERENTIABLE_MUL_AT; COMPLEX_DIFFERENTIABLE_ADD;
           COMPLEX_DIFFERENTIABLE_ID; COMPLEX_DIFFERENTIABLE_CONST] THEN
  GEN_REWRITE_TAC LAND_CONV [GSYM o_DEF] THEN
  MATCH_MP_TAC COMPLEX_DIFFERENTIABLE_COMPOSE_AT THEN
  SIMP_TAC[COMPLEX_DIFFERENTIABLE_MUL_AT; COMPLEX_DIFFERENTIABLE_ADD;
           COMPLEX_DIFFERENTIABLE_ID; COMPLEX_DIFFERENTIABLE_CONST] THEN
  MATCH_MP_TAC COMPLEX_DIFFERENTIABLE_AT_LGAMMA THEN
  REWRITE_TAC[GSYM complex_div; RE_DIV_CX; RE_ADD; RE_CX] THEN
  MP_TAC(SPEC `a:num` REAL_POS) THEN ASM_REAL_ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* The imaginary part of A at x + i t: for 0 < x <= 1 and |t| >= 2 it is     *)
(* (t/2) log(q |t| / (2 pi)) - t/2 + O(1), with one constant for all         *)
(* moduli q >= 1, for a = 0 and a = 1, and for all x and t. The term         *)
(* ((s + a)/2) log(q/pi) contributes exactly (t/2) log(q/pi), and            *)
(* lgamma((x + a)/2 + i t/2) contributes (t/2) log |t/2| - t/2 + O(1), by    *)
(* GARG_IM_LGAMMA of Extras/gamma_argument.ml, which wants a real part       *)
(* between 0 and 1: here it is (x + a)/2.                                    *)
(* ------------------------------------------------------------------------- *)

let LZC_GAMMA_FACTOR_IM = prove
 (`?C. !q a x t.
        1 <= q /\ a <= 1 /\ &0 < x /\ x <= &1 /\ &2 <= abs t
        ==> abs(Im((Cx x + ii * Cx t + Cx(&a)) / Cx(&2) * Cx(log(&q / pi)) +
                   lgamma((Cx x + ii * Cx t + Cx(&a)) / Cx(&2))) -
                (t / &2 * log(&q * abs t / (&2 * pi)) - t / &2)) <= C`,
  X_CHOOSE_TAC `C:real` GARG_IM_LGAMMA THEN EXISTS_TAC `C:real` THEN
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `(Cx x + ii * Cx t + Cx(&a)) / Cx(&2) =
    Cx((x + &a) / &2) + ii * Cx(t / &2)`
  SUBST1_TAC THENL
   [REWRITE_TAC[CX_DIV; CX_ADD] THEN CONV_TAC COMPLEX_FIELD; ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`(x + &a) / &2`; `t / &2`]) THEN
  SUBGOAL_THEN `&0 <= &a /\ &a <= &1` STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[REAL_OF_NUM_LE] THEN ASM_ARITH_TAC; ALL_TAC] THEN
  ANTS_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  REWRITE_TAC[IM_ADD; IM_MUL_CX; IM_MUL_II; RE_CX; IM_CX; REAL_ADD_LID] THEN
  SUBGOAL_THEN
   `log(&q * abs t / (&2 * pi)) = log(&q / pi) + log(abs(t / &2))`
  SUBST1_TAC THENL
   [SUBGOAL_THEN `&q * abs t / (&2 * pi) = (&q / pi) * abs(t / &2)`
    SUBST1_TAC THENL
     [REWRITE_TAC[REAL_ABS_DIV; REAL_ABS_NUM] THEN MP_TAC PI_POS THEN
      CONV_TAC REAL_FIELD;
      MATCH_MP_TAC LOG_MUL THEN CONJ_TAC THENL
       [MATCH_MP_TAC REAL_LT_DIV THEN REWRITE_TAC[PI_POS; REAL_OF_NUM_LT] THEN
        ASM_ARITH_TAC;
        ASM_REAL_ARITH_TAC]];
    REAL_ARITH_TAC]);;

(* ------------------------------------------------------------------------- *)
(* The hypotheses of the count for the L-function of a primitive character   *)
(* c modulo q > 1. With an absolute constant B >= 0 there are a number a and *)
(* a complex number w such that                                              *)
(*   f = L(s, c), g = L(s, cnj c), m = 2, K = 11 q, e = 0 for both,          *)
(*   the sequences cnj(c(n)) Lambda(n) for g and c(n) Lambda(n) for f,       *)
(*   A(s) = ((s + a)/2) log(q/pi) + lgamma((s + a)/2), w, Q = q and B        *)
(* satisfy the hypotheses of RVM_COUNT_GENERAL of Extras/zero_counting.ml,   *)
(* in its order, with q >= 2 in the place of Q >= 1 and with the bound for   *)
(* the imaginary part of A on every vertical line Re s = x, 0 < x <= 1. So   *)
(* they satisfy those of every theorem that asks for that bound on some of   *)
(* these lines. The character cnj c is primitive modulo q                    *)
(* (PRIMITIVE_CHARACTER_CNJ) and so, as q > 1, not principal                 *)
(* (PRIMITIVE_CHARACTER_NONPRINCIPAL). The hypotheses on f and g are         *)
(* GCS_LFUNCTION_HYPOTHESES of Extras/grh_character_sums.ml for c and for    *)
(* cnj c, among them the generalized Riemann hypothesis; those on A are      *)
(* LZC_FUNCTIONAL_EQUATION with LZC_GAMMA_LOG_EXP, LZC_GAMMA_LOG_HOLOMORPHIC *)
(* and LZC_GAMMA_FACTOR_IM, whose constant C1 gives B = |C1|.                *)
(* ------------------------------------------------------------------------- *)

let LZC_LFUNCTION_HYPOTHESES = prove
 (`?B. &0 <= B /\
       !q c. primitive_character q c /\ ~(c = chi_0 q)
             ==> ?a w.
                   vk_admissible 2 (&11 * &q) (dirichlet_lfunction q c) /\
                   vk_admissible 2 (&11 * &q)
                     (dirichlet_lfunction q (\n. cnj(c n))) /\
                   (!s. dirichlet_lfunction q c s = Cx(&0) /\ &0 < Re s
                        ==> Re s = &1 / &2) /\
                   (!s. dirichlet_lfunction q (\n. cnj(c n)) s = Cx(&0) /\
                        &0 < Re s
                        ==> Re s = &1 / &2) /\
                   (!n. 1 <= n
                        ==> norm(cnj(c n) * Cx(mangoldt n)) <= mangoldt n) /\
                   (!s. &1 < Re s
                        ==> Cx(&0) / (s - Cx(&1)) -
                            complex_derivative
                              (dirichlet_lfunction q (\n. cnj(c n))) s /
                            dirichlet_lfunction q (\n. cnj(c n)) s =
                            dseries (\n. cnj(c n) * Cx(mangoldt n)) s) /\
                   (\s. (s + Cx(&a)) / Cx(&2) * Cx(log(&q / pi)) +
                        lgamma((s + Cx(&a)) / Cx(&2)))
                   holomorphic_on {s | Re s > &0} /\
                   ~(w = Cx(&0)) /\
                   (!s. &0 < Re s /\ Re s < &1
                        ==> cexp((s + Cx(&a)) / Cx(&2) * Cx(log(&q / pi)) +
                                 lgamma((s + Cx(&a)) / Cx(&2))) *
                            dirichlet_lfunction q c s =
                            w *
                            cexp((Cx(&1) - s + Cx(&a)) / Cx(&2) *
                                 Cx(log(&q / pi)) +
                                 lgamma((Cx(&1) - s + Cx(&a)) / Cx(&2))) *
                            dirichlet_lfunction q (\n. cnj(c n))
                              (Cx(&1) - s)) /\
                   &2 <= &q /\
                   (!x t. &0 < x /\ x <= &1 /\ &2 <= abs t
                          ==> abs(Im(((Cx x + ii * Cx t) + Cx(&a)) / Cx(&2) *
                                     Cx(log(&q / pi)) +
                                     lgamma(((Cx x + ii * Cx t) + Cx(&a)) /
                                            Cx(&2))) -
                                  (t / &2 * log(&q * abs t / (&2 * pi)) -
                                   t / &2))
                              <= B) /\
                   (!n. 1 <= n
                        ==> norm(c n * Cx(mangoldt n)) <= mangoldt n) /\
                   (!s. &1 < Re s
                        ==> Cx(&0) / (s - Cx(&1)) -
                            complex_derivative (dirichlet_lfunction q c) s /
                            dirichlet_lfunction q c s =
                            dseries (\n. c n * Cx(mangoldt n)) s)`,
  X_CHOOSE_THEN `C1:real` (LABEL_TAC "H") LZC_GAMMA_FACTOR_IM THEN
  EXISTS_TAC `abs C1` THEN REWRITE_TAC[REAL_ABS_POS] THEN
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o
    GEN_REWRITE_RULE I [primitive_character]) THEN
  MP_TAC(SPECL [`q:num`; `c:num->complex`]
    DIRICHLET_CHARACTER_NONPRINCIPAL_NONTRIVIAL) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `1 <= q /\ &2 <= &q` STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[REAL_OF_NUM_LE] THEN ASM_ARITH_TAC; ALL_TAC] THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP PRIMITIVE_CHARACTER_CNJ) THEN
  MP_TAC(SPECL [`q:num`; `\n:num. cnj(c n)`]
    PRIMITIVE_CHARACTER_NONPRINCIPAL) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(SPECL [`q:num`; `c:num->complex`] LZC_FUNCTIONAL_EQUATION) THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `a:num` THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `w:complex` THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP DIRICHLET_CHARACTER_CNJ) THEN
  MP_TAC(SPECL [`q:num`; `c:num->complex`] GCS_LFUNCTION_HYPOTHESES) THEN
  MP_TAC(SPECL [`q:num`; `\n:num. cnj(c n)`] GCS_LFUNCTION_HYPOTHESES) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN STRIP_ASSUME_TAC THEN DISCH_THEN STRIP_ASSUME_TAC THEN
  ASM_REWRITE_TAC[vk_admissible; LZC_GAMMA_LOG_HOLOMORPHIC] THEN
  CONJ_TAC THENL
   [X_GEN_TAC `s:complex` THEN STRIP_TAC THEN
    SUBGOAL_THEN `&0 < Re(Cx(&1) - s)` ASSUME_TAC THENL
     [REWRITE_TAC[RE_SUB; RE_CX] THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    ASM_SIMP_TAC[LZC_GAMMA_LOG_EXP];
    REPEAT STRIP_TAC THEN REWRITE_TAC[GSYM COMPLEX_ADD_ASSOC] THEN
    MATCH_MP_TAC(REAL_ARITH `x <= c ==> x <= abs c`) THEN
    USE_THEN "H" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* The count of the zeros of the L-function of a primitive character c       *)
(* modulo q > 1 in the half-plane Re s > 0, with the orders as vk_order of   *)
(* Extras/von_koch_zeta.ml has them: the general theorem RVM_COUNT_GENERAL   *)
(* of Extras/zero_counting.ml, whose hypotheses are                          *)
(* LZC_LFUNCTION_HYPOTHESES with its constant B. The theorem gives the       *)
(* error                                                                     *)
(*   C0 (log(11 q) + 3 log T + log q + B + 1),                               *)
(* which is at most |C0| (6 + 2 B) log(q T): log(11 q) <= 5 log q            *)
(* (GCS_LOG_SCALE, as 11 <= 2^4 and q >= 2), log(q T) = log q + log T,       *)
(* and log T >= log 2 >= 1/2.                                                *)
(* ------------------------------------------------------------------------- *)

let LZC_COUNT_ORDER = prove
 (`?C. !q c T.
        primitive_character q c /\ ~(c = chi_0 q) /\ &2 <= T
        ==> abs(sum {z | dirichlet_lfunction q c z = Cx(&0) /\ &0 < Re z /\
                         abs(Im z) <= T}
                    (\z. &(vk_order (dirichlet_lfunction q c) z)) -
                (T / pi * log(&q * T / (&2 * pi)) - T / pi))
            <= C * log(&q * T)`,
  X_CHOOSE_THEN `C0:real` (LABEL_TAC "G") RVM_COUNT_GENERAL THEN
  X_CHOOSE_THEN `B:real` (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "H"))
    LZC_LFUNCTION_HYPOTHESES THEN
  EXISTS_TAC `abs C0 * (&6 + &2 * B)` THEN
  MAP_EVERY X_GEN_TAC [`q:num`; `c:num->complex`; `b:real`] THEN STRIP_TAC THEN
  REMOVE_THEN "H" (MP_TAC o SPECL [`q:num`; `c:num->complex`]) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `a:num` (X_CHOOSE_THEN `w:complex`
    STRIP_ASSUME_TAC)) THEN
  REMOVE_THEN "G" (MP_TAC o SPECL
   [`2`; `&11 * &q`; `dirichlet_lfunction q c`;
    `dirichlet_lfunction q (\n. cnj(c n))`;
    `&0`; `\n:num. cnj(c n) * Cx(mangoldt n)`;
    `&0`; `\n:num. c n * Cx(mangoldt n)`;
    `\s. (s + Cx(&a)) / Cx(&2) * Cx(log(&q / pi)) +
         lgamma((s + Cx(&a)) / Cx(&2))`;
    `w:complex`; `&q`; `B:real`]) THEN
  ASM_REWRITE_TAC[REAL_ABS_NUM; REAL_POS] THEN
  ANTS_TAC THENL
   [CONJ_TAC THENL [ASM_REAL_ARITH_TAC; REPEAT STRIP_TAC] THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  DISCH_THEN(MP_TAC o SPEC `b:real`) THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC(REAL_ARITH `x <= y ==> a <= x ==> a <= y`) THEN
  MP_TAC(SPECL [`4`; `&11`; `&q`] GCS_LOG_SCALE) THEN
  ASM_REWRITE_TAC[] THEN CONV_TAC NUM_REDUCE_CONV THEN
  CONV_TAC REAL_RAT_REDUCE_CONV THEN STRIP_TAC THEN
  SUBGOAL_THEN `log(&q * b) = log(&q) + log b` SUBST1_TAC THENL
   [MATCH_MP_TAC LOG_MUL THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `&0 <= log(&q) /\ &1 / &2 <= log b` STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [MATCH_MP_TAC LOG_POS THEN ASM_REAL_ARITH_TAC;
      TRANS_TAC REAL_LE_TRANS `log(&2)` THEN REWRITE_TAC[LOG_2_BOUNDS] THEN
      MATCH_MP_TAC LOG_MONO_LE_IMP THEN ASM_REAL_ARITH_TAC];
    ALL_TAC] THEN
  REWRITE_TAC[GSYM REAL_MUL_ASSOC] THEN MATCH_MP_TAC REAL_LE_LMUL_ABS THEN
  MP_TAC(SPECL [`B:real`; `log(&q)`] REAL_LE_MUL) THEN
  MP_TAC(SPECL [`B:real`; `&2 * log b - &1`] REAL_LE_MUL) THEN
  ASM_REAL_ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* The zeros of the count are the zeros in the critical strip: by the        *)
(* generalized Riemann hypothesis (GRH_LFUNCTION_ZERO_HALF) a zero in the    *)
(* half-plane Re s > 0 has the real part 1/2 < 1 (LZC_ZERO_STRIP). And the   *)
(* main term is one logarithm, as log(x / e) = log x - 1 for                 *)
(* x = q T / (2 pi) > 0 (LZC_MAIN_TERM).                                     *)
(* ------------------------------------------------------------------------- *)

let LZC_ZERO_STRIP = prove
 (`!q c z t.
        dirichlet_character q c /\ ~(c = chi_0 q)
        ==> (dirichlet_lfunction q c z = Cx(&0) /\ &0 < Re z /\ Re z < &1 /\
             abs(Im z) <= t <=>
             dirichlet_lfunction q c z = Cx(&0) /\ &0 < Re z /\
             abs(Im z) <= t)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`q:num`; `c:num->complex`; `z:complex`]
    GRH_LFUNCTION_ZERO_HALF) THEN
  ASM_REWRITE_TAC[] THEN
  ASM_CASES_TAC `dirichlet_lfunction q c z = Cx(&0)` THEN
  ASM_REWRITE_TAC[] THEN REAL_ARITH_TAC);;

let LZC_MAIN_TERM = prove
 (`!q t. 1 <= q /\ &0 < t
         ==> t / pi * log(&q * t / (&2 * pi * exp(&1))) =
             t / pi * log(&q * t / (&2 * pi)) - t / pi`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `&q * t / (&2 * pi * exp(&1)) = (&q * t / (&2 * pi)) / exp(&1)`
  SUBST1_TAC THENL
   [REWRITE_TAC[real_div; REAL_INV_MUL; REAL_MUL_ASSOC]; ALL_TAC] THEN
  SUBGOAL_THEN `&0 < &q * t / (&2 * pi)` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_LT_MUL THEN CONJ_TAC THENL
     [REWRITE_TAC[REAL_OF_NUM_LT] THEN ASM_ARITH_TAC;
      MATCH_MP_TAC REAL_LT_DIV THEN MP_TAC PI_POS THEN ASM_REAL_ARITH_TAC];
    ALL_TAC] THEN
  ASM_SIMP_TAC[LOG_DIV; REAL_EXP_POS_LT; LOG_EXP] THEN REAL_ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* The sums of the two theorems, for every character c other than chi_0 q.   *)
(* The sum, over the zeros z of L(s, c) in the critical strip with           *)
(* |Im z| <= t, of the least k such that the k-th derivative of L(s, c) at z *)
(* is not 0 is the sum of the orders over the zeros in the half-plane        *)
(* Re s > 0 with |Im z| <= t (LZC_STRIP_SUM): the two sets are equal         *)
(* (LZC_ZERO_STRIP), and the order vk_order at a point is that least k       *)
(* (RVM_ORDER_ENTIRE of Extras/zero_counting.ml, for an admissible           *)
(* function). It is also the sum of the same numbers over the ordinates t    *)
(* in [-b,b] of the zeros 1/2 + i t on the critical line (LZC_LINE_SUM): by  *)
(* the generalized Riemann hypothesis (GRH_LFUNCTION_ZERO_HALF) these are    *)
(* all the zeros of the strip with |Im z| <= b, and t |-> 1/2 + i t is       *)
(* injective (SUM_IMAGE).                                                    *)
(* ------------------------------------------------------------------------- *)

let LZC_STRIP_SUM = prove
 (`!q c t.
        dirichlet_character q c /\ ~(c = chi_0 q)
        ==> sum {z | dirichlet_lfunction q c z = Cx(&0) /\ &0 < Re z /\
                     Re z < &1 /\ abs(Im z) <= t}
                (\z. &(minimal k. ~(higher_complex_derivative k
                                     (dirichlet_lfunction q c) z =
                                    Cx(&0)))) =
            sum {z | dirichlet_lfunction q c z = Cx(&0) /\ &0 < Re z /\
                     abs(Im z) <= t}
                (\z. &(vk_order (dirichlet_lfunction q c) z))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`q:num`; `c:num->complex`] GRH_LFUNCTION_ADMISSIBLE) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(fun th -> REWRITE_TAC[MATCH_MP RVM_ORDER_ENTIRE th]) THEN
  ASM_SIMP_TAC[LZC_ZERO_STRIP]);;

let LZC_LINE_SUM = prove
 (`!q c b.
        dirichlet_character q c /\ ~(c = chi_0 q)
        ==> sum {t | abs t <= b /\
                     dirichlet_lfunction q c (Cx(&1 / &2) + ii * Cx t) =
                     Cx(&0)}
                (\t. &(minimal k. ~(higher_complex_derivative k
                                     (dirichlet_lfunction q c)
                                     (Cx(&1 / &2) + ii * Cx t) =
                                    Cx(&0)))) =
            sum {z | dirichlet_lfunction q c z = Cx(&0) /\ &0 < Re z /\
                     Re z < &1 /\ abs(Im z) <= b}
                (\z. &(minimal k. ~(higher_complex_derivative k
                                     (dirichlet_lfunction q c) z =
                                    Cx(&0))))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`\t. Cx(&1 / &2) + ii * Cx t`;
    `\z. &(minimal k. ~(higher_complex_derivative k
                         (dirichlet_lfunction q c) z = Cx(&0)))`;
    `{t | abs t <= b /\
          dirichlet_lfunction q c (Cx(&1 / &2) + ii * Cx t) = Cx(&0)}`]
   SUM_IMAGE) THEN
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
    CONV_TAC SYM_CONV THEN MATCH_MP_TAC GRH_LFUNCTION_ZERO_HALF THEN
    MAP_EVERY EXISTS_TAC [`q:num`; `c:num->complex`] THEN
    ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* The Riemann-von Mangoldt formula for the L-function of a primitive        *)
(* character c modulo q > 1: the number of its zeros in the critical strip   *)
(* with |Im z| <= T, each counted with its order, is                         *)
(* (T / pi) log(q T / (2 pi e)) + O(log(q T)). This is LZC_COUNT_ORDER with  *)
(* the sum written as in LZC_STRIP_SUM and the main term as in               *)
(* LZC_MAIN_TERM; the modulus of a primitive character is not 0              *)
(* (PRIMITIVE_CHARACTER_IMP_NZ).                                             *)
(* ------------------------------------------------------------------------- *)

let GRH_LFUNCTION_ZERO_COUNT = prove
 (`?C. !q c T.
        primitive_character q c /\ ~(c = chi_0 q) /\ &2 <= T
        ==> abs(sum {z | dirichlet_lfunction q c z = Cx(&0) /\ &0 < Re z /\
                         Re z < &1 /\ abs(Im z) <= T}
                    (\z. &(minimal k. ~(higher_complex_derivative k
                                         (dirichlet_lfunction q c) z =
                                        Cx(&0)))) -
                T / pi * log(&q * T / (&2 * pi * exp(&1))))
            <= C * log(&q * T)`,
  MP_TAC LZC_COUNT_ORDER THEN MATCH_MP_TAC MONO_EXISTS THEN
  X_GEN_TAC `C:real` THEN DISCH_TAC THEN
  MAP_EVERY X_GEN_TAC [`q:num`; `c:num->complex`; `b:real`] THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`q:num`; `c:num->complex`; `b:real`]) THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o
    GEN_REWRITE_RULE I [primitive_character]) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP PRIMITIVE_CHARACTER_IMP_NZ) THEN
  ASM_SIMP_TAC[LZC_STRIP_SUM; LZC_MAIN_TERM; LE_1;
               REAL_ARITH `&2 <= b ==> &0 < b`]);;

(* ------------------------------------------------------------------------- *)
(* The same for the zeros 1/2 + i t on the critical line, |t| <= T: the sum  *)
(* is that of the first theorem (LZC_LINE_SUM).                              *)
(* ------------------------------------------------------------------------- *)

let GRH_LFUNCTION_ZERO_COUNT_LINE = prove
 (`?C. !q c T.
        primitive_character q c /\ ~(c = chi_0 q) /\ &2 <= T
        ==> abs(sum {t | abs t <= T /\
                         dirichlet_lfunction q c (Cx(&1 / &2) + ii * Cx t) =
                         Cx(&0)}
                    (\t. &(minimal k. ~(higher_complex_derivative k
                                         (dirichlet_lfunction q c)
                                         (Cx(&1 / &2) + ii * Cx t) =
                                        Cx(&0)))) -
                T / pi * log(&q * T / (&2 * pi * exp(&1))))
            <= C * log(&q * T)`,
  MP_TAC GRH_LFUNCTION_ZERO_COUNT THEN MATCH_MP_TAC MONO_EXISTS THEN
  X_GEN_TAC `C:real` THEN DISCH_TAC THEN
  MAP_EVERY X_GEN_TAC [`q:num`; `c:num->complex`; `b:real`] THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`q:num`; `c:num->complex`; `b:real`]) THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o
    GEN_REWRITE_RULE I [primitive_character]) THEN
  ASM_SIMP_TAC[LZC_LINE_SUM]);;

(* ------------------------------------------------------------------------- *)
(* The zeros of the L-function of a character c other than chi_0 q in the    *)
(* half-plane Re s > 0 with |Im z| < t are finitely many: this is            *)
(* VK_LD_ZEROS_FINITE of Extras/von_koch_contour.ml for the admissible       *)
(* function L(s, c), whose zeros there lie on the line Re s = 1/2.           *)
(* ------------------------------------------------------------------------- *)

let LZC_ZEROS_FINITE = prove
 (`!q c t. dirichlet_character q c /\ ~(c = chi_0 q)
           ==> FINITE {z | dirichlet_lfunction q c z = Cx(&0) /\
                           &0 < Re z /\ abs(Im z) < t}`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`2`; `&11 * &q`; `dirichlet_lfunction q c`; `t:real`]
    VK_LD_ZEROS_FINITE) THEN
  ASM_SIMP_TAC[GRH_LFUNCTION_ADMISSIBLE] THEN DISCH_THEN MATCH_MP_TAC THEN
  ASM_MESON_TAC[GRH_LFUNCTION_ZERO_HALF]);;

(* ------------------------------------------------------------------------- *)
(* An upper bound for every character c other than chi_0 q, primitive or     *)
(* not: the orders of the zeros in the half-plane Re s > 0 with              *)
(* |Im z| <= T add up to at most C T log(q T). For an admissible f whose     *)
(* zeros lie on the line, VK_LD_ZERO_COUNT of Extras/von_koch_contour.ml     *)
(* bounds the sum of the orders over the zeros with |Im z| < N by            *)
(* C0 N (log K + (m + 1) log(N + 2)), for every natural number N. Let n be   *)
(* the integer part of T (FLOOR, FLOOR_POS) and N = n + 1, so that T < N.    *)
(* Then N <= 2 T, and log(N + 2) <= 3 log T, as N + 2 <= T + 3 <= T^3        *)
(* (VK_LOG_LE). With m = 2, K = 11 q and log(11 q) <= 5 log q                *)
(* (GCS_LOG_SCALE) the bound is at most                                      *)
(* 2 T |C0| (5 log q + 9 log T) <= 18 |C0| T log(q T).                       *)
(* ------------------------------------------------------------------------- *)

let GRH_LFUNCTION_ZERO_UPPER = prove
 (`?C. !q c T.
        dirichlet_character q c /\ ~(c = chi_0 q) /\ &2 <= T
        ==> sum {z | dirichlet_lfunction q c z = Cx(&0) /\ &0 < Re z /\
                     abs(Im z) <= T}
                (\z. &(minimal k. ~(higher_complex_derivative k
                                     (dirichlet_lfunction q c) z = Cx(&0))))
            <= C * T * log(&q * T)`,
  X_CHOOSE_TAC `C:real` VK_LD_ZERO_COUNT THEN EXISTS_TAC `&18 * abs C` THEN
  MAP_EVERY X_GEN_TAC [`q:num`; `c:num->complex`; `b:real`] THEN STRIP_TAC THEN
  MP_TAC(SPECL [`q:num`; `c:num->complex`] GRH_LFUNCTION_ADMISSIBLE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPECL
   [`2`; `&11 * &q`; `dirichlet_lfunction q c`]) THEN
  FIRST_ASSUM(fun th ->
    ASM_REWRITE_TAC[MATCH_MP RVM_ORDER_ENTIRE th]) THEN
  ANTS_TAC THENL [ASM_MESON_TAC[GRH_LFUNCTION_ZERO_HALF]; ALL_TAC] THEN
  MP_TAC(SPEC `b:real` FLOOR) THEN MP_TAC(SPEC `b:real` FLOOR_POS) THEN
  ANTS_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `n:num` SUBST1_TAC) THEN STRIP_TAC THEN
  DISCH_THEN(MP_TAC o SPEC `n + 1`) THEN REWRITE_TAC[GSYM REAL_OF_NUM_ADD] THEN
  MATCH_MP_TAC(REAL_ARITH `s <= s' /\ x <= y ==> s' <= x ==> s <= y`) THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC SUM_SUBSET_SIMPLE THEN
    ASM_SIMP_TAC[LZC_ZEROS_FINITE; REAL_POS; SUBSET; IN_ELIM_THM] THEN
    GEN_TAC THEN STRIP_TAC THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(SPECL [`q:num`; `c:num->complex`]
    DIRICHLET_CHARACTER_NONPRINCIPAL_NONTRIVIAL) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `&2 <= &q` ASSUME_TAC THENL
   [REWRITE_TAC[REAL_OF_NUM_LE] THEN ASM_ARITH_TAC; ALL_TAC] THEN
  MP_TAC(SPECL [`4`; `&11`; `&q`] GCS_LOG_SCALE) THEN
  MP_TAC(SPECL [`3`; `b:real`; `(&n + &1) + &2`] VK_LOG_LE) THEN
  ASM_REWRITE_TAC[] THEN CONV_TAC NUM_REDUCE_CONV THEN
  CONV_TAC REAL_RAT_REDUCE_CONV THEN ANTS_TAC THENL
   [MP_TAC(SPECL [`b - &2`; `b pow 2 + &2 * b + &3`] REAL_LE_MUL) THEN
    MP_TAC(SPEC `b:real` REAL_LE_POW_2) THEN MP_TAC(SPEC `n:num` REAL_POS) THEN
    ASM_REAL_ARITH_TAC;
    REPEAT STRIP_TAC] THEN
  SUBGOAL_THEN `log(&q * b) = log(&q) + log b` SUBST1_TAC THENL
   [MATCH_MP_TAC LOG_MUL THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `&0 <= log(&q) /\ &0 <= log((&n + &1) + &2)`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN MATCH_MP_TAC LOG_POS THEN MP_TAC(SPEC `n:num` REAL_POS) THEN
    ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(&18 * abs C) * b * (log(&q) + log b) =
    abs C * (&2 * b) * &9 * (log(&q) + log b)`
  SUBST1_TAC THENL [REAL_ARITH_TAC; ALL_TAC] THEN
  MATCH_MP_TAC REAL_LE_LMUL_ABS THEN
  CONJ_TAC THENL [MATCH_MP_TAC REAL_LE_MUL; MATCH_MP_TAC REAL_LE_MUL2] THEN
  MP_TAC(SPEC `n:num` REAL_POS) THEN ASM_REAL_ARITH_TAC);;

prioritize_real();;
prioritize_num();;
