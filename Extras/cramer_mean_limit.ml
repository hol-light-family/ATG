(* ========================================================================= *)
(* Cramer's mean value theorem with its constant: by the Riemann hypothesis, *)
(* 1 / log X times the integral over [1,X] of ((psi(x) - x) / x)^2 tends to  *)
(* the sum of m^2 / |rho|^2 over the zeros rho of the Riemann zeta function, *)
(* m being the order of rho.                                                 *)
(*                                                                           *)
(*   CRAMER_MEAN_VALUE_LIMIT                                                 *)
(*     |- ?A. &0 < A /\                                                      *)
(*            ((\T. sum {g | abs g <= T /\                                   *)
(*                           riemann_zeta(Cx(&1 / &2) + ii * Cx g) = Cx(&0)} *)
(*                      (\g. &(minimal k.                                    *)
(*                               ~(higher_complex_derivative k riemann_zeta  *)
(*                                   (Cx(&1 / &2) + ii * Cx g) =             *)
(*                                 Cx(&0))) pow 2 /                          *)
(*                           norm(Cx(&1 / &2) + ii * Cx g) pow 2))           *)
(*             ---> A) at_posinfinity /\                                     *)
(*            (!X. &1 <= X                                                   *)
(*                 ==> (\x. ((sum {n | 1 <= n /\ &n <= x} mangoldt - x) / x) *)
(*                          pow 2)                                           *)
(*                     real_integrable_on real_interval[&1,X]) /\            *)
(*            ((\X. real_integral (real_interval[&1,X])                      *)
(*                    (\x. ((sum {n | 1 <= n /\ &n <= x} mangoldt - x) / x)  *)
(*                         pow 2) / log X)                                   *)
(*             ---> A) at_posinfinity                                        *)
(*                                                                           *)
(* In the usual notation. The sum of mangoldt is Chebyshev's function        *)
(* psi(x), the sum of the von Mangoldt function Lambda(n) (mangoldt,         *)
(* Examples/mangoldt.ml of HOL Light) over the n <= x. The real numbers g    *)
(* with zeta(1/2 + i g) = 0 are called ordinates, as in                      *)
(* Extras/zero_ordinates.ml; rho = 1/2 + i g is the zero, and m(g) is its    *)
(* order, the least k such that the k-th derivative of zeta at rho is not 0. *)
(* There is a number A > 0 such that                                         *)
(*   the sums of m(g)^2 / |rho|^2 over the ordinates g with |g| <= T tend to *)
(*   A as T grows,                                                           *)
(*   the function ((psi(x) - x) / x)^2 is integrable over [1,X] for every    *)
(*   X >= 1, and                                                             *)
(*   1 / log X times the integral over [1,X] of ((psi(x) - x) / x)^2 tends   *)
(*   to A as X grows.                                                        *)
(* So A is the sum of m(g)^2 / |rho|^2 over all the ordinates, that is, the  *)
(* sum of |m / rho|^2 over the distinct zeros rho of zeta in the critical    *)
(* strip, and the integral of (psi(x) - x)^2 / x^2 over [1,X] is asymptotic  *)
(* to A log X: the mean of (psi(x) - x)^2 / x against the weight dx / x is   *)
(* A. CRAMER_MEAN_VALUE of Extras/cramer_mean_value.ml is the bound C X^2    *)
(* for the integral of (psi(x) - x)^2 over [X, 2 X]; here the constant of    *)
(* the mean is found.                                                        *)
(*                                                                           *)
(* This is the mean value theorem of H. Cramer ("Ein Mittelwertsatz in der   *)
(* Primzahltheorie", Mathematische Zeitschrift 12 (1922), 147-153) in the    *)
(* form with its constant, a consequence of the Riemann hypothesis: see      *)
(* H. L. Montgomery and R. C. Vaughan, Multiplicative number theory I,       *)
(* chapter 13. The number A is only said to exist; the second conjunct says  *)
(* which number it is, as a limit is unique. If all the zeros of zeta are    *)
(* simple, A is the sum of the 1 / |rho|^2 over the zeros, which is          *)
(* 2 + gamma - log(4 pi), gamma being Euler's constant                       *)
(* (ZETA_ZEROS_INVERSE_SQUARES of Extras/zeta_zeros_inverse_squares.ml).     *)
(* That all the zeros are simple is not known, and it is not claimed here:   *)
(* the orders m(g) stand in the statement as they are. No rate of            *)
(* convergence is proved.                                                    *)
(*                                                                           *)
(* The Riemann hypothesis is a theorem of this repository                    *)
(* (RH_MAIN_RIEMANN_HYPOTHESIS, RH/riemann_hypothesis.ml), so the statement  *)
(* has no hypothesis. The proof uses it through the explicit formula         *)
(* EXPLICIT_FORMULA_CUT of Extras/explicit_formula.ml, through von Koch's    *)
(* bound VON_KOCH_PSI of Extras/von_koch_contour.ml and through the lemmas   *)
(* on the zeros of Extras/zero_log_mean.ml, which stand on CM_ZERO_PAIRS of  *)
(* Extras/zero_pair_sums.ml: the zeros of zeta in the critical strip are the *)
(* points 1/2 + i g. In the statement:                                       *)
(*                                                                           *)
(* - riemann_zeta is the zeta function of HOL Light (Multivariate/zeta.ml),  *)
(*   Cx embeds the real numbers in the complex numbers and ii is the         *)
(*   imaginary unit; minimal k. P k is the least natural number k with P k,  *)
(*   and higher_complex_derivative k f z is the k-th derivative of f at z.   *)
(* - The set of the ordinates g with |g| <= T is finite (CM_ORDINATES_FINITE *)
(*   of Extras/zero_pair_sums.ml), and so is the set of the n with           *)
(*   1 <= n <= x (FINITE_NUM_RANGE_LE, Sieve/nt.ml of HOL Light).            *)
(* - real_integrable_on and real_integral are the integral of                *)
(*   Multivariate/realanalysis.ml of HOL Light (the gauge integral on the    *)
(*   real line), and (f ---> l) at_posinfinity says that f(X) tends to l as  *)
(*   the real number X grows. The third conjunct says that the integrals     *)
(*   exist: psi is a step function.                                          *)
(*                                                                           *)
(* Notation. F(x) = psi(x) - x. For an ordinate g, c(g) = m(g) / rho. S(X,y) *)
(* is the sum of c(g) y^(i g) over the ordinates g with |g| <= X; for y > 0  *)
(* it is a real number (CML_ZERO_SUM_REAL of Extras/zero_log_mean.ml). D(T)  *)
(* is the sum of |c(g)|^2 = m(g)^2 / |rho|^2 over the ordinates g with       *)
(* |g| <= T. For a large X, L = log X, and W = L^6 is the point at which the *)
(* interval [1,X] is cut.                                                    *)
(*                                                                           *)
(* The proof, in the order of the file.                                      *)
(* - The explicit formula with one height (CML_EXPLICIT_UNIFORM).            *)
(*   EXPLICIT_FORMULA_CUT at the height X, divided by sqrt x: for            *)
(*   2 <= x <= X,                                                            *)
(*       |F(x) / sqrt x + S(X,x)| <= C L^2 / sqrt x,                         *)
(*   as x / X + 1 <= 2 and log(x X) <= 2 L. One height serves every x of     *)
(*   [2,X].                                                                  *)
(* - The cut (CML_LOG_LOG_LIMIT, CML_CUT). For every k, (log L)^k / L tends  *)
(*   to 0 as X grows. For X >= exp(576): 2 <= W <= X and                     *)
(*   log(X / W) = L - 6 log L, which lies between L / 2 and L.               *)
(* - The range [1,W] (CML_PSI_FROM_ONE, CML_PSI_QUOTIENT_INTEGRABLE,         *)
(*   CML_LOW_RANGE). By von Koch's bound, |F(x)| <= C sqrt x (1 + log x)^2   *)
(*   for x >= 1, so that the integral of (F(x) / x)^2 over [1,Y] is at most  *)
(*   C^2 (1 + log Y)^5. At Y = W that is at most C^2 (12 log L)^5, which is  *)
(*   small against L.                                                        *)
(* - The range [W,X], compared with the zeros (CML_INVERSE_SQUARE_INTEGRAL,  *)
(*   CML_SQUARE_DIFFERENCE, CML_SQUARE_COMPARE, CML_MAIN_RANGE). Let f and g *)
(*   be integrable over [a,b], a > 0, with f(x) = p^2 / x, g(x) = r^2 / x    *)
(*   and |p + r| <= E / sqrt x at every x of [a,b]. Then for every d > 0     *)
(*       |integral of f - integral of g|                                     *)
(*         <= d (integral of g) + (1 + 1/d) E^2 / a,                         *)
(*   as |p^2 - r^2| <= d r^2 + (1 + 1/d) (p + r)^2. With p = F(x) / sqrt x,  *)
(*   r = S(X,x), E = C L^2, a = W and d = 1 / L: the integral of             *)
(*   (F(x) / x)^2 over [W,X] differs from P(X), the integral of S(X,y)^2 / y *)
(*   over [W,X], by at most (P(X) + 2 C^2) / L.                              *)
(* - The pairs of the zeros (CML_MIN_BOUND, CML_PAIRS_BOUND). For every      *)
(*   e > 0 there are Z and K such that for all X >= Z and l >= 1 the sum     *)
(*   over the pairs of different ordinates g, h with |g|, |h| <= X of        *)
(*       |c(g)| |c(h)| min(l, 2 / |g - h|)                                   *)
(*   is at most K + e l. For the pairs with |g|, |h| <= Z give at most       *)
(*   2 |c(g)| |c(h)| / |g - h| each, a sum K that does not depend on X or l; *)
(*   and for the others min(l, 2 / u) <= 3 l / (1 + u), where the sum of the *)
(*   |c(g)| |c(h)| / (1 + |g - h|) over them is at most e / 3 for a suitable *)
(*   Z (CML_PAIRS_TAIL of Extras/zero_log_mean.ml; the split of the pairs is *)
(*   CML_NESTED_SPLIT of that file).                                         *)
(* - The mean square of the sum over the zeros (CML_LIMIT_TRANSFER,          *)
(*   CML_MAIN_TERM_LIMIT). By CML_LOG_MEAN_SQUARE of                         *)
(*   Extras/zero_log_mean.ml, for the ordinates up to X and the interval     *)
(*   [W,X],                                                                  *)
(*       |P(X) - log(X / W) D(X)|                                            *)
(*   is at most the sum over the pairs above with l = log(X / W), so at most *)
(*   K + e log(X / W). As D(X) tends to a number A > 0 (CML_DIAGONAL_LIMIT   *)
(*   of that file) and log(X / W) / L tends to 1, P(X) / L tends to A.       *)
(* - The theorem (CML_LIMIT_PERTURB, CRAMER_MEAN_VALUE_LIMIT). The integral  *)
(*   over [W,X] of (F(x) / x)^2, divided by L, differs from P(X) / L by at   *)
(*   most (P(X) / L + 2 C^2 / L) / L, which tends to 0: it tends to A. The   *)
(*   integral over [1,W], divided by L, tends to 0. The sum of the two is    *)
(*   the integral over [1,X], divided by L.                                  *)
(*                                                                           *)
(* Lemmas:                                                                   *)
(*   CML_EXPLICIT_UNIFORM         the explicit formula for psi(x) / sqrt x   *)
(*                                with the zeros up to X, for 2 <= x <= X    *)
(*   CML_LOG_LOG_LIMIT            (log log X)^k / log X tends to 0           *)
(*   CML_CUT                      for X >= exp(576): the cut W = log^6 X     *)
(*                                lies in [2,X], and log(X / W) is           *)
(*                                log X - 6 log log X, at least log X / 2    *)
(*   CML_PSI_FROM_ONE             |psi(x) - x| <= C sqrt x (1 + log x)^2     *)
(*                                for x >= 1                                 *)
(*   CML_PSI_QUOTIENT_INTEGRABLE  ((psi(x) - x) / x)^2 is integrable over    *)
(*                                [a,b], a > 0                               *)
(*   CML_LOW_RANGE                its integral over [1,Y] is at most         *)
(*                                B (1 + log Y)^5                            *)
(*   CML_INVERSE_SQUARE_INTEGRAL  the integral of 1 / x^2 over [a,b] is      *)
(*                                1/a - 1/b                                  *)
(*   CML_SQUARE_DIFFERENCE        |(s - r)^2 - r^2|                          *)
(*                                  <= d r^2 + (1 + 1/d) s^2                 *)
(*   CML_SQUARE_COMPARE           the integrals of p^2 / x and of r^2 / x    *)
(*                                with p + r small                           *)
(*   CML_MAIN_RANGE               the integral of ((psi(x) - x) / x)^2 over  *)
(*                                [W,X] against that of S(X,y)^2 / y         *)
(*   CML_MIN_BOUND                min(l, 2 / u) <= 3 l / (1 + u) for l >= 1  *)
(*   CML_PAIRS_BOUND              the pairs of the zeros against             *)
(*                                min(l, 2 / |g - h|): at most K + e l       *)
(*   CML_LIMIT_TRANSFER           if |P(X) - log(X / W) D(X)| is at most     *)
(*                                K + e log(X / W) for every e, and D tends  *)
(*                                to A, then P(X) / log X tends to A         *)
(*   CML_MAIN_TERM_LIMIT          the integral of S(X,y)^2 / y over [W,X],   *)
(*                                divided by log X, tends to A               *)
(*   CML_LIMIT_PERTURB            if P(X) / log X tends to A and             *)
(*                                |J(X) - P(X)| <= (P(X) + C) / log X, then  *)
(*                                J(X) / log X tends to A                    *)
(*                                                                           *)
(* Needs: Extras/zero_log_mean.ml (CML_LOG_MEAN_SQUARE, CML_DIAGONAL_LIMIT,  *)
(* CML_PAIRS_TAIL, CML_ZERO_SUM_REAL, CML_NESTED_SPLIT, CML_PAIR_WEIGHT_POS, *)
(* CML_LOG_DIAGONAL_INTEGRAL), Extras/explicit_formula.ml                    *)
(* (EXPLICIT_FORMULA_CUT), Extras/cramer_mean_value.ml (CM_SQRT_BOUNDS,      *)
(* CM_PSI_MONOTONE, CM_PSI_SQUARE_INTEGRABLE), Extras/zero_pair_sums.ml      *)
(* (CM_ORDINATES_FINITE) and Extras/von_koch_contour.ml                      *)
(* (VON_KOCH_PSI, VK_EXP_HALF_LOG). Of HOL Light, all in that load:          *)
(* Examples/mangoldt.ml (mangoldt, MANGOLDT_POS_LE, LOG_2_BOUNDS),           *)
(* ANT/algmisc.ml (REAL_LE_LMUL_ABS), Sieve/nt.ml (LOG_POW_LE_SQRT),         *)
(* Multivariate/realanalysis.ml (the limits with REALLIM_AT_POSINFINITY,     *)
(* REALLIM_TRANSFORM_EVENTUALLY, REALLIM_NULL_COMPARISON, REALLIM_ADD,       *)
(* REALLIM_MUL, REALLIM_LMUL, REALLIM_NULL_ADD and REALLIM_NULL_LMUL; the    *)
(* integral with REAL_FUNDAMENTAL_THEOREM_OF_CALCULUS,                       *)
(* REAL_INTEGRAL_COMBINE, REAL_INTEGRAL_ABS_BOUND_INTEGRAL,                  *)
(* REAL_INTEGRAL_POS, HAS_REAL_INTEGRAL_LE, HAS_REAL_INTEGRAL_LMUL and       *)
(* REAL_INTEGRABLE_DECREASING_PRODUCT), Multivariate/topology.ml             *)
(* (EVENTUALLY_AT_POSINFINITY), Multivariate/metric.ml (ALWAYS_EVENTUALLY),  *)
(* Multivariate/transcendentals.ml (log with LOG_POW, LOG_DIV, LOG_MUL,      *)
(* LOG_POS, LOG_MONO_LE_IMP and LOG_MONO_LE_REV; cpow with CPOW_ADD and      *)
(* CPOW_REAL_REAL), Multivariate/complex_algebra.ml (REAL_NORM, RE_MUL_CX,   *)
(* VSUM_COMPLEX_LMUL, COMPLEX_NORM_DIV, COMPLEX_FIELD) and the core (SUM_LE, *)
(* SUM_EQ, SUM_LMUL, SUM_RESTRICT_SET, SUM_POS_LE, FINITE_RESTRICT,          *)
(* REAL_LE_MUL2, REAL_POW_LE2, REAL_LE_LSQRT, REAL_LE_RSQRT, REAL_LT_RSQRT,  *)
(* SQRT_POW_2).                                                              *)
(* Priority: real.                                                           *)
(* ========================================================================= *)

type_invention_error := false;;
needs "Extras/zero_log_mean.ml";;
type_invention_error := false;;
needs "Extras/explicit_formula.ml";;
type_invention_error := false;;
needs "Extras/cramer_mean_value.ml";;
type_invention_error := false;;
needs "Extras/zero_pair_sums.ml";;
type_invention_error := false;;
needs "Extras/von_koch_contour.ml";;
type_invention_error := false;;
needs "Examples/mangoldt.ml";;
type_invention_error := false;;
needs "ANT/algmisc.ml";;
type_invention_error := false;;
needs "Sieve/nt.ml";;
type_invention_error := false;;
needs "Multivariate/transcendentals.ml";;
type_invention_error := false;;
needs "Multivariate/realanalysis.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* The explicit formula with one height for the interval [2,X], divided by   *)
(* sqrt x. EXPLICIT_FORMULA_CUT of Extras/explicit_formula.ml at the height  *)
(* T = X says, for 2 <= x <= X,                                              *)
(*   |psi(x) - x + Re(sum of m(g) x^(1/2 + i g) / (1/2 + i g), |g| <= X)|    *)
(*     <= C (x / X + 1) log^2(x X).                                          *)
(* Here x^(1/2 + i g) = sqrt x x^(i g) (VK_EXP_HALF_LOG of                   *)
(* Extras/von_koch_contour.ml), x / X + 1 <= 2 and                           *)
(* 0 <= log(x X) = log x + log X <= 2 log X. Divided by sqrt x, this is the  *)
(* statement with the constant 8 |C|.                                        *)
(* ------------------------------------------------------------------------- *)

let CML_EXPLICIT_UNIFORM = prove
 (`?C. !X x.
        &2 <= x /\ x <= X
        ==> abs((sum {n | 1 <= n /\ &n <= x} mangoldt - x) / sqrt x +
                Re(vsum {g | abs g <= X /\
                             riemann_zeta(Cx(&1 / &2) + ii * Cx g) = Cx(&0)}
                        (\g. Cx(&(minimal k.
                                    ~(higher_complex_derivative k
                                        riemann_zeta
                                        (Cx(&1 / &2) + ii * Cx g) =
                                      Cx(&0)))) /
                             (Cx(&1 / &2) + ii * Cx g) *
                             Cx x cpow (ii * Cx g))))
            <= C * log X pow 2 / sqrt x`,
  X_CHOOSE_TAC `C:real` EXPLICIT_FORMULA_CUT THEN
  EXISTS_TAC `&8 * abs C` THEN
  MAP_EVERY X_GEN_TAC [`X:real`; `x:real`] THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`x:real`; `X:real`]) THEN
  ANTS_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `&0 < x /\ &0 < X /\ &1 <= x` STRIP_ASSUME_TAC THENL
   [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `&0 < sqrt x` ASSUME_TAC THENL
   [ASM_SIMP_TAC[SQRT_POS_LT]; ALL_TAC] THEN
  REWRITE_TAC[CPOW_ADD] THEN
  ASM_SIMP_TAC[CPOW_REAL_REAL; REAL_CX; RE_CX; VK_EXP_HALF_LOG] THEN
  REWRITE_TAC[COMPLEX_FIELD
   `(m:complex) * (s * p) / r = s * m / r * p`] THEN
  SIMP_TAC[VSUM_COMPLEX_LMUL; CM_ORDINATES_FINITE; RE_MUL_CX] THEN
  DISCH_TAC THEN
  SUBGOAL_THEN `!p r. p / sqrt x + r = (p + sqrt x * r) / sqrt x`
   (fun th -> REWRITE_TAC[th])
  THENL [UNDISCH_TAC `&0 < sqrt x` THEN CONV_TAC REAL_FIELD; ALL_TAC] THEN
  ASM_SIMP_TAC[REAL_ABS_DIV; REAL_ARITH `&0 < s ==> abs s = s`;
               REAL_ARITH `c * l / s = (c * l) / s`; REAL_LE_DIV2_EQ] THEN
  FIRST_X_ASSUM(MATCH_MP_TAC o MATCH_MP
   (REAL_ARITH `a <= b ==> b <= c ==> a <= c`)) THEN
  REWRITE_TAC[REAL_ARITH
   `(&8 * c) * l pow 2 = c * &2 * (&2 * l) pow 2`] THEN
  MATCH_MP_TAC REAL_LE_LMUL_ABS THEN
  SUBGOAL_THEN
   `&0 <= x / X + &1 /\ x / X + &1 <= &2 /\
    &0 <= log(x * X) /\ log(x * X) <= &2 * log X`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[LOG_MUL; REAL_LE_LDIV_EQ; REAL_MUL_LID;
                 REAL_ARITH `a + &1 <= &2 <=> a <= &1`] THEN
    MP_TAC(SPECL [`x:real`; `X:real`] LOG_MONO_LE_IMP) THEN
    MP_TAC(SPEC `x:real` LOG_POS) THEN
    SUBGOAL_THEN `&0 <= x / X` MP_TAC THENL
     [MATCH_MP_TAC REAL_LE_DIV; ALL_TAC] THEN
    ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC REAL_LE_MUL; MATCH_MP_TAC REAL_LE_MUL2] THEN
  ASM_SIMP_TAC[REAL_LE_POW_2; REAL_POW_LE2]);;

(* ------------------------------------------------------------------------- *)
(* Powers of log log X against log X: for every natural number k,            *)
(* (log log X)^k / log X tends to 0 as X grows. For k = 0 this says that     *)
(* 1 / log X tends to 0. Let L = log X >= 1. By LOG_POW_LE_SQRT of           *)
(* Sieve/nt.ml of HOL Light, (log L)^k <= (2 k)^k sqrt L, so that the        *)
(* quotient is at most (2 k)^k / sqrt L, which is below e as soon as         *)
(* L > ((2 k)^k / e)^2.                                                      *)
(* ------------------------------------------------------------------------- *)

let CML_LOG_LOG_LIMIT = prove
 (`!k. ((\X. log(log X) pow k / log X) ---> &0) at_posinfinity`,
  GEN_TAC THEN REWRITE_TAC[REALLIM_AT_POSINFINITY; REAL_SUB_RZERO] THEN
  X_GEN_TAC `e:real` THEN DISCH_TAC THEN
  ABBREV_TAC `c = (&2 * &k) pow k` THEN
  EXISTS_TAC `exp((c / e) pow 2 + &1)` THEN
  X_GEN_TAC `X:real` THEN REWRITE_TAC[real_ge] THEN DISCH_TAC THEN
  SUBGOAL_THEN `(c / e) pow 2 + &1 <= log X` MP_TAC THENL
   [GEN_REWRITE_TAC LAND_CONV [GSYM LOG_EXP] THEN
    MATCH_MP_TAC LOG_MONO_LE_IMP THEN ASM_REWRITE_TAC[REAL_EXP_POS_LT];
    ALL_TAC] THEN
  SPEC_TAC(`log X`,`L:real`) THEN GEN_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN `&1 <= L /\ &0 < L /\ (c / e) pow 2 < L`
  STRIP_ASSUME_TAC THENL
   [MP_TAC(SPEC `c / e:real` REAL_LE_POW_2) THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(SPECL [`k:num`; `L:real`] LOG_POW_LE_SQRT) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN `c / e < sqrt L /\ &0 < sqrt L /\ sqrt L * sqrt L = L`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[REAL_LT_RSQRT; SQRT_POS_LT; GSYM REAL_POW_2; SQRT_POW_2;
                 REAL_LT_IMP_LE];
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 <= log L pow k` ASSUME_TAC THENL
   [ASM_SIMP_TAC[REAL_POW_LE; LOG_POS]; ALL_TAC] THEN
  ASM_SIMP_TAC[REAL_ABS_DIV; REAL_ARITH `&0 <= x ==> abs x = x`;
               REAL_ARITH `&0 < x ==> abs x = x`; REAL_LT_LDIV_EQ] THEN
  TRANS_TAC REAL_LET_TRANS `c * sqrt L` THEN ASM_REWRITE_TAC[] THEN
  FIRST_X_ASSUM(fun th ->
    GEN_REWRITE_TAC (RAND_CONV o RAND_CONV) [SYM th]) THEN
  REWRITE_TAC[REAL_MUL_ASSOC] THEN MATCH_MP_TAC REAL_LT_RMUL THEN
  ASM_REWRITE_TAC[] THEN
  UNDISCH_TAC `c / e < sqrt L` THEN ASM_SIMP_TAC[REAL_LT_LDIV_EQ] THEN
  REAL_ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* The cut. For X >= exp(576) let L = log X >= 576 and W = L^6. Then         *)
(* log L >= log 4 >= 1 (LOG_2_BOUNDS of Examples/mangoldt.ml), and           *)
(* 12 log L <= 24 sqrt L <= L, as log L <= 2 sqrt L (LOG_POW_LE_SQRT) and    *)
(* sqrt L >= 24. So W >= 2, log W = 6 log L <= log X, that is, W <= X, and   *)
(* log(X / W) = L - 6 log L, which is at least L / 2.                        *)
(* ------------------------------------------------------------------------- *)

let CML_CUT = prove
 (`!X. exp(&576) <= X
       ==> &576 <= log X /\ &2 <= log X pow 6 /\ log X pow 6 <= X /\
           &1 <= log(log X) /\ &12 * log(log X) <= log X /\
           log(X / log X pow 6) = log X - &6 * log(log X)`,
  GEN_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN `&0 < X` ASSUME_TAC THENL
   [TRANS_TAC REAL_LTE_TRANS `exp(&576)` THEN
    ASM_REWRITE_TAC[REAL_EXP_POS_LT];
    ALL_TAC] THEN
  SUBGOAL_THEN `&576 <= log X` ASSUME_TAC THENL
   [GEN_REWRITE_TAC LAND_CONV [GSYM LOG_EXP] THEN
    MATCH_MP_TAC LOG_MONO_LE_IMP THEN ASM_REWRITE_TAC[REAL_EXP_POS_LT];
    ALL_TAC] THEN
  ABBREV_TAC `L = log X` THEN
  SUBGOAL_THEN `&0 < L /\ &1 <= L /\ &0 < L pow 6` STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THEN TRY(MATCH_MP_TAC REAL_POW_LT) THEN
    ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `&1 <= log L` ASSUME_TAC THENL
   [TRANS_TAC REAL_LE_TRANS `log(&2 * &2)` THEN CONJ_TAC THENL
     [SIMP_TAC[LOG_MUL; REAL_ARITH `&0 < &2`] THEN
      MP_TAC LOG_2_BOUNDS THEN REAL_ARITH_TAC;
      MATCH_MP_TAC LOG_MONO_LE_IMP THEN ASM_REAL_ARITH_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN `&12 * log L <= L` ASSUME_TAC THENL
   [MP_TAC(SPECL [`1`; `L:real`] LOG_POW_LE_SQRT) THEN
    ASM_REWRITE_TAC[REAL_POW_1; REAL_MUL_RID] THEN
    SUBGOAL_THEN `&24 <= sqrt L /\ sqrt L * sqrt L = L` MP_TAC THENL
     [CONJ_TAC THENL
       [MATCH_MP_TAC REAL_LE_RSQRT THEN ASM_REAL_ARITH_TAC;
        REWRITE_TAC[GSYM REAL_POW_2] THEN MATCH_MP_TAC SQRT_POW_2 THEN
        ASM_REAL_ARITH_TAC];
      ALL_TAC] THEN
    SPEC_TAC(`sqrt L`,`s:real`) THEN GEN_TAC THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (SUBST1_TAC o SYM)) THEN
    DISCH_TAC THEN
    MP_TAC(SPECL [`&24`; `s:real`; `s:real`] REAL_LE_RMUL) THEN
    ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  ASM_SIMP_TAC[LOG_DIV; LOG_POW] THEN REPEAT CONJ_TAC THENL
   [TRANS_TAC REAL_LE_TRANS `&2 pow 6` THEN CONJ_TAC THENL
     [CONV_TAC REAL_RAT_REDUCE_CONV;
      MATCH_MP_TAC REAL_POW_LE2 THEN ASM_REAL_ARITH_TAC];
    MATCH_MP_TAC LOG_MONO_LE_REV THEN ASM_SIMP_TAC[LOG_POW] THEN
    ASM_REAL_ARITH_TAC]);;

(* ------------------------------------------------------------------------- *)
(* Von Koch's bound from 1 on: |psi(x) - x| <= C sqrt x (1 + log x)^2 for    *)
(* all x >= 1. For x >= 2 this is VON_KOCH_PSI of                            *)
(* Extras/von_koch_contour.ml, |psi(x) - x| <= C0 sqrt x log^2 x. For        *)
(* 1 <= x < 2, 0 <= psi(x) <= psi(2) (MANGOLDT_POS_LE, CM_PSI_MONOTONE of    *)
(* Extras/cramer_mean_value.ml) and psi(2) <= 2 + 2 |C0| by the bound at 2,  *)
(* where sqrt 2 <= 2 and log 2 <= 1; so |psi(x) - x| <= 2 + 2 |C0|, and      *)
(* sqrt x (1 + log x)^2 >= 1.                                                *)
(* ------------------------------------------------------------------------- *)

let CML_PSI_FROM_ONE = prove
 (`?C. !x. &1 <= x
           ==> abs(sum {n | 1 <= n /\ &n <= x} mangoldt - x)
               <= C * sqrt x * (&1 + log x) pow 2`,
  X_CHOOSE_TAC `C:real` VON_KOCH_PSI THEN
  EXISTS_TAC `&2 + &2 * abs C` THEN X_GEN_TAC `x:real` THEN DISCH_TAC THEN
  SUBGOAL_THEN `&0 <= log x /\ &1 <= sqrt x` STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[LOG_POS; CM_SQRT_BOUNDS]; ALL_TAC] THEN
  SUBGOAL_THEN
   `&1 <= (&1 + log x) pow 2 /\ log x pow 2 <= (&1 + log x) pow 2`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [MATCH_MP_TAC REAL_POW_LE_1; MATCH_MP_TAC REAL_POW_LE2] THEN
    ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `C * sqrt x * log x pow 2 <= abs C * sqrt x * (&1 + log x) pow 2`
  ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_LE_LMUL_ABS THEN CONJ_TAC THENL
     [MATCH_MP_TAC REAL_LE_MUL; MATCH_MP_TAC REAL_LE_LMUL] THEN
    ASM_REWRITE_TAC[REAL_LE_POW_2] THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  ABBREV_TAC `b = sqrt x * (&1 + log x) pow 2` THEN
  SUBGOAL_THEN `&1 <= b /\ abs C <= abs C * b` STRIP_ASSUME_TAC THENL
   [MATCH_MP_TAC(TAUT `p /\ (p ==> q) ==> p /\ q`) THEN CONJ_TAC THENL
     [EXPAND_TAC "b" THEN GEN_REWRITE_TAC LAND_CONV [GSYM REAL_MUL_LID] THEN
      MATCH_MP_TAC REAL_LE_MUL2 THEN ASM_REWRITE_TAC[REAL_POS];
      DISCH_TAC THEN GEN_REWRITE_TAC LAND_CONV [GSYM REAL_MUL_RID] THEN
      MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REWRITE_TAC[REAL_ABS_POS]];
    ALL_TAC] THEN
  REWRITE_TAC[REAL_ARITH `(&2 + &2 * c) * b = &2 * b + &2 * c * b`] THEN
  ASM_CASES_TAC `&2 <= x` THENL
   [FIRST_X_ASSUM(MP_TAC o SPEC `x:real`) THEN ASM_REWRITE_TAC[] THEN
    ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `&2`) THEN REWRITE_TAC[REAL_LE_REFL] THEN
  MP_TAC(SPECL [`x:real`; `&2`] CM_PSI_MONOTONE) THEN
  ANTS_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `&0 <= sum {n | 1 <= n /\ &n <= x} mangoldt` MP_TAC THENL
   [MATCH_MP_TAC SUM_POS_LE THEN REWRITE_TAC[MANGOLDT_POS_LE]; ALL_TAC] THEN
  SUBGOAL_THEN `C * sqrt(&2) * log(&2) pow 2 <= abs C * &2` MP_TAC THENL
   [ALL_TAC; ASM_REAL_ARITH_TAC] THEN
  MATCH_MP_TAC REAL_LE_LMUL_ABS THEN
  SUBGOAL_THEN
   `&0 <= sqrt(&2) /\ sqrt(&2) <= &2 /\
    &0 <= log(&2) pow 2 /\ log(&2) pow 2 <= &1`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[REAL_LE_POW_2] THEN REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC SQRT_POS_LE THEN REAL_ARITH_TAC;
      MATCH_MP_TAC REAL_LE_LSQRT THEN REAL_ARITH_TAC;
      MATCH_MP_TAC REAL_POW_1_LE THEN MP_TAC LOG_2_BOUNDS THEN
      REAL_ARITH_TAC];
    ALL_TAC] THEN
  ASM_SIMP_TAC[REAL_LE_MUL] THEN
  GEN_REWRITE_TAC RAND_CONV [GSYM REAL_MUL_RID] THEN
  MATCH_MP_TAC REAL_LE_MUL2 THEN ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The integrand of the theorem is integrable over every interval [a,b] with *)
(* a > 0: it is (psi(x) - x)^2, which is integrable                          *)
(* (CM_PSI_SQUARE_INTEGRABLE of Extras/cramer_mean_value.ml), times 1 / x^2, *)
(* which decreases on the interval (REAL_INTEGRABLE_DECREASING_PRODUCT).     *)
(* ------------------------------------------------------------------------- *)

let CML_PSI_QUOTIENT_INTEGRABLE = prove
 (`!a b. &0 < a
         ==> (\x. ((sum {n | 1 <= n /\ &n <= x} mangoldt - x) / x) pow 2)
             real_integrable_on real_interval[a,b]`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC REAL_INTEGRABLE_EQ THEN
  EXISTS_TAC
   `\x. inv(x pow 2) *
        (sum {n | 1 <= n /\ &n <= x} mangoldt - x) pow 2` THEN
  CONJ_TAC THENL
   [REWRITE_TAC[real_div; REAL_POW_MUL; REAL_POW_INV] THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  MATCH_MP_TAC REAL_INTEGRABLE_DECREASING_PRODUCT THEN
  REWRITE_TAC[CM_PSI_SQUARE_INTEGRABLE; IN_REAL_INTERVAL] THEN
  REPEAT STRIP_TAC THEN MATCH_MP_TAC REAL_LE_INV2 THEN CONJ_TAC THENL
   [MATCH_MP_TAC REAL_POW_LT; MATCH_MP_TAC REAL_POW_LE2] THEN
  ASM_REAL_ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* The range below the cut: the integral of ((psi(x) - x) / x)^2 over [1,Y]  *)
(* is at most B (1 + log Y)^5. By CML_PSI_FROM_ONE the integrand is at most  *)
(* C^2 (1 + log x)^4 / x <= k / x on [1,Y], with k = C^2 (1 + log Y)^4, and  *)
(* the integral of k / x over [1,Y] is k log Y (CML_LOG_DIAGONAL_INTEGRAL of *)
(* Extras/zero_log_mean.ml).                                                 *)
(* ------------------------------------------------------------------------- *)

let CML_LOW_RANGE = prove
 (`?B. !Y. &1 <= Y
           ==> real_integral (real_interval[&1,Y])
                 (\x. ((sum {n | 1 <= n /\ &n <= x} mangoldt - x) / x)
                      pow 2)
               <= B * (&1 + log Y) pow 5`,
  X_CHOOSE_TAC `C:real` CML_PSI_FROM_ONE THEN EXISTS_TAC `C pow 2` THEN
  X_GEN_TAC `Y:real` THEN DISCH_TAC THEN
  SUBGOAL_THEN `&0 <= log Y` ASSUME_TAC THENL
   [ASM_SIMP_TAC[LOG_POS]; ALL_TAC] THEN
  ABBREV_TAC `k = C pow 2 * (&1 + log Y) pow 4` THEN
  SUBGOAL_THEN `&0 <= k` ASSUME_TAC THENL
   [EXPAND_TAC "k" THEN MATCH_MP_TAC REAL_LE_MUL THEN
    REWRITE_TAC[REAL_LE_POW_2] THEN MATCH_MP_TAC REAL_POW_LE THEN
    ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(SPECL [`k:real`; `&1`; `Y:real`] CML_LOG_DIAGONAL_INTEGRAL) THEN
  ASM_REWRITE_TAC[REAL_LT_01; REAL_DIV_1] THEN DISCH_TAC THEN
  TRANS_TAC REAL_LE_TRANS `k * log Y` THEN CONJ_TAC THENL
   [ALL_TAC;
    EXPAND_TAC "k" THEN
    REWRITE_TAC[REAL_ARITH `c * x pow 5 = (c * x pow 4) * x`] THEN
    MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REWRITE_TAC[] THEN REAL_ARITH_TAC] THEN
  MATCH_MP_TAC HAS_REAL_INTEGRAL_LE THEN
  MAP_EVERY EXISTS_TAC
   [`\x. ((sum {n | 1 <= n /\ &n <= x} mangoldt - x) / x) pow 2`;
    `\x:real. k / x`; `real_interval[&1,Y]`] THEN
  ASM_SIMP_TAC[REAL_INTEGRABLE_INTEGRAL; CML_PSI_QUOTIENT_INTEGRABLE;
               REAL_LT_01] THEN
  X_GEN_TAC `x:real` THEN REWRITE_TAC[IN_REAL_INTERVAL] THEN STRIP_TAC THEN
  SUBGOAL_THEN `&0 < x /\ &0 <= x /\ &0 <= log x /\ log x <= log Y`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[LOG_POS; LOG_MONO_LE_IMP;
                 REAL_ARITH `&1 <= x ==> &0 < x`] THEN
    ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  ASM_SIMP_TAC[REAL_POW_DIV; REAL_LE_LDIV_EQ; REAL_POW_LT] THEN
  ASM_SIMP_TAC[REAL_FIELD `&0 < x ==> k / x * x pow 2 = k * x`] THEN
  TRANS_TAC REAL_LE_TRANS `(C * sqrt x * (&1 + log x) pow 2) pow 2` THEN
  CONJ_TAC THENL
   [REWRITE_TAC[GSYM REAL_LE_SQUARE_ABS] THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `x:real`) THEN ASM_REWRITE_TAC[] THEN
    REAL_ARITH_TAC;
    ALL_TAC] THEN
  ASM_SIMP_TAC[REAL_POW_MUL; SQRT_POW_2; REAL_POW_POW] THEN
  CONV_TAC NUM_REDUCE_CONV THEN
  REWRITE_TAC[REAL_ARITH `c * x * m = (c * m) * x`] THEN
  MATCH_MP_TAC REAL_LE_RMUL THEN ASM_REWRITE_TAC[] THEN EXPAND_TAC "k" THEN
  MATCH_MP_TAC REAL_LE_LMUL THEN REWRITE_TAC[REAL_LE_POW_2] THEN
  MATCH_MP_TAC REAL_POW_LE2 THEN ASM_REAL_ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* For 0 < a <= b the function 1 / x^2 has the integral 1/a - 1/b over       *)
(* [a,b]: the function -1 / x has the derivative 1 / x^2                     *)
(* (REAL_FUNDAMENTAL_THEOREM_OF_CALCULUS).                                   *)
(* ------------------------------------------------------------------------- *)

let CML_INVERSE_SQUARE_INTEGRAL = prove
 (`!a b. &0 < a /\ a <= b
         ==> ((\x. inv(x pow 2)) has_real_integral inv a - inv b)
             (real_interval[a,b])`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`\x:real. --inv x`; `\x:real. inv(x pow 2)`; `a:real`; `b:real`]
   REAL_FUNDAMENTAL_THEOREM_OF_CALCULUS) THEN
  ASM_REWRITE_TAC[REAL_ARITH `--x - --y = y - x`] THEN
  DISCH_THEN MATCH_MP_TAC THEN X_GEN_TAC `x:real` THEN
  REWRITE_TAC[IN_REAL_INTERVAL] THEN STRIP_TAC THEN
  REAL_DIFF_TAC THEN CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  REWRITE_TAC[real_div] THEN REAL_ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* An inequality for squares: for d > 0 and real numbers r and s,            *)
(*   |(s - r)^2 - r^2| <= d r^2 + (1 + 1/d) s^2.                             *)
(* For (s - r)^2 - r^2 = s^2 - 2 r s, and 2 |r s| <= d r^2 + s^2 / d, as     *)
(* (d r + s)^2 / d and (d r - s)^2 / d are not negative.                     *)
(* ------------------------------------------------------------------------- *)

let CML_SQUARE_DIFFERENCE = prove
 (`!d r s. &0 < d
           ==> abs((s - r) pow 2 - r pow 2)
               <= d * r pow 2 + (&1 + inv d) * s pow 2`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`inv d:real`; `(d * r + s) pow 2`] REAL_LE_MUL) THEN
  MP_TAC(SPECL [`inv d:real`; `(d * r - s) pow 2`] REAL_LE_MUL) THEN
  ASM_SIMP_TAC[REAL_LE_INV_EQ; REAL_LT_IMP_LE; REAL_LE_POW_2] THEN
  SUBGOAL_THEN
   `inv d * (d * r + s) pow 2 =
    d * r pow 2 + &2 * r * s + inv d * s pow 2 /\
    inv d * (d * r - s) pow 2 =
    d * r pow 2 - &2 * r * s + inv d * s pow 2`
  (CONJUNCTS_THEN SUBST1_TAC) THENL
   [UNDISCH_TAC `&0 < d` THEN CONV_TAC REAL_FIELD; ALL_TAC] THEN
  MP_TAC(SPEC `s:real` REAL_LE_POW_2) THEN REAL_ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* The comparison of two integrals against dx / x. Let 0 < a <= b and d > 0, *)
(* let f and g be integrable over [a,b], and suppose that at every x of      *)
(* [a,b] there are real numbers p and r with f(x) = p^2 / x, g(x) = r^2 / x  *)
(* and |p + r| <= E / sqrt x. Then                                           *)
(*   |integral of f - integral of g|                                         *)
(*     <= d (integral of g) + (1 + 1/d) E^2 / a.                             *)
(* For at such an x, with s = p + r, s^2 <= E^2 / x and                      *)
(*   |f(x) - g(x)| = |(s - r)^2 - r^2| / x                                   *)
(*                 <= d g(x) + (1 + 1/d) E^2 / x^2                           *)
(* (CML_SQUARE_DIFFERENCE), and the integral of 1 / x^2 over [a,b] is at     *)
(* most 1 / a (CML_INVERSE_SQUARE_INTEGRAL).                                 *)
(* ------------------------------------------------------------------------- *)

let CML_SQUARE_COMPARE = prove
 (`!d E f g a b.
        &0 < a /\ a <= b /\ &0 < d /\
        f real_integrable_on real_interval[a,b] /\
        g real_integrable_on real_interval[a,b] /\
        (!x. a <= x /\ x <= b
             ==> ?p r. f x = p pow 2 / x /\ g x = r pow 2 / x /\
                       abs(p + r) <= E / sqrt x)
        ==> abs(real_integral (real_interval[a,b]) f -
                real_integral (real_interval[a,b]) g)
            <= d * real_integral (real_interval[a,b]) g +
               (&1 + inv d) * E pow 2 / a`,
  REPEAT STRIP_TAC THEN
  ABBREV_TAC `k = (&1 + inv d) * E pow 2` THEN
  SUBGOAL_THEN `&0 <= &1 + inv d /\ &0 <= k` STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "k" THEN
    SUBGOAL_THEN `&0 < inv d` MP_TAC THENL
     [ASM_REWRITE_TAC[REAL_LT_INV_EQ]; ALL_TAC] THEN
    SIMP_TAC[REAL_LE_MUL; REAL_LE_POW_2;
             REAL_ARITH `&0 < i ==> &0 <= &1 + i`];
    ALL_TAC] THEN
  MP_TAC(SPECL [`a:real`; `b:real`] CML_INVERSE_SQUARE_INTEGRAL) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SPEC `k:real` o MATCH_MP HAS_REAL_INTEGRAL_LMUL) THEN
  REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `(\x. k * inv(x pow 2)) real_integrable_on real_interval[a,b] /\
    real_integral (real_interval[a,b]) (\x. k * inv(x pow 2)) =
    k * (inv a - inv b)`
  STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[real_integrable_on; REAL_INTEGRAL_UNIQUE]; ALL_TAC] THEN
  SUBGOAL_THEN
   `(\x. d * g x + k * inv(x pow 2)) real_integrable_on real_interval[a,b]`
  ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_INTEGRABLE_ADD THEN
    ASM_SIMP_TAC[REAL_INTEGRABLE_LMUL];
    ALL_TAC] THEN
  TRANS_TAC REAL_LE_TRANS
   `real_integral (real_interval[a,b])
      (\x. d * g x + k * inv(x pow 2))` THEN
  CONJ_TAC THENL
   [ALL_TAC;
    ASM_SIMP_TAC[REAL_INTEGRAL_ADD; REAL_INTEGRABLE_LMUL;
                 REAL_INTEGRAL_LMUL] THEN
    SUBGOAL_THEN `(&1 + inv d) * E pow 2 / a = k * inv a` SUBST1_TAC THENL
     [EXPAND_TAC "k" THEN REWRITE_TAC[real_div; REAL_MUL_ASSOC];
      ALL_TAC] THEN
    SUBGOAL_THEN `&0 <= k * inv b` MP_TAC THENL
     [MATCH_MP_TAC REAL_LE_MUL THEN ASM_REWRITE_TAC[REAL_LE_INV_EQ] THEN
      ASM_REAL_ARITH_TAC;
      REAL_ARITH_TAC]] THEN
  ASM_SIMP_TAC[GSYM REAL_INTEGRAL_SUB] THEN
  MATCH_MP_TAC REAL_INTEGRAL_ABS_BOUND_INTEGRAL THEN
  ASM_SIMP_TAC[REAL_INTEGRABLE_SUB; IN_REAL_INTERVAL] THEN
  X_GEN_TAC `x:real` THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `x:real`) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `p:real` (X_CHOOSE_THEN `r:real`
   (CONJUNCTS_THEN2 SUBST1_TAC (CONJUNCTS_THEN2 SUBST1_TAC ASSUME_TAC)))) THEN
  SUBGOAL_THEN `&0 < x` ASSUME_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `(p + r) pow 2 <= E pow 2 / x` ASSUME_TAC THENL
   [SUBGOAL_THEN `E pow 2 / x = (E / sqrt x) pow 2` SUBST1_TAC THENL
     [ASM_SIMP_TAC[REAL_POW_DIV; SQRT_POW_2; REAL_LT_IMP_LE]; ALL_TAC] THEN
    REWRITE_TAC[GSYM REAL_LE_SQUARE_ABS] THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(SPECL [`d:real`; `r:real`; `p + r:real`] CML_SQUARE_DIFFERENCE) THEN
  ASM_REWRITE_TAC[REAL_ARITH `(p + r) - r:real = p`] THEN
  MP_TAC(SPECL [`&1 + inv d`; `(p + r) pow 2`; `E pow 2 / x`]
    REAL_LE_LMUL) THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `p pow 2 / x - r pow 2 / x = (p pow 2 - r pow 2) / x /\
    d * r pow 2 / x + k * inv(x pow 2) = (d * r pow 2 + k / x) / x`
  (CONJUNCTS_THEN SUBST1_TAC) THENL
   [UNDISCH_TAC `&0 < x` THEN CONV_TAC REAL_FIELD; ALL_TAC] THEN
  ASM_SIMP_TAC[REAL_ABS_DIV; REAL_ARITH `&0 < x ==> abs x = x`;
               REAL_LE_DIV2_EQ] THEN
  EXPAND_TAC "k" THEN REWRITE_TAC[real_div; GSYM REAL_MUL_ASSOC] THEN
  REAL_ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* The range above the cut: for X >= exp(576), with L = log X and W = L^6,   *)
(* the integral over [W,X] of ((psi(x) - x) / x)^2 differs from the integral *)
(* P(X) over [W,X] of |S(X,y)|^2 / y by at most (P(X) + C) / L. This is      *)
(* CML_SQUARE_COMPARE on [W,X] with d = 1 / L and E = C0 L^2, C0 being the   *)
(* constant of CML_EXPLICIT_UNIFORM: at an x of [W,X], which is at least 2,  *)
(* let p = (psi(x) - x) / sqrt x and r = S(X,x), a real number, so that      *)
(* r^2 = |S(X,x)|^2 (CML_ZERO_SUM_REAL of Extras/zero_log_mean.ml); then     *)
(* |p + r| <= C0 L^2 / sqrt x. The second function is integrable by          *)
(* CML_LOG_MEAN_SQUARE of that file, and                                     *)
(*   (1 + L) (C0 L^2)^2 / L^6 = C0^2 (1 + L) / L^2 <= 2 C0^2 / L.            *)
(* ------------------------------------------------------------------------- *)

let CML_MAIN_RANGE = prove
 (`?C. !X. exp(&576) <= X
           ==> abs(real_integral (real_interval[log X pow 6,X])
                     (\x. ((sum {n | 1 <= n /\ &n <= x} mangoldt - x) / x)
                          pow 2) -
                   real_integral (real_interval[log X pow 6,X])
                     (\y. norm(vsum {g | abs g <= X /\
                                         riemann_zeta
                                           (Cx(&1 / &2) + ii * Cx g) =
                                         Cx(&0)}
                                    (\g. Cx(&(minimal k.
                                                ~(higher_complex_derivative
                                                    k riemann_zeta
                                                    (Cx(&1 / &2) +
                                                     ii * Cx g) =
                                                  Cx(&0)))) /
                                         (Cx(&1 / &2) + ii * Cx g) *
                                         Cx y cpow (ii * Cx g))) pow 2 /
                          y))
               <= (real_integral (real_interval[log X pow 6,X])
                     (\y. norm(vsum {g | abs g <= X /\
                                         riemann_zeta
                                           (Cx(&1 / &2) + ii * Cx g) =
                                         Cx(&0)}
                                    (\g. Cx(&(minimal k.
                                                ~(higher_complex_derivative
                                                    k riemann_zeta
                                                    (Cx(&1 / &2) +
                                                     ii * Cx g) =
                                                  Cx(&0)))) /
                                         (Cx(&1 / &2) + ii * Cx g) *
                                         Cx y cpow (ii * Cx g))) pow 2 /
                          y) +
                   C) / log X`,
  X_CHOOSE_TAC `C:real` CML_EXPLICIT_UNIFORM THEN
  EXISTS_TAC `&2 * C pow 2` THEN X_GEN_TAC `X:real` THEN DISCH_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP CML_CUT) THEN
  SUBGOAL_THEN `&0 < log X /\ &1 <= log X /\ &0 < log X pow 6`
  STRIP_ASSUME_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  W(MP_TAC o PART_MATCH (lhand o rand)
     (SPECL [`inv(log X)`; `C * log X pow 2`] CML_SQUARE_COMPARE) o
     lhand o snd) THEN
  ASM_REWRITE_TAC[REAL_LT_INV_EQ; REAL_INV_INV] THEN ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC CML_PSI_QUOTIENT_INTEGRABLE THEN ASM_REWRITE_TAC[];
      W(MP_TAC o PART_MATCH (lhand o rand) CML_LOG_MEAN_SQUARE o snd) THEN
      ASM_REWRITE_TAC[CM_ORDINATES_FINITE] THEN SIMP_TAC[];
      ALL_TAC] THEN
    X_GEN_TAC `x:real` THEN STRIP_TAC THEN
    SUBGOAL_THEN `&2 <= x /\ &0 < x /\ &0 <= x` STRIP_ASSUME_TAC THENL
     [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    EXISTS_TAC `(sum {n | 1 <= n /\ &n <= x} mangoldt - x) / sqrt x` THEN
    EXISTS_TAC
     `Re(vsum {g | abs g <= X /\
                   riemann_zeta(Cx(&1 / &2) + ii * Cx g) = Cx(&0)}
              (\g. Cx(&(minimal k.
                          ~(higher_complex_derivative k riemann_zeta
                              (Cx(&1 / &2) + ii * Cx g) = Cx(&0)))) /
                   (Cx(&1 / &2) + ii * Cx g) * Cx x cpow (ii * Cx g)))` THEN
    REPEAT CONJ_TAC THENL
     [ASM_SIMP_TAC[REAL_POW_DIV; SQRT_POW_2] THEN
      UNDISCH_TAC `&0 < x` THEN CONV_TAC REAL_FIELD;
      AP_THM_TAC THEN AP_TERM_TAC THEN
      MP_TAC(SPECL [`X:real`; `x:real`] CML_ZERO_SUM_REAL) THEN
      ASM_REWRITE_TAC[] THEN
      DISCH_THEN(SUBST1_TAC o MATCH_MP REAL_NORM) THEN
      REWRITE_TAC[REAL_POW2_ABS];
      FIRST_X_ASSUM(MP_TAC o SPECL [`X:real`; `x:real`]) THEN
      ASM_REWRITE_TAC[real_div; REAL_MUL_ASSOC]];
    ALL_TAC] THEN
  MATCH_MP_TAC(REAL_ARITH `b <= c ==> a <= b ==> a <= c`) THEN
  MATCH_MP_TAC(REAL_ARITH
   `a <= c / l ==> inv l * p + a <= (p + c) / l`) THEN
  SUBGOAL_THEN
   `(&1 + log X) * (C * log X pow 2) pow 2 / log X pow 6 =
    C pow 2 * (&1 + log X) / log X pow 2 /\
    (&2 * C pow 2) / log X = C pow 2 * (&2 * log X) / log X pow 2`
  (CONJUNCTS_THEN SUBST1_TAC) THENL
   [UNDISCH_TAC `&0 < log X` THEN CONV_TAC REAL_FIELD; ALL_TAC] THEN
  MATCH_MP_TAC REAL_LE_LMUL THEN REWRITE_TAC[REAL_LE_POW_2] THEN
  ASM_SIMP_TAC[REAL_LE_DIV2_EQ; REAL_POW_LT] THEN ASM_REAL_ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* For l >= 1 and u > 0, min(l, 2 / u) <= 3 l / (1 + u): for u <= 2 the left *)
(* side is at most l and 1 + u <= 3, and for u >= 2 it is at most 2 / u,     *)
(* where (2 / u) (1 + u) = 2 / u + 2 <= 3 <= 3 l.                            *)
(* ------------------------------------------------------------------------- *)

let CML_MIN_BOUND = prove
 (`!l u. &1 <= l /\ &0 < u ==> min l (&2 / u) <= (&3 * l) * inv(&1 + u)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[GSYM real_div] THEN
  ASM_SIMP_TAC[REAL_LE_RDIV_EQ; REAL_ARITH `&0 < u ==> &0 < &1 + u`] THEN
  DISJ_CASES_TAC(REAL_ARITH `u <= &2 \/ &2 <= u`) THENL
   [TRANS_TAC REAL_LE_TRANS `l * (&1 + u)` THEN CONJ_TAC THENL
     [MATCH_MP_TAC REAL_LE_RMUL THEN ASM_REAL_ARITH_TAC;
      REWRITE_TAC[REAL_ARITH
       `l * (&1 + u) <= &3 * l <=> l * u <= l * &2`] THEN
      MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REAL_ARITH_TAC];
    TRANS_TAC REAL_LE_TRANS `&2 / u * (&1 + u)` THEN CONJ_TAC THENL
     [MATCH_MP_TAC REAL_LE_RMUL THEN ASM_REAL_ARITH_TAC;
      SUBGOAL_THEN `&2 / u * (&1 + u) = &2 / u + &2` SUBST1_TAC THENL
       [UNDISCH_TAC `&0 < u` THEN CONV_TAC REAL_FIELD; ALL_TAC] THEN
      SUBGOAL_THEN `&2 / u <= &1` MP_TAC THENL
       [ASM_SIMP_TAC[REAL_LE_LDIV_EQ] THEN ASM_REAL_ARITH_TAC;
        ASM_REAL_ARITH_TAC]]]);;

(* ------------------------------------------------------------------------- *)
(* The pairs of the zeros. For every e > 0 there are Z and K such that for   *)
(* all X >= Z and all l >= 1 the sum over the pairs of different ordinates   *)
(* g, h with |g|, |h| <= X of |c(g)| |c(h)| min(l, 2 / |g - h|) is at most   *)
(* K + e l; here |c(g)| = m(g) / |1/2 + i g|. Let Z be the number of         *)
(* CML_PAIRS_TAIL of Extras/zero_log_mean.ml for e / 3, and write the sum as *)
(* the sum over all the pairs of w(g,h), which is 0 for g = h. By            *)
(* CML_NESTED_SPLIT of that file it is the sum of w over the pairs of        *)
(* ordinates up to X that are not both at most Z in absolute value, plus the *)
(* sum over the pairs of ordinates up to Z. In the second sum                *)
(* w(g,h) <= 2 |c(g)| |c(h)| / |g - h|, and the sum of these numbers is K.   *)
(* In the first, w(g,h) <= 3 l |c(g)| |c(h)| / (1 + |g - h|) (CML_MIN_BOUND; *)
(* CML_PAIR_WEIGHT_POS for g = h), and these terms add up to at most         *)
(* 3 l (e / 3).                                                              *)
(* ------------------------------------------------------------------------- *)

let CML_PAIRS_BOUND = prove
 (`!e. &0 < e
       ==> ?Z K. !X l.
             Z <= X /\ &1 <= l
             ==> sum {g | abs g <= X /\
                          riemann_zeta(Cx(&1 / &2) + ii * Cx g) = Cx(&0)}
                   (\g. sum ({h | abs h <= X /\
                                  riemann_zeta(Cx(&1 / &2) + ii * Cx h) =
                                  Cx(&0)} DELETE g)
                      (\h. norm(Cx(&(minimal k.
                                       ~(higher_complex_derivative k
                                           riemann_zeta
                                           (Cx(&1 / &2) + ii * Cx g) =
                                         Cx(&0)))) /
                                (Cx(&1 / &2) + ii * Cx g)) *
                           norm(Cx(&(minimal k.
                                       ~(higher_complex_derivative k
                                           riemann_zeta
                                           (Cx(&1 / &2) + ii * Cx h) =
                                         Cx(&0)))) /
                                (Cx(&1 / &2) + ii * Cx h)) *
                           min l (&2 / abs(g - h))))
                 <= K + e * l`,
  X_GEN_TAC `e:real` THEN DISCH_TAC THEN
  MP_TAC(SPEC `e / &3` CML_PAIRS_TAIL) THEN
  ASM_REWRITE_TAC[REAL_ARITH `&0 < e / &3 <=> &0 < e`] THEN
  MP_TAC CML_PAIR_WEIGHT_POS THEN
  REWRITE_TAC[COMPLEX_NORM_DIV; COMPLEX_NORM_CX; REAL_ABS_NUM; DELETE;
              SUM_RESTRICT_SET] THEN
  ABBREV_TAC
   `m (g:real) = minimal k. ~(higher_complex_derivative k riemann_zeta
                               (Cx(&1 / &2) + ii * Cx g) = Cx(&0))` THEN
  ABBREV_TAC `r (g:real) = norm(Cx(&1 / &2) + ii * Cx g)` THEN
  POP_ASSUM(LABEL_TAC "r") THEN
  ABBREV_TAC
   `z (g:real) <=> riemann_zeta(Cx(&1 / &2) + ii * Cx g) = Cx(&0)` THEN
  POP_ASSUM(LABEL_TAC "z") THEN
  DISCH_THEN(LABEL_TAC "pos") THEN
  DISCH_THEN(X_CHOOSE_THEN `Z:real` (LABEL_TAC "tail")) THEN
  SUBGOAL_THEN `!g h:real. &0 <= &(m g) / r g * &(m h) / r h`
  ASSUME_TAC THENL
   [USE_THEN "r" (fun th -> REWRITE_TAC[GSYM th]) THEN
    SIMP_TAC[REAL_LE_MUL; REAL_LE_DIV; REAL_POS; NORM_POS_LE];
    ALL_TAC] THEN
  SUBGOAL_THEN `!t. FINITE {g:real | abs g <= t /\ z g}` ASSUME_TAC THENL
   [USE_THEN "z" (fun th -> REWRITE_TAC[GSYM th; CM_ORDINATES_FINITE]);
    ALL_TAC] THEN
  EXISTS_TAC `Z:real` THEN
  EXISTS_TAC
   `sum {g | abs g <= Z /\ z g}
        (\g. sum {h | abs h <= Z /\ z h}
                 (\h. if ~(h = g)
                      then &(m g) / r g * &(m h) / r h * &2 / abs(g - h)
                      else &0))` THEN
  MAP_EVERY X_GEN_TAC [`X:real`; `l:real`] THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`\t. {g:real | abs g <= t /\ z g}`;
    `\g h. if ~(h = g)
           then &(m g) / r g * &(m h) / r h * min l (&2 / abs(g - h))
           else &0`;
    `Z:real`; `X:real`] CML_NESTED_SPLIT) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN REPEAT STRIP_TAC THEN
    ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC;
    DISCH_THEN SUBST1_TAC] THEN
  MATCH_MP_TAC(REAL_ARITH
   `t <= e * l /\ s <= K ==> t + s <= K + e * l`) THEN
  CONJ_TAC THENL
   [ALL_TAC;
    MATCH_MP_TAC SUM_LE THEN ASM_REWRITE_TAC[] THEN
    X_GEN_TAC `g:real` THEN DISCH_TAC THEN
    MATCH_MP_TAC SUM_LE THEN ASM_REWRITE_TAC[] THEN
    X_GEN_TAC `h:real` THEN DISCH_TAC THEN
    COND_CASES_TAC THEN REWRITE_TAC[REAL_LE_REFL; REAL_MUL_ASSOC] THEN
    MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REWRITE_TAC[] THEN
    REAL_ARITH_TAC] THEN
  TRANS_TAC REAL_LE_TRANS
   `sum {g | abs g <= X /\ z g}
        (\g. sum {h | h IN {g | abs g <= X /\ z g} /\
                      ~(g IN {g | abs g <= Z /\ z g} /\
                        h IN {g | abs g <= Z /\ z g})}
                 (\h. (&3 * l) *
                      &(m g) * &(m h) /
                      (r g * r h * (&1 + abs(g - h)))))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC SUM_LE THEN ASM_REWRITE_TAC[] THEN
    X_GEN_TAC `g:real` THEN DISCH_TAC THEN
    MATCH_MP_TAC SUM_LE THEN ASM_SIMP_TAC[FINITE_RESTRICT] THEN
    X_GEN_TAC `h:real` THEN DISCH_THEN(K ALL_TAC) THEN
    COND_CASES_TAC THENL
     [ALL_TAC;
      MATCH_MP_TAC REAL_LE_MUL THEN ASM_REWRITE_TAC[] THEN
      ASM_REAL_ARITH_TAC] THEN
    SUBGOAL_THEN
     `(&3 * l) * &(m g) * &(m h) / (r g * r h * (&1 + abs(g - h))) =
      (&(m g) / r g * &(m h) / r h) * (&3 * l) * inv(&1 + abs(g - h))`
    SUBST1_TAC THENL
     [REWRITE_TAC[real_div; REAL_INV_MUL] THEN REAL_ARITH_TAC; ALL_TAC] THEN
    GEN_REWRITE_TAC LAND_CONV [REAL_MUL_ASSOC] THEN
    MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC CML_MIN_BOUND THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  REWRITE_TAC[SUM_LMUL] THEN
  MATCH_MP_TAC(REAL_ARITH
   `(&3 * l) * t <= (&3 * l) * e / &3 ==> (&3 * l) * t <= e * l`) THEN
  MATCH_MP_TAC REAL_LE_LMUL THEN
  CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  REMOVE_THEN "tail" (MP_TAC o SPEC `X:real`) THEN
  ASM_REWRITE_TAC[SUM_LMUL] THEN
  MATCH_MP_TAC(REAL_ARITH `a = b ==> b <= e ==> a <= e`) THEN
  MATCH_MP_TAC SUM_EQ THEN X_GEN_TAC `g:real` THEN
  REWRITE_TAC[IN_ELIM_THM] THEN STRIP_TAC THEN
  AP_TERM_TAC THEN AP_THM_TAC THEN AP_TERM_TAC THEN
  REWRITE_TAC[EXTENSION; IN_ELIM_THM] THEN X_GEN_TAC `h:real` THEN
  ASM_REWRITE_TAC[] THEN ASM_CASES_TAC `(z:real->bool) h` THEN
  ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* From the diagonal to the limit. Let P and D be real functions, with D(X)  *)
(* tending to A as X grows, and suppose that for every e > 0 there are Z and *)
(* K with                                                                    *)
(*   |P(X) - log(X / W) D(X)| <= K + e log(X / W),   W = log^6 X,            *)
(* for all X >= Z. Then P(X) / log X tends to A. For let X >= exp(576), with *)
(* L = log X and l = log L, so that log(X / W) = L - 6 l and                 *)
(* 1 <= l <= L / 12 (CML_CUT). Then                                          *)
(*   P(X) - L A = (P(X) - (L - 6 l) D(X)) + (L - 6 l) (D(X) - A) - 6 l A,    *)
(* and with the hypothesis for e / 4 and |D(X) - A| < e / 4                  *)
(*   |P(X) - L A| <= K + (e / 4) L + (e / 4) L + 6 l |A| < e L               *)
(* as soon as K / L + 6 |A| l / L < e / 2, which holds for all large X       *)
(* (CML_LOG_LOG_LIMIT with the exponents 0 and 1).                           *)
(* ------------------------------------------------------------------------- *)

let CML_LIMIT_TRANSFER = prove
 (`!P D A.
        (D ---> A) at_posinfinity /\
        (!e. &0 < e
             ==> ?Z K. !X. Z <= X
                           ==> abs(P X - log(X / log X pow 6) * D X)
                               <= K + e * log(X / log X pow 6))
        ==> ((\X. P X / log X) ---> A) at_posinfinity`,
  REPEAT GEN_TAC THEN REWRITE_TAC[REALLIM_AT_POSINFINITY; real_ge] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "D") (LABEL_TAC "P")) THEN
  X_GEN_TAC `e:real` THEN DISCH_TAC THEN
  REMOVE_THEN "P" (MP_TAC o SPEC `e / &4`) THEN
  REMOVE_THEN "D" (MP_TAC o SPEC `e / &4`) THEN
  ASM_REWRITE_TAC[REAL_ARITH `&0 < e / &4 <=> &0 < e`] THEN
  DISCH_THEN(X_CHOOSE_THEN `b1:real` (LABEL_TAC "D")) THEN
  DISCH_THEN(X_CHOOSE_THEN `Z:real` (X_CHOOSE_THEN `K:real`
    (LABEL_TAC "P"))) THEN
  SUBGOAL_THEN
   `((\X. K * log(log X) pow 0 / log X +
          (&6 * abs A) * log(log X) pow 1 / log X) ---> &0) at_posinfinity`
  MP_TAC THENL
   [MATCH_MP_TAC REALLIM_NULL_ADD THEN CONJ_TAC THEN
    MATCH_MP_TAC REALLIM_NULL_LMUL THEN REWRITE_TAC[CML_LOG_LOG_LIMIT];
    ALL_TAC] THEN
  REWRITE_TAC[REALLIM_AT_POSINFINITY; real_ge; REAL_SUB_RZERO] THEN
  DISCH_THEN(MP_TAC o SPEC `e / &2`) THEN ASM_REWRITE_TAC[REAL_HALF] THEN
  DISCH_THEN(X_CHOOSE_THEN `b2:real` (LABEL_TAC "N")) THEN
  EXISTS_TAC `max (exp(&576)) (max Z (max b1 b2))` THEN
  X_GEN_TAC `X:real` THEN REWRITE_TAC[REAL_MAX_LE] THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP CML_CUT) THEN
  REMOVE_THEN "P" (MP_TAC o SPEC `X:real`) THEN
  REMOVE_THEN "D" (MP_TAC o SPEC `X:real`) THEN
  REMOVE_THEN "N" (MP_TAC o SPEC `X:real`) THEN
  ASM_REWRITE_TAC[real_pow; REAL_POW_1] THEN
  MAP_EVERY UNDISCH_TAC
   [`&12 * log(log X) <= log X`; `&1 <= log(log X)`; `&576 <= log X`] THEN
  MAP_EVERY SPEC_TAC
   [(`(P:real->real) X`,`p:real`); (`(D:real->real) X`,`d:real`);
    (`log(log X)`,`l:real`); (`log X`,`L:real`)] THEN
  REPEAT GEN_TAC THEN REPEAT DISCH_TAC THEN
  SUBGOAL_THEN `&0 < L` ASSUME_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `K + &6 * abs A * l < e / &2 * L` ASSUME_TAC THENL
   [UNDISCH_TAC `abs(K * &1 / L + (&6 * abs A) * l / L) < e / &2` THEN
    ASM_SIMP_TAC[REAL_FIELD
     `&0 < L ==> K * &1 / L + (&6 * a) * l / L = (K + &6 * a * l) / L`] THEN
    ASM_SIMP_TAC[GSYM REAL_LT_LDIV_EQ] THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `abs((L - &6 * l) * (d - A)) <= L * e / &4 /\
    e / &4 * (L - &6 * l) <= e / &4 * L /\
    abs(&6 * l * A) = &6 * abs A * l`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THENL
     [REWRITE_TAC[REAL_ABS_MUL] THEN MATCH_MP_TAC REAL_LE_MUL2 THEN
      ASM_REAL_ARITH_TAC;
      MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REAL_ARITH_TAC;
      REWRITE_TAC[REAL_ABS_MUL; REAL_ABS_NUM] THEN
      ASM_SIMP_TAC[REAL_ARITH `&1 <= l ==> abs l = l`] THEN REAL_ARITH_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN `abs(p - L * A) < e * L` MP_TAC THENL
   [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  ASM_SIMP_TAC[REAL_FIELD `&0 < L ==> p / L - A = (p - L * A) / L`;
               REAL_ABS_DIV; REAL_ARITH `&0 < L ==> abs L = L`;
               REAL_LT_LDIV_EQ]);;

(* ------------------------------------------------------------------------- *)
(* The mean square of the sum over the zeros. There is a number A > 0 to     *)
(* which the sums D(T) of m(g)^2 / |1/2 + i g|^2 over the ordinates g with   *)
(* |g| <= T tend (CML_DIAGONAL_LIMIT of Extras/zero_log_mean.ml), and with   *)
(* W = log^6 X the integral P(X) over [W,X] of |S(X,y)|^2 / y, divided by    *)
(* log X, tends to the same A. By CML_LIMIT_TRANSFER it is enough that for   *)
(* every e > 0 there are Z and K with                                        *)
(*   |P(X) - log(X / W) D(X)| <= K + e log(X / W)                            *)
(* for all X >= Z. Let Z and K be those of CML_PAIRS_BOUND and               *)
(* X >= max(Z, exp(576)). By CML_LOG_MEAN_SQUARE of Extras/zero_log_mean.ml  *)
(* for the set of the ordinates up to X, the coefficients                    *)
(* c(g) = m(g) / (1/2 + i g) and the interval [W,X], the left side is at     *)
(* most the sum over the pairs of CML_PAIRS_BOUND with                       *)
(* l = log(X / W) = log X - 6 log log X >= 1 (CML_CUT).                      *)
(* ------------------------------------------------------------------------- *)

let CML_MAIN_TERM_LIMIT = prove
 (`?A. &0 < A /\
       ((\T. sum {g | abs g <= T /\
                      riemann_zeta(Cx(&1 / &2) + ii * Cx g) = Cx(&0)}
                 (\g. &(minimal k.
                          ~(higher_complex_derivative k riemann_zeta
                              (Cx(&1 / &2) + ii * Cx g) =
                            Cx(&0))) pow 2 /
                      norm(Cx(&1 / &2) + ii * Cx g) pow 2))
        ---> A) at_posinfinity /\
       ((\X. real_integral (real_interval[log X pow 6,X])
               (\y. norm(vsum {g | abs g <= X /\
                                   riemann_zeta(Cx(&1 / &2) + ii * Cx g) =
                                   Cx(&0)}
                              (\g. Cx(&(minimal k.
                                          ~(higher_complex_derivative k
                                              riemann_zeta
                                              (Cx(&1 / &2) + ii * Cx g) =
                                            Cx(&0)))) /
                                   (Cx(&1 / &2) + ii * Cx g) *
                                   Cx y cpow (ii * Cx g))) pow 2 / y) /
             log X)
        ---> A) at_posinfinity`,
  X_CHOOSE_THEN `A:real` STRIP_ASSUME_TAC CML_DIAGONAL_LIMIT THEN
  EXISTS_TAC `A:real` THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC CML_LIMIT_TRANSFER THEN
  EXISTS_TAC
   `\T. sum {g | abs g <= T /\
                 riemann_zeta(Cx(&1 / &2) + ii * Cx g) = Cx(&0)}
            (\g. &(minimal k. ~(higher_complex_derivative k riemann_zeta
                                  (Cx(&1 / &2) + ii * Cx g) = Cx(&0)))
                 pow 2 /
                 norm(Cx(&1 / &2) + ii * Cx g) pow 2)` THEN
  ASM_REWRITE_TAC[] THEN X_GEN_TAC `e:real` THEN DISCH_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP CML_PAIRS_BOUND) THEN
  DISCH_THEN(X_CHOOSE_THEN `Z:real` (X_CHOOSE_THEN `K:real`
    (LABEL_TAC "pairs"))) THEN
  MAP_EVERY EXISTS_TAC [`max Z (exp(&576))`; `K:real`] THEN
  X_GEN_TAC `X:real` THEN REWRITE_TAC[REAL_MAX_LE] THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP CML_CUT) THEN
  MP_TAC(ISPECL
   [`{g | abs g <= X /\ riemann_zeta(Cx(&1 / &2) + ii * Cx g) = Cx(&0)}`;
    `\g. Cx(&(minimal k. ~(higher_complex_derivative k riemann_zeta
                            (Cx(&1 / &2) + ii * Cx g) = Cx(&0)))) /
         (Cx(&1 / &2) + ii * Cx g)`;
    `log X pow 6`; `X:real`] CML_LOG_MEAN_SQUARE) THEN
  ASM_REWRITE_TAC[CM_ORDINATES_FINITE] THEN
  ANTS_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  DISCH_THEN(MP_TAC o CONJUNCT2) THEN
  REWRITE_TAC[COMPLEX_NORM_DIV; COMPLEX_NORM_CX; REAL_ABS_NUM;
              REAL_POW_DIV] THEN
  MATCH_MP_TAC(REAL_ARITH `b <= c ==> a <= b ==> a <= c`) THEN
  REMOVE_THEN "pairs" (MP_TAC o SPECL
   [`X:real`; `log X - &6 * log(log X)`]) THEN
  ASM_REWRITE_TAC[COMPLEX_NORM_DIV; COMPLEX_NORM_CX; REAL_ABS_NUM] THEN
  DISCH_THEN MATCH_MP_TAC THEN ASM_REAL_ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* A small change of the numerator. Let P(X) / log X tend to A, and let      *)
(* |J(X) - P(X)| <= (P(X) + C) / log X for all X >= b. Then J(X) / log X     *)
(* tends to A: it is P(X) / log X plus (J(X) - P(X)) / log X, and for        *)
(* X >= max(b, exp(1)) the second term is at most                            *)
(* (P(X) / log X + C / log X) / log X in absolute value, which tends to      *)
(* (A + C 0) 0 = 0 (CML_LOG_LOG_LIMIT with the exponent 0).                  *)
(* ------------------------------------------------------------------------- *)

let CML_LIMIT_PERTURB = prove
 (`!J P A C b.
        ((\X. P X / log X) ---> A) at_posinfinity /\
        (!X. b <= X ==> abs(J X - P X) <= (P X + C) / log X)
        ==> ((\X. J X / log X) ---> A) at_posinfinity`,
  REPEAT STRIP_TAC THEN
  MATCH_MP_TAC REALLIM_TRANSFORM_EVENTUALLY THEN
  EXISTS_TAC `\X. (J X - P X) / log X + (P:real->real) X / log X` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC ALWAYS_EVENTUALLY THEN REWRITE_TAC[real_div] THEN
    REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBST1_TAC(REAL_ARITH `A = &0 + A`) THEN MATCH_MP_TAC REALLIM_ADD THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC REALLIM_NULL_COMPARISON THEN
  EXISTS_TAC
   `\X. ((P:real->real) X / log X + C * log(log X) pow 0 / log X) *
        log(log X) pow 0 / log X` THEN
  CONJ_TAC THENL
   [REWRITE_TAC[EVENTUALLY_AT_POSINFINITY; real_ge; real_pow] THEN
    EXISTS_TAC `max b (exp(&1))` THEN X_GEN_TAC `X:real` THEN
    REWRITE_TAC[REAL_MAX_LE] THEN STRIP_TAC THEN
    SUBGOAL_THEN `&0 < log X` ASSUME_TAC THENL
     [MATCH_MP_TAC(REAL_ARITH `&1 <= x ==> &0 < x`) THEN
      GEN_REWRITE_TAC LAND_CONV [GSYM LOG_EXP] THEN
      MATCH_MP_TAC LOG_MONO_LE_IMP THEN ASM_REWRITE_TAC[REAL_EXP_POS_LT];
      ALL_TAC] THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `X:real`) THEN
    ASM_SIMP_TAC[REAL_ABS_DIV; REAL_ARITH `&0 < x ==> abs x = x`;
                 REAL_LE_LDIV_EQ;
                 REAL_FIELD
                  `&0 < l ==> ((p / l + C * &1 / l) * &1 / l) * l =
                              (p + C) / l`];
    ALL_TAC] THEN
  SUBST1_TAC(REAL_ARITH `&0 = (A + C * &0) * &0`) THEN
  MATCH_MP_TAC REALLIM_MUL THEN REWRITE_TAC[CML_LOG_LOG_LIMIT] THEN
  MATCH_MP_TAC REALLIM_ADD THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC REALLIM_LMUL THEN REWRITE_TAC[CML_LOG_LOG_LIMIT]);;

(* ------------------------------------------------------------------------- *)
(* Cramer's mean value theorem with its constant. Let A be the number of     *)
(* CML_MAIN_TERM_LIMIT, and for X >= exp(576) let W = log^6 X, which lies in *)
(* [2,X] (CML_CUT). The integral over [W,X] of ((psi(x) - x) / x)^2, divided *)
(* by log X, tends to A (CML_MAIN_RANGE, CML_LIMIT_PERTURB). The integral    *)
(* over [1,W] is not negative and at most                                    *)
(* B (1 + log W)^5 <= |B| (12 log log X)^5 (CML_LOW_RANGE, as                *)
(* log W = 6 log log X >= 1); divided by log X it tends to 0                 *)
(* (CML_LOG_LOG_LIMIT with the exponent 5). The sum of the two integrals is  *)
(* the integral over [1,X] (REAL_INTEGRAL_COMBINE).                          *)
(* ------------------------------------------------------------------------- *)

let CRAMER_MEAN_VALUE_LIMIT = prove
 (`?A. &0 < A /\
       ((\T. sum {g | abs g <= T /\
                      riemann_zeta(Cx(&1 / &2) + ii * Cx g) = Cx(&0)}
                 (\g. &(minimal k.
                          ~(higher_complex_derivative k riemann_zeta
                              (Cx(&1 / &2) + ii * Cx g) =
                            Cx(&0))) pow 2 /
                      norm(Cx(&1 / &2) + ii * Cx g) pow 2))
        ---> A) at_posinfinity /\
       (!X. &1 <= X
            ==> (\x. ((sum {n | 1 <= n /\ &n <= x} mangoldt - x) / x)
                     pow 2)
                real_integrable_on real_interval[&1,X]) /\
       ((\X. real_integral (real_interval[&1,X])
               (\x. ((sum {n | 1 <= n /\ &n <= x} mangoldt - x) / x)
                    pow 2) / log X)
        ---> A) at_posinfinity`,
  X_CHOOSE_THEN `A:real` STRIP_ASSUME_TAC CML_MAIN_TERM_LIMIT THEN
  X_CHOOSE_TAC `C:real` CML_MAIN_RANGE THEN
  X_CHOOSE_TAC `B:real` CML_LOW_RANGE THEN
  EXISTS_TAC `A:real` THEN ASM_REWRITE_TAC[] THEN
  SIMP_TAC[CML_PSI_QUOTIENT_INTEGRABLE; REAL_LT_01] THEN
  FIRST_X_ASSUM(MP_TAC o MATCH_MP
   (REWRITE_RULE[IMP_CONJ] CML_LIMIT_PERTURB)) THEN
  DISCH_THEN(MP_TAC o SPECL
   [`\X. real_integral (real_interval[log X pow 6,X])
           (\x. ((sum {n | 1 <= n /\ &n <= x} mangoldt - x) / x) pow 2)`;
    `C:real`; `exp(&576)`]) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `!Y. &0 <= real_integral (real_interval[&1,Y])
                (\x. ((sum {n | 1 <= n /\ &n <= x} mangoldt - x) / x)
                     pow 2)`
  ASSUME_TAC THENL
   [GEN_TAC THEN MATCH_MP_TAC REAL_INTEGRAL_POS THEN
    SIMP_TAC[CML_PSI_QUOTIENT_INTEGRABLE; REAL_LT_01; REAL_LE_POW_2];
    ALL_TAC] THEN
  MATCH_MP_TAC REALLIM_TRANSFORM_EVENTUALLY THEN
  EXISTS_TAC
   `\X. real_integral (real_interval[&1,log X pow 6])
          (\x. ((sum {n | 1 <= n /\ &n <= x} mangoldt - x) / x) pow 2) /
        log X +
        real_integral (real_interval[log X pow 6,X])
          (\x. ((sum {n | 1 <= n /\ &n <= x} mangoldt - x) / x) pow 2) /
        log X` THEN
  CONJ_TAC THENL
   [REWRITE_TAC[EVENTUALLY_AT_POSINFINITY; real_ge] THEN
    EXISTS_TAC `exp(&576)` THEN X_GEN_TAC `X:real` THEN DISCH_TAC THEN
    FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP CML_CUT) THEN
    REWRITE_TAC[REAL_ARITH `a / l + b / l = (a + b) / l`] THEN
    AP_THM_TAC THEN AP_TERM_TAC THEN MATCH_MP_TAC REAL_INTEGRAL_COMBINE THEN
    ASM_SIMP_TAC[CML_PSI_QUOTIENT_INTEGRABLE; REAL_LT_01] THEN
    ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBST1_TAC(REAL_ARITH `A = &0 + A`) THEN MATCH_MP_TAC REALLIM_ADD THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC REALLIM_NULL_COMPARISON THEN
  EXISTS_TAC `\X. (abs B * &12 pow 5) * log(log X) pow 5 / log X` THEN
  CONJ_TAC THENL
   [ALL_TAC;
    MATCH_MP_TAC REALLIM_NULL_LMUL THEN REWRITE_TAC[CML_LOG_LOG_LIMIT]] THEN
  REWRITE_TAC[EVENTUALLY_AT_POSINFINITY; real_ge] THEN
  EXISTS_TAC `exp(&576)` THEN X_GEN_TAC `X:real` THEN DISCH_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP CML_CUT) THEN
  SUBGOAL_THEN `&0 < log X` ASSUME_TAC THENL
   [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  ASM_SIMP_TAC[REAL_ABS_DIV; REAL_ARITH `&0 < x ==> abs x = x`;
               REAL_ARITH `&0 <= x ==> abs x = x`;
               REAL_ARITH `c * a / l = (c * a) / l`; REAL_LE_DIV2_EQ] THEN
  UNDISCH_TAC
   `!Y. &1 <= Y
        ==> real_integral (real_interval[&1,Y])
              (\x. ((sum {n | 1 <= n /\ &n <= x} mangoldt - x) / x) pow 2)
            <= B * (&1 + log Y) pow 5` THEN
  DISCH_THEN(MP_TAC o SPEC `log X pow 6`) THEN
  ANTS_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  MATCH_MP_TAC(REAL_ARITH `b <= c ==> a <= b ==> a <= c`) THEN
  ASM_SIMP_TAC[LOG_POW; GSYM REAL_POW_MUL; GSYM REAL_MUL_ASSOC] THEN
  MATCH_MP_TAC REAL_LE_LMUL_ABS THEN CONJ_TAC THENL
   [MATCH_MP_TAC REAL_POW_LE; MATCH_MP_TAC REAL_POW_LE2] THEN
  ASM_REAL_ARITH_TAC);;

prioritize_real();;
prioritize_num();;
