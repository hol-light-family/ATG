(* ========================================================================= *)
(* The mean square of a sum of powers y^(i g) against the weight dy / y,     *)
(* with its diagonal exact, and the sums over the zeros of the Riemann zeta  *)
(* function that go with it: the diagonal, the tails and the rows of the     *)
(* double series over the pairs of the zeros.                                *)
(*                                                                           *)
(*   CML_LOG_MEAN_SQUARE                                                     *)
(*     |- !S c a b.                                                          *)
(*          FINITE S /\ &0 < a /\ a <= b                                     *)
(*          ==> (\y. norm(vsum S (\g. c g * Cx y cpow (ii * Cx g))) pow 2 /  *)
(*                   y)                                                      *)
(*              real_integrable_on real_interval[a,b] /\                     *)
(*              abs(real_integral (real_interval[a,b])                       *)
(*                    (\y. norm(vsum S (\g. c g * Cx y cpow (ii * Cx g)))    *)
(*                         pow 2 / y) -                                      *)
(*                  log(b / a) * sum S (\g. norm(c g) pow 2))                *)
(*              <= sum S (\g. sum (S DELETE g)                               *)
(*                              (\h. norm(c g) * norm(c h) *                 *)
(*                                   min (log(b / a)) (&2 / abs(g - h))))    *)
(*   CML_DIAGONAL_LIMIT                                                      *)
(*     |- ?A. ((\T. sum {g | abs g <= T /\                                   *)
(*                          riemann_zeta(Cx(&1 / &2) + ii * Cx g) = Cx(&0)}  *)
(*                    (\g. &(minimal k.                                      *)
(*                             ~(higher_complex_derivative k riemann_zeta    *)
(*                                 (Cx(&1 / &2) + ii * Cx g) =               *)
(*                               Cx(&0))) pow 2 /                            *)
(*                         norm(Cx(&1 / &2) + ii * Cx g) pow 2))             *)
(*             ---> A) at_posinfinity /\                                     *)
(*            &0 < A                                                         *)
(*   CML_PAIRS_TAIL                                                          *)
(*     |- !e. &0 < e                                                         *)
(*            ==> ?Z. !T.                                                    *)
(*                 Z <= T                                                    *)
(*                 ==> sum {g | abs g <= T /\                                *)
(*                              riemann_zeta(Cx(&1 / &2) + ii * Cx g) =      *)
(*                              Cx(&0)}                                      *)
(*                       (\g. sum {h | abs h <= T /\                         *)
(*                                     ~(abs g <= Z /\ abs h <= Z) /\        *)
(*                                     riemann_zeta                          *)
(*                                       (Cx(&1 / &2) + ii * Cx h) =         *)
(*                                     Cx(&0)}                               *)
(*                              (\h. &(minimal k.                            *)
(*                                       ~(higher_complex_derivative k       *)
(*                                           riemann_zeta                    *)
(*                                           (Cx(&1 / &2) + ii * Cx g) =     *)
(*                                         Cx(&0))) *                        *)
(*                                   &(minimal k.                            *)
(*                                       ~(higher_complex_derivative k       *)
(*                                           riemann_zeta                    *)
(*                                           (Cx(&1 / &2) + ii * Cx h) =     *)
(*                                         Cx(&0))) /                        *)
(*                                   (norm(Cx(&1 / &2) + ii * Cx g) *        *)
(*                                    norm(Cx(&1 / &2) + ii * Cx h) *        *)
(*                                    (&1 + abs(g - h)))))                   *)
(*                     <= e                                                  *)
(*   CML_ROW_SUM                                                             *)
(*     |- !t. ?B. !T.                                                        *)
(*             sum {g | abs g <= T /\                                        *)
(*                      riemann_zeta(Cx(&1 / &2) + ii * Cx g) = Cx(&0)}      *)
(*                 (\g. &(minimal k.                                         *)
(*                          ~(higher_complex_derivative k riemann_zeta       *)
(*                              (Cx(&1 / &2) + ii * Cx g) =                  *)
(*                            Cx(&0))) /                                     *)
(*                      (norm(Cx(&1 / &2) + ii * Cx g) * (&1 + abs(g - t)))) *)
(*             <= B                                                          *)
(*   CML_ZERO_SUM_REAL                                                       *)
(*     |- !T y.                                                              *)
(*          &0 < y                                                           *)
(*          ==> real(vsum {g | abs g <= T /\                                 *)
(*                             riemann_zeta(Cx(&1 / &2) + ii * Cx g) =       *)
(*                             Cx(&0)}                                       *)
(*                     (\g. Cx(&(minimal k.                                  *)
(*                                 ~(higher_complex_derivative k             *)
(*                                     riemann_zeta                          *)
(*                                     (Cx(&1 / &2) + ii * Cx g) =           *)
(*                                   Cx(&0)))) /                             *)
(*                          (Cx(&1 / &2) + ii * Cx g) *                      *)
(*                          Cx y cpow (ii * Cx g)))                          *)
(*                                                                           *)
(* In the usual notation. Let S be a finite set of real numbers, c a complex *)
(* function on S and 0 < a <= b, and let U(y) be the sum over g in S of      *)
(* c(g) y^(i g). The integral over [a,b] of |U(y)|^2 / y exists, and it      *)
(* differs from                                                              *)
(*   log(b/a) times the sum over g in S of |c(g)|^2                          *)
(* by at most the sum over the pairs g, h in S with g other than h of        *)
(*   |c(g)| |c(h)| min(log(b/a), 2 / |g - h|).                               *)
(* This is the first statement; there is no zeta function in it. For the     *)
(* others, the real numbers g with zeta(1/2 + i g) = 0 are called ordinates, *)
(* as in Extras/zero_ordinates.ml; rho = 1/2 + i g is the zero, and m(g) is  *)
(* its order, the least k such that the k-th derivative of zeta at rho is    *)
(* not 0. The sums over the pairs of ordinates g, h with |g|, |h| <= T of    *)
(*   m(g) m(h) / (|rho| |rho'| (1 + |g - h|)),   rho' = 1/2 + i h,           *)
(* are bounded (CM_ZERO_PAIRS of Extras/zero_pair_sums.ml): the double       *)
(* series over the pairs of the zeros converges. The second statement is on  *)
(* its diagonal: the sums of m(g)^2 / |rho|^2 over the ordinates g with      *)
(* |g| <= T tend to a limit A as T grows, and A > 0. The third is on its     *)
(* tails: for every e > 0 there is a Z such that for every T >= Z the pairs  *)
(* g, h with |g|, |h| <= T, but not both |g| <= Z and |h| <= Z, add up to at *)
(* most e. The fourth is on its rows, with any real number t in the place of *)
(* the second ordinate: the sums over the ordinates g with |g| <= T of       *)
(*   m(g) / (|rho| (1 + |g - t|))                                            *)
(* are at most a number B that depends on t and not on T. The fifth says     *)
(* that for y > 0 the sum over the ordinates g with |g| <= T of              *)
(* (m(g) / rho) y^(i g) is a real number.                                    *)
(*                                                                           *)
(* These are the lemmas on the zeros for two theorems on psi(x), the sum of  *)
(* the von Mangoldt function over the n <= x. By the explicit formula        *)
(* (Extras/explicit_formula.ml), (psi(x) - x) / sqrt x is, up to a small     *)
(* error, minus the sum of (m(g) / rho) x^(i g) over the ordinates up to a   *)
(* height, which is real by the fifth statement. Cramer's mean value theorem *)
(* with its constant (Extras/cramer_mean_limit.ml) says that 1 / log X times *)
(* the integral over [1,X] of ((psi(x) - x) / x)^2 tends to the sum of       *)
(* m(g)^2 / |rho|^2 over the ordinates, the number A of the second           *)
(* statement: the first statement with c(g) = m(g) / rho gives the mean      *)
(* square of the sum over the zeros against dx / x, its diagonal is the sum  *)
(* that tends to A, and the pairs off the diagonal are small by the third    *)
(* statement. The theorem of E. Schmidt, in the case that the Riemann        *)
(* hypothesis holds (Extras/schmidt_oscillation.ml), says that there is a    *)
(* c > 0 such that psi(x) - x >= c sqrt x for arbitrarily large x and        *)
(* psi(x) - x <= -c sqrt x for arbitrarily large x; the proof there takes    *)
(* the means of (psi(x) - x) / (x sqrt x) against cos(t log x - a), where    *)
(* only the term of g = t resonates, and the fourth statement bounds the     *)
(* other terms of the sum over the zeros. See H. Cramer, "Ein Mittelwertsatz *)
(* in der Primzahltheorie", Mathematische Zeitschrift 12 (1922), 147-153,    *)
(* H. L. Montgomery and R. C. Vaughan, Multiplicative number theory I,       *)
(* chapter 13, and E. Schmidt, "Ueber die Anzahl der Primzahlen unter        *)
(* gegebener Grenze", Mathematische Annalen 57 (1903), 195-204.              *)
(*                                                                           *)
(* The statements have no hypothesis. The first is analysis and uses none.   *)
(* The others are about the zeros on the critical line, and they are         *)
(* consequences of the Riemann hypothesis, a theorem of this repository      *)
(* (RH_MAIN_RIEMANN_HYPOTHESIS of RH/riemann_hypothesis.ml): it enters       *)
(* through CM_ZERO_PAIRS and CM_ORDINATES_FINITE of                          *)
(* Extras/zero_pair_sums.ml, XI_SUM_REFLECT of                               *)
(* Extras/xi_partial_fractions.ml and ZETA_ZERO_ORDINATE_EXISTS of           *)
(* Extras/zero_ordinates.ml, whose proofs count the zeros of the function    *)
(* (s - 1) zeta(s) in the half-plane Re s > 0, all of which lie on the line  *)
(* Re s = 1/2 (VK_XI_ZERO_HALF of Extras/von_koch_zeta.ml). The numbers A, Z *)
(* and B are only said to exist, and the third statement has no rate. The    *)
(* number A is the sum of m(g)^2 / |rho|^2 over all the ordinates. If all    *)
(* the zeros are simple, it is the sum of the m(g) / |rho|^2, which is       *)
(* 2 + gamma - log(4 pi), gamma being Euler's constant                       *)
(* (ZETA_ZEROS_INVERSE_SQUARES of Extras/zeta_zeros_inverse_squares.ml);     *)
(* that all the zeros are simple is not known, and it is not claimed here.   *)
(* In the statements:                                                        *)
(*                                                                           *)
(* - Cx embeds the real numbers in the complex numbers, ii is the imaginary  *)
(*   unit and w cpow z is the power w^z of HOL Light, exp(z log w) for w     *)
(*   other than 0 (Multivariate/transcendentals.ml); vsum and sum are finite *)
(*   sums of complex and of real numbers, real_integral s f is the integral  *)
(*   of the real function f over the set s, and (f ---> l) at_posinfinity    *)
(*   says that f(T) tends to l as the real number T grows                    *)
(*   (Multivariate/realanalysis.ml).                                         *)
(* - riemann_zeta is the zeta function of HOL Light (Multivariate/zeta.ml);  *)
(*   minimal k. P k is the least natural number k with P k, and              *)
(*   higher_complex_derivative k f z is the k-th derivative of f at z.       *)
(* - The sets of ordinates are finite (CM_ORDINATES_FINITE), so that the     *)
(*   sums are sums over the ordinates.                                       *)
(* - In the first statement S DELETE g is the set S without g, so that       *)
(*   2 / |g - h| is never a quotient by 0. The hypothesis a <= b is needed:  *)
(*   for b < a the integral is 0 and the right side is not positive.         *)
(* - In the third statement the inner sum for g is over the ordinates h with *)
(*   |h| <= T, without those with |h| <= Z if |g| <= Z. For T = Z every      *)
(*   inner set is empty.                                                     *)
(* - In the fourth statement t is any real number; it need not be an         *)
(*   ordinate.                                                               *)
(* - In the fifth statement y is positive: for y < 0 the power y^(i g) of    *)
(*   HOL Light is exp(-pi g) |y|^(i g), and the terms of g and of -g are no  *)
(*   longer complex conjugates.                                              *)
(*                                                                           *)
(* The proofs, in the order of the file.                                     *)
(*                                                                           *)
(* The mean value lemma. For y > 0 the number |U(y)|^2 / y is the double sum *)
(* over g and h in S of Re(c(g) cnj(c(h)) y^(-1 + i (g - h)))                *)
(* (CML_LOG_SQUARE_EXPAND, from CM_SQUARE_EXPAND of                          *)
(* Extras/zero_pair_sums.ml, which is the same for the powers                *)
(* y^(1/2 + i g)). For g = h the term is |c(g)|^2 / y, with the integral     *)
(* |c(g)|^2 log(b/a) over [a,b] (CML_LOG_DIAGONAL_INTEGRAL). For g other     *)
(* than h, with u = g - h and k = c(g) cnj(c(h)), the function               *)
(* Re(k y^(-1 + i u)) has the integral Re(k (b^(i u) - a^(i u)) / (i u))     *)
(* (CM_POWER_MEAN_INTEGRAL of that file), which is at most 2 |k| / |u| in    *)
(* absolute value, as |y^(i u)| = 1 (CML_LOG_PAIR_INTEGRAL); and the         *)
(* integral is at most |k| log(b/a) in absolute value, as the function is at *)
(* most |k| / y (CML_LOG_PAIR_LOG). The sum of the integrals is the integral *)
(* of the sum (HAS_REAL_INTEGRAL_SUM). CM_MEAN_SQUARE of                     *)
(* Extras/zero_pair_sums.ml is an upper bound for the weight dy and the      *)
(* powers y^(1/2 + i g), with a constant in front of all the pairs; here the *)
(* diagonal is exact, which is what a limit needs.                           *)
(*                                                                           *)
(* Nested sums. A real function on the real line that does not decrease and  *)
(* is bounded above has a limit at infinity, the least upper bound of its    *)
(* values (CML_MONO_BOUNDED). Let Q(t), for real t, be finite sets of real   *)
(* numbers that grow with t, and w a function of two real numbers without    *)
(* negative values whose sums D(t) over the pairs of Q(t) are bounded. For   *)
(* z <= t, D(t) is D(z) plus the sum of w over the pairs of Q(t) that are    *)
(* not both in Q(z) (CML_NESTED_SPLIT). So D does not decrease               *)
(* (CML_NESTED_MONO) and has a limit l; and if D(Z) > l - e, then for every  *)
(* t >= Z the pairs of Q(t) that are not both in Q(Z) add up to at most e    *)
(* (CML_NESTED_TAIL).                                                        *)
(*                                                                           *)
(* The zeros. The third statement is CML_NESTED_TAIL for the sets Q(t) of    *)
(* the ordinates g with |g| <= t and the terms of CM_ZERO_PAIRS, which are   *)
(* not negative (CML_PAIR_WEIGHT_POS). For the second, the sums d(T) of      *)
(* m(g)^2 / |rho|^2 do not decrease with T, and d(T) <= D(T), as the term of *)
(* g in d(T) is the term of the pair g, g in D(T); so they have a limit A    *)
(* (CML_MONO_BOUNDED). There is an ordinate a > 0 of order other than 0      *)
(* (CML_ORDINATE_EXISTS, from ZETA_ZERO_ORDINATE_EXISTS of                   *)
(* Extras/zero_ordinates.ml), and A >= d(a) >= m(a)^2 / |1/2 + i a|^2 > 0    *)
(* (CML_LINE_NORM). For the fourth, let a be such an ordinate. For real      *)
(* numbers g and t,                                                          *)
(*   1 / (1 + |g - t|) <= (1 + |t - a|) / (1 + |a - g|)                      *)
(* (CML_SHIFT_DISTANCE), so that the term of g in the fourth statement is at *)
(* most (1 + |t - a|) |1/2 + i a| / m(a) times the term of the pair a, g of  *)
(* the double series; and for T >= |a| the terms of the pairs a, g with      *)
(* |g| <= T add up to at most D(T) (SUM_POS_BOUND). For the fifth, the       *)
(* complex conjugate of (m(g) / rho) y^(i g) is the term of -g, as the       *)
(* conjugate of y^(i g) is y^(-i g) for y > 0 (CNJ_CPOW) and m(-g) = m(g)    *)
(* (XI_ORDINATES_SYMMETRIC of Extras/xi_partial_fractions.ml); and the sum   *)
(* does not change if g is replaced by -g in its terms (XI_SUM_REFLECT of    *)
(* that file). So the sum is its own conjugate.                              *)
(*                                                                           *)
(* Lemmas:                                                                   *)
(*   CML_CPOW_II_NORM           |y^(i u)| = 1 for y > 0                      *)
(*   CML_LOG_PAIR_INTEGRAL      the integral of Re(a y^(-1 + i u)) over      *)
(*                              [X,Y] is at most 2 |a| / |u|, for u other    *)
(*                              than 0                                       *)
(*   CML_LOG_DIAGONAL_INTEGRAL  the integral of c / y over [X,Y] is          *)
(*                              c log(Y / X)                                 *)
(*   CML_LOG_PAIR_LOG           the integral of Re(a y^(-1 + i u)) over      *)
(*                              [X,Y] is at most |a| log(Y / X)              *)
(*   CML_CPOW_SHIFT_2           Re(a y^(2 + w)) = y^2 Re(a y^w)              *)
(*   CML_CPOW_HALF_NORM         |y^(1/2)|^2 = y for y > 0                    *)
(*   CML_LOG_SQUARE_EXPAND      |U(y)|^2 / y as a double sum                 *)
(*   CML_MONO_BOUNDED           a function that does not decrease and is     *)
(*                              bounded has a limit at infinity              *)
(*   CML_NESTED_SPLIT           the double sum over Q(t) is the double sum   *)
(*                              over Q(z) plus the pairs that are not both   *)
(*                              in Q(z)                                      *)
(*   CML_NESTED_MONO            double sums of terms >= 0 over nested sets   *)
(*                              do not decrease                              *)
(*   CML_NESTED_TAIL            if they are bounded, the pairs that are not  *)
(*                              both in Q(Z) add up to at most e             *)
(*   CML_PAIR_WEIGHT_POS        the terms of the double series over the      *)
(*                              pairs of the zeros are not negative          *)
(*   CML_LINE_NORM              |1/2 + i g| > 0                              *)
(*   CML_ORDINATE_EXISTS        there is an ordinate g > 0 of order other    *)
(*                              than 0                                       *)
(*   CML_SHIFT_DISTANCE         1 / (1 + |g - t|) is at most                 *)
(*                              (1 + |t - h|) / (1 + |h - g|)                *)
(*                                                                           *)
(* Needs: Extras/zero_pair_sums.ml (CM_SQUARE_EXPAND,                        *)
(* CM_POWER_MEAN_INTEGRAL, CM_ZERO_PAIRS, CM_ORDINATES_FINITE),              *)
(* Extras/xi_partial_fractions.ml (XI_ORDINATES_SYMMETRIC, XI_SUM_REFLECT)   *)
(* and Extras/zero_ordinates.ml (ZETA_ZERO_ORDINATE_EXISTS); in their load,  *)
(* RH/rh_primes_round_sampling.ml (RH_PRIMES_ROUND_SINGLE_LE_SUM: a term of  *)
(* a finite sum of numbers that are not negative is at most the sum). Of HOL *)
(* Light, all in that load: Multivariate/transcendentals.ml (cpow with       *)
(* NORM_CPOW_REAL, CNJ_CPOW, CPOW_ADD, CPOW_N and CPOW_NEG; LOG_DIV,         *)
(* EXP_LOG), Multivariate/realanalysis.ml                                    *)
(* (REAL_FUNDAMENTAL_THEOREM_OF_CALCULUS, HAS_REAL_INTEGRAL_SUM,             *)
(* HAS_REAL_INTEGRAL_EQ, REAL_INTEGRAL_ABS_BOUND_INTEGRAL,                   *)
(* REAL_INTEGRAL_UNIQUE; REALLIM_AT_POSINFINITY),                            *)
(* Multivariate/complex_algebra.ml (COMPLEX_NORM_GE_RE_IM, COMPLEX_MUL_CNJ,  *)
(* REAL_CNJ, CNJ_VSUM, VSUM_COMPLEX_LMUL), Multivariate/vectors.ml (VSUM_EQ, *)
(* NORM_ARITH) and the core (SUP; SUM_POS_BOUND, SUM_SUBSET_SIMPLE,          *)
(* SUM_RESTRICT_SET, SUM_DELETE, SUM_ABS_LE, SUM_EQ_0).                      *)
(* Priority: real.                                                           *)
(* ========================================================================= *)

type_invention_error := false;;
needs "Extras/xi_partial_fractions.ml";;
type_invention_error := false;;
needs "Extras/zero_pair_sums.ml";;
type_invention_error := false;;
needs "Extras/zero_ordinates.ml";;
type_invention_error := false;;
needs "RH/rh_primes_round_sampling.ml";;
type_invention_error := false;;
needs "Multivariate/transcendentals.ml";;
type_invention_error := false;;
needs "Multivariate/realanalysis.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* The powers y^(i u). For real numbers y > 0 and u the number y^(i u) has   *)
(* the absolute value 1: the real part of the exponent is 0                  *)
(* (NORM_CPOW_REAL).                                                         *)
(* ------------------------------------------------------------------------- *)

let CML_CPOW_II_NORM = prove
 (`!y u. &0 < y ==> norm(Cx y cpow (ii * Cx u)) = &1`,
  SIMP_TAC[NORM_CPOW_REAL; REAL_CX; RE_CX; RE_MUL_II; IM_CX; REAL_NEG_0;
           REAL_MUL_LZERO; REAL_EXP_0]);;

(* ------------------------------------------------------------------------- *)
(* A pair off the diagonal. For a complex number a, a real number u other    *)
(* than 0 and 0 < X <= Y the function Re(a y^(-1 + i u)) of y is integrable  *)
(* over [X,Y], and its integral is at most 2 |a| / |u| in absolute value: it *)
(* is the real part of a (Y^(i u) - X^(i u)) / (i u) (CM_POWER_MEAN_INTEGRAL *)
(* of Extras/zero_pair_sums.ml with w = -1 + i u, for which w + 1 = i u is   *)
(* not 0), and |Y^(i u)| = |X^(i u)| = 1.                                    *)
(* ------------------------------------------------------------------------- *)

let CML_LOG_PAIR_INTEGRAL = prove
 (`!a u X Y. &0 < X /\ X <= Y /\ ~(u = &0)
             ==> (\y. Re(a * Cx y cpow (--Cx(&1) + ii * Cx u)))
                 real_integrable_on real_interval[X,Y] /\
                 abs(real_integral (real_interval[X,Y])
                       (\y. Re(a * Cx y cpow (--Cx(&1) + ii * Cx u))))
                 <= &2 * norm a / abs u`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`a:complex`; `--Cx(&1) + ii * Cx u`; `X:real`; `Y:real`]
    CM_POWER_MEAN_INTEGRAL) THEN
  REWRITE_TAC[COMPLEX_RING `(--Cx(&1) + z) + Cx(&1) = z`] THEN
  ASM_REWRITE_TAC[COMPLEX_ENTIRE; II_NZ; CX_INJ] THEN DISCH_TAC THEN
  CONJ_TAC THENL [ASM_MESON_TAC[real_integrable_on]; ALL_TAC] THEN
  FIRST_ASSUM(SUBST1_TAC o MATCH_MP REAL_INTEGRAL_UNIQUE) THEN
  TRANS_TAC REAL_LE_TRANS
   `norm(a * (Cx Y cpow (ii * Cx u) - Cx X cpow (ii * Cx u)) /
         (ii * Cx u))` THEN
  REWRITE_TAC[COMPLEX_NORM_GE_RE_IM] THEN
  REWRITE_TAC[COMPLEX_NORM_MUL; COMPLEX_NORM_DIV; COMPLEX_NORM_II;
              COMPLEX_NORM_CX; REAL_MUL_LID;
              REAL_ARITH `&2 * a / u = a * &2 / u`] THEN
  MATCH_MP_TAC REAL_LE_LMUL THEN REWRITE_TAC[NORM_POS_LE] THEN
  ASM_SIMP_TAC[REAL_LE_DIV2_EQ; GSYM REAL_ABS_NZ] THEN
  MATCH_MP_TAC(NORM_ARITH
   `norm p = &1 /\ norm q = &1 ==> norm(p - q) <= &2`) THEN
  CONJ_TAC THEN MATCH_MP_TAC CML_CPOW_II_NORM THEN ASM_REAL_ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* The diagonal. For 0 < X <= Y the function c / y of y has the integral     *)
(* c log(Y / X) over [X,Y]: the function c log y has the derivative c / y    *)
(* for y > 0 (REAL_FUNDAMENTAL_THEOREM_OF_CALCULUS), and                     *)
(* log(Y / X) = log Y - log X.                                               *)
(* ------------------------------------------------------------------------- *)

let CML_LOG_DIAGONAL_INTEGRAL = prove
 (`!c X Y. &0 < X /\ X <= Y
           ==> ((\y. c / y) has_real_integral c * log(Y / X))
               (real_interval[X,Y])`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `c * log(Y / X) = c * log Y - c * log X` SUBST1_TAC THENL
   [SUBGOAL_THEN `log(Y / X) = log Y - log X` SUBST1_TAC THENL
     [MATCH_MP_TAC LOG_DIV THEN ASM_REAL_ARITH_TAC; REAL_ARITH_TAC];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`\y. c * log y`; `\y:real. c / y`; `X:real`; `Y:real`]
    REAL_FUNDAMENTAL_THEOREM_OF_CALCULUS) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
  X_GEN_TAC `y:real` THEN REWRITE_TAC[IN_REAL_INTERVAL] THEN STRIP_TAC THEN
  REAL_DIFF_TAC THEN CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  REWRITE_TAC[real_div] THEN REAL_ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* The second bound of a pair. With a, u, X and Y as before, the integral of *)
(* Re(a y^(-1 + i u)) over [X,Y] is at most |a| log(Y / X) in absolute       *)
(* value: the function, which is integrable by CML_LOG_PAIR_INTEGRAL, is at  *)
(* most |a| / y in absolute value, as |y^(-1 + i u)| = 1 / y                 *)
(* (NORM_CPOW_REAL), and the integral of |a| / y is |a| log(Y / X)           *)
(* (CML_LOG_DIAGONAL_INTEGRAL, REAL_INTEGRAL_ABS_BOUND_INTEGRAL).            *)
(* ------------------------------------------------------------------------- *)

let CML_LOG_PAIR_LOG = prove
 (`!a u X Y. &0 < X /\ X <= Y /\ ~(u = &0)
             ==> abs(real_integral (real_interval[X,Y])
                       (\y. Re(a * Cx y cpow (--Cx(&1) + ii * Cx u))))
                 <= norm a * log(Y / X)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`norm(a:complex)`; `X:real`; `Y:real`]
    CML_LOG_DIAGONAL_INTEGRAL) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  FIRST_ASSUM(SUBST1_TAC o SYM o MATCH_MP REAL_INTEGRAL_UNIQUE) THEN
  MATCH_MP_TAC REAL_INTEGRAL_ABS_BOUND_INTEGRAL THEN
  ASM_SIMP_TAC[CML_LOG_PAIR_INTEGRAL] THEN
  CONJ_TAC THENL [ASM_MESON_TAC[real_integrable_on]; ALL_TAC] THEN
  X_GEN_TAC `y:real` THEN REWRITE_TAC[IN_REAL_INTERVAL] THEN STRIP_TAC THEN
  SUBGOAL_THEN `&0 < y` ASSUME_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  TRANS_TAC REAL_LE_TRANS `norm(a * Cx y cpow (--Cx(&1) + ii * Cx u))` THEN
  REWRITE_TAC[COMPLEX_NORM_GE_RE_IM; COMPLEX_NORM_MUL] THEN
  REWRITE_TAC[real_div] THEN MATCH_MP_TAC REAL_LE_LMUL THEN
  REWRITE_TAC[NORM_POS_LE] THEN
  ASM_SIMP_TAC[NORM_CPOW_REAL; REAL_CX; RE_CX] THEN
  REWRITE_TAC[RE_ADD; RE_NEG; RE_CX; RE_MUL_II; IM_CX; REAL_NEG_0;
              REAL_ADD_RID; REAL_MUL_LNEG; REAL_MUL_LID; REAL_EXP_NEG] THEN
  ASM_SIMP_TAC[EXP_LOG; REAL_LE_REFL]);;

(* ------------------------------------------------------------------------- *)
(* Two facts on the powers of a real number y, for the passage from the      *)
(* powers y^(1/2 + i g) of Extras/zero_pair_sums.ml to the powers y^(i g):   *)
(* Re(a y^(2 + w)) = y^2 Re(a y^w) for complex numbers a and w (CPOW_ADD,    *)
(* CPOW_N), and |y^(1/2)|^2 = y for y > 0 (NORM_CPOW_REAL).                  *)
(* ------------------------------------------------------------------------- *)

let CML_CPOW_SHIFT_2 = prove
 (`!a w y. Re(a * Cx y cpow (Cx(&2) + w)) = y pow 2 * Re(a * Cx y cpow w)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[CPOW_ADD] THEN
  SUBGOAL_THEN `Cx y cpow Cx(&2) = Cx(y pow 2)` SUBST1_TAC THENL
   [REWRITE_TAC[CPOW_N; CX_INJ; CX_POW] THEN COND_CASES_TAC THEN
    ASM_REWRITE_TAC[COMPLEX_POW_ZERO; ARITH];
    REWRITE_TAC[COMPLEX_RING `a * Cx r * w = Cx r * a * w`; RE_MUL_CX]]);;

let CML_CPOW_HALF_NORM = prove
 (`!y. &0 < y ==> norm(Cx y cpow Cx(&1 / &2)) pow 2 = y`,
  REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[NORM_CPOW_REAL; REAL_CX; RE_CX; GSYM REAL_EXP_N] THEN
  REWRITE_TAC[REAL_ARITH `&2 * &1 / &2 * l = l`] THEN
  ASM_SIMP_TAC[EXP_LOG]);;

(* ------------------------------------------------------------------------- *)
(* The square of a sum of powers y^(i g), divided by y. Let S be a finite    *)
(* set of real numbers, c a complex function on it and y > 0, and let U(y)   *)
(* be the sum of c(g) y^(i g) over g in S. Then |U(y)|^2 / y is the double   *)
(* sum over g and h in S of Re(c(g) cnj(c(h)) y^(-1 + i (g - h))). For       *)
(* y^(1/2) U(y) is the sum of c(g) y^(1/2 + i g), and the square of its      *)
(* absolute value, which is y |U(y)|^2, is the double sum of                 *)
(* Re(c(g) cnj(c(h)) y^(1 + i (g - h))) (CM_SQUARE_EXPAND of                 *)
(* Extras/zero_pair_sums.ml), that is y^2 times the double sum of the        *)
(* statement (CML_CPOW_SHIFT_2).                                             *)
(* ------------------------------------------------------------------------- *)

let CML_LOG_SQUARE_EXPAND = prove
 (`!S c y. FINITE S /\ &0 < y
           ==> norm(vsum S (\g. c g * Cx y cpow (ii * Cx g))) pow 2 / y =
               sum S (\g. sum S (\h.
                 Re((c g * cnj(c h)) *
                    Cx y cpow (--Cx(&1) + ii * Cx(g - h)))))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`S:real->bool`; `c:real->complex`; `y:real`]
    CM_SQUARE_EXPAND) THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `vsum S (\g. c g * Cx y cpow (Cx(&1 / &2) + ii * Cx g)) =
    Cx y cpow Cx(&1 / &2) * vsum S (\g. c g * Cx y cpow (ii * Cx g))`
  SUBST1_TAC THENL
   [ASM_SIMP_TAC[GSYM VSUM_COMPLEX_LMUL] THEN MATCH_MP_TAC VSUM_EQ THEN
    REWRITE_TAC[CPOW_ADD] THEN REPEAT STRIP_TAC THEN CONV_TAC COMPLEX_RING;
    ALL_TAC] THEN
  REWRITE_TAC[COMPLEX_RING `Cx(&1) + z = Cx(&2) + (--Cx(&1) + z)`] THEN
  ASM_SIMP_TAC[CML_CPOW_SHIFT_2; SUM_LMUL; COMPLEX_NORM_MUL; REAL_POW_MUL;
               CML_CPOW_HALF_NORM] THEN
  DISCH_TAC THEN
  MATCH_MP_TAC(REAL_FIELD
   `&0 < y /\ y * n = y pow 2 * d ==> n / y = d`) THEN
  ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The mean value lemma with the weight dy / y. Let S be a finite set of     *)
(* real numbers, c a complex function on it and 0 < a <= b, and let U(y) be  *)
(* the sum of c(g) y^(i g) over g in S. Then |U(y)|^2 / y is integrable over *)
(* [a,b], and its integral differs from log(b/a) times the sum of the        *)
(* |c(g)|^2 by at most the sum over the pairs g, h in S with g other than h  *)
(* of |c(g)| |c(h)| min(log(b/a), 2 / |g - h|). By CML_LOG_SQUARE_EXPAND the *)
(* integral is the double sum of the integrals J(g,h) of                     *)
(* Re(c(g) cnj(c(h)) y^(-1 + i (g - h))) over [a,b] (HAS_REAL_INTEGRAL_SUM). *)
(* For g = h the function is |c(g)|^2 / y, and J(g,g) = |c(g)|^2 log(b/a)    *)
(* (CML_LOG_DIAGONAL_INTEGRAL): the diagonal is exact. For g other than h,   *)
(* |J(g,h)| is at most |c(g)| |c(h)| times 2 / |g - h|                       *)
(* (CML_LOG_PAIR_INTEGRAL) and times log(b/a) (CML_LOG_PAIR_LOG).            *)
(* ------------------------------------------------------------------------- *)

let CML_LOG_MEAN_SQUARE = prove
 (`!S c a b.
      FINITE S /\ &0 < a /\ a <= b
      ==> (\y. norm(vsum S (\g. c g * Cx y cpow (ii * Cx g))) pow 2 / y)
          real_integrable_on real_interval[a,b] /\
          abs(real_integral (real_interval[a,b])
                (\y. norm(vsum S (\g. c g * Cx y cpow (ii * Cx g))) pow 2 /
                     y) -
              log(b / a) * sum S (\g. norm(c g) pow 2))
          <= sum S (\g. sum (S DELETE g)
                          (\h. norm(c g) * norm(c h) *
                               min (log(b / a)) (&2 / abs(g - h))))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ABBREV_TAC
   `J = \g h. real_integral (real_interval[a,b])
               (\y. Re((c g * cnj(c h)) *
                       Cx y cpow (--Cx(&1) + ii * Cx(g - h))))` THEN
  SUBGOAL_THEN
   `!g h:real.
        ((\y. Re((c g * cnj(c h)) * Cx y cpow (--Cx(&1) + ii * Cx(g - h))))
         has_real_integral (J g h)) (real_interval[a,b]) /\
        (g = h ==> J g h = log(b / a) * norm((c:real->complex) g) pow 2) /\
        (~(g = h)
         ==> abs(J g h) <= norm(c g) * norm(c h) *
                           min (log(b / a)) (&2 / abs(g - h)))`
  ASSUME_TAC THENL
   [REPEAT GEN_TAC THEN EXPAND_TAC "J" THEN REWRITE_TAC[] THEN
    ASM_CASES_TAC `g:real = h` THENL
     [FIRST_X_ASSUM(SUBST_ALL_TAC o SYM) THEN
      REWRITE_TAC[REAL_SUB_REFL; COMPLEX_MUL_RZERO; COMPLEX_ADD_RID] THEN
      SUBGOAL_THEN
       `((\y. Re((c g * cnj(c g)) * Cx y cpow (--Cx(&1)))) has_real_integral
         norm((c:real->complex) g) pow 2 * log(b / a)) (real_interval[a,b])`
      ASSUME_TAC THENL
       [MATCH_MP_TAC HAS_REAL_INTEGRAL_EQ THEN
        EXISTS_TAC `\y. norm((c:real->complex) g) pow 2 / y` THEN
        ASM_SIMP_TAC[CML_LOG_DIAGONAL_INTEGRAL; IN_REAL_INTERVAL] THEN
        X_GEN_TAC `y:real` THEN STRIP_TAC THEN
        SUBGOAL_THEN `Cx y cpow (--Cx(&1)) = Cx(inv y)` SUBST1_TAC THENL
         [REWRITE_TAC[CPOW_NEG; CPOW_N; COMPLEX_POW_1; CX_INJ; CX_INV] THEN
          COND_CASES_TAC THENL [ASM_REAL_ARITH_TAC; REFL_TAC];
          REWRITE_TAC[COMPLEX_MUL_CNJ; GSYM CX_POW; GSYM CX_MUL; RE_CX;
                      real_div]];
        ALL_TAC] THEN
      FIRST_ASSUM(SUBST1_TAC o MATCH_MP REAL_INTEGRAL_UNIQUE) THEN
      ASM_REWRITE_TAC[] THEN REAL_ARITH_TAC;
      ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN
    MP_TAC(SPECL
     [`(c:real->complex) g * cnj(c h)`; `g - h:real`; `a:real`; `b:real`]
     CML_LOG_PAIR_INTEGRAL) THEN
    MP_TAC(SPECL
     [`(c:real->complex) g * cnj(c h)`; `g - h:real`; `a:real`; `b:real`]
     CML_LOG_PAIR_LOG) THEN
    ASM_REWRITE_TAC[REAL_SUB_0; COMPLEX_NORM_MUL; COMPLEX_NORM_CNJ] THEN
    REPEAT STRIP_TAC THENL
     [ASM_SIMP_TAC[GSYM HAS_REAL_INTEGRAL_INTEGRAL]; ALL_TAC] THEN
    REWRITE_TAC[REAL_MUL_ASSOC] THEN
    MATCH_MP_TAC(REAL_ARITH
     `z <= p * x /\ z <= p * y ==> z <= p * min x y`) THEN
    ASM_REWRITE_TAC[REAL_ARITH `(p * q) * &2 / u = &2 * (p * q) / u`];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `((\y. norm(vsum S (\g. c g * Cx y cpow (ii * Cx g))) pow 2 / y)
     has_real_integral
     sum S (\g. sum S (\h. (J:real->real->real) g h))) (real_interval[a,b])`
  ASSUME_TAC THENL
   [MATCH_MP_TAC HAS_REAL_INTEGRAL_EQ THEN
    EXISTS_TAC
     `\y. sum S (\g. sum S (\h.
            Re((c g * cnj(c h)) *
               Cx y cpow (--Cx(&1) + ii * Cx(g - h)))))` THEN
    CONJ_TAC THENL
     [X_GEN_TAC `y:real` THEN REWRITE_TAC[IN_REAL_INTERVAL] THEN
      STRIP_TAC THEN CONV_TAC SYM_CONV THEN REWRITE_TAC[] THEN
      MATCH_MP_TAC CML_LOG_SQUARE_EXPAND THEN ASM_REWRITE_TAC[] THEN
      ASM_REAL_ARITH_TAC;
      ALL_TAC] THEN
    MATCH_MP_TAC HAS_REAL_INTEGRAL_SUM THEN ASM_REWRITE_TAC[] THEN
    X_GEN_TAC `g:real` THEN DISCH_TAC THEN
    MATCH_MP_TAC HAS_REAL_INTEGRAL_SUM THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  CONJ_TAC THENL [ASM_MESON_TAC[real_integrable_on]; ALL_TAC] THEN
  FIRST_ASSUM(SUBST1_TAC o MATCH_MP REAL_INTEGRAL_UNIQUE) THEN
  ASM_SIMP_TAC[GSYM SUM_LMUL; GSYM SUM_SUB] THEN
  MATCH_MP_TAC SUM_ABS_LE THEN ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `g:real` THEN DISCH_TAC THEN REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `sum S (\h. (J:real->real->real) g h) -
    log(b / a) * norm((c:real->complex) g) pow 2 =
    sum (S DELETE g) (\h. J g h)`
  SUBST1_TAC THENL
   [ASM_SIMP_TAC[SUM_DELETE] THEN ASM_MESON_TAC[]; ALL_TAC] THEN
  MATCH_MP_TAC SUM_ABS_LE THEN ASM_SIMP_TAC[FINITE_DELETE; IN_DELETE] THEN
  ASM_MESON_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* A function that does not decrease and is bounded. Let f be a real         *)
(* function on the real line with f(x) <= f(y) for x <= y and f(x) <= C for  *)
(* all x. Then f has a limit at infinity, the least upper bound l of its     *)
(* values (SUP): every value is at most l; for every e > 0 some value f(Z)   *)
(* exceeds l - e, and then f(x) > l - e for all x >= Z; so f tends to l      *)
(* (REALLIM_AT_POSINFINITY).                                                 *)
(* ------------------------------------------------------------------------- *)

let CML_MONO_BOUNDED = prove
 (`!f:real->real C.
        (!x y. x <= y ==> f x <= f y) /\ (!x. f x <= C)
        ==> ?l. (!x. f x <= l) /\
                (!e. &0 < e ==> ?Z. !x. Z <= x ==> l - e < f x) /\
                (f ---> l) at_posinfinity`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPEC `IMAGE (f:real->real) (:real)` SUP) THEN
  REWRITE_TAC[IMAGE_EQ_EMPTY; UNIV_NOT_EMPTY; FORALL_IN_IMAGE; IN_UNIV] THEN
  ANTS_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
  ABBREV_TAC `l = sup(IMAGE (f:real->real) (:real))` THEN STRIP_TAC THEN
  EXISTS_TAC `l:real` THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC(TAUT `p /\ (p ==> q) ==> p /\ q`) THEN CONJ_TAC THENL
   [X_GEN_TAC `e:real` THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `l - e:real`) THEN
    ASM_REWRITE_TAC[REAL_ARITH `l <= l - e <=> ~(&0 < e)`] THEN
    REWRITE_TAC[NOT_FORALL_THM; REAL_NOT_LE] THEN
    MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `Z:real` THEN DISCH_TAC THEN
    X_GEN_TAC `x:real` THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPECL [`Z:real`; `x:real`]) THEN
    ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC;
    DISCH_TAC THEN REWRITE_TAC[REALLIM_AT_POSINFINITY; real_ge] THEN
    ASM_MESON_TAC[REAL_ARITH
     `x <= l /\ l - e < x ==> abs(x - l) < e`]]);;

(* ------------------------------------------------------------------------- *)
(* Double sums over nested finite sets. Let Q(t), for real t, be finite sets *)
(* of real numbers with Q(s) a subset of Q(t) for s <= t, and let w be a     *)
(* real function of two real numbers. For z <= t the sum of w(g,h) over the  *)
(* pairs g, h in Q(t) is the sum over the pairs of Q(t) that are not both in *)
(* Q(z), plus the sum over the pairs of Q(z). For the inner sum over h in    *)
(* Q(t) is split by the condition "g and h are in Q(z)" and its negation     *)
(* (SUM_RESTRICT_SET, SUM_ADD), and the pairs of Q(t) with both elements in  *)
(* Q(z) are the pairs of Q(z).                                               *)
(* ------------------------------------------------------------------------- *)

let CML_NESTED_SPLIT = prove
 (`!(Q:real->real->bool) (w:real->real->real) z t.
        (!t. FINITE(Q t)) /\ (!s t. s <= t ==> Q s SUBSET Q t) /\ z <= t
        ==> sum (Q t) (\g. sum (Q t) (\h. w g h)) =
            sum (Q t)
                (\g. sum {h | h IN Q t /\ ~(g IN Q z /\ h IN Q z)}
                         (\h. w g h)) +
            sum (Q z) (\g. sum (Q z) (\h. w g h))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `(Q:real->real->bool) z SUBSET Q t` ASSUME_TAC THENL
   [ASM_MESON_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `sum ((Q:real->real->bool) z)
        (\g. sum (Q z) (\h. (w:real->real->real) g h)) =
    sum (Q t)
        (\g. sum {h | h IN Q t /\ (g IN Q z /\ h IN Q z)} (\h. w g h))`
  SUBST1_TAC THENL
   [SUBGOAL_THEN
     `!g. sum {h | h IN (Q:real->real->bool) t /\ (g IN Q z /\ h IN Q z)}
              (\h. (w:real->real->real) g h) =
          if g IN Q z then sum (Q z) (\h. w g h) else &0`
    (fun th -> REWRITE_TAC[th]) THENL
     [X_GEN_TAC `g:real` THEN COND_CASES_TAC THEN ASM_REWRITE_TAC[] THENL
       [AP_THM_TAC THEN AP_TERM_TAC THEN ASM SET_TAC[];
        REWRITE_TAC[EMPTY_GSPEC; SUM_CLAUSES]];
      REWRITE_TAC[GSYM SUM_RESTRICT_SET] THEN
      AP_THM_TAC THEN AP_TERM_TAC THEN ASM SET_TAC[]];
    ALL_TAC] THEN
  ASM_SIMP_TAC[GSYM SUM_ADD] THEN MATCH_MP_TAC SUM_EQ THEN
  X_GEN_TAC `g:real` THEN DISCH_TAC THEN
  REWRITE_TAC[SUM_RESTRICT_SET] THEN ASM_SIMP_TAC[GSYM SUM_ADD] THEN
  MATCH_MP_TAC SUM_EQ THEN X_GEN_TAC `h:real` THEN DISCH_TAC THEN
  REWRITE_TAC[] THEN
  ASM_CASES_TAC
   `(g:real) IN (Q:real->real->bool) z /\ (h:real) IN Q z` THEN
  ASM_REWRITE_TAC[] THEN REAL_ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* So, if w has no negative value, the sum over the pairs of Q(t) does not   *)
(* decrease with t: for z <= t it is the sum over the pairs of Q(z) plus a   *)
(* sum of numbers that are not negative.                                     *)
(* ------------------------------------------------------------------------- *)

let CML_NESTED_MONO = prove
 (`!(Q:real->real->bool) (w:real->real->real) z t.
        (!t. FINITE(Q t)) /\ (!s t. s <= t ==> Q s SUBSET Q t) /\
        (!g h. &0 <= w g h) /\ z <= t
        ==> sum (Q z) (\g. sum (Q z) (\h. w g h))
            <= sum (Q t) (\g. sum (Q t) (\h. w g h))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`Q:real->real->bool`; `w:real->real->real`; `z:real`; `t:real`]
   CML_NESTED_SPLIT) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  MATCH_MP_TAC(REAL_ARITH `&0 <= a ==> b <= a + b`) THEN
  MATCH_MP_TAC SUM_POS_LE THEN REPEAT STRIP_TAC THEN REWRITE_TAC[] THEN
  MATCH_MP_TAC SUM_POS_LE THEN ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The tails. If moreover the sums D(t) over the pairs of Q(t) are bounded,  *)
(* then for every e > 0 there is a Z such that for all t >= Z the pairs of   *)
(* Q(t) that are not both in Q(Z) add up to at most e. For D does not        *)
(* decrease and is bounded, so that there is an l with D(t) <= l for all t   *)
(* and a Z with D(Z) > l - e (CML_MONO_BOUNDED), and for t >= Z the sum in   *)
(* question is D(t) - D(Z) (CML_NESTED_SPLIT).                               *)
(* ------------------------------------------------------------------------- *)

let CML_NESTED_TAIL = prove
 (`!(Q:real->real->bool) (w:real->real->real) C.
        (!t. FINITE(Q t)) /\ (!s t. s <= t ==> Q s SUBSET Q t) /\
        (!g h. &0 <= w g h) /\
        (!t. sum (Q t) (\g. sum (Q t) (\h. w g h)) <= C)
        ==> !e. &0 < e
                ==> ?Z. !t. Z <= t
                            ==> sum (Q t)
                                    (\g. sum {h | h IN Q t /\
                                                  ~(g IN Q Z /\ h IN Q Z)}
                                             (\h. w g h))
                                <= e`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`\t. sum ((Q:real->real->bool) t)
             (\g. sum (Q t) (\h. (w:real->real->real) g h))`;
    `C:real`] CML_MONO_BOUNDED) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC CML_NESTED_MONO THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `l:real` STRIP_ASSUME_TAC) THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `e:real`) THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `Z:real` THEN DISCH_TAC THEN
  X_GEN_TAC `t:real` THEN DISCH_TAC THEN
  MP_TAC(ISPECL
   [`Q:real->real->bool`; `w:real->real->real`; `Z:real`; `t:real`]
   CML_NESTED_SPLIT) THEN
  ASM_REWRITE_TAC[] THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `Z:real`) THEN REWRITE_TAC[REAL_LE_REFL] THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `t:real`) THEN REAL_ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* The terms of the double series over the pairs of the zeros. For real      *)
(* numbers g and h the number                                                *)
(* m(g) m(h) / (|1/2 + i g| |1/2 + i h| (1 + |g - h|)) is not negative; here *)
(* m(g) is written out, as the least k such that the k-th derivative of zeta *)
(* at 1/2 + i g is not 0.                                                    *)
(* ------------------------------------------------------------------------- *)

let CML_PAIR_WEIGHT_POS = prove
 (`!g h. &0 <= &(minimal k. ~(higher_complex_derivative k riemann_zeta
                               (Cx(&1 / &2) + ii * Cx g) = Cx(&0))) *
               &(minimal k. ~(higher_complex_derivative k riemann_zeta
                               (Cx(&1 / &2) + ii * Cx h) = Cx(&0))) /
               (norm(Cx(&1 / &2) + ii * Cx g) *
                norm(Cx(&1 / &2) + ii * Cx h) * (&1 + abs(g - h)))`,
  REPEAT GEN_TAC THEN MATCH_MP_TAC REAL_LE_MUL THEN REWRITE_TAC[REAL_POS] THEN
  MATCH_MP_TAC REAL_LE_DIV THEN REWRITE_TAC[REAL_POS] THEN
  REPEAT(MATCH_MP_TAC REAL_LE_MUL THEN CONJ_TAC) THEN
  REWRITE_TAC[NORM_POS_LE] THEN REAL_ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* The tails of the double series. The ordinates g with |g| <= t are         *)
(* finitely many (CM_ORDINATES_FINITE of Extras/zero_pair_sums.ml), their    *)
(* sets grow with t, and the sums over their pairs of                        *)
(* m(g) m(h) / (|rho| |rho'| (1 + |g - h|)) are bounded (CM_ZERO_PAIRS of    *)
(* that file). So for every e > 0 there is a Z such that for all T >= Z the  *)
(* pairs of ordinates g, h with |g|, |h| <= T that are not both at most Z in *)
(* absolute value add up to at most e (CML_NESTED_TAIL). No rate is claimed. *)
(* ------------------------------------------------------------------------- *)

let CML_PAIRS_TAIL = prove
 (`!e. &0 < e
       ==> ?Z. !T. Z <= T
                   ==> sum {g | abs g <= T /\
                                riemann_zeta(Cx(&1 / &2) + ii * Cx g) =
                                Cx(&0)}
                         (\g. sum {h | abs h <= T /\
                                       ~(abs g <= Z /\ abs h <= Z) /\
                                       riemann_zeta(Cx(&1 / &2) + ii * Cx h) =
                                       Cx(&0)}
                                (\h. &(minimal k.
                                         ~(higher_complex_derivative k
                                             riemann_zeta
                                             (Cx(&1 / &2) + ii * Cx g) =
                                           Cx(&0))) *
                                     &(minimal k.
                                         ~(higher_complex_derivative k
                                             riemann_zeta
                                             (Cx(&1 / &2) + ii * Cx h) =
                                           Cx(&0))) /
                                     (norm(Cx(&1 / &2) + ii * Cx g) *
                                      norm(Cx(&1 / &2) + ii * Cx h) *
                                      (&1 + abs(g - h)))))
                       <= e`,
  X_CHOOSE_TAC `C:real` CM_ZERO_PAIRS THEN
  MP_TAC(ISPECL
   [`\t. {g | abs g <= t /\
              riemann_zeta(Cx(&1 / &2) + ii * Cx g) = Cx(&0)}`;
    `\g h. &(minimal k. ~(higher_complex_derivative k riemann_zeta
                            (Cx(&1 / &2) + ii * Cx g) = Cx(&0))) *
           &(minimal k. ~(higher_complex_derivative k riemann_zeta
                            (Cx(&1 / &2) + ii * Cx h) = Cx(&0))) /
           (norm(Cx(&1 / &2) + ii * Cx g) *
            norm(Cx(&1 / &2) + ii * Cx h) * (&1 + abs(g - h)))`;
    `C:real`] CML_NESTED_TAIL) THEN
  ASM_REWRITE_TAC[CM_ORDINATES_FINITE; CML_PAIR_WEIGHT_POS] THEN
  ANTS_TAC THENL
   [REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN REPEAT GEN_TAC THEN DISCH_TAC THEN
    GEN_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  MATCH_MP_TAC MONO_FORALL THEN X_GEN_TAC `e:real` THEN
  MATCH_MP_TAC MONO_IMP THEN REWRITE_TAC[] THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `Z:real` THEN
  MATCH_MP_TAC MONO_FORALL THEN X_GEN_TAC `t:real` THEN
  MATCH_MP_TAC MONO_IMP THEN REWRITE_TAC[] THEN
  MATCH_MP_TAC(REAL_ARITH `a = b ==> a <= e ==> b <= e`) THEN
  MATCH_MP_TAC SUM_EQ THEN X_GEN_TAC `g:real` THEN
  REWRITE_TAC[IN_ELIM_THM] THEN STRIP_TAC THEN
  AP_THM_TAC THEN AP_TERM_TAC THEN
  REWRITE_TAC[EXTENSION; IN_ELIM_THM] THEN X_GEN_TAC `h:real` THEN
  ASM_REWRITE_TAC[] THEN
  ASM_CASES_TAC `riemann_zeta(Cx(&1 / &2) + ii * Cx h) = Cx(&0)` THEN
  ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The points of the critical line: |1/2 + i g| > 0 for every real number g, *)
(* as the real part is 1/2 (COMPLEX_NORM_GE_RE_IM).                          *)
(* ------------------------------------------------------------------------- *)

let CML_LINE_NORM = prove
 (`!g. &0 < norm(Cx(&1 / &2) + ii * Cx g)`,
  GEN_TAC THEN
  MP_TAC(SPEC `Cx(&1 / &2) + ii * Cx g` COMPLEX_NORM_GE_RE_IM) THEN
  REWRITE_TAC[RE_ADD; RE_CX; RE_MUL_II; IM_CX] THEN REAL_ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* There is a zero: an ordinate g > 0 at which the order of zeta is not 0.   *)
(* By ZETA_ZERO_ORDINATE_EXISTS of Extras/zero_ordinates.ml with n = 1 there *)
(* is a b such that the orders of zeta at the ordinates in (0,b] add up to   *)
(* at least 1; so they are not all 0.                                        *)
(* ------------------------------------------------------------------------- *)

let CML_ORDINATE_EXISTS = prove
 (`?g. &0 < g /\ riemann_zeta(Cx(&1 / &2) + ii * Cx g) = Cx(&0) /\
       ~((minimal k. ~(higher_complex_derivative k riemann_zeta
                         (Cx(&1 / &2) + ii * Cx g) = Cx(&0))) = 0)`,
  MP_TAC(SPEC `1` ZETA_ZERO_ORDINATE_EXISTS) THEN
  REWRITE_TAC[LE_REFL; EXISTS_UNIQUE_THM] THEN
  DISCH_THEN(X_CHOOSE_THEN `b:real` (MP_TAC o CONJUNCT1) o CONJUNCT1) THEN
  ONCE_REWRITE_TAC[GSYM CONTRAPOS_THM] THEN
  REWRITE_TAC[NOT_EXISTS_THM; TAUT `~(a /\ b /\ ~c) <=> a /\ b ==> c`;
              REAL_NOT_LE] THEN
  DISCH_TAC THEN MATCH_MP_TAC(REAL_ARITH `s = &0 ==> s < &1`) THEN
  MATCH_MP_TAC SUM_EQ_0 THEN ASM_SIMP_TAC[IN_ELIM_THM; REAL_OF_NUM_EQ]);;

(* ------------------------------------------------------------------------- *)
(* The diagonal of the double series. The sums d(T) of m(g)^2 / |rho|^2 over *)
(* the ordinates g with |g| <= T have a limit A at infinity, and A > 0. For  *)
(* d does not decrease, and d(T) is at most the sum over the pairs of these  *)
(* ordinates of m(g) m(h) / (|rho| |rho'| (1 + |g - h|)), which is bounded   *)
(* (CM_ZERO_PAIRS of Extras/zero_pair_sums.ml): the term of g in d(T) is the *)
(* term of the pair g, g, one of the terms of the inner sum for g            *)
(* (RH_PRIMES_ROUND_SINGLE_LE_SUM of RH/rh_primes_round_sampling.ml), and no *)
(* term is negative. So d has a limit A with d(T) <= A for all T             *)
(* (CML_MONO_BOUNDED). At an ordinate a > 0 of order m(a) other than 0       *)
(* (CML_ORDINATE_EXISTS), 0 < m(a)^2 / |1/2 + i a|^2 <= d(a) <= A.           *)
(* ------------------------------------------------------------------------- *)

let CML_DIAGONAL_LIMIT = prove
 (`?A. ((\T. sum {g | abs g <= T /\
                      riemann_zeta(Cx(&1 / &2) + ii * Cx g) = Cx(&0)}
                (\g. &(minimal k. ~(higher_complex_derivative k riemann_zeta
                                      (Cx(&1 / &2) + ii * Cx g) = Cx(&0)))
                     pow 2 /
                     norm(Cx(&1 / &2) + ii * Cx g) pow 2))
        ---> A) at_posinfinity /\
       &0 < A`,
  X_CHOOSE_TAC `C:real` CM_ZERO_PAIRS THEN
  X_CHOOSE_THEN `a:real` STRIP_ASSUME_TAC CML_ORDINATE_EXISTS THEN
  SUBGOAL_THEN
   `!g. &0 <= &(minimal k. ~(higher_complex_derivative k riemann_zeta
                               (Cx(&1 / &2) + ii * Cx g) = Cx(&0))) pow 2 /
              norm(Cx(&1 / &2) + ii * Cx g) pow 2`
  ASSUME_TAC THENL
   [GEN_TAC THEN MATCH_MP_TAC REAL_LE_DIV THEN REWRITE_TAC[REAL_LE_POW_2];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`\t. sum {g | abs g <= t /\
                  riemann_zeta(Cx(&1 / &2) + ii * Cx g) = Cx(&0)}
             (\g. &(minimal k. ~(higher_complex_derivative k riemann_zeta
                                   (Cx(&1 / &2) + ii * Cx g) = Cx(&0)))
                  pow 2 /
                  norm(Cx(&1 / &2) + ii * Cx g) pow 2)`;
    `C:real`] CML_MONO_BOUNDED) THEN
  REWRITE_TAC[] THEN ANTS_TAC THENL
   [CONJ_TAC THENL
     [REPEAT STRIP_TAC THEN MATCH_MP_TAC SUM_SUBSET_SIMPLE THEN
      ASM_REWRITE_TAC[CM_ORDINATES_FINITE; SUBSET; IN_ELIM_THM] THEN
      GEN_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC;
      ALL_TAC] THEN
    X_GEN_TAC `t:real` THEN
    FIRST_X_ASSUM(MATCH_MP_TAC o MATCH_MP
     (REAL_ARITH `d <= c ==> x <= d ==> x <= c`) o SPEC `t:real`) THEN
    MATCH_MP_TAC SUM_LE THEN REWRITE_TAC[CM_ORDINATES_FINITE] THEN
    X_GEN_TAC `g:real` THEN DISCH_TAC THEN REWRITE_TAC[] THEN
    MP_TAC(ISPECL
     [`{h | abs h <= t /\ riemann_zeta(Cx(&1 / &2) + ii * Cx h) = Cx(&0)}`;
      `\h. &(minimal k. ~(higher_complex_derivative k riemann_zeta
                            (Cx(&1 / &2) + ii * Cx g) = Cx(&0))) *
           &(minimal k. ~(higher_complex_derivative k riemann_zeta
                            (Cx(&1 / &2) + ii * Cx h) = Cx(&0))) /
           (norm(Cx(&1 / &2) + ii * Cx g) *
            norm(Cx(&1 / &2) + ii * Cx h) * (&1 + abs(g - h)))`;
      `g:real`] RH_PRIMES_ROUND_SINGLE_LE_SUM) THEN
    ASM_REWRITE_TAC[CM_ORDINATES_FINITE; CML_PAIR_WEIGHT_POS] THEN
    MATCH_MP_TAC(REAL_ARITH `x = y ==> y <= s ==> x <= s`) THEN
    REWRITE_TAC[REAL_SUB_REFL; REAL_ABS_NUM; REAL_ADD_RID; REAL_MUL_RID;
                REAL_POW_2; real_div; REAL_MUL_ASSOC];
    ALL_TAC] THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `A:real` THEN
  DISCH_THEN(CONJUNCTS_THEN2 (MP_TAC o SPEC `a:real`)
    (ASSUME_TAC o CONJUNCT2)) THEN
  ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC(REAL_ARITH
   `!x. &0 < x /\ x <= s ==> s <= l ==> &0 < l`) THEN
  EXISTS_TAC
   `&(minimal k. ~(higher_complex_derivative k riemann_zeta
                     (Cx(&1 / &2) + ii * Cx a) = Cx(&0))) pow 2 /
    norm(Cx(&1 / &2) + ii * Cx a) pow 2` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC REAL_LT_DIV THEN CONJ_TAC THEN MATCH_MP_TAC REAL_POW_LT THEN
    ASM_REWRITE_TAC[CML_LINE_NORM; REAL_OF_NUM_LT; LT_NZ];
    MP_TAC(ISPECL
     [`{g | abs g <= a /\ riemann_zeta(Cx(&1 / &2) + ii * Cx g) = Cx(&0)}`;
      `\g. &(minimal k. ~(higher_complex_derivative k riemann_zeta
                            (Cx(&1 / &2) + ii * Cx g) = Cx(&0))) pow 2 /
           norm(Cx(&1 / &2) + ii * Cx g) pow 2`;
      `a:real`] RH_PRIMES_ROUND_SINGLE_LE_SUM) THEN
    ASM_REWRITE_TAC[CM_ORDINATES_FINITE; IN_ELIM_THM] THEN
    DISCH_THEN MATCH_MP_TAC THEN ASM_REAL_ARITH_TAC]);;

(* ------------------------------------------------------------------------- *)
(* The distance to a third point. For real numbers g, h and t,               *)
(* 1 / (1 + |g - t|) <= (1 + |t - h|) / (1 + |h - g|), as                    *)
(* 1 + |h - g| <= (1 + |g - t|) (1 + |t - h|).                               *)
(* ------------------------------------------------------------------------- *)

let CML_SHIFT_DISTANCE = prove
 (`!g h t. inv(&1 + abs(g - t))
           <= (&1 + abs(t - h)) * inv(&1 + abs(h - g))`,
  REPEAT GEN_TAC THEN
  TRANS_TAC REAL_LE_TRANS
   `inv((&1 + abs(h - g)) / (&1 + abs(t - h)))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC REAL_LE_INV2 THEN
    SIMP_TAC[REAL_LT_DIV; REAL_LE_LDIV_EQ; REAL_ARITH `&0 < &1 + abs x`] THEN
    MP_TAC(SPECL [`abs(g - t)`; `abs(t - h)`] REAL_LE_MUL) THEN
    REWRITE_TAC[REAL_ABS_POS] THEN REAL_ARITH_TAC;
    REWRITE_TAC[REAL_INV_DIV; real_div; REAL_LE_REFL]]);;

(* ------------------------------------------------------------------------- *)
(* The rows. For every real number t the sums over the ordinates g with      *)
(* |g| <= T of m(g) / (|rho| (1 + |g - t|)) are bounded, by a number that    *)
(* depends on t only. Let a be an ordinate of order m(a) other than 0        *)
(* (CML_ORDINATE_EXISTS) and C a bound of CM_ZERO_PAIRS of                   *)
(* Extras/zero_pair_sums.ml. The sum does not decrease if T is replaced by   *)
(* v = max(T, |a|). Now a is one of the ordinates g with |g| <= v, so that   *)
(* the sum over these g of m(a) m(g) / (|1/2 + i a| |rho| (1 + |a - g|)),    *)
(* one of the inner sums of the double sum for v, is at most C               *)
(* (SUM_POS_BOUND). And each term of the statement is at most                *)
(* (1 + |t - a|) |1/2 + i a| / m(a) times the term of g in that sum          *)
(* (CML_SHIFT_DISTANCE). So the bound is                                     *)
(* (1 + |t - a|) (|1/2 + i a| / m(a)) C.                                     *)
(* ------------------------------------------------------------------------- *)

let CML_ROW_SUM = prove
 (`!t. ?B. !T. sum {g | abs g <= T /\
                        riemann_zeta(Cx(&1 / &2) + ii * Cx g) = Cx(&0)}
                   (\g. &(minimal k. ~(higher_complex_derivative k
                                         riemann_zeta
                                         (Cx(&1 / &2) + ii * Cx g) =
                                       Cx(&0))) /
                        (norm(Cx(&1 / &2) + ii * Cx g) *
                         (&1 + abs(g - t))))
               <= B`,
  X_GEN_TAC `t:real` THEN
  X_CHOOSE_TAC `C:real` CM_ZERO_PAIRS THEN
  X_CHOOSE_THEN `a:real` STRIP_ASSUME_TAC CML_ORDINATE_EXISTS THEN
  EXISTS_TAC
   `((&1 + abs(t - a)) * norm(Cx(&1 / &2) + ii * Cx a) /
     &(minimal k. ~(higher_complex_derivative k riemann_zeta
                      (Cx(&1 / &2) + ii * Cx a) = Cx(&0)))) * C` THEN
  X_GEN_TAC `u:real` THEN
  TRANS_TAC REAL_LE_TRANS
   `sum {g | abs g <= max u (abs a) /\
             riemann_zeta(Cx(&1 / &2) + ii * Cx g) = Cx(&0)}
        (\g. &(minimal k. ~(higher_complex_derivative k riemann_zeta
                              (Cx(&1 / &2) + ii * Cx g) = Cx(&0))) /
             (norm(Cx(&1 / &2) + ii * Cx g) * (&1 + abs(g - t))))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC SUM_SUBSET_SIMPLE THEN
    REWRITE_TAC[CM_ORDINATES_FINITE; SUBSET; IN_ELIM_THM; IN_DIFF] THEN
    CONJ_TAC THENL
     [GEN_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC;
      REPEAT STRIP_TAC THEN MATCH_MP_TAC REAL_LE_DIV THEN
      REWRITE_TAC[REAL_POS] THEN MATCH_MP_TAC REAL_LE_MUL THEN
      REWRITE_TAC[NORM_POS_LE] THEN REAL_ARITH_TAC];
    ALL_TAC] THEN
  ABBREV_TAC `v = max u (abs a)` THEN
  FIRST_X_ASSUM(MP_TAC o MATCH_MP (ONCE_REWRITE_RULE[IMP_CONJ_ALT]
    (REWRITE_RULE[CONJ_ASSOC] SUM_POS_BOUND)) o SPEC `v:real`) THEN
  SIMP_TAC[CM_ORDINATES_FINITE; SUM_POS_LE; CML_PAIR_WEIGHT_POS] THEN
  DISCH_THEN(MP_TAC o SPEC `a:real`) THEN
  ASM_REWRITE_TAC[IN_ELIM_THM] THEN
  ANTS_TAC THENL [EXPAND_TAC "v" THEN REAL_ARITH_TAC; ALL_TAC] THEN
  DISCH_THEN(MP_TAC o MATCH_MP (REWRITE_RULE[IMP_CONJ_ALT] REAL_LE_LMUL)) THEN
  DISCH_THEN(MP_TAC o SPEC
   `(&1 + abs(t - a)) * norm(Cx(&1 / &2) + ii * Cx a) /
    &(minimal k. ~(higher_complex_derivative k riemann_zeta
                     (Cx(&1 / &2) + ii * Cx a) = Cx(&0)))`) THEN
  ANTS_TAC THENL
   [MATCH_MP_TAC REAL_LE_MUL THEN CONJ_TAC THENL
     [REAL_ARITH_TAC;
      MATCH_MP_TAC REAL_LE_DIV THEN REWRITE_TAC[REAL_POS; NORM_POS_LE]];
    ALL_TAC] THEN
  MATCH_MP_TAC(REAL_ARITH `s <= r ==> r <= c ==> s <= c`) THEN
  REWRITE_TAC[GSYM SUM_LMUL] THEN MATCH_MP_TAC SUM_LE THEN
  REWRITE_TAC[CM_ORDINATES_FINITE] THEN X_GEN_TAC `g:real` THEN
  DISCH_THEN(K ALL_TAC) THEN REWRITE_TAC[] THEN
  TRANS_TAC REAL_LE_TRANS
   `&(minimal k. ~(higher_complex_derivative k riemann_zeta
                     (Cx(&1 / &2) + ii * Cx g) = Cx(&0))) *
    inv(norm(Cx(&1 / &2) + ii * Cx g)) *
    (&1 + abs(t - a)) * inv(&1 + abs(a - g))` THEN
  CONJ_TAC THENL
   [GEN_REWRITE_TAC LAND_CONV [real_div] THEN REWRITE_TAC[REAL_INV_MUL] THEN
    MATCH_MP_TAC REAL_LE_LMUL THEN REWRITE_TAC[REAL_POS] THEN
    MATCH_MP_TAC REAL_LE_LMUL THEN
    REWRITE_TAC[REAL_LE_INV_EQ; NORM_POS_LE; CML_SHIFT_DISTANCE];
    MATCH_MP_TAC REAL_EQ_IMP_LE THEN
    MATCH_MP_TAC(REAL_FIELD
     `~(ma = &0) /\ ~(na = &0)
      ==> mg * inv ng * y * inv z =
          (y * na / ma) * (ma * mg / (na * ng * z))`) THEN
    ASM_REWRITE_TAC[REAL_OF_NUM_EQ] THEN
    MATCH_MP_TAC REAL_LT_IMP_NZ THEN REWRITE_TAC[CML_LINE_NORM]]);;

(* ------------------------------------------------------------------------- *)
(* The sum over the zeros is real. For y > 0 the sum over the ordinates g    *)
(* with |g| <= T of (m(g) / rho) y^(i g) is a real number: it is equal to    *)
(* its complex conjugate. For the conjugate of the term of g is              *)
(* (m(g) / (1/2 - i g)) y^(-i g) (CNJ_CPOW, for y > 0), which is the term of *)
(* -g, as m(-g) = m(g) (XI_ORDINATES_SYMMETRIC of                            *)
(* Extras/xi_partial_fractions.ml), and a sum over these ordinates does not  *)
(* change if g is replaced by -g in the summand (XI_SUM_REFLECT of that      *)
(* file).                                                                    *)
(* ------------------------------------------------------------------------- *)

let CML_ZERO_SUM_REAL = prove
 (`!T y. &0 < y
         ==> real(vsum {g | abs g <= T /\
                            riemann_zeta(Cx(&1 / &2) + ii * Cx g) = Cx(&0)}
                    (\g. Cx(&(minimal k. ~(higher_complex_derivative k
                                             riemann_zeta
                                             (Cx(&1 / &2) + ii * Cx g) =
                                           Cx(&0)))) /
                         (Cx(&1 / &2) + ii * Cx g) *
                         Cx y cpow (ii * Cx g)))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[REAL_CNJ] THEN
  SIMP_TAC[CNJ_VSUM; CM_ORDINATES_FINITE] THEN
  GEN_REWRITE_TAC RAND_CONV [GSYM XI_SUM_REFLECT] THEN
  MATCH_MP_TAC VSUM_EQ THEN X_GEN_TAC `g:real` THEN DISCH_THEN(K ALL_TAC) THEN
  REWRITE_TAC[CNJ_MUL; CNJ_DIV; CNJ_CX; CNJ_ADD; CNJ_II;
              XI_ORDINATES_SYMMETRIC] THEN
  SUBGOAL_THEN `cnj(Cx y cpow (ii * Cx g)) = Cx y cpow (ii * Cx(--g))`
  SUBST1_TAC THENL
   [W(MP_TAC o PART_MATCH (lhand o rand) CNJ_CPOW o lhand o snd) THEN
    ASM_SIMP_TAC[RE_CX; REAL_LT_IMP_LE] THEN DISCH_THEN SUBST1_TAC THEN
    REWRITE_TAC[CNJ_MUL; CNJ_CX; CNJ_II; CX_NEG] THEN
    AP_TERM_TAC THEN CONV_TAC COMPLEX_RING;
    REWRITE_TAC[CX_NEG] THEN
    REWRITE_TAC[COMPLEX_RING `--ii * z = ii * --z`]]);;

prioritize_real();;
prioritize_num();;
