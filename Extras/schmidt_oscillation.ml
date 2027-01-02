(* ========================================================================= *)
(* Schmidt's theorem on the oscillation of psi(x) - x, in the case that the  *)
(* Riemann hypothesis holds: there is a c > 0 such that psi(x) - x is at     *)
(* least c sqrt x for arbitrarily large x and at most -c sqrt x for          *)
(* arbitrarily large x. It follows from the first moments of                 *)
(* (psi(x) - x) / (x sqrt x) against cos(t log x - a), the second statement. *)
(*                                                                           *)
(*   SCHMIDT_PSI_OSCILLATION                                                 *)
(*     |- ?c. &0 < c /\                                                      *)
(*            (!X. ?x. X <= x /\                                             *)
(*                     c * sqrt x <=                                         *)
(*                     sum {n | 1 <= n /\ &n <= x} mangoldt - x) /\          *)
(*            (!X. ?x. X <= x /\                                             *)
(*                     sum {n | 1 <= n /\ &n <= x} mangoldt - x <=           *)
(*                     --(c * sqrt x))                                       *)
(*   SCH_FOURIER_MEAN                                                        *)
(*     |- !t a. ((\X. real_integral (real_interval[&1,X])                    *)
(*                      (\x. (sum {n | 1 <= n /\ &n <= x} mangoldt - x) /    *)
(*                           (x * sqrt x) * cos(t * log x - a)) /            *)
(*                    log X)                                                 *)
(*               ---> --Re(Cx(&(minimal k.                                   *)
(*                                ~(higher_complex_derivative k riemann_zeta *)
(*                                    (Cx(&1 / &2) + ii * Cx t) =            *)
(*                                  Cx(&0)))) /                              *)
(*                         (Cx(&1 / &2) + ii * Cx t) * cexp(ii * Cx a)))     *)
(*              at_posinfinity                                               *)
(*                                                                           *)
(* In the usual notation. Let psi(x) be the sum of the von Mangoldt function *)
(* Lambda(n) over the n <= x. The real numbers g with zeta(1/2 + i g) = 0    *)
(* are called ordinates, as in Extras/zero_ordinates.ml; rho = 1/2 + i g is  *)
(* the zero, and m(t) is the order of zeta at 1/2 + i t, written out in the  *)
(* statements as the least k such that the k-th derivative of zeta at        *)
(* 1/2 + i t is not 0: at an ordinate it is the order of the zero, and it is *)
(* 0 for every other t. The first statement says that there is a c > 0 such  *)
(* that                                                                      *)
(*   psi(x) - x >= c sqrt x    for arbitrarily large x, and                  *)
(*   psi(x) - x <= -c sqrt x   for arbitrarily large x:                      *)
(* psi(x) - x is Omega_+(sqrt x) and Omega_-(sqrt x). The second says that   *)
(* for all real numbers t and a the numbers                                  *)
(*   (1 / log X) times the integral over [1,X] of                            *)
(*   (psi(x) - x) cos(t log x - a) / (x sqrt x)                              *)
(* tend to -Re(m(t) e^(i a) / (1/2 + i t)) as X grows. In the variable       *)
(* u = log x this is the mean value of (psi(x) - x) / sqrt x against         *)
(* cos(t u - a), a Fourier coefficient at the frequency t. The function has  *)
(* one at every t, and it is the coefficient that the explicit formula       *)
(*   (psi(x) - x) / sqrt x = -(the sum of (m(g) / rho) x^(i g)) + ...,       *)
(* the sum being over the ordinates g, shows for x^(i t): it is 0 if t is no *)
(* ordinate.                                                                 *)
(*                                                                           *)
(* The first statement is the theorem of E. Schmidt, "Ueber die Anzahl der   *)
(* Primzahlen unter gegebener Grenze", Mathematische Annalen 57 (1903),      *)
(* 195-204, in the case of his proof in which the Riemann hypothesis holds;  *)
(* see also H. L. Montgomery and R. C. Vaughan, Multiplicative number        *)
(* theory I, chapter 15. The classical proof rests on a theorem of Landau on *)
(* the Dirichlet integrals of functions that do not change their sign. That  *)
(* theorem is not needed here. If psi(x) - x < c sqrt x for all large x, the *)
(* function                                                                  *)
(*   (c sqrt x - (psi(x) - x)) (1 + cos(g log x - a)) / (x sqrt x)           *)
(* is not negative for large x; its integral over [1,X], divided by log X,   *)
(* tends to c + Re(m(g) e^(i a) / (1/2 + i g)) by the second statement at    *)
(* the frequencies 0 and g, and that number is negative for an ordinate      *)
(* g > 0, a suitable a and a small c. The other direction is the same with   *)
(* -(psi(x) - x). No numerical value of a zero is used. What is used of      *)
(* zeta, beside the theorems on its zeros that are named below, is that      *)
(* zeta(1/2) is not 0. The number c is only said to exist; the proof gives   *)
(* every c below m(g) g / (1/4 + g^2) for an ordinate g > 0, and at the      *)
(* first zero, whose ordinate is near 14.13, that number is about 0.07. Not  *)
(* proved here: the theorem of J. E. Littlewood (1914), which has the factor *)
(* log log log x beside sqrt x, and that pi(x) - li(x) changes its sign      *)
(* infinitely often.                                                         *)
(*                                                                           *)
(* The statements have no hypothesis. They are consequences of the Riemann   *)
(* hypothesis, a theorem of this repository (RH_MAIN_RIEMANN_HYPOTHESIS of   *)
(* RH/riemann_hypothesis.ml), which enters through the explicit formula with *)
(* one height for 2 <= x <= X (CML_EXPLICIT_UNIFORM of                       *)
(* Extras/cramer_mean_limit.ml, from EXPLICIT_FORMULA_CUT of                 *)
(* Extras/explicit_formula.ml), the bound of von Koch from 1 on              *)
(* (CML_PSI_FROM_ONE of that file, from VON_KOCH_PSI of                      *)
(* Extras/von_koch_contour.ml) and the sums over the zeros (CML_ROW_SUM,     *)
(* CML_ZERO_SUM_REAL and CML_ORDINATE_EXISTS of Extras/zero_log_mean.ml,     *)
(* CM_ORDINATES_FINITE of Extras/zero_pair_sums.ml). Schmidt's theorem has   *)
(* no hypothesis either: the other case of his proof, in which the Riemann   *)
(* hypothesis fails, is not needed here. In the statements:                  *)
(*                                                                           *)
(* - sum {n | 1 <= n /\ &n <= x} mangoldt is psi(x): mangoldt is the von     *)
(*   Mangoldt function of HOL Light (Examples/mangoldt.ml), & embeds the     *)
(*   natural numbers in the real numbers, and the set is finite. sqrt is the *)
(*   real square root and log the natural logarithm.                         *)
(* - !X. ?x. X <= x /\ ... says "for arbitrarily large x": beyond every real *)
(*   number X there is such an x.                                            *)
(* - real_integral s f is the integral of the real function f over the set   *)
(*   s, and (f ---> l) at_posinfinity says that f(X) tends to l as the real  *)
(*   number X grows (Multivariate/realanalysis.ml). The integrand of the     *)
(*   second statement is integrable over every interval [b,c] with b > 0     *)
(*   (SCH_INTEGRABLE).                                                       *)
(* - riemann_zeta is the zeta function of HOL Light (Multivariate/zeta.ml),  *)
(*   Cx embeds the real numbers in the complex numbers, ii is the imaginary  *)
(*   unit and cexp the complex exponential function; minimal k. P k is the   *)
(*   least natural number k with P k, and higher_complex_derivative k f z is *)
(*   the k-th derivative of f at z. So the limit of the second statement is  *)
(*   -Re(m(t) e^(i a) / (1/2 + i t)).                                        *)
(* - In the second statement t and a are arbitrary real numbers. For t = 0   *)
(*   the limit is -2 m(0) cos a. It is 0, because zeta(1/2) is not 0: zeta   *)
(*   has no zero on the real segment between 0 and 1                         *)
(*   (RH_RIEMANN_ZETA_REAL_NE_ZERO of RH/rh_zeta_riemann_real.ml, which      *)
(*   needs no hypothesis). The proof of the first statement uses this at     *)
(*   t = 0 and a = 0: the integral of (psi(x) - x) / (x sqrt x) over [1,X],  *)
(*   divided by log X, tends to 0.                                           *)
(*                                                                           *)
(* The proofs, in the order of the file. Let F(x) = psi(x) - x,              *)
(* c(g) = m(g) / (1/2 + i g) for a real number g, and                        *)
(* Q(x) = F(x) cos(t log x - a) / (x sqrt x), the integrand of the second    *)
(* statement.                                                                *)
(*                                                                           *)
(* The cosine and the integrand. Where zeta is not 0, the order written out  *)
(* is 0 (SCH_ORDER_ZERO), so that c(t) = 0 if t is no ordinate. For x > 0,   *)
(* cos(t log x - a) / x is the real part of e^(i a) x^(-1 - i t)             *)
(* (SCH_COS_CPOW). With h(x) = cos(t log x - a) / (x sqrt x), which is       *)
(* continuous for x > 0, Q(x) = psi(x) h(x) - x h(x), and psi and x do not   *)
(* decrease: so Q is integrable over [b,c] for b > 0 (SCH_INTEGRABLE).       *)
(*                                                                           *)
(* The first moment of a sum of powers. Let S be a finite set of real        *)
(* numbers, c a complex function with c(t) = 0 if t is not in S, and U(x)    *)
(* the sum over g in S of c(g) x^(i g); let U(x) be real for x > 0. Then for *)
(* 0 < W <= X the integral J of U(x) cos(t log x - a) / x over [W,X] exists, *)
(* and                                                                       *)
(*   |J - Re(c(t) e^(i a)) log(X / W)|                                       *)
(*     <= the sum over the g in S other than t of 2 |c(g)| / |g - t|         *)
(* (SCH_LOG_MEAN; no zeta function is in it). For the integrand is           *)
(* Re(e^(i a) x^(-1 - i t) U(x)), the sum over g of                          *)
(* Re(c(g) e^(i a) x^(-1 + i (g - t))). The term of g = t is                 *)
(* Re(c(t) e^(i a)) / x, with the integral Re(c(t) e^(i a)) log(X / W)       *)
(* (CML_LOG_DIAGONAL_INTEGRAL of Extras/zero_log_mean.ml), and the integral  *)
(* of the term of another g is at most 2 |c(g)| / |g - t| in absolute value  *)
(* (CML_LOG_PAIR_INTEGRAL of that file). This is the lemma for first moments *)
(* that goes with CML_LOG_MEAN_SQUARE of that file, which is for the mean    *)
(* square: there every pair of frequencies has a term, here only the one     *)
(* frequency t resonates.                                                    *)
(*                                                                           *)
(* The zeros. For X >= |t| let U(x) be the sum of c(g) x^(i g) over the      *)
(* ordinates g with |g| <= X. They are finitely many (CM_ORDINATES_FINITE of *)
(* Extras/zero_pair_sums.ml), and U(x) is real for x > 0 (CML_ZERO_SUM_REAL  *)
(* of Extras/zero_log_mean.ml). The ordinates other than t keep a distance   *)
(* e > 0 from t, as only finitely many lie within 1 of t (FINITE_SET_AVOID); *)
(* so 2 / |g - t| <= (2 + 2/e) / (1 + |g - t|) for them, and the sum of the  *)
(* lemma is at most (2 + 2/e) B, where B bounds the sums of                  *)
(* m(g) / (|1/2 + i g| (1 + |g - t|)) over the ordinates (CML_ROW_SUM of     *)
(* that file). So the integral J of U(x) cos(t log x - a) / x over [W,X]     *)
(* differs from Re(c(t) e^(i a)) log(X / W) by at most a number K that       *)
(* depends on t and a alone (SCH_RESONANCE).                                 *)
(*                                                                           *)
(* The ranges. For x >= 1, |F(x)| <= C sqrt x (1 + log x)^2                  *)
(* (CML_PSI_FROM_ONE of Extras/cramer_mean_limit.ml), so that                *)
(* |Q(x)| <= C (1 + log W)^2 / x on [1,W] and the integral of Q over [1,W]   *)
(* is at most C (1 + log W)^2 log W in absolute value (SCH_LOW_RANGE). For   *)
(* 2 <= x <= X, by the explicit formula with the height X,                   *)
(*   |F(x) / sqrt x + U(x)| <= C log^2 X / sqrt x                            *)
(* (CML_EXPLICIT_UNIFORM of that file), so that on [W,X], 2 <= W,            *)
(* Q(x) + U(x) cos(t log x - a) / x is at most (C log^2 X / sqrt W) / x in   *)
(* absolute value; its integral over [W,X] is at most C log^3 X / sqrt W,    *)
(* and with the zeros                                                        *)
(*   |the integral of Q over [W,X] + Re(c(t) e^(i a)) log(X / W)|            *)
(*     <= K + C log^3 X / sqrt W                                             *)
(* (SCH_MAIN_RANGE). Let X >= e^576 + |t| and W = log^6 X. Then 2 <= W <= X, *)
(* log W = 6 log log X, log(X / W) = log X - 6 log log X and log log X >= 1  *)
(* (CML_CUT of that file), and sqrt W = log^3 X. The two ranges together     *)
(* give                                                                      *)
(*   |the integral of Q over [1,X] + Re(c(t) e^(i a)) log X|                 *)
(*     <= K (log log X)^3                                                    *)
(* with another K (SCH_FOURIER_BOUND). A function that is at most            *)
(* B (log log X)^k in absolute value tends to 0 when it is divided by log X  *)
(* (SCH_LOG_NULL, from CML_LOG_LOG_LIMIT of that file). This is the second   *)
(* statement.                                                                *)
(*                                                                           *)
(* The theorem. For t other than 0 the integral of cos(t log x - a) / x over *)
(* [W,X], 0 < W <= X, is at most 2 / |t| in absolute value (SCH_COS_MEAN,    *)
(* from CML_LOG_PAIR_INTEGRAL). Let t be other than 0, and let s and c be    *)
(* real numbers with s F(x) <= c sqrt x for all x >= X0. Then                *)
(*   -(s Re(c(t) e^(i a))) <= c                                              *)
(* (SCH_ONE_SIDED). For the function                                         *)
(*   f(x) = c / x + c cos(t log x - a) / x                                   *)
(*          - s F(x) / (x sqrt x) - s Q(x)                                   *)
(* is (c sqrt x - s F(x)) (1 + cos(t log x - a)) / (x sqrt x), which is not  *)
(* negative for x >= |X0| + 2. Its integral over [1,X] is c log X, plus c    *)
(* times an integral that is bounded, minus s times the moments at the       *)
(* frequency 0 with the phase 0 and at the frequency t with the phase a; and *)
(* it is at least the integral j of f over [1, |X0| + 2]. Divided by log X   *)
(* this says that -c is at most a function of X that tends to                *)
(* s Re(c(t) e^(i a)): the moment at the frequency 0 has the limit           *)
(* -2 m(0) = 0, as zeta(1/2) is not 0, and the bounded integral and j        *)
(* disappear (REALLIM_LBOUND). Now let g > 0 be an ordinate with m(g) other  *)
(* than 0 (CML_ORDINATE_EXISTS of Extras/zero_log_mean.ml), and              *)
(* k = Re(i c(g)) = m(g) g / (1/4 + g^2) > 0. Take c = k / 2. If there were  *)
(* an X with F(x) < c sqrt x for all x >= X, then k <= c by SCH_ONE_SIDED    *)
(* with s = 1 and a = -pi/2, where e^(i a) = -i; and if there were an X with *)
(* F(x) > -c sqrt x for all x >= X, then k <= c by SCH_ONE_SIDED with s = -1 *)
(* and a = pi/2, where e^(i a) = i.                                          *)
(*                                                                           *)
(* Lemmas:                                                                   *)
(*   SCH_ORDER_ZERO           the order written out is 0 where zeta is not 0 *)
(*   SCH_COS_CPOW             cos(t log x - a) / x as the real part of       *)
(*                            e^(i a) x^(-1 - i t), for x > 0                *)
(*   SCH_INTEGRABLE           Q is integrable over [b,c] for b > 0           *)
(*   SCH_LOG_MEAN             the first moment of a real sum of c(g) x^(i g) *)
(*                            against cos(t log x - a) / x over [W,X]        *)
(*   SCH_RESONANCE            the same for the sum over the ordinates up to  *)
(*                            X, with a bound that depends on t and a alone  *)
(*   SCH_LOW_RANGE            the integral of Q over [1,W]                   *)
(*   SCH_MAIN_RANGE           the integral of Q over [W,X], for 2 <= W <= X  *)
(*                            and |t| <= X                                   *)
(*   SCH_FOURIER_BOUND        the integral of Q over [1,X] is                *)
(*                            -Re(c(t) e^(i a)) log X up to K (log log X)^3  *)
(*   SCH_LOG_NULL             f(X) / log X tends to 0 if                     *)
(*                            |f(X)| <= B (log log X)^k                      *)
(*   SCH_COS_MEAN             the integral of cos(t log x - a) / x over      *)
(*                            [W,X] is at most 2 / |t|, for t other than 0   *)
(*   SCH_ONE_SIDED            if s F(x) <= c sqrt x for all large x, then    *)
(*                            -(s Re(c(t) e^(i a))) <= c, for t other than 0 *)
(*                                                                           *)
(* Needs: Extras/cramer_mean_limit.ml (CML_EXPLICIT_UNIFORM,                 *)
(* CML_PSI_FROM_ONE, CML_CUT, CML_LOG_LOG_LIMIT), Extras/zero_log_mean.ml    *)
(* (CML_LOG_PAIR_INTEGRAL, CML_LOG_DIAGONAL_INTEGRAL, CML_ROW_SUM,           *)
(* CML_ZERO_SUM_REAL, CML_ORDINATE_EXISTS), Extras/cramer_mean_value.ml      *)
(* (CM_PSI_MONOTONE), Extras/zero_pair_sums.ml (CM_ORDINATES_FINITE) and     *)
(* RH/rh_zeta_riemann_real.ml (RH_RIEMANN_ZETA_REAL_NE_ZERO). Of HOL Light,  *)
(* all in that load: Multivariate/realanalysis.ml (the integral with         *)
(* HAS_REAL_INTEGRAL_SUM, HAS_REAL_INTEGRAL_EQ, REAL_INTEGRAL_COMBINE,       *)
(* REAL_INTEGRAL_ABS_BOUND_INTEGRAL, REAL_INTEGRAL_POS,                      *)
(* REAL_INTEGRABLE_CONTINUOUS and REAL_INTEGRABLE_INCREASING_PRODUCT; the    *)
(* limits with REALLIM_NULL_COMPARISON, REALLIM_TRANSFORM_EVENTUALLY and     *)
(* REALLIM_LBOUND), Multivariate/transcendentals.ml (cpow with CPOW_ADD,     *)
(* CPOW_N and CPOW_NEG; CX_LOG, RE_CEXP, NORM_CEXP_II, CEXP_EULER; LOG_POW,  *)
(* LOG_MONO_LE_IMP, LOG_POS, LOG_POS_LT; COS_BOUND, COS_BOUNDS, COS_PI2,     *)
(* SIN_PI2), Multivariate/topology.ml (FINITE_SET_AVOID,                     *)
(* EVENTUALLY_AT_POSINFINITY), Multivariate/complex_algebra.ml (RE_VSUM,     *)
(* VSUM_COMPLEX_RMUL, RE_MUL_CX, RE_MUL_II, IM_COMPLEX_INV_LT_0),            *)
(* Multivariate/canal.ml (higher_complex_derivative),                        *)
(* Multivariate/vectors.ml (DIST_LIFT, LIFT_EQ, VSUM_EQ) and the core        *)
(* (MINIMAL_UBOUND; SUM_DELETE_CASES, SUM_ABS_LE, SUM_LE, SUM_SUBSET_SIMPLE; *)
(* SQRT_UNIQUE, SQRT_MONO_LE, REAL_POW_MONO, REAL_POW_LE_1).                 *)
(* Priority: real.                                                           *)
(* ========================================================================= *)

type_invention_error := false;;
needs "Extras/cramer_mean_limit.ml";;
type_invention_error := false;;
needs "Extras/zero_log_mean.ml";;
type_invention_error := false;;
needs "Extras/cramer_mean_value.ml";;
type_invention_error := false;;
needs "Extras/zero_pair_sums.ml";;
type_invention_error := false;;
needs "RH/rh_zeta_riemann_real.ml";;
type_invention_error := false;;
needs "Multivariate/transcendentals.ml";;
type_invention_error := false;;
needs "Multivariate/realanalysis.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* Where zeta is not 0, the order written out is 0: the least k such that    *)
(* the k-th derivative of zeta at z is not 0 is at most 0 (MINIMAL_UBOUND),  *)
(* as the derivative of order 0 is zeta itself.                              *)
(* ------------------------------------------------------------------------- *)

let SCH_ORDER_ZERO = prove
 (`!z. ~(riemann_zeta z = Cx(&0))
       ==> (minimal k. ~(higher_complex_derivative k riemann_zeta z =
                         Cx(&0))) = 0`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC(ARITH_RULE `n <= 0 ==> n = 0`) THEN
  MATCH_MP_TAC MINIMAL_UBOUND THEN
  ASM_REWRITE_TAC[higher_complex_derivative]);;

(* ------------------------------------------------------------------------- *)
(* For x > 0, cos(t log x - a) / x is the real part of e^(i a) x^(-1 - i t). *)
(* For x^(-1 - i t) is exp((-1 - i t) log x) (cpow, CX_LOG), so that the     *)
(* product is the exponential of -log x + i (a - t log x), with the real     *)
(* part exp(-log x) cos(a - t log x) (RE_CEXP).                              *)
(* ------------------------------------------------------------------------- *)

let SCH_COS_CPOW = prove
 (`!t a x. &0 < x
           ==> cos(t * log x - a) / x =
               Re(cexp(ii * Cx a) *
                  Cx x cpow (--Cx(&1) + ii * Cx(--t)))`,
  REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[cpow; CX_INJ; REAL_LT_IMP_NZ; GSYM CX_LOG; GSYM CEXP_ADD;
               RE_CEXP] THEN
  REWRITE_TAC[RE_ADD; IM_ADD; RE_MUL_II; IM_MUL_II; RE_MUL_CX; IM_MUL_CX;
              RE_CX; IM_CX; RE_NEG; IM_NEG] THEN
  SUBGOAL_THEN
   `!u v. u = --log x /\ v = --(t * log x - a)
          ==> cos(t * log x - a) / x = exp u * cos v`
  MATCH_MP_TAC THENL
   [REPEAT STRIP_TAC THEN
    ASM_SIMP_TAC[REAL_EXP_NEG; COS_NEG; EXP_LOG] THEN
    REWRITE_TAC[real_div] THEN REAL_ARITH_TAC;
    REAL_ARITH_TAC]);;

(* ------------------------------------------------------------------------- *)
(* The integrand of the first moments is integrable over every interval      *)
(* [b,c] with b > 0. Let h(x) = cos(t log x - a) / (x sqrt x). It is         *)
(* differentiable at every x > 0, so continuous on [b,c] and integrable      *)
(* (REAL_INTEGRABLE_CONTINUOUS). The integrand is psi(x) h(x) - x h(x), and  *)
(* psi (CM_PSI_MONOTONE of Extras/cramer_mean_value.ml) and x do not         *)
(* decrease: both products are integrable                                    *)
(* (REAL_INTEGRABLE_INCREASING_PRODUCT).                                     *)
(* ------------------------------------------------------------------------- *)

let SCH_INTEGRABLE = prove
 (`!t a b c.
        &0 < b
        ==> (\x. (sum {n | 1 <= n /\ &n <= x} mangoldt - x) / (x * sqrt x) *
                 cos(t * log x - a))
            real_integrable_on real_interval[b,c]`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `(\x. cos(t * log x - a) / (x * sqrt x))
    real_integrable_on real_interval[b,c]`
  ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_INTEGRABLE_CONTINUOUS THEN
    REWRITE_TAC[REAL_CONTINUOUS_ON_EQ_CONTINUOUS_WITHIN; IN_REAL_INTERVAL] THEN
    X_GEN_TAC `x:real` THEN STRIP_TAC THEN
    MATCH_MP_TAC REAL_CONTINUOUS_ATREAL_WITHINREAL THEN
    MATCH_MP_TAC REAL_DIFFERENTIABLE_IMP_CONTINUOUS_ATREAL THEN
    SUBGOAL_THEN `&0 < x` ASSUME_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    REAL_DIFFERENTIABLE_TAC THEN
    ASM_SIMP_TAC[REAL_ENTIRE; REAL_LT_IMP_NZ; SQRT_POS_LT];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(\x. (sum {n | 1 <= n /\ &n <= x} mangoldt - x) / (x * sqrt x) *
         cos(t * log x - a)) =
    (\x. sum {n | 1 <= n /\ &n <= x} mangoldt *
         cos(t * log x - a) / (x * sqrt x) -
         x * cos(t * log x - a) / (x * sqrt x))`
  SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM; real_div] THEN REAL_ARITH_TAC; ALL_TAC] THEN
  MATCH_MP_TAC REAL_INTEGRABLE_SUB THEN CONJ_TAC THEN
  MATCH_MP_TAC REAL_INTEGRABLE_INCREASING_PRODUCT THEN
  ASM_SIMP_TAC[CM_PSI_MONOTONE]);;

(* ------------------------------------------------------------------------- *)
(* The first moment of a sum of powers x^(i g) against cos(t log x - a) / x, *)
(* with its resonance exact. Let S be a finite set of real numbers and c a   *)
(* complex function with c(t) = 0 if t is not in S; let U(x) = the sum over  *)
(* g in S of c(g) x^(i g) be real for x > 0, and 0 < W <= X. For             *)
(* W <= x <= X,                                                              *)
(*   U(x) cos(t log x - a) / x = Re(U(x) e^(i a) x^(-1 - i t))               *)
(*     = the sum over g in S of Re(c(g) e^(i a) x^(-1 + i (g - t))),         *)
(* by SCH_COS_CPOW, as Re(U w) = U Re w for a real U. The term of g has an   *)
(* integral j(g) over [W,X]: for g = t the term is Re(c(t) e^(i a)) / x and  *)
(* j(t) = Re(c(t) e^(i a)) log(X / W) (CML_LOG_DIAGONAL_INTEGRAL of          *)
(* Extras/zero_log_mean.ml); for another g, |j(g)| <= 2 |c(g)| / |g - t|     *)
(* (CML_LOG_PAIR_INTEGRAL of that file). So the integral is J = the sum of   *)
(* the j(g) (HAS_REAL_INTEGRAL_SUM), and J - j(t) is the sum over the g in S *)
(* other than t (SUM_DELETE_CASES; if t is not in S, then c(t) = 0 and       *)
(* j(t) = 0).                                                                *)
(* ------------------------------------------------------------------------- *)

let SCH_LOG_MEAN = prove
 (`!S c t a W X.
        FINITE S /\ &0 < W /\ W <= X /\
        (!x. &0 < x ==> real(vsum S (\g. c g * Cx x cpow (ii * Cx g)))) /\
        (~(t IN S) ==> c t = Cx(&0))
        ==> ?J. ((\x. Re(vsum S (\g. c g * Cx x cpow (ii * Cx g))) *
                      cos(t * log x - a) / x)
                 has_real_integral J) (real_interval[W,X]) /\
                abs(J - Re(c t * cexp(ii * Cx a)) * log(X / W))
                <= sum (S DELETE t) (\g. &2 * norm(c g) / abs(g - t))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ABBREV_TAC
   `j = \g. real_integral (real_interval[W,X])
              (\x. Re((c g * cexp(ii * Cx a)) *
                      Cx x cpow (--Cx(&1) + ii * Cx(g - t))))` THEN
  SUBGOAL_THEN
   `((\x. Re((c t * cexp(ii * Cx a)) *
            Cx x cpow (--Cx(&1) + ii * Cx(t - t))))
     has_real_integral Re(c t * cexp(ii * Cx a)) * log(X / W))
    (real_interval[W,X])`
  ASSUME_TAC THENL
   [MATCH_MP_TAC HAS_REAL_INTEGRAL_EQ THEN
    EXISTS_TAC `\x. Re(c(t:real) * cexp(ii * Cx a)) / x` THEN
    ASM_SIMP_TAC[CML_LOG_DIAGONAL_INTEGRAL] THEN
    X_GEN_TAC `x:real` THEN REWRITE_TAC[IN_REAL_INTERVAL] THEN STRIP_TAC THEN
    SUBGOAL_THEN `~(x = &0)` ASSUME_TAC THENL
     [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    ASM_REWRITE_TAC[REAL_SUB_REFL; COMPLEX_MUL_RZERO; COMPLEX_ADD_RID;
                    CPOW_NEG; CPOW_N; CX_INJ; COMPLEX_POW_1;
                    GSYM complex_div; RE_DIV_CX];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!g. ((\x. Re((c g * cexp(ii * Cx a)) *
               Cx x cpow (--Cx(&1) + ii * Cx(g - t))))
         has_real_integral j g) (real_interval[W,X])`
  ASSUME_TAC THENL
   [X_GEN_TAC `g:real` THEN EXPAND_TAC "j" THEN
    REWRITE_TAC[GSYM HAS_REAL_INTEGRAL_INTEGRAL] THEN
    ASM_CASES_TAC `g:real = t` THENL
     [FIRST_X_ASSUM SUBST_ALL_TAC THEN ASM_MESON_TAC[real_integrable_on];
      ASM_SIMP_TAC[CML_LOG_PAIR_INTEGRAL; REAL_SUB_0]];
    ALL_TAC] THEN
  EXISTS_TAC `sum S (j:real->real)` THEN CONJ_TAC THENL
   [MATCH_MP_TAC HAS_REAL_INTEGRAL_EQ THEN
    EXISTS_TAC
     `\x. sum S (\g. Re((c g * cexp(ii * Cx a)) *
                        Cx x cpow (--Cx(&1) + ii * Cx(g - t))))` THEN
    CONJ_TAC THENL
     [ALL_TAC;
      MATCH_MP_TAC HAS_REAL_INTEGRAL_SUM THEN ASM_REWRITE_TAC[]] THEN
    X_GEN_TAC `x:real` THEN REWRITE_TAC[IN_REAL_INTERVAL] THEN STRIP_TAC THEN
    SUBGOAL_THEN `&0 < x` ASSUME_TAC THENL
     [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    ASM_SIMP_TAC[SCH_COS_CPOW; GSYM RE_VSUM] THEN
    SUBGOAL_THEN
     `vsum S (\g. (c g * cexp(ii * Cx a)) *
                  Cx x cpow (--Cx(&1) + ii * Cx(g - t))) =
      vsum S (\g. c g * Cx x cpow (ii * Cx g)) *
      cexp(ii * Cx a) * Cx x cpow (--Cx(&1) + ii * Cx(--t))`
    SUBST1_TAC THENL
     [ASM_SIMP_TAC[GSYM VSUM_COMPLEX_RMUL] THEN MATCH_MP_TAC VSUM_EQ THEN
      X_GEN_TAC `g:real` THEN DISCH_TAC THEN REWRITE_TAC[] THEN
      REWRITE_TAC[CX_SUB; CX_NEG; CPOW_ADD;
                  COMPLEX_RING `ii * (g - t) = ii * g + ii * --t`] THEN
      CONV_TAC COMPLEX_RING;
      ALL_TAC] THEN
    SUBGOAL_THEN `Im(vsum S (\g. c g * Cx x cpow (ii * Cx g))) = &0`
    ASSUME_TAC THENL [ASM_SIMP_TAC[GSYM real]; ALL_TAC] THEN
    GEN_REWRITE_TAC (LAND_CONV o RAND_CONV) [complex_mul] THEN
    ASM_REWRITE_TAC[RE; REAL_MUL_LZERO; REAL_SUB_RZERO];
    ALL_TAC] THEN
  SUBGOAL_THEN `j(t:real) = Re(c t * cexp(ii * Cx a)) * log(X / W)`
  ASSUME_TAC THENL [ASM_MESON_TAC[HAS_REAL_INTEGRAL_UNIQUE]; ALL_TAC] THEN
  SUBGOAL_THEN
   `sum S j - Re(c(t:real) * cexp(ii * Cx a)) * log(X / W) =
    sum (S DELETE t) j`
  SUBST1_TAC THENL
   [ASM_SIMP_TAC[SUM_DELETE_CASES] THEN COND_CASES_TAC THEN
    ASM_SIMP_TAC[COMPLEX_MUL_LZERO; RE_CX; REAL_MUL_LZERO; REAL_SUB_RZERO];
    ALL_TAC] THEN
  MATCH_MP_TAC SUM_ABS_LE THEN ASM_SIMP_TAC[FINITE_DELETE; IN_DELETE] THEN
  X_GEN_TAC `g:real` THEN STRIP_TAC THEN EXPAND_TAC "j" THEN
  MP_TAC(SPECL [`c(g:real) * cexp(ii * Cx a)`; `g - t`; `W:real`; `X:real`]
    CML_LOG_PAIR_INTEGRAL) THEN
  ASM_REWRITE_TAC[REAL_SUB_0; COMPLEX_NORM_MUL; NORM_CEXP_II;
                  REAL_MUL_RID] THEN
  SIMP_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The lemma for the zeros: S is the set of the ordinates g with |g| <= X,   *)
(* which is finite (CM_ORDINATES_FINITE of Extras/zero_pair_sums.ml), and    *)
(* c(g) = m(g) / (1/2 + i g), for which the sum is real (CML_ZERO_SUM_REAL   *)
(* of Extras/zero_log_mean.ml); c(t) = 0 if t is no ordinate                 *)
(* (SCH_ORDER_ZERO), and |t| <= X. The ordinates g with |g| <= |t| + 1 other *)
(* than t keep a distance d > 0 from t (FINITE_SET_AVOID), and every other   *)
(* ordinate is farther than 1 from t: with e = min(d, 1), |g - t| >= e for   *)
(* every ordinate g other than t. Then                                       *)
(* 1 / |g - t| <= (1 + 1/e) / (1 + |g - t|), so that                         *)
(*   2 |c(g)| / |g - t| <= (2 + 2/e) r(g),                                   *)
(*   r(g) = m(g) / (|1/2 + i g| (1 + |g - t|)),                              *)
(* and the sums of r(g) over the ordinates g with |g| <= X are at most a     *)
(* number B (CML_ROW_SUM of that file). So K = (2 + 2/e) B serves.           *)
(* ------------------------------------------------------------------------- *)

let SCH_RESONANCE = prove
 (`!t a. ?K. !X W.
        &0 < W /\ W <= X /\ abs t <= X
        ==> ?J. ((\x. Re(vsum {g | abs g <= X /\
                                   riemann_zeta(Cx(&1 / &2) + ii * Cx g) =
                                   Cx(&0)}
                          (\g. Cx(&(minimal k.
                                      ~(higher_complex_derivative k
                                          riemann_zeta
                                          (Cx(&1 / &2) + ii * Cx g) =
                                        Cx(&0)))) /
                               (Cx(&1 / &2) + ii * Cx g) *
                               Cx x cpow (ii * Cx g))) *
                      cos(t * log x - a) / x)
                 has_real_integral J) (real_interval[W,X]) /\
                abs(J -
                    Re(Cx(&(minimal k.
                              ~(higher_complex_derivative k riemann_zeta
                                  (Cx(&1 / &2) + ii * Cx t) = Cx(&0)))) /
                       (Cx(&1 / &2) + ii * Cx t) * cexp(ii * Cx a)) *
                    log(X / W))
                <= K`,
  REPEAT GEN_TAC THEN
  X_CHOOSE_THEN `B:real` (LABEL_TAC "row") (SPEC `t:real` CML_ROW_SUM) THEN
  ASSUME_TAC CML_ZERO_SUM_REAL THEN
  ASSUME_TAC(SPEC `Cx(&1 / &2) + ii * Cx t` SCH_ORDER_ZERO) THEN
  ABBREV_TAC
   `m (g:real) = minimal k. ~(higher_complex_derivative k riemann_zeta
                               (Cx(&1 / &2) + ii * Cx g) = Cx(&0))` THEN
  ABBREV_TAC
   `r = \g:real. &(m g) / (norm(Cx(&1 / &2) + ii * Cx g) *
                            (&1 + abs(g - t)))` THEN
  MP_TAC(ISPECL
   [`lift t`;
    `IMAGE lift {g | abs g <= abs t + &1 /\
                     riemann_zeta(Cx(&1 / &2) + ii * Cx g) = Cx(&0)}`]
   FINITE_SET_AVOID) THEN
  SIMP_TAC[FINITE_IMAGE; CM_ORDINATES_FINITE] THEN
  DISCH_THEN(X_CHOOSE_THEN `d:real` STRIP_ASSUME_TAC o REWRITE_RULE
   [IMP_CONJ; FORALL_IN_IMAGE; DIST_LIFT; LIFT_EQ; IN_ELIM_THM]) THEN
  ABBREV_TAC `e = min d (&1)` THEN
  SUBGOAL_THEN
   `&0 < e /\
    !g. riemann_zeta(Cx(&1 / &2) + ii * Cx g) = Cx(&0) /\ ~(g = t)
        ==> e <= abs(g - t)`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    X_GEN_TAC `g:real` THEN STRIP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `g:real`) THEN ASM_REWRITE_TAC[] THEN
    ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 <= &2 + &2 / e /\ !g:real. &0 <= r g`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[REAL_LE_ADD; REAL_LE_DIV; REAL_POS; REAL_LT_IMP_LE] THEN
    GEN_TAC THEN EXPAND_TAC "r" THEN REWRITE_TAC[] THEN
    MATCH_MP_TAC REAL_LE_DIV THEN
    REWRITE_TAC[REAL_POS] THEN MATCH_MP_TAC REAL_LE_MUL THEN
    REWRITE_TAC[NORM_POS_LE] THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  EXISTS_TAC `(&2 + &2 / e) * B` THEN
  MAP_EVERY X_GEN_TAC [`X:real`; `W:real`] THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`{g | abs g <= X /\ riemann_zeta(Cx(&1 / &2) + ii * Cx g) = Cx(&0)}`;
    `\g. Cx(&(m(g:real))) / (Cx(&1 / &2) + ii * Cx g)`;
    `t:real`; `a:real`; `W:real`; `X:real`] SCH_LOG_MEAN) THEN
  ASM_SIMP_TAC[CM_ORDINATES_FINITE] THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[IN_ELIM_THM; complex_div; COMPLEX_MUL_LZERO]; ALL_TAC] THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `J:real` THEN
  MATCH_MP_TAC MONO_AND THEN REWRITE_TAC[] THEN
  MATCH_MP_TAC(REAL_ARITH `s <= k ==> x <= s ==> x <= k`) THEN
  TRANS_TAC REAL_LE_TRANS
   `(&2 + &2 / e) *
    sum {g | abs g <= X /\ riemann_zeta(Cx(&1 / &2) + ii * Cx g) = Cx(&0)}
        r` THEN
  CONJ_TAC THENL
   [ALL_TAC; MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REWRITE_TAC[]] THEN
  REWRITE_TAC[GSYM SUM_LMUL] THEN
  TRANS_TAC REAL_LE_TRANS
   `sum ({g | abs g <= X /\
              riemann_zeta(Cx(&1 / &2) + ii * Cx g) = Cx(&0)} DELETE t)
        (\g. (&2 + &2 / e) * r g)` THEN
  CONJ_TAC THENL
   [ALL_TAC;
    MATCH_MP_TAC SUM_SUBSET_SIMPLE THEN
    ASM_SIMP_TAC[CM_ORDINATES_FINITE; DELETE_SUBSET; REAL_LE_MUL]] THEN
  MATCH_MP_TAC SUM_LE THEN
  SIMP_TAC[FINITE_DELETE; CM_ORDINATES_FINITE; IN_DELETE; IN_ELIM_THM] THEN
  X_GEN_TAC `g:real` THEN STRIP_TAC THEN
  SUBGOAL_THEN `e <= abs(g - t)` ASSUME_TAC THENL
   [ASM_SIMP_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `inv(abs(g - t)) <= (&1 + inv e) * inv(&1 + abs(g - t))`
  MP_TAC THENL
   [SUBGOAL_THEN
     `inv(abs(g - t)) = (&1 + inv(abs(g - t))) * inv(&1 + abs(g - t))`
    SUBST1_TAC THENL
     [UNDISCH_TAC `e <= abs(g - t)` THEN UNDISCH_TAC `&0 < e` THEN
      CONV_TAC REAL_FIELD;
      ALL_TAC] THEN
    MATCH_MP_TAC REAL_LE_RMUL THEN CONJ_TAC THENL
     [REWRITE_TAC[REAL_LE_LADD] THEN MATCH_MP_TAC REAL_LE_INV2 THEN
      ASM_REWRITE_TAC[];
      REWRITE_TAC[REAL_LE_INV_EQ] THEN REAL_ARITH_TAC];
    ALL_TAC] THEN
  DISCH_THEN(MP_TAC o SPEC
    `&2 * &(m(g:real)) / norm(Cx(&1 / &2) + ii * Cx g)` o
    MATCH_MP(REWRITE_RULE[IMP_CONJ_ALT] REAL_LE_LMUL)) THEN
  ANTS_TAC THENL
   [MATCH_MP_TAC REAL_LE_MUL THEN REWRITE_TAC[REAL_POS] THEN
    MATCH_MP_TAC REAL_LE_DIV THEN REWRITE_TAC[REAL_POS; NORM_POS_LE];
    ALL_TAC] THEN
  EXPAND_TAC "r" THEN
  REWRITE_TAC[COMPLEX_NORM_DIV; COMPLEX_NORM_CX; REAL_ABS_NUM; real_div;
              REAL_INV_MUL] THEN
  REAL_ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* The range [1,W]. Let C be a constant of CML_PSI_FROM_ONE of               *)
(* Extras/cramer_mean_limit.ml: |psi(x) - x| <= C sqrt x (1 + log x)^2 for   *)
(* x >= 1. For 1 <= x <= W the integrand is at most (|C| (1 + log W)^2) / x  *)
(* in absolute value, as |cos| <= 1 and the logarithm does not decrease; and *)
(* the integral of b / x over [1,W] is b log W (CML_LOG_DIAGONAL_INTEGRAL of *)
(* Extras/zero_log_mean.ml). The constant is K = |C|.                        *)
(* ------------------------------------------------------------------------- *)

let SCH_LOW_RANGE = prove
 (`!t a. ?K. &0 <= K /\
             !W. &1 <= W
                 ==> abs(real_integral (real_interval[&1,W])
                           (\x. (sum {n | 1 <= n /\ &n <= x} mangoldt - x) /
                                (x * sqrt x) * cos(t * log x - a)))
                     <= K * (&1 + log W) pow 2 * log W`,
  REPEAT GEN_TAC THEN X_CHOOSE_TAC `C:real` CML_PSI_FROM_ONE THEN
  EXISTS_TAC `abs C` THEN REWRITE_TAC[REAL_ABS_POS] THEN
  X_GEN_TAC `W:real` THEN DISCH_TAC THEN
  MP_TAC(SPECL [`abs C * (&1 + log W) pow 2`; `&1`; `W:real`]
    CML_LOG_DIAGONAL_INTEGRAL) THEN
  ASM_REWRITE_TAC[REAL_LT_01; REAL_DIV_1] THEN DISCH_TAC THEN
  MATCH_MP_TAC(REAL_ARITH `x <= (c * l2) * l ==> x <= c * l2 * l`) THEN
  FIRST_ASSUM(SUBST1_TAC o SYM o MATCH_MP REAL_INTEGRAL_UNIQUE) THEN
  MATCH_MP_TAC REAL_INTEGRAL_ABS_BOUND_INTEGRAL THEN
  SIMP_TAC[SCH_INTEGRABLE; REAL_LT_01] THEN
  CONJ_TAC THENL [ASM_MESON_TAC[real_integrable_on]; ALL_TAC] THEN
  X_GEN_TAC `x:real` THEN REWRITE_TAC[IN_REAL_INTERVAL] THEN STRIP_TAC THEN
  SUBGOAL_THEN `&0 < x /\ &0 < sqrt x` STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[SQRT_POS_LT; REAL_ARITH `&1 <= x ==> &0 < x`];
    ALL_TAC] THEN
  REWRITE_TAC[REAL_ABS_MUL; REAL_ABS_DIV] THEN
  TRANS_TAC REAL_LE_TRANS
   `abs(sum {n | 1 <= n /\ &n <= x} mangoldt - x) / (abs x * abs(sqrt x)) *
    &1` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC REAL_LE_LMUL THEN REWRITE_TAC[COS_BOUND] THEN
    SIMP_TAC[REAL_LE_DIV; REAL_LE_MUL; REAL_ABS_POS];
    ALL_TAC] THEN
  ASM_SIMP_TAC[REAL_ARITH `&0 < y ==> abs y = y`; REAL_LT_MUL;
               REAL_LE_LDIV_EQ; REAL_MUL_RID] THEN
  SUBGOAL_THEN
   `(abs C * (&1 + log W) pow 2) / x * x * sqrt x =
    abs C * sqrt x * (&1 + log W) pow 2`
  SUBST1_TAC THENL
   [UNDISCH_TAC `&0 < x` THEN CONV_TAC REAL_FIELD; ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `x:real`) THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC(REAL_ARITH `b <= c ==> a <= b ==> a <= c`) THEN
  TRANS_TAC REAL_LE_TRANS `abs C * sqrt x * (&1 + log x) pow 2` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC REAL_LE_RMUL THEN REWRITE_TAC[REAL_ABS_LE] THEN
    MATCH_MP_TAC REAL_LE_MUL THEN
    ASM_SIMP_TAC[REAL_LT_IMP_LE; REAL_LE_POW_2];
    MATCH_MP_TAC REAL_LE_LMUL THEN REWRITE_TAC[REAL_ABS_POS] THEN
    MATCH_MP_TAC REAL_LE_LMUL THEN ASM_SIMP_TAC[REAL_LT_IMP_LE] THEN
    MATCH_MP_TAC REAL_POW_LE2 THEN
    MP_TAC(SPEC `x:real` LOG_POS) THEN
    MP_TAC(SPECL [`x:real`; `W:real`] LOG_MONO_LE_IMP) THEN
    ASM_REAL_ARITH_TAC]);;

(* ------------------------------------------------------------------------- *)
(* The range [W,X], for 2 <= W <= X and |t| <= X. Let U(x) be the sum of     *)
(* (m(g) / (1/2 + i g)) x^(i g) over the ordinates g with |g| <= X,          *)
(* p(x) = psi(x) - x and v(x) = Re U(x). By SCH_RESONANCE the integral of    *)
(* v(x) cos(t log x - a) / x over [W,X] differs from the resonance           *)
(* Re(c(t) e^(i a)) log(X / W) by at most K. By the explicit formula         *)
(* (CML_EXPLICIT_UNIFORM of Extras/cramer_mean_limit.ml, with a constant C), *)
(* |p(x) / sqrt x + v(x)| <= C log^2 X / sqrt x for 2 <= x <= X. So for      *)
(* W <= x <= X the sum of the integrand and v(x) cos(t log x - a) / x, which *)
(* is (p(x) / sqrt x + v(x)) cos(t log x - a) / x, is at most                *)
(* (|C| log^2 X / sqrt W) / x in absolute value, and its integral over [W,X] *)
(* is at most (|C| log^2 X / sqrt W) log(X / W) <= |C| log^3 X / sqrt W, as  *)
(* W >= 1. The integral of the integrand is the integral of that sum minus   *)
(* the integral of v(x) cos(t log x - a) / x (REAL_INTEGRAL_ADD).            *)
(* ------------------------------------------------------------------------- *)

let SCH_MAIN_RANGE = prove
 (`!t a. ?K C. &0 <= K /\ &0 <= C /\
          !X W. &2 <= W /\ W <= X /\ abs t <= X
                ==> abs(real_integral (real_interval[W,X])
                          (\x. (sum {n | 1 <= n /\ &n <= x} mangoldt - x) /
                               (x * sqrt x) * cos(t * log x - a)) +
                        Re(Cx(&(minimal k.
                                  ~(higher_complex_derivative k riemann_zeta
                                      (Cx(&1 / &2) + ii * Cx t) = Cx(&0)))) /
                           (Cx(&1 / &2) + ii * Cx t) * cexp(ii * Cx a)) *
                        log(X / W))
                    <= K + C * log X pow 3 / sqrt W`,
  REPEAT GEN_TAC THEN
  X_CHOOSE_THEN `K:real` (LABEL_TAC "res")
   (SPECL [`t:real`; `a:real`] SCH_RESONANCE) THEN
  X_CHOOSE_THEN `C:real` (LABEL_TAC "exp") CML_EXPLICIT_UNIFORM THEN
  MAP_EVERY EXISTS_TAC [`abs K`; `abs C`] THEN REWRITE_TAC[REAL_ABS_POS] THEN
  MAP_EVERY X_GEN_TAC [`X:real`; `W:real`] THEN STRIP_TAC THEN
  USE_THEN "res" (MP_TAC o SPECL [`X:real`; `W:real`]) THEN
  ANTS_TAC THENL
   [ASM_REAL_ARITH_TAC;
    DISCH_THEN(X_CHOOSE_THEN `J:real` STRIP_ASSUME_TAC)] THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP HAS_REAL_INTEGRAL_INTEGRABLE) THEN
  FIRST_X_ASSUM(SUBST_ALL_TAC o SYM o MATCH_MP REAL_INTEGRAL_UNIQUE) THEN
  USE_THEN "exp" (ASSUME_TAC o SPEC `X:real`) THEN
  MP_TAC(SPECL [`t:real`; `a:real`; `W:real`; `X:real`] SCH_INTEGRABLE) THEN
  ANTS_TAC THENL [ASM_REAL_ARITH_TAC; DISCH_TAC] THEN
  ABBREV_TAC
   `v (x:real) =
    Re(vsum {g | abs g <= X /\
                 riemann_zeta(Cx(&1 / &2) + ii * Cx g) = Cx(&0)}
         (\g. Cx(&(minimal k.
                     ~(higher_complex_derivative k riemann_zeta
                         (Cx(&1 / &2) + ii * Cx g) = Cx(&0)))) /
              (Cx(&1 / &2) + ii * Cx g) * Cx x cpow (ii * Cx g)))` THEN
  ABBREV_TAC `p (x:real) = sum {n | 1 <= n /\ &n <= x} mangoldt - x` THEN
  SUBGOAL_THEN
   `abs(real_integral (real_interval[W,X])
          (\x. p x / (x * sqrt x) * cos(t * log x - a) +
               v x * cos(t * log x - a) / x))
    <= abs C * log X pow 3 / sqrt W`
  MP_TAC THENL
   [ALL_TAC;
    ASM_SIMP_TAC[REAL_INTEGRAL_ADD] THEN ASM_REAL_ARITH_TAC] THEN
  SUBGOAL_THEN `&0 < W /\ &0 < sqrt W` STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[SQRT_POS_LT; REAL_ARITH `&2 <= W ==> &0 < W`];
    ALL_TAC] THEN
  MP_TAC(SPECL [`abs C * log X pow 2 / sqrt W`; `W:real`; `X:real`]
    CML_LOG_DIAGONAL_INTEGRAL) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  TRANS_TAC REAL_LE_TRANS
   `real_integral (real_interval[W,X])
      (\x. (abs C * log X pow 2 / sqrt W) / x)` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC REAL_INTEGRAL_ABS_BOUND_INTEGRAL THEN
    ASM_SIMP_TAC[REAL_INTEGRABLE_ADD] THEN
    CONJ_TAC THENL
     [FIRST_ASSUM(ACCEPT_TAC o MATCH_MP HAS_REAL_INTEGRAL_INTEGRABLE);
      ALL_TAC] THEN
    X_GEN_TAC `x:real` THEN REWRITE_TAC[IN_REAL_INTERVAL] THEN STRIP_TAC THEN
    SUBGOAL_THEN `&0 < x /\ sqrt W <= sqrt x` STRIP_ASSUME_TAC THENL
     [ASM_SIMP_TAC[SQRT_MONO_LE] THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    SUBGOAL_THEN
     `p x / (x * sqrt x) * cos(t * log x - a) +
      v x * cos(t * log x - a) / x =
      ((p(x:real) / sqrt x + v x) * cos(t * log x - a)) / x`
    SUBST1_TAC THENL
     [REWRITE_TAC[real_div; REAL_INV_MUL] THEN REAL_ARITH_TAC; ALL_TAC] THEN
    ASM_SIMP_TAC[REAL_ABS_DIV; REAL_ARITH `&0 < x ==> abs x = x`;
                 REAL_LE_DIV2_EQ; REAL_ABS_MUL] THEN
    TRANS_TAC REAL_LE_TRANS `(C * log X pow 2 / sqrt x) * &1` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC REAL_LE_MUL2 THEN REWRITE_TAC[REAL_ABS_POS; COS_BOUND] THEN
      FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REAL_ARITH_TAC;
      ALL_TAC] THEN
    REWRITE_TAC[REAL_MUL_RID] THEN
    TRANS_TAC REAL_LE_TRANS `abs C * log X pow 2 / sqrt x` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC REAL_LE_RMUL THEN REWRITE_TAC[REAL_ABS_LE] THEN
      MATCH_MP_TAC REAL_LE_DIV THEN REWRITE_TAC[REAL_LE_POW_2] THEN
      ASM_REAL_ARITH_TAC;
      MATCH_MP_TAC REAL_LE_LMUL THEN REWRITE_TAC[REAL_ABS_POS; real_div] THEN
      MATCH_MP_TAC REAL_LE_LMUL THEN REWRITE_TAC[REAL_LE_POW_2] THEN
      MATCH_MP_TAC REAL_LE_INV2 THEN ASM_REWRITE_TAC[]];
    FIRST_ASSUM(SUBST1_TAC o MATCH_MP REAL_INTEGRAL_UNIQUE) THEN
    SUBGOAL_THEN
     `abs C * log X pow 3 / sqrt W =
      (abs C * log X pow 2 / sqrt W) * log X`
    SUBST1_TAC THENL
     [REWRITE_TAC[real_div] THEN REAL_ARITH_TAC; ALL_TAC] THEN
    MATCH_MP_TAC REAL_LE_LMUL THEN CONJ_TAC THENL
     [MATCH_MP_TAC REAL_LE_MUL THEN REWRITE_TAC[REAL_ABS_POS] THEN
      MATCH_MP_TAC REAL_LE_DIV THEN
      ASM_SIMP_TAC[REAL_LE_POW_2; REAL_LT_IMP_LE];
      MATCH_MP_TAC LOG_MONO_LE_IMP THEN
      ASM_SIMP_TAC[REAL_LT_DIV; REAL_LE_LDIV_EQ;
                   REAL_ARITH `&0 < W /\ W <= X ==> &0 < X`] THEN
      GEN_REWRITE_TAC LAND_CONV [GSYM REAL_MUL_RID] THEN
      MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REAL_ARITH_TAC]]);;

(* ------------------------------------------------------------------------- *)
(* The two ranges with the cut W = log^6 X. Let X >= e^576 + |t|, L = log X  *)
(* and l = log L. By CML_CUT of Extras/cramer_mean_limit.ml, L >= 576,       *)
(* 2 <= L^6 <= X, l >= 1 and log(X / L^6) = L - 6 l; and log(L^6) = 6 l      *)
(* (LOG_POW), sqrt(L^6) = L^3. The integral over [1,X] is the sum of the     *)
(* integrals over [1,L^6] and [L^6,X] (REAL_INTEGRAL_COMBINE). The first is  *)
(* at most K1 (1 + 6 l)^2 6 l <= 294 K1 l^3 in absolute value                *)
(* (SCH_LOW_RANGE; as l >= 1, l and l^2 are at most l^3). The second differs *)
(* from -A (L - 6 l), A = Re(c(t) e^(i a)), by at most                       *)
(* K2 + D L^3 / L^3 = K2 + D (SCH_MAIN_RANGE). So the integral over [1,X]    *)
(* differs from -A L by at most                                              *)
(*   294 K1 l^3 + K2 + D + 6 |A| l <= (294 K1 + K2 + D + 6 |A|) l^3.         *)
(* ------------------------------------------------------------------------- *)

let SCH_FOURIER_BOUND = prove
 (`!t a. ?K X0.
        !X. X0 <= X
            ==> abs(real_integral (real_interval[&1,X])
                      (\x. (sum {n | 1 <= n /\ &n <= x} mangoldt - x) /
                           (x * sqrt x) * cos(t * log x - a)) +
                    Re(Cx(&(minimal k.
                              ~(higher_complex_derivative k riemann_zeta
                                  (Cx(&1 / &2) + ii * Cx t) = Cx(&0)))) /
                       (Cx(&1 / &2) + ii * Cx t) * cexp(ii * Cx a)) *
                    log X)
                <= K * log(log X) pow 3`,
  REPEAT GEN_TAC THEN
  X_CHOOSE_THEN `K1:real` (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "low"))
   (SPECL [`t:real`; `a:real`] SCH_LOW_RANGE) THEN
  X_CHOOSE_THEN `K2:real` (X_CHOOSE_THEN `D:real`
    (CONJUNCTS_THEN2 ASSUME_TAC
      (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "main"))))
   (SPECL [`t:real`; `a:real`] SCH_MAIN_RANGE) THEN
  ASSUME_TAC(REWRITE_RULE[REAL_LT_01]
   (SPECL [`t:real`; `a:real`; `&1`] SCH_INTEGRABLE)) THEN
  ABBREV_TAC
   `A = Re(Cx(&(minimal k.
                  ~(higher_complex_derivative k riemann_zeta
                      (Cx(&1 / &2) + ii * Cx t) = Cx(&0)))) /
           (Cx(&1 / &2) + ii * Cx t) * cexp(ii * Cx a))` THEN
  ABBREV_TAC
   `Q = \x. (sum {n | 1 <= n /\ &n <= x} mangoldt - x) / (x * sqrt x) *
            cos(t * log x - a)` THEN
  MAP_EVERY EXISTS_TAC
   [`&294 * K1 + K2 + D + &6 * abs A`; `exp(&576) + abs t`] THEN
  X_GEN_TAC `X:real` THEN DISCH_TAC THEN
  SUBGOAL_THEN `exp(&576) <= X /\ abs t <= X` STRIP_ASSUME_TAC THENL
   [MP_TAC(SPEC `&576` REAL_EXP_POS_LT) THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  MP_TAC(SPEC `X:real` CML_CUT) THEN ASM_REWRITE_TAC[] THEN
  ABBREV_TAC `L = log X` THEN ABBREV_TAC `l = log L` THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `&1 <= L pow 6 /\ log(L pow 6) = &6 * l /\ sqrt(L pow 6) = L pow 3 /\
    L pow 3 / L pow 3 = &1`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[LOG_POW; REAL_ARITH `&576 <= L ==> &0 < L`] THEN
    REPEAT CONJ_TAC THENL
     [ASM_REAL_ARITH_TAC;
      MATCH_MP_TAC SQRT_UNIQUE THEN REWRITE_TAC[REAL_POW_POW] THEN
      CONV_TAC NUM_REDUCE_CONV THEN REWRITE_TAC[] THEN
      MATCH_MP_TAC REAL_POW_LE THEN ASM_REAL_ARITH_TAC;
      MATCH_MP_TAC REAL_DIV_REFL THEN MATCH_MP_TAC REAL_POW_NZ THEN
      ASM_REAL_ARITH_TAC];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`Q:real->real`; `&1`; `X:real`; `L pow 6`]
    REAL_INTEGRAL_COMBINE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  REMOVE_THEN "low" (MP_TAC o SPEC `L pow 6`) THEN
  REMOVE_THEN "main" (MP_TAC o SPECL [`X:real`; `L pow 6`]) THEN
  ASM_REWRITE_TAC[REAL_MUL_RID] THEN
  SUBGOAL_THEN
   `&1 <= l pow 3 /\ l <= l pow 3 /\
    (&1 + &6 * l) pow 2 * &6 * l <= &294 * l pow 3`
  STRIP_ASSUME_TAC THENL
   [MP_TAC(SPECL [`3`; `l:real`] REAL_POW_LE_1) THEN
    MP_TAC(SPECL [`1`; `3`; `l:real`] REAL_POW_MONO) THEN
    MP_TAC(SPECL [`2`; `3`; `l:real`] REAL_POW_MONO) THEN
    ASM_REWRITE_TAC[REAL_POW_1] THEN CONV_TAC NUM_REDUCE_CONV THEN
    REAL_ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(SPECL [`K1:real`; `(&1 + &6 * l) pow 2 * &6 * l`; `&294 * l pow 3`]
    REAL_LE_LMUL) THEN
  MP_TAC(SPECL [`K2:real`; `&1`; `l pow 3`] REAL_LE_LMUL) THEN
  MP_TAC(SPECL [`D:real`; `&1`; `l pow 3`] REAL_LE_LMUL) THEN
  MP_TAC(SPECL [`abs A`; `l:real`; `l pow 3`] REAL_LE_LMUL) THEN
  ASM_REWRITE_TAC[REAL_ABS_POS] THEN
  MP_TAC(SPECL [`A:real`; `l:real`] REAL_ABS_MUL) THEN
  ASM_REAL_ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* If |f(X)| <= B (log log X)^k for all X >= X0, then f(X) / log X tends to  *)
(* 0 as X grows. For X >= |X0| + e^576, log X >= 576 and log log X >= 1      *)
(* (CML_CUT of Extras/cramer_mean_limit.ml), so that |f(X) / log X| is at    *)
(* most |B| (log log X)^k / log X, which tends to 0 (CML_LOG_LOG_LIMIT of    *)
(* that file, REALLIM_NULL_COMPARISON).                                      *)
(* ------------------------------------------------------------------------- *)

let SCH_LOG_NULL = prove
 (`!f k B X0. (!X. X0 <= X ==> abs(f X) <= B * log(log X) pow k)
              ==> ((\X. f X / log X) ---> &0) at_posinfinity`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC REALLIM_NULL_COMPARISON THEN
  EXISTS_TAC `\X. abs B * log(log X) pow k / log X` THEN
  SIMP_TAC[REALLIM_NULL_LMUL; CML_LOG_LOG_LIMIT] THEN
  REWRITE_TAC[EVENTUALLY_AT_POSINFINITY; real_ge] THEN
  EXISTS_TAC `abs X0 + exp(&576)` THEN X_GEN_TAC `X:real` THEN DISCH_TAC THEN
  SUBGOAL_THEN `X0 <= X /\ exp(&576) <= X` STRIP_ASSUME_TAC THENL
   [MP_TAC(SPEC `&576` REAL_EXP_POS_LT) THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  MP_TAC(SPEC `X:real` CML_CUT) THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  ASM_SIMP_TAC[REAL_ABS_DIV; REAL_ARITH `&576 <= l ==> abs l = l`;
               REAL_ARITH `a * b / c = (a * b) / c`; REAL_LE_DIV2_EQ;
               REAL_ARITH `&576 <= l ==> &0 < l`] THEN
  TRANS_TAC REAL_LE_TRANS `B * log(log X) pow k` THEN CONJ_TAC THENL
   [FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    MATCH_MP_TAC REAL_LE_RMUL THEN REWRITE_TAC[REAL_ABS_LE] THEN
    MATCH_MP_TAC REAL_POW_LE THEN ASM_REAL_ARITH_TAC]);;

(* ------------------------------------------------------------------------- *)
(* The first moments. With A = Re(c(t) e^(i a)) and J(X) the integral over   *)
(* [1,X], |J(X) + A log X| <= K (log log X)^3 for large X                    *)
(* (SCH_FOURIER_BOUND), so that (J(X) + A log X) / log X tends to 0          *)
(* (SCH_LOG_NULL); and for X >= 2, where log X > 0, J(X) / log X is that     *)
(* quotient minus A (REALLIM_TRANSFORM_EVENTUALLY).                          *)
(* ------------------------------------------------------------------------- *)

let SCH_FOURIER_MEAN = prove
 (`!t a. ((\X. real_integral (real_interval[&1,X])
                 (\x. (sum {n | 1 <= n /\ &n <= x} mangoldt - x) /
                      (x * sqrt x) * cos(t * log x - a)) / log X)
          ---> --Re(Cx(&(minimal k.
                          ~(higher_complex_derivative k riemann_zeta
                              (Cx(&1 / &2) + ii * Cx t) = Cx(&0)))) /
                    (Cx(&1 / &2) + ii * Cx t) * cexp(ii * Cx a)))
         at_posinfinity`,
  REPEAT GEN_TAC THEN
  X_CHOOSE_THEN `K:real` (X_CHOOSE_THEN `X0:real` MP_TAC)
   (SPECL [`t:real`; `a:real`] SCH_FOURIER_BOUND) THEN
  ABBREV_TAC
   `A = Re(Cx(&(minimal k.
                  ~(higher_complex_derivative k riemann_zeta
                      (Cx(&1 / &2) + ii * Cx t) = Cx(&0)))) /
           (Cx(&1 / &2) + ii * Cx t) * cexp(ii * Cx a))` THEN
  ABBREV_TAC
   `J (X:real) =
    real_integral (real_interval[&1,X])
      (\x. (sum {n | 1 <= n /\ &n <= x} mangoldt - x) / (x * sqrt x) *
           cos(t * log x - a))` THEN
  DISCH_THEN(MP_TAC o MATCH_MP SCH_LOG_NULL) THEN
  DISCH_THEN(fun th -> MP_TAC(MATCH_MP REALLIM_SUB
   (CONJ th (ISPECL [`at_posinfinity`; `A:real`] REALLIM_CONST)))) THEN
  REWRITE_TAC[REAL_SUB_LZERO] THEN
  MATCH_MP_TAC(REWRITE_RULE[IMP_CONJ] REALLIM_TRANSFORM_EVENTUALLY) THEN
  REWRITE_TAC[EVENTUALLY_AT_POSINFINITY; real_ge] THEN EXISTS_TAC `&2` THEN
  X_GEN_TAC `X:real` THEN DISCH_TAC THEN
  MP_TAC(SPEC `X:real` LOG_POS_LT) THEN
  ANTS_TAC THENL [ASM_REAL_ARITH_TAC; CONV_TAC REAL_FIELD]);;

(* ------------------------------------------------------------------------- *)
(* For t other than 0 and 0 < W <= X the function cos(t log x - a) / x is    *)
(* integrable over [W,X], and its integral is at most 2 / |t| in absolute    *)
(* value: on [W,X] it is Re(e^(i a) x^(-1 - i t)) (SCH_COS_CPOW), and this   *)
(* is CML_LOG_PAIR_INTEGRAL of Extras/zero_log_mean.ml for the number        *)
(* e^(i a), whose absolute value is 1, and the exponent -t.                  *)
(* ------------------------------------------------------------------------- *)

let SCH_COS_MEAN = prove
 (`!t a W X.
        ~(t = &0) /\ &0 < W /\ W <= X
        ==> (\x. cos(t * log x - a) / x)
            real_integrable_on real_interval[W,X] /\
            abs(real_integral (real_interval[W,X])
                  (\x. cos(t * log x - a) / x)) <= &2 / abs t`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`cexp(ii * Cx a)`; `--t`; `W:real`; `X:real`]
    CML_LOG_PAIR_INTEGRAL) THEN
  ASM_REWRITE_TAC[REAL_NEG_EQ_0; NORM_CEXP_II; REAL_ABS_NEG; real_div;
                  REAL_MUL_LID] THEN
  SUBGOAL_THEN
   `!x. x IN real_interval[W,X]
        ==> Re(cexp(ii * Cx a) * Cx x cpow (--Cx(&1) + ii * Cx(--t))) =
            cos(t * log x - a) * inv x`
  ASSUME_TAC THENL
   [REWRITE_TAC[IN_REAL_INTERVAL; GSYM real_div] THEN REPEAT STRIP_TAC THEN
    CONV_TAC SYM_CONV THEN MATCH_MP_TAC SCH_COS_CPOW THEN
    ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  FIRST_ASSUM(SUBST1_TAC o SYM o MATCH_MP REAL_INTEGRAL_EQ) THEN
  MATCH_MP_TAC MONO_AND THEN REWRITE_TAC[] THEN
  MATCH_MP_TAC(REWRITE_RULE[IMP_CONJ] REAL_INTEGRABLE_EQ) THEN
  ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* A bound from one side gives a bound for the coefficients. Let t be other  *)
(* than 0, and let s and c be real numbers with s (psi(x) - x) <= c sqrt x   *)
(* for all x >= X0. Write p(x) = psi(x) - x, and                             *)
(*   k1(x) = cos(t log x - a) / x,   q0(x) = p(x) / (x sqrt x),              *)
(*   qt(x) = p(x) cos(t log x - a) / (x sqrt x),                             *)
(*   f(x) = c / x + c k1(x) - s q0(x) - s qt(x).                             *)
(* Over [b,d], 0 < b <= d, the function f has the integral c log(d / b) plus *)
(* c times the integral of k1 minus s times the integrals of q0 and of qt    *)
(* (CML_LOG_DIAGONAL_INTEGRAL of Extras/zero_log_mean.ml, SCH_COS_MEAN,      *)
(* SCH_INTEGRABLE; q0 is the integrand of the first moments for t = 0 and    *)
(* a = 0). For x > 0,                                                        *)
(*   f(x) = (c sqrt x - s p(x)) (1 + cos(t log x - a)) / (x sqrt x),         *)
(* which is not negative for x >= |X0| + 2. So for X >= |X0| + 2 the         *)
(* integral of f over [1,X] is at least its integral j over [1, |X0| + 2]    *)
(* (REAL_INTEGRAL_COMBINE, REAL_INTEGRAL_POS), and, divided by log X > 0,    *)
(*   -c <= c (I1(X) / log X) - s (I0(X) / log X) - s (It(X) / log X)         *)
(*         - j / log X,                                                      *)
(* where I1, I0 and It are the integrals of k1, q0 and qt over [1,X]. As X   *)
(* grows, I1(X) / log X and j / log X tend to 0 (SCH_LOG_NULL with k = 0:    *)
(* |I1(X)| <= 2 / |t|), It(X) / log X tends to -Re(c(t) e^(i a)) and         *)
(* I0(X) / log X to -Re(c(0)) (SCH_FOURIER_MEAN). And c(0) = 0: the order of *)
(* zeta at 1/2 is 0, as zeta(1/2) is not 0 (RH_RIEMANN_ZETA_REAL_NE_ZERO of  *)
(* RH/rh_zeta_riemann_real.ml). So the right side tends to                   *)
(* s Re(c(t) e^(i a)), which is therefore at least -c (REALLIM_LBOUND).      *)
(* ------------------------------------------------------------------------- *)

let SCH_ONE_SIDED = prove
 (`!s c t a X0.
        ~(t = &0) /\
        (!x. X0 <= x
             ==> s * (sum {n | 1 <= n /\ &n <= x} mangoldt - x)
                 <= c * sqrt x)
        ==> --(s * Re(Cx(&(minimal k.
                             ~(higher_complex_derivative k riemann_zeta
                                 (Cx(&1 / &2) + ii * Cx t) = Cx(&0)))) /
                      (Cx(&1 / &2) + ii * Cx t) * cexp(ii * Cx a)))
            <= c`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`t:real`; `a:real`] SCH_FOURIER_MEAN) THEN
  ABBREV_TAC
   `A = Re(Cx(&(minimal k.
                  ~(higher_complex_derivative k riemann_zeta
                      (Cx(&1 / &2) + ii * Cx t) = Cx(&0)))) /
           (Cx(&1 / &2) + ii * Cx t) * cexp(ii * Cx a))` THEN
  DISCH_TAC THEN
  MP_TAC(SPECL [`&0`; `&0`] SCH_FOURIER_MEAN) THEN
  SUBGOAL_THEN
   `(minimal k. ~(higher_complex_derivative k riemann_zeta
                    (Cx(&1 / &2) + ii * Cx(&0)) = Cx(&0))) = 0`
  SUBST1_TAC THENL
   [MATCH_MP_TAC SCH_ORDER_ZERO THEN
    REWRITE_TAC[COMPLEX_MUL_RZERO; COMPLEX_ADD_RID] THEN
    MATCH_MP_TAC RH_RIEMANN_ZETA_REAL_NE_ZERO THEN
    CONV_TAC REAL_RAT_REDUCE_CONV;
    ALL_TAC] THEN
  REWRITE_TAC[complex_div; COMPLEX_MUL_LZERO; RE_CX; REAL_NEG_0;
              REAL_MUL_LZERO; REAL_SUB_RZERO; COS_0; REAL_MUL_RID] THEN
  DISCH_TAC THEN
  MP_TAC(GEN `b:real` (GEN `d:real`
   (SPECL [`t:real`; `a:real`; `b:real`; `d:real`] SCH_INTEGRABLE))) THEN
  MP_TAC(GEN `b:real` (GEN `d:real`
   (SPECL [`&0`; `&0`; `b:real`; `d:real`] SCH_INTEGRABLE))) THEN
  REWRITE_TAC[REAL_MUL_LZERO; REAL_SUB_RZERO; COS_0; REAL_MUL_RID] THEN
  ABBREV_TAC `p (x:real) = sum {n | 1 <= n /\ &n <= x} mangoldt - x` THEN
  ABBREV_TAC `q0 = \x. p(x:real) / (x * sqrt x)` THEN
  ABBREV_TAC `qt = \x. p(x:real) / (x * sqrt x) * cos(t * log x - a)` THEN
  ABBREV_TAC `k1 = \x. cos(t * log x - a) / x` THEN
  REPEAT DISCH_TAC THEN
  SUBGOAL_THEN
   `!b d. &0 < b /\ b <= d
          ==> ((\x. c / x + c * k1 x - s * q0 x - s * qt x)
               has_real_integral
               (c * log(d / b) + c * real_integral (real_interval[b,d]) k1 -
                s * real_integral (real_interval[b,d]) q0 -
                s * real_integral (real_interval[b,d]) qt))
              (real_interval[b,d])`
  MP_TAC THENL
   [REPEAT STRIP_TAC THEN
    MATCH_MP_TAC HAS_REAL_INTEGRAL_ADD THEN CONJ_TAC THENL
     [ALL_TAC;
      REPEAT(MATCH_MP_TAC HAS_REAL_INTEGRAL_SUB THEN CONJ_TAC)] THEN
    TRY(MATCH_MP_TAC HAS_REAL_INTEGRAL_LMUL THEN REWRITE_TAC[ETA_AX]) THEN
    ASM_SIMP_TAC[CML_LOG_DIAGONAL_INTEGRAL;
                 GSYM HAS_REAL_INTEGRAL_INTEGRAL] THEN
    EXPAND_TAC "k1" THEN ASM_SIMP_TAC[SCH_COS_MEAN];
    ALL_TAC] THEN
  ABBREV_TAC `f = \x. c / x + c * k1 x - s * q0 x - s * qt x` THEN
  DISCH_TAC THEN
  ABBREV_TAC `j = real_integral (real_interval[&1,abs X0 + &2]) f` THEN
  SUBGOAL_THEN
   `((\X. c * (real_integral (real_interval[&1,X]) k1 / log X) -
          s * (real_integral (real_interval[&1,X]) q0 / log X) -
          s * (real_integral (real_interval[&1,X]) qt / log X) -
          j / log X)
     ---> c * &0 - s * &0 - s * --A - &0) at_posinfinity`
  MP_TAC THENL
   [REPEAT(MATCH_MP_TAC REALLIM_SUB THEN CONJ_TAC) THEN
    TRY(MATCH_MP_TAC REALLIM_LMUL) THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC SCH_LOG_NULL THEN EXISTS_TAC `0` THEN
    REWRITE_TAC[real_pow; REAL_MUL_RID] THENL
     [MAP_EVERY EXISTS_TAC [`&2 / abs t`; `&1`] THEN
      EXPAND_TAC "k1" THEN ASM_SIMP_TAC[SCH_COS_MEAN; REAL_LT_01];
      MAP_EVERY EXISTS_TAC [`abs j`; `&0`] THEN REWRITE_TAC[REAL_LE_REFL]];
    ALL_TAC] THEN
  DISCH_THEN(MP_TAC o SPEC `--c` o MATCH_MP
   (REWRITE_RULE[IMP_CONJ] REALLIM_LBOUND)) THEN
  REWRITE_TAC[TRIVIAL_LIMIT_AT_POSINFINITY] THEN
  MATCH_MP_TAC(TAUT `p /\ (q ==> r) ==> (p ==> q) ==> r`) THEN
  CONJ_TAC THENL [ALL_TAC; REAL_ARITH_TAC] THEN
  REWRITE_TAC[EVENTUALLY_AT_POSINFINITY; real_ge] THEN
  EXISTS_TAC `abs X0 + &2` THEN X_GEN_TAC `X:real` THEN DISCH_TAC THEN
  FIRST_ASSUM(MP_TAC o SPECL [`abs X0 + &2`; `X:real`]) THEN
  ANTS_TAC THENL
   [ASM_REAL_ARITH_TAC;
    DISCH_THEN(ASSUME_TAC o MATCH_MP HAS_REAL_INTEGRAL_INTEGRABLE)] THEN
  FIRST_ASSUM(MP_TAC o SPECL [`&1`; `X:real`]) THEN
  ANTS_TAC THENL
   [ASM_REAL_ARITH_TAC; REWRITE_TAC[REAL_DIV_1] THEN DISCH_TAC] THEN
  SUBGOAL_THEN
   `&0 <= real_integral (real_interval[abs X0 + &2,X]) f /\ &0 < log X`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [ALL_TAC; MATCH_MP_TAC LOG_POS_LT THEN ASM_REAL_ARITH_TAC] THEN
    MATCH_MP_TAC REAL_INTEGRAL_POS THEN ASM_REWRITE_TAC[] THEN
    X_GEN_TAC `x:real` THEN REWRITE_TAC[IN_REAL_INTERVAL] THEN STRIP_TAC THEN
    MAP_EVERY EXPAND_TAC ["f"; "k1"; "q0"; "qt"] THEN REWRITE_TAC[] THEN
    SUBGOAL_THEN `&0 < x /\ &0 < sqrt x` STRIP_ASSUME_TAC THENL
     [MATCH_MP_TAC(TAUT `p /\ (p ==> q) ==> p /\ q`) THEN
      REWRITE_TAC[SQRT_POS_LT] THEN ASM_REAL_ARITH_TAC;
      ALL_TAC] THEN
    SUBGOAL_THEN
     `c / x + c * cos(t * log x - a) / x - s * p x / (x * sqrt x) -
      s * p x / (x * sqrt x) * cos(t * log x - a) =
      ((c * sqrt x - s * p(x:real)) * (&1 + cos(t * log x - a))) /
      (x * sqrt x)`
    SUBST1_TAC THENL
     [UNDISCH_TAC `&0 < sqrt x` THEN UNDISCH_TAC `&0 < x` THEN
      CONV_TAC REAL_FIELD;
      ALL_TAC] THEN
    MATCH_MP_TAC REAL_LE_DIV THEN CONJ_TAC THEN MATCH_MP_TAC REAL_LE_MUL THEN
    ASM_SIMP_TAC[REAL_LT_IMP_LE; REAL_SUB_LE] THEN
    REWRITE_TAC[REAL_ARITH `&0 <= &1 + x <=> -- &1 <= x`; COS_BOUNDS] THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(ISPECL [`f:real->real`; `&1`; `X:real`; `abs X0 + &2`]
    REAL_INTEGRAL_COMBINE) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [REAL_ARITH_TAC; ASM_REAL_ARITH_TAC;
      FIRST_ASSUM(ACCEPT_TAC o MATCH_MP HAS_REAL_INTEGRAL_INTEGRABLE)];
    ALL_TAC] THEN
  FIRST_ASSUM(SUBST1_TAC o MATCH_MP REAL_INTEGRAL_UNIQUE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MATCH_MP_TAC(REAL_ARITH `!y. &0 <= y /\ z = y - c ==> --c <= z`) THEN
  EXISTS_TAC `real_integral (real_interval[abs X0 + &2,X]) f / log X` THEN
  CONJ_TAC THENL [ASM_SIMP_TAC[REAL_LE_DIV; REAL_LT_IMP_LE]; ALL_TAC] THEN
  POP_ASSUM MP_TAC THEN UNDISCH_TAC `&0 < log X` THEN
  CONV_TAC REAL_FIELD);;

(* ------------------------------------------------------------------------- *)
(* Schmidt's theorem. Let g > 0 be an ordinate of an order m other than 0    *)
(* (CML_ORDINATE_EXISTS of Extras/zero_log_mean.ml), and                     *)
(*   k = Re(i m / (1/2 + i g)) = m (-Im(1 / (1/2 + i g))) > 0                *)
(* (IM_COMPLEX_INV_LT_0). Take c = k / 2, and let X be a real number. If     *)
(* psi(x) - x < c sqrt x for all x >= X, then SCH_ONE_SIDED with s = 1,      *)
(* t = g and a = -pi/2, where e^(i a) = -i, gives k <= c; and if             *)
(* psi(x) - x > -c sqrt x for all x >= X, then SCH_ONE_SIDED with s = -1,    *)
(* t = g and a = pi/2, where e^(i a) = i, gives k <= c. Both contradict      *)
(* 0 < k.                                                                    *)
(* ------------------------------------------------------------------------- *)

let SCHMIDT_PSI_OSCILLATION = prove
 (`?c. &0 < c /\
       (!X. ?x. X <= x /\
                c * sqrt x <= sum {n | 1 <= n /\ &n <= x} mangoldt - x) /\
       (!X. ?x. X <= x /\
                sum {n | 1 <= n /\ &n <= x} mangoldt - x <= --(c * sqrt x))`,
  X_CHOOSE_THEN `g:real` STRIP_ASSUME_TAC CML_ORDINATE_EXISTS THEN
  ABBREV_TAC
   `k = Re(Cx(&(minimal k.
                  ~(higher_complex_derivative k riemann_zeta
                      (Cx(&1 / &2) + ii * Cx g) = Cx(&0)))) /
           (Cx(&1 / &2) + ii * Cx g) * ii)` THEN
  SUBGOAL_THEN `&0 < k` ASSUME_TAC THENL
   [EXPAND_TAC "k" THEN
    REWRITE_TAC[complex_div; GSYM COMPLEX_MUL_ASSOC; RE_MUL_CX] THEN
    MATCH_MP_TAC REAL_LT_MUL THEN
    ASM_REWRITE_TAC[REAL_OF_NUM_LT; LT_NZ; RE_MUL_II] THEN
    REWRITE_TAC[REAL_ARITH `&0 < --x <=> x < &0`; IM_COMPLEX_INV_LT_0] THEN
    ASM_REWRITE_TAC[IM_ADD; IM_CX; IM_MUL_II; RE_CX; REAL_ADD_LID];
    ALL_TAC] THEN
  EXISTS_TAC `k / &2` THEN
  CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  CONJ_TAC THEN X_GEN_TAC `X:real` THEN
  MATCH_MP_TAC(TAUT `(~p ==> F) ==> p`) THEN
  DISCH_THEN(ASSUME_TAC o REWRITE_RULE
   [NOT_EXISTS_THM; TAUT `~(a /\ b) <=> a ==> ~b`; REAL_NOT_LE]) THENL
   [MP_TAC(SPECL [`&1`; `k / &2`; `g:real`; `--(pi / &2)`; `X:real`]
      SCH_ONE_SIDED);
    MP_TAC(SPECL [`-- &1`; `k / &2`; `g:real`; `pi / &2`; `X:real`]
      SCH_ONE_SIDED)] THEN
  (ANTS_TAC THENL
    [CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
     X_GEN_TAC `x:real` THEN DISCH_TAC THEN
     FIRST_X_ASSUM(MP_TAC o SPEC `x:real`) THEN ASM_REWRITE_TAC[] THEN
     REAL_ARITH_TAC;
     ALL_TAC]) THEN
  REWRITE_TAC[CEXP_EULER; GSYM CX_COS; GSYM CX_SIN; COS_NEG; SIN_NEG;
              COS_PI2; SIN_PI2] THEN
  REWRITE_TAC[CX_NEG; COMPLEX_ADD_LID; COMPLEX_MUL_RNEG; COMPLEX_MUL_RID;
              RE_NEG] THEN
  ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC);;

prioritize_real();;
prioritize_num();;
