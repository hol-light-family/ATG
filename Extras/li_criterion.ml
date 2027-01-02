(* ========================================================================= *)
(* Li's criterion for the Riemann hypothesis, in the direction from the      *)
(* hypothesis: the numbers lambda_n of Li are sums over the zeros of the     *)
(* Riemann zeta function, and none of them is negative; and the value        *)
(* 1 + gamma/2 - log(4 pi)/2 of lambda_1, where gamma is Euler's constant.   *)
(*                                                                           *)
(*   LI_NUMBERS_ZEROS                                                        *)
(*     |- !n. 1 <= n                                                         *)
(*            ==> ((\T. vsum {g | abs g <= T /\                              *)
(*                                riemann_zeta(Cx(&1 / &2) + ii * Cx g) =    *)
(*                                Cx(&0)}                                    *)
(*                           (\g. Cx(&(minimal k.                            *)
(*                                       ~(higher_complex_derivative k       *)
(*                                           riemann_zeta                    *)
(*                                           (Cx(&1 / &2) + ii * Cx g) =     *)
(*                                         Cx(&0)))) *                       *)
(*                                (Cx(&1) -                                  *)
(*                                 (Cx(&1) -                                 *)
(*                                  inv(Cx(&1 / &2) + ii * Cx g)) pow n)))   *)
(*                 --> higher_complex_derivative n                           *)
(*                       (\s. s pow (n - 1) * clog(riemann_xi s))            *)
(*                       (Cx(&1)) /                                          *)
(*                     Cx(&(FACT(n - 1))))                                   *)
(*                at_posinfinity                                             *)
(*   LI_CRITERION                                                            *)
(*     |- !n. 1 <= n                                                         *)
(*            ==> &0 <= Re(higher_complex_derivative n                       *)
(*                          (\s. s pow (n - 1) * clog(riemann_xi s))         *)
(*                          (Cx(&1)))                                        *)
(*   LI_NUMBER_ONE                                                           *)
(*     |- higher_complex_derivative 1                                        *)
(*          (\s. s pow (1 - 1) * clog(riemann_xi s)) (Cx(&1)) =              *)
(*        Cx(&1 + euler_mascheroni / &2 - log(&4 * pi) / &2)                 *)
(*                                                                           *)
(* In the usual notation. Let xi be Riemann's function,                      *)
(*   xi(s) = (1/2) s (s - 1) pi^(-s/2) Gamma(s/2) zeta(s),                   *)
(* an entire function with xi(1 - s) = xi(s) and xi(0) = xi(1) = 1/2, whose  *)
(* zeros are the zeros of zeta in the critical strip. For n = 1, 2, ... the  *)
(* n-th number of Li is                                                      *)
(*   lambda_n = (1 / (n - 1)!) (d/ds)^n [s^(n - 1) log xi(s)]   at s = 1.    *)
(* As in Extras/zero_ordinates.ml, the real numbers g with                   *)
(* zeta(1/2 + i g) = 0 are called ordinates; rho = 1/2 + i g is the zero,    *)
(* and m(g) is its order, the least k such that the k-th derivative of zeta  *)
(* at rho is not 0. The first statement says that                            *)
(*   lambda_n = the sum of m(g) (1 - (1 - 1/rho)^n) over the ordinates g,    *)
(* in this sense: the sums over the ordinates g with |g| <= T tend to        *)
(* lambda_n as T tends to infinity. The second statement says that           *)
(*   lambda_n >= 0   for n = 1, 2, ...                                       *)
(* It is stated for the derivative itself, which is (n - 1)! lambda_n, and   *)
(* for its real part: the number is real, as xi is real on the real axis,    *)
(* but the statements do not say so. The third statement is the value of     *)
(* the first number:                                                         *)
(*   lambda_1 = xi'(1)/xi(1) = 1 + gamma/2 - log(4 pi)/2 = 0.0230957...,     *)
(* with Euler's constant gamma = 0.5772...; the decimals are remarks, and no *)
(* numerical value is proved. By the first statement this number is the sum  *)
(* of the m(g) / rho over the ordinates g, which                             *)
(* Extras/zeta_zeros_inverse_squares.ml has beside the sum of the            *)
(* m(g) / |rho|^2, twice the number.                                         *)
(*                                                                           *)
(* The symmetric cut |g| <= T matters. The term of a zero rho is n / rho up  *)
(* to higher powers of 1 / rho, the series of the 1 / |rho| diverges, and    *)
(* the sums of the m(g) / rho converge because the zeros rho and 1 - rho,    *)
(* with the ordinates g and -g, are taken together:                          *)
(* 1 / rho + 1 / (1 - rho) = 1 / |rho|^2.                                    *)
(*                                                                           *)
(* The numbers lambda_n and the criterion are due to X.-J. Li: the Riemann   *)
(* hypothesis is true if and only if lambda_n >= 0 for every n >= 1. See     *)
(* X.-J. Li, "The positivity of a sequence of numbers and the Riemann        *)
(* hypothesis", Journal of Number Theory 65 (1997), 325-333; see also        *)
(* J. B. Keiper, "Power series expansions of Riemann's xi function",         *)
(* Mathematics of Computation 58 (1992), and E. Bombieri and J. C. Lagarias, *)
(* "Complements to Li's criterion for the Riemann hypothesis", Journal of    *)
(* Number Theory 77 (1999), 274-287.                                         *)
(*                                                                           *)
(* The formula for lambda_n as a sum over the zeros is classical function    *)
(* theory and needs no hypothesis when the sum is taken over all the zeros   *)
(* of the critical strip: it comes from the partial fractions of xi'/xi over *)
(* the zeros, that is from Hadamard's product for xi (J. Hadamard, 1893;     *)
(* H. von Mangoldt, "Zu Riemanns Abhandlung 'Ueber die Anzahl der Primzahlen *)
(* unter einer gegebenen Groesse'", Journal fuer die reine und angewandte    *)
(* Mathematik 114 (1895), 255-305). Here the Riemann hypothesis is a theorem *)
(* (RH_MAIN_RIEMANN_HYPOTHESIS of RH/riemann_hypothesis.ml), and the         *)
(* statements have no hypothesis. They are about the zeros on the critical   *)
(* line, which by that theorem are all the zeros of zeta in the critical     *)
(* strip: what is proved is the form of the classical formula for the zeros  *)
(* on the line. The hypothesis enters in two places. The partial fractions   *)
(* of xi'/xi and of its derivatives (XI_LOGDERIV_DERIVATIVES of              *)
(* Extras/xi_partial_fractions.ml) are proved on discs about 1, and the      *)
(* zeros of xi in such a disc are the zeros 1/2 + i g up to a height because *)
(* they lie on the line. And the sign: for rho = 1/2 + i g,                  *)
(* |1 - 1/rho| = |rho - 1| / |rho| = 1, so that every term 1 - (1 - 1/rho)^n *)
(* has a real part that is not negative. The value of lambda_1 does not      *)
(* depend on the hypothesis: it is the value of xi'/xi at 1, which           *)
(* Extras/zeta_at_zero.ml proves on HOL Light's library alone.               *)
(*                                                                           *)
(* Not proved here: the converse, that lambda_n >= 0 for all n >= 1 implies  *)
(* the Riemann hypothesis, which is what makes the statement a criterion     *)
(* (the hypothesis is a theorem here, so the converse cannot be stated as a  *)
(* theorem with content); the theorem of Bombieri and Lagarias; the size of  *)
(* lambda_n as n grows; that lambda_n > 0; the values of the lambda_n for    *)
(* n >= 2; and the numbers of Li for other zeta functions and for            *)
(* L-functions.                                                              *)
(*                                                                           *)
(* In the statements:                                                        *)
(*                                                                           *)
(* - riemann_xi is the function xi of HOL Light                              *)
(*   (Multivariate/zeta_functional_equation.ml): it is entire                *)
(*   (HOLOMORPHIC_ON_RIEMANN_XI), it is given by the formula above for all s *)
(*   other than 1, 0, -2, -4, ... (RIEMANN_XI), and                          *)
(*   riemann_xi(Cx(&1)) = Cx(&1 / &2) (RIEMANN_XI_1).                        *)
(* - clog is the principal logarithm (Multivariate/transcendentals.ml). As   *)
(*   xi(1) = 1/2, the function clog(riemann_xi s) of s is holomorphic on a   *)
(*   disc about 1, with the derivative xi'(s) / xi(s) there (LI_LOG_NEAR_1), *)
(*   and higher_complex_derivative n f (Cx(&1)), the n-th derivative of f at *)
(*   1, depends only on the values of f near 1. Another branch of the        *)
(*   logarithm differs from it by a constant c near 1, and the n-th          *)
(*   derivative of c s^(n - 1) is 0: lambda_n does not depend on the branch. *)
(* - s pow (n - 1) is s^(n - 1), with the subtraction of natural numbers,    *)
(*   and FACT(n - 1) is (n - 1)!. The condition 1 <= n is needed: for n = 0  *)
(*   the function is clog(riemann_xi s), with the value log(1/2) < 0 at 1,   *)
(*   and the sums are 0.                                                     *)
(* - riemann_zeta is the zeta function of HOL Light (Multivariate/zeta.ml),  *)
(*   Cx embeds the real numbers in the complex numbers and ii is the         *)
(*   imaginary unit; minimal k. P k is the least natural number k with P k,  *)
(*   so that the number written out is the order m(g).                       *)
(* - The sets are finite (CM_ORDINATES_FINITE of Extras/zero_pair_sums.ml),  *)
(*   so that vsum is the sum over the ordinates g with |g| <= T.             *)
(*   (f --> l) at_posinfinity says that f(T) tends to l as the real number T *)
(*   tends to infinity.                                                      *)
(*                                                                           *)
(* The proofs, in the order of the file. Write L(s) = log xi(s) near 1,      *)
(* F = xi'/xi, and f^(j) for the j-th derivative of a function f.            *)
(*                                                                           *)
(* The logarithm. xi is continuous and xi(1) = 1/2, so that                  *)
(* |xi(s) - 1/2| < 1/2 on a disc about 1. There Re xi(s) > 0, xi(s) is not   *)
(* 0, and clog(xi(s)) has the derivative F(s) (LI_LOG_NEAR_1). So            *)
(* L^(j + 1)(1) = F^(j)(1) for every j (LI_LOG_DERIVATIVES).                 *)
(*                                                                           *)
(* Leibniz's rule. The i-th derivative of s^m is (m! / (m - i)!) s^(m - i)   *)
(* for i <= m and 0 for i > m (LI_DERIVATIVE_POW_AT). Let f be analytic at 1 *)
(* and n >= 1. By Leibniz's rule (HIGHER_COMPLEX_DERIVATIVE_MUL_AT of        *)
(* Multivariate/cauchy.ml) the n-th derivative of s^(n - 1) f(s) at 1 is the *)
(* sum over j = 0, ..., n of binom(n,j) f^(j)(1) times the (n - j)-th        *)
(* derivative of s^(n - 1) at 1, which is (n - 1)! / (j - 1)! for j >= 1 and *)
(* 0 for j = 0:                                                              *)
(*   (d/ds)^n [s^(n - 1) f(s)] at s = 1                                      *)
(*     = (n - 1)! (the sum over j = 1, ..., n of                             *)
(*                 binom(n,j) f^(j)(1) / (j - 1)!)                           *)
(* (LI_LEIBNIZ).                                                             *)
(*                                                                           *)
(* The binomial theorem (COMPLEX_BINOMIAL_THEOREM of                         *)
(* Multivariate/complex_ring.ml) for (1 - x)^n, without its first term:      *)
(*   the sum over j = 1, ..., n of binom(n,j) (-1)^(j - 1) x^j               *)
(*     = 1 - (1 - x)^n                                                       *)
(* (LI_BINOMIAL).                                                            *)
(*                                                                           *)
(* The sums over the zeros. The set of the ordinates g with |g| <= T goes    *)
(* into itself under g -> -g, with m(-g) = m(g) (XI_ORDINATES_SYMMETRIC of   *)
(* Extras/xi_partial_fractions.ml), and 1 - rho = 1/2 - i g is the zero with *)
(* the ordinate -g. So the sum of the m(g) (1 - (1 - 1/rho)^n) over this set *)
(* is the sum of the m(g) (1 - (1 - 1/(1 - rho))^n) (XI_SUM_REFLECT of the   *)
(* same file), and by the binomial theorem with x = 1 / (1 - rho) it is      *)
(*   the sum over j = 1, ..., n of binom(n,j) (-1)^(j - 1) S_j(T),           *)
(*   S_j(T) = the sum of m(g) / (1 - rho)^j over the ordinates g, |g| <= T   *)
(* (LI_ZERO_SUMS).                                                           *)
(*                                                                           *)
(* Li's numbers. xi(1) = 1/2 is not 0, so by XI_LOGDERIV_DERIVATIVES at      *)
(* s = 1, for j >= 1 the sums S_j(T) tend to                                 *)
(*   ((-1)^(j - 1) / (j - 1)!) F^(j - 1)(1)                                  *)
(*     = ((-1)^(j - 1) / (j - 1)!) L^(j)(1)                                  *)
(* as T tends to infinity. A finite sum of limits is the limit of the sums   *)
(* (LIM_VSUM), so the sums of the statement tend to the sum over             *)
(* j = 1, ..., n of binom(n,j) L^(j)(1) / (j - 1)!, which by Leibniz's rule  *)
(* is the n-th derivative of s^(n - 1) L(s) at 1, divided by (n - 1)!.       *)
(*                                                                           *)
(* The criterion. For rho = 1/2 + i g, |rho - 1| = |rho|, so that            *)
(* w = 1 - 1/rho = (rho - 1) / rho has |w| = 1, and                          *)
(* Re(1 - w^n) >= 1 - |w|^n = 0 (LI_TERM_POS; this holds for every real g,   *)
(* also for g = 0, where w = -1). The orders are natural numbers. So every   *)
(* sum of the first statement has a real part that is not negative, and so   *)
(* has their limit, as the half-plane Re z >= 0 is closed                    *)
(* (CLOSED_HALFSPACE_RE_GE, LIM_IN_CLOSED_SET); the limit is the derivative  *)
(* of the statement divided by (n - 1)! > 0.                                 *)
(*                                                                           *)
(* The first number. For n = 1 the function is L itself, and its derivative  *)
(* at 1, the centre of the disc of LI_LOG_NEAR_1, is F(1) = xi'(1) / xi(1),  *)
(* the number of XI_LOGDERIV_AT_1 of Extras/zeta_at_zero.ml.                 *)
(*                                                                           *)
(* Lemmas:                                                                   *)
(*   LI_LOG_NEAR_1          clog(riemann_xi s) is holomorphic on a disc      *)
(*                          about 1, where xi is not 0, with the derivative  *)
(*                          xi'/xi                                           *)
(*   LI_LOG_DERIVATIVES     the (j + 1)-th derivative of clog(riemann_xi s)  *)
(*                          at 1 is the j-th derivative of xi'/xi at 1       *)
(*   LI_DERIVATIVE_POW_AT   the derivatives of s^m of every order            *)
(*   LI_LEIBNIZ             the n-th derivative of s^(n - 1) f(s) at 1, for  *)
(*                          f analytic at 1 and n >= 1                       *)
(*   LI_BINOMIAL            the sum over j = 1, ..., n of                    *)
(*                          binom(n,j) (-1)^(j - 1) x^j is 1 - (1 - x)^n     *)
(*   LI_TERM_POS            Re(1 - (1 - 1/rho)^n) >= 0 for rho = 1/2 + i g   *)
(*   LI_ZERO_SUMS           the sums of the statement as combinations of     *)
(*                          the sums of the m(g) / (1 - rho)^j, 1 <= j <= n  *)
(*                                                                           *)
(* Needs: Extras/xi_partial_fractions.ml (XI_LOGDERIV_DERIVATIVES,           *)
(* XI_ORDINATES_SYMMETRIC, XI_SUM_REFLECT), Extras/zero_pair_sums.ml         *)
(* (CM_ORDINATES_FINITE) and the file on HOL Light's library alone           *)
(* Extras/zeta_at_zero.ml (XI_LOGDERIV_AT_1). Of HOL Light, all in that      *)
(* load: Multivariate/zeta_functional_equation.ml (riemann_xi with           *)
(* HOLOMORPHIC_ON_RIEMANN_XI and RIEMANN_XI_1), Multivariate/cauchy.ml       *)
(* (HIGHER_COMPLEX_DERIVATIVE_MUL_AT,                                        *)
(* HIGHER_COMPLEX_DERIVATIVE_TRANSFORM_WITHIN_OPEN,                          *)
(* higher_complex_derivative_alt, HOLOMORPHIC_COMPLEX_DERIVATIVE),           *)
(* Multivariate/complex_ring.ml (COMPLEX_BINOMIAL_THEOREM),                  *)
(* Multivariate/transcendentals.ml (clog with HAS_COMPLEX_DERIVATIVE_CLOG),  *)
(* Multivariate/canal.ml (higher_complex_derivative with                     *)
(* HIGHER_COMPLEX_DERIVATIVE_1; analytic_on with ANALYTIC_AT_BALL and        *)
(* ANALYTIC_ON_POW; COMPLEX_DIFF_CHAIN_AT, HOLOMORPHIC_ON_DIV,               *)
(* LIM_COMPLEX_LMUL, CLOSED_HALFSPACE_RE_GE),                                *)
(* Multivariate/complex_algebra.ml (RE_VSUM, VSUM_COMPLEX_LMUL,              *)
(* COMPLEX_NORM_GE_RE_IM, COMPLEX_POW_NEG), Multivariate/topology.ml         *)
(* (at_posinfinity with LIM_VSUM, LIM_IN_CLOSED_SET and                      *)
(* TRIVIAL_LIMIT_AT_POSINFINITY), Multivariate/vectors.ml (VSUM_SWAP,        *)
(* VSUM_CLAUSES_LEFT, VSUM_EQ_NUMSEG), Library/binomial.ml (binom) and the   *)
(* core (FACT with FACT_NZ and FACT_LT; SUM_POS_LE).                         *)
(* Priority: complex.                                                        *)
(* ========================================================================= *)

type_invention_error := false;;
needs "Extras/xi_partial_fractions.ml";;
type_invention_error := false;;
needs "Extras/zero_pair_sums.ml";;
type_invention_error := false;;
needs "Multivariate/zeta_functional_equation.ml";;
type_invention_error := false;;
needs "Multivariate/cauchy.ml";;
type_invention_error := false;;
needs "Multivariate/complex_ring.ml";;
type_invention_error := false;;
needs "Multivariate/transcendentals.ml";;
type_invention_error := false;;
needs "Multivariate/canal.ml";;
type_invention_error := false;;
needs "Extras/zeta_at_zero.ml";;
prioritize_num();;
prioritize_complex();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* The logarithm of xi near 1. xi is continuous at 1 with xi(1) = 1/2        *)
(* (RIEMANN_XI_1), so there is a disc about 1 on which |xi(z) - 1/2| < 1/2.  *)
(* There Re xi(z) > 0, so that xi(z) is not 0 and the principal logarithm    *)
(* has the derivative 1 / xi(z) at xi(z) (HAS_COMPLEX_DERIVATIVE_CLOG): by   *)
(* the chain rule clog(riemann_xi s) has the derivative xi'(z) / xi(z) at z. *)
(* ------------------------------------------------------------------------- *)

let LI_LOG_NEAR_1 = prove
 (`?d. &0 < d /\
       (\s. clog(riemann_xi s)) holomorphic_on ball(Cx(&1),d) /\
       (!z. z IN ball(Cx(&1),d)
            ==> ~(riemann_xi z = Cx(&0)) /\
                complex_derivative (\s. clog(riemann_xi s)) z =
                complex_derivative riemann_xi z / riemann_xi z)`,
  SUBGOAL_THEN
   `!z. (riemann_xi has_complex_derivative complex_derivative riemann_xi z)
        (at z)`
  ASSUME_TAC THENL
   [MP_TAC HOLOMORPHIC_ON_RIEMANN_XI THEN
    SIMP_TAC[HOLOMORPHIC_ON_OPEN; OPEN_UNIV; IN_UNIV;
             GSYM complex_differentiable;
             HAS_COMPLEX_DERIVATIVE_DIFFERENTIABLE];
    ALL_TAC] THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP HAS_COMPLEX_DERIVATIVE_IMP_CONTINUOUS_AT o
    SPEC `Cx(&1)`) THEN
  REWRITE_TAC[continuous_at; RIEMANN_XI_1] THEN
  DISCH_THEN(MP_TAC o SPEC `&1 / &2`) THEN
  CONV_TAC REAL_RAT_REDUCE_CONV THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `d:real` THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `!z. z IN ball(Cx(&1),d) ==> &0 < Re(riemann_xi z)`
  ASSUME_TAC THENL
   [REWRITE_TAC[IN_BALL] THEN ONCE_REWRITE_TAC[DIST_SYM] THEN
    X_GEN_TAC `z:complex` THEN DISCH_THEN(ANTE_RES_THEN MP_TAC) THEN
    MP_TAC(SPEC `riemann_xi z - Cx(&1 / &2)` COMPLEX_NORM_GE_RE_IM) THEN
    REWRITE_TAC[dist; RE_SUB; RE_CX] THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!z. z IN ball(Cx(&1),d)
        ==> ((\s. clog(riemann_xi s)) has_complex_derivative
             complex_derivative riemann_xi z / riemann_xi z) (at z)`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN REWRITE_TAC[complex_div] THEN
    ONCE_REWRITE_TAC[COMPLEX_MUL_SYM] THEN
    MATCH_MP_TAC(REWRITE_RULE[o_DEF] COMPLEX_DIFF_CHAIN_AT) THEN
    ASM_SIMP_TAC[HAS_COMPLEX_DERIVATIVE_CLOG];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [SIMP_TAC[HOLOMORPHIC_ON_OPEN; OPEN_BALL] THEN ASM_MESON_TAC[];
    X_GEN_TAC `z:complex` THEN DISCH_TAC THEN CONJ_TAC THENL
     [ASM_MESON_TAC[RE_CX; REAL_LT_REFL];
      MATCH_MP_TAC HAS_COMPLEX_DERIVATIVE_DERIVATIVE THEN ASM_SIMP_TAC[]]]);;

(* ------------------------------------------------------------------------- *)
(* The derivatives of the logarithm at 1. The (j + 1)-th derivative of a     *)
(* function is the j-th derivative of its derivative                         *)
(* (higher_complex_derivative_alt). On the disc of LI_LOG_NEAR_1 the         *)
(* derivative of clog(riemann_xi s) is xi'/xi, and both functions are        *)
(* holomorphic there; so their derivatives of every order agree at 1         *)
(* (HIGHER_COMPLEX_DERIVATIVE_TRANSFORM_WITHIN_OPEN).                        *)
(* ------------------------------------------------------------------------- *)

let LI_LOG_DERIVATIVES = prove
 (`!j. higher_complex_derivative (SUC j) (\s. clog(riemann_xi s)) (Cx(&1)) =
       higher_complex_derivative j
         (\z. complex_derivative riemann_xi z / riemann_xi z) (Cx(&1))`,
  GEN_TAC THEN REWRITE_TAC[higher_complex_derivative_alt] THEN
  X_CHOOSE_THEN `d:real` STRIP_ASSUME_TAC LI_LOG_NEAR_1 THEN
  MATCH_MP_TAC HIGHER_COMPLEX_DERIVATIVE_TRANSFORM_WITHIN_OPEN THEN
  EXISTS_TAC `ball(Cx(&1),d)` THEN
  ASM_SIMP_TAC[OPEN_BALL; CENTRE_IN_BALL; HOLOMORPHIC_COMPLEX_DERIVATIVE] THEN
  MATCH_MP_TAC HOLOMORPHIC_ON_DIV THEN ASM_SIMP_TAC[] THEN
  CONJ_TAC THEN MATCH_MP_TAC HOLOMORPHIC_ON_SUBSET THEN
  EXISTS_TAC `(:complex)` THEN
  SIMP_TAC[ETA_AX; SUBSET_UNIV; HOLOMORPHIC_ON_RIEMANN_XI;
           HOLOMORPHIC_COMPLEX_DERIVATIVE; OPEN_UNIV]);;

(* ------------------------------------------------------------------------- *)
(* The derivatives of a power: the i-th derivative of s^m is                 *)
(* (m! / (m - i)!) s^(m - i) for i <= m and 0 for i > m. By induction on i.  *)
(* For i + 1 <= m the derivative of s^(m - i) is (m - i) s^(m - i - 1), and  *)
(* (m - i)! = (m - i) (m - i - 1)!; for i = m the i-th derivative is the     *)
(* constant m!, with the derivative 0; for i > m it is 0.                    *)
(* ------------------------------------------------------------------------- *)

let LI_DERIVATIVE_POW_AT = prove
 (`!m i z. higher_complex_derivative i (\s. s pow m) z =
           if i <= m then Cx(&(FACT m) / &(FACT(m - i))) * z pow (m - i)
           else Cx(&0)`,
  GEN_TAC THEN INDUCT_TAC THENL
   [REWRITE_TAC[higher_complex_derivative; LE_0; SUB_0] THEN
    SIMP_TAC[REAL_DIV_REFL; REAL_OF_NUM_EQ; FACT_NZ; COMPLEX_MUL_LID];
    ALL_TAC] THEN
  X_GEN_TAC `z:complex` THEN REWRITE_TAC[higher_complex_derivative] THEN
  MATCH_MP_TAC HAS_COMPLEX_DERIVATIVE_DERIVATIVE THEN
  SUBGOAL_THEN
   `higher_complex_derivative i (\s. s pow m) =
    \z. if i <= m then Cx(&(FACT m) / &(FACT(m - i))) * z pow (m - i)
        else Cx(&0)`
  SUBST1_TAC THENL [ASM_REWRITE_TAC[FUN_EQ_THM]; ALL_TAC] THEN
  ASM_CASES_TAC `SUC i <= m` THEN ASM_REWRITE_TAC[] THENL
   [FIRST_X_ASSUM(X_CHOOSE_THEN `d:num` SUBST_ALL_TAC o
      REWRITE_RULE[LE_EXISTS]) THEN
    REWRITE_TAC[ARITH_RULE
     `i <= SUC i + d /\ (SUC i + d) - i = SUC d /\ (SUC i + d) - SUC i = d`;
     FACT; GSYM REAL_OF_NUM_MUL] THEN
    COMPLEX_DIFF_TAC THEN
    REWRITE_TAC[SUC_SUB1; COMPLEX_MUL_RID; CX_DIV; CX_MUL] THEN
    MATCH_MP_TAC(COMPLEX_FIELD
     `~(a = Cx(&0)) /\ ~(b = Cx(&0))
      ==> c / (a * b) * a * w = c / b * w`) THEN
    REWRITE_TAC[CX_INJ; REAL_OF_NUM_EQ; FACT_NZ; NOT_SUC];
    ASM_CASES_TAC `i:num <= m` THEN
    ASM_REWRITE_TAC[HAS_COMPLEX_DERIVATIVE_CONST] THEN
    SUBGOAL_THEN `m - i = 0` SUBST1_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
    REWRITE_TAC[complex_pow; COMPLEX_MUL_RID; HAS_COMPLEX_DERIVATIVE_CONST]]);;

(* ------------------------------------------------------------------------- *)
(* Leibniz's rule at 1 for s^(n - 1) f(s), with f analytic at 1 and n >= 1.  *)
(* By HIGHER_COMPLEX_DERIVATIVE_MUL_AT the n-th derivative of the product    *)
(* f(s) s^(n - 1) at 1 is the sum over j = 0, ..., n of binom(n,j) f^(j)(1)  *)
(* times the (n - j)-th derivative of s^(n - 1) at 1. By                     *)
(* LI_DERIVATIVE_POW_AT that derivative is 0 for j = 0, as n > n - 1, and    *)
(* (n - 1)! / (j - 1)! for 1 <= j <= n, as n - 1 - (n - j) = j - 1.          *)
(* ------------------------------------------------------------------------- *)

let LI_LEIBNIZ = prove
 (`!f n. 1 <= n /\ f analytic_on {Cx(&1)}
         ==> higher_complex_derivative n (\s. s pow (n - 1) * f s) (Cx(&1)) =
             Cx(&(FACT(n - 1))) *
             vsum(1..n) (\j. Cx(&(binom(n,j))) / Cx(&(FACT(j - 1))) *
                             higher_complex_derivative j f (Cx(&1)))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `(\s. s pow (n - 1) * f s) = (\w. f w * (\s. s pow (n - 1)) w)`
  SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM] THEN GEN_TAC THEN
    MATCH_ACCEPT_TAC COMPLEX_MUL_SYM;
    ALL_TAC] THEN
  W(MP_TAC o PART_MATCH (lhand o rand) HIGHER_COMPLEX_DERIVATIVE_MUL_AT o
    lhand o snd) THEN
  ASM_SIMP_TAC[ANALYTIC_ON_POW; ANALYTIC_ON_ID] THEN
  DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[LI_DERIVATIVE_POW_AT; COMPLEX_POW_ONE; COMPLEX_MUL_RID] THEN
  SIMP_TAC[VSUM_CLAUSES_LEFT; LE_0; ADD_CLAUSES; SUB_0] THEN
  ASM_SIMP_TAC[ARITH_RULE `1 <= n ==> ~(n <= n - 1)`; COMPLEX_MUL_RZERO;
               COMPLEX_ADD_LID; GSYM VSUM_COMPLEX_LMUL; FINITE_NUMSEG] THEN
  MATCH_MP_TAC VSUM_EQ_NUMSEG THEN X_GEN_TAC `j:num` THEN STRIP_TAC THEN
  ASM_SIMP_TAC[ARITH_RULE
   `1 <= j /\ j <= n ==> n - j <= n - 1 /\ n - 1 - (n - j) = j - 1`] THEN
  REWRITE_TAC[CX_DIV; complex_div] THEN CONV_TAC COMPLEX_RING);;

(* ------------------------------------------------------------------------- *)
(* The binomial theorem for (1 - x)^n = (-x + 1)^n, without the term of      *)
(* j = 0, which is 1: the sum over j = 1, ..., n of binom(n,j) (-x)^j is     *)
(* (1 - x)^n - 1. The statement has both sides with the opposite sign.       *)
(* ------------------------------------------------------------------------- *)

let LI_BINOMIAL = prove
 (`!n x. vsum(1..n) (\j. Cx(&(binom(n,j))) * --((--x) pow j)) =
         Cx(&1) - (Cx(&1) - x) pow n`,
  REPEAT GEN_TAC THEN
  MP_TAC(SPECL [`n:num`; `--x:complex`; `Cx(&1)`]
    COMPLEX_BINOMIAL_THEOREM) THEN
  SIMP_TAC[VSUM_CLAUSES_LEFT; LE_0; binom; complex_pow; COMPLEX_POW_ONE;
           COMPLEX_MUL_RID; COMPLEX_MUL_LID; ADD_CLAUSES] THEN
  REWRITE_TAC[COMPLEX_MUL_RNEG; VSUM_NEG;
              COMPLEX_RING `--x + Cx(&1) = Cx(&1) - x`] THEN
  DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[COMPLEX_RING `Cx(&1) - (Cx(&1) + b) = --b`]);;

(* ------------------------------------------------------------------------- *)
(* The terms of Li's sums have real parts that are not negative. Let         *)
(* rho = 1/2 + i g with a real number g. Then rho is not 0, and              *)
(* |rho - 1| = |rho|, both being the square root of 1/4 + g^2. So            *)
(* w = 1 - 1/rho = (rho - 1) / rho has |w| = 1, and Re(w^n) <= |w|^n = 1.    *)
(* ------------------------------------------------------------------------- *)

let LI_TERM_POS = prove
 (`!g n. &0 <= Re(Cx(&1) - (Cx(&1) - inv(Cx(&1 / &2) + ii * Cx g)) pow n)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[RE_SUB; RE_CX; REAL_SUB_LE] THEN
  SUBGOAL_THEN `~(Cx(&1 / &2) + ii * Cx g = Cx(&0))` ASSUME_TAC THENL
   [DISCH_THEN(MP_TAC o AP_TERM `Re`) THEN
    REWRITE_TAC[RE_ADD; RE_CX; RE_MUL_II; IM_CX] THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `norm(Cx(&1) - inv(Cx(&1 / &2) + ii * Cx g)) = &1`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[COMPLEX_FIELD
     `~(r = Cx(&0)) ==> Cx(&1) - inv r = (r - Cx(&1)) / r`] THEN
    REWRITE_TAC[COMPLEX_NORM_DIV] THEN
    SUBGOAL_THEN
     `norm((Cx(&1 / &2) + ii * Cx g) - Cx(&1)) =
      norm(Cx(&1 / &2) + ii * Cx g)`
    SUBST1_TAC THENL
     [REWRITE_TAC[complex_norm; RE_SUB; IM_SUB; RE_ADD; IM_ADD; RE_CX; IM_CX;
                  RE_MUL_II; IM_MUL_II] THEN
      AP_TERM_TAC THEN REAL_ARITH_TAC;
      MATCH_MP_TAC REAL_DIV_REFL THEN ASM_REWRITE_TAC[COMPLEX_NORM_ZERO]];
    ALL_TAC] THEN
  MP_TAC(SPEC `(Cx(&1) - inv(Cx(&1 / &2) + ii * Cx g)) pow n`
    COMPLEX_NORM_GE_RE_IM) THEN
  ASM_REWRITE_TAC[COMPLEX_NORM_POW; REAL_POW_ONE] THEN REAL_ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* The sums of Li's numbers as combinations of the sums of the               *)
(* m(g) / (1 - rho)^j, j = 1, ..., n, over the same ordinates. The set of    *)
(* the ordinates g with |g| <= t is finite (CM_ORDINATES_FINITE) and goes    *)
(* into itself under g -> -g, so that a sum of h(g) over it is the sum of    *)
(* h(-g) (XI_SUM_REFLECT). Let h(g) = m(g) (1 - (1 - 1/rho)^n). As           *)
(* m(-g) = m(g) (XI_ORDINATES_SYMMETRIC) and 1/2 + i (-g) = 1 - rho,         *)
(* h(-g) = m(g) (1 - (1 - x)^n) with x = 1 / (1 - rho). By LI_BINOMIAL this  *)
(* is the sum over j = 1, ..., n of m(g) binom(n,j) (-1)^(j - 1) x^j, and    *)
(* the two finite sums are exchanged (VSUM_SWAP). In the statement           *)
(* (-1)^(j - 1) is written as --((--Cx(&1)) pow j).                          *)
(* ------------------------------------------------------------------------- *)

let LI_ZERO_SUMS = prove
 (`!n t. vsum {g | abs g <= t /\
                   riemann_zeta(Cx(&1 / &2) + ii * Cx g) = Cx(&0)}
              (\g. Cx(&(minimal k.
                          ~(higher_complex_derivative k riemann_zeta
                              (Cx(&1 / &2) + ii * Cx g) = Cx(&0)))) *
                   (Cx(&1) -
                    (Cx(&1) - inv(Cx(&1 / &2) + ii * Cx g)) pow n)) =
         vsum(1..n)
           (\j. Cx(&(binom(n,j))) * --((--Cx(&1)) pow j) *
                vsum {g | abs g <= t /\
                          riemann_zeta(Cx(&1 / &2) + ii * Cx g) = Cx(&0)}
                     (\g. Cx(&(minimal k.
                                 ~(higher_complex_derivative k riemann_zeta
                                     (Cx(&1 / &2) + ii * Cx g) = Cx(&0)))) /
                          (Cx(&1) - (Cx(&1 / &2) + ii * Cx g)) pow j))`,
  REPEAT GEN_TAC THEN
  SIMP_TAC[GSYM VSUM_COMPLEX_LMUL; CM_ORDINATES_FINITE] THEN
  W(MP_TAC o PART_MATCH (lhand o rand) VSUM_SWAP o rand o snd) THEN
  REWRITE_TAC[CM_ORDINATES_FINITE; FINITE_NUMSEG] THEN
  DISCH_THEN SUBST1_TAC THEN
  GEN_REWRITE_TAC LAND_CONV [GSYM XI_SUM_REFLECT] THEN
  MATCH_MP_TAC VSUM_EQ THEN X_GEN_TAC `g:real` THEN DISCH_TAC THEN
  REWRITE_TAC[XI_ORDINATES_SYMMETRIC; CX_NEG] THEN
  REWRITE_TAC[COMPLEX_RING
   `Cx(&1 / &2) + ii * --z = Cx(&1) - (Cx(&1 / &2) + ii * z)`] THEN
  REWRITE_TAC[GSYM LI_BINOMIAL] THEN
  SIMP_TAC[GSYM VSUM_COMPLEX_LMUL; FINITE_NUMSEG] THEN
  MATCH_MP_TAC VSUM_EQ_NUMSEG THEN X_GEN_TAC `j:num` THEN STRIP_TAC THEN
  REWRITE_TAC[COMPLEX_POW_NEG; COMPLEX_POW_ONE; COMPLEX_POW_INV;
              complex_div] THEN
  COND_CASES_TAC THEN CONV_TAC COMPLEX_RING);;

(* ------------------------------------------------------------------------- *)
(* Li's numbers as sums over the zeros. The function clog(riemann_xi s) is   *)
(* analytic at 1 (LI_LOG_NEAR_1), so by LI_LEIBNIZ the limit of the          *)
(* statement is the sum over j = 1, ..., n of binom(n,j) / (j - 1)! times    *)
(* the j-th derivative of clog(riemann_xi s) at 1; and by LI_ZERO_SUMS the   *)
(* sums of the statement are combinations of the sums of the                 *)
(* m(g) / (1 - rho)^j. So it is enough to find the limit for each j          *)
(* (LIM_VSUM). Let j = k + 1. The j-th derivative of the logarithm at 1 is   *)
(* the k-th derivative of xi'/xi at 1 (LI_LOG_DERIVATIVES), and by           *)
(* XI_LOGDERIV_DERIVATIVES at s = 1, where xi is 1/2 and not 0, the sums of  *)
(* the m(g) / (1 - rho)^(k + 1) tend to (-1)^k / k! times that derivative;   *)
(* and (-1)^k (-1)^k = 1.                                                    *)
(* ------------------------------------------------------------------------- *)

let LI_NUMBERS_ZEROS = prove
 (`!n. 1 <= n
       ==> ((\T. vsum {g | abs g <= T /\
                           riemann_zeta(Cx(&1 / &2) + ii * Cx g) = Cx(&0)}
                      (\g. Cx(&(minimal k.
                                  ~(higher_complex_derivative k riemann_zeta
                                      (Cx(&1 / &2) + ii * Cx g) = Cx(&0)))) *
                           (Cx(&1) -
                            (Cx(&1) - inv(Cx(&1 / &2) + ii * Cx g)) pow n)))
            --> higher_complex_derivative n
                  (\s. s pow (n - 1) * clog(riemann_xi s)) (Cx(&1)) /
                Cx(&(FACT(n - 1))))
           at_posinfinity`,
  X_GEN_TAC `n:num` THEN DISCH_TAC THEN
  SUBGOAL_THEN `(\s. clog(riemann_xi s)) analytic_on {Cx(&1)}` ASSUME_TAC THENL
   [REWRITE_TAC[ANALYTIC_AT_BALL] THEN MESON_TAC[LI_LOG_NEAR_1]; ALL_TAC] THEN
  ASM_SIMP_TAC[LI_LEIBNIZ] THEN
  SIMP_TAC[COMPLEX_FIELD `~(c = Cx(&0)) ==> (c * x) / c = x`; CX_INJ;
           REAL_OF_NUM_EQ; FACT_NZ] THEN
  REWRITE_TAC[LI_ZERO_SUMS] THEN MATCH_MP_TAC LIM_VSUM THEN
  REWRITE_TAC[FINITE_NUMSEG; IN_NUMSEG] THEN X_GEN_TAC `j:num` THEN
  DISJ_CASES_THEN2 SUBST1_TAC (X_CHOOSE_THEN `k:num` SUBST1_TAC)
   (SPEC `j:num` num_CASES) THEN
  REWRITE_TAC[ARITH_RULE `~(1 <= 0)`] THEN STRIP_TAC THEN
  REWRITE_TAC[SUC_SUB1; LI_LOG_DERIVATIVES] THEN REWRITE_TAC[ADD1] THEN
  MP_TAC(SPECL [`k:num`; `Cx(&1)`] XI_LOGDERIV_DERIVATIVES) THEN
  REWRITE_TAC[RIEMANN_XI_1; CX_INJ] THEN CONV_TAC REAL_RAT_REDUCE_CONV THEN
  DISCH_THEN(MP_TAC o
    SPEC `Cx(&(binom(n,k + 1))) * --((--Cx(&1)) pow (k + 1))` o
    MATCH_MP LIM_COMPLEX_LMUL) THEN
  REWRITE_TAC[GSYM COMPLEX_MUL_ASSOC] THEN
  MATCH_MP_TAC EQ_IMP THEN AP_THM_TAC THEN AP_TERM_TAC THEN
  MP_TAC(SPECL [`--Cx(&1)`; `--Cx(&1)`; `k:num`] COMPLEX_POW_MUL) THEN
  REWRITE_TAC[COMPLEX_RING `--Cx(&1) * --Cx(&1) = Cx(&1)`; COMPLEX_POW_ONE;
              COMPLEX_POW_ADD; COMPLEX_POW_1; complex_div] THEN
  CONV_TAC COMPLEX_RING);;

(* ------------------------------------------------------------------------- *)
(* Li's criterion, in the direction from the Riemann hypothesis. The sums of *)
(* LI_NUMBERS_ZEROS have real parts that are not negative: the real part of  *)
(* a finite sum is the sum of the real parts (RE_VSUM), the orders are       *)
(* natural numbers, and the terms are those of LI_TERM_POS. The half-plane   *)
(* Re z >= 0 is closed, so the limit of the sums lies in it                  *)
(* (LIM_IN_CLOSED_SET), and the limit is the derivative of the statement     *)
(* divided by (n - 1)! > 0.                                                  *)
(* ------------------------------------------------------------------------- *)

let LI_CRITERION = prove
 (`!n. 1 <= n
       ==> &0 <= Re(higher_complex_derivative n
                     (\s. s pow (n - 1) * clog(riemann_xi s)) (Cx(&1)))`,
  GEN_TAC THEN DISCH_TAC THEN
  MP_TAC(SPEC `n:num` LI_NUMBERS_ZEROS) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SPEC `{z | Re z >= &0}` o MATCH_MP
   (ONCE_REWRITE_RULE[IMP_CONJ_ALT]
     (REWRITE_RULE[CONJ_ASSOC] LIM_IN_CLOSED_SET))) THEN
  REWRITE_TAC[CLOSED_HALFSPACE_RE_GE; TRIVIAL_LIMIT_AT_POSINFINITY;
              IN_ELIM_THM; real_ge; RE_DIV_CX] THEN
  SIMP_TAC[REAL_LE_RDIV_EQ; REAL_OF_NUM_LT; FACT_LT; REAL_MUL_LZERO] THEN
  DISCH_THEN MATCH_MP_TAC THEN MATCH_MP_TAC ALWAYS_EVENTUALLY THEN
  X_GEN_TAC `t:real` THEN REWRITE_TAC[] THEN
  SIMP_TAC[RE_VSUM; CM_ORDINATES_FINITE] THEN MATCH_MP_TAC SUM_POS_LE THEN
  REWRITE_TAC[CM_ORDINATES_FINITE; RE_MUL_CX] THEN REPEAT STRIP_TAC THEN
  MATCH_MP_TAC REAL_LE_MUL THEN REWRITE_TAC[REAL_POS; LI_TERM_POS]);;

(* ------------------------------------------------------------------------- *)
(* The first of Li's numbers. For n = 1 the power s^(n - 1) is 1, and the    *)
(* first derivative of clog(riemann_xi s) at 1 is xi'(1) / xi(1), as 1 is    *)
(* the centre of the disc of LI_LOG_NEAR_1. Its value is XI_LOGDERIV_AT_1 of *)
(* Extras/zeta_at_zero.ml.                                                   *)
(* ------------------------------------------------------------------------- *)

let LI_NUMBER_ONE = prove
 (`higher_complex_derivative 1 (\s. s pow (1 - 1) * clog(riemann_xi s))
     (Cx(&1)) =
   Cx(&1 + euler_mascheroni / &2 - log(&4 * pi) / &2)`,
  X_CHOOSE_THEN `d:real` STRIP_ASSUME_TAC LI_LOG_NEAR_1 THEN
  CONV_TAC NUM_REDUCE_CONV THEN
  REWRITE_TAC[HIGHER_COMPLEX_DERIVATIVE_1; complex_pow; COMPLEX_MUL_LID] THEN
  ASM_SIMP_TAC[CENTRE_IN_BALL; XI_LOGDERIV_AT_1]);;

prioritize_real();;
prioritize_num();;
