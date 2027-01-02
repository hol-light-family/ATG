(* ========================================================================= *)
(* The sum of 1/|rho|^2 over the zeros rho of the zeta function is           *)
(* 2 + gamma - log(4 pi), where gamma is Euler's constant; and the value     *)
(* 1 + gamma/2 - log(4 pi)/2 of xi'/xi at 1, for Riemann's function xi.      *)
(*                                                                           *)
(*   ZETA_ZEROS_INVERSE_SQUARES                                              *)
(*     |- ((\T. sum {g | abs g <= T /\                                       *)
(*                       riemann_zeta(Cx(&1 / &2) + ii * Cx g) = Cx(&0)}     *)
(*                  (\g. &(minimal k.                                        *)
(*                           ~(higher_complex_derivative k riemann_zeta      *)
(*                               (Cx(&1 / &2) + ii * Cx g) = Cx(&0))) /      *)
(*                       norm(Cx(&1 / &2) + ii * Cx g) pow 2))               *)
(*         ---> &2 + euler_mascheroni - log(&4 * pi)) at_posinfinity         *)
(*   ZIS_XI_LOGDERIV_AT_1                                                    *)
(*     |- complex_derivative riemann_xi (Cx(&1)) / riemann_xi(Cx(&1)) =      *)
(*        Cx(&1 + euler_mascheroni / &2 - log(&4 * pi) / &2)                 *)
(*                                                                           *)
(* In the usual notation: let g run through the real numbers with            *)
(* zeta(1/2 + i g) = 0, let rho = 1/2 + i g, let m(g) be the order of that   *)
(* zero, and let gamma = 0.5772... be Euler's constant. Then, as T tends to  *)
(* infinity, the sum of m(g) / |rho|^2 over the g with |g| <= T tends to     *)
(*   2 + gamma - log(4 pi) = 0.0461914...:                                   *)
(* this is the sum of 1/|rho|^2 over all the zeros, each taken as often as   *)
(* its order says. And for Riemann's function xi                             *)
(*   xi'(1)/xi(1) = 1 + gamma/2 - log(4 pi)/2 = 0.0230957...,                *)
(* the first of Li's numbers (see Extras/li_criterion.ml). The decimals are  *)
(* remarks: no numerical value is proved. The first statement is the second  *)
(* with the partial fractions of xi'/xi: the sums of the m(g) / (s - rho)    *)
(* over |g| <= T tend to xi'(s)/xi(s) (XI_PARTIAL_FRACTIONS of               *)
(* Extras/xi_partial_fractions.ml), and at s = 1 the real part of            *)
(* m / (1 - rho) is (m/2) / |rho|^2. In the partial fractions the symmetric  *)
(* cut |g| <= T matters; here the terms are positive, and the limit is the   *)
(* sum in any order.                                                         *)
(*                                                                           *)
(* The statements have no hypothesis. The first is a consequence of the      *)
(* Riemann hypothesis, which is a theorem of this repository                 *)
(* (RH/riemann_hypothesis.ml), and the hypothesis enters twice: the partial  *)
(* fractions of xi'/xi are a sum over the zeros on the line, which by the    *)
(* hypothesis are all the zeros of xi, and 1 - rho is the conjugate of rho   *)
(* when Re rho = 1/2, so that rho (1 - rho) = |rho|^2. Classically, and      *)
(* without hypothesis, the sum of 1/(rho (1 - rho)) over the zeros of the    *)
(* critical strip is 2 + gamma - log(4 pi): this follows from the product    *)
(* of J. Hadamard (1893) for xi and the value B = -gamma/2 - 1 + log(4 pi)/2 *)
(* of its constant, which is -xi'(1)/xi(1); see H. Davenport,                *)
(* Multiplicative number theory. What is proved here is the form of that     *)
(* statement for the zeros on the line. The value of xi'(1)/xi(1) does not   *)
(* depend on the hypothesis; its proof here cites lemmas of files that read  *)
(* the proof of the hypothesis. If the zeros are simple, the sum is also     *)
(* the value that the classical theory gives for a mean of                   *)
(* (psi(x) - x)^2 / x in the theorem of H. Cramer                            *)
(* (Extras/cramer_mean_value.ml has the bound; that value is proved neither  *)
(* there nor here). NOT proved here: the statement for the zeros of the      *)
(* strip without the hypothesis, the other sums over the zeros (the sums of  *)
(* 1/rho^k for k >= 2), anything for L-functions. In the statements:         *)
(*                                                                           *)
(* - riemann_zeta is the zeta function of Multivariate/zeta.ml of HOL Light  *)
(*   and riemann_xi the function xi of                                       *)
(*   Multivariate/zeta_functional_equation.ml: xi is entire,                 *)
(*   xi(s) = (s (s - 1)/2) pi^(-s/2) Gamma(s/2) zeta(s) for Re s > 0,        *)
(*   s /= 1, and xi(1) = 1/2 (RIEMANN_XI_1). riemann_zeta is used on the     *)
(*   critical line only.                                                     *)
(* - minimal k. ~(higher_complex_derivative k riemann_zeta z = Cx(&0)) is    *)
(*   the order m of the zero z of zeta: the least k whose k-th derivative    *)
(*   does not vanish at z. & embeds the natural numbers in the real numbers. *)
(* - The set of the g with abs g <= T is finite (CM_ORDINATES_FINITE of      *)
(*   Extras/zero_pair_sums.ml), sum is the sum over a finite set, and        *)
(*   (f ---> l) at_posinfinity says that the real function f tends to l at   *)
(*   infinity.                                                               *)
(* - euler_mascheroni is Euler's constant of Multivariate/gamma.ml, log the  *)
(*   natural logarithm, norm the absolute value of a complex number, Cx      *)
(*   embeds the real numbers in the complex numbers, ii is the imaginary     *)
(*   unit, and complex_derivative f z is the derivative of f at z.           *)
(*                                                                           *)
(* The route.                                                                *)
(* (a) Z(s) = (s - 1) zeta(s), continued by Z(1) = 1, is the entire function *)
(*     rh_zeta_continuation of RH/rh_rational.ml:                            *)
(*     Z(s) = (s - 1) h(s) + 1 with h(s) = zeta(s) - 1/(s - 1). The function *)
(*     h is entire (HOLOMORPHIC_ON_RIEMANN_ZETA_MINUS_POLE of the library)   *)
(*     and h(1) = gamma (RIEMANN_ZETA_1: the library gives riemann_zeta the  *)
(*     value gamma at its pole, and inv(Cx(&0)) = Cx(&0)). So the difference *)
(*     quotient (Z(s) - Z(1)) / (s - 1) = h(s) tends to gamma at 1:          *)
(*     Z'(1) = gamma (ZIS_CONTINUATION_DERIV_1).                             *)
(* (b) xi = exp(A) Z in the half-plane Re s > 0, where                       *)
(*     A(s) = log(s/2) - (s/2) log pi + log Gamma(s/2) is rvm_gamma_log of   *)
(*     Extras/zero_counting.ml (RVM_XI_FACTOR, RVM_GAMMA_LOG_EXP). So        *)
(*     xi'/xi(1) = A'(1) + Z'(1)/Z(1) (VK_LOG_DERIVATIVE_MUL of              *)
(*     Extras/von_koch_disc.ml), and                                         *)
(*     A'(1) = 1 - log(pi)/2 + psi(1/2)/2 with the digamma function          *)
(*     psi = Gamma'/Gamma (LF_GAMMA_LOG_DERIV of                             *)
(*     Extras/zeta_logderiv_reflection.ml), psi(1/2) = -gamma - 2 log 2      *)
(*     (DIGAMMA_HALF of Extras/digamma_values.ml). With                      *)
(*     log(4 pi) = 2 log 2 + log pi:                                         *)
(*     xi'/xi(1) = 1 + gamma/2 - log(4 pi)/2 (ZIS_XI_LOGDERIV_AT_1).         *)
(* (c) XI_PARTIAL_FRACTIONS at s = 1, where xi(1) = 1/2 is not 0: the sums   *)
(*     of m(g) / (1 - rho) over |g| <= T tend to xi'/xi(1). Their real       *)
(*     parts tend to its real part; and 1 - rho is the conjugate of rho, so  *)
(*     1/(1 - rho) = rho / |rho|^2 has the real part (1/2) / |rho|^2. Twice  *)
(*     the real parts are the sums of the theorem.                           *)
(*                                                                           *)
(* Lemma:                                                                    *)
(*   ZIS_CONTINUATION_DERIV_1  the derivative of (s - 1) zeta(s) at 1 is     *)
(*                             Euler's constant                              *)
(*                                                                           *)
(* Needs: Extras/xi_partial_fractions.ml (XI_PARTIAL_FRACTIONS),             *)
(* Extras/zeta_logderiv_reflection.ml (LF_GAMMA_LOG_DERIV),                  *)
(* Extras/zero_pair_sums.ml (CM_ORDINATES_FINITE), Extras/zero_counting.ml   *)
(* (rvm_gamma_log, RVM_XI_FACTOR, RVM_GAMMA_LOG_EXP,                         *)
(* RVM_GAMMA_LOG_HOLOMORPHIC), RH/rh_primes_zeta.ml                          *)
(* (RH_PRIMES_ZETA_XI_HOLOMORPHIC), RH/rh_rational.ml                        *)
(* (rh_zeta_continuation); of HOL Light Multivariate/zeta.ml                 *)
(* (HOLOMORPHIC_ON_RIEMANN_ZETA_MINUS_POLE, RIEMANN_ZETA_1),                 *)
(* Multivariate/zeta_functional_equation.ml (RIEMANN_XI_1) and               *)
(* Multivariate/cauchy.ml; and the two files on HOL Light's library alone    *)
(* Extras/von_koch_disc.ml (VK_LOG_DERIVATIVE_MUL) and                       *)
(* Extras/digamma_values.ml (DIGAMMA_HALF). Of the files that these read,    *)
(* the proofs cite Multivariate/realanalysis.ml (REALLIM_RE, REALLIM_LMUL),  *)
(* Multivariate/canal.ml (HAS_COMPLEX_DERIVATIVE_AT, COMPLEX_DIFF_CHAIN_AT,  *)
(* HOLOMORPHIC_ON_IMP_DIFFERENTIABLE_AT), Multivariate/complex_algebra.ml    *)
(* (COMPLEX_INV_CNJ, RE_VSUM) and Multivariate/transcendentals.ml (LOG_MUL,  *)
(* LOG_POW).                                                                 *)
(* Priority: complex.                                                        *)
(* ========================================================================= *)

type_invention_error := false;;
needs "Extras/xi_partial_fractions.ml";;
type_invention_error := false;;
needs "Extras/zeta_logderiv_reflection.ml";;
type_invention_error := false;;
needs "Extras/zero_pair_sums.ml";;
type_invention_error := false;;
needs "Extras/zero_counting.ml";;
type_invention_error := false;;
needs "RH/rh_primes_zeta.ml";;
type_invention_error := false;;
needs "RH/rh_rational.ml";;
type_invention_error := false;;
needs "Multivariate/cauchy.ml";;
type_invention_error := false;;
needs "Multivariate/zeta.ml";;
type_invention_error := false;;
needs "Multivariate/zeta_functional_equation.ml";;
type_invention_error := false;;
needs "Extras/von_koch_disc.ml";;
type_invention_error := false;;
needs "Extras/digamma_values.ml";;
prioritize_num();;
prioritize_complex();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* The derivative of Z(s) = (s - 1) zeta(s) at 1: step (a). For s other      *)
(* than 1 (and than 0, a point that LIM_TRANSFORM_AWAY_AT asks for) the      *)
(* difference quotient of Z at 1 is h(s) = zeta(s) - 1/(s - 1), which is     *)
(* continuous at 1 with the value riemann_zeta(Cx(&1)) - inv(Cx(&0)).        *)
(* ------------------------------------------------------------------------- *)

let ZIS_CONTINUATION_DERIV_1 = prove
 (`complex_derivative rh_zeta_continuation (Cx(&1)) = Cx euler_mascheroni`,
  MATCH_MP_TAC HAS_COMPLEX_DERIVATIVE_DERIVATIVE THEN
  REWRITE_TAC[HAS_COMPLEX_DERIVATIVE_AT] THEN
  MATCH_MP_TAC LIM_TRANSFORM_AWAY_AT THEN
  MAP_EVERY EXISTS_TAC
   [`\s. riemann_zeta s - inv(s - Cx(&1))`; `Cx(&0)`] THEN
  REWRITE_TAC[rh_zeta_continuation; CX_INJ; COMPLEX_SUB_REFL;
              COMPLEX_MUL_LZERO; COMPLEX_ADD_LID] THEN
  CONJ_TAC THENL [CONV_TAC REAL_RAT_REDUCE_CONV; ALL_TAC] THEN
  CONJ_TAC THENL [CONV_TAC COMPLEX_FIELD; ALL_TAC] THEN
  MP_TAC(ISPECL [`\s. riemann_zeta s - inv(s - Cx(&1))`; `(:complex)`]
    CONTINUOUS_ON_EQ_CONTINUOUS_AT) THEN
  SIMP_TAC[OPEN_UNIV; IN_UNIV; HOLOMORPHIC_ON_IMP_CONTINUOUS_ON;
           HOLOMORPHIC_ON_RIEMANN_ZETA_MINUS_POLE] THEN
  DISCH_THEN(MP_TAC o SPEC `Cx(&1)`) THEN
  REWRITE_TAC[CONTINUOUS_AT; RIEMANN_ZETA_1; COMPLEX_SUB_REFL;
              COMPLEX_INV_0; COMPLEX_SUB_RZERO]);;

(* ------------------------------------------------------------------------- *)
(* xi'/xi at 1: step (b). VK_LOG_DERIVATIVE_MUL with f = xi, b = exp(A),     *)
(* g = Z on the open half-plane Re s > 0; b has the derivative b A' by the   *)
(* chain rule, Z(1) = 1, and then the values of Z'(1), A'(1) and psi(1/2).   *)
(* ------------------------------------------------------------------------- *)

let ZIS_XI_LOGDERIV_AT_1 = prove
 (`complex_derivative riemann_xi (Cx(&1)) / riemann_xi(Cx(&1)) =
   Cx(&1 + euler_mascheroni / &2 - log(&4 * pi) / &2)`,
  MP_TAC(ISPECL
   [`riemann_xi`; `\s. cexp(rvm_gamma_log s)`; `rh_zeta_continuation`;
    `{s | Re s > &0}`; `complex_derivative rvm_gamma_log (Cx(&1))`;
    `Cx(&1)`] VK_LOG_DERIVATIVE_MUL) THEN
  REWRITE_TAC[OPEN_HALFSPACE_RE_GT; IN_ELIM_THM; real_gt; CEXP_NZ; RE_CX;
              REAL_LT_01] THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [SIMP_TAC[RVM_XI_FACTOR; RVM_GAMMA_LOG_EXP; COMPLEX_MUL_ASSOC];
      MP_TAC(ISPECL
       [`rvm_gamma_log`; `cexp`; `complex_derivative rvm_gamma_log (Cx(&1))`;
        `cexp(rvm_gamma_log(Cx(&1)))`; `Cx(&1)`] COMPLEX_DIFF_CHAIN_AT) THEN
      REWRITE_TAC[o_DEF; HAS_COMPLEX_DERIVATIVE_CEXP;
                  HAS_COMPLEX_DERIVATIVE_DIFFERENTIABLE] THEN
      DISCH_THEN MATCH_MP_TAC THEN
      MATCH_MP_TAC HOLOMORPHIC_ON_IMP_DIFFERENTIABLE_AT THEN
      EXISTS_TAC `{s | Re s > &0}` THEN
      REWRITE_TAC[RVM_GAMMA_LOG_HOLOMORPHIC; OPEN_HALFSPACE_RE_GT;
                  IN_ELIM_THM; real_gt; RE_CX; REAL_LT_01];
      MATCH_MP_TAC HOLOMORPHIC_ON_IMP_DIFFERENTIABLE_AT THEN
      EXISTS_TAC `(:complex)` THEN
      REWRITE_TAC[RH_PRIMES_ZETA_XI_HOLOMORPHIC; OPEN_UNIV; IN_UNIV];
      REWRITE_TAC[rh_zeta_continuation; COMPLEX_SUB_REFL; COMPLEX_MUL_LZERO;
                  COMPLEX_ADD_LID; CX_INJ] THEN
      CONV_TAC REAL_RAT_REDUCE_CONV];
    DISCH_THEN(SUBST1_TAC o CONJUNCT2)] THEN
  REWRITE_TAC[ZIS_CONTINUATION_DERIV_1; rh_zeta_continuation;
              COMPLEX_SUB_REFL; COMPLEX_MUL_LZERO; COMPLEX_ADD_LID;
              COMPLEX_DIV_1] THEN
  SIMP_TAC[LF_GAMMA_LOG_DERIV; RE_CX; REAL_LT_01] THEN
  REWRITE_TAC[GSYM CX_DIV; DIGAMMA_HALF] THEN
  SUBGOAL_THEN `log(&4 * pi) = &2 * log(&2) + log pi` SUBST1_TAC THENL
   [SUBST1_TAC(REAL_ARITH `&4 = &2 pow 2`) THEN
    SIMP_TAC[LOG_MUL; LOG_POW; PI_POS; REAL_POW_LT; REAL_ARITH `&0 < &2`];
    REWRITE_TAC[CX_ADD; CX_SUB; CX_DIV; CX_MUL; COMPLEX_INV_1] THEN
    CONV_TAC COMPLEX_FIELD]);;

(* ------------------------------------------------------------------------- *)
(* The sum of 1/|rho|^2: step (c). REALLIM_RE and REALLIM_LMUL turn the      *)
(* limit of XI_PARTIAL_FRACTIONS at s = 1 into the limit of twice the real   *)
(* parts, RE_VSUM takes the real part into the finite sum, and for every     *)
(* real g and m                                                              *)
(*   2 Re(m / (1 - rho)) = m / |rho|^2,   rho = 1/2 + i g,                   *)
(* as 1 - rho = cnj rho and inv(cnj rho) = rho / |rho|^2 (COMPLEX_INV_CNJ).  *)
(* ------------------------------------------------------------------------- *)

let ZETA_ZEROS_INVERSE_SQUARES = prove
 (`((\T. sum {g | abs g <= T /\
                  riemann_zeta(Cx(&1 / &2) + ii * Cx g) = Cx(&0)}
             (\g. &(minimal k.
                      ~(higher_complex_derivative k riemann_zeta
                          (Cx(&1 / &2) + ii * Cx g) = Cx(&0))) /
                  norm(Cx(&1 / &2) + ii * Cx g) pow 2))
    ---> &2 + euler_mascheroni - log(&4 * pi)) at_posinfinity`,
  MP_TAC(SPEC `Cx(&1)` XI_PARTIAL_FRACTIONS) THEN
  REWRITE_TAC[ZIS_XI_LOGDERIV_AT_1; RIEMANN_XI_1; CX_INJ] THEN
  CONV_TAC REAL_RAT_REDUCE_CONV THEN REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SPEC `&2:real` o MATCH_MP REALLIM_LMUL o
    MATCH_MP REALLIM_RE) THEN
  REWRITE_TAC[o_DEF; RE_CX] THEN
  MATCH_MP_TAC EQ_IMP THEN AP_THM_TAC THEN BINOP_TAC THENL
   [ALL_TAC; REAL_ARITH_TAC] THEN
  REWRITE_TAC[FUN_EQ_THM] THEN X_GEN_TAC `t:real` THEN
  SIMP_TAC[RE_VSUM; CM_ORDINATES_FINITE; GSYM SUM_LMUL] THEN
  MATCH_MP_TAC SUM_EQ THEN X_GEN_TAC `g:real` THEN
  DISCH_THEN(K ALL_TAC) THEN REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `Cx(&1) - (Cx(&1 / &2) + ii * Cx g) = cnj(Cx(&1 / &2) + ii * Cx g)`
  SUBST1_TAC THENL
   [REWRITE_TAC[CNJ_ADD; CNJ_MUL; CNJ_II; CNJ_CX; CX_DIV] THEN
    CONV_TAC COMPLEX_FIELD;
    REWRITE_TAC[complex_div] THEN ONCE_REWRITE_TAC[COMPLEX_INV_CNJ] THEN
    REWRITE_TAC[CNJ_CNJ; COMPLEX_NORM_CNJ; GSYM CX_POW; complex_div;
                GSYM CX_INV; RE_MUL_CX; RE_ADD; RE_CX; RE_MUL_II; IM_CX] THEN
    REWRITE_TAC[real_div] THEN REAL_ARITH_TAC]);;

prioritize_real();;
prioritize_num();;
