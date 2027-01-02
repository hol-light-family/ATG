(* ========================================================================= *)
(* The sum of 1/|rho|^2 over the zeros rho of the zeta function is           *)
(* 2 + gamma - log(4 pi), where gamma is Euler's constant; the sum of the    *)
(* 1/rho is half of that number; and the zeta function has no zero s with    *)
(* 0 < Re s < 1 and |Im s| <= 6.                                             *)
(*                                                                           *)
(*   ZETA_ZEROS_INVERSE_SQUARES                                              *)
(*     |- ((\T. sum {g | abs g <= T /\                                       *)
(*                       riemann_zeta(Cx(&1 / &2) + ii * Cx g) = Cx(&0)}     *)
(*                  (\g. &(minimal k.                                        *)
(*                           ~(higher_complex_derivative k riemann_zeta      *)
(*                               (Cx(&1 / &2) + ii * Cx g) = Cx(&0))) /      *)
(*                       norm(Cx(&1 / &2) + ii * Cx g) pow 2))               *)
(*         ---> &2 + euler_mascheroni - log(&4 * pi)) at_posinfinity         *)
(*   ZETA_ZEROS_INVERSE_SUM                                                  *)
(*     |- ((\T. vsum {g | abs g <= T /\                                      *)
(*                        riemann_zeta(Cx(&1 / &2) + ii * Cx g) = Cx(&0)}    *)
(*                   (\g. Cx(&(minimal k.                                    *)
(*                               ~(higher_complex_derivative k riemann_zeta  *)
(*                                   (Cx(&1 / &2) + ii * Cx g) = Cx(&0)))) / *)
(*                        (Cx(&1 / &2) + ii * Cx g)))                        *)
(*         --> Cx(&1 + euler_mascheroni / &2 - log(&4 * pi) / &2))           *)
(*        at_posinfinity                                                     *)
(*   ZETA_NO_ZERO_LOW                                                        *)
(*     |- !s. &0 < Re s /\ Re s < &1 /\ abs(Im s) <= &6                      *)
(*            ==> ~(riemann_zeta s = Cx(&0))                                 *)
(*                                                                           *)
(* In the usual notation: let g run through the real numbers with            *)
(* zeta(1/2 + i g) = 0, let rho = 1/2 + i g, let m(g) be the order of that   *)
(* zero, and let gamma = 0.5772... be Euler's constant. Then, as T tends to  *)
(* infinity, the sum of m(g) / |rho|^2 over the g with |g| <= T tends to     *)
(*   2 + gamma - log(4 pi) = 0.0461914...:                                   *)
(* this is the sum of 1/|rho|^2 over all the zeros, each taken as often as   *)
(* its order says. The sum of m(g) / rho over the same g tends to half of    *)
(* that number,                                                              *)
(*   1 + gamma/2 - log(4 pi)/2 = 0.0230957...:                               *)
(* this is the sum of the 1/rho in the order in which rho and its conjugate  *)
(* are taken together (the series of the 1/|rho| diverges). The number is    *)
(* xi'(1)/xi(1) for Riemann's function xi (XI_LOGDERIV_AT_1 of               *)
(* Extras/zeta_at_zero.ml) and the first of Li's numbers (LI_NUMBER_ONE of   *)
(* Extras/li_criterion.ml). The decimals are remarks: no numerical value of  *)
(* the sums is proved. The first statement is the value of xi'/xi at 1 with  *)
(* the partial fractions of xi'/xi: the sums of the m(g) / (s - rho) over    *)
(* |g| <= T tend to xi'(s)/xi(s) (XI_PARTIAL_FRACTIONS of                    *)
(* Extras/xi_partial_fractions.ml), and at s = 1 the real part of            *)
(* m / (1 - rho) is (m/2) / |rho|^2. The second is the same at s = 0, where  *)
(* xi'/xi has the negative of its value at 1. In the partial fractions the   *)
(* symmetric cut |g| <= T matters, and so it does in the second statement;   *)
(* in the first the terms are positive, and the limit is the sum in any      *)
(* order.                                                                    *)
(*                                                                           *)
(* The third statement is what the first gives for the lowest zero: a zero   *)
(* rho = 1/2 + i g comes with its conjugate, so that                         *)
(*   2 / (1/4 + g^2) <= 2 + gamma - log(4 pi),                               *)
(* which with the decimal value of that number makes |g| > 6.5. Proved is    *)
(* the bound 6, with 43/17 <= log(4 pi) (ZIS_LOG_4PI) from the rational      *)
(* bounds for e, pi and gamma of HOL Light. The first zero of zeta is near   *)
(* 1/2 + 14.13 i: the bound is only what the sum of the 1/|rho|^2 gives,     *)
(* and no value of zeta is computed.                                         *)
(*                                                                           *)
(* The statements have no hypothesis. They are consequences of the Riemann   *)
(* hypothesis, which is a theorem of this repository                         *)
(* (RH/riemann_hypothesis.ml), and the hypothesis enters in three places:    *)
(* the partial fractions of xi'/xi are a sum over the zeros on the line,     *)
(* which by the hypothesis are all the zeros of xi; 1 - rho is the conjugate *)
(* of rho when Re rho = 1/2, so that rho (1 - rho) = |rho|^2; and in the     *)
(* third statement a zero of the critical strip is one of the points         *)
(* 1/2 + i g. Classically, and without hypothesis, the sum of                *)
(* 1/(rho (1 - rho)) over the zeros of the critical strip is                 *)
(* 2 + gamma - log(4 pi), and the sum of the 1/rho, a zero and its conjugate *)
(* taken together, is half of it: this follows from the product of           *)
(* J. Hadamard (1893) for xi and the value B = -gamma/2 - 1 + log(4 pi)/2 of *)
(* its constant, which is xi'(0)/xi(0) = -xi'(1)/xi(1); see H. Davenport,    *)
(* Multiplicative number theory. What is proved here is the form of these    *)
(* statements for the zeros on the line. The values of xi'/xi at 1 and at 0  *)
(* do not depend on the hypothesis: Extras/zeta_at_zero.ml proves them on    *)
(* HOL Light's library alone. In the mean value theorem of H. Cramer for     *)
(* psi(x) - x, Extras/cramer_mean_value.ml has the bound and                 *)
(* Extras/cramer_mean_limit.ml the limit: 1 / log X times the integral of    *)
(* ((psi(x) - x) / x)^2 over [1, X] tends to the sum of the m^2 / |rho|^2    *)
(* over the zeros. That sum is the number of this file,                      *)
(* 2 + gamma - log(4 pi), if all the zeros are simple, which is not known.   *)
(* NOT proved here: the statements for the zeros of the strip without the    *)
(* hypothesis, the other sums over the zeros (the sums of 1/rho^k for        *)
(* k >= 2), the height of the first zero or a bound for it beyond 6,         *)
(* anything for L-functions. In the statements:                              *)
(*                                                                           *)
(* - riemann_zeta is the zeta function of Multivariate/zeta.ml of HOL Light  *)
(*   and riemann_xi the function xi of                                       *)
(*   Multivariate/zeta_functional_equation.ml: xi is entire,                 *)
(*   xi(s) = (s (s - 1)/2) pi^(-s/2) Gamma(s/2) zeta(s) for Re s > 0,        *)
(*   s /= 1, and xi(0) = xi(1) = 1/2 (RIEMANN_XI_0, RIEMANN_XI_1). In the    *)
(*   first two statements riemann_zeta is used on the critical line only.    *)
(* - minimal k. ~(higher_complex_derivative k riemann_zeta z = Cx(&0)) is    *)
(*   the order m of the zero z of zeta: the least k whose k-th derivative    *)
(*   does not vanish at z. & embeds the natural numbers in the real numbers. *)
(* - The set of the g with abs g <= T is finite (CM_ORDINATES_FINITE of      *)
(*   Extras/zero_pair_sums.ml); sum is the sum of real numbers and vsum the  *)
(*   sum of complex numbers over a finite set; (f ---> l) at_posinfinity     *)
(*   says that the real function f tends to l at infinity, and               *)
(*   (f --> l) at_posinfinity the same for a complex function.               *)
(* - euler_mascheroni is Euler's constant of Multivariate/gamma.ml, log the  *)
(*   natural logarithm, norm the absolute value of a complex number, Cx      *)
(*   embeds the real numbers in the complex numbers, ii is the imaginary     *)
(*   unit, and Re and Im are the real and the imaginary part.                *)
(*                                                                           *)
(* The route.                                                                *)
(* (a) xi'/xi(1) = 1 + gamma/2 - log(4 pi)/2, and xi'/xi(0) is the negative  *)
(*     of it: XI_LOGDERIV_AT_1 and XI_LOGDERIV_AT_0 of                       *)
(*     Extras/zeta_at_zero.ml.                                               *)
(* (b) XI_PARTIAL_FRACTIONS at s = 1, where xi(1) = 1/2 is not 0: the sums   *)
(*     of m(g) / (1 - rho) over |g| <= T tend to xi'/xi(1). Their real       *)
(*     parts tend to its real part; and 1 - rho is the conjugate of rho, so  *)
(*     1/(1 - rho) = rho / |rho|^2 has the real part (1/2) / |rho|^2. Twice  *)
(*     the real parts are the sums of the first theorem.                     *)
(* (c) XI_PARTIAL_FRACTIONS at s = 0, where xi(0) = 1/2: the sums of the     *)
(*     m(g) / (0 - rho) tend to xi'/xi(0), and their negatives are the sums  *)
(*     of the second theorem.                                                *)
(* (d) The sums of the first theorem have terms >= 0, so they grow with T    *)
(*     and none exceeds their limit (ZIS_PARTIAL_SUMS_BOUND). If g /= 0 is   *)
(*     an ordinate, so is -g, with the same order (XI_ORDINATES_SYMMETRIC of *)
(*     Extras/xi_partial_fractions.ml) and |1/2 - i g| = |1/2 + i g|; both   *)
(*     terms are in the sum for T = |g|:                                     *)
(*     2 m(g) / |rho|^2 <= 2 + gamma - log(4 pi) (ZIS_ZERO_PAIR_BOUND).      *)
(* (e) The numbers: e^43 <= (27183/10000)^43 <= (4 * 314159/100000)^17       *)
(*     <= (4 pi)^17 (E_APPROX_32 and PI_APPROX_32 of HOL Light), so that     *)
(*     43/17 <= log(4 pi) (ZIS_LOG_4PI); with gamma < 0.5773                 *)
(*     (EULER_MASCHERONI_APPROX_32), 2 + gamma - log(4 pi) < 8/145, and      *)
(*     8/145 = 2 / (1/4 + 36).                                               *)
(* (f) A zero s of zeta with 0 < Re s < 1 is a zero of xi and has            *)
(*     Re s = 1/2 (RH_XI_EQ_0 and RH_XI_ZEROS of                             *)
(*     Extras/riemann_hypothesis_forms.ml): s = 1/2 + i g with g = Im s.     *)
(*     Here g is not 0, as zeta has no zero on the real segment (0,1)        *)
(*     (RH_RIEMANN_ZETA_REAL_NE_ZERO of RH/rh_zeta_riemann_real.ml), and the *)
(*     order m(g) is at least 1 (RVM_ORDER_DERIVATIVE of                     *)
(*     Extras/zero_counting.ml, RH_PRIMES_ZETA_ORDER of                      *)
(*     RH/rh_primes_zeta.ml). By (d), 2 / (1/4 + g^2) <= 2 m(g) / |rho|^2    *)
(*     is below 2 / (1/4 + 36), so that |g| > 6 (ZETA_NO_ZERO_LOW).          *)
(*                                                                           *)
(* Lemmas:                                                                   *)
(*   ZIS_PARTIAL_SUMS_BOUND  no sum of the m(g) / |rho|^2 over the ordinates *)
(*                           g with |g| <= T exceeds 2 + gamma - log(4 pi)   *)
(*   ZIS_ZERO_PAIR_BOUND     2 m(g) / |rho|^2 <= 2 + gamma - log(4 pi) for   *)
(*                           an ordinate g other than 0                      *)
(*   ZIS_LOG_4PI             43/17 <= log(4 pi)                              *)
(*                                                                           *)
(* Needs: Extras/xi_partial_fractions.ml (XI_PARTIAL_FRACTIONS,              *)
(* XI_ORDINATES_SYMMETRIC), Extras/zero_pair_sums.ml (CM_ORDINATES_FINITE,   *)
(* CM_LINE_POINT), Extras/zero_counting.ml (RVM_ORDER_DERIVATIVE),           *)
(* Extras/riemann_hypothesis_forms.ml (RH_XI_EQ_0, RH_XI_ZEROS),             *)
(* RH/rh_primes_zeta.ml (RH_PRIMES_ZETA_ORDER, RH_PRIMES_ZETA_XI_ZERO),      *)
(* RH/rh_zeta_riemann_real.ml (RH_RIEMANN_ZETA_REAL_NE_ZERO); of HOL Light   *)
(* Multivariate/zeta_functional_equation.ml (RIEMANN_XI_0, RIEMANN_XI_1),    *)
(* Multivariate/gamma.ml (EULER_MASCHERONI_APPROX_32),                       *)
(* Multivariate/realanalysis.ml (REALLIM_RE, REALLIM_LMUL, REALLIM_LBOUND)   *)
(* and Multivariate/transcendentals.ml (E_APPROX_32, PI_APPROX_32,           *)
(* LOG_MONO_LE_IMP, LOG_EXP); and the file on HOL Light's library alone      *)
(* Extras/zeta_at_zero.ml (XI_LOGDERIV_AT_1, XI_LOGDERIV_AT_0). Of the files *)
(* that these read, the proofs cite Multivariate/complex_algebra.ml          *)
(* (COMPLEX_INV_CNJ, COMPLEX_SQNORM, RE_VSUM), Multivariate/topology.ml      *)
(* (LIM_NEG, EVENTUALLY_AT_POSINFINITY) and the core (SUM_SUBSET_SIMPLE,     *)
(* REAL_LE_SQUARE_ABS, REAL_POW_LE2_REV).                                    *)
(* Priority: real.                                                           *)
(* ========================================================================= *)

type_invention_error := false;;
needs "Extras/xi_partial_fractions.ml";;
type_invention_error := false;;
needs "Extras/zero_pair_sums.ml";;
type_invention_error := false;;
needs "Extras/zero_counting.ml";;
type_invention_error := false;;
needs "Extras/riemann_hypothesis_forms.ml";;
type_invention_error := false;;
needs "RH/rh_primes_zeta.ml";;
type_invention_error := false;;
needs "RH/rh_zeta_riemann_real.ml";;
type_invention_error := false;;
needs "Multivariate/zeta_functional_equation.ml";;
type_invention_error := false;;
needs "Multivariate/gamma.ml";;
type_invention_error := false;;
needs "Multivariate/realanalysis.ml";;
type_invention_error := false;;
needs "Multivariate/transcendentals.ml";;
type_invention_error := false;;
needs "Extras/zeta_at_zero.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* The sum of 1/|rho|^2: step (b). REALLIM_RE and REALLIM_LMUL turn the      *)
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
  REWRITE_TAC[XI_LOGDERIV_AT_1; RIEMANN_XI_1; CX_INJ] THEN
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

(* ------------------------------------------------------------------------- *)
(* The sum of the 1/rho: step (c). The limit of XI_PARTIAL_FRACTIONS at      *)
(* s = 0 with the value of xi'/xi(0), both sides negated (LIM_NEG), and      *)
(* -(m / (0 - rho)) = m / rho term by term.                                  *)
(* ------------------------------------------------------------------------- *)

let ZETA_ZEROS_INVERSE_SUM = prove
 (`((\T. vsum {g | abs g <= T /\
                   riemann_zeta(Cx(&1 / &2) + ii * Cx g) = Cx(&0)}
              (\g. Cx(&(minimal k.
                          ~(higher_complex_derivative k riemann_zeta
                              (Cx(&1 / &2) + ii * Cx g) = Cx(&0)))) /
                   (Cx(&1 / &2) + ii * Cx g)))
    --> Cx(&1 + euler_mascheroni / &2 - log(&4 * pi) / &2))
   at_posinfinity`,
  MP_TAC(SPEC `Cx(&0)` XI_PARTIAL_FRACTIONS) THEN
  REWRITE_TAC[XI_LOGDERIV_AT_0; RIEMANN_XI_0; CX_INJ] THEN
  CONV_TAC REAL_RAT_REDUCE_CONV THEN REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o MATCH_MP LIM_NEG) THEN
  REWRITE_TAC[COMPLEX_NEG_NEG; GSYM VSUM_NEG] THEN
  MATCH_MP_TAC EQ_IMP THEN AP_THM_TAC THEN AP_THM_TAC THEN AP_TERM_TAC THEN
  REWRITE_TAC[FUN_EQ_THM] THEN X_GEN_TAC `t:real` THEN
  MATCH_MP_TAC VSUM_EQ THEN X_GEN_TAC `g:real` THEN
  DISCH_THEN(K ALL_TAC) THEN
  REWRITE_TAC[COMPLEX_SUB_LZERO; complex_div; COMPLEX_INV_NEG] THEN
  CONV_TAC COMPLEX_RING);;

(* ------------------------------------------------------------------------- *)
(* The partial sums and the pairs: step (d). For u >= t the set of the       *)
(* ordinates up to t is part of the set up to u, and the terms are >= 0      *)
(* (SUM_SUBSET_SIMPLE): the sum up to t is a lower bound of the later sums,  *)
(* hence of their limit (REALLIM_LBOUND). For an ordinate a /= 0 the set     *)
(* {a,-a} is part of the ordinates up to |a|, and its two terms are equal    *)
(* (XI_ORDINATES_SYMMETRIC; COMPLEX_SQNORM for the absolute values).         *)
(* ------------------------------------------------------------------------- *)

let ZIS_PARTIAL_SUMS_BOUND = prove
 (`!T. sum {g | abs g <= T /\
                riemann_zeta(Cx(&1 / &2) + ii * Cx g) = Cx(&0)}
           (\g. &(minimal k.
                    ~(higher_complex_derivative k riemann_zeta
                        (Cx(&1 / &2) + ii * Cx g) = Cx(&0))) /
                norm(Cx(&1 / &2) + ii * Cx g) pow 2)
       <= &2 + euler_mascheroni - log(&4 * pi)`,
  X_GEN_TAC `t:real` THEN
  MATCH_MP_TAC(ISPEC `at_posinfinity` REALLIM_LBOUND) THEN
  EXISTS_TAC
   `\T. sum {g | abs g <= T /\
                 riemann_zeta(Cx(&1 / &2) + ii * Cx g) = Cx(&0)}
            (\g. &(minimal k.
                     ~(higher_complex_derivative k riemann_zeta
                         (Cx(&1 / &2) + ii * Cx g) = Cx(&0))) /
                 norm(Cx(&1 / &2) + ii * Cx g) pow 2)` THEN
  REWRITE_TAC[ZETA_ZEROS_INVERSE_SQUARES; TRIVIAL_LIMIT_AT_POSINFINITY;
              EVENTUALLY_AT_POSINFINITY] THEN
  EXISTS_TAC `t:real` THEN X_GEN_TAC `u:real` THEN REWRITE_TAC[real_ge] THEN
  DISCH_TAC THEN MATCH_MP_TAC SUM_SUBSET_SIMPLE THEN
  SIMP_TAC[CM_ORDINATES_FINITE; SUBSET; IN_ELIM_THM; REAL_LE_DIV; REAL_POS;
           REAL_LE_POW_2] THEN
  ASM_MESON_TAC[REAL_LE_TRANS]);;

let ZIS_ZERO_PAIR_BOUND = prove
 (`!g. ~(g = &0) /\ riemann_zeta(Cx(&1 / &2) + ii * Cx g) = Cx(&0)
       ==> &2 * &(minimal k.
                    ~(higher_complex_derivative k riemann_zeta
                        (Cx(&1 / &2) + ii * Cx g) = Cx(&0))) /
           norm(Cx(&1 / &2) + ii * Cx g) pow 2
           <= &2 + euler_mascheroni - log(&4 * pi)`,
  X_GEN_TAC `a:real` THEN STRIP_TAC THEN
  MP_TAC(SPEC `abs a` ZIS_PARTIAL_SUMS_BOUND) THEN
  MATCH_MP_TAC(REAL_ARITH `x <= s ==> s <= b ==> x <= b`) THEN
  MP_TAC(ISPECL
   [`{a:real,--a}`;
    `{g | abs g <= abs a /\ riemann_zeta(Cx(&1 / &2) + ii * Cx g) = Cx(&0)}`;
    `\g. &(minimal k.
             ~(higher_complex_derivative k riemann_zeta
                 (Cx(&1 / &2) + ii * Cx g) = Cx(&0))) /
         norm(Cx(&1 / &2) + ii * Cx g) pow 2`]
   SUM_SUBSET_SIMPLE) THEN
  ASM_SIMP_TAC[CM_ORDINATES_FINITE; INSERT_SUBSET; EMPTY_SUBSET; IN_ELIM_THM;
               REAL_ABS_NEG; XI_ORDINATES_SYMMETRIC; REAL_LE_REFL;
               REAL_LE_DIV; REAL_POS; REAL_LE_POW_2] THEN
  MATCH_MP_TAC(REAL_ARITH `x = y ==> y <= s ==> x <= s`) THEN
  SIMP_TAC[SUM_CLAUSES; FINITE_INSERT; FINITE_EMPTY; IN_SING;
           NOT_IN_EMPTY] THEN
  ASM_REWRITE_TAC[REAL_ARITH `a = --a <=> a = &0`; XI_ORDINATES_SYMMETRIC;
                  COMPLEX_SQNORM; RE_ADD; IM_ADD; RE_CX; IM_CX; RE_MUL_II;
                  IM_MUL_II; REAL_ADD_LID; REAL_POW_NEG; ARITH] THEN
  REAL_ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* The numbers: step (e). exp(43/17) <= 4 pi is compared in the 17th powers, *)
(* exp(43/17)^17 = exp(1)^43, with exp(1) <= 27183/10000 and                 *)
(* 314159/100000 <= pi, and the two powers of rational numbers are compared  *)
(* by computation.                                                           *)
(* ------------------------------------------------------------------------- *)

let ZIS_LOG_4PI = prove
 (`&43 / &17 <= log(&4 * pi)`,
  SUBGOAL_THEN `exp(&43 / &17) <= &4 * pi` MP_TAC THENL
   [ALL_TAC;
    DISCH_THEN(MP_TAC o MATCH_MP
     (REWRITE_RULE[IMP_CONJ_ALT] LOG_MONO_LE_IMP)) THEN
    REWRITE_TAC[REAL_EXP_POS_LT; LOG_EXP]] THEN
  MATCH_MP_TAC REAL_POW_LE2_REV THEN EXISTS_TAC `17` THEN
  REWRITE_TAC[ARITH_EQ; GSYM REAL_EXP_N] THEN
  CONJ_TAC THENL [MP_TAC PI_APPROX_32 THEN REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `exp(&17 * &43 / &17) = exp(&1) pow 43` SUBST1_TAC THENL
   [REWRITE_TAC[GSYM REAL_EXP_N] THEN AP_TERM_TAC THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  TRANS_TAC REAL_LE_TRANS `(&27183 / &10000) pow 43` THEN CONJ_TAC THENL
   [MATCH_MP_TAC REAL_POW_LE2 THEN REWRITE_TAC[REAL_EXP_POS_LE] THEN
    MP_TAC E_APPROX_32 THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  TRANS_TAC REAL_LE_TRANS `(&4 * &314159 / &100000) pow 17` THEN
  CONJ_TAC THENL
   [CONV_TAC REAL_RAT_REDUCE_CONV;
    MATCH_MP_TAC REAL_POW_LE2 THEN MP_TAC PI_APPROX_32 THEN
    REAL_ARITH_TAC]);;

(* ------------------------------------------------------------------------- *)
(* No zero up to the height 6: step (f). A zero s of the strip is            *)
(* 1/2 + i g with g = Im s (RH_XI_EQ_0, RH_XI_ZEROS); g = 0 is excluded by   *)
(* RH_RIEMANN_ZETA_REAL_NE_ZERO at the point 1/2. For g /= 0 the pair of g   *)
(* and -g: 2 m / |rho|^2 <= 2 + gamma - log(4 pi) < 8/145, while m >= 1 (the *)
(* order of Z(s) = (s - 1) zeta(s) at a point other than 1 is the least k of *)
(* the statement, RVM_ORDER_DERIVATIVE, and it is 0 only where Z is not 0,   *)
(* RH_PRIMES_ZETA_ORDER) and |rho|^2 = 1/4 + g^2 <= 145/4 (COMPLEX_SQNORM,   *)
(* REAL_LE_SQUARE_ABS), so that 4/145 <= m / |rho|^2.                        *)
(* ------------------------------------------------------------------------- *)

let ZETA_NO_ZERO_LOW = prove
 (`!s. &0 < Re s /\ Re s < &1 /\ abs(Im s) <= &6
       ==> ~(riemann_zeta s = Cx(&0))`,
  GEN_TAC THEN STRIP_TAC THEN DISCH_TAC THEN
  MP_TAC(SPEC `s:complex` RH_XI_ZEROS) THEN ASM_REWRITE_TAC[RH_XI_EQ_0] THEN
  DISCH_TAC THEN ABBREV_TAC `g = Im s` THEN
  SUBGOAL_THEN `s = Cx(&1 / &2) + ii * Cx g` SUBST_ALL_TAC THENL
   [REWRITE_TAC[COMPLEX_EQ; RE_ADD; IM_ADD; RE_CX; IM_CX; RE_MUL_II;
                IM_MUL_II] THEN
    ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  ASM_CASES_TAC `g = &0` THENL
   [MP_TAC(SPEC `&1 / &2` RH_RIEMANN_ZETA_REAL_NE_ZERO) THEN
    UNDISCH_TAC `riemann_zeta(Cx(&1 / &2) + ii * Cx g) = Cx(&0)` THEN
    ASM_REWRITE_TAC[COMPLEX_MUL_RZERO; COMPLEX_ADD_RID] THEN
    DISCH_THEN SUBST1_TAC THEN CONV_TAC REAL_RAT_REDUCE_CONV;
    ALL_TAC] THEN
  MP_TAC(SPEC `g:real` ZIS_ZERO_PAIR_BOUND) THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC(REAL_ARITH
   `b < &8 / &145 /\ &4 / &145 <= x ==> ~(&2 * x <= b)`) THEN
  CONJ_TAC THENL
   [MP_TAC ZIS_LOG_4PI THEN MP_TAC EULER_MASCHERONI_APPROX_32 THEN
    REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `&1 <= &(minimal k. ~(higher_complex_derivative k riemann_zeta
                           (Cx(&1 / &2) + ii * Cx g) = Cx(&0)))`
  MP_TAC THENL
   [REWRITE_TAC[REAL_OF_NUM_LE; ARITH_RULE `1 <= m <=> ~(m = 0)`] THEN
    SIMP_TAC[GSYM RVM_ORDER_DERIVATIVE; CM_LINE_POINT] THEN
    MP_TAC(SPEC `Cx(&1 / &2) + ii * Cx g` RH_PRIMES_ZETA_ORDER) THEN
    ASM_SIMP_TAC[RH_PRIMES_ZETA_XI_ZERO; CM_LINE_POINT] THEN MESON_TAC[];
    ALL_TAC] THEN
  MP_TAC(SPECL [`g:real`; `&6`] REAL_LE_SQUARE_ABS) THEN
  ASM_REWRITE_TAC[REAL_ABS_NUM] THEN
  REWRITE_TAC[COMPLEX_SQNORM; RE_ADD; IM_ADD; RE_CX; IM_CX; RE_MUL_II;
              IM_MUL_II; REAL_ADD_LID; REAL_NEG_0; REAL_ADD_RID] THEN
  MP_TAC(SPEC `g:real` REAL_LE_POW_2) THEN
  SIMP_TAC[REAL_LE_RDIV_EQ; REAL_ARITH
   `&0 <= x ==> &0 < (&1 / &2) pow 2 + x`] THEN
  REAL_ARITH_TAC);;

prioritize_real();;
prioritize_num();;
