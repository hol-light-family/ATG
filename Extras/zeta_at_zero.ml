(* ========================================================================= *)
(* The derivative of the Riemann zeta function at 0, and the logarithmic     *)
(* derivative of Riemann's function xi at 0 and at 1:                        *)
(* zeta'(0) = -log(2 pi)/2 and xi'(1)/xi(1) = -xi'(0)/xi(0) =                *)
(* 1 + gamma/2 - log(4 pi)/2, where gamma is Euler's constant.               *)
(*                                                                           *)
(*   ZETA_DERIV_0                                                            *)
(*     |- complex_derivative riemann_zeta (Cx(&0)) =                         *)
(*        --Cx(log(&2 * pi) / &2)                                            *)
(*   ZETA_LOGDERIV_0                                                         *)
(*     |- complex_derivative riemann_zeta (Cx(&0)) / riemann_zeta(Cx(&0)) =  *)
(*        Cx(log(&2 * pi))                                                   *)
(*   XI_LOGDERIV_AT_1                                                        *)
(*     |- complex_derivative riemann_xi (Cx(&1)) / riemann_xi(Cx(&1)) =      *)
(*        Cx(&1 + euler_mascheroni / &2 - log(&4 * pi) / &2)                 *)
(*   XI_LOGDERIV_AT_0                                                        *)
(*     |- complex_derivative riemann_xi (Cx(&0)) / riemann_xi(Cx(&0)) =      *)
(*        --Cx(&1 + euler_mascheroni / &2 - log(&4 * pi) / &2)               *)
(*                                                                           *)
(* In the usual notation: zeta'(0) = -(1/2) log(2 pi) = -0.9189385..., and   *)
(* zeta'(0)/zeta(0) = log(2 pi), as zeta(0) = -1/2 (RIEMANN_ZETA_0 of HOL    *)
(* Light). For Riemann's function                                            *)
(*   xi(s) = (1/2) s (s - 1) pi^(-s/2) Gamma(s/2) zeta(s),                   *)
(* which is entire with xi(1 - s) = xi(s) and xi(0) = xi(1) = 1/2,           *)
(*   xi'(1)/xi(1) = 1 + gamma/2 - log(4 pi)/2 = 0.0230957...,                *)
(* with Euler's constant gamma = 0.5772..., and xi'(0)/xi(0) is the negative *)
(* of that number. The decimals are remarks: no numerical value is proved.   *)
(* These are classical values: see H. Davenport, Multiplicative number       *)
(* theory, the chapter on the infinite product for xi, where xi'(0)/xi(0) is *)
(* the constant B of Hadamard's product with the factors exp(s/rho). The     *)
(* value at 1 is also the first of Li's numbers (Extras/li_criterion.ml) and *)
(* half the sum of the 1/|rho|^2 over the zeros rho of zeta                  *)
(* (Extras/zeta_zeros_inverse_squares.ml). The books have more, which is NOT *)
(* proved here: the derivative of zeta at the negative integers, the higher  *)
(* derivatives of zeta and of xi at 0 and at 1.                              *)
(* No hypothesis is used: this file needs HOL Light's library and the two    *)
(* files Extras/von_koch_disc.ml and Extras/digamma_values.ml, which         *)
(* themselves stand on the library alone, so that its load reads no proof of *)
(* a hypothesis of this repository. In the statements:                       *)
(*                                                                           *)
(* - riemann_zeta is the zeta function of Multivariate/zeta.ml of HOL Light, *)
(*   which is holomorphic off the point 1                                    *)
(*   (COMPLEX_DIFFERENTIABLE_AT_RIEMANN_ZETA), and riemann_xi is the         *)
(*   function xi of Multivariate/zeta_functional_equation.ml: it is entire   *)
(*   (HOLOMORPHIC_ON_RIEMANN_XI), it is given by the formula above for all s *)
(*   other than 1, 0, -2, -4, ... (RIEMANN_XI), and                          *)
(*   riemann_xi(Cx(&0)) = riemann_xi(Cx(&1)) = Cx(&1 / &2) (RIEMANN_XI_0,    *)
(*   RIEMANN_XI_1).                                                          *)
(* - complex_derivative f z is the derivative of f at z, Cx embeds the real  *)
(*   numbers in the complex numbers, euler_mascheroni is Euler's constant of *)
(*   Multivariate/gamma.ml, and log is the natural logarithm of a positive   *)
(*   real number.                                                            *)
(*                                                                           *)
(* The route. Write psi = Gamma'/Gamma for the digamma function, which is    *)
(* complex_derivative lgamma as in Extras/digamma_values.ml, and             *)
(*   G(s) = pi^(-s/2) Gamma(s/2 + 1),    Z(s) = (s - 1) zeta(s),             *)
(* Z continued by Z(1) = 1.                                                  *)
(* (a) G has the derivative G(z) (psi(z/2 + 1) - log pi)/2 at every z with   *)
(*     Re z > -2 (ZAZ_GAMMA_FACTOR): the product rule, the derivative of the *)
(*     power of pi, and the chain rule for the gamma function                *)
(*     (DIGAMMA_CGAMMA_CHAIN).                                               *)
(* (b) Z(s) = (s - 1) h(s) + 1 with h(s) = zeta(s) - 1/(s - 1). The function *)
(*     h is entire (HOLOMORPHIC_ON_RIEMANN_ZETA_MINUS_POLE) and h(1) = gamma *)
(*     (RIEMANN_ZETA_1: the library gives riemann_zeta the value gamma at    *)
(*     its pole, and inv(Cx(&0)) = Cx(&0)). So the difference quotient       *)
(*     (Z(s) - Z(1)) / (s - 1) = h(s) tends to gamma at 1: Z'(1) = gamma     *)
(*     (ZAZ_CONTINUATION_DERIV_1).                                           *)
(* (c) xi = G Z in the half-plane Re s > 0: this is RIEMANN_XI_RE_POS with   *)
(*     (s/2) Gamma(s/2) = Gamma(s/2 + 1) (CGAMMA_RECURRENCE). So             *)
(*     xi'/xi(1) = (psi(3/2) - log pi)/2 + Z'(1)/Z(1) (VK_LOG_DERIVATIVE_MUL *)
(*     of Extras/von_koch_disc.ml), and                                      *)
(*     psi(3/2) = psi(1/2) + 2 = 2 - gamma - 2 log 2 (DIGAMMA_RECURRENCE,    *)
(*     DIGAMMA_HALF). With log(4 pi) = 2 log 2 + log pi:                     *)
(*     xi'/xi(1) = 1 + gamma/2 - log(4 pi)/2 (XI_LOGDERIV_AT_1).             *)
(* (d) xi(1 - s) = xi(s) (RIEMANN_XI_REFLECT), so by the chain rule          *)
(*     xi'(1 - s) = -xi'(s) (XI_DERIV_REFLECT). At s = 1: xi'(0) = -xi'(1),  *)
(*     and xi(0) = xi(1) (XI_LOGDERIV_AT_0).                                 *)
(* (e) xi(s) = (s - 1) G(s) zeta(s) on the disc |s| < 1. For s other than 0  *)
(*     this is RIEMANN_XI, again with (s/2) Gamma(s/2) = Gamma(s/2 + 1); at  *)
(*     s = 0 both sides are 1/2, as zeta(0) = -1/2 and Gamma(1) = 1. The     *)
(*     factor (s - 1) G(s) has the logarithmic derivative                    *)
(*     1/(s - 1) + (psi(s/2 + 1) - log pi)/2, which at 0 is                  *)
(*     -1 - (gamma + log pi)/2 (DIGAMMA_ONE). So                             *)
(*     xi'/xi(0) = -1 - (gamma + log pi)/2 + zeta'/zeta(0)                   *)
(*     (VK_LOG_DERIVATIVE_MUL), and with (d)                                 *)
(*     zeta'/zeta(0) = (log(4 pi) + log pi)/2 = log(2 pi) (ZETA_LOGDERIV_0); *)
(*     zeta(0) = -1/2 gives ZETA_DERIV_0.                                    *)
(*                                                                           *)
(* Lemmas:                                                                   *)
(*   ZAZ_GAMMA_FACTOR          the derivative of pi^(-s/2) Gamma(s/2 + 1)    *)
(*   ZAZ_CONTINUATION_DERIV_1  the derivative of (s - 1) zeta(s) at 1 is     *)
(*                             Euler's constant                              *)
(*   XI_DERIV_REFLECT          xi'(1 - s) = -xi'(s) for every s              *)
(*                             (Extras/xi_partial_fractions.ml cites it)     *)
(*                                                                           *)
(* Needs Multivariate/zeta_functional_equation.ml of HOL Light (riemann_xi   *)
(* with RIEMANN_XI, RIEMANN_XI_RE_POS, RIEMANN_XI_REFLECT,                   *)
(* HOLOMORPHIC_ON_RIEMANN_XI, RIEMANN_XI_0, RIEMANN_XI_1) and the two files  *)
(* on HOL Light's library alone Extras/von_koch_disc.ml                      *)
(* (VK_LOG_DERIVATIVE_MUL) and Extras/digamma_values.ml                      *)
(* (DIGAMMA_CGAMMA_CHAIN, DIGAMMA_RECURRENCE, DIGAMMA_ONE, DIGAMMA_HALF). Of *)
(* the files that these read, the proofs cite Multivariate/zeta.ml           *)
(* (HOLOMORPHIC_ON_RIEMANN_ZETA_MINUS_POLE,                                  *)
(* COMPLEX_DIFFERENTIABLE_AT_RIEMANN_ZETA, RIEMANN_ZETA_0, RIEMANN_ZETA_1),  *)
(* Multivariate/gamma.ml (CGAMMA_RECURRENCE, CGAMMA_1,                       *)
(* CGAMMA_NONZERO_RE_POS), Multivariate/canal.ml (COMPLEX_DIFF_CHAIN_AT,     *)
(* HAS_COMPLEX_DERIVATIVE_MUL_AT, HAS_COMPLEX_DERIVATIVE_AT,                 *)
(* HAS_COMPLEX_DERIVATIVE_DERIVATIVE, HOLOMORPHIC_ON_IMP_DIFFERENTIABLE_AT), *)
(* Multivariate/topology.ml (LIM_TRANSFORM_AWAY_AT,                          *)
(* CONTINUOUS_ON_EQ_CONTINUOUS_AT) and Multivariate/transcendentals.ml (the  *)
(* derivative of cpow, CPOW_N, CPOW_EQ_0, CX_LOG, LOG_MUL, LOG_POW).         *)
(* Priority: complex.                                                        *)
(* ========================================================================= *)

(* This file reads Extras/von_koch_disc.ml and Extras/digamma_values.ml,     *)
(* which stand on HOL Light's library alone, and no other file of the        *)
(* repository. A file that needs it beside other files of the repository     *)
(* names those first: they read the proof of the Riemann hypothesis and with *)
(* it Multivariate/make_complex.ml of HOL Light, which must be read before   *)
(* the files that need parts of it.                                          *)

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
(* The derivative of G(s) = pi^(-s/2) Gamma(s/2 + 1): step (a). The power of *)
(* pi has the derivative -(log pi / 2) pi^(-z/2) at z (COMPLEX_DIFF_TAC,     *)
(* with clog(Cx pi) = Cx(log pi)), and Gamma(s/2 + 1) has the derivative     *)
(* (1/2) psi(z/2 + 1) Gamma(z/2 + 1) there (DIGAMMA_CGAMMA_CHAIN), as        *)
(* z/2 + 1 has a positive real part for Re z > -2. Then the product rule.    *)
(* ------------------------------------------------------------------------- *)

let ZAZ_GAMMA_FACTOR = prove
 (`!z. -- &2 < Re z
       ==> ((\s. Cx pi cpow (--(s / Cx(&2))) * cgamma(s / Cx(&2) + Cx(&1)))
            has_complex_derivative
            (Cx pi cpow (--(z / Cx(&2))) * cgamma(z / Cx(&2) + Cx(&1))) *
            (complex_derivative lgamma (z / Cx(&2) + Cx(&1)) - Cx(log pi)) /
            Cx(&2)) (at z)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`\s. Cx pi cpow (--(s / Cx(&2)))`;
    `--(Cx(log pi) / Cx(&2)) * Cx pi cpow (--(z / Cx(&2)))`;
    `\s. cgamma(s / Cx(&2) + Cx(&1))`;
    `inv(Cx(&2)) * complex_derivative lgamma (z / Cx(&2) + Cx(&1)) *
     cgamma(z / Cx(&2) + Cx(&1))`;
    `z:complex`] HAS_COMPLEX_DERIVATIVE_MUL_AT) THEN
  REWRITE_TAC[] THEN ANTS_TAC THENL
   [CONJ_TAC THENL
     [COMPLEX_DIFF_TAC THEN
      SIMP_TAC[CX_INJ; PI_NZ; GSYM CX_LOG; PI_POS] THEN
      CONV_TAC COMPLEX_FIELD;
      MATCH_MP_TAC DIGAMMA_CGAMMA_CHAIN THEN
      REWRITE_TAC[RE_ADD; RE_DIV_CX; RE_CX] THEN
      CONJ_TAC THENL
       [COMPLEX_DIFF_TAC THEN CONV_TAC COMPLEX_FIELD; ASM_REAL_ARITH_TAC]];
    MATCH_MP_TAC EQ_IMP THEN AP_THM_TAC THEN AP_TERM_TAC THEN
    CONV_TAC COMPLEX_FIELD]);;

(* ------------------------------------------------------------------------- *)
(* The derivative of Z(s) = (s - 1) zeta(s) at 1: step (b). For s other than *)
(* 1 (and than 0, a point that LIM_TRANSFORM_AWAY_AT asks for) the           *)
(* difference quotient of Z at 1 is h(s) = zeta(s) - 1/(s - 1), which is     *)
(* continuous at 1 with the value riemann_zeta(Cx(&1)) - inv(Cx(&0)).        *)
(* ------------------------------------------------------------------------- *)

let ZAZ_CONTINUATION_DERIV_1 = prove
 (`((\s. (s - Cx(&1)) * (riemann_zeta s - inv(s - Cx(&1))) + Cx(&1))
    has_complex_derivative Cx euler_mascheroni) (at (Cx(&1)))`,
  REWRITE_TAC[HAS_COMPLEX_DERIVATIVE_AT] THEN
  MATCH_MP_TAC LIM_TRANSFORM_AWAY_AT THEN
  MAP_EVERY EXISTS_TAC
   [`\s. riemann_zeta s - inv(s - Cx(&1))`; `Cx(&0)`] THEN
  REWRITE_TAC[CX_INJ; COMPLEX_SUB_REFL; COMPLEX_MUL_LZERO;
              COMPLEX_ADD_LID] THEN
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
(* xi'/xi at 1: step (c). VK_LOG_DERIVATIVE_MUL with f = xi, b = G, g = Z on *)
(* the open half-plane Re s > 0, where s/2 is not 0, so that                 *)
(* Gamma(s/2 + 1) = (s/2) Gamma(s/2); G(1) is not 0, Z(1) = 1, and then the  *)
(* values of Z'(1) and of psi(3/2) = psi(1/2) + 1/(1/2).                     *)
(* ------------------------------------------------------------------------- *)

let XI_LOGDERIV_AT_1 = prove
 (`complex_derivative riemann_xi (Cx(&1)) / riemann_xi(Cx(&1)) =
   Cx(&1 + euler_mascheroni / &2 - log(&4 * pi) / &2)`,
  MP_TAC(ISPECL
   [`riemann_xi`;
    `\s. Cx pi cpow (--(s / Cx(&2))) * cgamma(s / Cx(&2) + Cx(&1))`;
    `\s. (s - Cx(&1)) * (riemann_zeta s - inv(s - Cx(&1))) + Cx(&1)`;
    `{s | Re s > &0}`;
    `(complex_derivative lgamma (Cx(&1) / Cx(&2) + Cx(&1)) - Cx(log pi)) /
     Cx(&2)`;
    `Cx(&1)`] VK_LOG_DERIVATIVE_MUL) THEN
  REWRITE_TAC[OPEN_HALFSPACE_RE_GT; IN_ELIM_THM; real_gt; RE_CX;
              REAL_LT_01] THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [X_GEN_TAC `s:complex` THEN DISCH_TAC THEN
      ASM_SIMP_TAC[RIEMANN_XI_RE_POS; CGAMMA_RECURRENCE] THEN
      COND_CASES_TAC THENL
       [FIRST_X_ASSUM(MP_TAC o AP_TERM `Re`) THEN
        REWRITE_TAC[RE_DIV_CX; RE_CX] THEN ASM_REAL_ARITH_TAC;
        CONV_TAC COMPLEX_RING];
      MATCH_MP_TAC ZAZ_GAMMA_FACTOR THEN REWRITE_TAC[RE_CX] THEN
      REAL_ARITH_TAC;
      MESON_TAC[complex_differentiable; ZAZ_CONTINUATION_DERIV_1];
      REWRITE_TAC[COMPLEX_ENTIRE; CPOW_EQ_0; CX_INJ; PI_NZ] THEN
      MATCH_MP_TAC CGAMMA_NONZERO_RE_POS THEN
      REWRITE_TAC[GSYM CX_DIV; GSYM CX_ADD; RE_CX] THEN
      CONV_TAC REAL_RAT_REDUCE_CONV;
      REWRITE_TAC[COMPLEX_SUB_REFL; COMPLEX_MUL_LZERO; COMPLEX_ADD_LID;
                  CX_INJ] THEN
      CONV_TAC REAL_RAT_REDUCE_CONV];
    DISCH_THEN(SUBST1_TAC o CONJUNCT2)] THEN
  REWRITE_TAC[MATCH_MP HAS_COMPLEX_DERIVATIVE_DERIVATIVE
               ZAZ_CONTINUATION_DERIV_1;
              COMPLEX_SUB_REFL; COMPLEX_MUL_LZERO; COMPLEX_ADD_LID;
              COMPLEX_DIV_1] THEN
  MP_TAC(SPEC `Cx(&1) / Cx(&2)` DIGAMMA_RECURRENCE) THEN
  REWRITE_TAC[GSYM CX_DIV; RE_CX; IM_CX] THEN
  CONV_TAC REAL_RAT_REDUCE_CONV THEN DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[DIGAMMA_HALF] THEN
  SUBGOAL_THEN `log(&4 * pi) = &2 * log(&2) + log pi` SUBST1_TAC THENL
   [SUBST1_TAC(REAL_ARITH `&4 = &2 pow 2`) THEN
    SIMP_TAC[LOG_MUL; LOG_POW; PI_POS; REAL_POW_LT; REAL_ARITH `&0 < &2`];
    REWRITE_TAC[CX_ADD; CX_SUB; CX_DIV; CX_MUL; CX_INV] THEN
    CONV_TAC COMPLEX_FIELD]);;

(* ------------------------------------------------------------------------- *)
(* The derivative of xi at the reflected point, xi'(1 - s) = -xi'(s): step   *)
(* (d). The function s |-> xi(1 - s) is xi itself (RIEMANN_XI_REFLECT), and  *)
(* by the chain rule its derivative at s is -xi'(1 - s).                     *)
(* ------------------------------------------------------------------------- *)

let XI_DERIV_REFLECT = prove
 (`!s. complex_derivative riemann_xi (Cx(&1) - s) =
       --complex_derivative riemann_xi s`,
  GEN_TAC THEN
  MP_TAC(ISPECL
   [`\s:complex. Cx(&1) - s`; `riemann_xi`; `--Cx(&1)`;
    `complex_derivative riemann_xi (Cx(&1) - s)`; `s:complex`]
   COMPLEX_DIFF_CHAIN_AT) THEN
  REWRITE_TAC[] THEN ANTS_TAC THENL
   [CONJ_TAC THENL
     [COMPLEX_DIFF_TAC THEN CONV_TAC COMPLEX_RING;
      REWRITE_TAC[HAS_COMPLEX_DERIVATIVE_DIFFERENTIABLE] THEN
      MATCH_MP_TAC HOLOMORPHIC_ON_IMP_DIFFERENTIABLE_AT THEN
      EXISTS_TAC `(:complex)` THEN
      REWRITE_TAC[HOLOMORPHIC_ON_RIEMANN_XI; OPEN_UNIV; IN_UNIV]];
    REWRITE_TAC[o_DEF; RIEMANN_XI_REFLECT; ETA_AX] THEN
    DISCH_THEN(SUBST1_TAC o MATCH_MP HAS_COMPLEX_DERIVATIVE_DERIVATIVE) THEN
    CONV_TAC COMPLEX_RING]);;

(* ------------------------------------------------------------------------- *)
(* xi'/xi at 0: step (d). XI_DERIV_REFLECT at s = 1 is xi'(0) = -xi'(1), and *)
(* xi(0) = xi(1) = 1/2.                                                      *)
(* ------------------------------------------------------------------------- *)

let XI_LOGDERIV_AT_0 = prove
 (`complex_derivative riemann_xi (Cx(&0)) / riemann_xi(Cx(&0)) =
   --Cx(&1 + euler_mascheroni / &2 - log(&4 * pi) / &2)`,
  MP_TAC(SPEC `Cx(&1)` XI_DERIV_REFLECT) THEN
  REWRITE_TAC[COMPLEX_SUB_REFL] THEN DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[GSYM XI_LOGDERIV_AT_1; RIEMANN_XI_0; RIEMANN_XI_1] THEN
  CONV_TAC COMPLEX_FIELD);;

(* ------------------------------------------------------------------------- *)
(* zeta'/zeta and zeta' at 0: step (e). VK_LOG_DERIVATIVE_MUL with f = xi,   *)
(* b(s) = (s - 1) G(s), g = zeta on the open disc |s| < 1. A point s of the  *)
(* disc other than 0 is none of the points 1, 0, -2, -4, ..., so that        *)
(* RIEMANN_XI gives xi(s), and Gamma(s/2 + 1) = (s/2) Gamma(s/2); at s = 0   *)
(* the values. The derivative of b at 0 is b(0) (1/(0 - 1) + G'(0)/G(0)) by  *)
(* the product rule; b(0) = -1 and zeta(0) = -1/2 are not 0. Then the values *)
(* of xi'/xi(0) and of psi(1), and log(4 pi) = 2 log 2 + log pi,             *)
(* log(2 pi) = log 2 + log pi. ZETA_DERIV_0 is ZETA_LOGDERIV_0 multiplied by *)
(* zeta(0) = -1/2.                                                           *)
(* ------------------------------------------------------------------------- *)

let ZETA_LOGDERIV_0 = prove
 (`complex_derivative riemann_zeta (Cx(&0)) / riemann_zeta(Cx(&0)) =
   Cx(log(&2 * pi))`,
  MP_TAC(ISPECL
   [`riemann_xi`;
    `\s. (s - Cx(&1)) *
         Cx pi cpow (--(s / Cx(&2))) * cgamma(s / Cx(&2) + Cx(&1))`;
    `riemann_zeta`; `ball(Cx(&0),&1)`;
    `inv(Cx(&0) - Cx(&1)) +
     (complex_derivative lgamma (Cx(&0) / Cx(&2) + Cx(&1)) - Cx(log pi)) /
     Cx(&2)`;
    `Cx(&0)`] VK_LOG_DERIVATIVE_MUL) THEN
  REWRITE_TAC[OPEN_BALL; CENTRE_IN_BALL; REAL_LT_01] THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [REWRITE_TAC[IN_BALL; dist; COMPLEX_SUB_LZERO; NORM_NEG] THEN
      X_GEN_TAC `s:complex` THEN DISCH_TAC THEN
      ASM_CASES_TAC `s = Cx(&0)` THENL
       [ASM_REWRITE_TAC[RIEMANN_XI_0; RIEMANN_ZETA_0; complex_div;
                        COMPLEX_MUL_LZERO; COMPLEX_NEG_0; COMPLEX_ADD_LID;
                        CGAMMA_1; CPOW_N; CX_INJ; PI_NZ; complex_pow] THEN
        REWRITE_TAC[CX_MUL; CX_INV] THEN CONV_TAC COMPLEX_RING;
        MP_TAC(SPEC `s:complex` RIEMANN_XI) THEN ANTS_TAC THENL
         [CONJ_TAC THENL
           [X_GEN_TAC `n:num` THEN DISCH_THEN SUBST_ALL_TAC THEN
            POP_ASSUM MP_TAC THEN POP_ASSUM MP_TAC THEN
            REWRITE_TAC[NORM_NEG; COMPLEX_NORM_CX; REAL_ABS_NUM;
                        COMPLEX_NEG_EQ_0; CX_INJ; REAL_OF_NUM_EQ;
                        REAL_OF_NUM_LT] THEN
            ARITH_TAC;
            DISCH_THEN SUBST_ALL_TAC THEN POP_ASSUM MP_TAC THEN
            POP_ASSUM MP_TAC THEN
            REWRITE_TAC[COMPLEX_NORM_CX] THEN REAL_ARITH_TAC];
          DISCH_THEN SUBST1_TAC THEN
          ASM_REWRITE_TAC[CGAMMA_RECURRENCE; COMPLEX_DIV_EQ_0; CX_INJ] THEN
          CONV_TAC REAL_RAT_REDUCE_CONV THEN CONV_TAC COMPLEX_RING]];
      MP_TAC(ISPECL
       [`\s. s - Cx(&1)`; `Cx(&1)`;
        `\s. Cx pi cpow (--(s / Cx(&2))) * cgamma(s / Cx(&2) + Cx(&1))`;
        `(Cx pi cpow (--(Cx(&0) / Cx(&2))) *
          cgamma(Cx(&0) / Cx(&2) + Cx(&1))) *
         (complex_derivative lgamma (Cx(&0) / Cx(&2) + Cx(&1)) -
          Cx(log pi)) / Cx(&2)`;
        `Cx(&0)`] HAS_COMPLEX_DERIVATIVE_MUL_AT) THEN
      REWRITE_TAC[] THEN ANTS_TAC THENL
       [CONJ_TAC THENL
         [COMPLEX_DIFF_TAC THEN CONV_TAC COMPLEX_RING;
          MATCH_MP_TAC ZAZ_GAMMA_FACTOR THEN REWRITE_TAC[RE_CX] THEN
          REAL_ARITH_TAC];
        MATCH_MP_TAC EQ_IMP THEN AP_THM_TAC THEN AP_TERM_TAC THEN
        CONV_TAC COMPLEX_FIELD];
      MATCH_MP_TAC COMPLEX_DIFFERENTIABLE_AT_RIEMANN_ZETA THEN
      REWRITE_TAC[CX_INJ] THEN CONV_TAC REAL_RAT_REDUCE_CONV;
      REWRITE_TAC[complex_div; COMPLEX_MUL_LZERO; COMPLEX_NEG_0;
                  COMPLEX_ADD_LID; CGAMMA_1; CPOW_N; CX_INJ; PI_NZ;
                  complex_pow] THEN
      CONV_TAC COMPLEX_RING;
      REWRITE_TAC[RIEMANN_ZETA_0] THEN CONV_TAC COMPLEX_FIELD];
    DISCH_THEN(MP_TAC o CONJUNCT2)] THEN
  REWRITE_TAC[XI_LOGDERIV_AT_0; DIGAMMA_ONE;
              COMPLEX_FIELD `Cx(&0) / Cx(&2) + Cx(&1) = Cx(&1)`] THEN
  DISCH_THEN(MP_TAC o MATCH_MP (COMPLEX_RING
   `a = c + x ==> x = a - c`)) THEN
  DISCH_THEN SUBST1_TAC THEN
  SUBGOAL_THEN
   `log(&4 * pi) = &2 * log(&2) + log pi /\
    log(&2 * pi) = log(&2) + log pi`
  (CONJUNCTS_THEN SUBST1_TAC) THENL
   [SUBST1_TAC(REAL_ARITH `&4 = &2 pow 2`) THEN
    SIMP_TAC[LOG_MUL; LOG_POW; PI_POS; REAL_POW_LT; REAL_ARITH `&0 < &2`];
    REWRITE_TAC[CX_ADD; CX_SUB; CX_DIV; CX_MUL; CX_INV; CX_NEG] THEN
    CONV_TAC COMPLEX_FIELD]);;

let ZETA_DERIV_0 = prove
 (`complex_derivative riemann_zeta (Cx(&0)) = --Cx(log(&2 * pi) / &2)`,
  MP_TAC ZETA_LOGDERIV_0 THEN
  REWRITE_TAC[RIEMANN_ZETA_0; CX_DIV] THEN CONV_TAC COMPLEX_FIELD);;

prioritize_real();;
prioritize_num();;
