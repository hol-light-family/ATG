(* ========================================================================= *)
(* The digamma function off the real axis: the logarithmic derivative of     *)
(* the gamma function is log z - 1/(2 z) up to O(1 / Im(z)^2), from          *)
(* Stirling's formula with a bound for its remainder at every z off the      *)
(* real axis.                                                                *)
(*                                                                           *)
(*   LF_DIGAMMA                                                              *)
(*     |- ?C. !z. &1 <= abs(Im z)                                            *)
(*                ==> norm(complex_derivative lgamma z -                     *)
(*                         (clog z - inv(Cx(&2) * z)))                       *)
(*                    <= C / abs(Im z) pow 2                                 *)
(*   DIGAMMA_BOUND                                                           *)
(*     |- !z. ~(Im z = &0)                                                   *)
(*            ==> norm(complex_derivative lgamma z -                         *)
(*                     (clog z - inv(Cx(&2) * z)))                           *)
(*                <= &1 / (&3 * Im z pow 2) +                                *)
(*                   &2 * pi / (&3 * abs(Im z) pow 3)                        *)
(*   DIGAMMA_LGAMMA_STIRLING                                                 *)
(*     |- !z. ~(Im z = &0)                                                   *)
(*            ==> norm(lgamma z -                                            *)
(*                     ((z - Cx(&1) / Cx(&2)) * clog z - z +                 *)
(*                      Cx(log(&2 * pi) / &2)))                              *)
(*                <= &1 / (&12 * norm z) + pi / (&12 * Im z pow 2)           *)
(*                                                                           *)
(* In the usual notation: let psi = Gamma'/Gamma be the digamma function     *)
(* and log the principal logarithm. For every complex number z = x + i y     *)
(* with y /= 0                                                               *)
(*   | log Gamma(z) - ((z - 1/2) log z - z + log(2 pi) / 2) |                *)
(*       <= 1 / (12 |z|) + pi / (12 y^2),                                    *)
(*   | psi(z) - (log z - 1 / (2 z)) | <= 1 / (3 y^2) + 2 pi / (3 |y|^3),     *)
(* and there is a constant C (the proof gives C = 3) with                    *)
(*   | psi(z) - (log z - 1 / (2 z)) | <= C / y^2           for |y| >= 1.     *)
(* These are Stirling's formula and its derivative with errors that are      *)
(* small far from the real axis, whatever the real part of z is: the point   *)
(* z may lie in the left half-plane, and it may come near the poles of the   *)
(* gamma function at 0, -1, -2, ..., where the bounds grow as they must.     *)
(* The proofs about the zeros of the zeta function use the gamma function    *)
(* on vertical lines, where y is large and x is bounded. LF_DIGAMMA is what  *)
(* the proof of Landau's formula for the sum of x^rho over the zeros rho of  *)
(* the zeta function takes from the gamma function                           *)
(* (Extras/zeta_logderiv_reflection.ml; E. Landau, "Ueber die Nullstellen    *)
(* der Zetafunktion", Mathematische Annalen 71 (1912), 548-564): there the   *)
(* logarithmic derivative of the factor pi^(-s/2) Gamma(s/2) of the          *)
(* functional equation is needed on a vertical line up to an error           *)
(* O(1/|t|), t = Im s, and a bounded error, which is what the count of the   *)
(* zeros needs (Extras/gamma_argument.ml, Extras/zero_counting.ml), does     *)
(* not suffice. For Stirling's formula and the asymptotic formula for        *)
(* Gamma'/Gamma see H. Davenport, Multiplicative number theory (1967), the   *)
(* chapter on the gamma function. The books have more, which is NOT proved   *)
(* here: the asymptotic series psi(z) ~ log z - 1/(2 z) - 1/(12 z^2) + ...,  *)
(* and errors in terms of |z| that are uniform in the sectors                *)
(* |arg z| <= pi - d. No hypothesis is used: this file needs HOL Light's     *)
(* library and Extras/gamma_argument.ml, which itself stands on the library  *)
(* alone, so that its load reads no proof of a hypothesis of this            *)
(* repository. In the statements:                                            *)
(*                                                                           *)
(* - lgamma is the logarithm of the gamma function of Multivariate/gamma.ml  *)
(*   of HOL Light: lgamma z is the limit, as n grows, of                     *)
(*     z log n - log z - (log((1 + z) / 1) + ... + log((n + z) / n))         *)
(*   with the principal logarithm, for every z that is not one of            *)
(*   0, -1, -2, ... (LGAMMA). It is holomorphic off the real numbers z <= 0  *)
(*   (COMPLEX_DIFFERENTIABLE_AT_LGAMMA), and cgamma z = cexp(lgamma z)       *)
(*   there, where cgamma is the gamma function (CGAMMA_LGAMMA). So           *)
(*   complex_derivative lgamma z, the derivative of lgamma at z, is          *)
(*   Gamma'(z) / Gamma(z) = psi(z) for every z off the real numbers z <= 0.  *)
(* - clog is the principal logarithm, with -pi < Im(clog z) <= pi; Cx        *)
(*   embeds the real numbers in the complex numbers, Re and Im are the real  *)
(*   and the imaginary part, norm is the absolute value of a complex number  *)
(*   and abs that of a real number, inv(Cx(&2) * z) is 1 / (2 z), and log    *)
(*   is the natural logarithm of a positive real number.                     *)
(* - Only the real axis is excluded: the statements hold for Re z <= 0 as    *)
(*   well. For real z > 0 the functions are defined, but the bounds, which   *)
(*   have Im z in the denominator, say nothing there.                        *)
(*                                                                           *)
(* The route. LGAMMA_STIRLING with p = 1 says that for every z off the real  *)
(* numbers z <= 0                                                            *)
(*   log Gamma(z) = (z - 1/2) log z - z + log(2 pi) / 2                      *)
(*                  + 1 / (12 z) - I(z) / 3,                                 *)
(* where I(z) is the integral over t >= 0 of B3(t - [t]) / (z + t)^3, [t]    *)
(* is the integer part of t and B3(u) = u^3 - 3 u^2 / 2 + u / 2 is the       *)
(* third Bernoulli polynomial. Let z = x + i y with y /= 0.                  *)
(* (a) The integral of 1 / ((t + x)^2 + y^2) over the real line is pi / |y|  *)
(*     (DIGAMMA_KERNEL_INTEGRAL): the substitution u = (t + x) / y in the    *)
(*     integral of 1 / (1 + u^2) over the real line, which is pi             *)
(*     (HAS_REAL_INTEGRAL_INV_ONE_PLUS_SQUARE, HAS_INTEGRAL_AFFINITY).       *)
(* (b) |B3(u)| <= 1/4 for 0 <= u <= 1 (GARG_BERNOULLI_3 of                   *)
(*     Extras/gamma_argument.ml), and for real t                             *)
(*       |z + t|^3 >= |y| |z + t|^2 = |y| ((t + x)^2 + y^2),                 *)
(*     as |z + t| >= |y|. So the integrand of I(z), continued by 0 to        *)
(*     t < 0, is at most (1 / (4 |y|)) / ((t + x)^2 + y^2) in absolute       *)
(*     value on the real line, and by (a)                                    *)
(*       |I(z)| <= pi / (4 y^2)                                              *)
(*     (DIGAMMA_STIRLING_INTEGRAL).                                          *)
(* (c) |1 / (12 z)| = 1 / (12 |z|). With (b), the error of Stirling's        *)
(*     formula is at most 1 / (12 |z|) + pi / (12 y^2)                       *)
(*     (DIGAMMA_LGAMMA_STIRLING). For Re z >= 0 and |Im z| >= 1 this is at   *)
(*     most 1/12 + pi/12 <= 1/2: GARG_LGAMMA_STIRLING of                     *)
(*     Extras/gamma_argument.ml is that case.                                *)
(* (d) Let R(w) = log Gamma(w) - ((w - 1/2) log w - w + log(2 pi) / 2), the  *)
(*     error of Stirling's formula. It is holomorphic off the real numbers   *)
(*     w <= 0, and R'(w) = psi(w) - (log w - 1 / (2 w)), as the derivative   *)
(*     of (w - 1/2) log w - w is log w + (w - 1/2) / w - 1. The closed disc  *)
(*     about z with the radius r = |y| / 2 does not meet the real axis:      *)
(*     its points w have |w| >= |Im w| >= |y| / 2, so that by (c)            *)
(*       |R(w)| <= 1 / (6 |y|) + pi / (3 y^2).                               *)
(*     Cauchy's inequality |R'(z)| <= max |R| / r, the maximum over the      *)
(*     circle (CAUCHY_INEQUALITY), gives                                     *)
(*       |psi(z) - (log z - 1 / (2 z))| <= 1 / (3 y^2) + 2 pi / (3 |y|^3)    *)
(*     (DIGAMMA_BOUND).                                                      *)
(* (e) For |y| >= 1 the right side is at most (1/3 + 2 pi / 3) / y^2, and    *)
(*     1/3 + 2 pi / 3 <= 3 (LF_DIGAMMA).                                     *)
(*                                                                           *)
(* Lemmas:                                                                   *)
(*   DIGAMMA_KERNEL_INTEGRAL    the integral of 1 / ((t + x)^2 + y^2) over   *)
(*                              the real line is pi / |y|, for y /= 0        *)
(*   DIGAMMA_STIRLING_INTEGRAL  |I(z)| <= pi / (4 Im(z)^2) for every z off   *)
(*                              the real axis                                *)
(*                                                                           *)
(* Needs Multivariate/gamma.ml of HOL Light (lgamma, LGAMMA_STIRLING,        *)
(* LGAMMA_STIRLING_INTEGRALS_EXIST, COMPLEX_DIFFERENTIABLE_AT_LGAMMA),       *)
(* Multivariate/cauchy.ml (CAUCHY_INEQUALITY) and Extras/gamma_argument.ml   *)
(* (GARG_BERNOULLI_3). Of the files that these read, the proofs cite         *)
(* Multivariate/realanalysis.ml (HAS_REAL_INTEGRAL_INV_ONE_PLUS_SQUARE,      *)
(* HAS_REAL_INTEGRAL_LMUL, has_real_integral, BERNOULLI_CONV),               *)
(* Multivariate/integration.ml (HAS_INTEGRAL_AFFINITY, HAS_INTEGRAL_CMUL,    *)
(* INTEGRAL_NORM_BOUND_INTEGRAL, INTEGRAL_RESTRICT_UNIV,                     *)
(* INTEGRABLE_RESTRICT_UNIV, INTEGRAL_UNIQUE), Multivariate/canal.ml         *)
(* (COMPLEX_DIFF_TAC, HAS_COMPLEX_DERIVATIVE_SUB,                            *)
(* HAS_COMPLEX_DERIVATIVE_DIFFERENTIABLE, HAS_COMPLEX_DERIVATIVE_DERIVATIVE, *)
(* HIGHER_COMPLEX_DERIVATIVE_1, HOLOMORPHIC_ON_IMP_CONTINUOUS_ON,            *)
(* HOLOMORPHIC_ON_SUBSET), Multivariate/transcendentals.ml                   *)
(* (HAS_COMPLEX_DERIVATIVE_CLOG through COMPLEX_DIFF_TAC, PI_POS_LE,         *)
(* PI_APPROX_32), Multivariate/complex_algebra.ml (COMPLEX_NORM_GE_RE_IM,    *)
(* COMPLEX_SQNORM), Multivariate/topology.ml (IN_CBALL, BALL_SUBSET_CBALL)   *)
(* and Multivariate/vectors.ml (IMAGE_LIFT_UNIV, LIFT_CMUL).                 *)
(* Priority: real.                                                           *)
(* ========================================================================= *)

(* This file reads no file of the repository but Extras/gamma_argument.ml,   *)
(* which reads none. A file that needs it beside files of the repository     *)
(* names those first: they read the proof of the Riemann hypothesis and      *)
(* with it Multivariate/make_complex.ml of HOL Light, which must be read     *)
(* before the files that need parts of it.                                   *)

type_invention_error := false;;
needs "Multivariate/cauchy.ml";;
type_invention_error := false;;
needs "Multivariate/gamma.ml";;
type_invention_error := false;;
needs "Extras/gamma_argument.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* The integral of 1 / ((t + x)^2 + y^2) over the real line, for y /= 0:     *)
(* step (a). HAS_INTEGRAL_AFFINITY with the map t |-> t / y + x / y turns    *)
(* the integral of 1 / (1 + u^2), which is pi, into the integral of          *)
(* 1 / (1 + ((t + x) / y)^2) = y^2 / ((t + x)^2 + y^2) over the image of     *)
(* the real line, which is the real line, with the value |y| pi. (HOL        *)
(* Light has this substitution for integrals over the real line as           *)
(* HAS_REAL_INTEGRAL_AFFINITY_UNIV, in Probability/distributions.ml, which   *)
(* reads the whole directory Probability; this file does not read it.)       *)
(* ------------------------------------------------------------------------- *)

let DIGAMMA_KERNEL_INTEGRAL = prove
 (`!x y. ~(y = &0)
         ==> ((\t. inv((t + x) pow 2 + y pow 2)) has_real_integral
              pi / abs y) (:real)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`\u. lift(inv(&1 + drop u pow 2))`; `lift pi`; `(:real^1)`;
    `inv y:real`; `lift(x / y)`] HAS_INTEGRAL_AFFINITY) THEN
  ASM_REWRITE_TAC[REAL_INV_EQ_0; REWRITE_RULE
   [has_real_integral; o_DEF; IMAGE_LIFT_UNIV]
   HAS_REAL_INTEGRAL_INV_ONE_PLUS_SQUARE] THEN
  DISCH_THEN(MP_TAC o SPEC `inv(y pow 2)` o MATCH_MP HAS_INTEGRAL_CMUL) THEN
  REWRITE_TAC[has_real_integral; o_DEF; IMAGE_LIFT_UNIV; DIMINDEX_1;
              REAL_POW_1; REAL_ABS_INV; REAL_INV_INV; GSYM LIFT_CMUL;
              DROP_ADD; DROP_CMUL; LIFT_DROP] THEN
  MATCH_MP_TAC EQ_IMP THEN MK_COMB_TAC THENL
   [MK_COMB_TAC THENL
     [AP_TERM_TAC THEN REWRITE_TAC[FUN_EQ_THM; LIFT_EQ] THEN
      X_GEN_TAC `t:real^1` THEN REWRITE_TAC[GSYM REAL_INV_MUL] THEN
      AP_TERM_TAC THEN UNDISCH_TAC `~(y = &0)` THEN CONV_TAC REAL_FIELD;
      REWRITE_TAC[LIFT_EQ] THEN
      SUBGOAL_THEN `y pow 2 = abs y pow 2` SUBST1_TAC THENL
       [REWRITE_TAC[REAL_POW2_ABS]; ALL_TAC] THEN
      MP_TAC(SPEC `y:real` REAL_ABS_ZERO) THEN ASM_REWRITE_TAC[] THEN
      CONV_TAC REAL_FIELD];
    MATCH_MP_TAC(SET_RULE
     `(!y:B. ?x:A. f x = y) ==> IMAGE f (:A) = (:B)`) THEN
    X_GEN_TAC `u:real^1` THEN EXISTS_TAC `inv y % u + lift(x / y)` THEN
    REWRITE_TAC[GSYM DROP_EQ; DROP_ADD; DROP_CMUL; DROP_NEG; LIFT_DROP] THEN
    UNDISCH_TAC `~(y = &0)` THEN CONV_TAC REAL_FIELD]);;

(* ------------------------------------------------------------------------- *)
(* The integral I(z) of Stirling's formula with p = 1, for every z off the   *)
(* real axis: step (b). The integral over t >= 0 is the integral over the    *)
(* real line of the integrand continued by 0 (INTEGRAL_RESTRICT_UNIV),       *)
(* which is integrable by LGAMMA_STIRLING_INTEGRALS_EXIST, and there         *)
(* INTEGRAL_NORM_BOUND_INTEGRAL compares it with                             *)
(* (1 / (4 |Im z|)) / ((t + Re z)^2 + Im(z)^2), whose integral is            *)
(* pi / (4 Im(z)^2) by DIGAMMA_KERNEL_INTEGRAL. GARG_STIRLING_REMAINDER of   *)
(* Extras/gamma_argument.ml, the bound pi / 4 for Re z >= 0 and              *)
(* |Im z| >= 1, is a case of this.                                           *)
(* ------------------------------------------------------------------------- *)

let DIGAMMA_STIRLING_INTEGRAL = prove
 (`!z. ~(Im z = &0)
       ==> norm(integral {t | &0 <= drop t}
                         (\t. Cx(bernoulli 3 (frac(drop t))) /
                              (z + Cx(drop t)) pow 3))
           <= pi / (&4 * Im z pow 2)`,
  REPEAT STRIP_TAC THEN
  ONCE_REWRITE_TAC[GSYM INTEGRAL_RESTRICT_UNIV] THEN
  SUBGOAL_THEN
   `((\t. lift(inv(&4 * abs(Im z)) *
               inv((drop t + Re z) pow 2 + Im z pow 2))) has_integral
     lift(inv(&4 * abs(Im z)) * pi / abs(Im z))) (:real^1)`
  ASSUME_TAC THENL
   [MP_TAC(SPECL [`Re z`; `Im z`] DIGAMMA_KERNEL_INTEGRAL) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MP_TAC o SPEC `inv(&4 * abs(Im z))` o
      MATCH_MP HAS_REAL_INTEGRAL_LMUL) THEN
    REWRITE_TAC[has_real_integral; IMAGE_LIFT_UNIV; o_DEF];
    ALL_TAC] THEN
  MATCH_MP_TAC REAL_LE_TRANS THEN
  EXISTS_TAC `drop(integral (:real^1)
                (\t. lift(inv(&4 * abs(Im z)) *
                          inv((drop t + Re z) pow 2 + Im z pow 2))))` THEN
  CONJ_TAC THENL
   [ALL_TAC;
    FIRST_ASSUM(SUBST1_TAC o MATCH_MP INTEGRAL_UNIQUE) THEN
    REWRITE_TAC[LIFT_DROP] THEN MATCH_MP_TAC REAL_EQ_IMP_LE THEN
    ONCE_REWRITE_TAC[GSYM REAL_POW2_ABS] THEN
    REWRITE_TAC[real_div; REAL_INV_MUL; REAL_POW_2] THEN REAL_ARITH_TAC] THEN
  MATCH_MP_TAC INTEGRAL_NORM_BOUND_INTEGRAL THEN
  REWRITE_TAC[INTEGRABLE_RESTRICT_UNIV; IN_UNIV] THEN REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC LGAMMA_STIRLING_INTEGRALS_EXIST THEN
    ASM_REWRITE_TAC[] THEN CONV_TAC NUM_REDUCE_CONV;
    FIRST_ASSUM(ACCEPT_TAC o MATCH_MP HAS_INTEGRAL_INTEGRABLE);
    ALL_TAC] THEN
  X_GEN_TAC `t:real^1` THEN REWRITE_TAC[IN_ELIM_THM; LIFT_DROP] THEN
  COND_CASES_TAC THENL
   [ALL_TAC;
    SIMP_TAC[NORM_0; REAL_LE_MUL; REAL_LE_INV_EQ; REAL_LE_ADD; REAL_POS;
             REAL_LE_POW_2; REAL_ABS_POS]] THEN
  REWRITE_TAC[COMPLEX_NORM_DIV; COMPLEX_NORM_CX; COMPLEX_NORM_POW] THEN
  SUBGOAL_THEN
   `(drop t + Re z) pow 2 + Im z pow 2 = norm(z + Cx(drop t)) pow 2`
  SUBST1_TAC THENL
   [REWRITE_TAC[COMPLEX_SQNORM; RE_ADD; IM_ADD; RE_CX; IM_CX] THEN
    REAL_ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(SPEC `z + Cx(drop t)` COMPLEX_NORM_GE_RE_IM) THEN
  REWRITE_TAC[IM_ADD; IM_CX; REAL_ADD_RID] THEN
  MP_TAC(SPEC `drop t` GARG_BERNOULLI_3) THEN
  SPEC_TAC(`norm(z + Cx(drop t))`,`n:real`) THEN REPEAT STRIP_TAC THEN
  REWRITE_TAC[real_div; REAL_INV_MUL; REAL_ARITH `n pow 3 = n * n pow 2`] THEN
  REWRITE_TAC[REAL_MUL_ASSOC] THEN MATCH_MP_TAC REAL_LE_RMUL THEN
  REWRITE_TAC[REAL_LE_INV_EQ; REAL_LE_POW_2] THEN
  MATCH_MP_TAC REAL_LE_MUL2 THEN
  REWRITE_TAC[REAL_ABS_POS; REAL_LE_INV_EQ] THEN REPEAT CONJ_TAC THENL
   [ASM_REAL_ARITH_TAC;
    ASM_REAL_ARITH_TAC;
    MATCH_MP_TAC REAL_LE_INV2 THEN ASM_REAL_ARITH_TAC]);;

(* ------------------------------------------------------------------------- *)
(* Stirling's formula with a bound for its error, for every z off the real   *)
(* axis: step (c). LGAMMA_STIRLING with p = 1 leaves 1 / (12 z) - I(z) / 3,  *)
(* of absolute value at most 1 / (12 |z|) + (pi / (4 Im(z)^2)) / 3.          *)
(* GARG_LGAMMA_STIRLING of Extras/gamma_argument.ml is the case Re z >= 0,   *)
(* |Im z| >= 1 of this, with the bound 1/2.                                  *)
(* ------------------------------------------------------------------------- *)

let DIGAMMA_LGAMMA_STIRLING = prove
 (`!z. ~(Im z = &0)
       ==> norm(lgamma z -
                ((z - Cx(&1) / Cx(&2)) * clog z - z +
                 Cx(log(&2 * pi) / &2)))
           <= &1 / (&12 * norm z) + pi / (&12 * Im z pow 2)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`z:complex`; `1`] LGAMMA_STIRLING) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[VSUM_SING_NUMSEG] THEN CONV_TAC NUM_REDUCE_CONV THEN
  REWRITE_TAC[BERNOULLI_CONV `bernoulli 2 (&0)`; COMPLEX_POW_1] THEN
  CONV_TAC REAL_RAT_REDUCE_CONV THEN
  REWRITE_TAC[COMPLEX_RING `(m + a - b) - m:complex = a - b`] THEN
  MATCH_MP_TAC(NORM_ARITH
   `norm(a:complex) = p /\ norm(b:complex) <= q ==> norm(a - b) <= p + q`) THEN
  REWRITE_TAC[COMPLEX_NORM_DIV; COMPLEX_NORM_CX] THEN
  CONV_TAC REAL_RAT_REDUCE_CONV THEN CONJ_TAC THENL
   [REWRITE_TAC[real_div; REAL_INV_MUL; REAL_MUL_ASSOC];
    MP_TAC(SPEC `z:complex` DIGAMMA_STIRLING_INTEGRAL) THEN
    ASM_REWRITE_TAC[real_div; REAL_INV_MUL] THEN REAL_ARITH_TAC]);;

(* ------------------------------------------------------------------------- *)
(* The digamma function off the real axis: step (d). With                    *)
(*   f(w) = lgamma w - ((w - 1/2) clog w - w + log(2 pi) / 2)                *)
(* and r = |Im z| / 2, every w with |z - w| <= r has Im w /= 0 and           *)
(* |w| >= |Im w| >= r (COMPLEX_NORM_GE_RE_IM), so that f has the derivative  *)
(* complex_derivative lgamma w - (clog w - 1 / (2 w)) at w                   *)
(* (COMPLEX_DIFFERENTIABLE_AT_LGAMMA; COMPLEX_DIFF_TAC for the rest) and     *)
(* |f(w)| <= 1 / (6 |Im z|) + pi / (3 Im(z)^2) (DIGAMMA_LGAMMA_STIRLING).    *)
(* CAUCHY_INEQUALITY for the first derivative on the disc about z with the   *)
(* radius r divides this bound by r.                                         *)
(* ------------------------------------------------------------------------- *)

let DIGAMMA_BOUND = prove
 (`!z. ~(Im z = &0)
       ==> norm(complex_derivative lgamma z - (clog z - inv(Cx(&2) * z)))
           <= &1 / (&3 * Im z pow 2) + &2 * pi / (&3 * abs(Im z) pow 3)`,
  REPEAT STRIP_TAC THEN
  ABBREV_TAC
   `f = \w. lgamma w -
            ((w - Cx(&1) / Cx(&2)) * clog w - w + Cx(log(&2 * pi) / &2))` THEN
  SUBGOAL_THEN
   `!w. norm(z - w) <= abs(Im z) / &2
        ==> ~(Im w = &0) /\ abs(Im z) / &2 <= abs(Im w) /\
            abs(Im z) / &2 <= norm w`
  (LABEL_TAC "disc") THENL
   [GEN_TAC THEN MP_TAC(SPEC `z - w:complex` COMPLEX_NORM_GE_RE_IM) THEN
    MP_TAC(SPEC `w:complex` COMPLEX_NORM_GE_RE_IM) THEN
    REWRITE_TAC[IM_SUB] THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!w. norm(z - w) <= abs(Im z) / &2
        ==> (f has_complex_derivative
             (complex_derivative lgamma w - (clog w - inv(Cx(&2) * w))))
            (at w)`
  ASSUME_TAC THENL
   [X_GEN_TAC `w:complex` THEN
    DISCH_THEN(ANTE_RES_THEN STRIP_ASSUME_TAC) THEN
    SUBGOAL_THEN `~(w = Cx(&0))` ASSUME_TAC THENL
     [DISCH_THEN SUBST_ALL_TAC THEN
      UNDISCH_TAC `~(Im(Cx(&0)) = &0)` THEN REWRITE_TAC[IM_CX];
      ALL_TAC] THEN
    EXPAND_TAC "f" THEN MATCH_MP_TAC HAS_COMPLEX_DERIVATIVE_SUB THEN
    ASM_REWRITE_TAC[HAS_COMPLEX_DERIVATIVE_DIFFERENTIABLE] THEN CONJ_TAC THENL
     [MATCH_MP_TAC COMPLEX_DIFFERENTIABLE_AT_LGAMMA THEN ASM_REWRITE_TAC[];
      COMPLEX_DIFF_TAC THEN ASM_REWRITE_TAC[] THEN
      UNDISCH_TAC `~(w = Cx(&0))` THEN CONV_TAC COMPLEX_FIELD];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`f:complex->complex`; `z:complex`; `abs(Im z) / &2`;
    `&1 / (&6 * abs(Im z)) + pi / (&3 * Im z pow 2)`; `1`]
   CAUCHY_INEQUALITY) THEN
  REWRITE_TAC[HIGHER_COMPLEX_DERIVATIVE_1; REAL_POW_1] THEN
  CONV_TAC NUM_REDUCE_CONV THEN REWRITE_TAC[REAL_MUL_LID] THEN
  SUBGOAL_THEN `f holomorphic_on cball(z,abs(Im z) / &2)` ASSUME_TAC THENL
   [REWRITE_TAC[holomorphic_on; IN_CBALL; dist] THEN
    ASM_MESON_TAC[HAS_COMPLEX_DERIVATIVE_AT_WITHIN];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `complex_derivative f z =
    complex_derivative lgamma z - (clog z - inv(Cx(&2) * z))`
  SUBST1_TAC THENL
   [MATCH_MP_TAC HAS_COMPLEX_DERIVATIVE_DERIVATIVE THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN
    REWRITE_TAC[COMPLEX_SUB_REFL; COMPLEX_NORM_0] THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[HOLOMORPHIC_ON_IMP_CONTINUOUS_ON] THEN REPEAT CONJ_TAC THENL
     [ASM_MESON_TAC[HOLOMORPHIC_ON_SUBSET; BALL_SUBSET_CBALL];
      ASM_REAL_ARITH_TAC;
      ALL_TAC] THEN
    X_GEN_TAC `w:complex` THEN DISCH_TAC THEN
    USE_THEN "disc" (MP_TAC o SPEC `w:complex`) THEN
    ANTS_TAC THENL [ASM_REAL_ARITH_TAC; STRIP_TAC] THEN
    EXPAND_TAC "f" THEN REWRITE_TAC[] THEN
    MATCH_MP_TAC REAL_LE_TRANS THEN
    EXISTS_TAC `&1 / (&12 * norm(w:complex)) + pi / (&12 * Im w pow 2)` THEN
    ASM_SIMP_TAC[DIGAMMA_LGAMMA_STIRLING] THEN
    MATCH_MP_TAC REAL_LE_ADD2 THEN REWRITE_TAC[real_div; REAL_MUL_LID] THEN
    CONJ_TAC THENL
     [ALL_TAC; MATCH_MP_TAC REAL_LE_LMUL THEN REWRITE_TAC[PI_POS_LE]] THEN
    MATCH_MP_TAC REAL_LE_INV2 THENL
     [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    SUBGOAL_THEN `(Im z / &2) pow 2 <= Im w pow 2` MP_TAC THENL
     [REWRITE_TAC[GSYM REAL_LE_SQUARE_ABS] THEN ASM_REAL_ARITH_TAC;
      MP_TAC(SPEC `Im z` REAL_LT_POW_2) THEN ASM_REWRITE_TAC[] THEN
      REAL_ARITH_TAC];
    MATCH_MP_TAC(REAL_ARITH `b = c ==> n <= b ==> n <= c`) THEN
    SUBGOAL_THEN `Im z pow 2 = abs(Im z) pow 2` SUBST1_TAC THENL
     [REWRITE_TAC[REAL_POW2_ABS]; ALL_TAC] THEN
    MP_TAC(SPEC `Im z` REAL_ABS_ZERO) THEN ASM_REWRITE_TAC[] THEN
    CONV_TAC REAL_FIELD]);;

(* ------------------------------------------------------------------------- *)
(* LF_DIGAMMA: C = 3 serves, step (e). With a = |Im z| >= 1,                 *)
(* pi / a^3 <= 4 / a^2 (PI_APPROX_32), so that the bound of DIGAMMA_BOUND    *)
(* is at most (1/3 + 8/3) / a^2.                                             *)
(* ------------------------------------------------------------------------- *)

let LF_DIGAMMA = prove
 (`?C. !z. &1 <= abs(Im z)
           ==> norm(complex_derivative lgamma z - (clog z - inv(Cx(&2) * z)))
               <= C / abs(Im z) pow 2`,
  EXISTS_TAC `&3` THEN X_GEN_TAC `z:complex` THEN DISCH_TAC THEN
  MP_TAC(SPEC `z:complex` DIGAMMA_BOUND) THEN
  ANTS_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  MATCH_MP_TAC(REAL_ARITH `b <= c ==> n <= b ==> n <= c`) THEN
  SUBGOAL_THEN `Im z pow 2 = abs(Im z) pow 2` SUBST1_TAC THENL
   [REWRITE_TAC[REAL_POW2_ABS]; ALL_TAC] THEN
  POP_ASSUM MP_TAC THEN SPEC_TAC(`abs(Im z)`,`a:real`) THEN
  GEN_TAC THEN DISCH_TAC THEN
  MP_TAC(SPECL [`pi`; `&4`; `inv(a pow 3)`; `inv(a pow 2)`] REAL_LE_MUL2) THEN
  ANTS_TAC THENL
   [REWRITE_TAC[REAL_LE_INV_EQ] THEN MP_TAC PI_APPROX_32 THEN
    ASM_SIMP_TAC[REAL_POW_LE; REAL_ARITH `&1 <= a ==> &0 <= a`] THEN
    DISCH_TAC THEN REPEAT CONJ_TAC THENL
     [ASM_REAL_ARITH_TAC;
      ASM_REAL_ARITH_TAC;
      MATCH_MP_TAC REAL_LE_INV2 THEN
      ASM_SIMP_TAC[REAL_POW_LT; REAL_ARITH `&1 <= a ==> &0 < a`] THEN
      MATCH_MP_TAC REAL_POW_MONO THEN ASM_REWRITE_TAC[] THEN ARITH_TAC];
    REWRITE_TAC[real_div; REAL_INV_MUL] THEN REAL_ARITH_TAC]);;

prioritize_real();;
prioritize_num();;
