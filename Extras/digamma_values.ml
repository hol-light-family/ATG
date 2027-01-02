(* ========================================================================= *)
(* The digamma function psi = Gamma'/Gamma, the logarithmic derivative of    *)
(* the gamma function: its recurrence, its duplication formula, its size on  *)
(* the positive real axis, and the two values psi(1) = -gamma and            *)
(* psi(1/2) = -gamma - 2 log 2, where gamma is Euler's constant.             *)
(*                                                                           *)
(*   DIGAMMA_ONE                                                             *)
(*     |- complex_derivative lgamma (Cx(&1)) = --Cx euler_mascheroni         *)
(*   DIGAMMA_HALF                                                            *)
(*     |- complex_derivative lgamma (Cx(&1 / &2)) =                          *)
(*        --Cx(euler_mascheroni + &2 * log(&2))                              *)
(*   DIGAMMA_CGAMMA                                                          *)
(*     |- !z. (Im z = &0 ==> &0 < Re z)                                      *)
(*            ==> (cgamma has_complex_derivative                             *)
(*                 complex_derivative lgamma z * cgamma z) (at z)            *)
(*   DIGAMMA_RECURRENCE                                                      *)
(*     |- !z. (Im z = &0 ==> &0 < Re z)                                      *)
(*            ==> complex_derivative lgamma (z + Cx(&1)) =                   *)
(*                complex_derivative lgamma z + inv z                        *)
(*   DIGAMMA_LEGENDRE                                                        *)
(*     |- !z. (Im z = &0 ==> &0 < Re z)                                      *)
(*            ==> complex_derivative lgamma z +                              *)
(*                complex_derivative lgamma (z + Cx(&1) / Cx(&2)) =          *)
(*                Cx(&2) * complex_derivative lgamma (Cx(&2) * z) -          *)
(*                Cx(&2 * log(&2))                                           *)
(*   DIGAMMA_REAL_BOUNDS                                                     *)
(*     |- !x. &0 < x                                                         *)
(*            ==> log x - inv x <= Re(complex_derivative lgamma (Cx x)) /\   *)
(*                Re(complex_derivative lgamma (Cx x)) <= log x              *)
(*                                                                           *)
(* In the usual notation: let Gamma be the gamma function,                   *)
(* psi = Gamma'/Gamma, and gamma = 0.5772... Euler's constant, the limit of  *)
(* 1 + 1/2 + ... + 1/n - log n. Then psi(1) = -gamma and                     *)
(* psi(1/2) = -gamma - 2 log 2; for every complex z that is not a real       *)
(* number <= 0                                                               *)
(*   Gamma'(z) = psi(z) Gamma(z),      psi(z + 1) = psi(z) + 1/z,            *)
(*   psi(z) + psi(z + 1/2) = 2 psi(2 z) - 2 log 2;                           *)
(* and log x - 1/x <= psi(x) <= log x for every real x > 0. These are        *)
(* classical facts on the gamma function: see H. Davenport, Multiplicative   *)
(* number theory, the chapter on the gamma function. The books have more,    *)
(* which is NOT proved here: the series                                      *)
(* psi(z) = -gamma - 1/z + the sum of (1/n - 1/(n + z)) over n >= 1, the     *)
(* values of psi at the other rational points, its asymptotic series (for    *)
(* the size of psi off the real axis see Extras/digamma_bound.ml).           *)
(* No hypothesis is used: this file needs HOL Light's library alone, so that *)
(* its load reads no proof of a hypothesis of this repository. In the        *)
(* statements:                                                               *)
(*                                                                           *)
(* - lgamma is the logarithm of the gamma function of Multivariate/gamma.ml  *)
(*   of HOL Light and cgamma the gamma function. lgamma is holomorphic off   *)
(*   the real numbers z <= 0 (COMPLEX_DIFFERENTIABLE_AT_LGAMMA) and          *)
(*   cgamma z = cexp(lgamma z) there (CGAMMA_LGAMMA): so                     *)
(*   complex_derivative lgamma z, the derivative of lgamma at z, is psi(z)   *)
(*   for the z with Im z = &0 ==> &0 < Re z, which DIGAMMA_CGAMMA says with  *)
(*   the gamma function. No constant for psi is defined.                     *)
(* - euler_mascheroni is Euler's constant (EULER_MASCHERONI of that file).   *)
(* - Cx embeds the real numbers in the complex numbers, Re and Im are the    *)
(*   real and the imaginary part, log is the natural logarithm of a positive *)
(*   real number, inv z is 1/z, and (f has_complex_derivative d) (at z) says *)
(*   that f is complex differentiable at z with the derivative d.            *)
(*                                                                           *)
(* The route. lgamma z is defined as the limit of                            *)
(* z log n - log z - (log((1 + z)/1) + ... + log((n + z)/n)), and the        *)
(* library has no formula for its derivative; the values come from the       *)
(* functional equations and from convexity.                                  *)
(* (a) cgamma = cexp o lgamma on the open set of the z that are no poles, so *)
(*     by the chain rule cgamma has the derivative psi(z) cgamma(z) at z     *)
(*     (DIGAMMA_CGAMMA), and cgamma(f(w)) as a function of w has the         *)
(*     derivative f'(z) psi(f(z)) cgamma(f(z)) at z (DIGAMMA_CGAMMA_CHAIN).  *)
(* (b) cgamma(w) = cgamma(w + 1) / w for all w (CGAMMA_RECURRENCE_ALT):      *)
(*     differentiated at z by the quotient rule and divided by               *)
(*     cgamma(z + 1) = z cgamma(z), this is DIGAMMA_RECURRENCE. Legendre's   *)
(*     duplication formula                                                   *)
(*     Gamma(w) Gamma(w + 1/2) = 2^(1 - 2 w) sqrt(pi) Gamma(2 w)             *)
(*     (CGAMMA_LEGENDRE), differentiated at z by the product rule on both    *)
(*     sides, gives DIGAMMA_LEGENDRE in the same way.                        *)
(* (c) cgamma is real on the real axis, so for real x > 0 its derivative at  *)
(*     x is real, psi(x) is real (DIGAMMA_REAL), and the real function       *)
(*     log(gamma x) has the derivative psi(x) at x (DIGAMMA_LOG_GAMMA).      *)
(* (d) log(gamma x) is convex for x > 0 (REAL_LOG_CONVEX_GAMMA: the property *)
(*     by which H. Bohr and J. Mollerup (1922) characterized the gamma       *)
(*     function). The derivative of a convex function at x is at most the    *)
(*     slope of its secant from x to x + 1, and the derivative at x + 1 is   *)
(*     at least that slope, which here is                                    *)
(*     log(gamma(x + 1)) - log(gamma x) = log x. So                          *)
(*     psi(x) <= log x <= psi(x + 1) = psi(x) + 1/x (DIGAMMA_REAL_BOUNDS).   *)
(* (e) By (b), psi(n + 1) = psi(1) + H(n) with H(n) = 1 + 1/2 + ... + 1/n,   *)
(*     so by (d) at x = n + 1                                                *)
(*       0 <= psi(1) + (H(n + 1) - log(n + 1)) <= 1/(n + 1),                 *)
(*     and H(n + 1) - log(n + 1) tends to gamma: psi(1) = -gamma             *)
(*     (DIGAMMA_ONE). DIGAMMA_LEGENDRE at z = 1/2 is                         *)
(*     psi(1/2) + psi(1) = 2 psi(1) - 2 log 2 (DIGAMMA_HALF).                *)
(*                                                                           *)
(* Lemmas:                                                                   *)
(*   DIGAMMA_CGAMMA_NZ     cgamma has no zero off the real numbers z <= 0    *)
(*   DIGAMMA_CGAMMA_CHAIN  the derivative of cgamma(f(w)) as a function of w *)
(*   DIGAMMA_REAL          psi(x) is real for real x > 0                     *)
(*   DIGAMMA_LOG_GAMMA     log(gamma x) has the derivative psi(x) at x > 0   *)
(*                                                                           *)
(* Needs Multivariate/gamma.ml of HOL Light (lgamma, cgamma, gamma,          *)
(* euler_mascheroni and the theorems named above; CGAMMA_EQ_0,               *)
(* OPEN_CGAMMA_DOMAIN, REAL_GAMMA, GAMMA_RECURRENCE, GAMMA_POS_LT). Of the   *)
(* files that it reads, the proofs cite Multivariate/realanalysis.ml         *)
(* (REAL_LOG_CONVEX_ON, REAL_CONVEX_ON_DERIVATIVE_SECANT_IMP,                *)
(* HAS_REAL_DERIVATIVE_FROM_COMPLEX_AT, REAL_DIFF_CHAIN_ATREAL,              *)
(* REALLIM_NULL_COMPARISON), Multivariate/canal.ml (COMPLEX_DIFF_CHAIN_AT,   *)
(* HAS_COMPLEX_DERIVATIVE_MUL_AT, HAS_COMPLEX_DERIVATIVE_DIV_AT,             *)
(* COMPLEX_DERIVATIVE_UNIQUE_AT, REAL_LIM,                                   *)
(* HAS_COMPLEX_DERIVATIVE_TRANSFORM_WITHIN_OPEN) and                         *)
(* Multivariate/transcendentals.ml (the derivatives of cexp and cpow).       *)
(* Priority: complex.                                                        *)
(* ========================================================================= *)

(* This file reads no file of the repository. A file that needs it beside    *)
(* files of the repository names those first: they read the proof of the     *)
(* Riemann hypothesis and with it Multivariate/make_complex.ml of HOL Light, *)
(* which must be read before the files that need parts of it.                *)

type_invention_error := false;;
needs "Multivariate/gamma.ml";;
prioritize_num();;
prioritize_complex();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* The gamma function has no zero off the real numbers z <= 0: its zeros in  *)
(* HOL Light are its poles 0, -1, -2, ... (CGAMMA_EQ_0).                     *)
(* CGAMMA_NONZERO_RE_POS of the library is the case Re z > 0.                *)
(* ------------------------------------------------------------------------- *)

let DIGAMMA_CGAMMA_NZ = prove
 (`!z. (Im z = &0 ==> &0 < Re z) ==> ~(cgamma z = Cx(&0))`,
  GEN_TAC THEN DISCH_TAC THEN REWRITE_TAC[CGAMMA_EQ_0] THEN
  DISCH_THEN(X_CHOOSE_THEN `n:num` (fun th ->
    MP_TAC(AP_TERM `Re` th) THEN MP_TAC(AP_TERM `Im` th))) THEN
  REWRITE_TAC[RE_ADD; IM_ADD; RE_CX; IM_CX] THEN
  MP_TAC(SPEC `n:num` REAL_POS) THEN ASM_REAL_ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* The derivative of the gamma function: step (a). cgamma w = cexp(lgamma w) *)
(* for every w of the open set of the points that are no poles               *)
(* (CGAMMA_LGAMMA, OPEN_CGAMMA_DOMAIN), and lgamma is differentiable at z.   *)
(* Then the chain rule once more, for cgamma(f(w)): COMPLEX_DIFF_TAC of HOL  *)
(* Light has no theorem on cgamma, so the two functional equations below     *)
(* are differentiated with the rules for a quotient and for a product, and   *)
(* this is the rule for their factors cgamma(w + 1), cgamma(w + 1/2) and     *)
(* cgamma(2 w).                                                              *)
(* ------------------------------------------------------------------------- *)

let DIGAMMA_CGAMMA = prove
 (`!z. (Im z = &0 ==> &0 < Re z)
       ==> (cgamma has_complex_derivative
            complex_derivative lgamma z * cgamma z) (at z)`,
  GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o REWRITE_RULE[CGAMMA_EQ_0] o
    MATCH_MP DIGAMMA_CGAMMA_NZ) THEN
  MATCH_MP_TAC HAS_COMPLEX_DERIVATIVE_TRANSFORM_WITHIN_OPEN THEN
  MAP_EVERY EXISTS_TAC
   [`\w. cexp(lgamma w)`; `{w | !n. ~(w + Cx(&n) = Cx(&0))}`] THEN
  ASM_REWRITE_TAC[OPEN_CGAMMA_DOMAIN; IN_ELIM_THM; GSYM NOT_EXISTS_THM] THEN
  CONJ_TAC THENL [SIMP_TAC[CGAMMA_LGAMMA]; ALL_TAC] THEN
  ASM_REWRITE_TAC[CGAMMA_LGAMMA] THEN
  GEN_REWRITE_TAC (RATOR_CONV o LAND_CONV) [GSYM o_DEF] THEN
  ONCE_REWRITE_TAC[COMPLEX_MUL_SYM] THEN
  MATCH_MP_TAC COMPLEX_DIFF_CHAIN_AT THEN
  ASM_SIMP_TAC[HAS_COMPLEX_DERIVATIVE_CEXP;
               HAS_COMPLEX_DERIVATIVE_DIFFERENTIABLE;
               COMPLEX_DIFFERENTIABLE_AT_LGAMMA]);;

let DIGAMMA_CGAMMA_CHAIN = prove
 (`!f f' z. (f has_complex_derivative f') (at z) /\
            (Im(f z) = &0 ==> &0 < Re(f z))
            ==> ((\w. cgamma(f w)) has_complex_derivative
                 f' * complex_derivative lgamma (f z) * cgamma(f z)) (at z)`,
  REPEAT STRIP_TAC THEN
  GEN_REWRITE_TAC (RATOR_CONV o LAND_CONV) [GSYM o_DEF] THEN
  ONCE_REWRITE_TAC[COMPLEX_MUL_SYM] THEN
  MATCH_MP_TAC COMPLEX_DIFF_CHAIN_AT THEN ASM_SIMP_TAC[DIGAMMA_CGAMMA]);;

(* ------------------------------------------------------------------------- *)
(* The recurrence: step (b). The function cgamma(w + 1) / w of w is cgamma   *)
(* (CGAMMA_RECURRENCE_ALT). At z it has the derivative psi(z) cgamma(z) and, *)
(* by the quotient rule, the derivative                                      *)
(* (psi(z + 1) cgamma(z + 1) z - cgamma(z + 1)) / z^2; and                   *)
(* cgamma(z + 1) = z cgamma(z), where z and cgamma z are not 0.              *)
(* ------------------------------------------------------------------------- *)

let DIGAMMA_RECURRENCE = prove
 (`!z. (Im z = &0 ==> &0 < Re z)
       ==> complex_derivative lgamma (z + Cx(&1)) =
           complex_derivative lgamma z + inv z`,
  GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP DIGAMMA_CGAMMA_NZ) THEN
  SUBGOAL_THEN `~(z = Cx(&0))` ASSUME_TAC THENL
   [ASM_MESON_TAC[CGAMMA_POLES; COMPLEX_NEG_0]; ALL_TAC] THEN
  MP_TAC(ISPECL
   [`\w. cgamma(w + Cx(&1)) / w`; `z:complex`;
    `complex_derivative lgamma z * cgamma z`;
    `((Cx(&1) * complex_derivative lgamma (z + Cx(&1)) *
       cgamma(z + Cx(&1))) * z - cgamma(z + Cx(&1)) * Cx(&1)) / z pow 2`]
   COMPLEX_DERIVATIVE_UNIQUE_AT) THEN
  ANTS_TAC THENL
   [CONJ_TAC THENL
     [ASM_SIMP_TAC[GSYM CGAMMA_RECURRENCE_ALT; ETA_AX; DIGAMMA_CGAMMA];
      MATCH_MP_TAC HAS_COMPLEX_DERIVATIVE_DIV_AT THEN
      ASM_REWRITE_TAC[HAS_COMPLEX_DERIVATIVE_ID] THEN
      MATCH_MP_TAC DIGAMMA_CGAMMA_CHAIN THEN
      REWRITE_TAC[IM_ADD; RE_ADD; IM_CX; RE_CX] THEN
      CONJ_TAC THENL
       [COMPLEX_DIFF_TAC THEN CONV_TAC COMPLEX_RING; ASM_REAL_ARITH_TAC]];
    ASM_SIMP_TAC[CGAMMA_RECURRENCE] THEN
    REPEAT(POP_ASSUM MP_TAC) THEN CONV_TAC COMPLEX_FIELD]);;

(* ------------------------------------------------------------------------- *)
(* The duplication formula: step (b). The product cgamma(w) cgamma(w + 1/2)  *)
(* is the function 2^(1 - 2 w) sqrt(pi) cgamma(2 w) of w (CGAMMA_LEGENDRE).  *)
(* The product rule on each of the two gives its derivative at z, which is   *)
(* (psi(z) + psi(z + 1/2)) N on the one side and (2 psi(2 z) - 2 log 2) N    *)
(* on the other, with N = cgamma(z) cgamma(z + 1/2), and N is not 0.         *)
(* ------------------------------------------------------------------------- *)

let DIGAMMA_LEGENDRE = prove
 (`!z. (Im z = &0 ==> &0 < Re z)
       ==> complex_derivative lgamma z +
           complex_derivative lgamma (z + Cx(&1) / Cx(&2)) =
           Cx(&2) * complex_derivative lgamma (Cx(&2) * z) -
           Cx(&2 * log(&2))`,
  GEN_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `(Im(z + Cx(&1) / Cx(&2)) = &0 ==> &0 < Re(z + Cx(&1) / Cx(&2))) /\
    (Im(Cx(&2) * z) = &0 ==> &0 < Re(Cx(&2) * z))`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[GSYM CX_DIV; IM_ADD; RE_ADD; IM_CX; RE_CX; IM_MUL_CX;
                RE_MUL_CX] THEN
    ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`\w. cgamma w * cgamma(w + Cx(&1) / Cx(&2))`; `z:complex`;
    `cgamma z *
     Cx(&1) * complex_derivative lgamma (z + Cx(&1) / Cx(&2)) *
     cgamma(z + Cx(&1) / Cx(&2)) +
     (complex_derivative lgamma z * cgamma z) * cgamma(z + Cx(&1) / Cx(&2))`;
    `Cx(&2) cpow (Cx(&1) - Cx(&2) * z) *
     Cx(sqrt pi) *
     Cx(&2) * complex_derivative lgamma (Cx(&2) * z) * cgamma(Cx(&2) * z) +
     (--Cx(&2 * log(&2)) * Cx(&2) cpow (Cx(&1) - Cx(&2) * z)) *
     Cx(sqrt pi) * cgamma(Cx(&2) * z)`]
   COMPLEX_DERIVATIVE_UNIQUE_AT) THEN
  ANTS_TAC THENL
   [CONJ_TAC THENL
     [MATCH_MP_TAC HAS_COMPLEX_DERIVATIVE_MUL_AT THEN
      ASM_SIMP_TAC[DIGAMMA_CGAMMA; ETA_AX] THEN
      MATCH_MP_TAC DIGAMMA_CGAMMA_CHAIN THEN ASM_REWRITE_TAC[] THEN
      COMPLEX_DIFF_TAC THEN CONV_TAC COMPLEX_RING;
      REWRITE_TAC[CGAMMA_LEGENDRE] THEN
      MATCH_MP_TAC HAS_COMPLEX_DERIVATIVE_MUL_AT THEN CONJ_TAC THENL
       [COMPLEX_DIFF_TAC THEN REWRITE_TAC[CX_INJ; CX_MUL] THEN
        SIMP_TAC[GSYM CX_LOG; REAL_ARITH `&0 < &2`] THEN
        CONV_TAC REAL_RAT_REDUCE_CONV THEN CONV_TAC COMPLEX_RING;
        MATCH_MP_TAC HAS_COMPLEX_DERIVATIVE_LMUL_AT THEN
        MATCH_MP_TAC DIGAMMA_CGAMMA_CHAIN THEN ASM_REWRITE_TAC[] THEN
        COMPLEX_DIFF_TAC THEN CONV_TAC COMPLEX_RING]];
    MP_TAC(SPEC `z:complex` CGAMMA_LEGENDRE) THEN
    MP_TAC(SPEC `z + Cx(&1) / Cx(&2)` DIGAMMA_CGAMMA_NZ) THEN
    MP_TAC(SPEC `z:complex` DIGAMMA_CGAMMA_NZ) THEN
    ASM_REWRITE_TAC[] THEN CONV_TAC COMPLEX_FIELD]);;

(* ------------------------------------------------------------------------- *)
(* psi on the positive real axis: step (c). psi(x) cgamma(x) is the limit    *)
(* of the difference quotients of cgamma along the real axis, which are      *)
(* real (REAL_GAMMA, REAL_LIM), and cgamma(x) = gamma x is real and not 0.   *)
(* Then the chain rule for log(gamma x), with the real derivative            *)
(* psi(x) gamma(x) of gamma at x.                                            *)
(* ------------------------------------------------------------------------- *)

let DIGAMMA_REAL = prove
 (`!x. &0 < x ==> real(complex_derivative lgamma (Cx x))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`gamma x`; `complex_derivative lgamma (Cx x)`]
    REAL_MUL_CX) THEN
  ASM_SIMP_TAC[GAMMA_POS_LT; REAL_LT_IMP_NZ] THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN
  REWRITE_TAC[CX_GAMMA] THEN ONCE_REWRITE_TAC[COMPLEX_MUL_SYM] THEN
  MATCH_MP_TAC(ISPEC `at (Cx x) within real` REAL_LIM) THEN
  EXISTS_TAC `\y. (cgamma y - cgamma(Cx x)) / (y - Cx x)` THEN
  REWRITE_TAC[GSYM HAS_COMPLEX_DERIVATIVE_WITHIN; TRIVIAL_LIMIT_WITHIN_REAL;
              REAL_CX] THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC HAS_COMPLEX_DERIVATIVE_AT_WITHIN THEN
    MATCH_MP_TAC DIGAMMA_CGAMMA THEN ASM_REWRITE_TAC[RE_CX];
    REWRITE_TAC[EVENTUALLY_WITHIN] THEN EXISTS_TAC `&1` THEN
    SIMP_TAC[IN; REAL_CX; REAL_SUB; REAL_DIV; REAL_LT_01; REAL_GAMMA]]);;

let DIGAMMA_LOG_GAMMA = prove
 (`!x. &0 < x
       ==> ((log o gamma) has_real_derivative
            Re(complex_derivative lgamma (Cx x))) (atreal x)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `(gamma has_real_derivative
     Re(complex_derivative lgamma (Cx x)) * gamma x) (atreal x)`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL
     [`cgamma`; `complex_derivative lgamma (Cx x) * cgamma(Cx x)`; `x:real`]
     HAS_REAL_DERIVATIVE_FROM_COMPLEX_AT) THEN
    ASM_SIMP_TAC[REAL_GAMMA; DIGAMMA_CGAMMA; RE_CX] THEN
    REWRITE_TAC[o_DEF; GSYM CX_GAMMA; RE_CX; RE_MUL_CX; ETA_AX];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`gamma`; `log`; `Re(complex_derivative lgamma (Cx x)) * gamma x`;
    `inv(gamma x)`; `x:real`] REAL_DIFF_CHAIN_ATREAL) THEN
  ASM_SIMP_TAC[HAS_REAL_DERIVATIVE_LOG; GAMMA_POS_LT] THEN
  MATCH_MP_TAC EQ_IMP THEN AP_THM_TAC THEN AP_TERM_TAC THEN
  MP_TAC(SPEC `x:real` GAMMA_POS_LT) THEN ASM_REWRITE_TAC[] THEN
  CONV_TAC REAL_FIELD);;

(* ------------------------------------------------------------------------- *)
(* log x - 1/x <= psi(x) <= log x for real x > 0: step (d). log o gamma is   *)
(* convex on the positive real numbers (REAL_LOG_CONVEX_GAMMA,               *)
(* REAL_LOG_CONVEX_ON), and REAL_CONVEX_ON_DERIVATIVE_SECANT_IMP compares    *)
(* its derivative at x with the secant to x + 1 and its derivative at x + 1  *)
(* with the secant to x; gamma(x + 1) = x gamma(x) and DIGAMMA_RECURRENCE.   *)
(* ------------------------------------------------------------------------- *)

let DIGAMMA_REAL_BOUNDS = prove
 (`!x. &0 < x
       ==> log x - inv x <= Re(complex_derivative lgamma (Cx x)) /\
           Re(complex_derivative lgamma (Cx x)) <= log x`,
  GEN_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN `(log o gamma) real_convex_on {t | &0 < t}` ASSUME_TAC THENL
   [MP_TAC(ISPEC `{t | &0 < t}` REAL_LOG_CONVEX_GAMMA) THEN
    REWRITE_TAC[IN_ELIM_THM] THEN MATCH_MP_TAC EQ_IMP THEN
    MATCH_MP_TAC REAL_LOG_CONVEX_ON THEN
    REWRITE_TAC[IN_ELIM_THM; GAMMA_POS_LT; is_realinterval] THEN
    REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `real_segment[x,x + &1] SUBSET {t | &0 < t} /\
    real_segment[x + &1,x] SUBSET {t | &0 < t}`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[REAL_SEGMENT_INTERVAL; SUBSET; IN_REAL_INTERVAL; IN_ELIM_THM;
                REAL_ARITH `x <= x + &1 /\ ~(x + &1 <= x)`] THEN
    ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`log o gamma`; `Re(complex_derivative lgamma (Cx(x + &1)))`;
    `{t | &0 < t}`; `x + &1`; `x:real`]
   REAL_CONVEX_ON_DERIVATIVE_SECANT_IMP) THEN
  MP_TAC(ISPECL
   [`log o gamma`; `Re(complex_derivative lgamma (Cx x))`;
    `{t | &0 < t}`; `x:real`; `x + &1`]
   REAL_CONVEX_ON_DERIVATIVE_SECANT_IMP) THEN
  ASM_SIMP_TAC[DIGAMMA_LOG_GAMMA; HAS_REAL_DERIVATIVE_ATREAL_WITHIN;
               REAL_ARITH `&0 < x ==> &0 < x + &1`; o_THM] THEN
  ASM_SIMP_TAC[GAMMA_RECURRENCE; REAL_LT_IMP_NZ; LOG_MUL; GAMMA_POS_LT;
               CX_ADD; DIGAMMA_RECURRENCE; RE_CX; RE_ADD; GSYM CX_INV] THEN
  REAL_ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* The two values: step (e). psi(n + 1) = psi(1) + H(n) by induction on n    *)
(* from DIGAMMA_RECURRENCE; with DIGAMMA_REAL_BOUNDS at x = n + 1,           *)
(* H(n + 1) - log(n + 1) differs from -psi(1) by at most 1/(n + 1), and it   *)
(* tends to Euler's constant (EULER_MASCHERONI, moved by one place).         *)
(* ------------------------------------------------------------------------- *)

let DIGAMMA_ONE = prove
 (`complex_derivative lgamma (Cx(&1)) = --Cx euler_mascheroni`,
  SUBGOAL_THEN
   `!n. complex_derivative lgamma (Cx(&n) + Cx(&1)) =
        complex_derivative lgamma (Cx(&1)) + Cx(sum(1..n) (\k. inv(&k)))`
  ASSUME_TAC THENL
   [INDUCT_TAC THEN
    REWRITE_TAC[SUM_CLAUSES_NUMSEG; ARITH; ARITH_RULE `1 <= SUC n`;
                COMPLEX_ADD_LID; COMPLEX_ADD_RID; GSYM REAL_OF_NUM_SUC;
                CX_ADD; CX_INV] THEN
    MP_TAC(SPEC `Cx(&n) + Cx(&1)` DIGAMMA_RECURRENCE) THEN
    REWRITE_TAC[RE_ADD; RE_CX; IM_ADD; IM_CX] THEN ANTS_TAC THENL
     [MP_TAC(SPEC `n:num` REAL_POS) THEN REAL_ARITH_TAC;
      DISCH_THEN SUBST1_TAC THEN ASM_REWRITE_TAC[COMPLEX_ADD_ASSOC]];
    ALL_TAC] THEN
  MP_TAC(SPEC `1` (MATCH_MP REAL_SEQ_OFFSET EULER_MASCHERONI)) THEN
  REWRITE_TAC[GSYM ADD1; SUM_CLAUSES_NUMSEG; ARITH_RULE `1 <= SUC n`;
              GSYM REAL_OF_NUM_SUC] THEN
  DISCH_TAC THEN
  MP_TAC(SPEC `&1` DIGAMMA_REAL) THEN REWRITE_TAC[REAL_LT_01; REAL] THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN REWRITE_TAC[GSYM CX_NEG; CX_INJ] THEN
  MATCH_MP_TAC(REAL_ARITH `--p:real = g ==> p = --g`) THEN
  MATCH_MP_TAC(ISPEC `sequentially` REALLIM_UNIQUE) THEN
  EXISTS_TAC
   `\i. (sum(1..i) (\k. inv(&k)) + inv(&i + &1)) - log(&i + &1)` THEN
  ASM_REWRITE_TAC[TRIVIAL_LIMIT_SEQUENTIALLY] THEN
  ONCE_REWRITE_TAC[REALLIM_NULL] THEN
  MATCH_MP_TAC REALLIM_NULL_COMPARISON THEN
  EXISTS_TAC `\n. inv(&n + &1)` THEN
  REWRITE_TAC[REALLIM_1_OVER_N_OFFSET] THEN
  MATCH_MP_TAC ALWAYS_EVENTUALLY THEN X_GEN_TAC `n:num` THEN
  MP_TAC(SPEC `&n + &1` DIGAMMA_REAL_BOUNDS) THEN
  ASM_REWRITE_TAC[CX_ADD; RE_ADD; RE_CX] THEN
  MP_TAC(SPEC `n:num` REAL_POS) THEN REAL_ARITH_TAC);;

let DIGAMMA_HALF = prove
 (`complex_derivative lgamma (Cx(&1 / &2)) =
   --Cx(euler_mascheroni + &2 * log(&2))`,
  MP_TAC(SPEC `Cx(&1 / &2)` DIGAMMA_LEGENDRE) THEN
  REWRITE_TAC[GSYM CX_DIV; GSYM CX_ADD; GSYM CX_MUL; RE_CX; IM_CX] THEN
  CONV_TAC REAL_RAT_REDUCE_CONV THEN
  REWRITE_TAC[DIGAMMA_ONE; CX_ADD; CX_MUL; CX_NEG] THEN
  CONV_TAC COMPLEX_RING);;

prioritize_real();;
prioritize_num();;
