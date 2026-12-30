(* ========================================================================= *)
(* The argument of the gamma function in a vertical strip: the imaginary     *)
(* part of log Gamma(x + i y) is y log |y| - y up to a bounded term.         *)
(*                                                                           *)
(*   GARG_IM_LGAMMA                                                          *)
(*     |- ?C. !x y. &0 <= x /\ x <= &1 /\ &1 <= abs y                        *)
(*                  ==> abs(Im(lgamma(Cx x + ii * Cx y)) -                   *)
(*                          (y * log(abs y) - y)) <= C                       *)
(*                                                                           *)
(* In the usual notation: there is a constant C such that                    *)
(*   | Im log Gamma(x + i y) - (y log |y| - y) | <= C                        *)
(* for all real numbers x and y with 0 <= x <= 1 and |y| >= 1. This is       *)
(* what the count of the zeros of the zeta function takes from Stirling's    *)
(* formula: in the Riemann-von Mangoldt formula the main term                *)
(* (T / 2 pi) log(T / 2 pi) - T / 2 pi comes from the argument of the factor *)
(* pi^(-s/2) Gamma(s/2) of the functional equation, at the points            *)
(* s/2 = x + i y with y = T/2 and y = -T/2 (Extras/zero_counting.ml). See    *)
(* E. C. Titchmarsh, The theory of the Riemann zeta-function (1951),         *)
(* chapter IX, and H. Davenport, Multiplicative number theory (1967), the    *)
(* chapters on the gamma function and on the number N(T). In the statement:  *)
(*                                                                           *)
(* - lgamma is the logarithm of the gamma function of Multivariate/gamma.ml  *)
(*   of HOL Light: lgamma z is the limit, as n grows, of                     *)
(*     z log n - log z - (log((1 + z) / 1) + ... + log((n + z) / n))         *)
(*   with the principal logarithm, for every z that is not one of            *)
(*   0, -1, -2, ... (LGAMMA). It is holomorphic off the real numbers z <= 0  *)
(*   (COMPLEX_DIFFERENTIABLE_AT_LGAMMA), and cgamma z = cexp(lgamma z)       *)
(*   there, where cgamma is the gamma function (CGAMMA_LGAMMA). So           *)
(*   Im(lgamma z) is the argument of Gamma(z) that is continuous off the     *)
(*   real numbers z <= 0 and is 0 for real z > 0.                            *)
(* - Cx embeds the real numbers in the complex numbers, ii is the imaginary  *)
(*   unit, Im the imaginary part, log the natural logarithm of a positive    *)
(*   real number and abs the absolute value of a real number.                *)
(* - y may be negative: the term y log |y| - y is an odd function of y. The  *)
(*   proof gives C = 4.                                                      *)
(*                                                                           *)
(* Stirling's formula is in Multivariate/gamma.ml with its remainder as an   *)
(* integral (LGAMMA_STIRLING). Here it is needed with a bounded error, in    *)
(* the part of the right half-plane that is away from the real axis:         *)
(*                                                                           *)
(*   GARG_LGAMMA_STIRLING                                                    *)
(*     |- !z. &0 <= Re z /\ &1 <= abs(Im z)                                  *)
(*            ==> norm(lgamma z -                                            *)
(*                     ((z - Cx(&1) / Cx(&2)) * clog z - z +                 *)
(*                      Cx(log(&2 * pi) / &2))) <= &1 / &2                   *)
(*                                                                           *)
(* The route. LGAMMA_STIRLING with p = 1 says that for every z off the real  *)
(* numbers z <= 0                                                            *)
(*   log Gamma(z) = (z - 1/2) log z - z + log(2 pi) / 2                      *)
(*                  + 1 / (12 z) - I(z) / 3,                                 *)
(* where log z is the principal logarithm, I(z) is the integral over t >= 0  *)
(* of B3(t - [t]) / (z + t)^3, [t] is the integer part of t and              *)
(* B3(u) = u^3 - 3 u^2 / 2 + u / 2 is the third Bernoulli polynomial. Let    *)
(* z = x + i y with x >= 0 and |y| >= 1.                                     *)
(* (a) |B3(u)| <= 1/4 for 0 <= u <= 1 (GARG_BERNOULLI_3, a case of           *)
(*     BERNOULLI_BOUND). For t >= 0, |z + t|^2 = (x + t)^2 + y^2 is at least *)
(*     1 + t^2 and at least 1, so that |z + t|^3 >= 1 + t^2                  *)
(*     (GARG_NORM_SHIFT). So the integrand of I(z), continued by 0 to t < 0, *)
(*     is at most                                                            *)
(*     (1/4) / (1 + t^2) in absolute value on the real line, and the         *)
(*     integral of 1 / (1 + t^2) over the real line is pi                    *)
(*     (HAS_REAL_INTEGRAL_INV_ONE_PLUS_SQUARE). Hence |I(z)| <= pi / 4       *)
(*     (GARG_STIRLING_REMAINDER).                                            *)
(* (b) |1 / (12 z)| <= 1/12, as |z| >= |y| >= 1. With (a), the error of      *)
(*     Stirling's formula is at most 1/12 + pi/12 <= 1/2                     *)
(*     (GARG_LGAMMA_STIRLING).                                               *)
(* (c) The imaginary part of (z - 1/2) log z is                              *)
(*     (x - 1/2) arg z + y log |z|, where -pi < arg z <= pi. If also         *)
(*     x <= 1, then the first term is at most pi/2 in absolute value, and    *)
(*     |y| <= |z| <= |y| + 1 gives                                           *)
(*       0 <= log |z| - log |y| <= log(1 + 1/|y|) <= 1/|y|,                  *)
(*     so that y log |z| differs from y log |y| by at most 1                 *)
(*     (GARG_IM_MAIN_TERM).                                                  *)
(* (d) The imaginary part of -z + log(2 pi) / 2 is -y. Together:             *)
(*       | Im log Gamma(z) - (y log |y| - y) | <= 1/2 + pi/2 + 1 <= 4.       *)
(*                                                                           *)
(* The textbooks have more: the term (x - 1/2) (pi/2) sgn y and an error     *)
(* O(1/|y|). That is not proved here; the application has an error term      *)
(* O(log T) of its own.                                                      *)
(*                                                                           *)
(* Lemmas:                                                                   *)
(*   GARG_BERNOULLI_3         |B3(u)| <= 1/4 for the fractional part u of a  *)
(*                            real number                                    *)
(*   GARG_NORM_SHIFT          |z + t|^3 >= 1 + t^2 for Re z >= 0,            *)
(*                            |Im z| >= 1 and t >= 0                         *)
(*   GARG_STIRLING_REMAINDER  |I(z)| <= pi / 4 for these z                   *)
(*   GARG_LGAMMA_STIRLING     Stirling's formula with the error 1/2, for     *)
(*                            these z                                        *)
(*   GARG_IM_MAIN_TERM        Im((z - 1/2) log z) is y log |y| up to         *)
(*                            pi / 2 + 1, for 0 <= Re z <= 1, |Im z| >= 1    *)
(*                                                                           *)
(* Needs Multivariate/gamma.ml of HOL Light (lgamma, LGAMMA_STIRLING,        *)
(* LGAMMA_STIRLING_INTEGRALS_EXIST) and no file of the repository. Of the    *)
(* files that gamma.ml reads, the proofs cite Multivariate/realanalysis.ml   *)
(* (BERNOULLI_BOUND, BERNOULLI_CONV, HAS_REAL_INTEGRAL_INV_ONE_PLUS_SQUARE,  *)
(* HAS_REAL_INTEGRAL_LMUL), Multivariate/integration.ml                      *)
(* (INTEGRAL_NORM_BOUND_INTEGRAL, INTEGRAL_RESTRICT_UNIV,                    *)
(* INTEGRABLE_RESTRICT_UNIV), Multivariate/transcendentals.ml (CLOG_WORKS,   *)
(* RE_CLOG, LOG_MUL, LOG_LE, LOG_MONO_LE_IMP, PI_APPROX_32),                 *)
(* Multivariate/complex_algebra.ml (COMPLEX_NORM_GE_RE_IM,                   *)
(* COMPLEX_NORM_LE_RE_IM, COMPLEX_SQNORM) and Library/floor.ml (FLOOR_FRAC). *)
(* Priority: real.                                                           *)
(* ========================================================================= *)

(* This file reads no file of the repository. A file that needs it beside    *)
(* files of the repository names those first: they read the proof of the     *)
(* Riemann hypothesis and with it Multivariate/make_complex.ml of HOL Light, *)
(* which must be read before the files that need parts of it.                *)

type_invention_error := false;;
needs "Multivariate/gamma.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* The third Bernoulli polynomial at the fractional part of a real number:   *)
(* BERNOULLI_BOUND gives max(3/2, 1) |B2(0)| = (3/2) (1/6) = 1/4.            *)
(* ------------------------------------------------------------------------- *)

let GARG_BERNOULLI_3 = prove
 (`!t. abs(bernoulli 3 (frac t)) <= &1 / &4`,
  GEN_TAC THEN MP_TAC(SPECL [`3`; `frac t`] BERNOULLI_BOUND) THEN
  SIMP_TAC[IN_REAL_INTERVAL; REAL_LT_IMP_LE; FLOOR_FRAC] THEN
  CONV_TAC NUM_REDUCE_CONV THEN
  REWRITE_TAC[BERNOULLI_CONV `bernoulli 2 (&0)`] THEN REAL_ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* For Re z >= 0, |Im z| >= 1 and t >= 0:                                    *)
(* |z + t|^3 >= |z + t|^2 = (Re z + t)^2 + (Im z)^2 >= 1 + t^2, the first    *)
(* as |z + t| >= |Im z| >= 1.                                                *)
(* ------------------------------------------------------------------------- *)

let GARG_NORM_SHIFT = prove
 (`!z t. &0 <= Re z /\ &1 <= abs(Im z) /\ &0 <= t
         ==> &1 + t pow 2 <= norm(z + Cx t) pow 3`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC REAL_LE_TRANS THEN
  EXISTS_TAC `norm(z + Cx t) pow 2` THEN CONJ_TAC THENL
   [REWRITE_TAC[COMPLEX_SQNORM; RE_ADD; IM_ADD; RE_CX; IM_CX;
                REAL_ADD_RID] THEN
    MATCH_MP_TAC(REAL_ARITH
     `t pow 2 <= (x + t) pow 2 /\ &1 pow 2 <= abs y pow 2
      ==> &1 + t pow 2 <= (x + t) pow 2 + y pow 2`) THEN
    CONJ_TAC THEN MATCH_MP_TAC REAL_POW_LE2 THEN ASM_REAL_ARITH_TAC;
    MATCH_MP_TAC REAL_POW_MONO THEN CONV_TAC NUM_REDUCE_CONV THEN
    MP_TAC(SPEC `z + Cx t` COMPLEX_NORM_GE_RE_IM) THEN
    REWRITE_TAC[IM_ADD; IM_CX; REAL_ADD_RID] THEN ASM_REAL_ARITH_TAC]);;

(* ------------------------------------------------------------------------- *)
(* The remainder of Stirling's formula with p = 1, for Re z >= 0 and         *)
(* |Im z| >= 1: step (a). The integral over t >= 0 is the integral over the  *)
(* real line of the integrand continued by 0 (INTEGRAL_RESTRICT_UNIV), which *)
(* is integrable by LGAMMA_STIRLING_INTEGRALS_EXIST, and there               *)
(* INTEGRAL_NORM_BOUND_INTEGRAL compares it with (1/4) / (1 + t^2), whose    *)
(* integral is pi / 4.                                                       *)
(* ------------------------------------------------------------------------- *)

let GARG_STIRLING_REMAINDER = prove
 (`!z. &0 <= Re z /\ &1 <= abs(Im z)
       ==> norm(integral {t | &0 <= drop t}
                         (\t. Cx(bernoulli 3 (frac(drop t))) /
                              (z + Cx(drop t)) pow 3)) <= pi / &4`,
  REPEAT STRIP_TAC THEN
  ONCE_REWRITE_TAC[GSYM INTEGRAL_RESTRICT_UNIV] THEN
  SUBGOAL_THEN
   `((\t. lift(&1 / &4 * inv(&1 + drop t pow 2))) has_integral
     lift(&1 / &4 * pi)) (:real^1)`
  ASSUME_TAC THENL
   [MP_TAC(SPEC `&1 / &4` (MATCH_MP HAS_REAL_INTEGRAL_LMUL
      HAS_REAL_INTEGRAL_INV_ONE_PLUS_SQUARE)) THEN
    REWRITE_TAC[has_real_integral; IMAGE_LIFT_UNIV; o_DEF];
    ALL_TAC] THEN
  MATCH_MP_TAC REAL_LE_TRANS THEN
  EXISTS_TAC `drop(integral (:real^1)
                (\t. lift(&1 / &4 * inv(&1 + drop t pow 2))))` THEN
  CONJ_TAC THENL
   [ALL_TAC;
    FIRST_ASSUM(SUBST1_TAC o MATCH_MP INTEGRAL_UNIQUE) THEN
    REWRITE_TAC[LIFT_DROP] THEN REAL_ARITH_TAC] THEN
  MATCH_MP_TAC INTEGRAL_NORM_BOUND_INTEGRAL THEN
  REWRITE_TAC[INTEGRABLE_RESTRICT_UNIV; IN_UNIV] THEN REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC LGAMMA_STIRLING_INTEGRALS_EXIST THEN
    CONV_TAC NUM_REDUCE_CONV THEN ASM_REAL_ARITH_TAC;
    FIRST_ASSUM(ACCEPT_TAC o MATCH_MP HAS_INTEGRAL_INTEGRABLE);
    ALL_TAC] THEN
  X_GEN_TAC `t:real^1` THEN REWRITE_TAC[IN_ELIM_THM; LIFT_DROP] THEN
  COND_CASES_TAC THENL
   [ALL_TAC;
    SIMP_TAC[NORM_0; REAL_LE_MUL; REAL_LE_DIV; REAL_LE_INV_EQ; REAL_LE_ADD;
             REAL_POS; REAL_LE_POW_2]] THEN
  REWRITE_TAC[COMPLEX_NORM_DIV; COMPLEX_NORM_CX; COMPLEX_NORM_POW;
              real_div] THEN
  MATCH_MP_TAC REAL_LE_MUL2 THEN
  REWRITE_TAC[REAL_ABS_POS; REAL_LE_INV_EQ; GARG_BERNOULLI_3;
              GSYM real_div] THEN
  SIMP_TAC[REAL_POW_LE; NORM_POS_LE] THEN MATCH_MP_TAC REAL_LE_INV2 THEN
  ASM_SIMP_TAC[GARG_NORM_SHIFT; REAL_LE_POW_2;
               REAL_ARITH `&0 <= u ==> &0 < &1 + u`]);;

(* ------------------------------------------------------------------------- *)
(* Stirling's formula with a bounded error, for Re z >= 0 and |Im z| >= 1:   *)
(* step (b). LGAMMA_STIRLING with p = 1 leaves 1 / (12 z) - I(z) / 3, of     *)
(* absolute value at most 1/12 + (pi / 4) / 3 <= 1/12 + 5/12.                *)
(* ------------------------------------------------------------------------- *)

let GARG_LGAMMA_STIRLING = prove
 (`!z. &0 <= Re z /\ &1 <= abs(Im z)
       ==> norm(lgamma z -
                ((z - Cx(&1) / Cx(&2)) * clog z - z +
                 Cx(log(&2 * pi) / &2))) <= &1 / &2`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`z:complex`; `1`] LGAMMA_STIRLING) THEN
  ANTS_TAC THENL [ASM_REAL_ARITH_TAC; DISCH_THEN SUBST1_TAC] THEN
  REWRITE_TAC[VSUM_SING_NUMSEG] THEN CONV_TAC NUM_REDUCE_CONV THEN
  REWRITE_TAC[BERNOULLI_CONV `bernoulli 2 (&0)`; COMPLEX_POW_1] THEN
  CONV_TAC REAL_RAT_REDUCE_CONV THEN
  REWRITE_TAC[COMPLEX_RING `(m + a - b) - m:complex = a - b`] THEN
  MATCH_MP_TAC(NORM_ARITH
   `norm(a:complex) <= &1 / &12 /\ norm(b:complex) <= &5 / &12
    ==> norm(a - b) <= &1 / &2`) THEN
  REWRITE_TAC[COMPLEX_NORM_DIV; COMPLEX_NORM_CX] THEN
  CONV_TAC REAL_RAT_REDUCE_CONV THEN CONJ_TAC THENL
   [MP_TAC(SPEC `z:complex` COMPLEX_NORM_GE_RE_IM) THEN STRIP_TAC THEN
    SUBGOAL_THEN `&0 < norm(z:complex)` ASSUME_TAC THENL
     [ASM_REAL_ARITH_TAC; ASM_SIMP_TAC[REAL_LE_LDIV_EQ]] THEN
    ASM_REAL_ARITH_TAC;
    MP_TAC(SPEC `z:complex` GARG_STIRLING_REMAINDER) THEN
    ASM_REWRITE_TAC[] THEN MP_TAC PI_APPROX_32 THEN REAL_ARITH_TAC]);;

(* ------------------------------------------------------------------------- *)
(* The imaginary part of (z - 1/2) log z for 0 <= Re z <= 1 and              *)
(* |Im z| >= 1: step (c). It is (Re z - 1/2) Im(log z) + Im z log |z|, with  *)
(* |Im(log z)| <= pi (CLOG_WORKS) and                                        *)
(* log |Im z| <= log |z| <= log(|Im z| (1 + 1/|Im z|))                       *)
(*            <= log |Im z| + 1/|Im z|        (LOG_MUL, LOG_LE).             *)
(* ------------------------------------------------------------------------- *)

let GARG_IM_MAIN_TERM = prove
 (`!z. &0 <= Re z /\ Re z <= &1 /\ &1 <= abs(Im z)
       ==> abs(Im((z - Cx(&1) / Cx(&2)) * clog z) -
               Im z * log(abs(Im z))) <= pi / &2 + &1`,
  GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPEC `z:complex` COMPLEX_NORM_GE_RE_IM) THEN
  MP_TAC(SPEC `z:complex` COMPLEX_NORM_LE_RE_IM) THEN
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `&0 < abs(Im z) /\ ~(z = Cx(&0))` STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[GSYM COMPLEX_NORM_ZERO] THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  ASM_SIMP_TAC[complex_mul; IM; RE_SUB; IM_SUB; GSYM CX_DIV; RE_CX; IM_CX;
               RE_CLOG; REAL_SUB_RZERO] THEN
  MATCH_MP_TAC(REAL_ARITH
   `abs p <= &1 / &2 * pi /\ abs(m - l) <= &1
    ==> abs((p + m) - l) <= pi / &2 + &1`) THEN
  CONJ_TAC THENL
   [REWRITE_TAC[REAL_ABS_MUL] THEN MATCH_MP_TAC REAL_LE_MUL2 THEN
    REWRITE_TAC[REAL_ABS_POS] THEN
    MP_TAC(SPEC `z:complex` CLOG_WORKS) THEN ASM_REWRITE_TAC[] THEN
    ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  REWRITE_TAC[GSYM REAL_SUB_LDISTRIB; REAL_ABS_MUL] THEN
  ONCE_REWRITE_TAC[REAL_MUL_SYM] THEN ASM_SIMP_TAC[GSYM REAL_LE_RDIV_EQ] THEN
  SUBGOAL_THEN `&0 <= &1 / abs(Im z)` ASSUME_TAC THENL
   [ASM_SIMP_TAC[REAL_LE_DIV; REAL_POS; REAL_LT_IMP_LE]; ALL_TAC] THEN
  MATCH_MP_TAC(REAL_ARITH `l <= m /\ m <= l + e ==> abs(m - l) <= e`) THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC LOG_MONO_LE_IMP THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  MATCH_MP_TAC REAL_LE_TRANS THEN
  EXISTS_TAC `log(abs(Im z) * (&1 + &1 / abs(Im z)))` THEN CONJ_TAC THENL
   [MATCH_MP_TAC LOG_MONO_LE_IMP THEN
    ASM_SIMP_TAC[REAL_ADD_LDISTRIB; REAL_DIV_LMUL; REAL_LT_IMP_NZ] THEN
    ASM_REAL_ARITH_TAC;
    ASM_SIMP_TAC[LOG_MUL; REAL_ARITH `&0 <= d ==> &0 < &1 + d`;
                 REAL_LE_LADD; LOG_LE]]);;

(* ------------------------------------------------------------------------- *)
(* GARG_IM_LGAMMA: C = 4 serves. For z = x + i y the two lemmas give         *)
(* |Im(lgamma z) - (Im((z - 1/2) log z) - y)| <= 1/2 and                     *)
(* |Im((z - 1/2) log z) - y log |y|| <= pi / 2 + 1: step (d).                *)
(* ------------------------------------------------------------------------- *)

let GARG_IM_LGAMMA = prove
 (`?C. !x y. &0 <= x /\ x <= &1 /\ &1 <= abs y
             ==> abs(Im(lgamma(Cx x + ii * Cx y)) -
                     (y * log(abs y) - y)) <= C`,
  EXISTS_TAC `&4` THEN REPEAT STRIP_TAC THEN
  MP_TAC(SPEC `Cx x + ii * Cx y` GARG_LGAMMA_STIRLING) THEN
  MP_TAC(SPEC `Cx x + ii * Cx y` GARG_IM_MAIN_TERM) THEN
  ASM_REWRITE_TAC[RE_ADD; IM_ADD; RE_MUL_II; IM_MUL_II; RE_CX; IM_CX;
                  REAL_NEG_0; REAL_ADD_RID; REAL_ADD_LID] THEN
  DISCH_TAC THEN
  DISCH_THEN(MP_TAC o MATCH_MP (MESON[COMPLEX_NORM_GE_RE_IM; REAL_LE_TRANS]
   `norm(w:complex) <= e ==> abs(Im w) <= e`)) THEN
  REWRITE_TAC[IM_SUB; IM_ADD; IM_MUL_II; RE_CX; IM_CX; REAL_ADD_RID;
              REAL_ADD_LID] THEN
  MP_TAC PI_APPROX_32 THEN ASM_REAL_ARITH_TAC);;

prioritize_real();;
prioritize_num();;
