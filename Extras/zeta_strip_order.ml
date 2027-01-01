(* ========================================================================= *)
(* The order of the Riemann zeta function in the left half of the critical   *)
(* strip, and its moments on the critical line: by the Riemann hypothesis,   *)
(* zeta(s) = O(|t|^(1/2 - Re s + e)) for every e > 0, uniformly in           *)
(* 0 <= Re s <= 1/2, and the integral of |zeta(1/2 + i t)|^(2k) over [0, T]  *)
(* is O(T^(1 + e)) for every k; each also in Littlewood's sharper form.      *)
(*                                                                           *)
(*   ZETA_ORDER_CRITICAL_STRIP                                               *)
(*     |- !e. &0 < e                                                         *)
(*            ==> ?C. !s. &0 <= Re s /\ Re s <= &1 / &2 /\ &1 <= abs(Im s)   *)
(*                        ==> norm(riemann_zeta s)                           *)
(*                            <= C * abs(Im s) rpow (&1 / &2 - Re s + e)     *)
(*   ZETA_ORDER_LITTLEWOOD                                                   *)
(*     |- ?C. !s. &0 <= Re s /\ Re s <= &1 / &2 /\ &3 <= abs(Im s)           *)
(*                ==> norm(riemann_zeta s)                                   *)
(*                    <= abs(Im s) rpow (&1 / &2 - Re s) *                   *)
(*                       exp(C * log(abs(Im s)) / log(log(abs(Im s))))       *)
(*   ZETA_MOMENTS                                                            *)
(*     |- !k e. &0 < e                                                       *)
(*              ==> ?C. !T. &1 <= T                                          *)
(*                          ==> real_integral (real_interval[&0,T])          *)
(*                                (\t. norm(riemann_zeta                     *)
(*                                           (Cx(&1 / &2) + ii * Cx t)) pow  *)
(*                                     (2 * k))                              *)
(*                              <= C * T rpow (&1 + e)                       *)
(*   ZETA_MOMENTS_LITTLEWOOD                                                 *)
(*     |- !k. ?C. !T. &3 <= T                                                *)
(*                    ==> real_integral (real_interval[&0,T])                *)
(*                          (\t. norm(riemann_zeta                           *)
(*                                     (Cx(&1 / &2) + ii * Cx t)) pow k)     *)
(*                        <= T * exp(C * log T / log(log T))                 *)
(*                                                                           *)
(* In the usual notation, s = sigma + i t with real numbers sigma and t:     *)
(*   zeta(sigma + i t) = O(|t|^(1/2 - sigma + e)) for every e > 0,           *)
(*     uniformly in 0 <= sigma <= 1/2, for |t| >= 1;                         *)
(*   |zeta(sigma + i t)| <= |t|^(1/2 - sigma) exp(C log |t| / log log |t|)   *)
(*     for 0 <= sigma <= 1/2 and |t| >= 3, with a constant C;                *)
(*   the integral of |zeta(1/2 + i t)|^(2k) over 0 <= t <= T is              *)
(*     O(T^(1 + e)), for every natural number k and every e > 0, T >= 1;     *)
(*   the integral of |zeta(1/2 + i t)|^k over 0 <= t <= T is at most         *)
(*     T exp(C log T / log log T) for T >= 3, with a constant C for each     *)
(*     natural number k.                                                     *)
(* The first statement is about the function mu of E. Lindelof, the order    *)
(* of zeta on the vertical lines: mu(sigma) is the lower bound of the        *)
(* numbers m with zeta(sigma + i t) = O(|t|^m). It says that                 *)
(* mu(sigma) <= 1/2 - sigma for 0 <= sigma <= 1/2, and for sigma >= 1/2 the  *)
(* Lindelof hypothesis says that mu(sigma) <= 0                              *)
(* (LINDELOF_HYPOTHESIS_HALFPLANE of Extras/lindelof_hypothesis.ml). In the  *)
(* books these are equalities, and mu(sigma) = 1/2 - sigma for sigma < 0 as  *)
(* well (E. C. Titchmarsh, The theory of the Riemann zeta-function, chapter  *)
(* V for the order of zeta in the critical strip and chapter XIII for the    *)
(* Lindelof hypothesis); the lower bounds for mu, which need no hypothesis,  *)
(* and the half-plane Re s < 0 are not proved here. The third statement is   *)
(* the Lindelof hypothesis in the form of the mean values: in the books      *)
(* the hypothesis is equivalent to it (Titchmarsh, chapter XIII; G. H.       *)
(* Hardy and J. E. Littlewood, "The approximate functional equation in the   *)
(* theory of the zeta-function, with applications to the divisor-problems    *)
(* of Dirichlet and Piltz", Proceedings of the London Mathematical Society   *)
(* (2) 21 (1923), 39-74). Here only the direction from the bound on the      *)
(* critical line to the mean values is proved, which is an integration;      *)
(* nothing is said about lower bounds or about the asymptotic size of the    *)
(* moments. The second and the fourth statement have, in the place of        *)
(* |t|^e and T^e, the factor exp(C log |t| / log log |t|) of Littlewood's    *)
(* bound for zeta on the critical line, which is smaller than every power    *)
(* |t|^e (Extras/littlewood_critical_line.ml; Titchmarsh, chapter XIV).      *)
(* The constants C are only said to exist.                                   *)
(*                                                                           *)
(* The Riemann hypothesis is a theorem of this repository                    *)
(* (RH_MAIN_RIEMANN_HYPOTHESIS, RH/riemann_hypothesis.ml), so the statements *)
(* have no hypothesis. They are consequences of it through the bounds for    *)
(* zeta in the closed half-plane Re s >= 1/2, LINDELOF_HYPOTHESIS and        *)
(* LINDELOF_HYPOTHESIS_HALFPLANE of Extras/lindelof_hypothesis.ml and        *)
(* LITTLEWOOD_ZETA_CRITICAL_LINE and LITTLEWOOD_ZETA_HALFPLANE of            *)
(* Extras/littlewood_critical_line.ml: the functional equation carries       *)
(* them to the left half of the critical strip. In the statements:           *)
(*                                                                           *)
(* - riemann_zeta is the zeta function of HOL Light (Multivariate/zeta.ml),  *)
(*   a function on the whole plane; Cx embeds the real numbers in the        *)
(*   complex numbers, ii is the imaginary unit, norm is the absolute value   *)
(*   of a complex number, rpow is the power with a real exponent and log     *)
(*   is the natural logarithm.                                               *)
(* - real_integral (real_interval[&0,T]) f is the integral of f over the     *)
(*   interval [0, T] (Multivariate/realanalysis.ml of HOL Light). The        *)
(*   integrands are continuous functions of t, as zeta is continuous off     *)
(*   its pole at 1, so that the integrals exist (in the proof of             *)
(*   ZO_MOMENT_BOUND).                                                       *)
(* - The condition |t| >= 1 keeps s away from the pole of zeta at 1, and     *)
(*   |t| >= 3 makes log log |t| positive (log log 3 is about 0.094).         *)
(* - The constants C depend on e and on k only. In ZETA_MOMENTS the          *)
(*   exponent of |zeta| is 2k, as in the books; ZETA_MOMENTS_LITTLEWOOD is   *)
(*   stated for every exponent k.                                            *)
(*                                                                           *)
(* The proofs, in the order of the file. Let Z(s) = (s - 1) zeta(s), the     *)
(* entire function rh_zeta_continuation of RH/rh_rational.ml, and            *)
(*   G(s) = (s/2) pi^(-s/2) Gamma(s/2),                                      *)
(* so that G Z is Riemann's function xi. In the strip 0 < Re s < 1 the       *)
(* functional equation is G(s) Z(s) = G(1 - s) Z(1 - s), and G = exp(A) in   *)
(* the half-plane Re s > 0 with the logarithm                                *)
(*   A(s) = log(s/2) - (s/2) log pi + log Gamma(s/2)                         *)
(* of G, which is rvm_gamma_log (RVM_ZETA_HYPOTHESES of                      *)
(* Extras/zero_counting.ml, where the imaginary part of A gives the main     *)
(* term of the count of the zeros). Here the real part of A is needed:       *)
(*   |Z(s)| = exp(Re A(1 - s) - Re A(s)) |Z(1 - s)|.                         *)
(*                                                                           *)
(* The gamma factor. For 0 <= x <= 1 and |t| >= 2                            *)
(*   Re A(1 - x - i t) - Re A(x + i t) = (1/2 - x) log(|t| / 2 pi) + O(1)    *)
(* (ZO_GAMMA_LOG_RE, with the error at most 4). Let z = a + i y with         *)
(* 0 <= a <= 1/2 and |y| >= 1. Stirling's formula with a bounded error,      *)
(*   | log Gamma(z) - ((z - 1/2) log z - z + log(2 pi) / 2) | <= 1/2         *)
(* (GARG_LGAMMA_STIRLING of Extras/gamma_argument.ml), has the real part     *)
(*   Re(log z + log Gamma(z))                                                *)
(*     = (a + 1/2) log |z| - y arg z - a + log(2 pi) / 2 + O(1/2),           *)
(* where arg z is the imaginary part of the principal logarithm, and         *)
(* log |y| <= log |z| <= log |y| + log 2, as |y| <= |z| <= 2 |y|. So         *)
(*   | Re(log z + log Gamma(z))                                              *)
(*     - ((a + 1/2) log |y| - y arg z - a + log(2 pi) / 2) | <= 3/2          *)
(* (ZO_LGAMMA_RE). This is used at the points z = s/2 and 1/2 - z =          *)
(* (1 - s)/2, which lie on different sides of the real axis in the closed    *)
(* right half-plane: so arg z + arg(1/2 - z) = arg w for the product         *)
(* w = z (1/2 - z) (CLOG_MUL_SIMPLE), where                                  *)
(*   Re w = a (1/2 - a) + y^2 >= y^2,   |Im w| = |y| |1/2 - 2 a| <= |y| / 2. *)
(* A point w of the open right half-plane has |arg w| <= |Im w| / Re w,      *)
(* as Im w / Re w = tan(arg w) and |atn u| <= |u| (ZO_CLOG_IM_BOUND). Hence  *)
(*   | y (arg z + arg(1/2 - z)) | <= 1/2                                     *)
(* (ZO_ARG_PAIR): the terms pi |y| / 2 of Stirling's formula for the two     *)
(* points cancel. With a = x/2 and y = t/2 the rest is linear: the terms     *)
(* with log |y| = log(|t| / 2) and with log pi make                          *)
(* (1/2 - x) log(|t| / 2 pi), and the terms -a make -(1/2 - x), at most 1/2  *)
(* in absolute value. Together 3/2 + 3/2 + 1/2 + 1/2 = 4.                    *)
(*                                                                           *)
(* The reflection. Let 0 < Re s <= 1/2 and t = Im s with |t| >= 2. For       *)
(* 0 <= Re w <= 2 and |Im w| >= 1,                                           *)
(*   |Im w| |zeta(w)| <= |Z(w)| <= 2 |Im w| |zeta(w)|                        *)
(* (LWC_ZETA_STRIP of Extras/littlewood_critical_line.ml), and               *)
(* log(|t| / 2 pi) <= log |t|. So with the constant C of the gamma factor    *)
(*   |t| |zeta(s)| <= |Z(s)| <= e^C |t|^(1/2 - Re s) |Z(1 - s)|              *)
(*                 <= e^C |t|^(1/2 - Re s) 2 |t| |zeta(1 - s)|,              *)
(* that is |zeta(s)| <= 2 e^C |t|^(1/2 - Re s) |zeta(1 - s)|                 *)
(* (ZO_ZETA_REFLECT).                                                        *)
(*                                                                           *)
(* The line Re s = 0. The functional equation is used in the open strip      *)
(* only. Let t /= 0. The function zeta is continuous on the segment from     *)
(* i t to 1/2 + i t, so that a bound M for |zeta(x + i t)|, 0 < x < 1/2,     *)
(* holds at i t as well (ZO_ZETA_EDGE; CONTINUOUS_ON_CLOSURE_NORM_LE). Now   *)
(* let 0 <= Re s <= 1/2, |t| >= 2, and let B be a bound for |zeta(z)| at     *)
(* all z with Re z >= 1/2 and |Im z| = |t|. Then                             *)
(*   |zeta(s)| <= C |t|^(1/2 - Re s) B                                       *)
(* with the constant C of the reflection (ZO_ZETA_LEFT): for Re s > 0 by     *)
(* the reflection, as Re(1 - s) >= 1/2, and for Re s = 0 by continuity, as   *)
(* |t|^(1/2 - x) <= |t|^(1/2) for x > 0.                                     *)
(*                                                                           *)
(* The order. With B = C1 |t|^e (LINDELOF_HYPOTHESIS_HALFPLANE) this is      *)
(* ZETA_ORDER_CRITICAL_STRIP for |t| >= 2. For 1 <= |t| <= 2 the function    *)
(* zeta is bounded on the rectangle 0 <= Re s <= 1/2, |Im s| <= 2, which     *)
(* is compact and does not contain the pole (ZO_ZETA_BOX), and               *)
(* |t|^(1/2 - Re s + e) >= 1. With B = exp(C1 log |t| / log log |t|)         *)
(* (LITTLEWOOD_ZETA_HALFPLANE) it is ZETA_ORDER_LITTLEWOOD: for M >= 0 and   *)
(* t >= 3                                                                    *)
(*   M exp(C log t / log log t) <= exp((log(M + 1) + C) log t / log log t),  *)
(* as log t / log log t >= 1 (ZO_EXP_ABSORB).                                *)
(*                                                                           *)
(* The moments. If |zeta(1/2 + i t)| <= B for 0 <= t <= b, then the          *)
(* integral of |zeta(1/2 + i t)|^k over [0, b] is at most b B^k              *)
(* (ZO_MOMENT_BOUND; REAL_INTEGRAL_UBOUND). For ZETA_MOMENTS let             *)
(* d = e / (2k + 1), let M be a bound for |zeta(1/2 + i t)| on [0, 1]        *)
(* (ZO_ZETA_BOX) and C1 t^d the bound of LINDELOF_HYPOTHESIS for t >= 1:     *)
(* then B = (|M| + |C1|) T^d serves on [0, T], and, as 2 k d <= e,           *)
(*   T B^(2k) = (|M| + |C1|)^(2k) T T^(2 k d)                                *)
(*           <= (|M| + |C1|)^(2k) T^(1 + e).                                 *)
(* For ZETA_MOMENTS_LITTLEWOOD the bound exp(C1 log t / log log t) of        *)
(* LITTLEWOOD_ZETA_CRITICAL_LINE on [3, T] is compared with its value at T.  *)
(* The function log t / log log t is not monotone for t >= 3 (it             *)
(* decreases up to t = e^e), but for 3 <= a <= b                             *)
(*   log a / log log a <= (1 + 1 / log log 3) log b / log log b              *)
(* (ZO_LOG_LOG_HEIGHTS): with u = log a, u' = log b, v = log u,              *)
(* v' = log u' and w = log log 3, so that 0 < w <= v, the inequality         *)
(* log(1 + h) <= h at h = (u' - u) / u gives u (v' - v) <= u' - u, and       *)
(*   u w v' <= u w v + (u' - u) w <= u w v + (u' - u) v <= (w + 1) u' v.     *)
(* So with K = 1 + 1 / log log 3 and a bound M for |zeta(1/2 + i t)| on      *)
(* [0, 3], the number (|M| + 1) exp(|C1| K log T / log log T) serves as B    *)
(* on [0, T], and the factor |M| + 1 goes into the exponent                  *)
(* (ZO_EXP_ABSORB).                                                          *)
(*                                                                           *)
(* Lemmas:                                                                   *)
(*   ZO_LGAMMA_RE          the real part of log(z Gamma(z)) for              *)
(*                         0 <= Re z <= 1/2 and |Im z| >= 1                  *)
(*   ZO_CLOG_IM_BOUND      |arg w| <= |Im w| / Re w for Re w > 0             *)
(*   ZO_ARG_PAIR           |Im z (arg z + arg(1/2 - z))| <= 1/2 for          *)
(*                         0 <= Re z <= 1/2 and Im z /= 0                    *)
(*   ZO_GAMMA_LOG_RE       Re A(1 - x - i t) - Re A(x + i t) is              *)
(*                         (1/2 - x) log(|t| / 2 pi) up to a bounded term    *)
(*   ZO_ZETA_REFLECT       |zeta(s)| <= C |t|^(1/2 - Re s) |zeta(1 - s)| for *)
(*                         0 < Re s <= 1/2 and |t| >= 2                      *)
(*   ZO_ZETA_EDGE          a bound for |zeta(x + i t)|, 0 < x < 1/2, holds   *)
(*                         at i t                                            *)
(*   ZO_ZETA_LEFT          zeta in the strip 0 <= Re s <= 1/2 from a bound   *)
(*                         for zeta at the same height in Re s >= 1/2        *)
(*   ZO_ZETA_BOX           zeta is bounded on a rectangle to the left of 1   *)
(*   ZO_EXP_ABSORB         a constant factor of exp(C log t / log log t)     *)
(*                         goes into the exponent                            *)
(*   ZO_MOMENT_BOUND       the integral of |zeta(1/2 + i t)|^k over [0, b]   *)
(*                         from a bound for zeta on the segment              *)
(*   ZO_LOG_LOG_HEIGHTS    log t / log log t at two heights 3 <= a <= b      *)
(*                                                                           *)
(* Needs: Extras/zero_counting.ml (rvm_gamma_log, RVM_ZETA_HYPOTHESES),      *)
(* Extras/lindelof_hypothesis.ml (LINDELOF_HYPOTHESIS,                       *)
(* LINDELOF_HYPOTHESIS_HALFPLANE), Extras/littlewood_critical_line.ml        *)
(* (LITTLEWOOD_ZETA_CRITICAL_LINE, LITTLEWOOD_ZETA_HALFPLANE,                *)
(* LWC_ZETA_STRIP, LWC_ZETA_HEIGHT) and Extras/gamma_argument.ml             *)
(* (GARG_LGAMMA_STIRLING). Of HOL Light, all in that load:                   *)
(* Multivariate/gamma.ml (lgamma), Multivariate/zeta.ml (riemann_zeta,       *)
(* CONTINUOUS_ON_RIEMANN_ZETA), Examples/mangoldt.ml (LOG_2_BOUNDS),         *)
(* Sieve/nt.ml (LOG_3_LOWER), and Multivariate/cauchy.ml                     *)
(* (IN_INTERVAL_CX_II, IN_SEGMENT_RE_IM) with the files below it:            *)
(* transcendentals.ml (the complex logarithm with CLOG_WORKS, RE_CLOG,       *)
(* CLOG_MUL_SIMPLE, RE_CLOG_POS_LE, RE_CLOG_POS_LT_IMP and IM_CLOG_POS_LE;   *)
(* RE_CEXP, IM_CEXP, NORM_CEXP; TAN_ATN, ATN_ABS_LE_X, COS_POS_PI; log with  *)
(* LOG_MONO_LE_IMP, LOG_MUL, LOG_DIV, LOG_LE, LOG_LT_X, LOG_POS, LOG_POS_LT  *)
(* and EXP_LOG; REAL_EXP_N, REAL_EXP_LE_X; rpow with RPOW_ADD, RPOW_POW,     *)
(* RPOW_RPOW, RPOW_LE2, RPOW_MONO_LE, RPOW_LE_1 and RPOW_POS_LE;             *)
(* PI_APPROX_32), realanalysis.ml (REAL_INTEGRAL_UBOUND,                     *)
(* REAL_INTEGRABLE_CONTINUOUS, REAL_CONTINUOUS_ON, REAL_CONTINUOUS_ON_POW),  *)
(* canal.ml (CONTINUOUS_ON_CX_DROP, CONTINUOUS_ON_COMPLEX_LMUL), convex.ml   *)
(* (CLOSURE_SEGMENT), topology.ml (CONTINUOUS_ON_CLOSURE_NORM_LE,            *)
(* IN_SEGMENT, ENDS_IN_SEGMENT, COMPACT_INTERVAL, COMPACT_CONTINUOUS_IMAGE,  *)
(* COMPACT_IMP_BOUNDED, CONTINUOUS_ON_COMPOSE,                               *)
(* CONTINUOUS_ON_LIFT_NORM_COMPOSE) and complex_algebra.ml                   *)
(* (COMPLEX_NORM_GE_RE_IM, COMPLEX_NORM_LE_RE_IM, COMPLEX_EXPAND); and the   *)
(* core (RAT_LEMMA4, REAL_LE_MUL2, REAL_POW_LE2).                            *)
(* Priority: real.                                                           *)
(* ========================================================================= *)

type_invention_error := false;;
needs "Extras/zero_counting.ml";;
type_invention_error := false;;
needs "Extras/lindelof_hypothesis.ml";;
type_invention_error := false;;
needs "Extras/littlewood_critical_line.ml";;
type_invention_error := false;;
needs "Examples/mangoldt.ml";;
type_invention_error := false;;
needs "Multivariate/cauchy.ml";;
type_invention_error := false;;
needs "Multivariate/gamma.ml";;
type_invention_error := false;;
needs "Multivariate/zeta.ml";;
type_invention_error := false;;
needs "Sieve/nt.ml";;
type_invention_error := false;;
needs "Extras/gamma_argument.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* The real part of log z + log Gamma(z) for z = a + i y with                *)
(* 0 <= a <= 1/2 and |y| >= 1. The real part of Stirling's formula           *)
(* GARG_LGAMMA_STIRLING of Extras/gamma_argument.ml is                       *)
(*   Re(lgamma z) = (a - 1/2) log |z| - y Im(clog z) - a + log(2 pi) / 2     *)
(* up to 1/2, as Re((z - 1/2) clog z) = (a - 1/2) Re(clog z) -               *)
(* y Im(clog z) and Re(clog z) = log |z| (RE_CLOG). And                      *)
(*   0 <= log |z| - log |y| <= log 2 <= 1,                                   *)
(* as |y| <= |z| <= |a| + |y| <= 2 |y| (LOG_MONO_LE_IMP, LOG_MUL;            *)
(* LOG_2_BOUNDS of Examples/mangoldt.ml). So log |y| in the place of log |z| *)
(* costs (a + 1/2) (log |z| - log |y|), which lies between 0 and 1.          *)
(* ------------------------------------------------------------------------- *)

let ZO_LGAMMA_RE = prove
 (`!z. &0 <= Re z /\ Re z <= &1 / &2 /\ &1 <= abs(Im z)
       ==> abs(Re(clog z + lgamma z) -
               ((Re z + &1 / &2) * log(abs(Im z)) - Im z * Im(clog z) -
                Re z + log(&2 * pi) / &2)) <= &3 / &2`,
  GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPEC `z:complex` COMPLEX_NORM_GE_RE_IM) THEN
  MP_TAC(SPEC `z:complex` COMPLEX_NORM_LE_RE_IM) THEN REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `~(z = Cx(&0))` ASSUME_TAC THENL
   [REWRITE_TAC[GSYM COMPLEX_NORM_ZERO] THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN
   `&0 <= log(norm z) - log(abs(Im z)) /\
    log(norm z) - log(abs(Im z)) <= &1`
  STRIP_ASSUME_TAC THENL
   [MP_TAC(SPECL [`abs(Im z)`; `norm(z:complex)`] LOG_MONO_LE_IMP) THEN
    MP_TAC(SPECL [`norm(z:complex)`; `&2 * abs(Im z)`] LOG_MONO_LE_IMP) THEN
    ASM_SIMP_TAC[LOG_MUL; REAL_ARITH `&0 < &2`;
                 REAL_ARITH `&1 <= y ==> &0 < y`] THEN
    MP_TAC LOG_2_BOUNDS THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(SPECL [`Re z + &1 / &2`; `log(norm z) - log(abs(Im z))`]
    REAL_LE_MUL) THEN
  MP_TAC(SPECL [`Re z + &1 / &2`; `&1`; `log(norm z) - log(abs(Im z))`; `&1`]
    REAL_LE_MUL2) THEN
  MP_TAC(SPEC `z:complex` GARG_LGAMMA_STIRLING) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o MATCH_MP (MESON[COMPLEX_NORM_GE_RE_IM; REAL_LE_TRANS]
   `norm(w:complex) <= e ==> abs(Re w) <= e`)) THEN
  ASM_SIMP_TAC[RE_ADD; RE_SUB; complex_mul; RE; RE_CX; IM_CX; IM_SUB;
               GSYM CX_DIV; RE_CLOG; REAL_SUB_RZERO] THEN
  ASM_REAL_ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* The argument of a point w of the open right half-plane. Let               *)
(* th = Im(clog w), the imaginary part of the principal logarithm. Then      *)
(* |th| < pi/2 (RE_CLOG_POS_LT_IMP), and w = exp(clog w) has the real part   *)
(* e^u cos th and the imaginary part e^u sin th with u = Re(clog w)          *)
(* (RE_CEXP, IM_CEXP). So |Im w| / Re w = |tan th|, and                      *)
(* |th| = |atn(tan th)| <= |tan th| (TAN_ATN, ATN_ABS_LE_X).                 *)
(* ------------------------------------------------------------------------- *)

let ZO_CLOG_IM_BOUND = prove
 (`!w. &0 < Re w ==> abs(Im(clog w)) <= abs(Im w) / Re w`,
  GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RE_CLOG_POS_LT_IMP) THEN
  SUBGOAL_THEN `~(w = Cx(&0))` ASSUME_TAC THENL
   [ASM_MESON_TAC[RE_CX; REAL_LT_REFL]; ALL_TAC] THEN
  SUBGOAL_THEN `&0 < cos(Im(clog w))` ASSUME_TAC THENL
   [MATCH_MP_TAC COS_POS_PI THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `abs(Im w) / Re w = abs(tan(Im(clog w)))` SUBST1_TAC THENL
   [MP_TAC(SPEC `clog w` RE_CEXP) THEN MP_TAC(SPEC `clog w` IM_CEXP) THEN
    ASM_SIMP_TAC[CLOG_WORKS] THEN REPEAT(DISCH_THEN SUBST1_TAC) THEN
    ASM_SIMP_TAC[tan; REAL_ABS_DIV; REAL_ABS_MUL; REAL_ABS_EXP;
                 REAL_ARITH `&0 < c ==> abs c = c`] THEN
    MP_TAC(SPEC `Re(clog w)` REAL_EXP_POS_LT) THEN POP_ASSUM MP_TAC THEN
    CONV_TAC REAL_FIELD;
    MP_TAC(SPEC `tan(Im(clog w))` ATN_ABS_LE_X) THEN
    MP_TAC(SPEC `Im(clog w)` TAN_ATN) THEN
    ANTS_TAC THENL
     [ASM_REAL_ARITH_TAC; DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[]]]);;

(* ------------------------------------------------------------------------- *)
(* The arguments of z and 1/2 - z for z = a + i y with 0 <= a <= 1/2 and     *)
(* y /= 0. Both points have real parts >= 0, so that their arguments are     *)
(* at most pi/2 in absolute value (RE_CLOG_POS_LE), and imaginary parts of   *)
(* different signs, so that one argument is >= 0 and the other one is        *)
(* negative (IM_CLOG_POS_LE). So the sum of the arguments lies in            *)
(* (-pi, pi], and it is the argument of the product w = z (1/2 - z)          *)
(* (CLOG_MUL_SIMPLE). Now                                                    *)
(*   Re w = a (1/2 - a) + y^2 >= y^2 > 0,                                    *)
(*   |Im w| = |y| |1/2 - 2 a| <= |y| / 2,                                    *)
(* so that |y| |Im w| <= Re w / 2, and by ZO_CLOG_IM_BOUND                   *)
(*   |y| |arg w| <= |y| |Im w| / Re w <= 1/2.                                *)
(* ------------------------------------------------------------------------- *)

let ZO_ARG_PAIR = prove
 (`!z. &0 <= Re z /\ Re z <= &1 / &2 /\ ~(Im z = &0)
       ==> abs(Im z * (Im(clog z) + Im(clog(Cx(&1 / &2) - z)))) <= &1 / &2`,
  GEN_TAC THEN STRIP_TAC THEN
  ABBREV_TAC `w = Cx(&1 / &2) - z` THEN
  SUBGOAL_THEN `Re w = &1 / &2 - Re z /\ Im w = --(Im z)` STRIP_ASSUME_TAC
  THENL
   [EXPAND_TAC "w" THEN REWRITE_TAC[RE_SUB; IM_SUB; RE_CX; IM_CX] THEN
    REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `~(z = Cx(&0)) /\ ~(w = Cx(&0))` STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN DISCH_THEN(MP_TAC o AP_TERM `Im`) THEN
    ASM_REWRITE_TAC[IM_CX] THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `Im(clog z) + Im(clog w) = Im(clog(z * w))` SUBST1_TAC THENL
   [REWRITE_TAC[GSYM IM_ADD] THEN AP_TERM_TAC THEN CONV_TAC SYM_CONV THEN
    MATCH_MP_TAC CLOG_MUL_SIMPLE THEN ASM_REWRITE_TAC[] THEN
    MP_TAC(SPEC `z:complex` RE_CLOG_POS_LE) THEN
    MP_TAC(SPEC `w:complex` RE_CLOG_POS_LE) THEN
    MP_TAC(SPEC `z:complex` IM_CLOG_POS_LE) THEN
    MP_TAC(SPEC `w:complex` IM_CLOG_POS_LE) THEN
    ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `&0 < Re(z * w) /\ abs(Im z) * abs(Im(z * w)) <= &1 / &2 * Re(z * w)`
  STRIP_ASSUME_TAC THENL
   [ASM_REWRITE_TAC[complex_mul; RE; IM] THEN
    REWRITE_TAC[REAL_ABS_MUL; REAL_ARITH
     `x * --y + y * (&1 / &2 - x) = y * (&1 / &2 - &2 * x) /\
      a - y * --y = a + y pow 2`] THEN
    ONCE_REWRITE_TAC[GSYM REAL_POW2_ABS] THEN REWRITE_TAC[REAL_POW_2] THEN
    MP_TAC(SPECL [`Re z`; `&1 / &2 - Re z`] REAL_LE_MUL) THEN
    MP_TAC(SPECL [`abs(Im z)`; `abs(Im z)`] REAL_LT_MUL) THEN
    MP_TAC(SPECL [`abs(Im z) * abs(Im z)`; `abs(&1 / &2 - &2 * Re z)`;
                  `&1 / &2`] REAL_LE_LMUL) THEN
    ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(SPEC `z * w:complex` ZO_CLOG_IM_BOUND) THEN
  ASM_SIMP_TAC[REAL_LE_RDIV_EQ; REAL_ABS_MUL] THEN DISCH_TAC THEN
  MATCH_MP_TAC REAL_LE_RCANCEL_IMP THEN EXISTS_TAC `Re(z * w)` THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(SPECL [`abs(Im z)`; `abs(Im(clog(z * w))) * Re(z * w)`;
                `abs(Im(z * w))`] REAL_LE_LMUL) THEN
  ASM_REWRITE_TAC[REAL_ABS_POS] THEN ASM_REAL_ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* The real part of the logarithm A = rvm_gamma_log of the gamma factor at   *)
(* the points x + i t and 1 - x - i t, for 0 <= x <= 1 and |t| >= 2. With    *)
(* z = x/2 + i t/2 these points are 2 z and 2 (1/2 - z), and by the          *)
(* definition of A                                                           *)
(*   Re A(2 z) = Re(clog z + lgamma z) - Re z log pi.                        *)
(* ZO_LGAMMA_RE at z and at 1/2 - z, where |Im| = |t| / 2, and ZO_ARG_PAIR   *)
(* at z leave a linear identity:                                             *)
(*   Re A(1 - x - i t) - Re A(x + i t)                                       *)
(*     = (1/2 - x) (log |t / 2| - log pi) - (1/2 - x) + R,   |R| <= 7/2,     *)
(* and log(|t| / (2 pi)) = log |t / 2| - log pi (LOG_DIV). So C = 4 serves.  *)
(* ------------------------------------------------------------------------- *)

let ZO_GAMMA_LOG_RE = prove
 (`?C. !x t. &0 <= x /\ x <= &1 /\ &2 <= abs t
             ==> abs(Re(rvm_gamma_log(Cx(&1 - x) - ii * Cx t)) -
                     Re(rvm_gamma_log(Cx x + ii * Cx t)) -
                     (&1 / &2 - x) * log(abs t / (&2 * pi))) <= C`,
  EXISTS_TAC `&4` THEN REPEAT STRIP_TAC THEN
  ABBREV_TAC `z = Cx(x / &2) + ii * Cx(t / &2)` THEN
  SUBGOAL_THEN
   `Re z = x / &2 /\ Im z = t / &2 /\
    (Cx x + ii * Cx t) / Cx(&2) = z /\
    (Cx(&1 - x) - ii * Cx t) / Cx(&2) = Cx(&1 / &2) - z`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "z" THEN
    REWRITE_TAC[RE_ADD; IM_ADD; RE_CX; IM_CX; RE_MUL_II; IM_MUL_II;
                REAL_NEG_0; REAL_ADD_LID; REAL_ADD_RID; CX_SUB; CX_DIV] THEN
    CONV_TAC COMPLEX_FIELD;
    ALL_TAC] THEN
  SUBGOAL_THEN `log(abs t / (&2 * pi)) = log(abs(t / &2)) - log pi`
  SUBST1_TAC THENL
   [REWRITE_TAC[REAL_ABS_DIV; REAL_ABS_NUM; real_div; REAL_INV_MUL;
                REAL_MUL_ASSOC] THEN
    REWRITE_TAC[GSYM real_div] THEN MATCH_MP_TAC LOG_DIV THEN
    REWRITE_TAC[PI_POS] THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(SPEC `z:complex` ZO_ARG_PAIR) THEN
  MP_TAC(SPEC `Cx(&1 / &2) - z` ZO_LGAMMA_RE) THEN
  MP_TAC(SPEC `z:complex` ZO_LGAMMA_RE) THEN
  ASM_REWRITE_TAC[rvm_gamma_log; RE_ADD; RE_SUB; IM_SUB; RE_CX; IM_CX;
                  RE_MUL_CX; REAL_ARITH `abs(&0 - u) = abs u`] THEN
  ASM_REAL_ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* The functional equation in absolute values, for 0 < Re s <= 1/2 and       *)
(* t = Im s with |t| >= 2. The last part of RVM_ZETA_HYPOTHESES of           *)
(* Extras/zero_counting.ml is exp(A(s)) Z(s) = exp(A(1 - s)) Z(1 - s) with   *)
(* Z = rh_zeta_continuation, so that (NORM_CEXP)                             *)
(*   |Z(s)| = exp(Re A(1 - s) - Re A(s)) |Z(1 - s)|.                         *)
(* Let C be the constant of ZO_GAMMA_LOG_RE. As                              *)
(* log(|t| / (2 pi)) = log |t| - log(2 pi) <= log |t| and                    *)
(* 1/2 - Re s >= 0, the exponent is at most C + (1/2 - Re s) log |t|, and    *)
(* the factor is at most e^C |t|^(1/2 - Re s). By LWC_ZETA_STRIP of          *)
(* Extras/littlewood_critical_line.ml at s and at 1 - s,                     *)
(*   |t| |zeta(s)| <= |Z(s)|,   |Z(1 - s)| <= 2 |t| |zeta(1 - s)|.           *)
(* So 2 e^C serves.                                                          *)
(* ------------------------------------------------------------------------- *)

let ZO_ZETA_REFLECT = prove
 (`?C. &0 <= C /\
       !s. &0 < Re s /\ Re s <= &1 / &2 /\ &2 <= abs(Im s)
           ==> norm(riemann_zeta s)
               <= C * abs(Im s) rpow (&1 / &2 - Re s) *
                  norm(riemann_zeta(Cx(&1) - s))`,
  X_CHOOSE_TAC `C:real` ZO_GAMMA_LOG_RE THEN
  EXISTS_TAC `&2 * exp C` THEN
  SIMP_TAC[REAL_LE_MUL; REAL_POS; REAL_EXP_POS_LE] THEN
  X_GEN_TAC `s:complex` THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`Re s`; `Im s`]) THEN
  SUBGOAL_THEN
   `Cx(&1 - Re s) - ii * Cx(Im s) = Cx(&1) - s /\
    Cx(Re s) + ii * Cx(Im s) = s`
  (CONJUNCTS_THEN SUBST1_TAC) THENL
   [REWRITE_TAC[COMPLEX_EQ; RE_SUB; IM_SUB; RE_ADD; IM_ADD; RE_CX; IM_CX;
                RE_MUL_II; IM_MUL_II] THEN
    REAL_ARITH_TAC;
    ALL_TAC] THEN
  ANTS_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  ASM_SIMP_TAC[LOG_DIV; PI_POS; REAL_LT_MUL; REAL_ARITH `&0 < &2`;
               REAL_ARITH `&2 <= a ==> &0 < a`] THEN
  DISCH_TAC THEN
  MP_TAC(SPEC `s:complex` (last(CONJUNCTS RVM_ZETA_HYPOTHESES))) THEN
  ANTS_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  DISCH_THEN(MP_TAC o AP_TERM `norm:complex->real`) THEN
  REWRITE_TAC[COMPLEX_NORM_MUL; NORM_CEXP] THEN
  DISCH_THEN(MP_TAC o MATCH_MP (REAL_FIELD
   `ea * n = eb * m ==> ~(ea = &0) ==> n = eb / ea * m`)) THEN
  REWRITE_TAC[REAL_EXP_NZ; GSYM REAL_EXP_SUB] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `exp(Re(rvm_gamma_log(Cx(&1) - s)) - Re(rvm_gamma_log s))
    <= exp C * abs(Im s) rpow (&1 / &2 - Re s)`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[rpow; REAL_ARITH `&2 <= a ==> &0 < a`; GSYM REAL_EXP_ADD;
                 REAL_EXP_MONO_LE] THEN
    MP_TAC(SPEC `&2 * pi` LOG_POS) THEN
    MP_TAC(SPECL [`&1 / &2 - Re s`; `log(&2 * pi)`] REAL_LE_MUL) THEN
    MP_TAC PI_APPROX_32 THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(SPEC `s:complex` LWC_ZETA_STRIP) THEN
  MP_TAC(SPEC `Cx(&1) - s` LWC_ZETA_STRIP) THEN
  ASM_REWRITE_TAC[RE_SUB; IM_SUB; RE_CX; IM_CX;
                  REAL_ARITH `abs(&0 - t) = abs t`] THEN
  ANTS_TAC THENL [ASM_REAL_ARITH_TAC; STRIP_TAC] THEN
  ANTS_TAC THENL [ASM_REAL_ARITH_TAC; STRIP_TAC] THEN
  MATCH_MP_TAC REAL_LE_LCANCEL_IMP THEN EXISTS_TAC `abs(Im s)` THEN
  CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  TRANS_TAC REAL_LE_TRANS
   `(exp C * abs(Im s) rpow (&1 / &2 - Re s)) *
    &2 * abs(Im s) * norm(riemann_zeta(Cx(&1) - s))` THEN
  CONJ_TAC THENL [ALL_TAC; REAL_ARITH_TAC] THEN
  FIRST_X_ASSUM(MATCH_MP_TAC o MATCH_MP (REAL_ARITH
   `a <= n ==> n <= b ==> a <= b`)) THEN
  FIRST_X_ASSUM SUBST1_TAC THEN
  MATCH_MP_TAC REAL_LE_MUL2 THEN
  ASM_REWRITE_TAC[REAL_EXP_POS_LE; NORM_POS_LE]);;

(* ------------------------------------------------------------------------- *)
(* The line Re s = 0 by continuity. Let t /= 0. The closed segment from      *)
(* i t to 1/2 + i t does not contain 1, so that zeta is continuous on it     *)
(* (CONTINUOUS_ON_RIEMANN_ZETA), and it is the closure of the open segment   *)
(* (CLOSURE_SEGMENT), whose points are x + i t with 0 < x < 1/2. So a        *)
(* bound for |zeta| at these points holds at the end point i t               *)
(* (CONTINUOUS_ON_CLOSURE_NORM_LE).                                          *)
(* ------------------------------------------------------------------------- *)

let ZO_ZETA_EDGE = prove
 (`!t M. ~(t = &0) /\
         (!x. &0 < x /\ x < &1 / &2
              ==> norm(riemann_zeta(Cx x + ii * Cx t)) <= M)
         ==> norm(riemann_zeta(ii * Cx t)) <= M`,
  REPEAT STRIP_TAC THEN
  MATCH_MP_TAC CONTINUOUS_ON_CLOSURE_NORM_LE THEN
  EXISTS_TAC `segment(ii * Cx t,Cx(&1 / &2) + ii * Cx t)` THEN
  SUBGOAL_THEN `~(ii * Cx t = Cx(&1 / &2) + ii * Cx t)` ASSUME_TAC THENL
   [DISCH_THEN(MP_TAC o AP_TERM `Re`) THEN
    REWRITE_TAC[RE_ADD; RE_MUL_II; RE_CX; IM_CX] THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  ASM_REWRITE_TAC[CLOSURE_SEGMENT; ENDS_IN_SEGMENT] THEN CONJ_TAC THENL
   [MATCH_MP_TAC CONTINUOUS_ON_RIEMANN_ZETA THEN
    DISCH_THEN(MP_TAC o MATCH_MP IN_SEGMENT_RE_IM) THEN
    REWRITE_TAC[IM_ADD; IM_MUL_II; RE_CX; IM_CX] THEN ASM_REAL_ARITH_TAC;
    X_GEN_TAC `y:complex` THEN ASM_REWRITE_TAC[IN_SEGMENT; COMPLEX_CMUL] THEN
    DISCH_THEN(X_CHOOSE_THEN `u:real` STRIP_ASSUME_TAC) THEN
    SUBGOAL_THEN `y = Cx(u / &2) + ii * Cx t` SUBST1_TAC THENL
     [ASM_REWRITE_TAC[CX_SUB; CX_DIV] THEN CONV_TAC COMPLEX_FIELD;
      FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REAL_ARITH_TAC]]);;

(* ------------------------------------------------------------------------- *)
(* zeta in the strip 0 <= Re s <= 1/2 from a bound in the half-plane         *)
(* Re s >= 1/2 at the same height. Let t = Im s with |t| >= 2, and let       *)
(* |zeta(z)| <= B for all z with Re z >= 1/2 and |Im z| = |t|; then          *)
(* B >= 0. With the constant C of ZO_ZETA_REFLECT, for 0 < x <= 1/2          *)
(*   |zeta(x + i t)| <= C |t|^(1/2 - x) |zeta(1 - x - i t)|                  *)
(*                   <= C |t|^(1/2 - x) B.                                   *)
(* This is the statement for Re s > 0. For Re s = 0 the right side is at     *)
(* most C |t|^(1/2) B for all these x (RPOW_MONO_LE), and so is              *)
(* |zeta(i t)| by ZO_ZETA_EDGE.                                              *)
(* ------------------------------------------------------------------------- *)

let ZO_ZETA_LEFT = prove
 (`?C. &0 <= C /\
       !s B. &0 <= Re s /\ Re s <= &1 / &2 /\ &2 <= abs(Im s) /\
             (!z. &1 / &2 <= Re z /\ abs(Im z) = abs(Im s)
                  ==> norm(riemann_zeta z) <= B)
             ==> norm(riemann_zeta s)
                 <= C * abs(Im s) rpow (&1 / &2 - Re s) * B`,
  X_CHOOSE_THEN `C:real` (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "refl"))
    ZO_ZETA_REFLECT THEN
  EXISTS_TAC `C:real` THEN ASM_REWRITE_TAC[] THEN
  MAP_EVERY X_GEN_TAC [`s:complex`; `B:real`] THEN STRIP_TAC THEN
  FIRST_X_ASSUM(LABEL_TAC "bd" o check (is_forall o concl)) THEN
  SUBGOAL_THEN `&0 <= B` ASSUME_TAC THENL
   [USE_THEN "bd" (MP_TAC o SPEC `Cx(&1 / &2) + ii * Cx(Im s)`) THEN
    REWRITE_TAC[RE_ADD; IM_ADD; RE_CX; IM_CX; RE_MUL_II; IM_MUL_II] THEN
    CONV_TAC NORM_ARITH;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!x. &0 < x /\ x <= &1 / &2
        ==> norm(riemann_zeta(Cx x + ii * Cx(Im s)))
            <= C * abs(Im s) rpow (&1 / &2 - x) * B`
  ASSUME_TAC THENL
   [X_GEN_TAC `x:real` THEN STRIP_TAC THEN
    REMOVE_THEN "refl" (MP_TAC o SPEC `Cx x + ii * Cx(Im s)`) THEN
    REWRITE_TAC[RE_ADD; IM_ADD; RE_CX; IM_CX; RE_MUL_II; IM_MUL_II;
                REAL_NEG_0; REAL_ADD_LID; REAL_ADD_RID] THEN
    ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC(REAL_ARITH `b <= c ==> a <= b ==> a <= c`) THEN
    MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC REAL_LE_LMUL THEN CONJ_TAC THENL
     [MATCH_MP_TAC RPOW_POS_LE THEN REAL_ARITH_TAC; ALL_TAC] THEN
    REMOVE_THEN "bd" MATCH_MP_TAC THEN
    REWRITE_TAC[RE_SUB; IM_SUB; RE_ADD; IM_ADD; RE_CX; IM_CX; RE_MUL_II;
                IM_MUL_II] THEN
    ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  ASM_CASES_TAC `&0 < Re s` THENL
   [FIRST_X_ASSUM(MP_TAC o SPEC `Re s`) THEN
    ASM_REWRITE_TAC[GSYM COMPLEX_EXPAND];
    ALL_TAC] THEN
  SUBGOAL_THEN `Re s = &0` SUBST1_TAC THENL
   [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `s = ii * Cx(Im s)`
   (fun th -> GEN_REWRITE_TAC (LAND_CONV o RAND_CONV o RAND_CONV) [th])
  THENL
   [REWRITE_TAC[COMPLEX_EQ; RE_MUL_II; IM_MUL_II; RE_CX; IM_CX] THEN
    ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  MATCH_MP_TAC ZO_ZETA_EDGE THEN
  CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  X_GEN_TAC `x:real` THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `x:real`) THEN
  ASM_SIMP_TAC[REAL_LT_IMP_LE] THEN
  MATCH_MP_TAC(REAL_ARITH `b <= c ==> a <= b ==> a <= c`) THEN
  MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC REAL_LE_RMUL THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC RPOW_MONO_LE THEN ASM_REAL_ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* zeta is bounded on a closed rectangle a <= Re s <= b, c <= Im s <= d      *)
(* with b < 1: the rectangle is compact (COMPACT_INTERVAL;                   *)
(* IN_INTERVAL_CX_II of Multivariate/cauchy.ml), zeta is continuous on it,   *)
(* as it does not contain 1, and the continuous image of a compact set is    *)
(* bounded.                                                                  *)
(* ------------------------------------------------------------------------- *)

let ZO_ZETA_BOX = prove
 (`!a b c d. b < &1
             ==> ?M. !s. a <= Re s /\ Re s <= b /\ c <= Im s /\ Im s <= d
                         ==> norm(riemann_zeta s) <= M`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`riemann_zeta`; `interval[Cx a + ii * Cx c,Cx b + ii * Cx d]`]
   COMPACT_CONTINUOUS_IMAGE) THEN
  REWRITE_TAC[COMPACT_INTERVAL] THEN ANTS_TAC THENL
   [MATCH_MP_TAC CONTINUOUS_ON_RIEMANN_ZETA THEN
    REWRITE_TAC[IN_INTERVAL_CX_II; RE_CX] THEN ASM_REAL_ARITH_TAC;
    DISCH_THEN(MP_TAC o MATCH_MP COMPACT_IMP_BOUNDED) THEN
    REWRITE_TAC[bounded; FORALL_IN_IMAGE; IN_INTERVAL_CX_II]]);;

(* ------------------------------------------------------------------------- *)
(* The order of zeta in the strip 0 <= Re s <= 1/2. Let e > 0, C the         *)
(* constant of ZO_ZETA_LEFT, B that of LINDELOF_HYPOTHESIS_HALFPLANE for e   *)
(* and M a bound for |zeta| on the rectangle 0 <= Re s <= 1/2,               *)
(* |Im s| <= 2 (ZO_ZETA_BOX). Then |M| + C |B| serves. Let t = Im s. For     *)
(* |t| >= 2, ZO_ZETA_LEFT with the bound |B| |t|^e gives                     *)
(*   |zeta(s)| <= C |t|^(1/2 - Re s) |B| |t|^e,                              *)
(* and |t|^(1/2 - Re s) |t|^e = |t|^(1/2 - Re s + e) (RPOW_ADD). For         *)
(* 1 <= |t| < 2, |zeta(s)| <= M and |t|^(1/2 - Re s + e) >= 1 (RPOW_LE_1).   *)
(* ------------------------------------------------------------------------- *)

let ZETA_ORDER_CRITICAL_STRIP = prove
 (`!e. &0 < e
       ==> ?C. !s. &0 <= Re s /\ Re s <= &1 / &2 /\ &1 <= abs(Im s)
                   ==> norm(riemann_zeta s)
                       <= C * abs(Im s) rpow (&1 / &2 - Re s + e)`,
  X_GEN_TAC `e:real` THEN DISCH_TAC THEN
  X_CHOOSE_THEN `C:real` (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "left"))
    ZO_ZETA_LEFT THEN
  FIRST_ASSUM(X_CHOOSE_THEN `B:real` (LABEL_TAC "lh") o
    MATCH_MP LINDELOF_HYPOTHESIS_HALFPLANE) THEN
  X_CHOOSE_THEN `M:real` (LABEL_TAC "box")
   (MATCH_MP (SPECL [`&0`; `&1 / &2`; `-- &2`; `&2`] ZO_ZETA_BOX)
             (REAL_ARITH `&1 / &2 < &1`)) THEN
  EXISTS_TAC `abs M + C * abs B` THEN
  X_GEN_TAC `s:complex` THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `&0 <= abs(Im s) rpow (&1 / &2 - Re s) /\ &0 <= abs(Im s) rpow e /\
    &1 <= abs(Im s) rpow (&1 / &2 - Re s + e) /\
    abs(Im s) rpow (&1 / &2 - Re s + e) =
    abs(Im s) rpow (&1 / &2 - Re s) * abs(Im s) rpow e`
  STRIP_ASSUME_TAC THENL
   [SIMP_TAC[RPOW_POS_LE; REAL_ABS_POS] THEN CONJ_TAC THENL
     [MATCH_MP_TAC RPOW_LE_1; MATCH_MP_TAC RPOW_ADD] THEN
    ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  ASM_CASES_TAC `&2 <= abs(Im s)` THENL
   [REMOVE_THEN "left" (MP_TAC o SPECL
     [`s:complex`; `abs B * abs(Im s) rpow e`]) THEN
    ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
     [X_GEN_TAC `z:complex` THEN STRIP_TAC THEN
      REMOVE_THEN "lh" (MP_TAC o SPEC `z:complex`) THEN
      ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC(REAL_ARITH `b <= c ==> a <= b ==> a <= c`) THEN
      MATCH_MP_TAC REAL_LE_RMUL THEN ASM_REWRITE_TAC[REAL_ABS_LE];
      MATCH_MP_TAC(REAL_ARITH
       `&0 <= m * r * p
        ==> n <= c * r * b * p ==> n <= (m + c * b) * r * p`) THEN
      ASM_SIMP_TAC[REAL_LE_MUL; REAL_ABS_POS]];
    REMOVE_THEN "box" (MP_TAC o SPEC `s:complex`) THEN
    ANTS_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    MP_TAC(SPECL [`abs M`; `&1`; `abs(Im s) rpow (&1 / &2 - Re s + e)`]
      REAL_LE_LMUL) THEN
    MP_TAC(SPECL [`C * abs B`; `abs(Im s) rpow (&1 / &2 - Re s + e)`]
      REAL_LE_MUL) THEN
    MP_TAC(SPECL [`C:real`; `abs B`] REAL_LE_MUL) THEN
    ASM_REAL_ARITH_TAC]);;

(* ------------------------------------------------------------------------- *)
(* A constant factor M >= 0 of exp(C log t / log log t), t >= 3, goes into   *)
(* the exponent. Here log t > 1 and log log t > 0 (LWC_ZETA_HEIGHT of        *)
(* Extras/littlewood_critical_line.ml) and log log t < log t (LOG_LT_X), so  *)
(* that p = log t / log log t >= 1 and                                       *)
(*   M <= M + 1 = exp(log(M + 1)) <= exp(log(M + 1) p).                      *)
(* (That L / log L >= 1 for L > 1 is also a part of LWM_LOG_QUOTIENT of      *)
(* Extras/mertens_littlewood.ml and, for L = log t, of                       *)
(* ZETA_ZERO_LOG_LOG_BOUNDS of Extras/zero_gaps.ml, two files that this      *)
(* file does not read.)                                                      *)
(* ------------------------------------------------------------------------- *)

let ZO_EXP_ABSORB = prove
 (`!M C t. &0 <= M /\ &3 <= t
           ==> M * exp(C * log t / log(log t))
               <= exp((log(M + &1) + C) * log t / log(log t))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPEC `t:real` LWC_ZETA_HEIGHT) THEN
  ASM_SIMP_TAC[REAL_ARITH `&3 <= t ==> abs t = t`] THEN STRIP_TAC THEN
  REWRITE_TAC[REAL_ADD_RDISTRIB; REAL_EXP_ADD] THEN
  MATCH_MP_TAC REAL_LE_RMUL THEN REWRITE_TAC[REAL_EXP_POS_LE] THEN
  TRANS_TAC REAL_LE_TRANS `exp(log(M + &1))` THEN CONJ_TAC THENL
   [ASM_SIMP_TAC[EXP_LOG; REAL_ARITH `&0 <= M ==> &0 < M + &1`] THEN
    REAL_ARITH_TAC;
    REWRITE_TAC[REAL_EXP_MONO_LE] THEN
    GEN_REWRITE_TAC LAND_CONV [GSYM REAL_MUL_RID] THEN
    MATCH_MP_TAC REAL_LE_LMUL THEN
    ASM_SIMP_TAC[LOG_POS; REAL_ARITH `&0 <= M ==> &1 <= M + &1`;
                 REAL_LE_RDIV_EQ] THEN
    MP_TAC(SPEC `log t` LOG_LT_X) THEN ASM_REAL_ARITH_TAC]);;

(* ------------------------------------------------------------------------- *)
(* The order of zeta in the strip 0 <= Re s <= 1/2 in Littlewood's form.     *)
(* Let C be the constant of ZO_ZETA_LEFT and B that of                       *)
(* LITTLEWOOD_ZETA_HALFPLANE. For t = Im s with |t| >= 3, ZO_ZETA_LEFT with  *)
(* the bound exp(B log |t| / log log |t|) gives                              *)
(*   |zeta(s)| <= C |t|^(1/2 - Re s) exp(B log |t| / log log |t|),           *)
(* and the factor C goes into the exponent (ZO_EXP_ABSORB): log(C + 1) + B   *)
(* serves.                                                                   *)
(* ------------------------------------------------------------------------- *)

let ZETA_ORDER_LITTLEWOOD = prove
 (`?C. !s. &0 <= Re s /\ Re s <= &1 / &2 /\ &3 <= abs(Im s)
           ==> norm(riemann_zeta s)
               <= abs(Im s) rpow (&1 / &2 - Re s) *
                  exp(C * log(abs(Im s)) / log(log(abs(Im s))))`,
  X_CHOOSE_THEN `C:real` (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "left"))
    ZO_ZETA_LEFT THEN
  X_CHOOSE_THEN `B:real` (LABEL_TAC "lw") LITTLEWOOD_ZETA_HALFPLANE THEN
  EXISTS_TAC `log(C + &1) + B` THEN X_GEN_TAC `s:complex` THEN STRIP_TAC THEN
  REMOVE_THEN "left" (MP_TAC o SPECL
   [`s:complex`; `exp(B * log(abs(Im s)) / log(log(abs(Im s))))`]) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    X_GEN_TAC `z:complex` THEN STRIP_TAC THEN
    REMOVE_THEN "lw" (MP_TAC o SPEC `z:complex`) THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(SPECL
   [`abs(Im s) rpow (&1 / &2 - Re s)`;
    `C * exp(B * log(abs(Im s)) / log(log(abs(Im s))))`;
    `exp((log(C + &1) + B) * log(abs(Im s)) / log(log(abs(Im s))))`]
   REAL_LE_LMUL) THEN
  ASM_SIMP_TAC[RPOW_POS_LE; REAL_ABS_POS; ZO_EXP_ABSORB] THEN
  REAL_ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* The integral of |zeta(1/2 + i t)|^k over [0, b] is at most b B^k, if      *)
(* |zeta(1/2 + i t)| <= B for 0 <= t <= b (REAL_INTEGRAL_UBOUND). The        *)
(* integrand is continuous, hence integrable (REAL_INTEGRABLE_CONTINUOUS):   *)
(* zeta is continuous on the line Re s = 1/2, which does not contain 1       *)
(* (CONTINUOUS_ON_RIEMANN_ZETA), and t |-> 1/2 + i t, the norm and the       *)
(* k-th power are continuous.                                                *)
(* ------------------------------------------------------------------------- *)

let ZO_MOMENT_BOUND = prove
 (`!k b B. &0 <= b /\
           (!t. &0 <= t /\ t <= b
                ==> norm(riemann_zeta(Cx(&1 / &2) + ii * Cx t)) <= B)
           ==> real_integral (real_interval[&0,b])
                 (\t. norm(riemann_zeta(Cx(&1 / &2) + ii * Cx t)) pow k)
               <= b * B pow k`,
  REPEAT STRIP_TAC THEN
  GEN_REWRITE_TAC RAND_CONV [REAL_ARITH `b * c = c * (b - &0)`] THEN
  MATCH_MP_TAC REAL_INTEGRAL_UBOUND THEN
  ASM_REWRITE_TAC[IN_REAL_INTERVAL] THEN CONJ_TAC THENL
   [MATCH_MP_TAC REAL_INTEGRABLE_CONTINUOUS THEN
    MATCH_MP_TAC REAL_CONTINUOUS_ON_POW THEN
    REWRITE_TAC[REAL_CONTINUOUS_ON; o_DEF] THEN
    MATCH_MP_TAC CONTINUOUS_ON_LIFT_NORM_COMPOSE THEN
    GEN_REWRITE_TAC LAND_CONV [GSYM o_DEF] THEN
    MATCH_MP_TAC CONTINUOUS_ON_COMPOSE THEN CONJ_TAC THENL
     [MATCH_MP_TAC CONTINUOUS_ON_ADD THEN
      REWRITE_TAC[CONTINUOUS_ON_CONST] THEN
      MATCH_MP_TAC CONTINUOUS_ON_COMPLEX_LMUL THEN
      MATCH_MP_TAC CONTINUOUS_ON_CX_DROP THEN REWRITE_TAC[CONTINUOUS_ON_ID];
      MATCH_MP_TAC CONTINUOUS_ON_RIEMANN_ZETA THEN REWRITE_TAC[IN_IMAGE] THEN
      DISCH_THEN(CHOOSE_THEN (MP_TAC o AP_TERM `Re` o CONJUNCT1)) THEN
      REWRITE_TAC[RE_ADD; RE_CX; RE_MUL_II; IM_CX] THEN REAL_ARITH_TAC];
    REPEAT STRIP_TAC THEN MATCH_MP_TAC REAL_POW_LE2 THEN
    ASM_SIMP_TAC[NORM_POS_LE]]);;

(* ------------------------------------------------------------------------- *)
(* The moments on the critical line. Let e > 0, d = e / (2 k + 1), B the     *)
(* constant of LINDELOF_HYPOTHESIS for d and M a bound for                   *)
(* |zeta(1/2 + i t)| on 0 <= t <= 1 (ZO_ZETA_BOX). Let x >= 1 (the T of the  *)
(* statement). For 0 <= t <= x                                               *)
(*   |zeta(1/2 + i t)| <= (|M| + |B|) x^d:                                   *)
(* for t >= 1 it is at most B t^d <= |B| x^d (RPOW_LE2), and for t < 1 at    *)
(* most M <= |M| x^d, as x^d >= 1 (RPOW_LE_1). By ZO_MOMENT_BOUND the        *)
(* integral is at most                                                       *)
(*   x ((|M| + |B|) x^d)^(2k) = (|M| + |B|)^(2k) x x^(2 k d)                 *)
(* (RPOW_POW, RPOW_RPOW), and x x^(2 k d) <= x x^e = x^(1 + e), as           *)
(* 2 k d <= e (RPOW_MONO_LE, RPOW_ADD). So (|M| + |B|)^(2k) serves.          *)
(* ------------------------------------------------------------------------- *)

let ZETA_MOMENTS = prove
 (`!k e. &0 < e
         ==> ?C. !T. &1 <= T
                     ==> real_integral (real_interval[&0,T])
                           (\t. norm(riemann_zeta(Cx(&1 / &2) + ii * Cx t)) pow
                                (2 * k))
                         <= C * T rpow (&1 + e)`,
  REPEAT STRIP_TAC THEN
  ABBREV_TAC `d = e / (&2 * &k + &1)` THEN
  SUBGOAL_THEN `&0 < d /\ d * (&2 * &k + &1) = e` STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "d" THEN
    ASM_SIMP_TAC[REAL_LT_DIV; REAL_DIV_RMUL; REAL_POS;
                 REAL_ARITH `&0 <= x ==> &0 < &2 * x + &1`;
                 REAL_ARITH `&0 <= x ==> ~(&2 * x + &1 = &0)`];
    ALL_TAC] THEN
  FIRST_ASSUM(X_CHOOSE_THEN `B:real` (LABEL_TAC "lh") o
    MATCH_MP LINDELOF_HYPOTHESIS) THEN
  X_CHOOSE_THEN `M:real` (LABEL_TAC "box")
   (MATCH_MP (SPECL [`&1 / &2`; `&1 / &2`; `&0`; `&1`] ZO_ZETA_BOX)
             (REAL_ARITH `&1 / &2 < &1`)) THEN
  EXISTS_TAC `(abs M + abs B) pow (2 * k)` THEN
  X_GEN_TAC `x:real` THEN DISCH_TAC THEN
  SUBGOAL_THEN `&1 <= x rpow d /\ x rpow (d * &(2 * k)) <= x rpow e`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL [MATCH_MP_TAC RPOW_LE_1; MATCH_MP_TAC RPOW_MONO_LE] THEN
    REWRITE_TAC[GSYM REAL_OF_NUM_MUL] THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(SPECL [`2 * k`; `x:real`; `(abs M + abs B) * x rpow d`]
    ZO_MOMENT_BOUND) THEN
  ANTS_TAC THENL
   [CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    X_GEN_TAC `t:real` THEN STRIP_TAC THEN
    MP_TAC(SPECL [`abs M`; `x rpow d`] REAL_LE_MUL) THEN
    MP_TAC(SPECL [`abs B`; `x rpow d`] REAL_LE_MUL) THEN
    ASM_CASES_TAC `&1 <= t` THENL
     [REMOVE_THEN "lh" (MP_TAC o SPEC `t:real`) THEN
      MP_TAC(SPECL [`B:real`; `abs B`; `t rpow d`] REAL_LE_RMUL) THEN
      MP_TAC(SPECL [`abs B`; `t rpow d`; `x rpow d`] REAL_LE_LMUL) THEN
      MP_TAC(SPECL [`t:real`; `x:real`; `d:real`] RPOW_LE2) THEN
      MP_TAC(SPECL [`t:real`; `d:real`] RPOW_POS_LE) THEN
      ASM_SIMP_TAC[REAL_ARITH `&1 <= t ==> abs t = t`] THEN
      ASM_REAL_ARITH_TAC;
      REMOVE_THEN "box" (MP_TAC o SPEC `Cx(&1 / &2) + ii * Cx t`) THEN
      REWRITE_TAC[RE_ADD; IM_ADD; RE_CX; IM_CX; RE_MUL_II; IM_MUL_II] THEN
      MP_TAC(SPECL [`abs M`; `&1`; `x rpow d`] REAL_LE_LMUL) THEN
      ASM_REAL_ARITH_TAC];
    ALL_TAC] THEN
  MATCH_MP_TAC(REAL_ARITH `y <= z ==> i <= y ==> i <= z`) THEN
  REWRITE_TAC[REAL_POW_MUL] THEN
  SUBGOAL_THEN
   `x rpow d pow (2 * k) = x rpow (d * &(2 * k)) /\
    x rpow (&1 + e) = x * x rpow e`
  (CONJUNCTS_THEN SUBST1_TAC) THENL
   [ASM_SIMP_TAC[GSYM RPOW_POW; RPOW_RPOW; RPOW_ADD;
                 REAL_ARITH `&1 <= x ==> &0 <= x`;
                 REAL_ARITH `&1 <= x ==> &0 < x`] THEN
    REWRITE_TAC[RPOW_POW; REAL_POW_1];
    ALL_TAC] THEN
  MP_TAC(SPECL [`x * (abs M + abs B) pow (2 * k)`; `x rpow (d * &(2 * k))`;
                `x rpow e`] REAL_LE_LMUL) THEN
  ASM_SIMP_TAC[REAL_LE_MUL; REAL_POW_LE; REAL_LE_ADD; REAL_ABS_POS;
               REAL_ARITH `&1 <= x ==> &0 <= x`] THEN
  REAL_ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* The quotient log t / log log t at two heights 3 <= a <= b: it is          *)
(* positive, and                                                             *)
(*   log a / log log a <= (1 + 1 / log log 3) log b / log log b.             *)
(* (The quotient is not monotone: it decreases up to t = e^e.) Let           *)
(* u = log a, u' = log b, v = log u, v' = log u' and w = log log 3. Then     *)
(* 1 < log 3 <= u <= u' (LOG_3_LOWER of Sieve/nt.ml) and 0 < w <= v <= v'.   *)
(* As log(1 + h) <= h for h >= 0 (LOG_LE), at h = (u' - u) / u,              *)
(*   v' - v = log(u' / u) <= (u' - u) / u,   u (v' - v) <= u' - u.           *)
(* So, with the denominators multiplied out (RAT_LEMMA4),                    *)
(*   u w v' <= u w v + (u' - u) w <= u w v + (u' - u) v                      *)
(*          <= u' w v + u' v = (w + 1) u' v.                                 *)
(* ------------------------------------------------------------------------- *)

let ZO_LOG_LOG_HEIGHTS = prove
 (`!a b. &3 <= a /\ a <= b
         ==> &0 < log a / log(log a) /\
             log a / log(log a)
             <= (&1 + inv(log(log(&3)))) * log b / log(log b)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `&1 < log(&3) /\ log(&3) <= log a /\ log a <= log b`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[LOG_3_LOWER; LOG_MONO_LE_IMP]; ALL_TAC] THEN
  SUBGOAL_THEN
   `&0 < log(log(&3)) /\ log(log(&3)) <= log(log a) /\
    log(log a) <= log(log b)`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[LOG_POS_LT; LOG_MONO_LE_IMP]; ALL_TAC] THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC REAL_LT_DIV THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  MP_TAC(SPEC `(log b - log a) / log a` LOG_LE) THEN
  SUBGOAL_THEN `&1 + (log b - log a) / log a = log b / log a` SUBST1_TAC THENL
   [UNDISCH_TAC `&1 < log(&3)` THEN UNDISCH_TAC `log(&3) <= log a` THEN
    CONV_TAC REAL_FIELD;
    ALL_TAC] THEN
  ASM_SIMP_TAC[LOG_DIV; REAL_LE_DIV; REAL_LE_RDIV_EQ;
               REAL_ARITH `&1 < c /\ c <= u ==> &0 < u`;
               REAL_ARITH `&1 < c /\ c <= u /\ u <= v ==> &0 < v`;
               REAL_ARITH `u <= v ==> &0 <= v - u`;
               REAL_ARITH `&1 < c /\ c <= u ==> &0 <= u`] THEN
  ABBREV_TAC `u = log a` THEN ABBREV_TAC `u' = log b` THEN
  ABBREV_TAC `v = log u` THEN ABBREV_TAC `v' = log u'` THEN
  ABBREV_TAC `w = log(log(&3))` THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `(&1 + inv w) * u' / v' = ((w + &1) * u') / (w * v')`
  SUBST1_TAC THENL
   [UNDISCH_TAC `&0 < w` THEN CONV_TAC REAL_FIELD; ALL_TAC] THEN
  SUBGOAL_THEN `&0 < v /\ &0 < w * v'` STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL [ALL_TAC; MATCH_MP_TAC REAL_LT_MUL] THEN
    ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  ASM_SIMP_TAC[RAT_LEMMA4] THEN
  MP_TAC(SPECL [`(v' - v) * u`; `u' - u:real`; `w:real`] REAL_LE_RMUL) THEN
  MP_TAC(SPECL [`u' - u:real`; `w:real`; `v:real`] REAL_LE_LMUL) THEN
  MP_TAC(SPECL [`u:real`; `u':real`; `w * v:real`] REAL_LE_RMUL) THEN
  MP_TAC(SPECL [`w:real`; `v:real`] REAL_LE_MUL) THEN
  MP_TAC(SPECL [`u:real`; `v:real`] REAL_LE_MUL) THEN
  ASM_REAL_ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* The moments in Littlewood's form. Let B be the constant of                *)
(* LITTLEWOOD_ZETA_CRITICAL_LINE, M a bound for |zeta(1/2 + i t)| on         *)
(* 0 <= t <= 3 (ZO_ZETA_BOX), K = 1 + 1 / log log 3, x >= 3 (the T of the    *)
(* statement) and p = K log x / log log x, which is positive                 *)
(* (ZO_LOG_LOG_HEIGHTS). For 0 <= t <= x                                     *)
(*   |zeta(1/2 + i t)| <= (|M| + 1) exp(|B| p):                              *)
(* for t >= 3 it is at most exp(B log t / log log t) <= exp(|B| p) by        *)
(* ZO_LOG_LOG_HEIGHTS, and for t < 3 at most M <= |M| + 1 <=                 *)
(* (|M| + 1) exp(|B| p). By ZO_EXP_ABSORB the right side is at most          *)
(*   E = exp((log(|M| + 2) + |B| K) log x / log log x),                      *)
(* and by ZO_MOMENT_BOUND the integral is at most x E^k (REAL_EXP_N). So     *)
(* k (log(|M| + 2) + |B| K) serves.                                          *)
(* ------------------------------------------------------------------------- *)

let ZETA_MOMENTS_LITTLEWOOD = prove
 (`!k. ?C. !T. &3 <= T
               ==> real_integral (real_interval[&0,T])
                     (\t. norm(riemann_zeta(Cx(&1 / &2) + ii * Cx t)) pow k)
                   <= T * exp(C * log T / log(log T))`,
  GEN_TAC THEN
  X_CHOOSE_THEN `B:real` (LABEL_TAC "lw") LITTLEWOOD_ZETA_CRITICAL_LINE THEN
  X_CHOOSE_THEN `M:real` (LABEL_TAC "box")
   (MATCH_MP (SPECL [`&1 / &2`; `&1 / &2`; `&0`; `&3`] ZO_ZETA_BOX)
             (REAL_ARITH `&1 / &2 < &1`)) THEN
  EXISTS_TAC
   `&k * (log((abs M + &1) + &1) +
          abs B * (&1 + inv(log(log(&3)))))` THEN
  X_GEN_TAC `x:real` THEN DISCH_TAC THEN
  REWRITE_TAC[GSYM REAL_MUL_ASSOC; REAL_EXP_N] THEN
  MATCH_MP_TAC ZO_MOMENT_BOUND THEN
  CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  X_GEN_TAC `t:real` THEN STRIP_TAC THEN
  MP_TAC(SPECL [`abs M + &1`; `abs B * (&1 + inv(log(log(&3))))`; `x:real`]
    ZO_EXP_ABSORB) THEN
  ANTS_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  REWRITE_TAC[GSYM REAL_MUL_ASSOC] THEN
  MATCH_MP_TAC(REAL_ARITH `n <= y ==> y <= z ==> n <= z`) THEN
  MP_TAC(SPECL [`x:real`; `x:real`] ZO_LOG_LOG_HEIGHTS) THEN
  ASM_REWRITE_TAC[REAL_LE_REFL] THEN
  ABBREV_TAC `p = (&1 + inv(log(log(&3)))) * log x / log(log x)` THEN
  STRIP_TAC THEN
  ASM_CASES_TAC `&3 <= t` THENL
   [REMOVE_THEN "lw" (MP_TAC o SPEC `t:real`) THEN
    MP_TAC(SPECL [`t:real`; `x:real`] ZO_LOG_LOG_HEIGHTS) THEN
    ASM_SIMP_TAC[REAL_ARITH `&3 <= t ==> abs t = t`] THEN STRIP_TAC THEN
    MATCH_MP_TAC(REAL_ARITH
     `e1 <= e2 /\ &0 <= m * e2 ==> n <= e1 ==> n <= (m + &1) * e2`) THEN
    SIMP_TAC[REAL_LE_MUL; REAL_ABS_POS; REAL_EXP_POS_LE;
             REAL_EXP_MONO_LE] THEN
    TRANS_TAC REAL_LE_TRANS `abs B * log t / log(log t)` THEN
    ASM_SIMP_TAC[REAL_LE_RMUL; REAL_LE_LMUL; REAL_ABS_LE; REAL_ABS_POS;
                 REAL_LT_IMP_LE];
    REMOVE_THEN "box" (MP_TAC o SPEC `Cx(&1 / &2) + ii * Cx t`) THEN
    REWRITE_TAC[RE_ADD; IM_ADD; RE_CX; IM_CX; RE_MUL_II; IM_MUL_II] THEN
    MP_TAC(SPECL [`abs M + &1`; `&1`; `exp(abs B * p)`] REAL_LE_LMUL) THEN
    MP_TAC(SPEC `abs B * p` REAL_EXP_LE_X) THEN
    MP_TAC(SPECL [`abs B`; `p:real`] REAL_LE_MUL) THEN
    ASM_REAL_ARITH_TAC]);;

prioritize_real();;
prioritize_num();;
