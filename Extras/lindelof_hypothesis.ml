(* ========================================================================= *)
(* The Lindelof hypothesis: by the Riemann hypothesis, zeta(s) = O(|t|^e)    *)
(* for every e > 0, on the critical line and uniformly in the closed         *)
(* half-plane Re s >= 1/2; and zeta'/zeta(s) = O(log |t|) to the right of    *)
(* the critical line.                                                        *)
(*                                                                           *)
(*   LINDELOF_HYPOTHESIS                                                     *)
(*     |- !e. &0 < e                                                         *)
(*            ==> ?C. !t. &1 <= abs t                                        *)
(*                        ==> norm(riemann_zeta(Cx(&1 / &2) + ii * Cx t))    *)
(*                            <= C * abs t rpow e                            *)
(*   LINDELOF_HYPOTHESIS_HALFPLANE                                           *)
(*     |- !e. &0 < e                                                         *)
(*            ==> ?C. !s. &1 / &2 <= Re s /\ &1 <= abs(Im s)                 *)
(*                        ==> norm(riemann_zeta s) <= C * abs(Im s) rpow e   *)
(*   RH_ZETA_LOGDERIV_BOUND                                                  *)
(*     |- !d. &0 < d                                                         *)
(*            ==> ?C. !s. &1 / &2 + d <= Re s /\ &1 <= abs(Im s)             *)
(*                        ==> norm(complex_derivative riemann_zeta s /       *)
(*                                 riemann_zeta s)                           *)
(*                            <= C * log(abs(Im s) + &2)                     *)
(*                                                                           *)
(* In the usual notation, s = sigma + i t: for every e > 0,                  *)
(*   zeta(1/2 + i t) = O(|t|^e),                                             *)
(*   zeta(sigma + i t) = O(|t|^e) uniformly in sigma >= 1/2,                 *)
(* and for every d > 0                                                       *)
(*   zeta'/zeta(sigma + i t) = O(log |t|) uniformly in sigma >= 1/2 + d,     *)
(* for real t with |t| >= 1. The first is the hypothesis of E. Lindelof      *)
(* ("Quelques remarques sur la croissance de la fonction zeta(s)", Bulletin  *)
(* des Sciences Mathematiques 32, 1908, 341-356). J. E. Littlewood proved in *)
(* 1912 that it follows from the Riemann hypothesis ("Quelques consequences  *)
(* de l'hypothese que la fonction zeta(s) de Riemann n'a pas de zeros dans   *)
(* le demi-plan R(s) > 1/2", Comptes Rendus de l'Academie des Sciences 154,  *)
(* 263-266); see E. C. Titchmarsh, The theory of the Riemann zeta-function,  *)
(* chapter XIV, section 14.2, and chapter XIII for the hypothesis itself.    *)
(* The Riemann hypothesis is a theorem of this repository                    *)
(* (RH_MAIN_RIEMANN_HYPOTHESIS, RH/riemann_hypothesis.ml), so the statements *)
(* have no hypothesis. In them:                                              *)
(*                                                                           *)
(* - riemann_zeta is the zeta function of HOL Light (Multivariate/zeta.ml),  *)
(*   a function on the whole plane; t is a real number, Cx embeds the real   *)
(*   numbers in the complex numbers, ii is the imaginary unit, and rpow is   *)
(*   the power with a real exponent. The constant C depends on e only.       *)
(* - The condition |t| >= 1 keeps s away from the pole of zeta at 1, as      *)
(*   t >= t0 does in the books.                                              *)
(* - The second statement has no upper bound for Re s: it holds in the       *)
(*   whole closed half-plane to the right of the critical line, and the      *)
(*   first is its case Re s = 1/2. At an ordinate t of a zero of zeta on     *)
(*   the critical line the first says 0 <= C |t|^e.                          *)
(* - In the third statement complex_derivative riemann_zeta s is zeta'(s),   *)
(*   and the constant C depends on d only; it is of the size of 1/d. There   *)
(*   is no upper bound for Re s either. The sharper estimates of the books   *)
(*   for zeta'/zeta in the strip 1/2 < sigma < 1 (Titchmarsh, chapter XIV)   *)
(*   are not proved here.                                                    *)
(*                                                                           *)
(* For Re s >= 1/2 + d with a fixed d > 0 the estimate is a theorem of       *)
(* Extras/zeta_halfplane.ml (RH_ZETA_HALFPLANE_BOUND): for every e > 0,      *)
(*   zeta(sigma + i t) = O(|t|^e) uniformly in sigma >= 1/2 + d.             *)
(* This file carries it to the critical line. In the books that step is      *)
(* the convexity of the order of zeta(sigma + i t) as a function of sigma    *)
(* (the theorem of Phragmen and Lindelof; Titchmarsh, chapters V and XIII).  *)
(* Here it is a monotonicity in sigma, which the Riemann hypothesis gives    *)
(* through the local formula for the logarithmic derivative, VK_LOCAL of     *)
(* Extras/von_koch_zeta.ml; neither a convexity theorem nor the functional   *)
(* equation is used. The same local formula gives the estimate for           *)
(* zeta'/zeta: under the hypothesis each of its terms 1/(s - rho) is at      *)
(* most 1/d.                                                                 *)
(*                                                                           *)
(* The lemmas are proved for the admissible functions of                     *)
(* Extras/von_koch_zeta.ml whose zeros in Re s > 0 lie on the critical       *)
(* line. vk_admissible m K f says that f is entire, that K >= 1 and          *)
(* |f(s)| <= K (|s| + 1)^m for Re s >= 1/10, and that |f(2 + i t)| >= 1/4    *)
(* for all real t. The function Z(s) = (s - 1) zeta(s), which is             *)
(* rh_zeta_continuation of RH/rh_rational.ml, is admissible with m = 2 and   *)
(* K = 12 (VK_XI_ADMISSIBLE), and its zeros in Re s > 0 have the real part   *)
(* 1/2 by the Riemann hypothesis (VK_XI_ZERO_HALF). The general forms serve  *)
(* the Dirichlet L-functions as well (Extras/lindelof_lfunctions.ml), with   *)
(* the modulus in K: in each of them the constant C is chosen before m, K    *)
(* and f.                                                                    *)
(*                                                                           *)
(*   LH_LD_LOWER                                                             *)
(*     |- ?C. !m K f.                                                        *)
(*            vk_admissible m K f /\                                         *)
(*            (!s. f s = Cx(&0) /\ &0 < Re s ==> Re s = &1 / &2)             *)
(*            ==> !s. &1 / &2 < Re s /\ Re s <= &2                           *)
(*                    ==> --(C * (&m + &1) * log(K * (abs(Im s) + &2)))      *)
(*                        <= Re(complex_derivative f s / f s)                *)
(*   LH_LD_BOUND                                                             *)
(*     |- ?C. !m K f.                                                        *)
(*            vk_admissible m K f /\                                         *)
(*            (!s. f s = Cx(&0) /\ &0 < Re s ==> Re s = &1 / &2)             *)
(*            ==> !d s. &0 < d /\ &1 / &2 + d <= Re s /\ Re s <= &2          *)
(*                      ==> norm(complex_derivative f s / f s)               *)
(*                          <= C * (&1 + inv d) * (&m + &1) *                *)
(*                             log(K * (abs(Im s) + &2))                     *)
(*   LH_MONOTONE                                                             *)
(*     |- ?C. &0 <= C /\                                                     *)
(*            !m K f.                                                        *)
(*               vk_admissible m K f /\                                      *)
(*               (!s. f s = Cx(&0) /\ &0 < Re s ==> Re s = &1 / &2)          *)
(*               ==> !a b t. &1 / &2 <= a /\ a <= b /\ b <= &2               *)
(*                           ==> norm(f(Cx a + ii * Cx t))                   *)
(*                               <= norm(f(Cx b + ii * Cx t)) *              *)
(*                                  (K * (abs t + &2)) rpow                  *)
(*                                  (C * (&m + &1) * (b - a))                *)
(*   LH_HALFPLANE                                                            *)
(*     |- !e. &0 < e                                                         *)
(*            ==> ?C. !m K f.                                                *)
(*                      vk_admissible m K f /\                               *)
(*                      (!s. f s = Cx(&0) /\ &0 < Re s                       *)
(*                           ==> Re s = &1 / &2) /\                          *)
(*                      (!s. &2 <= Re s                                      *)
(*                           ==> &1 / &8 <= norm(f s) /\                     *)
(*                               norm(f s) <= &7 / &4)                       *)
(*                      ==> !s. &1 / &2 <= Re s                              *)
(*                              ==> norm(f s)                                *)
(*                                  <= C * (K * (abs(Im s) + &2)) rpow       *)
(*                                         (e * (&m + &1))                   *)
(*                                                                           *)
(* Let f be such a function, s = sigma + i t and                             *)
(* l = (m + 1) log(K (|t| + 2)). For 1/2 < sigma <= 2 the real part of       *)
(* f'/f(s) is at least -C l, and |f'/f(s)| <= C (1 + 1/d) l for              *)
(* 1/2 + d <= sigma <= 2. For every real t,                                  *)
(* |f(sigma + i t)| (K (|t| + 2))^(C (m + 1) sigma) does not decrease as     *)
(* sigma goes from 1/2 to 2. If moreover 1/8 <= |f(s)| <= 7/4 for            *)
(* Re s >= 2, then f(s) = O((K (|t| + 2))^(e (m + 1))) in the closed         *)
(* half-plane Re s >= 1/2, for every e > 0: the bound of Lindelof for f.     *)
(* The exponent has the factor m + 1 because the exponent m of the growth    *)
(* multiplies the logarithms. The function Z is not bounded in Re s >= 2,    *)
(* so the last lemma does not apply to it: the theorem for zeta is put       *)
(* together apart, with the pole.                                            *)
(*                                                                           *)
(* The route.                                                                *)
(* - The local formula (LH_LOCAL). Let 1/2 < sigma <= 2 and                  *)
(*   s = sigma + i t. By VK_LOCAL there is a list rho_1, ..., rho_n of       *)
(*   the zeros of f within 7/4 of the point 2 + i t such that, for every s   *)
(*   within 33/20 of that point that is no zero of f,                        *)
(*       |f'/f(s) - sum of the 1/(s - rho_i)|                                *)
(*       <= C (log K + (m + 1) log(|t| + 2)) <= C l,                         *)
(*   and n is at most C l as well. Our s is within 3/2 of 2 + i t, and it    *)
(*   is no zero of f, because a zero of f with a positive real part has      *)
(*   the real part 1/2. Each rho_i has a real part of at least 1/4, hence    *)
(*   1/2.                                                                    *)
(* - The real part of f'/f (LH_LD_LOWER). For the zeros of the list          *)
(*       Re(1/(s - rho_i)) = (sigma - 1/2) / |s - rho_i|^2 >= 0.             *)
(*   The sum over the zeros is dropped: Re(f'/f(s)) >= -C l.                 *)
(* - The size of f'/f (LH_LD_BOUND). If sigma >= 1/2 + d, then               *)
(*   |1/(s - rho_i)| <= 1/d, and the sum over the zeros is at most           *)
(*   n / d <= C l / d: |f'/f(s)| <= C l + C l / d.                           *)
(* - A logarithm of f. The half-plane Re s > 1/2 is convex and f has no      *)
(*   zero in it, so f = exp(h) there with a holomorphic function h           *)
(*   (LH_LOG, by ZH_LOG of Extras/zeta_halfplane.ml), and h' = f'/f          *)
(*   (LH_LOG_DERIV, by the chain rule; it is stated for any open set). No    *)
(*   branch is chosen and no cut is made: only differences of h along a      *)
(*   horizontal segment are used.                                            *)
(* - Monotonicity (LH_MONOTONE_OPEN). Let 1/2 < a <= b <= 2. The mean        *)
(*   value theorem for the real part of h on the segment from a + i t to     *)
(*   b + i t (COMPLEX_MVT_LINE) gives a point u of the segment with          *)
(*       Re h(b + i t) - Re h(a + i t) = Re(f'/f(u)) (b - a)                 *)
(*                                     >= -C l (b - a).                      *)
(*   As |f| = exp(Re h), this is                                             *)
(*       |f(a + i t)| <= |f(b + i t)| (K (|t| + 2))^(C (m + 1) (b - a)).     *)
(* - From the critical line on (LH_MONOTONE). f is continuous at             *)
(*   1/2 + i t, so the inequality holds for a = 1/2 as well. Nothing has     *)
(*   to be said about t being the ordinate of a zero of f: the left side     *)
(*   is then 0.                                                              *)
(* - The bound of Lindelof for f (LH_HALFPLANE). If 1/8 <= |f(s)| <= 7/4     *)
(*   for Re s >= 2, then f is a function of the kind of ZH_HALFPLANE_BOUND   *)
(*   of Extras/zeta_halfplane.ml. Given e > 0 let d > 0 be such that         *)
(*   d <= 1/2 and C d <= e/2 (LH_WIDTH), and let B be a constant of that     *)
(*   theorem for e/2 and d. With X = K (|t| + 2), for sigma >= 1/2 + d,      *)
(*       |f(sigma + i t)| <= B X^((e/2) (m + 1)) <= B X^(e (m + 1)),         *)
(*   and for 1/2 <= sigma < 1/2 + d                                          *)
(*       |f(sigma + i t)| <= |f(1/2 + d + i t)| X^(C (m + 1) d)              *)
(*                        <= B X^((e/2) (m + 1)) X^((e/2) (m + 1)).          *)
(* - Z (LH_XI_MONOTONE). The case m = 2, K = 12 of LH_MONOTONE; as           *)
(*   12 (|t| + 2) <= (|t| + 2)^5 (VK_LOG_12),                                *)
(*       |Z(a + i t)| <= |Z(b + i t)| (|t| + 2)^(15 C (b - a)).              *)
(* - zeta (LH_ZETA_MONOTONE). For |t| >= 1 and 1/2 <= x <= 2 the modulus of  *)
(*   x + i t - 1 lies between |t| and 2 |t|, so for 1/2 <= a <= b <= 2       *)
(*       |zeta(a + i t)| <= 2 |zeta(b + i t)| (|t| + 2)^(C (b - a)).         *)
(* - The theorem. Given e > 0 let d = min(1/2, e / (2 C + 2)), so that       *)
(*   C d <= e/2, let B >= 0 be a constant of RH_ZETA_HALFPLANE_BOUND for     *)
(*   e/2 and d, and let |t| >= 1. For sigma >= 1/2 + d,                      *)
(*       |zeta(sigma + i t)| <= B |t|^(e/2) <= B |t|^e.                      *)
(*   For 1/2 <= sigma < 1/2 + d, as |t| + 2 <= 3 |t|,                        *)
(*       |zeta(sigma + i t)| <= 2 |zeta(1/2 + d + i t)| (|t| + 2)^(C d)      *)
(*                           <= 2 B |t|^(e/2) (3 |t|)^(e/2)                  *)
(*                           = 2 3^(e/2) B |t|^e.                            *)
(* - The logarithmic derivative of zeta (RH_ZETA_LOGDERIV_BOUND). At a       *)
(*   point s other than the pole and the zeros of zeta,                      *)
(*       zeta'/zeta(s) = Z'/Z(s) - 1/(s - 1)                                 *)
(*   (LH_ZETA_LOGDERIV). Let |t| >= 1, so that |1/(s - 1)| <= 1. For         *)
(*   1/2 + d <= sigma <= 2, LH_LD_BOUND for Z gives                          *)
(*       |Z'/Z(s)| <= 3 C (1 + 1/d) log(12 (|t| + 2))                        *)
(*                 <= 15 C (1 + 1/d) log(|t| + 2).                           *)
(*   For sigma > 2, -zeta'/zeta(s) is the Dirichlet series of the von        *)
(*   Mangoldt function Lambda (DSERIES_MANGOLDT_ZETA of                      *)
(*   Sieve/zeta_window.ml), which is at most the sum of the Lambda(n) / n^2  *)
(*   in absolute value, at most 12 (LH_LAMBDA_DSERIES_RIGHT, by              *)
(*   VK_LAMBDA_SERIES of Extras/von_koch_contour.ml).                        *)
(* The Riemann hypothesis is used for the estimate in the half-plane         *)
(* Re s >= 1/2 + d (in Extras/zeta_halfplane.ml), for the sign and the size  *)
(* of the terms 1/(s - rho_i) and for the logarithm of Z: in this file       *)
(* always through VK_XI_ZERO_HALF.                                           *)
(*                                                                           *)
(* Lemmas:                                                                   *)
(*   LH_LOCAL              the local formula for f'/f in 1/2 < Re s <= 2     *)
(*   LH_LD_LOWER           Re(f'/f(s)) >= -C l, 1/2 < Re s <= 2              *)
(*   LH_LD_BOUND           |f'/f(s)| <= C (1 + 1/d) l, 1/2 + d <= Re s <= 2  *)
(*   LH_LOG                a holomorphic logarithm of f in Re s > 1/2        *)
(*   LH_LOG_DERIV          the derivative of a logarithm of f is f'/f        *)
(*   LH_MONOTONE_OPEN      the monotonicity of f for 1/2 < a <= b <= 2       *)
(*   LH_MONOTONE           the monotonicity of f for 1/2 <= a <= b <= 2      *)
(*   LH_WIDTH              a width d of the strip with C d <= e/2            *)
(*   LH_HALFPLANE          the bound of Lindelof for f in Re s >= 1/2        *)
(*   LH_XI_MONOTONE        the monotonicity of Z for 1/2 <= a <= b <= 2      *)
(*   LH_ZETA_MONOTONE      the same for zeta, for |t| >= 1                   *)
(*   LH_ZETA_LOGDERIV      zeta'/zeta(s) = Z'/Z(s) - 1/(s - 1)               *)
(*   LH_LAMBDA_DSERIES_RIGHT   a Dirichlet series with |a(n)| <= Lambda(n)   *)
(*                             is at most 12 in Re s >= 2                    *)
(*                                                                           *)
(* Needs: Extras/zeta_halfplane.ml (ZH_LOG, ZH_HALFPLANE_BOUND,              *)
(* RH_ZETA_HALFPLANE_BOUND), Extras/von_koch_zeta.ml (vk_admissible,         *)
(* VK_LOCAL, VK_XI_ADMISSIBLE, VK_XI_ZERO_HALF, VK_LOG_12),                  *)
(* Extras/von_koch_contour.ml (VK_MANGOLDT_BOUND, VK_LAMBDA_SERIES),         *)
(* RH/rh_rational.ml (rh_zeta_continuation), RH/rh_primes_zeta.ml            *)
(* (RH_PRIMES_ZETA_XI_EQ, RH_PRIMES_ZETA_XI_ZERO) and Sieve/zeta_window.ml   *)
(* (DSERIES_MANGOLDT_ZETA). Of HOL Light, Examples/mangoldt.ml               *)
(* (LOG_2_BOUNDS, MANGOLDT_POS_LE), Sieve/dseries.ml (DSERIES_NORM_BOUND),   *)
(* Multivariate/zeta.ml (COMPLEX_DIFFERENTIABLE_AT_RIEMANN_ZETA) and         *)
(* Multivariate/cauchy.ml with the files below it: IN_SEGMENT_COMPONENT      *)
(* (topology.ml), COMPLEX_MVT_LINE, the chain rule COMPLEX_DIFF_CHAIN_AT     *)
(* and HAS_COMPLEX_DERIVATIVE_TRANSFORM_WITHIN_OPEN (canal.ml),              *)
(* RE_COMPLEX_INV_GE_0 (complex_algebra.ml), and the real powers with        *)
(* RPOW_MONO_LE, RPOW_LE2, RPOW_ADD and RPOW_MUL (transcendentals.ml). The   *)
(* files of Multivariate/ are all read by the load of                        *)
(* RH/riemann_hypothesis.ml, which is needed first.                          *)
(* Priority: complex.                                                        *)
(* ========================================================================= *)

type_invention_error := false;;
needs "RH/riemann_hypothesis.ml";;
type_invention_error := false;;
needs "Examples/mangoldt.ml";;
type_invention_error := false;;
needs "Multivariate/cauchy.ml";;
type_invention_error := false;;
needs "Sieve/dseries.ml";;
type_invention_error := false;;
needs "Sieve/zeta_window.ml";;
needs "RH/rh_rational.ml";;
needs "RH/rh_primes_zeta.ml";;
needs "Extras/von_koch_zeta.ml";;
needs "Extras/von_koch_contour.ml";;
needs "Extras/zeta_halfplane.ml";;
prioritize_num();;
prioritize_complex();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* The local formula to the right of the critical line. Let f be admissible  *)
(* with its zeros in Re s > 0 on the line Re s = 1/2, and 1/2 < Re s <= 2.   *)
(* In the local formula VK_LOCAL about 2 + i Im s the point s is within 3/2  *)
(* of the centre and is no zero of f, and every zero rho of the list has a   *)
(* real part of at least 1/4, hence 1/2. The number of the zeros and the     *)
(* remainder are at most C (log K + (m + 1) log(|t| + 2)) there, t = Im s,   *)
(* which is at most |C| (m + 1) log(K (|t| + 2)) as K >= 1.                  *)
(* ------------------------------------------------------------------------- *)

let LH_LOCAL = prove
 (`?C. !m K f.
        vk_admissible m K f /\
        (!s. f s = Cx(&0) /\ &0 < Re s ==> Re s = &1 / &2)
        ==> !s. &1 / &2 < Re s /\ Re s <= &2
                ==> ?n rho.
                      (!i. 1 <= i /\ i <= n ==> Re(rho i) = &1 / &2) /\
                      &n <= C * (&m + &1) * log(K * (abs(Im s) + &2)) /\
                      norm(complex_derivative f s / f s -
                           vsum(1..n) (\i. inv(s - rho i)))
                      <= C * (&m + &1) * log(K * (abs(Im s) + &2))`,
  X_CHOOSE_TAC `C:real` VK_LOCAL THEN EXISTS_TAC `abs C` THEN
  MAP_EVERY X_GEN_TAC [`m:num`; `K:real`; `f:complex->complex`] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "zh")) THEN
  X_GEN_TAC `s:complex` THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`m:num`; `K:real`; `f:complex->complex`]) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o SPEC `Im s`) THEN
  INTRO_TAC "@n rho. r1 r2 r3 r4 r5" THEN
  MAP_EVERY EXISTS_TAC [`n:num`; `rho:num->complex`] THEN
  SUBGOAL_THEN
   `C * (log K + (&m + &1) * log(abs(Im s) + &2))
    <= abs C * (&m + &1) * log(K * (abs(Im s) + &2))`
  ASSUME_TAC THENL
   [SUBGOAL_THEN `&1 <= K` ASSUME_TAC THENL
     [ASM_MESON_TAC[vk_admissible]; ALL_TAC] THEN
    ASM_SIMP_TAC[LOG_MUL; REAL_ARITH `&1 <= K ==> &0 < K`;
                 REAL_ARITH `&0 < abs t + &2`] THEN
    MP_TAC(SPEC `abs(Im s) + &2` LOG_POS) THEN
    MP_TAC(SPEC `K:real` LOG_POS) THEN ASM_REWRITE_TAC[] THEN
    SPEC_TAC(`log(abs(Im s) + &2)`,`l:real`) THEN
    SPEC_TAC(`log K`,`k:real`) THEN REPEAT GEN_TAC THEN DISCH_TAC THEN
    ANTS_TAC THENL [REAL_ARITH_TAC; DISCH_TAC] THEN
    SUBGOAL_THEN `&0 <= &m * k /\ &0 <= (&m + &1) * l` STRIP_ASSUME_TAC THENL
     [CONJ_TAC THEN MATCH_MP_TAC REAL_LE_MUL THEN
      ASM_REWRITE_TAC[REAL_POS] THEN REAL_ARITH_TAC;
      ALL_TAC] THEN
    TRANS_TAC REAL_LE_TRANS `abs C * (k + (&m + &1) * l)` THEN CONJ_TAC THENL
     [MATCH_MP_TAC REAL_LE_RMUL; MATCH_MP_TAC REAL_LE_LMUL] THEN
    ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `s - (Cx(&2) + ii * Cx(Im s)) = Cx(Re s - &2)` ASSUME_TAC THENL
   [REWRITE_TAC[COMPLEX_EQ; RE_SUB; IM_SUB; RE_ADD; IM_ADD; RE_CX; IM_CX;
                RE_MUL_II; IM_MUL_II] THEN
    REAL_ARITH_TAC;
    ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [X_GEN_TAC `i:num` THEN
    DISCH_THEN(fun th ->
      USE_THEN "r1" (STRIP_ASSUME_TAC o C MATCH_MP th)) THEN
    USE_THEN "zh" MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
    MP_TAC(SPEC `(rho:num->complex) i - (Cx(&2) + ii * Cx(Im s))`
      COMPLEX_NORM_GE_RE_IM) THEN
    REWRITE_TAC[RE_SUB; RE_ADD; RE_CX; RE_MUL_II; IM_CX] THEN
    ASM_REAL_ARITH_TAC;
    ASM_REAL_ARITH_TAC;
    REMOVE_THEN "r4" (MP_TAC o SPEC `s:complex`) THEN
    ASM_REWRITE_TAC[COMPLEX_NORM_CX] THEN
    ANTS_TAC THENL [ALL_TAC; ASM_REAL_ARITH_TAC] THEN
    CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    ASM_MESON_TAC[REAL_ARITH `&1 / &2 < x ==> &0 < x /\ ~(x = &1 / &2)`]]);;

(* ------------------------------------------------------------------------- *)
(* The real part of f'/f to the right of the critical line: Re(1/(s - rho))  *)
(* has the sign of Re s - 1/2 for the zeros rho of LH_LOCAL, so the sum over *)
(* them has a real part >= 0 and is dropped.                                 *)
(* ------------------------------------------------------------------------- *)

let LH_LD_LOWER = prove
 (`?C. !m K f.
        vk_admissible m K f /\
        (!s. f s = Cx(&0) /\ &0 < Re s ==> Re s = &1 / &2)
        ==> !s. &1 / &2 < Re s /\ Re s <= &2
                ==> --(C * (&m + &1) * log(K * (abs(Im s) + &2)))
                    <= Re(complex_derivative f s / f s)`,
  X_CHOOSE_TAC `C:real` LH_LOCAL THEN EXISTS_TAC `C:real` THEN
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th -> FIRST_X_ASSUM(MP_TAC o C MATCH_MP th)) THEN
  MATCH_MP_TAC MONO_FORALL THEN X_GEN_TAC `s:complex` THEN
  DISCH_THEN(fun th -> STRIP_TAC THEN MP_TAC th) THEN ASM_REWRITE_TAC[] THEN
  INTRO_TAC "@n rho. r1 r2 r3" THEN
  SUBGOAL_THEN `&0 <= Re(vsum(1..n) (\i. inv(s - rho i)))` MP_TAC THENL
   [SIMP_TAC[RE_VSUM; FINITE_NUMSEG] THEN MATCH_MP_TAC SUM_POS_LE_NUMSEG THEN
    X_GEN_TAC `i:num` THEN
    DISCH_THEN(fun th -> USE_THEN "r1" (ASSUME_TAC o C MATCH_MP th)) THEN
    ASM_REWRITE_TAC[RE_COMPLEX_INV_GE_0; RE_SUB] THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(SPEC `complex_derivative f s / f s - vsum(1..n) (\i. inv(s - rho i))`
    COMPLEX_NORM_GE_RE_IM) THEN
  REWRITE_TAC[RE_SUB] THEN ASM_REAL_ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* f'/f to the right of the critical line, at the distance d from it: each   *)
(* of the n <= C (m + 1) log(K (|t| + 2)) zeros rho of LH_LOCAL is on the    *)
(* line, so that |1/(s - rho)| <= 1/d, and the sum over them is at most n/d. *)
(* ------------------------------------------------------------------------- *)

let LH_LD_BOUND = prove
 (`?C. !m K f.
        vk_admissible m K f /\
        (!s. f s = Cx(&0) /\ &0 < Re s ==> Re s = &1 / &2)
        ==> !d s. &0 < d /\ &1 / &2 + d <= Re s /\ Re s <= &2
                  ==> norm(complex_derivative f s / f s)
                      <= C * (&1 + inv d) * (&m + &1) *
                         log(K * (abs(Im s) + &2))`,
  X_CHOOSE_TAC `C:real` LH_LOCAL THEN EXISTS_TAC `C:real` THEN
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th -> FIRST_X_ASSUM(ASSUME_TAC o C MATCH_MP th)) THEN
  MAP_EVERY X_GEN_TAC [`d:real`; `s:complex`] THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `s:complex`) THEN
  ANTS_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  INTRO_TAC "@n rho. r1 r2 r3" THEN
  ABBREV_TAC `B = C * (&m + &1) * log(K * (abs(Im s) + &2))` THEN
  SUBGOAL_THEN `norm(vsum(1..n) (\i. inv(s - rho i))) <= &n * inv d`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`1..n`; `\i:num. inv(s - rho i)`; `inv d:real`]
      VSUM_NORM_BOUND) THEN
    REWRITE_TAC[FINITE_NUMSEG; CARD_NUMSEG_1; IN_NUMSEG] THEN
    DISCH_THEN MATCH_MP_TAC THEN X_GEN_TAC `i:num` THEN
    DISCH_THEN(fun th -> USE_THEN "r1" (ASSUME_TAC o C MATCH_MP th)) THEN
    REWRITE_TAC[COMPLEX_NORM_INV] THEN MATCH_MP_TAC REAL_LE_INV2 THEN
    ASM_REWRITE_TAC[] THEN
    MP_TAC(SPEC `s - (rho:num->complex) i` COMPLEX_NORM_GE_RE_IM) THEN
    ASM_REWRITE_TAC[RE_SUB] THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `&n * inv d <= B * inv d` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_LE_RMUL THEN
    ASM_SIMP_TAC[REAL_LE_INV_EQ; REAL_LT_IMP_LE];
    ALL_TAC] THEN
  REWRITE_TAC[REAL_ARITH
   `C * (&1 + i) * M * l = C * M * l + (C * M * l) * i`] THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`complex_derivative f s / f s`;
                 `vsum(1..n) (\i. inv(s - rho i))`] (NORM_ARITH
   `!x v:complex. norm x <= norm(x - v) + norm v`)) THEN
  ASM_REAL_ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* A logarithm in the half-plane Re s > 1/2 of an entire function f whose    *)
(* zeros in Re s > 0 lie on the line Re s = 1/2: f has no zero in the        *)
(* half-plane, and ZH_LOG of Extras/zeta_halfplane.ml applies.               *)
(* ------------------------------------------------------------------------- *)

let LH_LOG = prove
 (`!f. f holomorphic_on (:complex) /\
       (!s. f s = Cx(&0) /\ &0 < Re s ==> Re s = &1 / &2)
       ==> ?h. h holomorphic_on {s | Re s > &1 / &2} /\
               !s. Re s > &1 / &2 ==> f s = cexp(h s)`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC ZH_LOG THEN CONJ_TAC THENL
   [ASM_MESON_TAC[HOLOMORPHIC_ON_SUBSET; SUBSET_UNIV];
    ASM_MESON_TAC[REAL_ARITH
     `&1 / &2 < x ==> &0 < x /\ ~(x = &1 / &2)`]]);;

(* ------------------------------------------------------------------------- *)
(* The derivative of a logarithm h of f on an open set u is f'/f: f = exp(h) *)
(* on u, so f' = exp(h) h' there by the chain rule, and exp(h) is never 0.   *)
(* ------------------------------------------------------------------------- *)

let LH_LOG_DERIV = prove
 (`!f h u. open u /\ f holomorphic_on u /\ h holomorphic_on u /\
           (!s. s IN u ==> f s = cexp(h s))
           ==> !s. s IN u
                   ==> (h has_complex_derivative
                        complex_derivative f s / f s) (at s)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `(h has_complex_derivative complex_derivative h s) (at s)`
  ASSUME_TAC THENL
   [REWRITE_TAC[HAS_COMPLEX_DERIVATIVE_DIFFERENTIABLE] THEN
    MATCH_MP_TAC HOLOMORPHIC_ON_IMP_DIFFERENTIABLE_AT THEN
    EXISTS_TAC `u:complex->bool` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(f has_complex_derivative (cexp(h s) * complex_derivative h s)) (at s)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC HAS_COMPLEX_DERIVATIVE_TRANSFORM_WITHIN_OPEN THEN
    MAP_EVERY EXISTS_TAC [`\z:complex. cexp(h z)`; `u:complex->bool`] THEN
    ASM_SIMP_TAC[] THEN
    MP_TAC(ISPECL [`h:complex->complex`; `cexp`; `complex_derivative h s`;
                   `cexp((h:complex->complex) s)`; `s:complex`]
      COMPLEX_DIFF_CHAIN_AT) THEN
    ASM_REWRITE_TAC[HAS_COMPLEX_DERIVATIVE_CEXP; o_DEF];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `complex_derivative f s = cexp(h s) * complex_derivative h s`
  ASSUME_TAC THENL
   [MATCH_MP_TAC HAS_COMPLEX_DERIVATIVE_DERIVATIVE THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ASM_SIMP_TAC[CEXP_NZ; COMPLEX_FIELD
   `~(e = Cx(&0)) ==> (e * d) / e = d`]);;

(* ------------------------------------------------------------------------- *)
(* Monotonicity to the right of the critical line. Let C be the absolute     *)
(* value of a constant of LH_LD_LOWER, h a logarithm of f,                   *)
(* 1/2 < a <= b <= 2 and l = (m + 1) log(K (|t| + 2)). By the mean value     *)
(* theorem on the segment from a + i t to b + i t (COMPLEX_MVT_LINE) there   *)
(* is a point u of the segment with                                          *)
(*   Re h(b + i t) - Re h(a + i t) = Re(h'(u) (b - a)) = Re(f'/f(u)) (b - a) *)
(* and this is at least -C l (b - a). As |f| = exp(Re h),                    *)
(*   |f(a + i t)| <= |f(b + i t)| exp(C l (b - a)),                          *)
(* and exp(C l (b - a)) = (K (|t| + 2))^(C (m + 1) (b - a)).                 *)
(* ------------------------------------------------------------------------- *)

let LH_MONOTONE_OPEN = prove
 (`?C. &0 <= C /\
       !m K f.
          vk_admissible m K f /\
          (!s. f s = Cx(&0) /\ &0 < Re s ==> Re s = &1 / &2)
          ==> !a b t. &1 / &2 < a /\ a <= b /\ b <= &2
                      ==> norm(f(Cx a + ii * Cx t))
                          <= norm(f(Cx b + ii * Cx t)) *
                             (K * (abs t + &2)) rpow
                             (C * (&m + &1) * (b - a))`,
  X_CHOOSE_THEN `C:real` (LABEL_TAC "ld") LH_LD_LOWER THEN
  EXISTS_TAC `abs C` THEN REWRITE_TAC[REAL_ABS_POS] THEN
  MAP_EVERY X_GEN_TAC [`m:num`; `K:real`; `f:complex->complex`] THEN
  DISCH_THEN(fun th ->
    REMOVE_THEN "ld" (LABEL_TAC "ld" o C MATCH_MP th) THEN
    STRIP_ASSUME_TAC(REWRITE_RULE[vk_admissible] th)) THEN
  REPEAT STRIP_TAC THEN
  MP_TAC(SPEC `f:complex->complex` LH_LOG) THEN
  ANTS_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `h:complex->complex` STRIP_ASSUME_TAC) THEN
  MP_TAC(SPECL [`f:complex->complex`; `h:complex->complex`;
                `{s:complex | Re s > &1 / &2}`] LH_LOG_DERIV) THEN
  ASM_REWRITE_TAC[OPEN_HALFSPACE_RE_GT; IN_ELIM_THM] THEN
  ANTS_TAC THENL
   [ASM_MESON_TAC[HOLOMORPHIC_ON_SUBSET; SUBSET_UNIV]; ALL_TAC] THEN
  DISCH_THEN(LABEL_TAC "hd") THEN
  ABBREV_TAC `s1 = Cx a + ii * Cx t` THEN
  ABBREV_TAC `s2 = Cx b + ii * Cx t` THEN
  ABBREV_TAC `l = (&m + &1) * log(K * (abs t + &2))` THEN
  SUBGOAL_THEN `&0 < K * (abs t + &2) /\ &0 <= l` STRIP_ASSUME_TAC THENL
   [MP_TAC(SPECL [`&1`; `K:real`; `&1`; `abs t + &2`] REAL_LE_MUL2) THEN
    ANTS_TAC THENL
     [ASM_REAL_ARITH_TAC; REWRITE_TAC[REAL_MUL_LID] THEN DISCH_TAC] THEN
    CONJ_TAC THENL [ASM_REAL_ARITH_TAC; EXPAND_TAC "l"] THEN
    MATCH_MP_TAC REAL_LE_MUL THEN ASM_SIMP_TAC[LOG_POS; REAL_MUL_LID] THEN
    REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `Re s1 = a /\ Im s1 = t /\ Re s2 = b /\ Im s2 = t /\
    s2 - s1 = Cx(b - a)`
  STRIP_ASSUME_TAC THENL
   [MAP_EVERY EXPAND_TAC ["s1"; "s2"] THEN
    REWRITE_TAC[COMPLEX_EQ; RE_SUB; IM_SUB; RE_ADD; IM_ADD; RE_CX; IM_CX;
                RE_MUL_II; IM_MUL_II] THEN
    REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!u. u IN segment[s1,s2] ==> Im u = t /\ &1 / &2 < Re u /\ Re u <= &2`
  (LABEL_TAC "seg") THENL
   [X_GEN_TAC `u:complex` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`s1:complex`; `s2:complex`; `u:complex`]
      IN_SEGMENT_COMPONENT) THEN
    ASM_REWRITE_TAC[DIMINDEX_2] THEN
    DISCH_THEN(fun th -> MP_TAC(SPEC `1` th) THEN MP_TAC(SPEC `2` th)) THEN
    ASM_REWRITE_TAC[ARITH; GSYM RE_DEF; GSYM IM_DEF] THEN
    ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(ISPECL [`h:complex->complex`;
                 `\u. complex_derivative f u / (f:complex->complex) u`;
                 `s1:complex`; `s2:complex`] COMPLEX_MVT_LINE) THEN
  REWRITE_TAC[] THEN ANTS_TAC THENL
   [X_GEN_TAC `u:complex` THEN
    DISCH_THEN(fun th -> USE_THEN "seg" (MP_TAC o C MATCH_MP th)) THEN
    STRIP_TAC THEN REMOVE_THEN "hd" MATCH_MP_TAC THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `u:complex` (CONJUNCTS_THEN2
   (fun th -> USE_THEN "seg" (STRIP_ASSUME_TAC o C MATCH_MP th)) MP_TAC)) THEN
  REMOVE_THEN "ld" (MP_TAC o SPEC `u:complex`) THEN
  ASM_REWRITE_TAC[RE_MUL_CX] THEN
  SUBGOAL_THEN
   `(f:complex->complex) s1 = cexp(h s1) /\ f s2 = cexp(h s2)`
   (CONJUNCTS_THEN SUBST1_TAC)
  THENL
   [CONJ_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  ASM_SIMP_TAC[rpow; NORM_CEXP; GSYM REAL_EXP_ADD; REAL_EXP_MONO_LE] THEN
  REWRITE_TAC[REAL_ARITH `(c * M * x) * L:real = (c * x) * M * L`] THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(SPECL [`C:real`; `abs C`; `l:real`] REAL_LE_RMUL) THEN
  MP_TAC(SPECL
   [`Re(complex_derivative f u / (f:complex->complex) u) + abs C * l`;
    `b - a:real`] REAL_LE_MUL) THEN
  ASM_REWRITE_TAC[REAL_ABS_LE] THEN ASM_REAL_ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* The same from the critical line on. For a = 1/2 < b every a' with         *)
(* 1/2 < a' <= b has |f(a' + i t)| <= M, M the right side at a = 1/2, since  *)
(* (K (|t| + 2))^(C (m + 1) (b - a')) increases as a' decreases; f is        *)
(* continuous at 1/2 + i t, so |f(1/2 + i t)| <= M as well. If 1/2 + i t is  *)
(* a zero of f, the left side is 0.                                          *)
(* ------------------------------------------------------------------------- *)

let LH_MONOTONE = prove
 (`?C. &0 <= C /\
       !m K f.
          vk_admissible m K f /\
          (!s. f s = Cx(&0) /\ &0 < Re s ==> Re s = &1 / &2)
          ==> !a b t. &1 / &2 <= a /\ a <= b /\ b <= &2
                      ==> norm(f(Cx a + ii * Cx t))
                          <= norm(f(Cx b + ii * Cx t)) *
                             (K * (abs t + &2)) rpow
                             (C * (&m + &1) * (b - a))`,
  X_CHOOSE_THEN `C:real` STRIP_ASSUME_TAC LH_MONOTONE_OPEN THEN
  EXISTS_TAC `C:real` THEN ASM_REWRITE_TAC[] THEN
  MAP_EVERY X_GEN_TAC [`m:num`; `K:real`; `f:complex->complex`] THEN
  DISCH_THEN(fun th ->
    FIRST_X_ASSUM(LABEL_TAC "open" o C MATCH_MP th) THEN
    STRIP_ASSUME_TAC(REWRITE_RULE[vk_admissible] (CONJUNCT1 th))) THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ASM_CASES_TAC `&1 / &2 < a` THENL
   [USE_THEN "open" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `a = &1 / &2` SUBST_ALL_TAC THENL
   [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  ASM_CASES_TAC `b = &1 / &2` THENL
   [ASM_REWRITE_TAC[REAL_SUB_REFL; REAL_MUL_RZERO; RPOW_0; REAL_MUL_RID;
                    REAL_LE_REFL];
    ALL_TAC] THEN
  ABBREV_TAC
   `M = norm((f:complex->complex)(Cx b + ii * Cx t)) *
        (K * (abs t + &2)) rpow (C * (&m + &1) * (b - &1 / &2))` THEN
  SUBGOAL_THEN
   `!a'. &1 / &2 < a' /\ a' <= b
         ==> norm((f:complex->complex)(Cx a' + ii * Cx t)) <= M`
  (LABEL_TAC "bd") THENL
   [REPEAT STRIP_TAC THEN
    REMOVE_THEN "open" (MP_TAC o SPECL [`a':real`; `b:real`; `t:real`]) THEN
    ASM_REWRITE_TAC[] THEN EXPAND_TAC "M" THEN
    MATCH_MP_TAC(REAL_ARITH
     `x * e <= x * r ==> n <= x * e ==> n <= x * r`) THEN
    MATCH_MP_TAC REAL_LE_LMUL THEN REWRITE_TAC[NORM_POS_LE] THEN
    MATCH_MP_TAC RPOW_MONO_LE THEN CONJ_TAC THENL
     [MP_TAC(SPECL [`&1`; `K:real`; `&1`; `abs t + &2`] REAL_LE_MUL2) THEN
      ASM_REAL_ARITH_TAC;
      ALL_TAC] THEN
    MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  MATCH_MP_TAC(REAL_ARITH `~(M < n) ==> n <= M`) THEN
  DISCH_THEN(LABEL_TAC "lt") THEN
  SUBGOAL_THEN `(f:complex->complex) continuous at (Cx(&1 / &2) + ii * Cx t)`
  MP_TAC THENL
   [ASM_MESON_TAC[HOLOMORPHIC_ON_IMP_DIFFERENTIABLE_AT; OPEN_UNIV; IN_UNIV;
                  COMPLEX_DIFFERENTIABLE_IMP_CONTINUOUS_AT];
    ALL_TAC] THEN
  REWRITE_TAC[continuous_at] THEN
  DISCH_THEN(MP_TAC o SPEC
   `norm((f:complex->complex)(Cx(&1 / &2) + ii * Cx t)) - M`) THEN
  ANTS_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `d:real` (CONJUNCTS_THEN2 ASSUME_TAC
   (MP_TAC o SPEC
     `Cx(&1 / &2 + min (d / &2) (b - &1 / &2)) + ii * Cx t`))) THEN
  ANTS_TAC THENL
   [REWRITE_TAC[dist; COMPLEX_RING `(a + i) - (b + i):complex = a - b`;
                GSYM CX_SUB; COMPLEX_NORM_CX] THEN
    ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  REMOVE_THEN "bd" (MP_TAC o SPEC
   `&1 / &2 + min (d / &2) (b - &1 / &2)`) THEN
  ANTS_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  REMOVE_THEN "lt" MP_TAC THEN CONV_TAC NORM_ARITH);;

(* ------------------------------------------------------------------------- *)
(* The width of the strip next to the critical line across which the         *)
(* monotonicity is used: for e > 0 and A >= 0 the number                     *)
(* d = min(1/2, e / (2 A + 2)) is positive, and A d <= e/2.                  *)
(* ------------------------------------------------------------------------- *)

let LH_WIDTH = prove
 (`!e A. &0 < e /\ &0 <= A
         ==> ?d. &0 < d /\ d <= &1 / &2 /\ A * d <= e / &2`,
  REPEAT STRIP_TAC THEN
  ABBREV_TAC `q = e / (&2 * A + &2)` THEN
  SUBGOAL_THEN `&0 < q /\ q * (&2 * A + &2) = e` STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "q" THEN
    ASM_SIMP_TAC[REAL_LT_DIV; REAL_DIV_RMUL; REAL_ARITH
     `&0 <= A ==> &0 < &2 * A + &2 /\ ~(&2 * A + &2 = &0)`];
    ALL_TAC] THEN
  EXISTS_TAC `min (&1 / &2) q` THEN
  MP_TAC(SPECL [`A:real`; `min (&1 / &2) q`; `q:real`] REAL_LE_LMUL) THEN
  ASM_REAL_ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* The bound of Lindelof for an admissible f with its zeros in Re s > 0 on   *)
(* the line and with 1/8 <= |f(s)| <= 7/4 for Re s >= 2: such an f is a      *)
(* function of the kind of ZH_HALFPLANE_BOUND. Given e, let A be a constant  *)
(* of LH_MONOTONE, d a width of LH_WIDTH for e and A, so that A d <= e/2,    *)
(* and B a constant of ZH_HALFPLANE_BOUND for e/2 and d. Let                 *)
(* t = Im s, X = K (|t| + 2) and w = X^((e/2) (m + 1)). Then X >= 1,         *)
(* X^(e (m + 1)) = w^2 and w >= 1; and |f(z)| <= |B| w for Re z >= 1/2 + d,  *)
(* Im z = t. If Re s >= 1/2 + d, then |f(s)| <= |B| w <= |B| w^2. Otherwise  *)
(* |f(s)| <= |f(1/2 + d + i t)| X^(A (m + 1) (1/2 + d - Re s)) <= (|B| w) w, *)
(* as A (m + 1) (1/2 + d - Re s) <= A d (m + 1) <= (e/2) (m + 1).            *)
(* ------------------------------------------------------------------------- *)

let LH_HALFPLANE = prove
 (`!e. &0 < e
       ==> ?C. !m K f.
                 vk_admissible m K f /\
                 (!s. f s = Cx(&0) /\ &0 < Re s ==> Re s = &1 / &2) /\
                 (!s. &2 <= Re s
                      ==> &1 / &8 <= norm(f s) /\ norm(f s) <= &7 / &4)
                 ==> !s. &1 / &2 <= Re s
                         ==> norm(f s)
                             <= C * (K * (abs(Im s) + &2)) rpow
                                    (e * (&m + &1))`,
  X_GEN_TAC `e:real` THEN DISCH_TAC THEN
  X_CHOOSE_THEN `A:real` (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "mono"))
    LH_MONOTONE THEN
  MP_TAC(SPECL [`e:real`; `A:real`] LH_WIDTH) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `d:real` STRIP_ASSUME_TAC) THEN
  MP_TAC(SPECL [`e / &2`; `d:real`] ZH_HALFPLANE_BOUND) THEN
  ASM_REWRITE_TAC[REAL_HALF] THEN
  DISCH_THEN(X_CHOOSE_THEN `B:real` (LABEL_TAC "hp")) THEN
  EXISTS_TAC `abs B` THEN
  MAP_EVERY X_GEN_TAC [`m:num`; `K:real`; `f:complex->complex`] THEN
  STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [vk_admissible]) THEN
  REMOVE_THEN "mono" (MP_TAC o SPECL
   [`m:num`; `K:real`; `f:complex->complex`]) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(LABEL_TAC "mono") THEN
  REMOVE_THEN "hp" (MP_TAC o SPECL
   [`m:num`; `K:real`; `f:complex->complex`]) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [CONJ_TAC THENL
     [ASM_MESON_TAC[HOLOMORPHIC_ON_SUBSET; SUBSET_UNIV]; ALL_TAC] THEN
    X_GEN_TAC `z:complex` THEN DISCH_TAC THEN CONJ_TAC THENL
     [ASM_MESON_TAC[REAL_ARITH `&1 / &2 < x ==> &0 < x /\ ~(x = &1 / &2)`];
      FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REAL_ARITH_TAC];
    DISCH_THEN(LABEL_TAC "hp")] THEN
  X_GEN_TAC `s:complex` THEN DISCH_TAC THEN
  ABBREV_TAC `t = Im s` THEN
  SUBGOAL_THEN `Cx(Re s) + ii * Cx t = s` ASSUME_TAC THENL
   [EXPAND_TAC "t" THEN REWRITE_TAC[GSYM COMPLEX_EXPAND]; ALL_TAC] THEN
  ABBREV_TAC `X = K * (abs t + &2)` THEN
  SUBGOAL_THEN `&1 <= X` ASSUME_TAC THENL
   [EXPAND_TAC "X" THEN
    MP_TAC(SPECL [`&1`; `K:real`; `&1`; `abs t + &2`] REAL_LE_MUL2) THEN
    ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `X rpow (e * (&m + &1)) =
    X rpow (e / &2 * (&m + &1)) * X rpow (e / &2 * (&m + &1)) /\
    &1 <= X rpow (e / &2 * (&m + &1))`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[GSYM RPOW_ADD; REAL_ARITH `&1 <= x ==> &0 < x`] THEN
    CONJ_TAC THENL [AP_TERM_TAC THEN REAL_ARITH_TAC; ALL_TAC] THEN
    MATCH_MP_TAC RPOW_LE_1 THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC REAL_LE_MUL THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  ABBREV_TAC `w = X rpow (e / &2 * (&m + &1))` THEN
  SUBGOAL_THEN
   `!z. &1 / &2 + d <= Re z /\ Im z = t
        ==> norm((f:complex->complex) z) <= abs B * w`
  (LABEL_TAC "zw") THENL
   [X_GEN_TAC `z:complex` THEN STRIP_TAC THEN
    REMOVE_THEN "hp" (MP_TAC o SPEC `z:complex`) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MP_TAC o CONJUNCT1) THEN
    MATCH_MP_TAC(REAL_ARITH `b <= c ==> a <= b ==> a <= c`) THEN
    MATCH_MP_TAC REAL_LE_RMUL THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  ASM_CASES_TAC `&1 / &2 + d <= Re s` THENL
   [REMOVE_THEN "zw" (MP_TAC o SPEC `s:complex`) THEN ASM_REWRITE_TAC[] THEN
    MP_TAC(SPECL [`abs B * w`; `w - &1`] REAL_LE_MUL) THEN
    MP_TAC(SPECL [`abs B`; `w:real`] REAL_LE_MUL) THEN
    ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  REMOVE_THEN "mono" (MP_TAC o SPECL [`Re s`; `&1 / &2 + d`; `t:real`]) THEN
  ASM_REWRITE_TAC[] THEN
  ANTS_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  MATCH_MP_TAC(REAL_ARITH
   `x * y <= (abs B * w) * w ==> n <= x * y ==> n <= abs B * w * w`) THEN
  MATCH_MP_TAC REAL_LE_MUL2 THEN REWRITE_TAC[NORM_POS_LE] THEN
  REPEAT CONJ_TAC THENL
   [REMOVE_THEN "zw" MATCH_MP_TAC THEN
    REWRITE_TAC[RE_ADD; IM_ADD; RE_CX; IM_CX; RE_MUL_II; IM_MUL_II] THEN
    REAL_ARITH_TAC;
    MATCH_MP_TAC RPOW_POS_LE THEN ASM_REAL_ARITH_TAC;
    EXPAND_TAC "w" THEN MATCH_MP_TAC RPOW_MONO_LE THEN ASM_REWRITE_TAC[] THEN
    MP_TAC(SPECL [`A:real`; `(&1 / &2 + d) - Re s`; `d:real`]
      REAL_LE_LMUL) THEN
    MP_TAC(SPECL [`A * ((&1 / &2 + d) - Re s)`; `e / &2`; `&m + &1`]
      REAL_LE_RMUL) THEN
    ASM_REAL_ARITH_TAC]);;

(* ------------------------------------------------------------------------- *)
(* The function Z: the case m = 2, K = 12 of LH_MONOTONE (VK_XI_ADMISSIBLE,  *)
(* VK_XI_ZERO_HALF). For a = |t| + 2 we have log(12 a) <= 5 log a            *)
(* (VK_LOG_12), so that (12 a)^(3 C x) <= a^(15 C x) for x >= 0.             *)
(* ------------------------------------------------------------------------- *)

let LH_XI_MONOTONE = prove
 (`?C. &0 <= C /\
       !a b t. &1 / &2 <= a /\ a <= b /\ b <= &2
               ==> norm(rh_zeta_continuation(Cx a + ii * Cx t))
                   <= norm(rh_zeta_continuation(Cx b + ii * Cx t)) *
                      (abs t + &2) rpow (C * (b - a))`,
  X_CHOOSE_THEN `C:real` (CONJUNCTS_THEN2 ASSUME_TAC
   (MP_TAC o SPECL [`2`; `&12`; `rh_zeta_continuation`])) LH_MONOTONE THEN
  REWRITE_TAC[VK_XI_ADMISSIBLE; VK_XI_ZERO_HALF] THEN DISCH_TAC THEN
  EXISTS_TAC `&15 * C` THEN
  CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  REPEAT STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`a:real`; `b:real`; `t:real`]) THEN
  ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC(REAL_ARITH `x * e <= x * r ==> n <= x * e ==> n <= x * r`) THEN
  MATCH_MP_TAC REAL_LE_LMUL THEN REWRITE_TAC[NORM_POS_LE] THEN
  MP_TAC(SPEC `abs t + &2` VK_LOG_12) THEN
  ANTS_TAC THENL [REAL_ARITH_TAC; STRIP_TAC] THEN
  SIMP_TAC[rpow; REAL_EXP_MONO_LE; REAL_ARITH
   `&0 < abs t + &2 /\ &0 < &12 * (abs t + &2)`] THEN
  MP_TAC(SPECL [`C * (b - a):real`; `&3 * log(&12 * (abs t + &2))`;
                `&15 * log(abs t + &2)`] REAL_LE_LMUL) THEN
  MP_TAC(SPECL [`C:real`; `b - a:real`] REAL_LE_MUL) THEN
  ASM_REAL_ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* The same for zeta itself, away from the pole. For |t| >= 1 and            *)
(* 1/2 <= x <= 2 the modulus m of x + i t - 1 lies between |t| and 2 |t|,    *)
(* and |Z| = m |zeta| at x + i t. With m1 at a, m2 at b and                  *)
(* r = (|t| + 2)^(C (b - a)),                                                *)
(*   |t| |zeta(a + i t)| <= m1 |zeta(a + i t)| = |Z(a + i t)|                *)
(*     <= |Z(b + i t)| r = m2 |zeta(b + i t)| r <= 2 |t| |zeta(b + i t)| r.  *)
(* ------------------------------------------------------------------------- *)

let LH_ZETA_MONOTONE = prove
 (`?C. &0 <= C /\
       !a b t. &1 / &2 <= a /\ a <= b /\ b <= &2 /\ &1 <= abs t
               ==> norm(riemann_zeta(Cx a + ii * Cx t))
                   <= &2 * norm(riemann_zeta(Cx b + ii * Cx t)) *
                      (abs t + &2) rpow (C * (b - a))`,
  X_CHOOSE_THEN `C:real` STRIP_ASSUME_TAC LH_XI_MONOTONE THEN
  EXISTS_TAC `C:real` THEN ASM_REWRITE_TAC[] THEN
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `!x. &1 / &2 <= x /\ x <= &2
        ==> ?m. abs t <= m /\ m <= &2 * abs t /\
                norm(rh_zeta_continuation(Cx x + ii * Cx t)) =
                m * norm(riemann_zeta(Cx x + ii * Cx t))`
   (fun th -> MP_TAC(SPEC `b:real` th) THEN MP_TAC(SPEC `a:real` th))
  THENL
   [X_GEN_TAC `x:real` THEN STRIP_TAC THEN
    ABBREV_TAC `z = Cx x + ii * Cx t` THEN
    EXISTS_TAC `norm(z - Cx(&1))` THEN
    SUBGOAL_THEN `Re z = x /\ Im z = t` STRIP_ASSUME_TAC THENL
     [EXPAND_TAC "z" THEN
      REWRITE_TAC[RE_ADD; IM_ADD; RE_CX; IM_CX; RE_MUL_II; IM_MUL_II] THEN
      REAL_ARITH_TAC;
      ALL_TAC] THEN
    SUBGOAL_THEN `~(z = Cx(&1))` ASSUME_TAC THENL
     [DISCH_THEN(MP_TAC o AP_TERM `Im`) THEN ASM_REWRITE_TAC[IM_CX] THEN
      ASM_REAL_ARITH_TAC;
      ALL_TAC] THEN
    ASM_SIMP_TAC[RH_PRIMES_ZETA_XI_EQ; COMPLEX_NORM_MUL] THEN
    MP_TAC(SPEC `z - Cx(&1)` COMPLEX_NORM_GE_RE_IM) THEN
    MP_TAC(SPEC `z - Cx(&1)` COMPLEX_NORM_LE_RE_IM) THEN
    ASM_REWRITE_TAC[RE_SUB; IM_SUB; RE_CX; IM_CX] THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  ANTS_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `m1:real` STRIP_ASSUME_TAC) THEN
  ANTS_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `m2:real` STRIP_ASSUME_TAC) THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`a:real`; `b:real`; `t:real`]) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MATCH_MP_TAC REAL_LE_LCANCEL_IMP THEN EXISTS_TAC `abs t` THEN
  CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  MP_TAC(SPECL
   [`abs t`; `m1:real`; `norm(riemann_zeta(Cx a + ii * Cx t))`]
   REAL_LE_RMUL) THEN
  MP_TAC(SPECL
   [`m2:real`; `&2 * abs t`;
    `norm(riemann_zeta(Cx b + ii * Cx t)) *
     (abs t + &2) rpow (C * (b - a))`]
   REAL_LE_RMUL) THEN
  ASM_SIMP_TAC[NORM_POS_LE; REAL_LE_MUL; RPOW_POS_LE;
               REAL_ARITH `&0 <= abs t + &2`] THEN
  ASM_REAL_ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* The Lindelof hypothesis, uniformly in the closed half-plane. Given e, let *)
(* K be a constant of LH_ZETA_MONOTONE, d one of LH_WIDTH for e and K, so    *)
(* that K d <= e/2, and B a constant of RH_ZETA_HALFPLANE_BOUND for e/2 and  *)
(* d. Let t = Im s with |t| >= 1, w = |t|^(e/2) and c = 3^(e/2). Then        *)
(* |t|^e = w^2, w >= 1, c >= 1, and (|t| + 2)^x <= (3 |t|)^(e/2) = c w for   *)
(* x <= e/2; and |zeta(z)| <= |B| w for Re z >= 1/2 + d, Im z = t. If        *)
(* Re s >= 1/2 + d, then |zeta(s)| <= |B| w <= 2 c |B| w^2. Otherwise        *)
(* |zeta(s)| <= 2 |zeta(1/2 + d + i t)| (|t| + 2)^(K (1/2 + d - Re s))       *)
(* <= 2 (|B| w) (c w).                                                       *)
(* ------------------------------------------------------------------------- *)

let LINDELOF_HYPOTHESIS_HALFPLANE = prove
 (`!e. &0 < e
       ==> ?C. !s. &1 / &2 <= Re s /\ &1 <= abs(Im s)
                   ==> norm(riemann_zeta s) <= C * abs(Im s) rpow e`,
  X_GEN_TAC `e:real` THEN DISCH_TAC THEN
  X_CHOOSE_THEN `K:real` (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "mono"))
    LH_ZETA_MONOTONE THEN
  MP_TAC(SPECL [`e:real`; `K:real`] LH_WIDTH) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `d:real` STRIP_ASSUME_TAC) THEN
  MP_TAC(SPECL [`e / &2`; `d:real`] RH_ZETA_HALFPLANE_BOUND) THEN
  ASM_REWRITE_TAC[REAL_HALF] THEN
  DISCH_THEN(X_CHOOSE_THEN `B:real` (LABEL_TAC "hp")) THEN
  EXISTS_TAC `&2 * &3 rpow (e / &2) * abs B` THEN
  X_GEN_TAC `s:complex` THEN STRIP_TAC THEN
  ABBREV_TAC `t = Im s` THEN
  SUBGOAL_THEN `Cx(Re s) + ii * Cx t = s` ASSUME_TAC THENL
   [EXPAND_TAC "t" THEN REWRITE_TAC[GSYM COMPLEX_EXPAND]; ALL_TAC] THEN
  SUBGOAL_THEN
   `abs t rpow e = abs t rpow (e / &2) * abs t rpow (e / &2) /\
    &1 <= abs t rpow (e / &2) /\ &1 <= &3 rpow (e / &2)`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[GSYM RPOW_ADD; REAL_ARITH `&1 <= x ==> &0 < x`;
                 REAL_HALF] THEN
    CONJ_TAC THEN MATCH_MP_TAC RPOW_LE_1 THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!x. x <= e / &2
        ==> (abs t + &2) rpow x <= &3 rpow (e / &2) * abs t rpow (e / &2)`
  (LABEL_TAC "pw") THENL
   [X_GEN_TAC `x:real` THEN DISCH_TAC THEN REWRITE_TAC[GSYM RPOW_MUL] THEN
    TRANS_TAC REAL_LE_TRANS `(abs t + &2) rpow (e / &2)` THEN CONJ_TAC THENL
     [MATCH_MP_TAC RPOW_MONO_LE; MATCH_MP_TAC RPOW_LE2] THEN
    ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  ABBREV_TAC `w = abs t rpow (e / &2)` THEN
  ABBREV_TAC `c = &3 rpow (e / &2)` THEN
  SUBGOAL_THEN
   `!z. &1 / &2 + d <= Re z /\ Im z = t
        ==> norm(riemann_zeta z) <= abs B * w`
  (LABEL_TAC "zw") THENL
   [X_GEN_TAC `z:complex` THEN STRIP_TAC THEN
    REMOVE_THEN "hp" (MP_TAC o SPEC `z:complex`) THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC(REAL_ARITH `b <= c ==> a <= b ==> a <= c`) THEN
    MATCH_MP_TAC REAL_LE_RMUL THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  ASM_CASES_TAC `&1 / &2 + d <= Re s` THENL
   [REMOVE_THEN "zw" (MP_TAC o SPEC `s:complex`) THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC(REAL_ARITH
     `&1 * (abs B * w) <= (&2 * c * w) * (abs B * w)
      ==> n <= abs B * w ==> n <= (&2 * c * abs B) * w * w`) THEN
    MATCH_MP_TAC REAL_LE_RMUL THEN CONJ_TAC THENL
     [MP_TAC(SPECL [`&1`; `c:real`; `&1`; `w:real`] REAL_LE_MUL2) THEN
      ASM_REAL_ARITH_TAC;
      MATCH_MP_TAC REAL_LE_MUL THEN ASM_REAL_ARITH_TAC];
    ALL_TAC] THEN
  REMOVE_THEN "mono" (MP_TAC o SPECL [`Re s`; `&1 / &2 + d`; `t:real`]) THEN
  ASM_REWRITE_TAC[] THEN
  ANTS_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  MATCH_MP_TAC(REAL_ARITH
   `x * y <= (abs B * w) * (c * w)
    ==> n <= &2 * x * y ==> n <= (&2 * c * abs B) * w * w`) THEN
  MATCH_MP_TAC REAL_LE_MUL2 THEN REWRITE_TAC[NORM_POS_LE] THEN
  REPEAT CONJ_TAC THENL
   [REMOVE_THEN "zw" MATCH_MP_TAC THEN
    REWRITE_TAC[RE_ADD; IM_ADD; RE_CX; IM_CX; RE_MUL_II; IM_MUL_II] THEN
    REAL_ARITH_TAC;
    MATCH_MP_TAC RPOW_POS_LE THEN REAL_ARITH_TAC;
    REMOVE_THEN "pw" MATCH_MP_TAC THEN
    MP_TAC(SPECL [`K:real`; `(&1 / &2 + d) - Re s`; `d:real`]
      REAL_LE_LMUL) THEN
    ASM_REAL_ARITH_TAC]);;

(* ------------------------------------------------------------------------- *)
(* The Lindelof hypothesis: the case Re s = 1/2.                             *)
(* ------------------------------------------------------------------------- *)

let LINDELOF_HYPOTHESIS = prove
 (`!e. &0 < e
       ==> ?C. !t. &1 <= abs t
                   ==> norm(riemann_zeta(Cx(&1 / &2) + ii * Cx t))
                       <= C * abs t rpow e`,
  X_GEN_TAC `e:real` THEN
  DISCH_THEN(X_CHOOSE_TAC `C:real` o MATCH_MP
    LINDELOF_HYPOTHESIS_HALFPLANE) THEN
  EXISTS_TAC `C:real` THEN X_GEN_TAC `t:real` THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `Cx(&1 / &2) + ii * Cx t`) THEN
  ASM_REWRITE_TAC[RE_ADD; IM_ADD; RE_CX; IM_CX; RE_MUL_II; IM_MUL_II;
                  REAL_NEG_0; REAL_ADD_RID; REAL_ADD_LID; REAL_LE_REFL]);;

(* ------------------------------------------------------------------------- *)
(* The logarithmic derivative of zeta at a point s other than the pole and   *)
(* the zeros: Z(w) = (w - 1) zeta(w) off the pole, so that                   *)
(* Z'(s) = (s - 1) zeta'(s) + zeta(s), and                                   *)
(*   zeta'/zeta(s) = Z'/Z(s) - 1/(s - 1).                                    *)
(* ------------------------------------------------------------------------- *)

let LH_ZETA_LOGDERIV = prove
 (`!s. ~(s = Cx(&1)) /\ ~(riemann_zeta s = Cx(&0))
       ==> complex_derivative riemann_zeta s / riemann_zeta s =
           complex_derivative rh_zeta_continuation s /
           rh_zeta_continuation s -
           Cx(&1) / (s - Cx(&1))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `complex_derivative rh_zeta_continuation s =
    (s - Cx(&1)) * complex_derivative riemann_zeta s +
    Cx(&1) * riemann_zeta s`
  SUBST1_TAC THENL
   [MATCH_MP_TAC HAS_COMPLEX_DERIVATIVE_DERIVATIVE THEN
    MATCH_MP_TAC HAS_COMPLEX_DERIVATIVE_TRANSFORM_WITHIN_OPEN THEN
    MAP_EVERY EXISTS_TAC
     [`\w. (w - Cx(&1)) * riemann_zeta w`; `(:complex) DELETE Cx(&1)`] THEN
    ASM_SIMP_TAC[OPEN_DELETE; OPEN_UNIV; IN_DELETE; IN_UNIV;
                 RH_PRIMES_ZETA_XI_EQ] THEN
    MP_TAC(ISPECL [`\w:complex. w - Cx(&1)`; `Cx(&1)`; `riemann_zeta`;
                   `complex_derivative riemann_zeta s`; `s:complex`]
      HAS_COMPLEX_DERIVATIVE_MUL_AT) THEN
    ASM_SIMP_TAC[HAS_COMPLEX_DERIVATIVE_DIFFERENTIABLE;
                 COMPLEX_DIFFERENTIABLE_AT_RIEMANN_ZETA] THEN
    DISCH_THEN MATCH_MP_TAC THEN COMPLEX_DIFF_TAC THEN
    CONV_TAC COMPLEX_RING;
    ALL_TAC] THEN
  ASM_SIMP_TAC[RH_PRIMES_ZETA_XI_EQ] THEN
  UNDISCH_TAC `~(s = Cx(&1))` THEN
  UNDISCH_TAC `~(riemann_zeta s = Cx(&0))` THEN
  CONV_TAC COMPLEX_FIELD);;

(* ------------------------------------------------------------------------- *)
(* A Dirichlet series whose coefficients are at most those of the von        *)
(* Mangoldt function Lambda in absolute value, in the half-plane Re s >= 2:  *)
(* it is at most the sum of the Lambda(n) / n^2 in absolute value, which is  *)
(* at most 12 (DSERIES_NORM_BOUND, VK_MANGOLDT_BOUND, VK_LAMBDA_SERIES).     *)
(* ------------------------------------------------------------------------- *)

let LH_LAMBDA_DSERIES_RIGHT = prove
 (`!a s. (!n. 1 <= n ==> norm(a n) <= mangoldt n) /\ &2 <= Re s
         ==> norm(dseries a s) <= &12`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC DSERIES_NORM_BOUND THEN
  MAP_EVERY EXISTS_TAC [`&1`; `1`] THEN REPEAT CONJ_TAC THENL
   [X_GEN_TAC `n:num` THEN DISCH_TAC THEN
    MP_TAC(SPEC `n:num` VK_MANGOLDT_BOUND) THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `n:num`) THEN
    ASM_REWRITE_TAC[COMPLEX_NORM_CX] THEN REAL_ARITH_TAC;
    ASM_REAL_ARITH_TAC;
    X_GEN_TAC `N:num` THEN MATCH_MP_TAC REAL_LE_TRANS THEN
    EXISTS_TAC `sum(1..N) (\n. norm(Cx(mangoldt n)) * &n rpow (-- &2))` THEN
    REWRITE_TAC[VK_LAMBDA_SERIES] THEN MATCH_MP_TAC SUM_LE_NUMSEG THEN
    X_GEN_TAC `n:num` THEN STRIP_TAC THEN REWRITE_TAC[] THEN
    MATCH_MP_TAC REAL_LE_MUL2 THEN
    REWRITE_TAC[NORM_POS_LE; COMPLEX_NORM_CX] THEN
    SIMP_TAC[RPOW_POS_LE; REAL_POS] THEN CONJ_TAC THENL
     [MATCH_MP_TAC(REAL_ARITH `x <= m ==> x <= abs m`) THEN ASM_SIMP_TAC[];
      MATCH_MP_TAC RPOW_MONO_LE THEN
      ASM_REWRITE_TAC[REAL_OF_NUM_LE] THEN ASM_REAL_ARITH_TAC]]);;

(* ------------------------------------------------------------------------- *)
(* The logarithmic derivative of zeta to the right of the critical line.     *)
(* Let Re s >= 1/2 + d, t = Im s with |t| >= 1 and l = log(|t| + 2) >= 1/2.  *)
(* If Re s <= 2, then |Z'/Z(s)| <= C (1 + 1/d) 3 log(12 (|t| + 2)) by        *)
(* LH_LD_BOUND for Z (m = 2, K = 12), which is at most 15 |C| (1 + 1/d) l    *)
(* by VK_LOG_12; s is no zero of zeta by the Riemann hypothesis              *)
(* (VK_XI_ZERO_HALF), |s - 1| >= |t| >= 1, and so by LH_ZETA_LOGDERIV        *)
(*   |zeta'/zeta(s)| <= |Z'/Z(s)| + 1 <= (15 |C| (1 + 1/d) + 2) l.           *)
(* If Re s > 2, then -zeta'/zeta(s) is the Dirichlet series of the von       *)
(* Mangoldt function (DSERIES_MANGOLDT_ZETA), which is at most 12 <= 24 l    *)
(* in absolute value (LH_LAMBDA_DSERIES_RIGHT).                              *)
(* ------------------------------------------------------------------------- *)

let RH_ZETA_LOGDERIV_BOUND = prove
 (`!d. &0 < d
       ==> ?C. !s. &1 / &2 + d <= Re s /\ &1 <= abs(Im s)
                   ==> norm(complex_derivative riemann_zeta s /
                            riemann_zeta s)
                       <= C * log(abs(Im s) + &2)`,
  X_GEN_TAC `d:real` THEN DISCH_TAC THEN
  X_CHOOSE_THEN `C:real`
   (MP_TAC o SPECL [`2`; `&12`; `rh_zeta_continuation`]) LH_LD_BOUND THEN
  REWRITE_TAC[VK_XI_ADMISSIBLE; VK_XI_ZERO_HALF] THEN
  DISCH_THEN(LABEL_TAC "ld" o SPEC `d:real`) THEN
  EXISTS_TAC `&15 * abs C * (&1 + inv d) + &24` THEN
  X_GEN_TAC `s:complex` THEN STRIP_TAC THEN
  SUBGOAL_THEN `&0 <= abs C * (&1 + inv d)` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_LE_MUL THEN REWRITE_TAC[REAL_ABS_POS] THEN
    MP_TAC(SPEC `d:real` REAL_LE_INV_EQ) THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(SPEC `abs(Im s) + &2` VK_LOG_12) THEN
  ANTS_TAC THENL [REAL_ARITH_TAC; ALL_TAC] THEN
  MP_TAC(SPECL [`&2`; `abs(Im s) + &2`] LOG_MONO_LE_IMP) THEN
  ANTS_TAC THENL [REAL_ARITH_TAC; ALL_TAC] THEN
  MP_TAC LOG_2_BOUNDS THEN
  ABBREV_TAC `l = log(abs(Im s) + &2)` THEN
  ABBREV_TAC `L = log(&12 * (abs(Im s) + &2))` THEN
  REPEAT STRIP_TAC THEN
  ASM_CASES_TAC `Re s <= &2` THENL
   [SUBGOAL_THEN `~(s = Cx(&1))` ASSUME_TAC THENL
     [DISCH_THEN(MP_TAC o AP_TERM `Im`) THEN REWRITE_TAC[IM_CX] THEN
      ASM_REAL_ARITH_TAC;
      ALL_TAC] THEN
    SUBGOAL_THEN `~(riemann_zeta s = Cx(&0))` ASSUME_TAC THENL
     [DISCH_TAC THEN MP_TAC(SPEC `s:complex` VK_XI_ZERO_HALF) THEN
      ASM_SIMP_TAC[RH_PRIMES_ZETA_XI_ZERO] THEN ASM_REAL_ARITH_TAC;
      ALL_TAC] THEN
    ASM_SIMP_TAC[LH_ZETA_LOGDERIV] THEN
    MATCH_MP_TAC(NORM_ARITH
     `norm(v:complex) <= &1 /\ norm(x:complex) <= b - &1
      ==> norm(x - v) <= b`) THEN
    CONJ_TAC THENL
     [REWRITE_TAC[COMPLEX_NORM_DIV; COMPLEX_NORM_CX; REAL_ABS_NUM;
                  real_div; REAL_MUL_LID] THEN
      MATCH_MP_TAC REAL_INV_LE_1 THEN
      MP_TAC(SPEC `s - Cx(&1)` COMPLEX_NORM_GE_RE_IM) THEN
      REWRITE_TAC[IM_SUB; IM_CX] THEN ASM_REAL_ARITH_TAC;
      ALL_TAC] THEN
    REMOVE_THEN "ld" (MP_TAC o SPEC `s:complex`) THEN ASM_REWRITE_TAC[] THEN
    MP_TAC(SPECL [`C:real`; `abs C`; `(&1 + inv d) * (&2 + &1) * L`]
      REAL_LE_RMUL) THEN
    MP_TAC(SPECL [`abs C * (&1 + inv d)`; `(&2 + &1) * L`; `&15 * l`]
      REAL_LE_LMUL) THEN
    MP_TAC(SPECL [`&1 + inv d`; `(&2 + &1) * L`] REAL_LE_MUL) THEN
    MP_TAC(SPEC `d:real` REAL_LE_INV_EQ) THEN
    ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `&2 <= Re s /\ &1 < Re s` STRIP_ASSUME_TAC THENL
   [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  MP_TAC(ISPECL [`\n:num. Cx(mangoldt n)`; `s:complex`]
    LH_LAMBDA_DSERIES_RIGHT) THEN
  ASM_SIMP_TAC[DSERIES_MANGOLDT_ZETA; NORM_NEG; COMPLEX_NORM_CX;
               MANGOLDT_POS_LE; REAL_ARITH `&0 <= x ==> abs x <= x`] THEN
  MP_TAC(SPECL [`abs C * (&1 + inv d)`; `l:real`] REAL_LE_MUL) THEN
  ASM_REAL_ARITH_TAC);;

prioritize_real();;
prioritize_num();;
