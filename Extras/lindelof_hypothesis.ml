(* ========================================================================= *)
(* The Lindelof hypothesis: by the Riemann hypothesis, zeta(s) = O(|t|^e)    *)
(* for every e > 0, on the critical line and uniformly in the closed         *)
(* half-plane Re s >= 1/2.                                                   *)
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
(*                                                                           *)
(* In the usual notation, s = sigma + i t: for every e > 0,                  *)
(*   zeta(1/2 + i t) = O(|t|^e),                                             *)
(*   zeta(sigma + i t) = O(|t|^e) uniformly in sigma >= 1/2,                 *)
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
(*                                                                           *)
(* For Re s >= 1/2 + d with a fixed d > 0 the estimate is a theorem of       *)
(* Extras/zeta_halfplane.ml (RH_ZETA_HALFPLANE_BOUND): for every e > 0,      *)
(*   zeta(sigma + i t) = O(|t|^e) uniformly in sigma >= 1/2 + d.             *)
(* This file carries it to the critical line. In the books that step is      *)
(* the convexity of the order of zeta(sigma + i t) as a function of sigma    *)
(* (the theorem of Phragmen and Lindelof; Titchmarsh, chapters V and XIII).  *)
(* Here it is a monotonicity in sigma, which the Riemann hypothesis gives    *)
(* through the local formula for the logarithmic derivative, VK_XI_LOCAL of  *)
(* Extras/von_koch_zeta.ml; neither a convexity theorem nor the functional   *)
(* equation is used.                                                         *)
(*                                                                           *)
(* Notation. Z(s) = (s - 1) zeta(s) is the entire function                   *)
(* rh_zeta_continuation (RH/rh_rational.ml), and Z'/Z is                     *)
(* rh_primes_zeta_xi_ld (RH/rh_primes_zeta.ml).                              *)
(*                                                                           *)
(*   LH_XI_LD_LOWER                                                          *)
(*     |- ?C. !s. &1 / &2 < Re s /\ Re s <= &2                               *)
(*                ==> --(C * log(abs(Im s) + &2))                            *)
(*                    <= Re(rh_primes_zeta_xi_ld s)                          *)
(*   LH_XI_MONOTONE                                                          *)
(*     |- ?C. &0 <= C /\                                                     *)
(*            !a b t. &1 / &2 <= a /\ a <= b /\ b <= &2                      *)
(*                    ==> norm(rh_zeta_continuation(Cx a + ii * Cx t))       *)
(*                        <= norm(rh_zeta_continuation(Cx b + ii * Cx t)) *  *)
(*                           (abs t + &2) rpow (C * (b - a))                 *)
(*                                                                           *)
(* For 1/2 < Re s <= 2 the real part of Z'/Z(s) is at least                  *)
(* -C log(|t| + 2); and |Z(sigma + i t)| (|t| + 2)^(C sigma) does not        *)
(* decrease as sigma goes from 1/2 to 2, for every real t.                   *)
(*                                                                           *)
(* The route.                                                                *)
(* - The real part of Z'/Z (LH_XI_LD_LOWER). Let 1/2 < sigma <= 2 and        *)
(*   s = sigma + i t. By VK_XI_LOCAL there is a list rho_1, ..., rho_n of    *)
(*   the zeros of Z within 7/4 of the point 2 + i t such that, for every s   *)
(*   within 33/20 of that point that is no zero of Z,                        *)
(*       |Z'/Z(s) - sum of the 1/(s - rho_i)| <= C log(|t| + 2).             *)
(*   Our s is within 3/2 of 2 + i t, and it is no zero of Z by the Riemann   *)
(*   hypothesis in the form VK_XI_ZERO_HALF: a zero of Z with a positive     *)
(*   real part has the real part 1/2. Each rho_i has a real part of at       *)
(*   least 1/4, hence 1/2, and so                                            *)
(*       Re(1/(s - rho_i)) = (sigma - 1/2) / |s - rho_i|^2 >= 0.             *)
(*   The sum over the zeros is dropped: Re(Z'/Z(s)) >= -C log(|t| + 2).      *)
(* - A logarithm of Z. The half-plane Re s > 1/2 is convex and Z has no      *)
(*   zero in it, so Z = exp(h) there with a holomorphic function h           *)
(*   (LH_XI_LOG, by CONTRACTIBLE_IMP_HOLOMORPHIC_LOG), and h' = Z'/Z         *)
(*   (LH_XI_LOG_DERIV, by the chain rule). No branch is chosen and no cut    *)
(*   is made: only differences of h along a horizontal segment are used.     *)
(* - Monotonicity (LH_XI_MONOTONE_OPEN). Let 1/2 < a <= b <= 2. The mean     *)
(*   value theorem for the real part of h on the segment from a + i t to     *)
(*   b + i t (COMPLEX_MVT_LINE) gives a point u of the segment with          *)
(*       Re h(b + i t) - Re h(a + i t) = Re(Z'/Z(u)) (b - a)                 *)
(*                                     >= -C log(|t| + 2) (b - a).           *)
(*   As |Z| = exp(Re h), this is                                             *)
(*       |Z(a + i t)| <= |Z(b + i t)| (|t| + 2)^(C (b - a)).                 *)
(* - From the critical line on (LH_XI_MONOTONE). Z is continuous at          *)
(*   1/2 + i t, so the inequality holds for a = 1/2 as well. Nothing has     *)
(*   to be said about t being the ordinate of a zero of Z: the left side     *)
(*   is then 0.                                                              *)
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
(* The Riemann hypothesis is used for the estimate in the half-plane         *)
(* Re s >= 1/2 + d (in Extras/zeta_halfplane.ml), for the sign of the        *)
(* terms 1/(s - rho_i) and for the logarithm of Z: in this file always       *)
(* through VK_XI_ZERO_HALF.                                                  *)
(*                                                                           *)
(* Lemmas:                                                                   *)
(*   LH_XI_LD_LOWER        Re(Z'/Z(s)) >= -C log(|t| + 2), 1/2 < Re s <= 2   *)
(*   LH_XI_LOG             a holomorphic logarithm of Z in Re s > 1/2        *)
(*   LH_XI_LOG_DERIV       its derivative is Z'/Z                            *)
(*   LH_XI_MONOTONE_OPEN   the monotonicity of Z for 1/2 < a <= b <= 2       *)
(*   LH_XI_MONOTONE        the monotonicity of Z for 1/2 <= a <= b <= 2      *)
(*   LH_ZETA_MONOTONE      the same for zeta, for |t| >= 1                   *)
(*                                                                           *)
(* Needs: Extras/zeta_halfplane.ml (RH_ZETA_HALFPLANE_BOUND),                *)
(* Extras/von_koch_zeta.ml (VK_XI_LOCAL, VK_XI_ZERO_HALF), RH/rh_rational.ml *)
(* (rh_zeta_continuation) and RH/rh_primes_zeta.ml (rh_primes_zeta_xi_ld,    *)
(* RH_PRIMES_ZETA_XI_EQ, RH_PRIMES_ZETA_XI_HOLOMORPHIC,                      *)
(* RH_PRIMES_ZETA_XI_DERIVATIVE). Of HOL Light, Multivariate/cauchy.ml with  *)
(* the files below it: CONTRACTIBLE_IMP_HOLOMORPHIC_LOG (moretop.ml),        *)
(* CONVEX_IMP_CONTRACTIBLE (paths.ml), IN_SEGMENT_COMPONENT (topology.ml),   *)
(* COMPLEX_MVT_LINE, CONVEX_HALFSPACE_RE_GT and the chain rule               *)
(* COMPLEX_DIFF_CHAIN_AT (canal.ml), RE_COMPLEX_INV_GE_0                     *)
(* (complex_algebra.ml), and the real powers with RPOW_MONO_LE, RPOW_LE2     *)
(* and RPOW_MUL (transcendentals.ml). These files of HOL Light are all read  *)
(* by the load of RH/riemann_hypothesis.ml, which is needed first.           *)
(* Priority: complex.                                                        *)
(* ========================================================================= *)

type_invention_error := false;;
needs "RH/riemann_hypothesis.ml";;
type_invention_error := false;;
needs "Multivariate/cauchy.ml";;
needs "RH/rh_rational.ml";;
needs "RH/rh_primes_zeta.ml";;
needs "Extras/von_koch_zeta.ml";;
needs "Extras/zeta_halfplane.ml";;
prioritize_num();;
prioritize_complex();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* The real part of Z'/Z to the right of the critical line. In the local     *)
(* formula VK_XI_LOCAL about 2 + i Im s the point s is within 3/2 of the     *)
(* centre and is no zero of Z. Every zero rho of the list has a real part    *)
(* of at least 1/4, hence 1/2 by the Riemann hypothesis, so that             *)
(* Re(1/(s - rho)) has the sign of Re s - 1/2: the sum over the zeros has a  *)
(* real part >= 0 and is dropped.                                            *)
(* ------------------------------------------------------------------------- *)

let LH_XI_LD_LOWER = prove
 (`?C. !s. &1 / &2 < Re s /\ Re s <= &2
           ==> --(C * log(abs(Im s) + &2)) <= Re(rh_primes_zeta_xi_ld s)`,
  X_CHOOSE_TAC `C:real` VK_XI_LOCAL THEN EXISTS_TAC `C:real` THEN
  X_GEN_TAC `s:complex` THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `Im s`) THEN
  INTRO_TAC "@n rho. r1 r2 r3 r4 r5" THEN
  SUBGOAL_THEN `s - (Cx(&2) + ii * Cx(Im s)) = Cx(Re s - &2)` ASSUME_TAC THENL
   [REWRITE_TAC[COMPLEX_EQ; RE_SUB; IM_SUB; RE_ADD; IM_ADD; RE_CX; IM_CX;
                RE_MUL_II; IM_MUL_II] THEN
    REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `~(rh_zeta_continuation s = Cx(&0))` ASSUME_TAC THENL
   [ASM_SMT_TAC[VK_XI_ZERO_HALF]; ALL_TAC] THEN
  REMOVE_THEN "r4" (MP_TAC o SPEC `s:complex`) THEN
  ASM_REWRITE_TAC[COMPLEX_NORM_CX] THEN
  ANTS_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `&0 <= Re(vsum(1..n) (\i. inv(s - rho i)))` MP_TAC THENL
   [SIMP_TAC[RE_VSUM; FINITE_NUMSEG] THEN MATCH_MP_TAC SUM_POS_LE_NUMSEG THEN
    X_GEN_TAC `i:num` THEN
    DISCH_THEN(fun th ->
      USE_THEN "r1" (STRIP_ASSUME_TAC o C MATCH_MP th)) THEN
    REWRITE_TAC[RE_COMPLEX_INV_GE_0; RE_SUB] THEN
    MP_TAC(SPEC `(rho:num->complex) i` VK_XI_ZERO_HALF) THEN
    MP_TAC(SPEC `(rho:num->complex) i - (Cx(&2) + ii * Cx(Im s))`
      COMPLEX_NORM_GE_RE_IM) THEN
    ASM_REWRITE_TAC[RE_SUB; RE_ADD; RE_CX; RE_MUL_II; IM_CX] THEN
    ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(SPEC `rh_primes_zeta_xi_ld s - vsum(1..n) (\i. inv(s - rho i))`
    COMPLEX_NORM_GE_RE_IM) THEN
  REWRITE_TAC[RE_SUB] THEN REAL_ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* A logarithm of Z in the half-plane Re s > 1/2: the half-plane is convex,  *)
(* and Z has no zero in it by the Riemann hypothesis (VK_XI_ZERO_HALF).      *)
(* ------------------------------------------------------------------------- *)

let LH_XI_LOG = prove
 (`?h. h holomorphic_on {s | Re s > &1 / &2} /\
       !s. Re s > &1 / &2 ==> rh_zeta_continuation s = cexp(h s)`,
  MP_TAC(ISPEC `{s:complex | Re s > &1 / &2}`
    CONTRACTIBLE_IMP_HOLOMORPHIC_LOG) THEN
  SIMP_TAC[CONVEX_IMP_CONTRACTIBLE; CONVEX_HALFSPACE_RE_GT] THEN
  DISCH_THEN(MP_TAC o SPEC `rh_zeta_continuation`) THEN
  REWRITE_TAC[IN_ELIM_THM] THEN DISCH_THEN MATCH_MP_TAC THEN CONJ_TAC THENL
   [MESON_TAC[RH_PRIMES_ZETA_XI_HOLOMORPHIC; HOLOMORPHIC_ON_SUBSET;
              SUBSET_UNIV];
    SMT_TAC[VK_XI_ZERO_HALF]]);;

(* ------------------------------------------------------------------------- *)
(* The derivative of a logarithm h of Z is Z'/Z: Z = exp(h) in the open      *)
(* half-plane, so Z' = exp(h) h' there by the chain rule, and exp(h) is      *)
(* never 0.                                                                  *)
(* ------------------------------------------------------------------------- *)

let LH_XI_LOG_DERIV = prove
 (`!h. h holomorphic_on {s | Re s > &1 / &2} /\
       (!s. Re s > &1 / &2 ==> rh_zeta_continuation s = cexp(h s))
       ==> !s. Re s > &1 / &2
               ==> (h has_complex_derivative rh_primes_zeta_xi_ld s) (at s)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `(h has_complex_derivative complex_derivative h s) (at s)`
  ASSUME_TAC THENL
   [REWRITE_TAC[HAS_COMPLEX_DERIVATIVE_DIFFERENTIABLE] THEN
    MATCH_MP_TAC HOLOMORPHIC_ON_IMP_DIFFERENTIABLE_AT THEN
    EXISTS_TAC `{s:complex | Re s > &1 / &2}` THEN
    ASM_REWRITE_TAC[OPEN_HALFSPACE_RE_GT; IN_ELIM_THM];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(rh_zeta_continuation has_complex_derivative
     (cexp(h s) * complex_derivative h s)) (at s)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC HAS_COMPLEX_DERIVATIVE_TRANSFORM_WITHIN_OPEN THEN
    MAP_EVERY EXISTS_TAC
     [`\z:complex. cexp(h z)`; `{s:complex | Re s > &1 / &2}`] THEN
    ASM_SIMP_TAC[OPEN_HALFSPACE_RE_GT; IN_ELIM_THM] THEN
    MP_TAC(ISPECL [`h:complex->complex`; `cexp`; `complex_derivative h s`;
                   `cexp((h:complex->complex) s)`; `s:complex`]
      COMPLEX_DIFF_CHAIN_AT) THEN
    ASM_REWRITE_TAC[HAS_COMPLEX_DERIVATIVE_CEXP; o_DEF];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `complex_derivative rh_zeta_continuation s =
    cexp(h s) * complex_derivative h s`
  ASSUME_TAC THENL
   [MATCH_MP_TAC COMPLEX_DERIVATIVE_UNIQUE_AT THEN
    MAP_EVERY EXISTS_TAC [`rh_zeta_continuation`; `s:complex`] THEN
    ASM_REWRITE_TAC[RH_PRIMES_ZETA_XI_DERIVATIVE];
    ALL_TAC] THEN
  ASM_SIMP_TAC[rh_primes_zeta_xi_ld; CEXP_NZ; COMPLEX_FIELD
   `~(e = Cx(&0)) ==> (e * d) / e = d`]);;

(* ------------------------------------------------------------------------- *)
(* Monotonicity to the right of the critical line. Let C be the absolute     *)
(* value of a constant of LH_XI_LD_LOWER, h a logarithm of Z,                *)
(* 1/2 < a <= b <= 2 and l = log(|t| + 2). By the mean value theorem on the  *)
(* segment from a + i t to b + i t (COMPLEX_MVT_LINE) there is a point u of  *)
(* the segment with                                                          *)
(*   Re h(b + i t) - Re h(a + i t) = Re(h'(u) (b - a)) = Re(Z'/Z(u)) (b - a) *)
(* and this is at least -C l (b - a). As |Z| = exp(Re h),                    *)
(*   |Z(a + i t)| <= |Z(b + i t)| exp(C l (b - a)),                          *)
(* and exp(C l (b - a)) = (|t| + 2)^(C (b - a)).                             *)
(* ------------------------------------------------------------------------- *)

let LH_XI_MONOTONE_OPEN = prove
 (`?C. &0 <= C /\
       !a b t. &1 / &2 < a /\ a <= b /\ b <= &2
               ==> norm(rh_zeta_continuation(Cx a + ii * Cx t))
                   <= norm(rh_zeta_continuation(Cx b + ii * Cx t)) *
                      (abs t + &2) rpow (C * (b - a))`,
  X_CHOOSE_THEN `C:real` (LABEL_TAC "ld") LH_XI_LD_LOWER THEN
  EXISTS_TAC `abs C` THEN REWRITE_TAC[REAL_ABS_POS] THEN
  REPEAT STRIP_TAC THEN
  X_CHOOSE_THEN `h:complex->complex` STRIP_ASSUME_TAC LH_XI_LOG THEN
  MP_TAC(SPEC `h:complex->complex` LH_XI_LOG_DERIV) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(LABEL_TAC "hd") THEN
  ABBREV_TAC `s1 = Cx a + ii * Cx t` THEN
  ABBREV_TAC `s2 = Cx b + ii * Cx t` THEN
  ABBREV_TAC `l = log(abs t + &2)` THEN
  SUBGOAL_THEN `&0 <= l` ASSUME_TAC THENL
   [EXPAND_TAC "l" THEN MATCH_MP_TAC LOG_POS THEN REAL_ARITH_TAC;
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
  MP_TAC(ISPECL [`h:complex->complex`; `rh_primes_zeta_xi_ld`;
                 `s1:complex`; `s2:complex`] COMPLEX_MVT_LINE) THEN
  ANTS_TAC THENL
   [X_GEN_TAC `u:complex` THEN
    DISCH_THEN(fun th -> USE_THEN "seg" (MP_TAC o C MATCH_MP th)) THEN
    STRIP_TAC THEN REMOVE_THEN "hd" MATCH_MP_TAC THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `u:complex` (CONJUNCTS_THEN2
   (fun th -> USE_THEN "seg" (STRIP_ASSUME_TAC o C MATCH_MP th)) MP_TAC)) THEN
  REMOVE_THEN "ld" (MP_TAC o SPEC `u:complex`) THEN
  ASM_REWRITE_TAC[RE_MUL_CX] THEN
  SUBGOAL_THEN
   `rh_zeta_continuation s1 = cexp(h s1) /\
    rh_zeta_continuation s2 = cexp(h s2)`
   (CONJUNCTS_THEN SUBST1_TAC)
  THENL
   [CONJ_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  ASM_SIMP_TAC[rpow; REAL_ARITH `&0 < abs t + &2`; NORM_CEXP;
               GSYM REAL_EXP_ADD; REAL_EXP_MONO_LE] THEN
  MP_TAC(SPECL [`C:real`; `abs C`; `l:real`] REAL_LE_RMUL) THEN
  MP_TAC(SPECL [`Re(rh_primes_zeta_xi_ld u) + abs C * l`; `b - a:real`]
    REAL_LE_MUL) THEN
  ASM_REWRITE_TAC[REAL_ABS_LE] THEN ASM_REAL_ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* The same from the critical line on. For a = 1/2 < b every a' with         *)
(* 1/2 < a' <= b has |Z(a' + i t)| <= M, M the right side at a = 1/2, since  *)
(* (|t| + 2)^(C (b - a')) increases as a' decreases; Z is continuous at      *)
(* 1/2 + i t, so |Z(1/2 + i t)| <= M as well. If 1/2 + i t is a zero of Z,   *)
(* the left side is 0.                                                       *)
(* ------------------------------------------------------------------------- *)

let LH_XI_MONOTONE = prove
 (`?C. &0 <= C /\
       !a b t. &1 / &2 <= a /\ a <= b /\ b <= &2
               ==> norm(rh_zeta_continuation(Cx a + ii * Cx t))
                   <= norm(rh_zeta_continuation(Cx b + ii * Cx t)) *
                      (abs t + &2) rpow (C * (b - a))`,
  X_CHOOSE_THEN `C:real` STRIP_ASSUME_TAC LH_XI_MONOTONE_OPEN THEN
  EXISTS_TAC `C:real` THEN ASM_REWRITE_TAC[] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ASM_CASES_TAC `&1 / &2 < a` THENL
   [FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `a = &1 / &2` SUBST_ALL_TAC THENL
   [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  ASM_CASES_TAC `b = &1 / &2` THENL
   [ASM_REWRITE_TAC[REAL_SUB_REFL; REAL_MUL_RZERO; RPOW_0; REAL_MUL_RID;
                    REAL_LE_REFL];
    ALL_TAC] THEN
  ABBREV_TAC
   `M = norm(rh_zeta_continuation(Cx b + ii * Cx t)) *
        (abs t + &2) rpow (C * (b - &1 / &2))` THEN
  SUBGOAL_THEN
   `!a'. &1 / &2 < a' /\ a' <= b
         ==> norm(rh_zeta_continuation(Cx a' + ii * Cx t)) <= M`
  (LABEL_TAC "bd") THENL
   [REPEAT STRIP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPECL [`a':real`; `b:real`; `t:real`]) THEN
    ASM_REWRITE_TAC[] THEN EXPAND_TAC "M" THEN
    MATCH_MP_TAC(REAL_ARITH
     `x * e <= x * r ==> n <= x * e ==> n <= x * r`) THEN
    MATCH_MP_TAC REAL_LE_LMUL THEN REWRITE_TAC[NORM_POS_LE] THEN
    MATCH_MP_TAC RPOW_MONO_LE THEN
    CONJ_TAC THENL [REAL_ARITH_TAC; ALL_TAC] THEN
    MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  MATCH_MP_TAC(REAL_ARITH `~(M < n) ==> n <= M`) THEN
  DISCH_THEN(LABEL_TAC "lt") THEN
  MP_TAC(MATCH_MP HAS_COMPLEX_DERIVATIVE_IMP_CONTINUOUS_AT
   (SPEC `Cx(&1 / &2) + ii * Cx t` RH_PRIMES_ZETA_XI_DERIVATIVE)) THEN
  REWRITE_TAC[continuous_at] THEN
  DISCH_THEN(MP_TAC o SPEC
   `norm(rh_zeta_continuation(Cx(&1 / &2) + ii * Cx t)) - M`) THEN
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
(* K be a constant of LH_ZETA_MONOTONE, d = min(1/2, e / (2 K + 2)), so      *)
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
  ABBREV_TAC `q = e / (&2 * K + &2)` THEN
  SUBGOAL_THEN `&0 < q /\ q * (&2 * K + &2) = e` STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "q" THEN
    ASM_SIMP_TAC[REAL_LT_DIV; REAL_DIV_RMUL; REAL_ARITH
     `&0 <= K ==> &0 < &2 * K + &2 /\ ~(&2 * K + &2 = &0)`];
    ALL_TAC] THEN
  ABBREV_TAC `d = min (&1 / &2) q` THEN
  SUBGOAL_THEN `&0 < d /\ d <= &1 / &2 /\ K * d <= e / &2`
  STRIP_ASSUME_TAC THENL
   [MP_TAC(SPECL [`K:real`; `d:real`; `q:real`] REAL_LE_LMUL) THEN
    EXPAND_TAC "d" THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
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

prioritize_real();;
prioritize_num();;
