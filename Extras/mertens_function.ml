(* ========================================================================= *)
(* The Mertens function: by the Riemann hypothesis,                          *)
(* M(x) = O(x^(1/2 + e)) for every e > 0.                                    *)
(*                                                                           *)
(*   MERTENS_FUNCTION_BOUND                                                  *)
(*     |- !e. &0 < e                                                         *)
(*            ==> ?C. !x. &1 <= x                                            *)
(*                        ==> abs(sum {n | 1 <= n /\ &n <= x} mobius)        *)
(*                            <= C * x rpow (&1 / &2 + e)                    *)
(*                                                                           *)
(*   MERTENS_FUNCTION_BOUND_NUM                                              *)
(*     |- !e. &0 < e                                                         *)
(*            ==> ?C. !n. abs(sum(1..n) mobius)                              *)
(*                        <= C * &n rpow (&1 / &2 + e)                       *)
(*                                                                           *)
(* The sum is the Mertens function M(x), the sum of the Moebius function mu  *)
(* (mobius, Library/multiplicative.ml) over the n <= x. The second           *)
(* statement is the first at the natural numbers; from it                    *)
(* Extras/mobius_series.ml derives the convergence of the series of          *)
(* mu(n) / n^s for Re s > 1/2. J. E. Littlewood proved in 1912 that the      *)
(* Riemann hypothesis implies this estimate and is equivalent to it          *)
(* (Comptes Rendus de l'Academie des Sciences 154, 263-266); see             *)
(* E. C. Titchmarsh, The theory of the Riemann zeta-function, chapter XIV,   *)
(* section 14.25. Here the hypothesis is the theorem                         *)
(* RH_MAIN_RIEMANN_HYPOTHESIS of RH/riemann_hypothesis.ml, and the           *)
(* statements have no hypothesis.                                            *)
(*                                                                           *)
(* The proof is that of von Koch's theorem in Extras/von_koch_contour.ml     *)
(* with fewer parts: Perron's formula for the trapezoid weight on the line   *)
(* Re s = 2, and Cauchy's theorem on a rectangle to the left of it. The      *)
(* integrand has no pole now, so there are no residues, no sum over the      *)
(* zeros and no choice of a height; what is new is a bound for 1/zeta to     *)
(* the left of the line Re s = 1, ZH_XI_OVER_S_BOUND of                      *)
(* Extras/zeta_halfplane.ml. The four sides give an inequality with a free   *)
(* height Th:                                                                *)
(*                                                                           *)
(*   MF_CONTOUR                                                              *)
(*     |- !x d Th.                                                           *)
(*          &1 <= x /\ &0 < d /\ &6 <= Th                                    *)
(*          ==> abs(sum {n | 1 <= n /\ &n <= x} mobius)                      *)
(*              <= &1 + &128 * (x + &1) pow 3 / Th +                         *)
(*                 norm(path_integral                                        *)
(*                       (linepath(Cx(&2) - ii * Cx Th,                      *)
(*                                 Cx(&1 / &2 + d) - ii * Cx Th))            *)
(*                       (mf_integrand x)) +                                 *)
(*                 norm(path_integral                                        *)
(*                       (linepath(Cx(&1 / &2 + d) - ii * Cx Th,             *)
(*                                 Cx(&1 / &2 + d) + ii * Cx Th))            *)
(*                       (mf_integrand x)) +                                 *)
(*                 norm(path_integral                                        *)
(*                       (linepath(Cx(&1 / &2 + d) + ii * Cx Th,             *)
(*                                 Cx(&2) + ii * Cx Th))                     *)
(*                       (mf_integrand x))                                   *)
(*                                                                           *)
(* Notation. Z(s) = (s - 1) zeta(s) is the entire function                   *)
(* rh_zeta_continuation (RH/rh_rational.ml), and                             *)
(* D(s) = ((x + 1)^(s + 1) - x^(s + 1)) / (s (s + 1)) is vk_kernel x s, the  *)
(* kernel of the weight that is 1 up to x and falls linearly to 0 at x + 1   *)
(* (Extras/von_koch_contour.ml). In the bounds s = sigma + i t.              *)
(*                                                                           *)
(* The route.                                                                *)
(* - The integrand G(s) = (s - 1) / Z(s) * D(s), the constant                *)
(*   mf_integrand x s. Its first factor is 1 / zeta(s) for s other than 1    *)
(*   (MF_INV_ZETA_XI) and vanishes at 1. (It is written with Z because       *)
(*   inv(riemann_zeta s) is not continuous at 1: riemann_zeta(Cx(&1)) is     *)
(*   Euler's constant in HOL Light.) For sigma > 1 it is the Dirichlet       *)
(*   series of mu (MF_MOBIUS_DSERIES, MF_INTEGRAND_DSERIES, from             *)
(*   DIRICHLET_SERIES_MOBIUS of Multivariate/zeta.ml). By the Riemann        *)
(*   hypothesis Z has no zero in the half-plane sigma > 1/2                  *)
(*   (ZH_XI_NONZERO), so G is holomorphic there                              *)
(*   (MF_INTEGRAND_HOLOMORPHIC).                                             *)
(* - The trapezoid weight. Let P(y) be the sum of mu(n) (y - n) over the     *)
(*   n <= y. Then P(x + 1) - P(x) = M(x) + e with |e| <= 1 (MF_TRAPEZOID,    *)
(*   from VK_TRAPEZOID_SERIES of Extras/von_koch_contour.ml): the weight     *)
(*   differs from the sharp cutoff in one term of the sum, so that nothing   *)
(*   is lost in the exponent.                                                *)
(* - The right side. Perron's formula on the line sigma = 2 for the kernel   *)
(*   D and a general sequence, VK_RIGHT_EDGE_SERIES of                       *)
(*   Extras/von_koch_contour.ml, gives for Th >= 6 the integral of G from    *)
(*   2 - i Th to 2 + i Th as 2 pi i (M(x) + e), with an error of at most     *)
(*   128 (x + 1)^3 / Th (MF_RIGHT_EDGE): |mu(n)| <= 1, and the sum of        *)
(*   |mu(n)| / n^2 is at most 2 (SUM_INV_SQUARE_LE_2, Sieve/nt.ml).          *)
(* - Cauchy's theorem. The half-plane sigma > 1/2 is convex, so the          *)
(*   integral over the right side is the sum of the integrals over the       *)
(*   lower side, the left side sigma = 1/2 + d and the upper side            *)
(*   (MF_SHIFT, by RECTANGLE_SHIFT of Sieve/perron.ml), for every d > 0 and  *)
(*   every height. With |M(x) + e| <= |2 pi i (M(x) + e)| this is            *)
(*   MF_CONTOUR.                                                             *)
(* - The integrand in the half-plane. For 1/2 <= sigma <= c the kernel       *)
(*   satisfies |D(s)| (|t| + 2) <= 5 (x + 1)^c (MF_KERNEL_BOUND, from        *)
(*   VK_KERNEL_BOUND1 and |t| + 2 <= 5 |s|). ZH_XI_OVER_S_BOUND gives, for   *)
(*   e > 0 and d > 0, a constant C with |s / Z(s)| <= C (|t| + 2)^e for      *)
(*   sigma >= 1/2 + d and all t; as |s - 1| <= 3 |s|,                        *)
(*       |G(s)| <= 15 C (x + 1)^c (|t| + 2)^(e - 1)                          *)
(*   for 1/2 + d <= sigma <= c (MF_INTEGRAND_BOUND).                         *)
(* - The upper and the lower side have a length of at most 2, and c = 2      *)
(*   there: each of the two integrals is at most                             *)
(*   30 C (x + 1)^2 (Th + 2)^(e - 1) (MF_HORIZONTAL_EDGE, by                 *)
(*   SIDE_INTEGRAL_BOUND of Sieve/perron.ml).                                *)
(* - The left side is cut at the point 1/2 + d. On the segment from there    *)
(*   to the point 1/2 + d + i Th the integrand times the length is at most   *)
(*   15 C (x + 1)^(1/2 + d) Th (Th u + 2)^(e - 1) at the point of            *)
(*   parameter u, and this has the primitive                                 *)
(*   (15 C / e) (x + 1)^(1/2 + d) (Th u + 2)^e (MF_LEFT_HALF, by             *)
(*   VK_LINE_INTEGRAL_BOUND of Extras/von_koch_contour.ml); the same holds   *)
(*   below. So the integral over the left side is at most                    *)
(*   (30 C / e) (x + 1)^(1/2 + d) (Th + 2)^e (MF_LEFT_EDGE). This side       *)
(*   passes the height of the point 1 and all small t, which is why          *)
(*   ZH_XI_OVER_S_BOUND is needed for all t.                                 *)
(* - The theorem. Given e > 0 let d = min(e/2, 1), take the bounds for the   *)
(*   sides with e/8 in the place of e, and let Th = (x + 1)^4 - 2, so that   *)
(*   Th + 2 is a power of x + 1; then Th >= 6 and (x + 1)^3 <= Th for        *)
(*   x >= 1. The terms of MF_CONTOUR after the first are at most 128,        *)
(*   C (x + 1)^(e/2 - 2) for the upper and for the lower side, and           *)
(*   C' (x + 1)^(1/2 + d + e/2). So                                          *)
(*   |M(x)| <= (129 + 2 C + C') (x + 1)^(1/2 + e), and x + 1 <= 2 x.         *)
(* The Riemann hypothesis is used through ZH_XI_NONZERO (the integrand has   *)
(* no pole in the half-plane sigma > 1/2) and ZH_XI_OVER_S_BOUND.            *)
(*                                                                           *)
(* Lemma:                                                                    *)
(*   MF_INTEGRAND_CONTINUOUS         G is continuous on the segments in the  *)
(*                                   half-plane sigma > 1/2                  *)
(*                                                                           *)
(* Needs: Extras/von_koch_contour.ml (vk_kernel, VK_KERNEL_BOUND1,           *)
(* VK_KERNEL_HOLOMORPHIC, VK_TRAPEZOID_SERIES, VK_RIGHT_EDGE_SERIES,         *)
(* VK_LINE_INTEGRAL_BOUND) and Extras/zeta_halfplane.ml (ZH_XI_NONZERO,      *)
(* ZH_XI_OVER_S_BOUND). Of HOL Light: Sieve/perron.ml (RECTANGLE_SHIFT,      *)
(* SIDE_INTEGRAL_BOUND, SEGMENT_COMPONENTS, SEGMENT_VERTICAL_LINE),          *)
(* Sieve/dseries.ml (dseries), Sieve/nt.ml (SUM_INV_SQUARE_LE_2),            *)
(* Multivariate/zeta.ml (DIRICHLET_SERIES_MOBIUS),                           *)
(* Library/multiplicative.ml (mobius, REAL_ABS_MOBIUS),                      *)
(* Multivariate/cauchy.ml (path integrals) and                               *)
(* Multivariate/realanalysis.ml (REAL_DIFF_TAC) with the files below them    *)
(* (rpow and its laws are in Multivariate/transcendentals.ml); and           *)
(* RH/rh_primes_zeta.ml (RH_PRIMES_ZETA_XI_EQ,                               *)
(* RH_PRIMES_ZETA_XI_HOLOMORPHIC). The Riemann hypothesis,                   *)
(* RH_MAIN_RIEMANN_HYPOTHESIS of RH/riemann_hypothesis.ml (the file that is  *)
(* needed first), is used through Extras/zeta_halfplane.ml.                  *)
(* Priority: complex. In the statements the height of the rectangle is       *)
(* written Th.                                                               *)
(* ========================================================================= *)

type_invention_error := false;;
needs "RH/riemann_hypothesis.ml";;
type_invention_error := false;;
needs "Library/multiplicative.ml";;
needs "Multivariate/cauchy.ml";;
needs "Multivariate/realanalysis.ml";;
needs "Multivariate/zeta.ml";;
needs "Sieve/nt.ml";;
needs "Sieve/dseries.ml";;
needs "Sieve/perron.ml";;
needs "RH/rh_primes_zeta.ml";;
type_invention_error := false;;
needs "Extras/von_koch_contour.ml";;
type_invention_error := false;;
needs "Extras/zeta_halfplane.ml";;
prioritize_num();;
prioritize_complex();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* The integrand, mf_integrand x s = (s - 1) / Z(s) * vk_kernel x s.         *)
(* MF_INV_ZETA_XI: its first factor is 1 / zeta(s) for s other than 1, as    *)
(* Z(s) = (s - 1) zeta(s) there (RH_PRIMES_ZETA_XI_EQ).                      *)
(* MF_MOBIUS_DSERIES: for Re s > 1 the series of mu(n) / n^s converges to    *)
(* 1 / zeta(s) (DIRICHLET_SERIES_MOBIUS), so that is the Dirichlet series    *)
(* of mu there.                                                              *)
(* MF_INTEGRAND_DSERIES: the two together, as s is not 1 for Re s > 1.       *)
(* ------------------------------------------------------------------------- *)

let mf_integrand = new_definition
 `mf_integrand x s =
        (s - Cx(&1)) / rh_zeta_continuation s * vk_kernel x s`;;

let MF_INV_ZETA_XI = prove
 (`!s. ~(s = Cx(&1))
       ==> inv(riemann_zeta s) = (s - Cx(&1)) / rh_zeta_continuation s`,
  SIMP_TAC[RH_PRIMES_ZETA_XI_EQ; complex_div; COMPLEX_INV_MUL;
           COMPLEX_MUL_ASSOC; COMPLEX_MUL_RINV; COMPLEX_SUB_0;
           COMPLEX_MUL_LID]);;

let MF_MOBIUS_DSERIES = prove
 (`!s. &1 < Re s ==> dseries (\n. Cx(mobius n)) s = inv(riemann_zeta s)`,
  REWRITE_TAC[dseries] THEN REPEAT STRIP_TAC THEN
  MATCH_MP_TAC INFSUM_UNIQUE THEN ASM_SIMP_TAC[DIRICHLET_SERIES_MOBIUS]);;

let MF_INTEGRAND_DSERIES = prove
 (`!s. &1 < Re s
       ==> (s - Cx(&1)) / rh_zeta_continuation s =
           dseries (\n. Cx(mobius n)) s`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `~(s = Cx(&1))` ASSUME_TAC THENL
   [ASM_MESON_TAC[RE_CX; REAL_LT_REFL];
    ASM_SIMP_TAC[MF_MOBIUS_DSERIES; MF_INV_ZETA_XI]]);;

(* ------------------------------------------------------------------------- *)
(* The trapezoid weight for mu: VK_TRAPEZOID_SERIES of                       *)
(* Extras/von_koch_contour.ml for the sequence mu. With m the integer part   *)
(* of x, the term of n = m + 1 is e = mu(m + 1) (x - m), where               *)
(* 0 <= x - m < 1 and |mu(m + 1)| <= 1.                                      *)
(* ------------------------------------------------------------------------- *)

let MF_TRAPEZOID = prove
 (`!x. &1 <= x
       ==> ?e. abs e <= &1 /\
               vsum {n | 1 <= n /\ &n <= x + &1}
                    (\n. Cx(mobius n) * Cx((x + &1) - &n)) -
               vsum {n | 1 <= n /\ &n <= x}
                    (\n. Cx(mobius n) * Cx(x - &n)) =
               Cx(sum {n | 1 <= n /\ &n <= x} mobius + e)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`\n:num. Cx(mobius n)`; `x:real`] VK_TRAPEZOID_SERIES) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `m:num` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `mobius(m + 1) * (x - &m)` THEN
  ASM_REWRITE_TAC[VSUM_CX; CX_ADD; CX_MUL; REAL_ABS_MUL] THEN
  GEN_REWRITE_TAC RAND_CONV [GSYM REAL_MUL_LID] THEN
  MATCH_MP_TAC REAL_LE_MUL2 THEN
  REWRITE_TAC[REAL_ABS_POS; REAL_ABS_MOBIUS] THEN ASM_REAL_ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* The right side of the rectangle: VK_RIGHT_EDGE_SERIES for the sequence    *)
(* mu. Its terms are bounded by 1 = 1 (1 + log n)^0, and the sum of          *)
(* |mu(n)| n^(-2) is at most the sum of 1 / n^2, which is at most 2          *)
(* (SUM_INV_SQUARE_LE_2): the error is 64 * 2 (x + 1)^3 / Th. On the line    *)
(* Re s = 2 the Dirichlet series of mu is (s - 1) / Z(s)                     *)
(* (MF_INTEGRAND_DSERIES), and the difference of the two weighted sums is    *)
(* M(x) + e (MF_TRAPEZOID).                                                  *)
(* ------------------------------------------------------------------------- *)

let MF_RIGHT_EDGE = prove
 (`!x Th. &1 <= x /\ &6 <= Th
          ==> ?e. abs e <= &1 /\
                  norm(path_integral
                         (linepath(Cx(&2) - ii * Cx Th,Cx(&2) + ii * Cx Th))
                         (mf_integrand x) -
                       Cx(&2) * Cx pi * ii *
                       Cx(sum {n | 1 <= n /\ &n <= x} mobius + e))
                  <= &128 * (x + &1) pow 3 / Th`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPEC `x:real` MF_TRAPEZOID) THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `e:real` THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[] THEN FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN
  MP_TAC(ISPECL [`\n:num. Cx(mobius n)`; `&1`; `0`; `&2`]
        VK_RIGHT_EDGE_SERIES) THEN
  REWRITE_TAC[real_pow; REAL_MUL_RID; COMPLEX_NORM_CX; REAL_ABS_MOBIUS] THEN
  ANTS_TAC THENL
   [X_GEN_TAC `N:num` THEN
    TRANS_TAC REAL_LE_TRANS `sum(1..N) (\k. inv(&k pow 2))` THEN
    REWRITE_TAC[SUM_INV_SQUARE_LE_2] THEN MATCH_MP_TAC SUM_LE_NUMSEG THEN
    REWRITE_TAC[RPOW_NEG; RPOW_POW] THEN
    SMT_TAC[REAL_ABS_MOBIUS; REAL_LE_INV_EQ; REAL_LE_POW_2; REAL_LE_RMUL;
            REAL_MUL_LID];
    ALL_TAC] THEN
  DISCH_THEN(MP_TAC o SPECL [`x:real`; `Th:real`]) THEN
  ASM_REWRITE_TAC[CX_NEG; COMPLEX_MUL_RNEG; GSYM complex_sub] THEN
  MATCH_MP_TAC EQ_IMP THEN BINOP_TAC THENL [ALL_TAC; REAL_ARITH_TAC] THEN
  AP_TERM_TAC THEN AP_THM_TAC THEN AP_TERM_TAC THEN
  MATCH_MP_TAC PATH_INTEGRAL_EQ THEN REWRITE_TAC[PATH_IMAGE_LINEPATH] THEN
  X_GEN_TAC `s:complex` THEN
  DISCH_THEN(ASSUME_TAC o MATCH_MP SEGMENT_VERTICAL_LINE) THEN
  ASM_SIMP_TAC[mf_integrand; MF_INTEGRAND_DSERIES; REAL_ARITH `&1 < &2`]);;

(* ------------------------------------------------------------------------- *)
(* Cauchy's theorem. The integrand is holomorphic in the half-plane          *)
(* Re s > 1/2: Z is entire and has no zero there (ZH_XI_NONZERO, the         *)
(* Riemann hypothesis), and the kernel is holomorphic in Re s > 0            *)
(* (MF_INTEGRAND_HOLOMORPHIC). The half-plane is convex, so the integrand    *)
(* is continuous on every segment with its ends in it                        *)
(* (MF_INTEGRAND_CONTINUOUS), and the integral over the right side of the    *)
(* rectangle with the corners 1/2 + d - i Th, 2 - i Th, 2 + i Th,            *)
(* 1/2 + d + i Th is the sum of the integrals over the lower side, the left  *)
(* side and the upper side (MF_SHIFT, by RECTANGLE_SHIFT of                  *)
(* Sieve/perron.ml). There is no pole: every d > 0 and every Th will do.     *)
(* ------------------------------------------------------------------------- *)

let MF_INTEGRAND_HOLOMORPHIC = prove
 (`!x. &0 < x ==> mf_integrand x holomorphic_on {s | Re s > &1 / &2}`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `mf_integrand x =
    \s. (s - Cx(&1)) / rh_zeta_continuation s * vk_kernel x s`
  SUBST1_TAC THENL [REWRITE_TAC[FUN_EQ_THM; mf_integrand]; ALL_TAC] THEN
  MATCH_MP_TAC HOLOMORPHIC_ON_MUL THEN CONJ_TAC THENL
   [MATCH_MP_TAC HOLOMORPHIC_ON_DIV THEN
    SIMP_TAC[HOLOMORPHIC_ON_SUB; HOLOMORPHIC_ON_ID; HOLOMORPHIC_ON_CONST;
             ETA_AX; IN_ELIM_THM; real_gt; ZH_XI_NONZERO] THEN
    MATCH_MP_TAC HOLOMORPHIC_ON_SUBSET THEN EXISTS_TAC `(:complex)` THEN
    REWRITE_TAC[RH_PRIMES_ZETA_XI_HOLOMORPHIC; SUBSET_UNIV];
    REWRITE_TAC[ETA_AX] THEN MATCH_MP_TAC HOLOMORPHIC_ON_SUBSET THEN
    EXISTS_TAC `{s | Re s > &0}` THEN ASM_SIMP_TAC[VK_KERNEL_HOLOMORPHIC] THEN
    REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN REAL_ARITH_TAC]);;

let MF_INTEGRAND_CONTINUOUS = prove
 (`!x p q. &0 < x /\ &1 / &2 < Re p /\ &1 / &2 < Re q
           ==> mf_integrand x continuous_on segment[p,q]`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC CONTINUOUS_ON_SUBSET THEN
  EXISTS_TAC `{s | Re s > &1 / &2}` THEN
  ASM_SIMP_TAC[MF_INTEGRAND_HOLOMORPHIC; HOLOMORPHIC_ON_IMP_CONTINUOUS_ON;
               CONVEX_CONTAINS_SEGMENT_IMP; CONVEX_HALFSPACE_RE_GT;
               IN_ELIM_THM; real_gt]);;

let MF_SHIFT = prove
 (`!x d Th.
        &0 < x /\ &0 < d
        ==> path_integral
             (linepath(Cx(&2) - ii * Cx Th,Cx(&2) + ii * Cx Th))
             (mf_integrand x) =
            path_integral
             (linepath(Cx(&2) - ii * Cx Th,Cx(&1 / &2 + d) - ii * Cx Th))
             (mf_integrand x) +
            path_integral
             (linepath(Cx(&1 / &2 + d) - ii * Cx Th,
                       Cx(&1 / &2 + d) + ii * Cx Th))
             (mf_integrand x) +
            path_integral
             (linepath(Cx(&1 / &2 + d) + ii * Cx Th,Cx(&2) + ii * Cx Th))
             (mf_integrand x)`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC RECTANGLE_SHIFT THEN
  EXISTS_TAC `{s | Re s > &1 / &2}` THEN
  ASM_SIMP_TAC[MF_INTEGRAND_HOLOMORPHIC; CONVEX_HALFSPACE_RE_GT;
               CONVEX_CONTAINS_SEGMENT_IMP] THEN
  REWRITE_TAC[IN_ELIM_THM; RE_ADD; RE_SUB; RE_CX; RE_MUL_II; IM_CX] THEN
  ASM_REAL_ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* The four sides together. Let M = M(x) and e as in MF_RIGHT_EDGE. Then     *)
(* 2 pi i (M + e) is the integral over the right side up to an error of      *)
(* 128 (x + 1)^3 / Th, that integral is the sum of the three others          *)
(* (MF_SHIFT), |M + e| <= 2 pi |M + e| and |e| <= 1.                         *)
(* ------------------------------------------------------------------------- *)

let MF_CONTOUR = prove
 (`!x d Th.
        &1 <= x /\ &0 < d /\ &6 <= Th
        ==> abs(sum {n | 1 <= n /\ &n <= x} mobius)
            <= &1 + &128 * (x + &1) pow 3 / Th +
               norm(path_integral
                     (linepath(Cx(&2) - ii * Cx Th,
                               Cx(&1 / &2 + d) - ii * Cx Th))
                     (mf_integrand x)) +
               norm(path_integral
                     (linepath(Cx(&1 / &2 + d) - ii * Cx Th,
                               Cx(&1 / &2 + d) + ii * Cx Th))
                     (mf_integrand x)) +
               norm(path_integral
                     (linepath(Cx(&1 / &2 + d) + ii * Cx Th,
                               Cx(&2) + ii * Cx Th))
                     (mf_integrand x))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`x:real`; `Th:real`] MF_RIGHT_EDGE) THEN ASM_REWRITE_TAC[] THEN
  ABBREV_TAC `M = sum {n | 1 <= n /\ &n <= x} mobius` THEN
  DISCH_THEN(X_CHOOSE_THEN `e:real` STRIP_ASSUME_TAC) THEN
  MP_TAC(SPECL [`x:real`; `d:real`; `Th:real`] MF_SHIFT) THEN
  ANTS_TAC THENL [ASM_REAL_ARITH_TAC; DISCH_THEN SUBST_ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o MATCH_MP (NORM_ARITH
   `norm((b + l + t) - k:complex) <= r
    ==> norm k <= r + norm b + norm l + norm t`)) THEN
  REWRITE_TAC[COMPLEX_NORM_MUL; COMPLEX_NORM_CX; COMPLEX_NORM_II;
              REAL_ABS_PI; REAL_ABS_NUM; REAL_MUL_LID] THEN
  MP_TAC(SPECL [`&2 * pi - &1`; `abs(M + e)`] REAL_LE_MUL) THEN
  MP_TAC PI_APPROX_32 THEN ASM_REAL_ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* The integrand in a half-plane Re s >= 1/2 + d, with t = Im s.             *)
(* MF_KERNEL_BOUND: for 1/2 <= Re s <= c, |D(s)| <= (x + 1)^(Re s) / |s|     *)
(* (VK_KERNEL_BOUND1), (x + 1)^(Re s) <= (x + 1)^c, and |t| + 2 <= 5 |s|,    *)
(* as |s| >= 1/2 and |s| >= |t|.                                             *)
(* MF_INTEGRAND_BOUND: with the constant C of ZH_XI_OVER_S_BOUND for e and   *)
(* d, |(s - 1) / Z(s)| <= 3 |s / Z(s)| <= 3 C (|t| + 2)^e, as                *)
(* |s - 1| <= |s| + 1 <= 3 |s|; times the bound for the kernel,              *)
(*     |G(s)| <= 15 C (x + 1)^c (|t| + 2)^e / (|t| + 2).                     *)
(* That C is not said to be positive there, so its absolute value is taken.  *)
(* ------------------------------------------------------------------------- *)

let MF_KERNEL_BOUND = prove
 (`!x s c. &1 <= x /\ &1 / &2 <= Re s /\ Re s <= c
           ==> norm(vk_kernel x s) * (abs(Im s) + &2)
               <= &5 * (x + &1) rpow c`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPEC `s:complex` COMPLEX_NORM_GE_RE_IM) THEN STRIP_TAC THEN
  SUBGOAL_THEN `&0 < norm(s:complex)` ASSUME_TAC THENL
   [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  MATCH_MP_TAC REAL_LE_TRANS THEN
  EXISTS_TAC `(x + &1) rpow Re s / norm s * &5 * norm s` THEN CONJ_TAC THENL
   [MATCH_MP_TAC REAL_LE_MUL2 THEN REWRITE_TAC[NORM_POS_LE] THEN
    ASM_SIMP_TAC[rpow; REAL_ARITH `&1 <= x ==> &0 < x + &1`] THEN
    REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC VK_KERNEL_BOUND1 THEN
      ASM_REWRITE_TAC[GSYM COMPLEX_NORM_NZ] THEN ASM_REAL_ARITH_TAC;
      REAL_ARITH_TAC;
      ASM_REAL_ARITH_TAC];
    ASM_SIMP_TAC[REAL_FIELD `&0 < n ==> a / n * &5 * n = &5 * a`] THEN
    MATCH_MP_TAC REAL_LE_LMUL THEN
    CONJ_TAC THENL [REAL_ARITH_TAC; ALL_TAC] THEN
    MATCH_MP_TAC RPOW_MONO_LE THEN ASM_REAL_ARITH_TAC]);;

let MF_INTEGRAND_BOUND = prove
 (`!e d. &0 < e /\ &0 < d
         ==> ?C. &0 <= C /\
                 !x s c. &1 <= x /\ &1 / &2 + d <= Re s /\ Re s <= c
                         ==> norm(mf_integrand x s)
                             <= C * (x + &1) rpow c *
                                (abs(Im s) + &2) rpow (e - &1)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(X_CHOOSE_TAC `C:real` o MATCH_MP ZH_XI_OVER_S_BOUND) THEN
  EXISTS_TAC `&15 * abs C` THEN CONJ_TAC THENL [REAL_ARITH_TAC; ALL_TAC] THEN
  REPEAT STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `s:complex`) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o CONJUNCT2) THEN
  MP_TAC(SPECL [`x:real`; `s:complex`; `c:real`] MF_KERNEL_BOUND) THEN
  ANTS_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  MP_TAC(SPEC `s:complex` COMPLEX_NORM_GE_RE_IM) THEN
  MP_TAC(SPEC `s:complex` (NORM_ARITH
   `!s. norm(s - Cx(&1)) <= norm s + norm(Cx(&1))`)) THEN
  REWRITE_TAC[mf_integrand; COMPLEX_NORM_MUL; COMPLEX_NORM_DIV;
              COMPLEX_NORM_CX; REAL_ABS_NUM] THEN
  ABBREV_TAC `y = abs(Im s) + &2` THEN
  SUBGOAL_THEN `&0 < y` ASSUME_TAC THENL
   [EXPAND_TAC "y" THEN REAL_ARITH_TAC; ALL_TAC] THEN
  ASM_SIMP_TAC[RPOW_SUB; RPOW_POW; REAL_POW_1] THEN REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `norm(s - Cx(&1)) / norm(rh_zeta_continuation s)
    <= &3 * norm s / norm(rh_zeta_continuation s) /\
    C * y rpow e <= abs C * y rpow e`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [REWRITE_TAC[real_div; REAL_MUL_ASSOC] THEN
      MATCH_MP_TAC REAL_LE_RMUL THEN
      REWRITE_TAC[REAL_LE_INV_EQ; NORM_POS_LE] THEN ASM_REAL_ARITH_TAC;
      MATCH_MP_TAC REAL_LE_RMUL THEN
      ASM_SIMP_TAC[RPOW_POS_LE; REAL_LT_IMP_LE] THEN REAL_ARITH_TAC];
    ALL_TAC] THEN
  MATCH_MP_TAC REAL_LE_TRANS THEN
  EXISTS_TAC `(&3 * abs C * y rpow e) * (&5 * (x + &1) rpow c) / y` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC REAL_LE_MUL2 THEN
    ASM_SIMP_TAC[REAL_LE_RDIV_EQ; NORM_POS_LE; REAL_LE_DIV] THEN
    ASM_REAL_ARITH_TAC;
    REWRITE_TAC[real_div] THEN REAL_ARITH_TAC]);;

(* ------------------------------------------------------------------------- *)
(* The upper and the lower side: a horizontal segment from p to q in the     *)
(* strip 1/2 + d <= Re s <= 2. On it Im s = Im p, so the integrand is at     *)
(* most C (x + 1)^2 (|Im p| + 2)^(e - 1) by MF_INTEGRAND_BOUND with c = 2,   *)
(* and the length is at most 2 (SIDE_INTEGRAL_BOUND of Sieve/perron.ml).     *)
(* ------------------------------------------------------------------------- *)

let MF_HORIZONTAL_EDGE = prove
 (`!e d. &0 < e /\ &0 < d
         ==> ?C. &0 <= C /\
                 !x p q.
                   &1 <= x /\ Im q = Im p /\
                   &1 / &2 + d <= Re p /\ Re p <= &2 /\
                   &1 / &2 + d <= Re q /\ Re q <= &2
                   ==> norm(path_integral (linepath(p,q)) (mf_integrand x))
                       <= C * (x + &1) pow 2 *
                          (abs(Im p) + &2) rpow (e - &1)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(X_CHOOSE_THEN `C:real` STRIP_ASSUME_TAC o
    MATCH_MP MF_INTEGRAND_BOUND) THEN
  EXISTS_TAC `&2 * C` THEN
  CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN REPEAT STRIP_TAC THEN
  MATCH_MP_TAC SIDE_INTEGRAL_BOUND THEN
  EXISTS_TAC `C * (x + &1) pow 2 * (abs(Im p) + &2) rpow (e - &1)` THEN
  SUBGOAL_THEN
   `&0 <= C * (x + &1) pow 2 * (abs(Im p) + &2) rpow (e - &1)`
  ASSUME_TAC THENL
   [REPEAT(MATCH_MP_TAC REAL_LE_MUL THEN CONJ_TAC) THEN
    ASM_REWRITE_TAC[REAL_LE_POW_2] THEN MATCH_MP_TAC RPOW_POS_LE THEN
    REAL_ARITH_TAC;
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC PATH_INTEGRABLE_CONTINUOUS_LINEPATH THEN
    MATCH_MP_TAC MF_INTEGRAND_CONTINUOUS THEN ASM_REAL_ARITH_TAC;
    X_GEN_TAC `u:complex` THEN
    DISCH_THEN(MP_TAC o MATCH_MP SEGMENT_COMPONENTS) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `abs(Im u) = abs(Im p) /\ &1 / &2 + d <= Re u /\ Re u <= &2`
    STRIP_ASSUME_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    FIRST_X_ASSUM(MP_TAC o SPECL [`x:real`; `u:complex`; `&2`]) THEN
    ASM_REWRITE_TAC[RPOW_POW];
    MATCH_MP_TAC REAL_LE_TRANS THEN
    EXISTS_TAC
     `(C * (x + &1) pow 2 * (abs(Im p) + &2) rpow (e - &1)) * &2` THEN
    CONJ_TAC THENL [ALL_TAC; REAL_ARITH_TAC] THEN
    MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REWRITE_TAC[] THEN
    MP_TAC(SPEC `q - p:complex` COMPLEX_NORM_LE_RE_IM) THEN
    ASM_REWRITE_TAC[RE_SUB; IM_SUB] THEN ASM_REAL_ARITH_TAC]);;

(* ------------------------------------------------------------------------- *)
(* The left side, on the line Re s = 1/2 + d.                                *)
(* MF_LEFT_HALF: the integral from the point 1/2 + d to a point q of the     *)
(* line. Let Th = |Im q| and E = (x + 1)^(1/2 + d). The point of parameter   *)
(* u has the imaginary part u Im q, so the integrand times the length Th     *)
(* is at most C E Th (Th u + 2)^(e - 1) there (MF_INTEGRAND_BOUND with       *)
(* c = 1/2 + d), and this has the primitive (C / e) E (Th u + 2)^e           *)
(* (VK_LINE_INTEGRAL_BOUND of Extras/von_koch_contour.ml).                   *)
(* MF_LEFT_EDGE: the side is cut at the point 1/2 + d.                       *)
(* ------------------------------------------------------------------------- *)

let MF_LEFT_HALF = prove
 (`!e d. &0 < e /\ &0 < d
         ==> ?C. &0 <= C /\
                 !x q. &1 <= x /\ Re q = &1 / &2 + d
                       ==> norm(path_integral
                                 (linepath(Cx(&1 / &2 + d),q))
                                 (mf_integrand x))
                           <= C * (x + &1) rpow (&1 / &2 + d) *
                              (abs(Im q) + &2) rpow e`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`e:real`; `d:real`] MF_INTEGRAND_BOUND) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `C:real` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `(C:real) / e` THEN ASM_SIMP_TAC[REAL_LE_DIV; REAL_LT_IMP_LE] THEN
  REPEAT STRIP_TAC THEN
  ABBREV_TAC `E = (x + &1) rpow (&1 / &2 + d)` THEN
  ABBREV_TAC `Th = abs(Im q)` THEN
  SUBGOAL_THEN `&0 <= E /\ &0 <= Th` STRIP_ASSUME_TAC THENL
   [MAP_EVERY EXPAND_TAC ["E"; "Th"] THEN REWRITE_TAC[REAL_ABS_POS] THEN
    MATCH_MP_TAC RPOW_POS_LE THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`mf_integrand x`; `Cx(&1 / &2 + d)`; `q:complex`;
    `\u. C * E * Th * (Th * u + &2) rpow (e - &1)`;
    `\u. C / e * E * (Th * u + &2) rpow e`] VK_LINE_INTEGRAL_BOUND) THEN
  REWRITE_TAC[] THEN ANTS_TAC THENL
   [CONJ_TAC THENL
     [MATCH_MP_TAC PATH_INTEGRABLE_CONTINUOUS_LINEPATH THEN
      MATCH_MP_TAC MF_INTEGRAND_CONTINUOUS THEN
      ASM_REWRITE_TAC[RE_CX] THEN ASM_REAL_ARITH_TAC;
      ALL_TAC] THEN
    X_GEN_TAC `u:real` THEN STRIP_TAC THEN
    SUBGOAL_THEN `&0 <= Th * u` ASSUME_TAC THENL
     [MATCH_MP_TAC REAL_LE_MUL THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    CONJ_TAC THENL
     [FIRST_X_ASSUM(MP_TAC o SPECL
       [`x:real`; `linepath(Cx(&1 / &2 + d),q) (lift u)`; `&1 / &2 + d`]) THEN
      SUBGOAL_THEN
       `Re(linepath(Cx(&1 / &2 + d),q) (lift u)) = &1 / &2 + d /\
        abs(Im(linepath(Cx(&1 / &2 + d),q) (lift u))) = Th * u /\
        norm(q - Cx(&1 / &2 + d)) = Th`
       (REPEAT_TCL CONJUNCTS_THEN SUBST1_TAC)
      THENL
       [MP_TAC(SPEC `q - Cx(&1 / &2 + d)` COMPLEX_NORM_LE_RE_IM) THEN
        MP_TAC(SPEC `q - Cx(&1 / &2 + d)` COMPLEX_NORM_GE_RE_IM) THEN
        ASM_SIMP_TAC[linepath; LIFT_DROP; RE_ADD; RE_CMUL; IM_ADD; IM_CMUL;
                     RE_SUB; IM_SUB; RE_CX; IM_CX; REAL_MUL_RZERO;
                     REAL_ADD_LID; REAL_ABS_MUL;
                     REAL_ARITH `&0 <= u ==> abs u = u`] THEN
        EXPAND_TAC "Th" THEN REAL_ARITH_TAC;
        ASM_REWRITE_TAC[REAL_LE_REFL] THEN DISCH_TAC THEN
        MATCH_MP_TAC REAL_LE_TRANS THEN
        EXISTS_TAC `(C * E * (Th * u + &2) rpow (e - &1)) * Th` THEN
        CONJ_TAC THENL
         [MATCH_MP_TAC REAL_LE_RMUL THEN ASM_REWRITE_TAC[];
          REAL_ARITH_TAC]];
      REAL_DIFF_TAC THEN CONJ_TAC THENL
       [ASM_REAL_ARITH_TAC;
        UNDISCH_TAC `&0 < e` THEN CONV_TAC REAL_FIELD]];
    REWRITE_TAC[REAL_MUL_RID; REAL_MUL_RZERO; REAL_ADD_LID] THEN
    MATCH_MP_TAC(REAL_ARITH `&0 <= b ==> n <= a - b ==> n <= a`) THEN
    REPEAT(MATCH_MP_TAC REAL_LE_MUL THEN CONJ_TAC) THEN
    ASM_SIMP_TAC[REAL_LE_DIV; REAL_LT_IMP_LE; RPOW_POS_LE; REAL_POS]]);;

let MF_LEFT_EDGE = prove
 (`!e d. &0 < e /\ &0 < d
         ==> ?C. &0 <= C /\
                 !x Th. &1 <= x /\ &0 <= Th
                        ==> norm(path_integral
                                  (linepath(Cx(&1 / &2 + d) - ii * Cx Th,
                                            Cx(&1 / &2 + d) + ii * Cx Th))
                                  (mf_integrand x))
                            <= C * (x + &1) rpow (&1 / &2 + d) *
                               (Th + &2) rpow e`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(X_CHOOSE_THEN `C:real` STRIP_ASSUME_TAC o
    MATCH_MP MF_LEFT_HALF) THEN
  EXISTS_TAC `&2 * C` THEN
  CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`mf_integrand x`; `Cx(&1 / &2 + d) - ii * Cx Th`;
    `Cx(&1 / &2 + d) + ii * Cx Th`; `Cx(&1 / &2 + d)`; `&1 / &2`]
   PATH_INTEGRAL_SPLIT) THEN
  ANTS_TAC THENL
   [CONV_TAC REAL_RAT_REDUCE_CONV THEN CONJ_TAC THENL
     [REWRITE_TAC[COMPLEX_CMUL; CX_DIV] THEN CONV_TAC COMPLEX_FIELD;
      MATCH_MP_TAC MF_INTEGRAND_CONTINUOUS THEN
      REWRITE_TAC[RE_ADD; RE_SUB; RE_CX; RE_MUL_II; IM_CX] THEN
      ASM_REAL_ARITH_TAC];
    DISCH_THEN SUBST1_TAC] THEN
  MP_TAC(ISPECL
   [`mf_integrand x`; `Cx(&1 / &2 + d) - ii * Cx Th`; `Cx(&1 / &2 + d)`]
   PATH_INTEGRAL_REVERSE_LINEPATH) THEN
  ANTS_TAC THENL
   [MATCH_MP_TAC MF_INTEGRAND_CONTINUOUS THEN
    REWRITE_TAC[RE_ADD; RE_SUB; RE_CX; RE_MUL_II; IM_CX] THEN
    ASM_REAL_ARITH_TAC;
    DISCH_THEN SUBST1_TAC] THEN
  FIRST_X_ASSUM(fun th ->
    MP_TAC(SPECL [`x:real`; `Cx(&1 / &2 + d) + ii * Cx Th`] th) THEN
    MP_TAC(SPECL [`x:real`; `Cx(&1 / &2 + d) - ii * Cx Th`] th)) THEN
  ASM_REWRITE_TAC[RE_ADD; RE_SUB; IM_ADD; IM_SUB; RE_CX; IM_CX; RE_MUL_II;
                  IM_MUL_II; REAL_NEG_0; REAL_ADD_RID; REAL_SUB_RZERO;
                  REAL_ADD_LID; REAL_SUB_LZERO; REAL_ABS_NEG] THEN
  ASM_SIMP_TAC[REAL_ARITH `&0 <= Th ==> abs Th = Th`] THEN
  MATCH_MP_TAC(NORM_ARITH
   `&2 * k <= d
    ==> norm a <= k ==> norm b <= k ==> norm(--a + b:complex) <= d`) THEN
  REAL_ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* The Mertens function. Given e > 0 let d = min(e/2, 1), and take the       *)
(* constants Ch of MF_HORIZONTAL_EDGE and Cl of MF_LEFT_EDGE for e/8 and d.  *)
(* For x >= 1 the height is Th = (x + 1)^4 - 2, so that Th + 2 is a power    *)
(* of x + 1; 8 <= (x + 1)^3 and 2 (x + 1)^3 <= (x + 1)^4 give                *)
(* (x + 1)^3 <= Th and Th >= 6. Let W = (x + 1)^(1/2 + e). In MF_CONTOUR     *)
(* the term 128 (x + 1)^3 / Th is at most 128, each of the two horizontal    *)
(* sides at most Ch (x + 1)^2 (x + 1)^(4 (e/8 - 1)) <= Ch W, and the left    *)
(* side at most Cl (x + 1)^(1/2 + d) (x + 1)^(4 (e/8)) <= Cl W. So           *)
(* |M(x)| <= 129 + (2 Ch + Cl) W <= (129 + 2 Ch + Cl) W, as W >= 1, and      *)
(* W <= 2^(1/2 + e) x^(1/2 + e).                                             *)
(* ------------------------------------------------------------------------- *)

let MERTENS_FUNCTION_BOUND = prove
 (`!e. &0 < e
       ==> ?C. !x. &1 <= x
                   ==> abs(sum {n | 1 <= n /\ &n <= x} mobius)
                       <= C * x rpow (&1 / &2 + e)`,
  X_GEN_TAC `e:real` THEN DISCH_TAC THEN
  ABBREV_TAC `d = min (e / &2) (&1)` THEN
  SUBGOAL_THEN
   `&0 < d /\ d <= e / &2 /\ &1 / &2 + d <= &2 /\ &0 < e / &8`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "d" THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  MP_TAC(SPECL [`e / &8`; `d:real`] MF_LEFT_EDGE) THEN
  MP_TAC(SPECL [`e / &8`; `d:real`] MF_HORIZONTAL_EDGE) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `Ch:real`
   (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "hor"))) THEN
  DISCH_THEN(X_CHOOSE_THEN `Cl:real`
   (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "left"))) THEN
  EXISTS_TAC `(&129 + &2 * Ch + Cl) * &2 rpow (&1 / &2 + e)` THEN
  X_GEN_TAC `x:real` THEN DISCH_TAC THEN
  ABBREV_TAC `Th = (x + &1) pow 4 - &2` THEN
  SUBGOAL_THEN `(x + &1) pow 3 <= Th /\ &6 <= Th` STRIP_ASSUME_TAC THENL
   [MP_TAC(SPECL [`3`; `&2`; `x + &1`] REAL_POW_LE2) THEN
    MP_TAC(SPECL [`&2`; `x + &1`; `(x + &1) pow 3`] REAL_LE_RMUL) THEN
    EXPAND_TAC "Th" THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(SPECL [`x:real`; `d:real`; `Th:real`] MF_CONTOUR) THEN
  REMOVE_THEN "left" (MP_TAC o SPECL [`x:real`; `Th:real`]) THEN
  REMOVE_THEN "hor" (fun th ->
    MP_TAC(SPECL [`x:real`; `Cx(&1 / &2 + d) + ii * Cx Th`;
                  `Cx(&2) + ii * Cx Th`] th) THEN
    MP_TAC(SPECL [`x:real`; `Cx(&2) - ii * Cx Th`;
                  `Cx(&1 / &2 + d) - ii * Cx Th`] th)) THEN
  ASM_SIMP_TAC[RE_ADD; RE_SUB; IM_ADD; IM_SUB; RE_CX; IM_CX; RE_MUL_II;
               IM_MUL_II; REAL_NEG_0; REAL_ADD_RID; REAL_SUB_RZERO;
               REAL_ADD_LID; REAL_SUB_LZERO; REAL_ABS_NEG; REAL_LE_REFL;
               REAL_ARITH `&6 <= Th ==> abs Th = Th /\ &0 <= Th`] THEN
  ABBREV_TAC `W = (x + &1) rpow (&1 / &2 + e)` THEN
  SUBGOAL_THEN
   `&1 <= W /\ W <= &2 rpow (&1 / &2 + e) * x rpow (&1 / &2 + e) /\
    (x + &1) pow 3 / Th <= &1 /\
    Ch * (x + &1) pow 2 * (Th + &2) rpow (e / &8 - &1) <= Ch * W /\
    Cl * (x + &1) rpow (&1 / &2 + d) * (Th + &2) rpow (e / &8) <= Cl * W`
  STRIP_ASSUME_TAC THENL
   [POP_ASSUM(SUBST1_TAC o SYM) THEN
    ASM_SIMP_TAC[REAL_LE_LDIV_EQ; REAL_MUL_LID;
                 REAL_ARITH `&6 <= Th ==> &0 < Th`] THEN
    SUBGOAL_THEN `Th + &2 = (x + &1) rpow &4` SUBST1_TAC THENL
     [EXPAND_TAC "Th" THEN REWRITE_TAC[RPOW_POW] THEN REAL_ARITH_TAC;
      ALL_TAC] THEN
    REWRITE_TAC[GSYM RPOW_MUL; GSYM RPOW_POW] THEN
    ASM_SIMP_TAC[RPOW_RPOW; GSYM RPOW_ADD;
                 REAL_ARITH `&1 <= x ==> &0 <= x + &1 /\ &0 < x + &1`] THEN
    REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC RPOW_LE_1;
      MATCH_MP_TAC RPOW_LE2;
      MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC RPOW_MONO_LE;
      MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC RPOW_MONO_LE] THEN
    ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  REPEAT DISCH_TAC THEN MATCH_MP_TAC REAL_LE_TRANS THEN
  EXISTS_TAC `(&129 + &2 * Ch + Cl) * W` THEN CONJ_TAC THENL
   [ASM_REAL_ARITH_TAC;
    REWRITE_TAC[GSYM REAL_MUL_ASSOC] THEN MATCH_MP_TAC REAL_LE_LMUL THEN
    ASM_REAL_ARITH_TAC]);;

(* ------------------------------------------------------------------------- *)
(* The same at the natural numbers. For n >= 1 it is the case x = n, where   *)
(* the m with 1 <= m and m <= n are those of 1..n; for n = 0 both sides      *)
(* are 0.                                                                    *)
(* ------------------------------------------------------------------------- *)

let MERTENS_FUNCTION_BOUND_NUM = prove
 (`!e. &0 < e
       ==> ?C. !n. abs(sum(1..n) mobius) <= C * &n rpow (&1 / &2 + e)`,
  GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(X_CHOOSE_TAC `C:real` o MATCH_MP MERTENS_FUNCTION_BOUND) THEN
  EXISTS_TAC `C:real` THEN X_GEN_TAC `n:num` THEN
  ASM_CASES_TAC `n = 0` THENL
   [ASM_SIMP_TAC[SUM_CLAUSES_NUMSEG; ARITH_EQ; RPOW_ZERO;
                 REAL_ARITH `&0 < e ==> ~(&1 / &2 + e = &0)`] THEN
    REAL_ARITH_TAC;
    FIRST_X_ASSUM(MP_TAC o SPEC `&n`) THEN
    ASM_SIMP_TAC[REAL_OF_NUM_LE; LE_1; GSYM numseg]]);;

prioritize_real();;
prioritize_num();;
