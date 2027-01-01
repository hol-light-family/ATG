(* ========================================================================= *)
(* The Mertens function and the sum of the Liouville function: by the        *)
(* Riemann hypothesis both are at most sqrt x exp(C log x / log log x) in    *)
(* absolute value.                                                           *)
(*                                                                           *)
(*   MERTENS_FUNCTION_LITTLEWOOD                                             *)
(*     |- ?C. !x. &3 <= x                                                    *)
(*                ==> abs(sum {n | 1 <= n /\ &n <= x} mobius)                *)
(*                    <= sqrt x * exp(C * log x / log(log x))                *)
(*   LIOUVILLE_FUNCTION_LITTLEWOOD                                           *)
(*     |- ?C. !x. &3 <= x                                                    *)
(*                ==> abs(sum {n | 1 <= n /\ &n <= x}                        *)
(*                            (\n. -- &1 pow                                 *)
(*                                 (nsum {p | prime p /\ p divides n}        *)
(*                                       (\p. index p n))))                  *)
(*                    <= sqrt x * exp(C * log x / log(log x))                *)
(*                                                                           *)
(* In the usual notation: let M(x) be the Mertens function, the sum of the   *)
(* Moebius function mu over the n <= x, and let lambda(n) = (-1)^Omega(n)    *)
(* be the Liouville function, Omega(n) the number of the prime factors of n  *)
(* counted with multiplicity. There is a constant C with                     *)
(*                                                                           *)
(*   |M(x)| <= sqrt x exp(C log x / log log x)                               *)
(*                                                                           *)
(* for all real x >= 3, and a constant C with the same bound for the sum of  *)
(* lambda(n) over the n <= x. The exponent of x beyond 1/2 is                *)
(* C / log log x, which tends to 0: the bounds are sharper than              *)
(* O(x^(1/2 + e)) for every e > 0 (MERTENS_FUNCTION_BOUND of                 *)
(* Extras/mertens_function.ml, LIOUVILLE_FUNCTION_BOUND of                   *)
(* Extras/liouville_function.ml). The estimate for M(x) is in E. C.          *)
(* Titchmarsh, The theory of the Riemann zeta-function, chapter XIV,         *)
(* section 14.26 (it goes back to E. Landau and to Titchmarsh, in the        *)
(* 1920s), and in H. L. Montgomery and R. C. Vaughan, Multiplicative number  *)
(* theory I, chapter 13. It rests on the bound of J. E. Littlewood (1924)    *)
(* for 1 / zeta(s) near the critical line. The statements have no            *)
(* hypothesis: they are consequences of the Riemann hypothesis, which is a   *)
(* theorem of this repository (RH_MAIN_RIEMANN_HYPOTHESIS,                   *)
(* RH/riemann_hypothesis.ml). The constants are only said to exist. Sharper  *)
(* estimates for M(x) under the Riemann hypothesis are known                 *)
(* (K. Soundararajan, 2009); they are not proved here. In the statements:    *)
(*                                                                           *)
(* - mobius is the Moebius function of HOL Light (Library/multiplicative.ml) *)
(*   and sum {n | 1 <= n /\ &n <= x} f is the sum of f(n) over the natural   *)
(*   numbers n with 1 <= n <= x; & embeds the natural numbers in the real    *)
(*   numbers.                                                                *)
(* - index p n (Library/prime.ml) is the exponent of p in n, so that         *)
(*   nsum {p | prime p /\ p divides n} (\p. index p n) is Omega(n) and the   *)
(*   function written out is lambda, as in LIOUVILLE_FUNCTION_BOUND.         *)
(* - log is the natural logarithm. For x >= 3, log x > 1 and log log x > 0.  *)
(*   At x = 3 the quotient log x / log log x is about 11.7; it decreases     *)
(*   to e at x = e^e and increases from there on.                            *)
(*                                                                           *)
(* The bound for 1 / zeta that the proof uses is                             *)
(*                                                                           *)
(*   LWM_INV_ZETA_XI_BOUND                                                   *)
(*     |- ?C. !L s. &10 <= L /\ log(abs(Im s) + &2) <= L /\                  *)
(*                  &1 / &2 + &2 / log L <= Re s                             *)
(*                  ==> norm((s - Cx(&1)) / rh_zeta_continuation s)          *)
(*                      <= exp(C * L / log L)                                *)
(*                                                                           *)
(* Here Z(s) = (s - 1) zeta(s) is the entire function rh_zeta_continuation   *)
(* (RH/rh_rational.ml), so that (s - 1) / Z(s) is 1 / zeta(s) for s other    *)
(* than 1 (MF_INV_ZETA_XI of Extras/mertens_function.ml). In words, with     *)
(* s = sigma + i t: for every L >= 10,                                       *)
(*                                                                           *)
(*   |1 / zeta(s)| <= exp(C L / log L)                                       *)
(*                                                                           *)
(* at all s with log(|t| + 2) <= L and sigma >= 1/2 + 2 / log L. For         *)
(* L = log(|t| + 2) >= 10 this is Littlewood's bound: 1 / zeta(s) is at      *)
(* most exp(C log |t| / log log |t|) for sigma >= 1/2 + 2 / log log |t|, up  *)
(* to the passage from |t| + 2 to |t|. The number L is a parameter of its    *)
(* own because Perron's formula needs more: its contour runs along a line    *)
(* sigma = 1/2 + d from the height -Th to the height Th and so passes all    *)
(* the small heights, where the line 1/2 + 2 / log log |t| is to the right   *)
(* of it. One L serves all t with |t| + 2 <= e^L, down to t = 0.             *)
(*                                                                           *)
(* The route.                                                                *)
(* - 1 / zeta near the critical line (LWM_INV_ZETA_XI_BOUND). The function   *)
(*   Z is admissible in the sense of Extras/von_koch_zeta.ml with m = 2 and  *)
(*   K = 12, its zeros in Re s > 0 lie on the critical line by the Riemann   *)
(*   hypothesis, and 1 / (s - 1) - Z'/Z(s) is the Dirichlet series of the    *)
(*   von Mangoldt function (VK_XI_ADMISSIBLE, VK_XI_ZERO_HALF,               *)
(*   VK_XI_LD_DSERIES). So LWC_MODULUS_NEAR_LINE of                          *)
(*   Extras/littlewood_critical_line.ml applies to Z: for |t| >= 1,          *)
(*   L' >= 3 log(12 (|t| + 2)) + 2 and 1/2 + 2 / log L' <= sigma <= 2,       *)
(*       |Z(2 + i t)| <= exp(C L' / log L') |Z(sigma + i t)|.                *)
(*   With L' = 16 L the hypotheses hold, as                                  *)
(*   log(12 (|t| + 2)) <= 5 log(|t| + 2) (VK_LOG_12), and                    *)
(*   L' / log L' <= 16 L / log L. For |t| < 1 that lemma says nothing (the   *)
(*   pole of zeta is near); there the logarithmic derivative Z'/Z is at      *)
(*   most C (1 + 1/d) 3 log 36 on the segment from sigma + i t to 2 + i t    *)
(*   if sigma >= 1/2 + d (LH_LD_BOUND of Extras/lindelof_hypothesis.ml),     *)
(*   its integral over the segment is at most that times the length, and     *)
(*   the real part of the integral is the logarithm of                       *)
(*   |Z(2 + i t)| / |Z(sigma + i t)| (LWC_LOG_INTEGRAL; together             *)
(*   LWM_MODULUS_SEGMENT), so that                                           *)
(*       |Z(2 + i t)| <= exp(C' (1 + 1/d)) |Z(sigma + i t)|;                 *)
(*   with d = 2 / log L the exponent is C' (1 + log L / 2), which is at      *)
(*   most 3 C' L / log L because log L <= 4 L / log L (LWM_LOG_QUOTIENT).    *)
(*   On the line sigma = 2, |2 + i t| <= 8 |Z(2 + i t)|                      *)
(*   (ZH_XI_OVER_S_RIGHT of Extras/zeta_halfplane.ml), and                   *)
(*   |s - 1| <= 1 + |t| <= (3/2) |2 + i t| for 1/2 <= sigma <= 2. Together   *)
(*   |s - 1| <= 12 exp(C'' L / log L) |Z(s)| for sigma <= 2. For             *)
(*   sigma >= 2, |s - 1| <= (3/2) |s| <= 12 |Z(s)| at once. The factor 12    *)
(*   is at most exp(11 L / log L).                                           *)
(* - The bound in the half-plane (LWM_INV_ZETA_XI_HALFPLANE). For L >= 10    *)
(*   and ALL s with sigma >= 1/2 + 2 / log L,                                *)
(*       |(s - 1) / Z(s)| <= exp(C L / log L) (|t| + 2)^(C / log L).         *)
(*   If log(|t| + 2) <= L this is the bound above. If not, the bound above   *)
(*   with u = log(|t| + 2) > L in the place of L gives                       *)
(*   exp(C u / log u) <= exp(C u / log L) = (|t| + 2)^(C / log L); the       *)
(*   point s is in its range because 2 / log u <= 2 / log L.                 *)
(* - Perron's formula. MF_PARTIAL_SUMS_HALFPLANE of                          *)
(*   Extras/mertens_function.ml, as it stands: if |G(s)| <= B (|t| + 2)^e    *)
(*   for all s with sigma >= 1/2 + d, where G(s) = (s - 1) / Z(s),           *)
(*   0 < e <= 1, d > 0 and B >= 0, then                                      *)
(*       |M(y)| <= (129 + 30 B / e) (y + 1)^(1/2 + d + 4 e)     (y >= 1).    *)
(*   The numbers d, e and B need not be constants.                           *)
(* - The choice (LWM_MERTENS_UNIFORM). Let x >= 3, L = log x, l = log L and  *)
(*   q = L / l, the quotient log x / log log x; then l > 0, q >= 1 and       *)
(*   l <= 4 q. Let c >= 9 be the constant of the bound in the half-plane.    *)
(*   If l >= c, then L = e^l >= 1 + l >= 10, and d = 2 / l, e = c / l <= 1,  *)
(*   B = exp(c q) are as Perron's formula asks. For 1 <= y <= x it gives     *)
(*       |M(y)| <= (129 + 30 exp(c q) l / c) (y + 1)^(1/2 + (2 + 4 c) / l),  *)
(*   where l / c <= 4 q <= exp(4 q), 159 <= exp(158), the exponent of y + 1  *)
(*   is at most 6, log(y + 1) <= log y + 1 and                               *)
(*   ((2 + 4 c) / l) log y <= (2 + 4 c) q:                                   *)
(*       |M(y)| <= sqrt y exp(164 + (5 c + 6) q)                             *)
(*              <= sqrt y exp((5 c + 170) q).                                *)
(*   If l < c, then |M(y)| <= y <= sqrt y sqrt x (LWM_MERTENS_TRIVIAL), and  *)
(*   sqrt x = exp(l q / 2) <= exp(c q / 2). So for all x >= 3 and            *)
(*   1 <= y <= x                                                             *)
(*       |M(y)| <= sqrt y exp(C log x / log log x),                          *)
(*   and MERTENS_FUNCTION_LITTLEWOOD is the case y = x. The form with y is   *)
(*   kept because log x / log log x is not monotone near 3 and the           *)
(*   Liouville function needs the bound at the points x / r^2.               *)
(* - The Liouville function (LWM_LIOUVILLE_MULTIPLICATIVE). For a function   *)
(*   f on the positive numbers that is completely multiplicative with        *)
(*   f(1) = 1 and f(p) = -1 at the primes, the sum of f(n) over the n <= x   *)
(*   is the sum of M(x / r^2) over the r >= 1 with r^2 <= x                  *)
(*   (LVF_SUM_MERTENS of Extras/liouville_function.ml). Each term is at      *)
(*   most (sqrt x / r) exp(C q) by the form with y, and the sum of 1 / r     *)
(*   over these r is at most 1 + log x (HARMONIC_LE_LOG of Sieve/nt.ml),     *)
(*   which is at most exp(1 + 4 q) because log x = e^l <= exp(4 q). The      *)
(*   function lambda written out has the three properties                    *)
(*   (LVF_EXPONENT_SUM_MUL), as in the proof of LIOUVILLE_FUNCTION_BOUND.    *)
(* The Riemann hypothesis is used through VK_XI_ZERO_HALF (the zeros of Z    *)
(* in Re s > 0 lie on the critical line: for LWC_MODULUS_NEAR_LINE and       *)
(* LWM_MODULUS_SEGMENT at the function Z), ZH_XI_NONZERO and                 *)
(* MF_INV_ZETA_XI_HOLOMORPHIC.                                               *)
(*                                                                           *)
(* Lemmas:                                                                   *)
(*   LWM_LOG_QUOTIENT            for L > 1: log L > 0, L / log L >= 1 and    *)
(*                               log L <= 4 L / log L                        *)
(*   LWM_MERTENS_TRIVIAL         |M(x)| <= x for x >= 0                      *)
(*   LWM_XI_RIGHT                |w| <= 8 |Z(w)| for Re w >= 2               *)
(*   LWM_MODULUS_SEGMENT         for an admissible f with its zeros on the   *)
(*                               critical line and 1/2 + d <= a <= b <= 2:   *)
(*                               |f(b + i t)| <= |f(a + i t)| times          *)
(*                               exp(C (1 + 1/d) (m + 1)                     *)
(*                                   log(K (|t| + 2)) (b - a))               *)
(*   LWM_INV_ZETA_XI_BOUND       1 / zeta near the critical line             *)
(*   LWM_INV_ZETA_XI_HALFPLANE   the same for all s with                     *)
(*                               Re s >= 1/2 + 2 / log L, with the factor    *)
(*                               (|t| + 2)^(C / log L)                       *)
(*   LWM_MERTENS_UNIFORM         |M(y)| <= sqrt y exp(C log x / log log x)   *)
(*                               for x >= 3 and 1 <= y <= x                  *)
(*   LWM_LIOUVILLE_MULTIPLICATIVE   the bound for every completely           *)
(*                               multiplicative f with f(1) = 1 and          *)
(*                               f(p) = -1 at the primes                     *)
(*                                                                           *)
(* Needs: Extras/littlewood_critical_line.ml (LWC_MODULUS_NEAR_LINE,         *)
(* LWC_LOG_INTEGRAL), Extras/mertens_function.ml                             *)
(* (MF_PARTIAL_SUMS_HALFPLANE, MF_INV_ZETA_XI_HOLOMORPHIC,                   *)
(* MF_INTEGRAND_DSERIES), Extras/liouville_function.ml (LVF_SUM_MERTENS,     *)
(* LVF_FINITE_SQUARES, LVF_EXPONENT_SUM_MUL), Extras/lindelof_hypothesis.ml  *)
(* (LH_LD_BOUND), Extras/zeta_halfplane.ml (ZH_XI_OVER_S_RIGHT,              *)
(* ZH_XI_NONZERO), Extras/von_koch_zeta.ml (vk_admissible,                   *)
(* VK_XI_ADMISSIBLE, VK_XI_ZERO_HALF, VK_LOG_12) and                         *)
(* Extras/von_koch_contour.ml (VK_XI_LD_DSERIES). Of HOL Light: Sieve/nt.ml  *)
(* (HARMONIC_LE_LOG, CARD_NUM_LE_REAL, FINITE_NUM_RANGE_LE, LOG_3_LOWER,     *)
(* REAL_LE_DIV_BOTH), Sieve/perron.ml (SEGMENT_COMPONENTS,                   *)
(* SIDE_INTEGRAL_BOUND), Examples/mangoldt.ml (MANGOLDT_POS_LE),             *)
(* Library/multiplicative.ml (mobius, REAL_ABS_MOBIUS), Library/floor.ml     *)
(* (FLOOR, FLOOR_POS), Library/prime.ml (index, INDEX_1, INDEX_REFL,         *)
(* DIVIDES_PRIME_PRIME, PRIME_GE_2) and Multivariate/cauchy.ml with the      *)
(* files below it (path integrals; rpow, RPOW_SQRT, REAL_EXP_LE_X and the    *)
(* laws of log are in transcendentals.ml). The files of HOL Light are all    *)
(* read by the load of the files of Extras/ above.                           *)
(* Priority: real.                                                           *)
(* ========================================================================= *)

type_invention_error := false;;
needs "Extras/littlewood_critical_line.ml";;
type_invention_error := false;;
needs "Extras/lindelof_hypothesis.ml";;
type_invention_error := false;;
needs "Extras/von_koch_zeta.ml";;
type_invention_error := false;;
needs "Extras/von_koch_contour.ml";;
type_invention_error := false;;
needs "Extras/zeta_halfplane.ml";;
type_invention_error := false;;
needs "Extras/mertens_function.ml";;
type_invention_error := false;;
needs "Extras/liouville_function.ml";;
type_invention_error := false;;
needs "Library/floor.ml";;
type_invention_error := false;;
needs "Library/prime.ml";;
type_invention_error := false;;
needs "Library/multiplicative.ml";;
type_invention_error := false;;
needs "Multivariate/cauchy.ml";;
type_invention_error := false;;
needs "Examples/mangoldt.ml";;
type_invention_error := false;;
needs "Sieve/nt.ml";;
type_invention_error := false;;
needs "Sieve/perron.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* The quotient L / log L, for L > 1. Then log L > 0. As log L < L           *)
(* (LOG_LT_X), the quotient is at least 1. As 1 + u <= e^u (REAL_EXP_LE_X)   *)
(* at u = log L / 2, squaring gives (1 + log L / 2)^2 <= L, so that          *)
(* (log L)^2 <= 4 L, that is log L <= 4 L / log L.                           *)
(* ------------------------------------------------------------------------- *)

let LWM_LOG_QUOTIENT = prove
 (`!L. &1 < L
       ==> &0 < log L /\ &1 <= L / log L /\ log L <= &4 * L / log L`,
  GEN_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN `&0 < L /\ &0 < log L` STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[LOG_POS_LT] THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  ASM_SIMP_TAC[REAL_LE_RDIV_EQ; REAL_ARITH `&4 * L / l = (&4 * L) / l`] THEN
  MP_TAC(SPEC `L:real` LOG_LT_X) THEN
  MP_TAC(SPECL [`2`; `&1 + log L / &2`; `exp(log L / &2)`] REAL_POW_LE2) THEN
  ASM_SIMP_TAC[REAL_EXP_LE_X; GSYM REAL_EXP_N; EXP_LOG;
               REAL_ARITH `&2 * l / &2 = l`] THEN
  ASM_REAL_ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* The trivial bound for the Mertens function: |M(x)| <= x for x >= 0. The   *)
(* sum has at most x terms (CARD_NUM_LE_REAL of Sieve/nt.ml), each at most   *)
(* 1 in absolute value (REAL_ABS_MOBIUS).                                    *)
(* ------------------------------------------------------------------------- *)

let LWM_MERTENS_TRIVIAL = prove
 (`!x. &0 <= x ==> abs(sum {n | 1 <= n /\ &n <= x} mobius) <= x`,
  REPEAT STRIP_TAC THEN
  TRANS_TAC REAL_LE_TRANS `&(CARD {n | 1 <= n /\ &n <= x}) * &1` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC SUM_ABS_BOUND THEN
    REWRITE_TAC[FINITE_NUM_RANGE_LE; REAL_ABS_MOBIUS];
    ASM_SIMP_TAC[REAL_MUL_RID; CARD_NUM_LE_REAL]]);;

(* ------------------------------------------------------------------------- *)
(* Z on the right: for Re w >= 2, |Z(w) / w| >= 1/8 (ZH_XI_OVER_S_RIGHT of   *)
(* Extras/zeta_halfplane.ml) and |w| >= 2 > 0, so that |w| <= 8 |Z(w)|.      *)
(* ------------------------------------------------------------------------- *)

let LWM_XI_RIGHT = prove
 (`!w. &2 <= Re w ==> norm w <= &8 * norm(rh_zeta_continuation w)`,
  GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(MP_TAC o CONJUNCT1 o MATCH_MP ZH_XI_OVER_S_RIGHT) THEN
  MP_TAC(SPEC `w:complex` COMPLEX_NORM_GE_RE_IM) THEN
  REWRITE_TAC[COMPLEX_NORM_DIV] THEN STRIP_TAC THEN
  SUBGOAL_THEN `&0 < norm(w:complex)` ASSUME_TAC THENL
   [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  ASM_SIMP_TAC[REAL_LE_RDIV_EQ] THEN ASM_REAL_ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* The growth of |f| along a horizontal segment to the right of the critical *)
(* line, for an admissible f whose zeros in Re s > 0 lie on the line         *)
(* Re s = 1/2: if 1/2 + d <= a <= b <= 2, then                               *)
(*   |f(b + i t)| <= |f(a + i t)| exp(C (1 + 1/d) l (b - a)),                *)
(* l = (m + 1) log(K (|t| + 2)), with the constant C of LH_LD_BOUND. For     *)
(* |f(b + i t)| is |f(a + i t)| times the exponential of the real part of    *)
(* the integral of f'/f over the segment from a + i t to b + i t             *)
(* (LWC_LOG_INTEGRAL of Extras/littlewood_critical_line.ml), on the segment  *)
(* |f'/f| <= C (1 + 1/d) l (LH_LD_BOUND), and so the integral is at most     *)
(* that bound times b - a in modulus (SIDE_INTEGRAL_BOUND of                 *)
(* Sieve/perron.ml). This is the inequality in the direction opposite to     *)
(* LH_MONOTONE_OPEN of Extras/lindelof_hypothesis.ml, which bounds           *)
(* |f(a + i t)| by |f(b + i t)| with a constant that does not depend on d.   *)
(* ------------------------------------------------------------------------- *)

let LWM_MODULUS_SEGMENT = prove
 (`?C. !m K f.
        vk_admissible m K f /\
        (!s. f s = Cx(&0) /\ &0 < Re s ==> Re s = &1 / &2)
        ==> !d a b t.
              &0 < d /\ &1 / &2 + d <= a /\ a <= b /\ b <= &2
              ==> norm(f(Cx b + ii * Cx t))
                  <= norm(f(Cx a + ii * Cx t)) *
                     exp(C * (&1 + inv d) * (&m + &1) *
                         log(K * (abs t + &2)) * (b - a))`,
  X_CHOOSE_THEN `C:real` (LABEL_TAC "ld") LH_LD_BOUND THEN
  EXISTS_TAC `C:real` THEN
  MAP_EVERY X_GEN_TAC [`m:num`; `K:real`; `f:complex->complex`] THEN
  DISCH_THEN(fun th ->
    REMOVE_THEN "ld" (LABEL_TAC "ld" o C MATCH_MP th) THEN
    STRIP_ASSUME_TAC(REWRITE_RULE[vk_admissible] th)) THEN
  REPEAT STRIP_TAC THEN
  ABBREV_TAC `s1 = Cx a + ii * Cx t` THEN
  ABBREV_TAC `s2 = Cx b + ii * Cx t` THEN
  SUBGOAL_THEN
   `Re s1 = a /\ Im s1 = t /\ Re s2 = b /\ Im s2 = t /\
    norm(s2 - s1:complex) = b - a`
  STRIP_ASSUME_TAC THENL
   [SUBGOAL_THEN `s2 - s1 = Cx(b - a)` SUBST1_TAC THENL
     [MAP_EVERY EXPAND_TAC ["s1"; "s2"] THEN
      REWRITE_TAC[CX_SUB] THEN CONV_TAC COMPLEX_RING;
      MAP_EVERY EXPAND_TAC ["s1"; "s2"] THEN
      REWRITE_TAC[COMPLEX_NORM_CX; RE_ADD; IM_ADD; RE_CX; IM_CX;
                  RE_MUL_II; IM_MUL_II] THEN
      ASM_REAL_ARITH_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!u. u IN segment[s1,s2]
        ==> norm(complex_derivative f u / f u)
            <= C * (&1 + inv d) * (&m + &1) * log(K * (abs t + &2))`
  (LABEL_TAC "seg") THENL
   [X_GEN_TAC `u:complex` THEN
    DISCH_THEN(MP_TAC o MATCH_MP SEGMENT_COMPONENTS) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    (REMOVE_THEN "ld" (MP_TAC o SPECL [`d:real`; `u:complex`]) THEN
     SUBGOAL_THEN `Im u = t` SUBST1_TAC THENL
      [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
     DISCH_THEN MATCH_MP_TAC THEN ASM_REAL_ARITH_TAC);
    ALL_TAC] THEN
  MP_TAC(SPECL [`f:complex->complex`; `s1:complex`; `s2:complex`]
    LWC_LOG_INTEGRAL) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC) THEN
  GEN_REWRITE_TAC RAND_CONV [REAL_MUL_SYM] THEN
  MATCH_MP_TAC REAL_LE_RMUL THEN
  REWRITE_TAC[NORM_POS_LE; REAL_EXP_MONO_LE] THEN
  MP_TAC(ISPECL
   [`\s. complex_derivative f s / (f:complex->complex) s`;
    `s1:complex`; `s2:complex`;
    `C * (&1 + inv d) * (&m + &1) * log(K * (abs t + &2))`;
    `C * (&1 + inv d) * (&m + &1) * log(K * (abs t + &2)) * (b - a)`]
   SIDE_INTEGRAL_BOUND) THEN
  ASM_REWRITE_TAC[GSYM REAL_MUL_ASSOC; REAL_LE_REFL] THEN
  USE_THEN "seg" (MP_TAC o SPEC `s1:complex`) THEN
  REWRITE_TAC[ENDS_IN_SEGMENT] THEN
  MP_TAC(ISPEC `complex_derivative f s1 / (f:complex->complex) s1`
    NORM_POS_LE) THEN
  MP_TAC(SPEC
   `path_integral (linepath(s1,s2))
                  (\s. complex_derivative f s / (f:complex->complex) s)`
   COMPLEX_NORM_GE_RE_IM) THEN
  REAL_ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* 1 / zeta near the critical line. Let L >= 10, s = sigma + i t with        *)
(* log(|t| + 2) <= L and sigma >= 1/2 + 2 / l, where l = log L > 0; let      *)
(* q = L / l, so that q >= 1 and l <= 4 q (LWM_LOG_QUOTIENT), and let C3     *)
(* and C4 be constants of LWC_MODULUS_NEAR_LINE and of LWM_MODULUS_SEGMENT,  *)
(* k = 16 |C3| + 486 |C4|. The claim is                                      *)
(*   |s - 1| <= 12 exp(k q) |Z(s)|,                                          *)
(* which gives |(s - 1) / Z(s)| <= 12 exp(k q) <= exp((k + 11) q), as        *)
(* Z(s) is not 0 (ZH_XI_NONZERO) and 12 <= e^11.                             *)
(* - If sigma >= 2: |s - 1| <= |s| + 1 <= (3/2) |s| <= 12 |Z(s)|             *)
(*   (LWM_XI_RIGHT).                                                         *)
(* - If sigma < 2, let w = 2 + i t. Then                                     *)
(*   |s - 1| <= |sigma - 1| + |t| <= 1 + |t| <= (3/2) |w| <= 12 |Z(w)|, and  *)
(*   it is enough that |Z(w)| <= exp(k q) |Z(s)|.                            *)
(*   For |t| >= 1 this is LWC_MODULUS_NEAR_LINE for Z, with m = 2, K = 12,   *)
(*   e = 1 and the von Mangoldt function, at the number 16 L: by VK_LOG_12   *)
(*   3 log(12 (|t| + 2)) + 2 <= 15 L + 2 <= 16 L; log(16 L) >= l, so that    *)
(*   sigma >= 1/2 + 2 / log(16 L) and 16 L / log(16 L) <= 16 q.              *)
(*   For |t| < 1 it is LWM_MODULUS_SEGMENT for Z with d = 2 / l, a = sigma   *)
(*   and b = 2: the exponent is C4 (1 + l / 2) 3 log(12 (|t| + 2))           *)
(*   (2 - sigma), where 1 + l / 2 <= 3 q, 0 <= log(12 (|t| + 2)) <= 36 and   *)
(*   0 <= 2 - sigma <= 3/2: at most 486 |C4| q.                              *)
(* ------------------------------------------------------------------------- *)

let LWM_INV_ZETA_XI_BOUND = prove
 (`?C. !L s. &10 <= L /\ log(abs(Im s) + &2) <= L /\
             &1 / &2 + &2 / log L <= Re s
             ==> norm((s - Cx(&1)) / rh_zeta_continuation s)
                 <= exp(C * L / log L)`,
  X_CHOOSE_THEN `C3:real` (LABEL_TAC "c3") LWC_MODULUS_NEAR_LINE THEN
  X_CHOOSE_THEN `C4:real` (LABEL_TAC "c4") LWM_MODULUS_SEGMENT THEN
  EXISTS_TAC `(&16 * abs C3 + &486 * abs C4) + &11` THEN
  MAP_EVERY X_GEN_TAC [`L:real`; `s:complex`] THEN STRIP_TAC THEN
  MP_TAC(SPEC `L:real` LWM_LOG_QUOTIENT) THEN
  ANTS_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  ABBREV_TAC `l = log L` THEN ABBREV_TAC `q = L / l` THEN STRIP_TAC THEN
  ABBREV_TAC `k = &16 * abs C3 + &486 * abs C4` THEN
  SUBGOAL_THEN `&0 < &2 / l /\ &1 <= exp(k * q)` STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[REAL_LT_DIV; REAL_ARITH `&0 < &2`] THEN
    MP_TAC(SPEC `k * q` REAL_EXP_LE_X) THEN
    MP_TAC(SPECL [`k:real`; `q:real`] REAL_LE_MUL) THEN
    EXPAND_TAC "k" THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 < norm(rh_zeta_continuation s)` ASSUME_TAC THENL
   [REWRITE_TAC[COMPLEX_NORM_NZ] THEN MATCH_MP_TAC ZH_XI_NONZERO THEN
    ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `norm(s - Cx(&1)) <= &12 * exp(k * q) * norm(rh_zeta_continuation s)`
  MP_TAC THENL
   [ALL_TAC;
    ASM_SIMP_TAC[COMPLEX_NORM_DIV; REAL_LE_LDIV_EQ] THEN
    MATCH_MP_TAC(REAL_ARITH `b <= c ==> a <= b ==> a <= c`) THEN
    REWRITE_TAC[REAL_MUL_ASSOC] THEN MATCH_MP_TAC REAL_LE_RMUL THEN
    ASM_SIMP_TAC[REAL_LT_IMP_LE] THEN
    TRANS_TAC REAL_LE_TRANS `exp(&11) * exp(k * q)` THEN CONJ_TAC THENL
     [MATCH_MP_TAC REAL_LE_RMUL THEN REWRITE_TAC[REAL_EXP_POS_LE] THEN
      MP_TAC(SPEC `&11` REAL_EXP_LE_X) THEN REAL_ARITH_TAC;
      REWRITE_TAC[GSYM REAL_EXP_ADD; REAL_EXP_MONO_LE] THEN
      ASM_REAL_ARITH_TAC]] THEN
  ASM_CASES_TAC `&2 <= Re s` THENL
   [FIRST_ASSUM(MP_TAC o MATCH_MP LWM_XI_RIGHT) THEN
    MP_TAC(SPEC `s:complex` COMPLEX_NORM_GE_RE_IM) THEN
    MP_TAC(ISPEC `s:complex` (NORM_ARITH
     `!s. norm(s - Cx(&1)) <= norm s + norm(Cx(&1))`)) THEN
    MP_TAC(SPECL [`&1`; `exp(k * q)`; `norm(rh_zeta_continuation s)`]
      REAL_LE_RMUL) THEN
    REWRITE_TAC[COMPLEX_NORM_CX; REAL_ABS_NUM] THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  ABBREV_TAC `t = Im s` THEN
  ABBREV_TAC `w = Cx(&2) + ii * Cx t` THEN
  SUBGOAL_THEN `Re w = &2 /\ Im w = t /\ Cx(Re s) + ii * Cx t = s`
  STRIP_ASSUME_TAC THENL
   [MAP_EVERY EXPAND_TAC ["w"; "t"] THEN
    REWRITE_TAC[GSYM COMPLEX_EXPAND; RE_ADD; IM_ADD; RE_CX; IM_CX;
                RE_MUL_II; IM_MUL_II] THEN
    REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `norm(rh_zeta_continuation w)
    <= exp(k * q) * norm(rh_zeta_continuation s)`
  MP_TAC THENL
   [ALL_TAC;
    MP_TAC(SPEC `w:complex` LWM_XI_RIGHT) THEN
    MP_TAC(SPEC `w:complex` COMPLEX_NORM_GE_RE_IM) THEN
    MP_TAC(SPEC `s - Cx(&1)` COMPLEX_NORM_LE_RE_IM) THEN
    ASM_REWRITE_TAC[RE_SUB; IM_SUB; RE_CX; IM_CX] THEN
    ASM_REAL_ARITH_TAC] THEN
  ASM_CASES_TAC `&1 <= abs t` THENL
   [REMOVE_THEN "c3" (MP_TAC o SPECL
     [`2`; `&12`; `rh_zeta_continuation`; `&1`; `\n. Cx(mangoldt n)`;
      `t:real`; `Re s`; `&16 * L`]) THEN
    SUBGOAL_THEN `l <= log(&16 * L)` ASSUME_TAC THENL
     [EXPAND_TAC "l" THEN MATCH_MP_TAC LOG_MONO_LE_IMP THEN
      ASM_REAL_ARITH_TAC;
      ALL_TAC] THEN
    ASM_REWRITE_TAC[VK_XI_ADMISSIBLE; VK_XI_ZERO_HALF; VK_XI_LD_DSERIES;
                    COMPLEX_NORM_CX; REAL_ABS_NUM; REAL_LE_REFL;
                    REWRITE_RULE[GSYM REAL_ABS_REFL] MANGOLDT_POS_LE] THEN
    ANTS_TAC THENL
     [MP_TAC(SPEC `abs t + &2` VK_LOG_12) THEN
      MP_TAC(SPECL [`&2`; `&2`; `log(&16 * L)`; `l:real`]
        REAL_LE_DIV_BOTH) THEN
      ASM_REAL_ARITH_TAC;
      ALL_TAC] THEN
    DISCH_THEN(MP_TAC o CONJUNCT2) THEN
    MATCH_MP_TAC(REAL_ARITH `b <= c ==> a <= b ==> a <= c`) THEN
    MATCH_MP_TAC REAL_LE_RMUL THEN
    REWRITE_TAC[NORM_POS_LE; REAL_EXP_MONO_LE] THEN
    SUBGOAL_THEN
     `&0 <= (&16 * L) / log(&16 * L) /\
      (&16 * L) / log(&16 * L) <= &16 * q`
    STRIP_ASSUME_TAC THENL
     [CONJ_TAC THENL
       [MATCH_MP_TAC REAL_LE_DIV THEN ASM_REAL_ARITH_TAC;
        EXPAND_TAC "q" THEN
        REWRITE_TAC[REAL_ARITH `&16 * L / l = (&16 * L) / l`] THEN
        MATCH_MP_TAC REAL_LE_DIV_BOTH THEN ASM_REAL_ARITH_TAC];
      ALL_TAC] THEN
    MP_TAC(SPECL [`abs C3`; `(&16 * L) / log(&16 * L)`; `&16 * q`]
      REAL_LE_LMUL) THEN
    MP_TAC(SPECL [`C3:real`; `abs C3`; `(&16 * L) / log(&16 * L)`]
      REAL_LE_RMUL) THEN
    MP_TAC(SPECL [`abs C4`; `q:real`] REAL_LE_MUL) THEN
    EXPAND_TAC "k" THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  REMOVE_THEN "c4" (MP_TAC o SPECL [`2`; `&12`; `rh_zeta_continuation`]) THEN
  REWRITE_TAC[VK_XI_ADMISSIBLE; VK_XI_ZERO_HALF] THEN
  DISCH_THEN(MP_TAC o SPECL [`&2 / l`; `Re s`; `&2`; `t:real`]) THEN
  ANTS_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  ASM_REWRITE_TAC[REAL_INV_DIV] THEN
  ABBREV_TAC `A2 = log(&12 * (abs t + &2))` THEN
  SUBGOAL_THEN
   `&0 <= (&1 + l / &2) * (&2 + &1) * A2 * (&2 - Re s) /\
    (&1 + l / &2) * (&2 + &1) * A2 * (&2 - Re s) <= &486 * q`
  STRIP_ASSUME_TAC THENL
   [SUBGOAL_THEN `&0 <= A2 /\ A2 <= &36` STRIP_ASSUME_TAC THENL
     [EXPAND_TAC "A2" THEN
      MP_TAC(SPEC `&12 * (abs t + &2)` LOG_LT_X) THEN
      MP_TAC(SPEC `&12 * (abs t + &2)` LOG_POS) THEN
      ASM_REAL_ARITH_TAC;
      ALL_TAC] THEN
    MP_TAC(SPECL [`A2:real`; `&36`; `&2 - Re s`; `&3 / &2`]
      REAL_LE_MUL2) THEN
    MP_TAC(SPECL [`A2:real`; `&2 - Re s`] REAL_LE_MUL) THEN
    ANTS_TAC THENL [ASM_REAL_ARITH_TAC; DISCH_TAC] THEN
    ANTS_TAC THENL [ASM_REAL_ARITH_TAC; DISCH_TAC] THEN
    MP_TAC(SPECL [`&1 + l / &2`; `&3 * q`; `(&2 + &1) * A2 * (&2 - Re s)`;
                  `&162`] REAL_LE_MUL2) THEN
    MP_TAC(SPECL [`&1 + l / &2`; `(&2 + &1) * A2 * (&2 - Re s)`]
      REAL_LE_MUL) THEN
    ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  GEN_REWRITE_TAC (RAND_CONV o RAND_CONV) [REAL_MUL_SYM] THEN
  MATCH_MP_TAC(REAL_ARITH `b <= c ==> a <= b ==> a <= c`) THEN
  MATCH_MP_TAC REAL_LE_LMUL THEN
  REWRITE_TAC[NORM_POS_LE; REAL_EXP_MONO_LE] THEN
  MP_TAC(SPECL [`abs C4`;
                `(&1 + l / &2) * (&2 + &1) * A2 * (&2 - Re s)`; `&486 * q`]
    REAL_LE_LMUL) THEN
  MP_TAC(SPECL [`C4:real`; `abs C4`;
                `(&1 + l / &2) * (&2 + &1) * A2 * (&2 - Re s)`]
    REAL_LE_RMUL) THEN
  MP_TAC(SPECL [`abs C3`; `q:real`] REAL_LE_MUL) THEN
  EXPAND_TAC "k" THEN ASM_REAL_ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* The bound in the whole half-plane Re s >= 1/2 + 2 / log L, in the form    *)
(* that MF_PARTIAL_SUMS_HALFPLANE asks for: with a constant c >= 9, for      *)
(* L >= 10 and all s = sigma + i t with sigma >= 1/2 + 2 / log L,            *)
(*   |(s - 1) / Z(s)| <= exp(c L / log L) (|t| + 2)^(c / log L).             *)
(* Let C1 be a constant of LWM_INV_ZETA_XI_BOUND, c = |C1| + 9,              *)
(* l = log L, q = L / l and u = log(|t| + 2) >= 0, so that the right side    *)
(* is exp(c q + (c / l) u). If u <= L, the left side is at most              *)
(* exp(C1 q) <= exp(c q). If u > L, then log u >= l, the point s is in the   *)
(* range of the lemma for u in the place of L, and the left side is at most  *)
(* exp(C1 u / log u) <= exp(c u / l).                                        *)
(* ------------------------------------------------------------------------- *)

let LWM_INV_ZETA_XI_HALFPLANE = prove
 (`?C. &9 <= C /\
       !L s. &10 <= L /\ &1 / &2 + &2 / log L <= Re s
             ==> norm((s - Cx(&1)) / rh_zeta_continuation s)
                 <= exp(C * L / log L) *
                    (abs(Im s) + &2) rpow (C / log L)`,
  X_CHOOSE_TAC `C1:real` LWM_INV_ZETA_XI_BOUND THEN
  EXISTS_TAC `abs C1 + &9` THEN CONJ_TAC THENL [REAL_ARITH_TAC; ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`L:real`; `s:complex`] THEN STRIP_TAC THEN
  MP_TAC(SPEC `L:real` LWM_LOG_QUOTIENT) THEN
  ANTS_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SIMP_TAC[rpow; REAL_ARITH `&0 < abs x + &2`; GSYM REAL_EXP_ADD] THEN
  ABBREV_TAC `l = log L` THEN ABBREV_TAC `q = L / l` THEN STRIP_TAC THEN
  ABBREV_TAC `c = abs C1 + &9` THEN
  ABBREV_TAC `u = log(abs(Im s) + &2)` THEN
  SUBGOAL_THEN `C1 <= c /\ &0 <= c /\ &0 <= u` STRIP_ASSUME_TAC THENL
   [MAP_EVERY EXPAND_TAC ["c"; "u"] THEN
    MP_TAC(SPEC `abs(Im s) + &2` LOG_POS) THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  ASM_CASES_TAC `u <= L` THENL
   [FIRST_X_ASSUM(MP_TAC o SPECL [`L:real`; `s:complex`]) THEN
    ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC(REAL_ARITH `b <= c ==> a <= b ==> a <= c`) THEN
    REWRITE_TAC[REAL_EXP_MONO_LE] THEN
    MP_TAC(SPECL [`C1:real`; `c:real`; `q:real`] REAL_LE_RMUL) THEN
    MP_TAC(SPECL [`c / l`; `u:real`] REAL_LE_MUL) THEN
    ASM_SIMP_TAC[REAL_LE_DIV; REAL_LT_IMP_LE] THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `l <= log u` ASSUME_TAC THENL
   [EXPAND_TAC "l" THEN MATCH_MP_TAC LOG_MONO_LE_IMP THEN
    ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`u:real`; `s:complex`]) THEN
  ASM_REWRITE_TAC[REAL_LE_REFL] THEN ANTS_TAC THENL
   [MP_TAC(SPECL [`&2`; `&2`; `log u`; `l:real`] REAL_LE_DIV_BOTH) THEN
    ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  MATCH_MP_TAC(REAL_ARITH `b <= c ==> a <= b ==> a <= c`) THEN
  REWRITE_TAC[REAL_EXP_MONO_LE; REAL_ARITH `c / l * u = c * u / l`] THEN
  MP_TAC(SPECL [`u:real`; `u:real`; `log u`; `l:real`] REAL_LE_DIV_BOTH) THEN
  ANTS_TAC THENL [ASM_REAL_ARITH_TAC; DISCH_TAC] THEN
  MP_TAC(SPECL [`C1:real`; `c:real`; `u / log u`] REAL_LE_RMUL) THEN
  MP_TAC(SPECL [`c:real`; `u / log u`; `u / l`] REAL_LE_LMUL) THEN
  MP_TAC(SPECL [`c:real`; `q:real`] REAL_LE_MUL) THEN
  MP_TAC(SPECL [`u:real`; `log u`] REAL_LE_DIV) THEN
  ASM_REAL_ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* The Mertens function, in the form that is uniform below x: for x >= 3     *)
(* and 1 <= y <= x,                                                          *)
(*   |M(y)| <= sqrt y exp(C log x / log log x).                              *)
(* Let c >= 9 be the constant of LWM_INV_ZETA_XI_HALFPLANE, L = log x > 1    *)
(* (LOG_3_LOWER of Sieve/nt.ml), l = log L > 0, q = L / l and Y = log y, so  *)
(* that 0 <= Y <= L, q >= 1, l <= 4 q, l q = L, e^l = L and                  *)
(* sqrt y = exp(Y / 2); the claim is |M(y)| <= exp(Y / 2 + (5 c + 170) q).   *)
(* - If l < c: |M(y)| <= y = e^Y (LWM_MERTENS_TRIVIAL), and                  *)
(*   Y / 2 <= L / 2 = l q / 2 <= c q / 2.                                    *)
(* - If l >= c: L >= 1 + l >= 10. Let e = c / l and d = 2 / l; then          *)
(*   0 < e <= 1, 0 < d <= 1, e L = c q, d L = 2 q and 1 / e <= 4 q. By       *)
(*   MF_PARTIAL_SUMS_HALFPLANE for the Moebius function, G(s) =              *)
(*   (s - 1) / Z(s) and B = exp(c q),                                        *)
(*       |M(y)| <= (129 + 30 exp(c q) / e) (y + 1)^(1/2 + d + 4 e).          *)
(*   The first factor is at most 159 exp(c q) exp(4 q), as                   *)
(*   1 / e <= 4 q <= exp(4 q), and 159 <= e^158. The second is               *)
(*   exp((1/2 + d + 4 e) log(y + 1)), where log(y + 1) <= log(e y) = Y + 1,  *)
(*   1/2 + d + 4 e <= 6 and (d + 4 e) Y <= (d + 4 e) L = (2 + 4 c) q: it is  *)
(*   at most exp(Y / 2 + (2 + 4 c) q + 6). The exponents add up to           *)
(*   Y / 2 + 164 + (5 c + 6) q <= Y / 2 + (5 c + 170) q.                     *)
(* ------------------------------------------------------------------------- *)

let LWM_MERTENS_UNIFORM = prove
 (`?C. !x y. &3 <= x /\ &1 <= y /\ y <= x
             ==> abs(sum {n | 1 <= n /\ &n <= y} mobius)
                 <= sqrt y * exp(C * log x / log(log x))`,
  X_CHOOSE_THEN `c:real` STRIP_ASSUME_TAC LWM_INV_ZETA_XI_HALFPLANE THEN
  EXISTS_TAC `&5 * c + &170` THEN
  MAP_EVERY X_GEN_TAC [`x:real`; `y:real`] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `&0 < y /\ &1 < log x /\ &0 <= log y /\ log y <= log x`
  STRIP_ASSUME_TAC THENL
   [MP_TAC(SPECL [`&3`; `x:real`] LOG_MONO_LE_IMP) THEN
    MP_TAC(SPECL [`y:real`; `x:real`] LOG_MONO_LE_IMP) THEN
    MP_TAC(SPEC `y:real` LOG_POS) THEN
    MP_TAC LOG_3_LOWER THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(SPEC `log x` LWM_LOG_QUOTIENT) THEN ASM_REWRITE_TAC[] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN
   `exp(log y) = y /\ exp(log(log x)) = log x /\
    log(log x) * log x / log(log x) = log x /\
    sqrt y = exp(log y / &2)`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[EXP_LOG; REAL_DIV_LMUL; REAL_LT_IMP_NZ; GSYM RPOW_SQRT;
                 REAL_LT_IMP_LE; rpow; REAL_ARITH `&1 < u ==> &0 < u`] THEN
    AP_TERM_TAC THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  ASM_REWRITE_TAC[GSYM REAL_EXP_ADD] THEN
  ABBREV_TAC `L = log x` THEN ABBREV_TAC `l = log L` THEN
  ABBREV_TAC `q = L / l` THEN ABBREV_TAC `Y = log y` THEN
  ASM_CASES_TAC `c <= l` THENL
   [ALL_TAC;
    TRANS_TAC REAL_LE_TRANS `y:real` THEN CONJ_TAC THENL
     [MATCH_MP_TAC LWM_MERTENS_TRIVIAL THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    UNDISCH_THEN `exp Y = y` (SUBST1_TAC o SYM) THEN
    REWRITE_TAC[REAL_EXP_MONO_LE] THEN
    MP_TAC(SPECL [`l:real`; `c:real`; `q:real`] REAL_LE_RMUL) THEN
    MP_TAC(SPECL [`c:real`; `q:real`] REAL_LE_MUL) THEN
    ASM_REAL_ARITH_TAC] THEN
  SUBGOAL_THEN `c / l * L = c * q /\ &2 / l * L = &2 * q`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "q" THEN REWRITE_TAC[real_div] THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `&0 < c / l /\ c / l <= &1 /\ &0 < &2 / l /\ &2 / l <= &1 /\
    inv(c / l) <= &4 * q`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[REAL_LT_DIV; REAL_LE_LDIV_EQ; REAL_INV_DIV;
                 REAL_ARITH `&9 <= c ==> &0 < c`; REAL_ARITH `&0 < &2`] THEN
    MP_TAC(SPECL [`&4 * q`; `&1`; `c:real`] REAL_LE_LMUL) THEN
    ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  ABBREV_TAC `e = c / l` THEN ABBREV_TAC `d = &2 / l` THEN
  MP_TAC(ISPECL
   [`\n. Cx(mobius n)`; `\s. (s - Cx(&1)) / rh_zeta_continuation s`;
    `exp(c * q)`; `e:real`; `d:real`] MF_PARTIAL_SUMS_HALFPLANE) THEN
  ASM_SIMP_TAC[MF_INV_ZETA_XI_HOLOMORPHIC; MF_INTEGRAND_DSERIES;
               COMPLEX_NORM_CX; REAL_ABS_MOBIUS; REAL_EXP_POS_LE] THEN
  ANTS_TAC THENL
   [X_GEN_TAC `s:complex` THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPECL [`L:real`; `s:complex`]) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
    MP_TAC(SPEC `l:real` REAL_EXP_LE_X) THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  DISCH_THEN(MP_TAC o SPEC `y:real`) THEN ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[VSUM_CX; COMPLEX_NORM_CX] THEN
  MATCH_MP_TAC(REAL_ARITH `b <= c ==> a <= b ==> a <= c`) THEN
  TRANS_TAC REAL_LE_TRANS
   `exp(&158 + c * q + &4 * q) *
    exp(Y / &2 + (&2 + &4 * c) * q + &6)` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC REAL_LE_MUL2 THEN REPEAT CONJ_TAC THENL
     [MP_TAC(SPECL [`exp(c * q)`; `e:real`] REAL_LE_DIV) THEN
      REWRITE_TAC[REAL_EXP_POS_LE] THEN ASM_REAL_ARITH_TAC;
      REWRITE_TAC[REAL_EXP_ADD; real_div] THEN
      MP_TAC(SPEC `&158` REAL_EXP_LE_X) THEN
      MP_TAC(SPEC `&4 * q` REAL_EXP_LE_X) THEN
      MP_TAC(SPEC `c * q` REAL_EXP_LE_X) THEN
      MP_TAC(SPECL [`exp(c * q)`; `inv e`; `exp(&4 * q)`] REAL_LE_LMUL) THEN
      MP_TAC(SPECL [`&1`; `exp(c * q)`; `&1`; `exp(&4 * q)`]
        REAL_LE_MUL2) THEN
      MP_TAC(SPECL [`&159`; `exp(&158)`; `exp(c * q) * exp(&4 * q)`]
        REAL_LE_RMUL) THEN
      MP_TAC(SPECL [`c:real`; `q:real`] REAL_LE_MUL) THEN
      ASM_REAL_ARITH_TAC;
      MATCH_MP_TAC RPOW_POS_LE THEN ASM_REAL_ARITH_TAC;
      ASM_SIMP_TAC[rpow; REAL_ARITH `&0 < y ==> &0 < y + &1`;
                   REAL_EXP_MONO_LE] THEN
      SUBGOAL_THEN `log(y + &1) <= Y + &1` ASSUME_TAC THENL
       [TRANS_TAC REAL_LE_TRANS `log(exp(&1) * y)` THEN CONJ_TAC THENL
         [MATCH_MP_TAC LOG_MONO_LE_IMP THEN
          MP_TAC(SPEC `&1` REAL_EXP_LE_X) THEN
          MP_TAC(SPECL [`&2`; `exp(&1)`; `y:real`] REAL_LE_RMUL) THEN
          ASM_REAL_ARITH_TAC;
          ASM_SIMP_TAC[LOG_MUL; REAL_EXP_POS_LT; LOG_EXP] THEN
          REAL_ARITH_TAC];
        ALL_TAC] THEN
      MP_TAC(SPECL [`&1 / &2 + d + &4 * e`; `log(y + &1)`; `Y + &1`]
        REAL_LE_LMUL) THEN
      MP_TAC(SPECL [`d + &4 * e`; `Y:real`; `L:real`] REAL_LE_LMUL) THEN
      ASM_REAL_ARITH_TAC];
    REWRITE_TAC[GSYM REAL_EXP_ADD; REAL_EXP_MONO_LE] THEN
    ASM_REAL_ARITH_TAC]);;

(* ------------------------------------------------------------------------- *)
(* The Mertens function: the case y = x.                                     *)
(* ------------------------------------------------------------------------- *)

let MERTENS_FUNCTION_LITTLEWOOD = prove
 (`?C. !x. &3 <= x
           ==> abs(sum {n | 1 <= n /\ &n <= x} mobius)
               <= sqrt x * exp(C * log x / log(log x))`,
  X_CHOOSE_TAC `C:real` LWM_MERTENS_UNIFORM THEN EXISTS_TAC `C:real` THEN
  X_GEN_TAC `x:real` THEN DISCH_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
  ASM_REAL_ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* The bound for a function described by its properties: f is completely     *)
(* multiplicative on the positive numbers, f(1) = 1 and f(p) = -1 at every   *)
(* prime p. Let C0 be a constant of LWM_MERTENS_UNIFORM, x >= 3,             *)
(* L = log x, l = log L and q = L / l. By LVF_SUM_MERTENS of                 *)
(* Extras/liouville_function.ml the sum of f(n) over the n <= x is the sum   *)
(* of M(x / r^2) over the r >= 1 with r^2 <= x. For such r,                  *)
(* 1 <= x / r^2 <= x and sqrt(x / r^2) = sqrt x / r, so that                 *)
(* |M(x / r^2)| <= (sqrt x exp(C0 q)) / r. These r are among 1, ..., N for   *)
(* the integer part N >= 1 of x, as r <= r^2 <= x < N + 1; so the sum of     *)
(* the 1 / r is at most 1 + log N <= 1 + L (HARMONIC_LE_LOG of               *)
(* Sieve/nt.ml). Now L = e^l <= exp(4 q) and 2 <= e, so                      *)
(* 1 + L <= exp(1 + 4 q), and C0 q + 1 + 4 q <= (|C0| + 5) q.                *)
(* ------------------------------------------------------------------------- *)

let LWM_LIOUVILLE_MULTIPLICATIVE = prove
 (`?C. !f x. (!m n. 1 <= m /\ 1 <= n ==> f(m * n) = f m * f n) /\
             f 1 = &1 /\
             (!p. prime p ==> f p = -- &1) /\
             &3 <= x
             ==> abs(sum {n | 1 <= n /\ &n <= x} f)
                 <= sqrt x * exp(C * log x / log(log x))`,
  X_CHOOSE_THEN `C0:real` (LABEL_TAC "mb") LWM_MERTENS_UNIFORM THEN
  EXISTS_TAC `abs C0 + &5` THEN
  MAP_EVERY X_GEN_TAC [`f:num->real`; `x:real`] THEN STRIP_TAC THEN
  MP_TAC(SPECL [`f:num->real`; `x:real`] LVF_SUM_MERTENS) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  SUBGOAL_THEN `&0 < x /\ &1 < log x` STRIP_ASSUME_TAC THENL
   [MP_TAC(SPECL [`&3`; `x:real`] LOG_MONO_LE_IMP) THEN
    MP_TAC LOG_3_LOWER THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(SPEC `log x` LWM_LOG_QUOTIENT) THEN ASM_REWRITE_TAC[] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN `exp(log(log x)) = log x` ASSUME_TAC THENL
   [MATCH_MP_TAC EXP_LOG THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  TRANS_TAC REAL_LE_TRANS
   `sum {r | 1 <= r /\ &r pow 2 <= x}
        (\r. (sqrt x * exp(C0 * log x / log(log x))) * inv(&r))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC SUM_ABS_LE THEN
    REWRITE_TAC[LVF_FINITE_SQUARES; IN_ELIM_THM] THEN
    X_GEN_TAC `r:num` THEN STRIP_TAC THEN
    SUBGOAL_THEN `&0 < &r /\ &1 <= &r pow 2` STRIP_ASSUME_TAC THENL
     [ASM_SIMP_TAC[REAL_OF_NUM_LT; LE_1; REAL_POW_LE_1; REAL_OF_NUM_LE];
      ALL_TAC] THEN
    REMOVE_THEN "mb" (MP_TAC o SPECL [`x:real`; `x / &r pow 2`]) THEN
    ASM_SIMP_TAC[REAL_LE_RDIV_EQ; REAL_LE_LDIV_EQ; SQRT_DIV; POW_2_SQRT;
                 REAL_LT_IMP_LE; REAL_MUL_LID;
                 REAL_ARITH `&1 <= p ==> &0 < p`] THEN
    ANTS_TAC THENL
     [MP_TAC(SPECL [`x:real`; `&1`; `&r pow 2`] REAL_LE_LMUL) THEN
      ASM_REAL_ARITH_TAC;
      MATCH_MP_TAC EQ_IMP THEN AP_TERM_TAC THEN
      REWRITE_TAC[real_div] THEN REAL_ARITH_TAC];
    ALL_TAC] THEN
  REWRITE_TAC[SUM_LMUL; GSYM REAL_MUL_ASSOC] THEN
  MATCH_MP_TAC REAL_LE_LMUL THEN
  ASM_SIMP_TAC[SQRT_POS_LE; REAL_LT_IMP_LE] THEN
  ABBREV_TAC `L = log x` THEN ABBREV_TAC `l = log L` THEN
  ABBREV_TAC `q = L / l` THEN
  TRANS_TAC REAL_LE_TRANS `exp(C0 * q) * exp(&1 + &4 * q)` THEN
  CONJ_TAC THENL
   [ALL_TAC;
    REWRITE_TAC[GSYM REAL_EXP_ADD; REAL_EXP_MONO_LE] THEN
    MP_TAC(SPECL [`C0:real`; `abs C0`; `q:real`] REAL_LE_RMUL) THEN
    ASM_REAL_ARITH_TAC] THEN
  MATCH_MP_TAC REAL_LE_LMUL THEN REWRITE_TAC[REAL_EXP_POS_LE] THEN
  TRANS_TAC REAL_LE_TRANS `&1 + L` THEN CONJ_TAC THENL
   [MP_TAC(SPEC `x:real` FLOOR_POS) THEN
    ANTS_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_TAC `N:num`) THEN
    MP_TAC(SPEC `x:real` FLOOR) THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    SUBGOAL_THEN `1 <= N` ASSUME_TAC THENL
     [REWRITE_TAC[GSYM REAL_OF_NUM_LE] THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    TRANS_TAC REAL_LE_TRANS `sum (1..N) (\k. inv(&k))` THEN CONJ_TAC THENL
     [MATCH_MP_TAC SUM_SUBSET_SIMPLE THEN
      REWRITE_TAC[FINITE_NUMSEG; SUBSET; IN_NUMSEG; IN_ELIM_THM;
                  REAL_LE_INV_EQ; REAL_POS] THEN
      X_GEN_TAC `r:num` THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
      REWRITE_TAC[ARITH_RULE `r <= N <=> r < N + 1`; GSYM REAL_OF_NUM_LT;
                  GSYM REAL_OF_NUM_ADD] THEN
      MP_TAC(SPECL [`&r`; `&1`; `&r`] REAL_LE_LMUL) THEN
      ASM_REWRITE_TAC[REAL_POS; REAL_OF_NUM_LE] THEN ASM_REAL_ARITH_TAC;
      MP_TAC(SPEC `N:num` HARMONIC_LE_LOG) THEN
      MP_TAC(SPECL [`&N`; `x:real`] LOG_MONO_LE_IMP) THEN
      ASM_SIMP_TAC[REAL_OF_NUM_LT; LE_1] THEN REAL_ARITH_TAC];
    SUBGOAL_THEN `L <= exp(&4 * q)` ASSUME_TAC THENL
     [UNDISCH_THEN `exp l = L` (SUBST1_TAC o SYM) THEN
      ASM_REWRITE_TAC[REAL_EXP_MONO_LE];
      ALL_TAC] THEN
    REWRITE_TAC[REAL_EXP_ADD] THEN
    MP_TAC(SPECL [`&2`; `exp(&1)`; `exp(&4 * q)`] REAL_LE_RMUL) THEN
    MP_TAC(SPEC `&4 * q` REAL_EXP_LE_X) THEN
    MP_TAC(SPEC `&1` REAL_EXP_LE_X) THEN ASM_REAL_ARITH_TAC]);;

(* ------------------------------------------------------------------------- *)
(* The Liouville function written out, lambda(n) = (-1)^Omega(n) with        *)
(* Omega(n) the sum of the exponents index p n over the primes p that        *)
(* divide n. It has the three properties, by the argument at the end of      *)
(* Extras/liouville_function.ml: Omega is additive on the positive numbers   *)
(* (LVF_EXPONENT_SUM_MUL); the exponents in 1 are 0 (INDEX_1); and the only  *)
(* prime that divides a prime p is p, with the exponent 1                    *)
(* (DIVIDES_PRIME_PRIME, INDEX_REFL).                                        *)
(* ------------------------------------------------------------------------- *)

let LIOUVILLE_FUNCTION_LITTLEWOOD = prove
 (`?C. !x. &3 <= x
           ==> abs(sum {n | 1 <= n /\ &n <= x}
                       (\n. -- &1 pow
                            (nsum {p | prime p /\ p divides n}
                                  (\p. index p n))))
               <= sqrt x * exp(C * log x / log(log x))`,
  X_CHOOSE_TAC `C:real` LWM_LIOUVILLE_MULTIPLICATIVE THEN
  EXISTS_TAC `C:real` THEN X_GEN_TAC `x:real` THEN DISCH_TAC THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN
  ASM_SIMP_TAC[LVF_EXPONENT_SUM_MUL; REAL_POW_ADD; INDEX_1; NSUM_0;
               real_pow] THEN
  X_GEN_TAC `p:num` THEN DISCH_TAC THEN
  SUBGOAL_THEN `{q | prime q /\ q divides p} = {p}` SUBST1_TAC THENL
   [ASM SET_TAC[DIVIDES_PRIME_PRIME]; ALL_TAC] THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP PRIME_GE_2) THEN
  ASM_SIMP_TAC[NSUM_SING; INDEX_REFL; ARITH_RULE `2 <= p ==> ~(p <= 1)`;
               REAL_POW_1]);;

prioritize_real();;
prioritize_num();;
