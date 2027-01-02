(* ========================================================================= *)
(* Littlewood's bounds for Dirichlet L-functions near and on the critical    *)
(* line, by the generalized Riemann hypothesis: for a non-principal          *)
(* character chi modulo q and y = q (|t| + 2), log |L(s, chi)| is            *)
(* O(log y / log log y) and L'/L(s, chi) is O(log y) for                     *)
(* Re s >= 1/2 + 2 / log log y, and                                          *)
(* |L(s, chi)| <= exp(C log y / log log y) on the critical line and in the   *)
(* closed half-plane Re s >= 1/2, with one constant C for all moduli.        *)
(*                                                                           *)
(*   GRH_LITTLEWOOD_NEAR_LINE                                                *)
(*     |- ?C. !q c s.                                                        *)
(*            dirichlet_character q c /\ ~(c = chi_0 q) /\                   *)
(*            &1 / &2 + &2 / log(log(&q * (abs(Im s) + &2))) <= Re s         *)
(*            ==> exp(--(C * log(&q * (abs(Im s) + &2)) /                    *)
(*                       log(log(&q * (abs(Im s) + &2)))))                   *)
(*                <= norm(dirichlet_lfunction q c s) /\                      *)
(*                norm(dirichlet_lfunction q c s)                            *)
(*                <= exp(C * log(&q * (abs(Im s) + &2)) /                    *)
(*                       log(log(&q * (abs(Im s) + &2))))                    *)
(*   GRH_LITTLEWOOD_LOGDERIV_NEAR_LINE                                       *)
(*     |- ?C. !q c s.                                                        *)
(*            dirichlet_character q c /\ ~(c = chi_0 q) /\                   *)
(*            &1 / &2 + &2 / log(log(&q * (abs(Im s) + &2))) <= Re s         *)
(*            ==> norm(complex_derivative (dirichlet_lfunction q c) s /      *)
(*                     dirichlet_lfunction q c s)                            *)
(*                <= C * log(&q * (abs(Im s) + &2))                          *)
(*   GRH_LITTLEWOOD_CRITICAL_LINE                                            *)
(*     |- ?C. !q c t.                                                        *)
(*            dirichlet_character q c /\ ~(c = chi_0 q)                      *)
(*            ==> norm(dirichlet_lfunction q c (Cx(&1 / &2) + ii * Cx t))    *)
(*                <= exp(C * log(&q * (abs t + &2)) /                        *)
(*                       log(log(&q * (abs t + &2))))                        *)
(*   GRH_LITTLEWOOD_HALFPLANE                                                *)
(*     |- ?C. !q c s.                                                        *)
(*            dirichlet_character q c /\ ~(c = chi_0 q) /\                   *)
(*            &1 / &2 <= Re s                                                *)
(*            ==> norm(dirichlet_lfunction q c s)                            *)
(*                <= exp(C * log(&q * (abs(Im s) + &2)) /                    *)
(*                       log(log(&q * (abs(Im s) + &2))))                    *)
(*                                                                           *)
(* In the usual notation, for a non-principal Dirichlet character chi modulo *)
(* q, s = sigma + i t with t real, and y = q (|t| + 2): there is a constant  *)
(* C such that for all sigma >= 1/2 + 2 / log log y                          *)
(*   exp(-C log y / log log y) <= |L(s, chi)| <= exp(C log y / log log y),   *)
(*   |L'(s, chi) / L(s, chi)| <= C log y,                                    *)
(* and there is a constant C such that for all sigma >= 1/2                  *)
(*   |L(s, chi)| <= exp(C log y / log log y),                                *)
(* in particular on the critical line. One constant serves all moduli, all   *)
(* characters and all heights, and it is only said to exist. For the zeta    *)
(* function, with log |t| in the place of log y, these are theorems of       *)
(* J. E. Littlewood under the Riemann hypothesis ("On the zeros of the       *)
(* Riemann zeta-function", Proceedings of the Cambridge Philosophical        *)
(* Society 22 (1924), 295-318); they are LITTLEWOOD_ZETA_NEAR_LINE,          *)
(* LITTLEWOOD_ZETA_LOGDERIV_NEAR_LINE, LITTLEWOOD_ZETA_CRITICAL_LINE and     *)
(* LITTLEWOOD_ZETA_HALFPLANE of Extras/littlewood_critical_line.ml. The      *)
(* forms for L(s, chi), with the modulus in the bound, are the classical     *)
(* extension: see H. L. Montgomery and R. C. Vaughan, Multiplicative number  *)
(* theory I, chapter 13. The four statements are consequences of the         *)
(* generalized Riemann hypothesis, which is a theorem of this repository for *)
(* every Dirichlet character (ERH_GRH_DIRICHLET_L_ZEROS of RH/grh_lfun.ml):  *)
(* so they have no hypothesis. In them:                                      *)
(*                                                                           *)
(* - dirichlet_character q c (100/dirichlet.ml of HOL Light) says that       *)
(*   c:num->complex is a Dirichlet character modulo q, and chi_0 q is the    *)
(*   principal character. A character other than chi_0 q exists only for     *)
(*   q >= 3 (GRH_LITTLEWOOD_MODULUS of Extras/littlewood_lfunctions.ml), so  *)
(*   that y >= 6 and the logarithm of the logarithm is positive everywhere:  *)
(*   log log 6 = 0.58.. .                                                    *)
(* - dirichlet_lfunction q c (Multivariate/zeta.ml) is the L-function of c   *)
(*   as a function on the whole plane. For a non-principal character it is   *)
(*   entire, and in the half-plane Re s > 0 it is the sum dseries c s of     *)
(*   the series of chi(n) / n^s                                              *)
(*   (HOLOMORPHIC_ON_DIRICHLET_LFUNCTION_NONPRINCIPAL and                    *)
(*   DIRICHLET_LFUNCTION_DSERIES of Sieve/lfun_continuation.ml).             *)
(*   complex_derivative (dirichlet_lfunction q c) s is its derivative at s.  *)
(* - log is the natural logarithm of a positive real number, Cx embeds the   *)
(*   real numbers in the complex numbers, ii is the imaginary unit and & the *)
(*   embedding of the natural numbers in the real numbers.                   *)
(* - The modulus and the height enter through the product y = q (|t| + 2)    *)
(*   only, and the statements hold for all real t, the small ones included:  *)
(*   L(s, chi) has no pole. The character need not be primitive: the bounds  *)
(*   have q, not the conductor.                                              *)
(* - The first two statements have no upper bound for Re s. Their condition  *)
(*   on Re s reaches into the critical strip only when log log y > 4, that   *)
(*   is for y > exp(exp 4), which is about 5 10^23; for smaller y it asks    *)
(*   for Re s > 1. The first says that log |L(s, chi)| is                    *)
(*   O(log y / log log y) there, without a logarithm of L(s, chi) in the     *)
(*   statement, and its lower bound says in particular that L(s, chi) has no *)
(*   zero there.                                                             *)
(* - The last two sharpen GRH_LINDELOF and GRH_LINDELOF_HALFPLANE of         *)
(*   Extras/lindelof_lfunctions.ml (y^e for every e > 0), and the second     *)
(*   sharpens GRH_LFUNCTION_LOGDERIV_BOUND of that file (a constant of the   *)
(*   size 1/d for sigma >= 1/2 + d) in the range near the line. For          *)
(*   Re s >= 1, GRH_LITTLEWOOD_LOGDERIV of Extras/littlewood_lfunctions.ml   *)
(*   has log log y in the place of log y.                                    *)
(* - The principal character is excluded: its L-function has the pole of     *)
(*   the zeta function at 1.                                                 *)
(* - What the classical theorems have beyond these is not proved here: the   *)
(*   exponent 2 - 2 sigma of log y in the bounds for L'/L and log L inside   *)
(*   the strip (the lemma that is used has 3/2 - sigma), and values of the   *)
(*   constants.                                                              *)
(*                                                                           *)
(* The route. The four theorems are cases of three lemmas of                 *)
(* Extras/littlewood_critical_line.ml, as the theorems of                    *)
(* Extras/littlewood_lfunctions.ml are cases of the lemmas of                *)
(* Extras/littlewood_line_one.ml. The lemmas are about an entire function f  *)
(* that is admissible with an exponent m and a constant K (vk_admissible m K *)
(* f of Extras/von_koch_zeta.ml: |f(s)| <= K (|s| + 1)^m for Re s >= 1/10,   *)
(* K >= 1, and |f(2 + i t)| >= 1/4), whose zeros in Re s > 0 have the real   *)
(* part 1/2, and for which e / (s - 1) - f'/f(s) is, for Re s > 1, the sum   *)
(* of a Dirichlet series with coefficients a(n), where |e| <= 1 and          *)
(* |a(n)| <= Lambda(n), Lambda being von Mangoldt's function. For every real *)
(* number L with (m + 1) log(K (|t| + 2)) + 2 <= L, and s = sigma + i t:     *)
(*                                                                           *)
(*   LWC_LOGDERIV_NEAR_LINE     |f'/f(s)| <= C L^(3/2 - sigma)               *)
(*                              for 1/2 + 2 / log L <= sigma <= 1;           *)
(*   LWC_MODULUS_NEAR_LINE      |f(s)| <= exp(C L / log L) |f(2 + i t)| and  *)
(*                              |f(2 + i t)| <= exp(C L / log L) |f(s)|      *)
(*                              for 1/2 + 2 / log L <= sigma <= 2;           *)
(*   LWC_CRITICAL_LINE_GENERAL  |f(s)| <= exp(C L / log L) |f(2 + i t)|      *)
(*                              for 1/2 <= sigma <= 2                        *)
(*                                                                           *)
(* (in the last two |t| >= 1 is asked unless e = 0), with constants C that   *)
(* are chosen before m, K, f, e and a. The zeta function is the case of the  *)
(* function (s - 1) zeta(s), with m = 2, K = 12 and e = 1. Here:             *)
(*                                                                           *)
(* - The L-function of a non-principal character chi modulo q is such a      *)
(*   function with m = 2, K = 11 q, e = 0 and a(n) = chi(n) Lambda(n)        *)
(*   (GRH_LFUNCTION_ADMISSIBLE and GCS_LFUNCTION_HYPOTHESES of               *)
(*   Extras/grh_character_sums.ml). As e = 0 there is no condition on t.     *)
(*   The lemmas are uniform in K: this is the uniformity in q.               *)
(* - The number L (LCL_HEIGHT). The lemmas ask for                           *)
(*   L >= 3 log(11 q (|t| + 2)) + 2 = 3 log(11 y) + 2. They are used with    *)
(*       L = 3 log(12 (y + 2)) + 2,                                          *)
(*   which is such a number, as 11 y <= 12 (y + 2). It is the number that    *)
(*   Extras/littlewood_critical_line.ml takes for the zeta function at the   *)
(*   height y, and what that file proves of it for a height of absolute      *)
(*   value at least 3 is used here as it stands, y being at least 6:         *)
(*   log y > 1, log log y > 0 and log y <= L <= 32 log y (LWC_ZETA_HEIGHT);  *)
(*   2 / log L <= 2 / log log y, so that the region of the first two         *)
(*   statements lies in that of the lemmas; and for every C, with            *)
(*   E = exp((32 |C| + log 16) log y / log log y),                           *)
(*       16 <= E  and  16 exp(C L / log L) <= E           (LWC_ZETA_EXP).    *)
(* - To the right: 1/4 <= |L(s, chi)| <= 7/4 for Re s >= 2                   *)
(*   (LFL_LFUNCTION_RIGHT of Extras/lindelof_lfunctions.ml).                 *)
(* - Near the line (GRH_LITTLEWOOD_NEAR_LINE). If Re s > 2, the bounds 1/4   *)
(*   and 7/4 lie between 1 / E and E. Otherwise, by LWC_MODULUS_NEAR_LINE,   *)
(*   each of |L(s, chi)| and |L(2 + i t, chi)| is at most exp(C L / log L)   *)
(*   times the other, the second lies between 1/4 and 7/4, and the           *)
(*   arithmetic of the two-sided bound (LW_SANDWICH of                       *)
(*   Extras/littlewood_line_one.ml) gives 1 / E <= |L(s, chi)| <= E.         *)
(* - L'/L (GRH_LITTLEWOOD_LOGDERIV_NEAR_LINE). For Re s <= 1 the bound of    *)
(*   LWC_LOGDERIV_NEAR_LINE is C L^(3/2 - sigma) <= |C| L <= 32 |C| log y.   *)
(*   For Re s >= 1, L'/L(s, chi) is O(log log y) by GRH_LITTLEWOOD_LOGDERIV, *)
(*   and 0 < log log y < log y.                                              *)
(* - The half-plane (GRH_LITTLEWOOD_HALFPLANE). If Re s > 2, then            *)
(*   |L(s, chi)| <= 7/4 <= E. Otherwise, by LWC_CRITICAL_LINE_GENERAL,       *)
(*   |L(s, chi)| <= exp(C L / log L) |L(2 + i t, chi)|                       *)
(*               <= (7/4) exp(C L / log L) <= E.                             *)
(*   The critical line (GRH_LITTLEWOOD_CRITICAL_LINE) is the case            *)
(*   Re s = 1/2.                                                             *)
(*                                                                           *)
(* The generalized Riemann hypothesis enters as the condition of the three   *)
(* lemmas on the zeros of f in the half-plane Re s > 0: for L(s, chi) this   *)
(* is GRH_LFUNCTION_ZERO_HALF of Extras/grh_character_sums.ml (from          *)
(* ERH_GRH_DIRICHLET_L_ZEROS), one of the statements that                    *)
(* GCS_LFUNCTION_HYPOTHESES collects; and it enters GRH_LITTLEWOOD_LOGDERIV  *)
(* in the same way.                                                          *)
(*                                                                           *)
(* Lemma:                                                                    *)
(*   LCL_HEIGHT   for q >= 3 and y = q (|t| + 2): |y| = y >= 3, and          *)
(*                3 log(11 q (|t| + 2)) + 2 <= 3 log(12 (y + 2)) + 2         *)
(*                                                                           *)
(* Needs: Extras/littlewood_lfunctions.ml (GRH_LITTLEWOOD_MODULUS,           *)
(* GRH_LITTLEWOOD_LOGDERIV), Extras/littlewood_critical_line.ml              *)
(* (LWC_LOGDERIV_NEAR_LINE, LWC_MODULUS_NEAR_LINE,                           *)
(* LWC_CRITICAL_LINE_GENERAL, LWC_ZETA_HEIGHT, LWC_ZETA_EXP),                *)
(* Extras/grh_character_sums.ml (GRH_LFUNCTION_ADMISSIBLE,                   *)
(* GCS_LFUNCTION_HYPOTHESES), Extras/lindelof_lfunctions.ml                  *)
(* (LFL_LFUNCTION_RIGHT) and Extras/littlewood_line_one.ml (LW_SANDWICH) of  *)
(* this repository. Of HOL Light: 100/dirichlet.ml (dirichlet_character,     *)
(* chi_0), Examples/mangoldt.ml (mangoldt), ANT/algmisc.ml                   *)
(* (REAL_LE_LMUL_ABS), Multivariate/zeta.ml (dirichlet_lfunction) and        *)
(* Multivariate/transcendentals.ml (LOG_MONO_LE_IMP, LOG_LT_X,               *)
(* RPOW_MONO_LE, RPOW_POS_LE, RPOW_POW) with the files below it (the         *)
(* complex numbers, COMPLEX_EXPAND). All of them are read by the two files   *)
(* that are needed first.                                                    *)
(* Priority: real.                                                           *)
(* ========================================================================= *)

type_invention_error := false;;
needs "Extras/littlewood_lfunctions.ml";;
type_invention_error := false;;
needs "Extras/littlewood_critical_line.ml";;
type_invention_error := false;;
needs "Extras/grh_character_sums.ml";;
type_invention_error := false;;
needs "Extras/lindelof_lfunctions.ml";;
type_invention_error := false;;
needs "Extras/littlewood_line_one.ml";;
type_invention_error := false;;
needs "Multivariate/transcendentals.ml";;
type_invention_error := false;;
needs "Multivariate/zeta.ml";;
type_invention_error := false;;
needs "Examples/mangoldt.ml";;
type_invention_error := false;;
needs "100/dirichlet.ml";;
type_invention_error := false;;
needs "ANT/algmisc.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* The number L of the lemmas. Let q >= 3 and y = q (|t| + 2). Then          *)
(* y >= 3 * 2 (REAL_LE_MUL2), so that |y| = y >= 3: the lemmas               *)
(* LWC_ZETA_HEIGHT and LWC_ZETA_EXP of Extras/littlewood_critical_line.ml,   *)
(* which are about a height of absolute value at least 3, can be used at y.  *)
(* And 0 < 11 q (|t| + 2) = 11 y <= 12 (y + 2), so that (LOG_MONO_LE_IMP)    *)
(*     3 log(11 q (|t| + 2)) + 2 <= 3 log(12 (y + 2)) + 2:                   *)
(* the right side is a number L that the lemmas for the admissible functions *)
(* take for m = 2 and K = 11 q at the height t.                              *)
(* ------------------------------------------------------------------------- *)

let LCL_HEIGHT = prove
 (`!q t. 3 <= q
         ==> abs(&q * (abs t + &2)) = &q * (abs t + &2) /\
             &3 <= &q * (abs t + &2) /\
             (&2 + &1) * log((&11 * &q) * (abs t + &2)) + &2
             <= (&2 + &1) * log(&12 * (&q * (abs t + &2) + &2)) + &2`,
  REPEAT GEN_TAC THEN REWRITE_TAC[GSYM REAL_OF_NUM_LE] THEN DISCH_TAC THEN
  MP_TAC(SPECL [`&3`; `&q`; `&2`; `abs t + &2`] REAL_LE_MUL2) THEN
  ANTS_TAC THENL [ASM_REAL_ARITH_TAC; DISCH_TAC] THEN
  REPEAT CONJ_TAC THENL
   [ASM_REAL_ARITH_TAC; ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  REWRITE_TAC[REAL_LE_RADD] THEN MATCH_MP_TAC REAL_LE_LMUL THEN
  CONJ_TAC THENL [REAL_ARITH_TAC; ALL_TAC] THEN
  MATCH_MP_TAC LOG_MONO_LE_IMP THEN ASM_REAL_ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* L(s, chi) near the critical line. Let t = Im s, y = q (|t| + 2),          *)
(* Re s >= 1/2 + 2 / log log y, L = 3 log(12 (y + 2)) + 2, C the constant of *)
(* LWC_MODULUS_NEAR_LINE and E = exp((32 |C| + log 16) log y / log log y),   *)
(* so that 16 <= E, 16 exp(C L / log L) <= E and                             *)
(* 2 / log L <= 2 / log log y (LWC_ZETA_EXP at y). If Re s > 2, then         *)
(* 1/4 <= |L(s, chi)| <= 7/4 (LFL_LFUNCTION_RIGHT). Otherwise                *)
(* 1/2 + 2 / log L <= Re s <= 2, and LWC_MODULUS_NEAR_LINE for               *)
(* f = dirichlet_lfunction q c, m = 2, K = 11 q, e = 0 and the sequence      *)
(* c(n) mangoldt(n) (GRH_LFUNCTION_ADMISSIBLE, GCS_LFUNCTION_HYPOTHESES)     *)
(* gives, with p = exp(C L / log L), z = |L(s, chi)| and                     *)
(* n = |L(2 + i t, chi)|,                                                    *)
(*     z <= p n  and  n <= p z,                                              *)
(* where 1/4 <= n <= 7/4. LW_SANDWICH of Extras/littlewood_line_one.ml, with *)
(* 1 for its first variable and r = E / 8 >= p, gives 1 / E <= z <= E.       *)
(* ------------------------------------------------------------------------- *)

let GRH_LITTLEWOOD_NEAR_LINE = prove
 (`?C. !q c s.
         dirichlet_character q c /\ ~(c = chi_0 q) /\
         &1 / &2 + &2 / log(log(&q * (abs(Im s) + &2))) <= Re s
         ==> exp(--(C * log(&q * (abs(Im s) + &2)) /
                    log(log(&q * (abs(Im s) + &2)))))
             <= norm(dirichlet_lfunction q c s) /\
             norm(dirichlet_lfunction q c s)
             <= exp(C * log(&q * (abs(Im s) + &2)) /
                    log(log(&q * (abs(Im s) + &2))))`,
  X_CHOOSE_THEN `C:real` (LABEL_TAC "mod") LWC_MODULUS_NEAR_LINE THEN
  EXISTS_TAC `&32 * abs C + log(&16)` THEN
  MAP_EVERY X_GEN_TAC [`q:num`; `c:num->complex`; `s:complex`] THEN
  STRIP_TAC THEN
  MP_TAC(SPECL [`q:num`; `Im s`] LCL_HEIGHT) THEN
  ANTS_TAC THENL [ASM_MESON_TAC[GRH_LITTLEWOOD_MODULUS]; STRIP_TAC] THEN
  MP_TAC(SPECL [`C:real`; `&q * (abs(Im s) + &2)`] LWC_ZETA_EXP) THEN
  ASM_REWRITE_TAC[REAL_EXP_NEG] THEN
  MAP_EVERY ABBREV_TAC
   [`L = (&2 + &1) * log(&12 * (&q * (abs(Im s) + &2) + &2)) + &2`;
    `E = exp((&32 * abs C + log(&16)) * log(&q * (abs(Im s) + &2)) /
             log(log(&q * (abs(Im s) + &2))))`] THEN
  STRIP_TAC THEN
  ASM_CASES_TAC `Re s <= &2` THENL
   [ALL_TAC;
    MP_TAC(SPECL [`q:num`; `c:num->complex`; `s:complex`]
      LFL_LFUNCTION_RIGHT) THEN
    ASM_REWRITE_TAC[] THEN
    MP_TAC(SPECL [`&16`; `E:real`] REAL_LE_INV2) THEN
    CONV_TAC REAL_RAT_REDUCE_CONV THEN ASM_REAL_ARITH_TAC] THEN
  REMOVE_THEN "mod" (MP_TAC o SPECL
   [`2`; `&11 * &q`; `dirichlet_lfunction q c`; `&0`;
    `\n. (c:num->complex) n * Cx(mangoldt n)`; `Im s`; `Re s`; `L:real`]) THEN
  ASM_SIMP_TAC[GRH_LFUNCTION_ADMISSIBLE; GCS_LFUNCTION_HYPOTHESES;
               GSYM COMPLEX_EXPAND] THEN
  ANTS_TAC THENL [ASM_REAL_ARITH_TAC; STRIP_TAC] THEN
  MP_TAC(SPECL [`q:num`; `c:num->complex`; `Cx(&2) + ii * Cx(Im s)`]
    LFL_LFUNCTION_RIGHT) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[RE_ADD; RE_CX; RE_MUL_II; IM_CX] THEN REAL_ARITH_TAC;
    STRIP_TAC] THEN
  MP_TAC(SPECL
   [`&1`; `norm(dirichlet_lfunction q c s)`;
    `norm(dirichlet_lfunction q c (Cx(&2) + ii * Cx(Im s)))`;
    `exp(C * L / log L)`; `E / &8`] LW_SANDWICH) THEN
  REWRITE_TAC[REAL_ARITH `&8 * E / &8 = E`; REAL_MUL_LID] THEN
  DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[REAL_EXP_POS_LT] THEN
  ASM_REAL_ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* The logarithmic derivative of L(s, chi) near the critical line. Let       *)
(* t = Im s, y = q (|t| + 2), u = log y, Re s >= 1/2 + 2 / log u and         *)
(* L = 3 log(12 (y + 2)) + 2, so that 1 < u <= L <= 32 u, log u > 0          *)
(* (LWC_ZETA_HEIGHT at y) and 0 < 2 / log L <= 2 / log u (LWC_ZETA_EXP). If  *)
(* Re s >= 1, then |L'/L(s, chi)| <= C2 log u <= |C2| u                      *)
(* (GRH_LITTLEWOOD_LOGDERIV of Extras/littlewood_lfunctions.ml; LOG_LT_X).   *)
(* Otherwise 1/2 + 2 / log L <= Re s <= 1, and LWC_LOGDERIV_NEAR_LINE for    *)
(* f = dirichlet_lfunction q c, m = 2, K = 11 q, e = 0 and the sequence      *)
(* c(n) mangoldt(n) gives                                                    *)
(*     |L'/L(s, chi)| <= C1 L^(3/2 - Re s) <= |C1| (32 u),                   *)
(* as 0 <= L^(3/2 - Re s) <= L <= 32 u (L >= 1 and 3/2 - Re s <= 1). The     *)
(* constants may be negative: c x <= |c| y for 0 <= x <= y                   *)
(* (REAL_LE_LMUL_ABS of ANT/algmisc.ml).                                     *)
(* ------------------------------------------------------------------------- *)

let GRH_LITTLEWOOD_LOGDERIV_NEAR_LINE = prove
 (`?C. !q c s.
         dirichlet_character q c /\ ~(c = chi_0 q) /\
         &1 / &2 + &2 / log(log(&q * (abs(Im s) + &2))) <= Re s
         ==> norm(complex_derivative (dirichlet_lfunction q c) s /
                  dirichlet_lfunction q c s)
             <= C * log(&q * (abs(Im s) + &2))`,
  X_CHOOSE_THEN `C1:real` (LABEL_TAC "near") LWC_LOGDERIV_NEAR_LINE THEN
  X_CHOOSE_THEN `C2:real` (LABEL_TAC "right") GRH_LITTLEWOOD_LOGDERIV THEN
  EXISTS_TAC `&32 * abs C1 + abs C2` THEN
  MAP_EVERY X_GEN_TAC [`q:num`; `c:num->complex`; `s:complex`] THEN
  STRIP_TAC THEN
  MP_TAC(SPECL [`q:num`; `Im s`] LCL_HEIGHT) THEN
  ANTS_TAC THENL [ASM_MESON_TAC[GRH_LITTLEWOOD_MODULUS]; STRIP_TAC] THEN
  MP_TAC(SPEC `&q * (abs(Im s) + &2)` LWC_ZETA_HEIGHT) THEN
  MP_TAC(SPECL [`C1:real`; `&q * (abs(Im s) + &2)`] LWC_ZETA_EXP) THEN
  ASM_REWRITE_TAC[] THEN
  MAP_EVERY ABBREV_TAC
   [`L = (&2 + &1) * log(&12 * (&q * (abs(Im s) + &2) + &2)) + &2`;
    `u = log(&q * (abs(Im s) + &2))`] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (ASSUME_TAC o CONJUNCT1)) THEN
  STRIP_TAC THEN
  MP_TAC(SPECL [`abs C1`; `u:real`] REAL_LE_MUL) THEN
  MP_TAC(SPECL [`abs C2`; `u:real`] REAL_LE_MUL) THEN
  REPEAT(ANTS_TAC THENL [ASM_REAL_ARITH_TAC; DISCH_TAC]) THEN
  ASM_CASES_TAC `&1 <= Re s` THENL
   [REMOVE_THEN "right" (MP_TAC o SPECL
     [`q:num`; `c:num->complex`; `s:complex`]) THEN
    ASM_REWRITE_TAC[] THEN
    MP_TAC(SPEC `u:real` LOG_LT_X) THEN
    MP_TAC(SPECL [`C2:real`; `log u`; `u:real`] REAL_LE_LMUL_ABS) THEN
    ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  REMOVE_THEN "near" (MP_TAC o SPECL
   [`2`; `&11 * &q`; `dirichlet_lfunction q c`; `&0`;
    `\n. (c:num->complex) n * Cx(mangoldt n)`; `s:complex`; `L:real`]) THEN
  ASM_SIMP_TAC[GRH_LFUNCTION_ADMISSIBLE; GCS_LFUNCTION_HYPOTHESES] THEN
  ANTS_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  MP_TAC(SPECL [`&3 / &2 - Re s`; `&1`; `L:real`] RPOW_MONO_LE) THEN
  REWRITE_TAC[RPOW_POW; REAL_POW_1] THEN
  ANTS_TAC THENL [ASM_REAL_ARITH_TAC; DISCH_TAC] THEN
  MP_TAC(SPECL [`L:real`; `&3 / &2 - Re s`] RPOW_POS_LE) THEN
  ANTS_TAC THENL [ASM_REAL_ARITH_TAC; DISCH_TAC] THEN
  MP_TAC(SPECL [`C1:real`; `L rpow (&3 / &2 - Re s)`; `&32 * u`]
    REAL_LE_LMUL_ABS) THEN
  ASM_REAL_ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* L(s, chi) in the closed half-plane Re s >= 1/2. Let t = Im s,             *)
(* y = q (|t| + 2), L = 3 log(12 (y + 2)) + 2, C the constant of             *)
(* LWC_CRITICAL_LINE_GENERAL, p = exp(C L / log L) and                       *)
(* E = exp((32 |C| + log 16) log y / log log y), so that 16 p <= E and       *)
(* 16 <= E (LWC_ZETA_EXP at y). If Re s > 2, then |L(s, chi)| <= 7/4         *)
(* (LFL_LFUNCTION_RIGHT). Otherwise LWC_CRITICAL_LINE_GENERAL for            *)
(* f = dirichlet_lfunction q c, m = 2, K = 11 q, e = 0 and the sequence      *)
(* c(n) mangoldt(n) gives                                                    *)
(*     |L(s, chi)| <= p |L(2 + i t, chi)| <= (7/4) p.                        *)
(* The critical line is the case Re s = 1/2.                                 *)
(* ------------------------------------------------------------------------- *)

let GRH_LITTLEWOOD_HALFPLANE = prove
 (`?C. !q c s.
         dirichlet_character q c /\ ~(c = chi_0 q) /\ &1 / &2 <= Re s
         ==> norm(dirichlet_lfunction q c s)
             <= exp(C * log(&q * (abs(Im s) + &2)) /
                    log(log(&q * (abs(Im s) + &2))))`,
  X_CHOOSE_THEN `C:real` (LABEL_TAC "crit") LWC_CRITICAL_LINE_GENERAL THEN
  EXISTS_TAC `&32 * abs C + log(&16)` THEN
  MAP_EVERY X_GEN_TAC [`q:num`; `c:num->complex`; `s:complex`] THEN
  STRIP_TAC THEN
  MP_TAC(SPECL [`q:num`; `Im s`] LCL_HEIGHT) THEN
  ANTS_TAC THENL [ASM_MESON_TAC[GRH_LITTLEWOOD_MODULUS]; STRIP_TAC] THEN
  MP_TAC(SPECL [`C:real`; `&q * (abs(Im s) + &2)`] LWC_ZETA_EXP) THEN
  ASM_REWRITE_TAC[] THEN
  MAP_EVERY ABBREV_TAC
   [`L = (&2 + &1) * log(&12 * (&q * (abs(Im s) + &2) + &2)) + &2`;
    `E = exp((&32 * abs C + log(&16)) * log(&q * (abs(Im s) + &2)) /
             log(log(&q * (abs(Im s) + &2))))`] THEN
  STRIP_TAC THEN
  ASM_CASES_TAC `Re s <= &2` THENL
   [ALL_TAC;
    MP_TAC(SPECL [`q:num`; `c:num->complex`; `s:complex`]
      LFL_LFUNCTION_RIGHT) THEN
    ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC] THEN
  REMOVE_THEN "crit" (MP_TAC o SPECL
   [`2`; `&11 * &q`; `dirichlet_lfunction q c`; `&0`;
    `\n. (c:num->complex) n * Cx(mangoldt n)`; `Im s`; `Re s`; `L:real`]) THEN
  ASM_SIMP_TAC[GRH_LFUNCTION_ADMISSIBLE; GCS_LFUNCTION_HYPOTHESES;
               GSYM COMPLEX_EXPAND] THEN
  MP_TAC(SPECL [`q:num`; `c:num->complex`; `Cx(&2) + ii * Cx(Im s)`]
    LFL_LFUNCTION_RIGHT) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[RE_ADD; RE_CX; RE_MUL_II; IM_CX] THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(SPECL
   [`exp(C * L / log L)`;
    `norm(dirichlet_lfunction q c (Cx(&2) + ii * Cx(Im s)))`; `&7 / &4`]
   REAL_LE_LMUL) THEN
  MP_TAC(SPEC `C * L / log L` REAL_EXP_POS_LE) THEN ASM_REAL_ARITH_TAC);;

let GRH_LITTLEWOOD_CRITICAL_LINE = prove
 (`?C. !q c t.
         dirichlet_character q c /\ ~(c = chi_0 q)
         ==> norm(dirichlet_lfunction q c (Cx(&1 / &2) + ii * Cx t))
             <= exp(C * log(&q * (abs t + &2)) /
                    log(log(&q * (abs t + &2))))`,
  X_CHOOSE_TAC `C:real` GRH_LITTLEWOOD_HALFPLANE THEN
  EXISTS_TAC `C:real` THEN
  MAP_EVERY X_GEN_TAC [`q:num`; `c:num->complex`; `t:real`] THEN
  STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPECL
   [`q:num`; `c:num->complex`; `Cx(&1 / &2) + ii * Cx t`]) THEN
  ASM_REWRITE_TAC[RE_ADD; IM_ADD; RE_CX; IM_CX; RE_MUL_II; IM_MUL_II;
                  REAL_NEG_0; REAL_ADD_RID; REAL_ADD_LID; REAL_LE_REFL]);;

prioritize_real();;
prioritize_num();;
