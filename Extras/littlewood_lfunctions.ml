(* ========================================================================= *)
(* Littlewood's bounds for Dirichlet L-functions on the line 1, by the       *)
(* generalized Riemann hypothesis: for a non-principal character chi modulo  *)
(* q, L(1, chi) and 1 / L(1, chi) are O(log log q); on the whole line,       *)
(* L(1 + i t, chi) and 1 / L(1 + i t, chi) are O(log log(q (|t| + 2))); and  *)
(* L'/L(s, chi) = O(log log(q (|t| + 2))) in the closed half-plane           *)
(* Re s >= 1.                                                                *)
(*                                                                           *)
(*   GRH_LITTLEWOOD_AT_1                                                     *)
(*     |- ?C. &0 < C /\                                                      *)
(*            !q c. dirichlet_character q c /\ ~(c = chi_0 q)                *)
(*                  ==> inv(C * log(log(&q)))                                *)
(*                      <= norm(dirichlet_lfunction q c (Cx(&1))) /\         *)
(*                      norm(dirichlet_lfunction q c (Cx(&1)))               *)
(*                      <= C * log(log(&q))                                  *)
(*   GRH_LITTLEWOOD_LINE_1                                                   *)
(*     |- ?C. &0 < C /\                                                      *)
(*            !q c t. dirichlet_character q c /\ ~(c = chi_0 q)              *)
(*                    ==> inv(C * log(log(&q * (abs t + &2))))               *)
(*                        <= norm(dirichlet_lfunction q c                    *)
(*                                  (Cx(&1) + ii * Cx t)) /\                 *)
(*                        norm(dirichlet_lfunction q c                       *)
(*                               (Cx(&1) + ii * Cx t))                       *)
(*                        <= C * log(log(&q * (abs t + &2)))                 *)
(*   GRH_LITTLEWOOD_LOGDERIV                                                 *)
(*     |- ?C. !q c s. dirichlet_character q c /\ ~(c = chi_0 q) /\           *)
(*                    &1 <= Re s                                             *)
(*                    ==> norm(complex_derivative                            *)
(*                               (dirichlet_lfunction q c) s /               *)
(*                             dirichlet_lfunction q c s)                    *)
(*                        <= C * log(log(&q * (abs(Im s) + &2)))             *)
(*                                                                           *)
(* In the usual notation, for a non-principal Dirichlet character chi modulo *)
(* q, real t and s = sigma + i t:                                            *)
(*                                                                           *)
(*   1 / (C log log q) <= |L(1, chi)| <= C log log q,                        *)
(*   1 / (C log log(q (|t| + 2))) <= |L(1 + i t, chi)|                       *)
(*                                <= C log log(q (|t| + 2)),                 *)
(*   L'(s, chi) / L(s, chi) = O(log log(q (|t| + 2)))                        *)
(*                                              uniformly in sigma >= 1,     *)
(*                                                                           *)
(* with constants that depend on nothing: not on q, on chi or on t. Bounds   *)
(* of this kind for L(1, chi) are due to J. E. Littlewood ("On the           *)
(* class-number of the corpus P(sqrt(-k))", Proceedings of the London        *)
(* Mathematical Society 27, 1928), under the hypothesis; for estimates of    *)
(* L-functions under the hypothesis see also H. L. Montgomery and            *)
(* R. C. Vaughan, Multiplicative number theory I, chapter 13. The classical  *)
(* theorems have explicit constants in front of log log q as q grows:        *)
(* 2 exp(gamma) for |L(1, chi)| and 12 exp(gamma) / pi^2 for its inverse,    *)
(* gamma being Euler's constant. These constants are not proved here: the    *)
(* statements say that some constant C serves, and nothing about its size.   *)
(* The first statement is sharper than GRH_LFUNCTION_AT_1_BOUNDS of          *)
(* Extras/lindelof_lfunctions.ml, which has log q in the place of            *)
(* log log q. For the zeta function the statements of this kind are          *)
(* LITTLEWOOD_ZETA_LINE_1 and LITTLEWOOD_ZETA_LOGDERIV of                    *)
(* Extras/littlewood_line_one.ml. The three statements are consequences of   *)
(* the generalized Riemann hypothesis, which is a theorem of this repository *)
(* for every Dirichlet character (ERH_GRH_DIRICHLET_L_ZEROS of               *)
(* RH/grh_lfun.ml): so they have no hypothesis. In them:                     *)
(*                                                                           *)
(* - dirichlet_character q c (100/dirichlet.ml of HOL Light) says that       *)
(*   c:num->complex is a Dirichlet character modulo q, and chi_0 q is the    *)
(*   principal character. A character other than chi_0 q exists only for     *)
(*   q >= 3 (GRH_LITTLEWOOD_MODULUS below), so that the logarithms of        *)
(*   logarithms are positive: log log 3 = 0.094.. in the first statement,    *)
(*   and q (|t| + 2) >= 6, log log 6 = 0.58.. in the other two.              *)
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
(* - The modulus and the height enter through the product q (|t| + 2) only,  *)
(*   and the statements hold for all real t, the small ones included:        *)
(*   L(s, chi) has no pole. In the third statement there is no upper bound   *)
(*   for Re s. The character need not be primitive: the bounds have q, not   *)
(*   the conductor.                                                          *)
(* - The second statement says in particular that L(s, chi) has no zero on   *)
(*   the line Re s = 1 (the inverse of a positive number is positive); that  *)
(*   much is known without a hypothesis.                                     *)
(* - The principal character is excluded: its L-function has the pole of     *)
(*   the zeta function at 1.                                                 *)
(*                                                                           *)
(* The route. The three theorems are cases of the two general theorems of    *)
(* Extras/littlewood_line_one.ml. These are about an entire function f that  *)
(* is admissible with an exponent m and a constant K (vk_admissible m K f    *)
(* of Extras/von_koch_zeta.ml: |f(s)| <= K (|s| + 1)^m for Re s >= 1/10,     *)
(* K >= 1, and |f(2 + i t)| >= 1/4), whose zeros in Re s > 0 have the real   *)
(* part 1/2, and for which e / (s - 1) - f'/f(s) is, for Re s > 1, the sum   *)
(* of a Dirichlet series with coefficients a(n), where |e| <= 1 and          *)
(* |a(n)| <= Lambda(n), Lambda being von Mangoldt's function. With           *)
(* X = log K + (m + 1) log(|t| + 2):                                         *)
(*                                                                           *)
(*   LW_LOGDERIV_GENERAL   |e / (s - 1) - f'/f(s)| <= C log(X + 2)           *)
(*                         for Re s >= 1, t = Im s (and |t| >= 1 unless      *)
(*                         e = 0);                                           *)
(*   LW_LINE_ONE_GENERAL   |f(1 + i t)| <= C log(X + 2) |f(2 + i t)| and     *)
(*                         |f(2 + i t)| <= C log(X + 2) |f(1 + i t)|         *)
(*                         (and |t| >= 1 unless e = 0),                      *)
(*                                                                           *)
(* with constants C that depend on nothing. The zeta function is the case    *)
(* of the function (s - 1) zeta(s), with e = 1. Here:                        *)
(*                                                                           *)
(* - The L-function of a non-principal character chi modulo q is such a      *)
(*   function with m = 2, K = 11 q, e = 0 and a(n) = chi(n) Lambda(n)        *)
(*   (GRH_LFUNCTION_ADMISSIBLE, GRH_LFUNCTION_ZERO_HALF and                  *)
(*   GRH_LFUNCTION_LOGDERIV of Extras/grh_character_sums.ml, collected in    *)
(*   GCS_LFUNCTION_HYPOTHESES there). As e = 0 there is no condition on t.   *)
(*   The general theorems are uniform in K: this is the uniformity in q.     *)
(* - The logarithm (GRH_LITTLEWOOD_LOG_SCALE). For these m and K,            *)
(*   X + 2 = log(11 q) + 3 log(|t| + 2) + 2, and with                        *)
(*   w = log(q (|t| + 2)) >= log 6 > 1.79 one has X + 2 <= w^5, as           *)
(*   log(11 q) <= 5 log q (GCS_LOG_SCALE of Extras/grh_character_sums.ml).   *)
(*   So log(X + 2) <= 5 log w, and log w > 0. And log(X + 2) >= 1/2          *)
(*   (LW_LOG_BOUNDS of Extras/littlewood_line_one.ml).                       *)
(* - The logarithmic derivative (GRH_LITTLEWOOD_LOGDERIV): the first general *)
(*   theorem, in which the term 0 / (s - 1) is 0. Its constant C may be      *)
(*   negative; the constant here is 5 |C|.                                   *)
(* - The line 1 (GRH_LITTLEWOOD_LINE_1): the second general theorem, with    *)
(*   1/4 <= |L(2 + i t, chi)| <= 7/4 (LFL_LFUNCTION_RIGHT of                 *)
(*   Extras/lindelof_lfunctions.ml). With p = C log(X + 2) and               *)
(*   l = log log(q (|t| + 2)), so that 0 < p <= 5 C l,                       *)
(*       |L(1 + i t, chi)| <= p |L(2 + i t, chi)|,                           *)
(*       |L(2 + i t, chi)| <= p |L(1 + i t, chi)|,                           *)
(*   and the arithmetic of the two-sided bound (LW_SANDWICH of               *)
(*   Extras/littlewood_line_one.ml, which serves the zeta function there)    *)
(*   gives 1 / (40 C l) <= |L(1 + i t, chi)| <= 40 C l.                      *)
(* - The point 1 (GRH_LITTLEWOOD_AT_1): the case t = 0 of the line, where    *)
(*   the bounds have log log(2 q), and log log(2 q) <= 7 log log q           *)
(*   (GRH_LITTLEWOOD_LOG_AT_1).                                              *)
(*                                                                           *)
(* The generalized Riemann hypothesis enters as the condition of the two     *)
(* general theorems on the zeros of f in the half-plane Re s > 0: for        *)
(* L(s, chi) this is GRH_LFUNCTION_ZERO_HALF, one of the statements that     *)
(* GCS_LFUNCTION_HYPOTHESES collects.                                        *)
(*                                                                           *)
(* Lemmas:                                                                   *)
(*   GRH_LITTLEWOOD_MODULUS    a character that is not principal has a       *)
(*                             modulus q >= 3                                *)
(*   GRH_LITTLEWOOD_LOG_SCALE  for q >= 3: log log(q (|t| + 2)) > 0, and     *)
(*                             log(log(11 q) + 3 log(|t| + 2) + 2)           *)
(*                               <= 5 log log(q (|t| + 2))                   *)
(*   GRH_LITTLEWOOD_LOG_AT_1   for q >= 3:                                   *)
(*                             0 < log log q <= log log(2 q) <= 7 log log q  *)
(*                                                                           *)
(* Needs: Extras/grh_character_sums.ml (GRH_LFUNCTION_ADMISSIBLE,            *)
(* GCS_LFUNCTION_HYPOTHESES, GCS_LOG_SCALE), Extras/lindelof_lfunctions.ml   *)
(* (LFL_LFUNCTION_RIGHT) and Extras/littlewood_line_one.ml                   *)
(* (LW_LOGDERIV_GENERAL, LW_LINE_ONE_GENERAL, LW_LOG_BOUNDS, LW_SANDWICH) of *)
(* this repository. Of HOL Light: 100/dirichlet.ml (dirichlet_character,     *)
(* chi_0, DIRICHLET_CHARACTER_NONPRINCIPAL_NONTRIVIAL,                       *)
(* DIRICHLET_CHARACTER_EQ_PRINCIPAL, DIRICHLET_CHARACTER_CONG,               *)
(* DIRICHLET_CHARACTER_EQ_1), Library/prime.ml (COPRIME_2), Sieve/nt.ml      *)
(* (LOG_2_LOWER, LOG_2_UPPER, LOG_3_LOWER), ANT/algmisc.ml                   *)
(* (REAL_LE_LMUL_ABS), Examples/mangoldt.ml (mangoldt), Multivariate/zeta.ml *)
(* (dirichlet_lfunction) and Multivariate/transcendentals.ml (LOG_MUL,       *)
(* LOG_POW, LOG_POS_LT, LOG_MONO_LE_IMP) with the files below it (the        *)
(* complex numbers). All of them are read by the three files that are        *)
(* needed first.                                                             *)
(* Priority: real.                                                           *)
(* ========================================================================= *)

type_invention_error := false;;
needs "Extras/grh_character_sums.ml";;
type_invention_error := false;;
needs "Extras/lindelof_lfunctions.ml";;
type_invention_error := false;;
needs "Extras/littlewood_line_one.ml";;
type_invention_error := false;;
needs "Library/prime.ml";;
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
type_invention_error := false;;
needs "Sieve/nt.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* GRH_LITTLEWOOD_MODULUS: a Dirichlet character that is not principal has a *)
(* modulus q >= 3. The moduli 0 and 1 have the principal character only      *)
(* (DIRICHLET_CHARACTER_NONPRINCIPAL_NONTRIVIAL). A number n prime to 2 is   *)
(* odd (COPRIME_2), that is, congruent to 1 modulo 2; so a character c       *)
(* modulo 2 has c(n) = c(1) = 1 at these n (DIRICHLET_CHARACTER_CONG,        *)
(* DIRICHLET_CHARACTER_EQ_1), and is the principal one                       *)
(* (DIRICHLET_CHARACTER_EQ_PRINCIPAL).                                       *)
(* ------------------------------------------------------------------------- *)

let GRH_LITTLEWOOD_MODULUS = prove
 (`!q c. dirichlet_character q c /\ ~(c = chi_0 q) ==> 3 <= q`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`q:num`; `c:num->complex`]
    DIRICHLET_CHARACTER_NONPRINCIPAL_NONTRIVIAL) THEN
  ASM_REWRITE_TAC[] THEN
  ASM_CASES_TAC `q = 2` THENL
   [FIRST_X_ASSUM SUBST_ALL_TAC; ASM_ARITH_TAC] THEN
  UNDISCH_TAC `~(c = chi_0 2)` THEN
  ASM_SIMP_TAC[DIRICHLET_CHARACTER_EQ_PRINCIPAL] THEN
  SUBGOAL_THEN `!n. coprime(n,2) ==> (n == 1) (mod 2)` MP_TAC THENL
   [REWRITE_TAC[COPRIME_2; CONG; ODD_MOD] THEN CONV_TAC NUM_REDUCE_CONV THEN
    REWRITE_TAC[];
    ASM_MESON_TAC[DIRICHLET_CHARACTER_CONG; DIRICHLET_CHARACTER_EQ_1]]);;

(* ------------------------------------------------------------------------- *)
(* The logarithms. Let q >= 3, u = log q and v = log(|t| + 2), so that       *)
(* u >= log 3 >= 1.0986 and v >= log 2 >= 0.6931 (LOG_3_LOWER, LOG_2_LOWER   *)
(* of Sieve/nt.ml), and let w = u + v = log(q (|t| + 2)) >= 1.79.            *)
(*                                                                           *)
(* GRH_LITTLEWOOD_LOG_SCALE: the bounds of the two general theorems for      *)
(* m = 2 and K = 11 q have the logarithm of                                  *)
(*     log(11 q) + 3 v + 2 <= 5 u + 3 v + 2 <= 1.79^4 w <= w^5,              *)
(* as 0 <= log(11 q) <= 5 u (GCS_LOG_SCALE of Extras/grh_character_sums.ml:  *)
(* 11 <= 2^4 and q >= 2) and 1.79^4 >= 10. This number is positive. So its   *)
(* logarithm is at most 5 log w; and log w > 0.                              *)
(* GRH_LITTLEWOOD_LOG_AT_1: u <= u + log 2 <= 1.0986^6 u <= u^7, as          *)
(* log 2 <= 0.6932 <= 0.75 u (LOG_2_UPPER) and 1.0986^6 >= 1.75. So          *)
(* 0 < log u <= log(u + log 2) <= 7 log u, where u + log 2 = log(2 q).       *)
(* ------------------------------------------------------------------------- *)

let GRH_LITTLEWOOD_LOG_SCALE = prove
 (`!q t. 3 <= q
         ==> &0 < log(log(&q * (abs t + &2))) /\
             log(log(&11 * &q) + (&2 + &1) * log(abs t + &2) + &2)
             <= &5 * log(log(&q * (abs t + &2)))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[GSYM REAL_OF_NUM_LE] THEN DISCH_TAC THEN
  SUBGOAL_THEN `log(&q * (abs t + &2)) = log(&q) + log(abs t + &2)`
  SUBST1_TAC THENL
   [MATCH_MP_TAC LOG_MUL THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `log(&3) <= log(&q) /\ log(&2) <= log(abs t + &2)`
  MP_TAC THENL
   [CONJ_TAC THEN MATCH_MP_TAC LOG_MONO_LE_IMP THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(SPECL [`4`; `&11`; `&q`] GCS_LOG_SCALE) THEN
  CONV_TAC NUM_REDUCE_CONV THEN CONV_TAC REAL_RAT_REDUCE_CONV THEN
  ANTS_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  MP_TAC LOG_2_LOWER THEN MP_TAC LOG_3_LOWER THEN
  MAP_EVERY ABBREV_TAC
   [`a = log(&11 * &q)`; `u = log(&q)`; `v = log(abs t + &2)`] THEN
  REPEAT STRIP_TAC THENL
   [MATCH_MP_TAC LOG_POS_LT THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  TRANS_TAC REAL_LE_TRANS `log((u + v) pow 5)` THEN CONJ_TAC THENL
   [MATCH_MP_TAC LOG_MONO_LE_IMP THEN
    CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    TRANS_TAC REAL_LE_TRANS `(u + v) * (&179 / &100) pow 4` THEN
    CONJ_TAC THENL
     [CONV_TAC REAL_RAT_REDUCE_CONV THEN ASM_REAL_ARITH_TAC;
      REWRITE_TAC[REAL_ARITH `w pow 5 = w * w pow 4`] THEN
      MATCH_MP_TAC REAL_LE_LMUL THEN
      CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
      MATCH_MP_TAC REAL_POW_LE2 THEN ASM_REAL_ARITH_TAC];
    MATCH_MP_TAC(REAL_ARITH `x = y ==> x <= y`) THEN
    MATCH_MP_TAC LOG_POW THEN ASM_REAL_ARITH_TAC]);;

let GRH_LITTLEWOOD_LOG_AT_1 = prove
 (`!q. 3 <= q
       ==> &0 < log(log(&q)) /\ log(log(&q)) <= log(log(&q * &2)) /\
           log(log(&q * &2)) <= &7 * log(log(&q))`,
  GEN_TAC THEN REWRITE_TAC[GSYM REAL_OF_NUM_LE] THEN DISCH_TAC THEN
  SUBGOAL_THEN `log(&q * &2) = log(&q) + log(&2)` SUBST1_TAC THENL
   [MATCH_MP_TAC LOG_MUL THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `log(&3) <= log(&q)` MP_TAC THENL
   [MATCH_MP_TAC LOG_MONO_LE_IMP THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  MP_TAC LOG_2_UPPER THEN MP_TAC LOG_2_LOWER THEN MP_TAC LOG_3_LOWER THEN
  ABBREV_TAC `u = log(&q)` THEN REPEAT STRIP_TAC THENL
   [MATCH_MP_TAC LOG_POS_LT THEN ASM_REAL_ARITH_TAC;
    MATCH_MP_TAC LOG_MONO_LE_IMP THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  TRANS_TAC REAL_LE_TRANS `log(u pow 7)` THEN CONJ_TAC THENL
   [MATCH_MP_TAC LOG_MONO_LE_IMP THEN
    CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    TRANS_TAC REAL_LE_TRANS `u * (&5493 / &5000) pow 6` THEN CONJ_TAC THENL
     [CONV_TAC REAL_RAT_REDUCE_CONV THEN ASM_REAL_ARITH_TAC;
      REWRITE_TAC[REAL_ARITH `w pow 7 = w * w pow 6`] THEN
      MATCH_MP_TAC REAL_LE_LMUL THEN
      CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
      MATCH_MP_TAC REAL_POW_LE2 THEN ASM_REAL_ARITH_TAC];
    MATCH_MP_TAC(REAL_ARITH `x = y ==> x <= y`) THEN
    MATCH_MP_TAC LOG_POW THEN ASM_REAL_ARITH_TAC]);;

(* ------------------------------------------------------------------------- *)
(* The logarithmic derivative in the closed half-plane Re s >= 1:            *)
(* LW_LOGDERIV_GENERAL for f = dirichlet_lfunction q c, the exponent 2,      *)
(* K = 11 q, e = 0 and the sequence c(n) mangoldt(n), whose hypotheses are   *)
(* GRH_LFUNCTION_ADMISSIBLE and GCS_LFUNCTION_HYPOTHESES. It bounds          *)
(* 0 / (s - 1) - L'/L(s) by C log(X + 2), where                              *)
(* X + 2 = log(11 q) + 3 log(|Im s| + 2) + 2; and                            *)
(* C log(X + 2) <= |C| (5 log log(q (|Im s| + 2))) by                        *)
(* GRH_LITTLEWOOD_LOG_SCALE, whatever the sign of C (REAL_LE_LMUL_ABS), as   *)
(* log(X + 2) >= 1/2 >= 0 (LW_LOG_BOUNDS, with K = 11 q >= 1).               *)
(* ------------------------------------------------------------------------- *)

let GRH_LITTLEWOOD_LOGDERIV = prove
 (`?C. !q c s. dirichlet_character q c /\ ~(c = chi_0 q) /\ &1 <= Re s
               ==> norm(complex_derivative (dirichlet_lfunction q c) s /
                        dirichlet_lfunction q c s)
                   <= C * log(log(&q * (abs(Im s) + &2)))`,
  X_CHOOSE_TAC `C:real` LW_LOGDERIV_GENERAL THEN
  EXISTS_TAC `abs C * &5` THEN
  MAP_EVERY X_GEN_TAC [`q:num`; `c:num->complex`; `s:complex`] THEN
  STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPECL
   [`2`; `&11 * &q`; `dirichlet_lfunction q c`; `&0`;
    `\n. (c:num->complex) n * Cx(mangoldt n)`; `s:complex`]) THEN
  ASM_SIMP_TAC[GRH_LFUNCTION_ADMISSIBLE; GCS_LFUNCTION_HYPOTHESES] THEN
  REWRITE_TAC[complex_div; COMPLEX_MUL_LZERO; COMPLEX_SUB_LZERO; NORM_NEG] THEN
  MATCH_MP_TAC(REAL_ARITH `b <= c ==> a <= b ==> a <= c`) THEN
  REWRITE_TAC[GSYM REAL_MUL_ASSOC] THEN MATCH_MP_TAC REAL_LE_LMUL_ABS THEN
  MP_TAC(SPECL [`q:num`; `Im s`] GRH_LITTLEWOOD_LOG_SCALE) THEN
  ANTS_TAC THENL [ASM_MESON_TAC[GRH_LITTLEWOOD_MODULUS]; ALL_TAC] THEN
  MP_TAC(SPECL [`2`; `&11 * &q`; `Im s`] LW_LOG_BOUNDS) THEN
  ASM_SIMP_TAC[GCS_LFUNCTION_HYPOTHESES] THEN REAL_ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* The values on the line 1: LW_LINE_ONE_GENERAL for the same function. Let  *)
(* n1 = |L(1 + i t)|, n2 = |L(2 + i t)|, x = log(X + 2) with                 *)
(* X + 2 = log(11 q) + 3 log(|t| + 2) + 2, and l = log log(q (|t| + 2)).     *)
(* The general theorem has a constant C > 0 with n1 <= (C x) n2 and          *)
(* n2 <= (C x) n1; 1/4 <= n2 <= 7/4 (LFL_LFUNCTION_RIGHT); 1/2 <= x          *)
(* (LW_LOG_BOUNDS) and x <= 5 l (GRH_LITTLEWOOD_LOG_SCALE), so that          *)
(* 0 < C x <= C (5 l). Then LW_SANDWICH (with 1 for its first variable)      *)
(* gives 1 / (8 (C (5 l))) <= n1 <= 8 (C (5 l)).                             *)
(* ------------------------------------------------------------------------- *)

let GRH_LITTLEWOOD_LINE_1 = prove
 (`?C. &0 < C /\
       !q c t. dirichlet_character q c /\ ~(c = chi_0 q)
               ==> inv(C * log(log(&q * (abs t + &2))))
                   <= norm(dirichlet_lfunction q c (Cx(&1) + ii * Cx t)) /\
                   norm(dirichlet_lfunction q c (Cx(&1) + ii * Cx t))
                   <= C * log(log(&q * (abs t + &2)))`,
  X_CHOOSE_THEN `C:real` STRIP_ASSUME_TAC LW_LINE_ONE_GENERAL THEN
  EXISTS_TAC `&8 * C * &5` THEN
  CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`q:num`; `c:num->complex`; `t:real`] THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPECL
   [`2`; `&11 * &q`; `dirichlet_lfunction q c`; `&0`;
    `\n. (c:num->complex) n * Cx(mangoldt n)`; `t:real`]) THEN
  MP_TAC(SPECL [`2`; `&11 * &q`; `t:real`] LW_LOG_BOUNDS) THEN
  ASM_SIMP_TAC[GRH_LFUNCTION_ADMISSIBLE; GCS_LFUNCTION_HYPOTHESES] THEN
  MP_TAC(SPECL [`q:num`; `c:num->complex`; `Cx(&2) + ii * Cx t`]
    LFL_LFUNCTION_RIGHT) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[RE_ADD; RE_CX; RE_MUL_II; IM_CX] THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(SPECL [`q:num`; `t:real`] GRH_LITTLEWOOD_LOG_SCALE) THEN
  ANTS_TAC THENL [ASM_MESON_TAC[GRH_LITTLEWOOD_MODULUS]; ALL_TAC] THEN
  MAP_EVERY ABBREV_TAC
   [`l = log(log(&q * (abs t + &2)))`;
    `x = log(log(&11 * &q) + (&2 + &1) * log(abs t + &2) + &2)`] THEN
  REPEAT(DISCH_THEN STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `&0 < C * x /\ C * x <= C * &5 * l` STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [MATCH_MP_TAC REAL_LT_MUL; MATCH_MP_TAC REAL_LE_LMUL] THEN
    ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(SPECL
   [`&1`; `norm(dirichlet_lfunction q c (Cx(&1) + ii * Cx t))`;
    `norm(dirichlet_lfunction q c (Cx(&2) + ii * Cx t))`;
    `C * x:real`; `C * &5 * l:real`] LW_SANDWICH) THEN
  REWRITE_TAC[GSYM REAL_MUL_ASSOC] THEN DISCH_THEN MATCH_MP_TAC THEN
  ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* The point 1: the case t = 0 of GRH_LITTLEWOOD_LINE_1, which has the       *)
(* bounds C x and 1 / (C x) with x = log log(2 q). By                        *)
(* GRH_LITTLEWOOD_LOG_AT_1, 0 < x <= 7 l for l = log log q: so               *)
(* C x <= (7 C) l and 1 / ((7 C) l) <= 1 / (C x).                            *)
(* ------------------------------------------------------------------------- *)

let GRH_LITTLEWOOD_AT_1 = prove
 (`?C. &0 < C /\
       !q c. dirichlet_character q c /\ ~(c = chi_0 q)
             ==> inv(C * log(log(&q)))
                 <= norm(dirichlet_lfunction q c (Cx(&1))) /\
                 norm(dirichlet_lfunction q c (Cx(&1)))
                 <= C * log(log(&q))`,
  X_CHOOSE_THEN `C:real` STRIP_ASSUME_TAC GRH_LITTLEWOOD_LINE_1 THEN
  EXISTS_TAC `&7 * C` THEN
  CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`q:num`; `c:num->complex`] THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`q:num`; `c:num->complex`; `&0`]) THEN
  ASM_REWRITE_TAC[COMPLEX_MUL_RZERO; COMPLEX_ADD_RID; REAL_ABS_NUM;
                  REAL_ADD_LID] THEN
  MP_TAC(SPEC `q:num` GRH_LITTLEWOOD_LOG_AT_1) THEN
  ANTS_TAC THENL [ASM_MESON_TAC[GRH_LITTLEWOOD_MODULUS]; ALL_TAC] THEN
  MAP_EVERY ABBREV_TAC
   [`n1 = norm(dirichlet_lfunction q c (Cx(&1)))`;
    `l = log(log(&q))`; `x = log(log(&q * &2))`] THEN
  REPEAT(DISCH_THEN STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `&0 < C * x /\ C * x <= C * &7 * l` STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [MATCH_MP_TAC REAL_LT_MUL; MATCH_MP_TAC REAL_LE_LMUL] THEN
    ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  CONJ_TAC THENL [ALL_TAC; ASM_REAL_ARITH_TAC] THEN
  TRANS_TAC REAL_LE_TRANS `inv(C * x)` THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC REAL_LE_INV2 THEN ASM_REAL_ARITH_TAC);;

prioritize_real();;
prioritize_num();;
