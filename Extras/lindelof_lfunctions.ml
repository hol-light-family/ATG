(* ========================================================================= *)
(* Dirichlet L-functions to the right of the critical line, by the           *)
(* generalized Riemann hypothesis: L(s, chi) and 1 / L(s, chi) are           *)
(* O((q (|t| + 2))^e) in every half-plane Re s >= 1/2 + d; the Lindelof      *)
(* hypothesis for L(s, chi), in the modulus and in the height together;      *)
(* L'/L(s, chi) = O(log(q (|t| + 2))); and L(1, chi) lies between c / log q  *)
(* and C log q in absolute value.                                            *)
(*                                                                           *)
(*   GRH_LFUNCTION_HALFPLANE_BOUND                                           *)
(*     |- !e d. &0 < e /\ &0 < d                                             *)
(*              ==> ?C. !q c s.                                              *)
(*                        dirichlet_character q c /\ ~(c = chi_0 q) /\       *)
(*                        &1 / &2 + d <= Re s                                *)
(*                        ==> norm(dirichlet_lfunction q c s)                *)
(*                            <= C * (&q * (abs(Im s) + &2)) rpow e /\       *)
(*                            norm(inv(dirichlet_lfunction q c s))           *)
(*                            <= C * (&q * (abs(Im s) + &2)) rpow e          *)
(*   GRH_LINDELOF_HALFPLANE                                                  *)
(*     |- !e. &0 < e                                                         *)
(*            ==> ?C. !q c s.                                                *)
(*                      dirichlet_character q c /\ ~(c = chi_0 q) /\         *)
(*                      &1 / &2 <= Re s                                      *)
(*                      ==> norm(dirichlet_lfunction q c s)                  *)
(*                          <= C * (&q * (abs(Im s) + &2)) rpow e            *)
(*   GRH_LINDELOF                                                            *)
(*     |- !e. &0 < e                                                         *)
(*            ==> ?C. !q c t.                                                *)
(*                      dirichlet_character q c /\ ~(c = chi_0 q)            *)
(*                      ==> norm(dirichlet_lfunction q c                     *)
(*                                 (Cx(&1 / &2) + ii * Cx t))                *)
(*                          <= C * (&q * (abs t + &2)) rpow e                *)
(*   GRH_LFUNCTION_LOGDERIV_BOUND                                            *)
(*     |- !d. &0 < d                                                         *)
(*            ==> ?C. !q c s.                                                *)
(*                      dirichlet_character q c /\ ~(c = chi_0 q) /\         *)
(*                      &1 / &2 + d <= Re s                                  *)
(*                      ==> norm(complex_derivative                          *)
(*                                 (dirichlet_lfunction q c) s /             *)
(*                               dirichlet_lfunction q c s)                  *)
(*                          <= C * log(&q * (abs(Im s) + &2))                *)
(*   GRH_LFUNCTION_AT_1_BOUNDS                                               *)
(*     |- ?C. &0 < C /\                                                      *)
(*            !q c. dirichlet_character q c /\ ~(c = chi_0 q)                *)
(*                  ==> inv(C * log(&q))                                     *)
(*                      <= norm(dirichlet_lfunction q c (Cx(&1))) /\         *)
(*                      norm(dirichlet_lfunction q c (Cx(&1)))               *)
(*                      <= C * log(&q)                                       *)
(*   GRH_LFUNCTION_AT_1_LOWER                                                *)
(*     |- ?a. &0 < a /\                                                      *)
(*            !q c. dirichlet_character q c /\ ~(c = chi_0 q)                *)
(*                  ==> a / log(&q)                                          *)
(*                      <= norm(dirichlet_lfunction q c (Cx(&1)))            *)
(*                                                                           *)
(* In the usual notation, for a non-principal Dirichlet character chi modulo *)
(* q and s = sigma + i t: for every e > 0 and every d > 0,                   *)
(*                                                                           *)
(*   L(s, chi) = O((q (|t| + 2))^e),  1 / L(s, chi) = O((q (|t| + 2))^e)     *)
(*                                            uniformly in sigma >= 1/2 + d, *)
(*   L(s, chi) = O((q (|t| + 2))^e)           uniformly in sigma >= 1/2,     *)
(*   L(1/2 + i t, chi) = O((q (|t| + 2))^e),                                 *)
(*   L'(s, chi) / L(s, chi) = O(log(q (|t| + 2)))                            *)
(*                                            uniformly in sigma >= 1/2 + d, *)
(*   c / log q <= |L(1, chi)| <= C log q,                                    *)
(*                                                                           *)
(* with constants that depend on e and d only (on d only in the fourth line, *)
(* on nothing in the last): not on q, on chi or on t. For the zeta function  *)
(* the first four are in Extras/zeta_halfplane.ml and                        *)
(* Extras/lindelof_hypothesis.ml, after E. C. Titchmarsh, The theory of the  *)
(* Riemann zeta-function, chapter XIV. For L-functions, with the dependence  *)
(* on the modulus, see H. L. Montgomery and R. C. Vaughan, Multiplicative    *)
(* number theory I, chapter 13. The last line says that under the            *)
(* hypothesis L(1, chi) is not small: for a real character there is no zero  *)
(* of L(s, chi) close to 1 (no Siegel zero). Without a hypothesis the lower  *)
(* bound is known for the characters that are not real, and for the real     *)
(* ones there is the theorem of Siegel, with q^(-e) and a constant that      *)
(* cannot be computed (SIEGEL of Sieve/siegel.ml of HOL Light).              *)
(* J. E. Littlewood ("On the class-number of the corpus P(sqrt(-k))",        *)
(* Proceedings of the London Mathematical Society 27, 1928) has, under the   *)
(* hypothesis, bounds with log log q in the place of log q; they are not     *)
(* proved here. The generalized Riemann hypothesis is a theorem of this      *)
(* repository for every Dirichlet character (ERH_GRH_DIRICHLET_L_ZEROS of    *)
(* RH/grh_lfun.ml), so the statements have no hypothesis. In them:           *)
(*                                                                           *)
(* - dirichlet_character q c (100/dirichlet.ml of HOL Light) says that       *)
(*   c:num->complex is a Dirichlet character modulo q, and chi_0 q is the    *)
(*   principal character. A character other than chi_0 q exists only for     *)
(*   q >= 3, so that log(&q) > 1 in the last two statements.                 *)
(* - dirichlet_lfunction q c (Multivariate/zeta.ml) is the L-function of c   *)
(*   as a function on the whole plane. For a non-principal character it is   *)
(*   entire (HOLOMORPHIC_ON_DIRICHLET_LFUNCTION_NONPRINCIPAL), and in the    *)
(*   half-plane Re s > 0 it is the sum dseries c s of the series of          *)
(*   chi(n) / n^s (DIRICHLET_LFUNCTION_DSERIES; both of                      *)
(*   Sieve/lfun_continuation.ml). At s = 1 this is Lfunction c of            *)
(*   100/dirichlet.ml (DSERIES_AT_1 of Sieve/lfun.ml).                       *)
(* - The modulus and the height enter through the product q (|t| + 2) only,  *)
(*   and the statements hold for all real t, the small ones included:        *)
(*   L(s, chi) has no pole. There is no upper bound for Re s. The character  *)
(*   need not be primitive: the bounds have q, not the conductor.            *)
(* - The principal character is excluded: its L-function has the pole of     *)
(*   the zeta function at 1.                                                 *)
(* - rpow is the power with a real exponent, Cx embeds the real numbers in   *)
(*   the complex numbers and ii is the imaginary unit. At the ordinate of a  *)
(*   zero of L(s, chi) on the critical line GRH_LINDELOF says                *)
(*   0 <= C (q (|t| + 2))^e.                                                 *)
(*                                                                           *)
(* The route. The general theorems are those of the files for the zeta       *)
(* function, which are stated there for functions with the properties that   *)
(* the proofs use; the L-function of a non-principal character chi modulo q  *)
(* has them with the exponent m = 2 and the constant K = 11 q, and the       *)
(* theorems are uniform in K: this is the uniformity in q.                   *)
(*                                                                           *)
(* - To the right. In Re s >= 2 the series of chi(n) / n^s is at most 3/4    *)
(*   away from its first term 1: so 1/4 <= |L(s, chi)| <= 7/4 there          *)
(*   (GCS_LFUN_RIGHT of Extras/grh_character_sums.ml; LFL_LFUNCTION_RIGHT).  *)
(* - L and 1/L (GRH_LFUNCTION_HALFPLANE_BOUND). ZH_HALFPLANE_BOUND of        *)
(*   Extras/zeta_halfplane.ml is about a function g that is holomorphic and  *)
(*   without a zero in Re s > 1/2, with |g(s)| <= K (|s| + 1)^m there and    *)
(*   1/8 <= |g(s)| <= 7/4 for Re s >= 2: for such a g,                       *)
(*       |g(s)|, 1 / |g(s)| <= C (K (|t| + 2))^(e (m + 1))                   *)
(*   for Re s >= 1/2 + d, with a C that depends on e and d only (the theorem *)
(*   of Borel and Caratheodory and Hadamard's three circles for a logarithm  *)
(*   of g). L(s, chi) is such a function (LFL_LFUNCTION_HALFPLANE_HYPS): it  *)
(*   has no zero in Re s > 1/2 by the generalized Riemann hypothesis, in the *)
(*   form GRH_LFUNCTION_ZERO_HALF, and |L(s, chi)| <= 11 q (|s| + 1)^2 for   *)
(*   Re s >= 1/10 (GCS_LFUN_GROWTH). With e/3 for e the bound is             *)
(*   C (11 q (|t| + 2))^e = C 11^e (q (|t| + 2))^e.                          *)
(* - The critical line (GRH_LINDELOF_HALFPLANE, GRH_LINDELOF). LH_HALFPLANE  *)
(*   of Extras/lindelof_hypothesis.ml is about an entire function f with     *)
(*   |f(s)| <= K (|s| + 1)^m for Re s >= 1/10 and |f(2 + i t)| >= 1/4 (an    *)
(*   admissible function: vk_admissible of Extras/von_koch_zeta.ml), whose   *)
(*   zeros in Re s > 0 have the real part 1/2 and which lies between 1/8 and *)
(*   7/4 in absolute value for Re s >= 2: for such an f,                     *)
(*       |f(s)| <= C (K (|t| + 2))^(e (m + 1))                               *)
(*   for Re s >= 1/2, with a C that depends on e only (the bound in          *)
(*   Re s >= 1/2 + d, carried to the line by a monotonicity in sigma that    *)
(*   the local formula for f'/f gives). L(s, chi) is admissible with m = 2   *)
(*   and K = 11 q (GRH_LFUNCTION_ADMISSIBLE). Again e/3 is taken for e.      *)
(* - The logarithmic derivative (GRH_LFUNCTION_LOGDERIV_BOUND). LH_LD_BOUND  *)
(*   of Extras/lindelof_hypothesis.ml: for an admissible f whose zeros in    *)
(*   Re s > 0 have the real part 1/2, and 1/2 + d <= Re s <= 2,              *)
(*       |f'/f(s)| <= C (1 + 1/d) (m + 1) log(K (|t| + 2)),                  *)
(*   with a C that depends on nothing (in the local formula about 2 + i t    *)
(*   the zeros are on the critical line, at a distance of at least d from    *)
(*   s). For L(s, chi) this is 3 C (1 + 1/d) log(11 y) with y = q (|t| + 2), *)
(*   and log(11 y) <= 5 log y as 11 <= 2^4 and y >= 2 (GCS_LOG_SCALE). For   *)
(*   Re s > 2, -L'/L(s, chi) is the sum of the series of                     *)
(*   chi(n) Lambda(n) / n^s, Lambda being von Mangoldt's function            *)
(*   (GRH_LFUNCTION_LOGDERIV), which is at most the sum of Lambda(n) / n^2,  *)
(*   hence at most 12 (LH_LAMBDA_DSERIES_RIGHT of                            *)
(*   Extras/lindelof_hypothesis.ml); and log y >= log 4 >= 1.                *)
(* - L(1, chi) (GRH_LFUNCTION_AT_1_BOUNDS). The three circles give less than *)
(*   this at s = 1; the bound comes from the logarithmic derivative. Let C   *)
(*   be the absolute value of a constant of LH_LD_BOUND, l = log q and       *)
(*   x = 1 + 1 / (2 l); as q >= 2, l >= 1/2 and 1 < x <= 2.                  *)
(*   (i) For every character and every real x > 1,                           *)
(*       (x - 1) / x <= |L(x, chi)| <= x / (x - 1)      (LFL_LFUN_NEAR_ONE). *)
(*   The upper bound holds for every Dirichlet series with coefficients of   *)
(*   absolute value at most 1 (LFL_DSERIES_NEAR_ONE): it is at most the sum  *)
(*   of the 1 / n^x, at most 1 + 1 / (x - 1) by SUM_RPOW_TAIL of             *)
(*   Sieve/dseries.ml. The lower bound is the inequality with the            *)
(*   coefficients 3, 4, 1 at t = 0 (THREE_FOUR_ONE of Sieve/lfun.ml),        *)
(*       zeta(x)^3 |L(x, chi)|^4 |L(x, chi^2)| >= 1,                         *)
(*   with the upper bound for zeta(x) and for the series of chi^2.           *)
(*   (ii) L(s, chi) = exp(h(s)) in Re s > 1/2 with a holomorphic function h  *)
(*   (LH_LOG), and h' = L'/L there (LH_LOG_DERIV). On the segment from 1 to  *)
(*   x, |L'/L| <= 9 C log(22 q) <= 54 C l by LH_LD_BOUND with d = 1/2, so by *)
(*   the mean value theorem (COMPLEX_MVT_LINE)                               *)
(*       |Re h(x) - Re h(1)| <= 54 C l (x - 1) = 27 C.                       *)
(*   (iii) As |L| = exp(Re h), |L(1, chi)| lies between                      *)
(*   |L(x, chi)| exp(-27 C) and |L(x, chi)| exp(27 C); and by (i),           *)
(*   1 / (4 l) <= |L(x, chi)| <= 4 l.                                        *)
(*   The upper bound for |L(1, chi)| needs no hypothesis (LFUN_BOUND of      *)
(*   Sieve/lfun.ml has it); here it comes out of the same argument.          *)
(* The generalized Riemann hypothesis is used for the absence of zeros in    *)
(* Re s > 1/2 (in the logarithms, here and in the two general files) and     *)
(* for the place of the zeros in the local formula: in this file always      *)
(* through GRH_LFUNCTION_ZERO_HALF of Extras/grh_character_sums.ml.          *)
(*                                                                           *)
(* Lemmas:                                                                   *)
(*   LFL_LFUNCTION_RIGHT           1/4 <= |L(s, chi)| <= 7/4 for Re s >= 2   *)
(*   LFL_LFUNCTION_HALFPLANE_HYPS  L(s, chi) has the hypotheses of           *)
(*                                 ZH_HALFPLANE_BOUND, with m = 2, K = 11 q  *)
(*   LFL_DSERIES_NEAR_ONE          a series with |a(n)| <= 1 is at most      *)
(*                                 Re s / (Re s - 1) for Re s > 1            *)
(*   LFL_LFUN_NEAR_ONE             (x - 1) / x <= |L(x, chi)| <= x / (x - 1) *)
(*                                 for real x > 1 and every character        *)
(*                                                                           *)
(* Needs: Extras/grh_character_sums.ml (GCS_LFUN_RIGHT,                      *)
(* GCS_LFUNCTION_HYPOTHESES, GRH_LFUNCTION_ADMISSIBLE,                       *)
(* GRH_LFUNCTION_ZERO_HALF, GRH_LFUNCTION_LOGDERIV, GCS_LOG_SCALE),          *)
(* Extras/lindelof_hypothesis.ml (LH_HALFPLANE, LH_LD_BOUND,                 *)
(* LH_LAMBDA_DSERIES_RIGHT, LH_LOG, LH_LOG_DERIV), Extras/zeta_halfplane.ml  *)
(* (ZH_HALFPLANE_BOUND) and Sieve/lfun_continuation.ml of this repository.   *)
(* Of HOL Light: Sieve/dseries.ml (dseries, DSERIES_NORM_BOUND,              *)
(* SUM_RPOW_TAIL), Sieve/lfun.ml (THREE_FOUR_ONE), Sieve/characters.ml       *)
(* (DIRICHLET_CHARACTER_NORM_LE), 100/dirichlet.ml (characters,              *)
(* DIRICHLET_CHARACTER_NONPRINCIPAL_NONTRIVIAL, REAL_EXP_1_LE_4),            *)
(* Examples/mangoldt.ml (mangoldt, LOG_2_BOUNDS), ANT/algmisc.ml             *)
(* (REAL_LE_LMUL_ABS), and Multivariate/cauchy.ml with the files below it:   *)
(* COMPLEX_MVT_LINE and OPEN_HALFSPACE_RE_GT (canal.ml),                     *)
(* IN_SEGMENT_COMPONENT (topology.ml), NORM_CEXP and the real powers and     *)
(* logarithms (transcendentals.ml). All of them are read by the two files    *)
(* that are needed first.                                                    *)
(* Priority: complex.                                                        *)
(* ========================================================================= *)

type_invention_error := false;;
needs "Extras/grh_character_sums.ml";;
type_invention_error := false;;
needs "Extras/lindelof_hypothesis.ml";;
type_invention_error := false;;
needs "Extras/zeta_halfplane.ml";;
type_invention_error := false;;
needs "Multivariate/cauchy.ml";;
needs "Examples/mangoldt.ml";;
needs "100/dirichlet.ml";;
needs "ANT/algmisc.ml";;
needs "Sieve/dseries.ml";;
needs "Sieve/lfun.ml";;
needs "Sieve/characters.ml";;
needs "Sieve/lfun_continuation.ml";;
prioritize_num();;
prioritize_complex();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* The L-function of a non-principal character c modulo q is the entire      *)
(* function dirichlet_lfunction q c, equal to dseries c in Re s > 0          *)
(* (DIRICHLET_LFUNCTION_DSERIES).                                            *)
(*                                                                           *)
(* LFL_LFUNCTION_RIGHT: 1/4 <= |L(s)| <= 7/4 for Re s >= 2 (GCS_LFUN_RIGHT). *)
(* LFL_LFUNCTION_HALFPLANE_HYPS: the hypotheses of ZH_HALFPLANE_BOUND for    *)
(* g = dirichlet_lfunction q c, the exponent 2 and K = 11 q. The function is *)
(* holomorphic in Re s > 1/2, it has no zero there (the generalized Riemann  *)
(* hypothesis, in the form GRH_LFUNCTION_ZERO_HALF), and                     *)
(* |L(s)| <= 11 q (|s| + 1)^2 there (GCS_LFUN_GROWTH): these three are taken *)
(* from GCS_LFUNCTION_HYPOTHESES. And 1/8 <= |L(s)| <= 7/4 for Re s >= 2.    *)
(* ------------------------------------------------------------------------- *)

let LFL_LFUNCTION_RIGHT = prove
 (`!q c s. dirichlet_character q c /\ ~(c = chi_0 q) /\ &2 <= Re s
           ==> &1 / &4 <= norm(dirichlet_lfunction q c s) /\
               norm(dirichlet_lfunction q c s) <= &7 / &4`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`q:num`; `c:num->complex`; `s:complex`]
    DIRICHLET_LFUNCTION_DSERIES) THEN
  ASM_REWRITE_TAC[] THEN
  ANTS_TAC THENL [ASM_REAL_ARITH_TAC; DISCH_THEN SUBST1_TAC] THEN
  MATCH_MP_TAC GCS_LFUN_RIGHT THEN ASM_MESON_TAC[]);;

let LFL_LFUNCTION_HALFPLANE_HYPS = prove
 (`!q c. dirichlet_character q c /\ ~(c = chi_0 q)
         ==> dirichlet_lfunction q c holomorphic_on {s | Re s > &1 / &2} /\
             &1 <= &11 * &q /\
             (!s. &1 / &2 < Re s
                  ==> ~(dirichlet_lfunction q c s = Cx(&0)) /\
                      norm(dirichlet_lfunction q c s)
                      <= (&11 * &q) * (norm s + &1) pow 2) /\
             (!s. &2 <= Re s
                  ==> &1 / &8 <= norm(dirichlet_lfunction q c s) /\
                      norm(dirichlet_lfunction q c s) <= &7 / &4)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP GCS_LFUNCTION_HYPOTHESES) THEN
  ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [ASM_MESON_TAC[HOLOMORPHIC_ON_SUBSET; SUBSET_UNIV];
    X_GEN_TAC `s:complex` THEN DISCH_TAC THEN CONJ_TAC THENL
     [ASM_MESON_TAC[REAL_ARITH
       `&1 / &2 < x ==> &0 < x /\ ~(x = &1 / &2)`];
      FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REAL_ARITH_TAC];
    X_GEN_TAC `s:complex` THEN DISCH_TAC THEN
    MP_TAC(SPECL [`q:num`; `c:num->complex`; `s:complex`]
      LFL_LFUNCTION_RIGHT) THEN
    ASM_REWRITE_TAC[] THEN REAL_ARITH_TAC]);;

(* ------------------------------------------------------------------------- *)
(* L and 1/L in the half-plane Re s >= 1/2 + d: ZH_HALFPLANE_BOUND with e/3  *)
(* for e. Its bound is C (11 q (|t| + 2))^((e/3) (2 + 1)), and               *)
(* (11 q (|t| + 2))^e = 11^e (q (|t| + 2))^e, so the constant is C 11^e.     *)
(* ------------------------------------------------------------------------- *)

let GRH_LFUNCTION_HALFPLANE_BOUND = prove
 (`!e d. &0 < e /\ &0 < d
         ==> ?C. !q c s.
                   dirichlet_character q c /\ ~(c = chi_0 q) /\
                   &1 / &2 + d <= Re s
                   ==> norm(dirichlet_lfunction q c s)
                       <= C * (&q * (abs(Im s) + &2)) rpow e /\
                       norm(inv(dirichlet_lfunction q c s))
                       <= C * (&q * (abs(Im s) + &2)) rpow e`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`e / &3`; `d:real`] ZH_HALFPLANE_BOUND) THEN
  ASM_REWRITE_TAC[REAL_ARITH `&0 < e / &3 <=> &0 < e`] THEN
  DISCH_THEN(X_CHOOSE_TAC `C:real`) THEN
  EXISTS_TAC `C * &11 rpow e` THEN
  MAP_EVERY X_GEN_TAC [`q:num`; `c:num->complex`; `s:complex`] THEN
  STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPECL
   [`2`; `&11 * &q`; `dirichlet_lfunction q c`]) THEN
  ASM_SIMP_TAC[LFL_LFUNCTION_HALFPLANE_HYPS] THEN
  DISCH_THEN(MP_TAC o SPEC `s:complex`) THEN
  ASM_REWRITE_TAC[REAL_ARITH `e / &3 * (&2 + &1) = e`; RPOW_MUL;
                  REAL_MUL_ASSOC]);;

(* ------------------------------------------------------------------------- *)
(* The Lindelof hypothesis for L(s, chi). The function                       *)
(* dirichlet_lfunction q c is admissible with the exponent 2 and the         *)
(* constant 11 q (GRH_LFUNCTION_ADMISSIBLE), its zeros in Re s > 0 have the  *)
(* real part 1/2 (GRH_LFUNCTION_ZERO_HALF), and it lies between 1/8 and 7/4  *)
(* in absolute value for Re s >= 2: so LH_HALFPLANE applies, with e/3 for e, *)
(* and again (11 q (|t| + 2))^e = 11^e (q (|t| + 2))^e.                      *)
(* GRH_LINDELOF is the case Re s = 1/2.                                      *)
(* ------------------------------------------------------------------------- *)

let GRH_LINDELOF_HALFPLANE = prove
 (`!e. &0 < e
       ==> ?C. !q c s.
                 dirichlet_character q c /\ ~(c = chi_0 q) /\
                 &1 / &2 <= Re s
                 ==> norm(dirichlet_lfunction q c s)
                     <= C * (&q * (abs(Im s) + &2)) rpow e`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPEC `e / &3` LH_HALFPLANE) THEN
  ASM_REWRITE_TAC[REAL_ARITH `&0 < e / &3 <=> &0 < e`] THEN
  DISCH_THEN(X_CHOOSE_TAC `C:real`) THEN
  EXISTS_TAC `C * &11 rpow e` THEN
  MAP_EVERY X_GEN_TAC [`q:num`; `c:num->complex`; `s:complex`] THEN
  STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPECL
   [`2`; `&11 * &q`; `dirichlet_lfunction q c`]) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[GRH_LFUNCTION_ADMISSIBLE] THEN CONJ_TAC THENL
     [ASM_MESON_TAC[GRH_LFUNCTION_ZERO_HALF];
      ASM_MESON_TAC[LFL_LFUNCTION_HALFPLANE_HYPS]];
    ALL_TAC] THEN
  DISCH_THEN(MP_TAC o SPEC `s:complex`) THEN
  ASM_REWRITE_TAC[REAL_ARITH `e / &3 * (&2 + &1) = e`; RPOW_MUL;
                  REAL_MUL_ASSOC]);;

let GRH_LINDELOF = prove
 (`!e. &0 < e
       ==> ?C. !q c t.
                 dirichlet_character q c /\ ~(c = chi_0 q)
                 ==> norm(dirichlet_lfunction q c (Cx(&1 / &2) + ii * Cx t))
                     <= C * (&q * (abs t + &2)) rpow e`,
  X_GEN_TAC `e:real` THEN
  DISCH_THEN(X_CHOOSE_TAC `C:real` o MATCH_MP GRH_LINDELOF_HALFPLANE) THEN
  EXISTS_TAC `C:real` THEN
  MAP_EVERY X_GEN_TAC [`q:num`; `c:num->complex`; `t:real`] THEN
  STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPECL
   [`q:num`; `c:num->complex`; `Cx(&1 / &2) + ii * Cx t`]) THEN
  ASM_REWRITE_TAC[RE_ADD; IM_ADD; RE_CX; IM_CX; RE_MUL_II; IM_MUL_II;
                  REAL_NEG_0; REAL_ADD_RID; REAL_ADD_LID; REAL_LE_REFL]);;

(* ------------------------------------------------------------------------- *)
(* The logarithmic derivative L'/L in the half-plane Re s >= 1/2 + d. Let    *)
(* y = q (|t| + 2). Then y >= 4 and log y >= 1, as q >= 2 and exp 1 <= 4.    *)
(* For Re s <= 2, LH_LD_BOUND with the exponent 2 and the constant 11 q      *)
(* gives                                                                     *)
(*   |L'/L(s)| <= C (1 + 1/d) 3 log(11 y),                                   *)
(* and log(11 y) <= 5 log y (GCS_LOG_SCALE). For Re s > 2, -L'/L(s) is the   *)
(* Dirichlet series of c(n) mangoldt(n) (GRH_LFUNCTION_LOGDERIV), whose      *)
(* coefficients are at most mangoldt n in absolute value: it is at most      *)
(* 12 <= 12 log y (LH_LAMBDA_DSERIES_RIGHT).                                 *)
(* ------------------------------------------------------------------------- *)

let GRH_LFUNCTION_LOGDERIV_BOUND = prove
 (`!d. &0 < d
       ==> ?C. !q c s.
                 dirichlet_character q c /\ ~(c = chi_0 q) /\
                 &1 / &2 + d <= Re s
                 ==> norm(complex_derivative (dirichlet_lfunction q c) s /
                          dirichlet_lfunction q c s)
                     <= C * log(&q * (abs(Im s) + &2))`,
  X_GEN_TAC `d:real` THEN DISCH_TAC THEN
  X_CHOOSE_THEN `C:real` (LABEL_TAC "ld") LH_LD_BOUND THEN
  EXISTS_TAC `&15 * abs(C * (&1 + inv d)) + &12` THEN
  MAP_EVERY X_GEN_TAC [`q:num`; `c:num->complex`; `s:complex`] THEN
  REWRITE_TAC[CONJ_ASSOC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP GRH_LFUNCTION_ADMISSIBLE) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP
    DIRICHLET_CHARACTER_NONPRINCIPAL_NONTRIVIAL) THEN
  ABBREV_TAC `y = &q * (abs(Im s) + &2)` THEN
  SUBGOAL_THEN `&4 <= y` ASSUME_TAC THENL
   [EXPAND_TAC "y" THEN
    MP_TAC(SPECL [`&2`; `&q`; `&2`; `abs(Im s) + &2`] REAL_LE_MUL2) THEN
    REWRITE_TAC[REAL_OF_NUM_LE] THEN
    ANTS_TAC THENL [ALL_TAC; REAL_ARITH_TAC] THEN
    REWRITE_TAC[ARITH] THEN
    CONJ_TAC THENL [ASM_ARITH_TAC; REAL_ARITH_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN `&1 <= log y` ASSUME_TAC THENL
   [GEN_REWRITE_TAC LAND_CONV [GSYM LOG_EXP] THEN
    MATCH_MP_TAC LOG_MONO_LE_IMP THEN REWRITE_TAC[REAL_EXP_POS_LT] THEN
    MP_TAC REAL_EXP_1_LE_4 THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(SPECL [`abs(C * (&1 + inv d))`; `log y`] REAL_LE_MUL) THEN
  ANTS_TAC THENL [ASM_REAL_ARITH_TAC; DISCH_TAC] THEN
  ASM_CASES_TAC `Re s <= &2` THENL
   [REMOVE_THEN "ld" (MP_TAC o SPECL
     [`2`; `&11 * &q`; `dirichlet_lfunction q c`]) THEN
    ASM_REWRITE_TAC[] THEN
    ANTS_TAC THENL [ASM_MESON_TAC[GRH_LFUNCTION_ZERO_HALF]; ALL_TAC] THEN
    DISCH_THEN(MP_TAC o SPECL [`d:real`; `s:complex`]) THEN
    ASM_REWRITE_TAC[GSYM REAL_MUL_ASSOC] THEN
    MP_TAC(SPECL [`4`; `&11`; `y:real`] GCS_LOG_SCALE) THEN
    ANTS_TAC THENL
     [CONV_TAC REAL_RAT_REDUCE_CONV THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    CONV_TAC NUM_REDUCE_CONV THEN STRIP_TAC THEN
    MP_TAC(SPECL [`C * (&1 + inv d)`; `abs(C * (&1 + inv d))`;
                  `&3 * log(&11 * y)`] REAL_LE_RMUL) THEN
    MP_TAC(SPECL [`abs(C * (&1 + inv d))`; `log(&11 * y)`; `&5 * log y`]
      REAL_LE_LMUL) THEN
    ASM_REAL_ARITH_TAC;
    MP_TAC(SPECL [`q:num`; `c:num->complex`; `s:complex`]
      GRH_LFUNCTION_LOGDERIV) THEN
    ASM_REWRITE_TAC[] THEN
    ANTS_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    REWRITE_TAC[complex_div; COMPLEX_MUL_LZERO; COMPLEX_SUB_LZERO] THEN
    DISCH_THEN(MP_TAC o AP_TERM `norm:complex->real`) THEN
    REWRITE_TAC[NORM_NEG] THEN DISCH_THEN SUBST1_TAC THEN
    MP_TAC(ISPECL [`\n. (c:num->complex) n * Cx(mangoldt n)`; `s:complex`]
      LH_LAMBDA_DSERIES_RIGHT) THEN
    REWRITE_TAC[] THEN ANTS_TAC THENL
     [CONJ_TAC THENL
       [ASM_MESON_TAC[GCS_LFUNCTION_HYPOTHESES]; ASM_REAL_ARITH_TAC];
      ASM_REAL_ARITH_TAC]]);;

(* ------------------------------------------------------------------------- *)
(* Dirichlet series to the right of 1.                                       *)
(*                                                                           *)
(* LFL_DSERIES_NEAR_ONE: if |a(n)| <= 1 for all n then, for Re s > 1, the    *)
(* series of a is at most the sum of the n^(-Re s), which is at most         *)
(* 1 + 1 / (Re s - 1) (DSERIES_NORM_BOUND, SUM_RPOW_TAIL).                   *)
(* LFL_LFUN_NEAR_ONE: for every character c and every real x > 1,            *)
(*   (x - 1) / x <= |L(x)| <= x / (x - 1).                                   *)
(* The upper bound is the lemma. For the lower bound, THREE_FOUR_ONE of      *)
(* Sieve/lfun.ml at t = 0 says that                                          *)
(*   D(x)^3 |L(x)|^4 |L2(x)| >= 1,                                           *)
(* where D is the series of the 1 / n^x and L2 that of the c(n)^2 / n^x.     *)
(* Both are at most r = x / (x - 1) by the lemma, so (r |L(x)|)^4 >= 1.      *)
(* ------------------------------------------------------------------------- *)

let LFL_DSERIES_NEAR_ONE = prove
 (`!a s. (!n. 1 <= n ==> norm(a n) <= &1) /\ &1 < Re s
         ==> norm(dseries a s) <= Re s / (Re s - &1)`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC DSERIES_NORM_BOUND THEN
  MAP_EVERY EXISTS_TAC [`&1`; `0`] THEN
  ASM_REWRITE_TAC[real_pow; REAL_MUL_RID] THEN X_GEN_TAC `N:num` THEN
  ASM_CASES_TAC `N = 0` THENL
   [ASM_REWRITE_TAC[SUM_CLAUSES_NUMSEG; ARITH] THEN
    MATCH_MP_TAC REAL_LE_DIV THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  MATCH_MP_TAC REAL_LE_TRANS THEN
  EXISTS_TAC `sum(1..N) (\n. &n rpow (--Re s))` THEN CONJ_TAC THENL
   [MATCH_MP_TAC SUM_LE_NUMSEG THEN X_GEN_TAC `n:num` THEN STRIP_TAC THEN
    REWRITE_TAC[] THEN GEN_REWRITE_TAC RAND_CONV [GSYM REAL_MUL_LID] THEN
    MATCH_MP_TAC REAL_LE_RMUL THEN ASM_SIMP_TAC[RPOW_POS_LE; REAL_POS];
    ALL_TAC] THEN
  ASM_SIMP_TAC[SUM_CLAUSES_LEFT; ARITH_RULE `~(N = 0) ==> 1 <= N`] THEN
  MP_TAC(SPECL [`1`; `N:num`; `Re s - &1`] SUM_RPOW_TAIL) THEN
  ASM_REWRITE_TAC[ARITH; RPOW_ONE; REAL_SUB_ADD; REAL_SUB_LT] THEN
  MATCH_MP_TAC(REAL_ARITH `a + b = c ==> x <= b ==> a + x <= c`) THEN
  UNDISCH_TAC `&1 < Re s` THEN CONV_TAC REAL_FIELD);;

let LFL_LFUN_NEAR_ONE = prove
 (`!q c x. dirichlet_character q c /\ &1 < x
           ==> (x - &1) / x <= norm(dseries c (Cx x)) /\
               norm(dseries c (Cx x)) <= x / (x - &1)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!a. (!n. 1 <= n ==> norm(a n) <= &1)
        ==> norm(dseries a (Cx x)) <= x / (x - &1)`
  (LABEL_TAC "up") THENL
   [REPEAT STRIP_TAC THEN
    MP_TAC(SPECL [`a:num->complex`; `Cx x`] LFL_DSERIES_NEAR_ONE) THEN
    ASM_REWRITE_TAC[RE_CX];
    ALL_TAC] THEN
  SUBGOAL_THEN `!n. norm((c:num->complex) n) <= &1` ASSUME_TAC THENL
   [ASM_MESON_TAC[DIRICHLET_CHARACTER_NORM_LE]; ALL_TAC] THEN
  MATCH_MP_TAC(TAUT `q /\ p ==> p /\ q`) THEN CONJ_TAC THENL
   [USE_THEN "up" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  MP_TAC(SPECL [`q:num`; `c:num->complex`; `x:real`; `&0`]
    THREE_FOUR_ONE) THEN
  ASM_REWRITE_TAC[COMPLEX_MUL_RZERO; COMPLEX_ADD_RID] THEN
  REMOVE_THEN "up" (fun th ->
    MP_TAC(SPEC `\n:num. Cx(&1)` th) THEN
    MP_TAC(SPEC `\n. (c:num->complex) n pow 2` th)) THEN
  ASM_SIMP_TAC[COMPLEX_NORM_CX; REAL_ABS_NUM; REAL_LE_REFL; COMPLEX_NORM_POW;
               REAL_POW_1_LE; NORM_POS_LE] THEN
  ABBREV_TAC `Z = norm(dseries (\n. Cx(&1)) (Cx x))` THEN
  ABBREV_TAC `B = norm(dseries c (Cx x))` THEN
  ABBREV_TAC `C2 = norm(dseries (\n. c n pow 2) (Cx x))` THEN
  ABBREV_TAC `r = x / (x - &1)` THEN REPEAT DISCH_TAC THEN
  SUBGOAL_THEN `&0 <= Z /\ &0 <= B /\ &0 <= C2 /\ &0 <= r`
  STRIP_ASSUME_TAC THENL
   [MAP_EVERY EXPAND_TAC ["Z"; "B"; "C2"; "r"] THEN
    REWRITE_TAC[NORM_POS_LE] THEN MATCH_MP_TAC REAL_LE_DIV THEN
    ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `&1 <= r * B` MP_TAC THENL
   [MATCH_MP_TAC REAL_POW_LE2_REV THEN EXISTS_TAC `4` THEN
    ASM_SIMP_TAC[REAL_LE_MUL; ARITH_EQ; REAL_POW_ONE] THEN
    TRANS_TAC REAL_LE_TRANS `(Z:real) pow 3 * B pow 4 * C2` THEN
    ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `((r:real) * B) pow 4 = r pow 3 * B pow 4 * r` SUBST1_TAC
    THENL [REAL_ARITH_TAC; ALL_TAC] THEN
    MATCH_MP_TAC REAL_LE_MUL2 THEN REPEAT CONJ_TAC THENL
     [ASM_SIMP_TAC[REAL_POW_LE];
      MATCH_MP_TAC REAL_POW_LE2 THEN ASM_REWRITE_TAC[];
      ASM_SIMP_TAC[REAL_LE_MUL; REAL_POW_LE];
      MATCH_MP_TAC REAL_LE_LMUL THEN ASM_SIMP_TAC[REAL_POW_LE]];
    ALL_TAC] THEN
  SUBGOAL_THEN `r * B = (B * x) / (x - &1)` SUBST1_TAC THENL
   [EXPAND_TAC "r" THEN REWRITE_TAC[real_div; REAL_MUL_AC]; ALL_TAC] THEN
  ASM_SIMP_TAC[REAL_LE_RDIV_EQ; REAL_LE_LDIV_EQ; REAL_SUB_LT;
               REAL_ARITH `&1 < x ==> &0 < x`] THEN
  REAL_ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* L(1, chi) for a non-principal character chi modulo q. Let C be a constant *)
(* of LH_LD_BOUND, E = exp(27 |C|), l = log q, i = 1 / (2 l) and x = 1 + i.  *)
(* As q >= 2, l >= log 2 >= 1/2 (LOG_2_BOUNDS), so 0 < i <= 1.               *)
(* - L = exp(h) in the half-plane Re s > 1/2 with a holomorphic function h   *)
(*   (LH_LOG), and h' = L'/L there (LH_LOG_DERIV).                           *)
(* - A point u of the segment from 1 to x is real and 1 <= u <= 2. By        *)
(*   LH_LD_BOUND with d = 1/2, the exponent 2 and the constant 11 q,         *)
(*     |L'/L(u)| <= C 3 3 log(22 q) <= 54 |C| l,                             *)
(*   as log(22 q) <= 6 log q (GCS_LOG_SCALE).                                *)
(* - By the mean value theorem on that segment (COMPLEX_MVT_LINE) there is   *)
(*   such a u with Re h(x) - Re h(1) = Re(L'/L(u)) i, so that                *)
(*     |Re h(x) - Re h(1)| <= 54 |C| l i = 27 |C|.                           *)
(* - |L(1)| = exp(Re h(1)) and |L(x)| = exp(Re h(x)), hence                  *)
(*     |L(x)| / E <= |L(1)| <= |L(x)| E.                                     *)
(* - By LFL_LFUN_NEAR_ONE, i / (1 + i) <= |L(x)| <= (1 + i) / i; and         *)
(*   1 / (4 l) = i / 2 <= i / (1 + i), (1 + i) / i <= 2 / i = 4 l.           *)
(* So 1 / (4 E l) <= |L(1)| <= 4 E l.                                        *)
(* GRH_LFUNCTION_AT_1_LOWER is the lower bound, with a = 1 / (4 E).          *)
(* ------------------------------------------------------------------------- *)

let GRH_LFUNCTION_AT_1_BOUNDS = prove
 (`?C. &0 < C /\
       !q c. dirichlet_character q c /\ ~(c = chi_0 q)
             ==> inv(C * log(&q))
                 <= norm(dirichlet_lfunction q c (Cx(&1))) /\
                 norm(dirichlet_lfunction q c (Cx(&1))) <= C * log(&q)`,
  X_CHOOSE_THEN `C:real` (LABEL_TAC "ld") LH_LD_BOUND THEN
  ABBREV_TAC `E = exp(&27 * abs C)` THEN
  SUBGOAL_THEN `&0 < E` ASSUME_TAC THENL
   [EXPAND_TAC "E" THEN REWRITE_TAC[REAL_EXP_POS_LT]; ALL_TAC] THEN
  EXISTS_TAC `&4 * E` THEN
  CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`q:num`; `c:num->complex`] THEN
  DISCH_THEN(fun th -> ASSUME_TAC th THEN STRIP_ASSUME_TAC th) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP GRH_LFUNCTION_ADMISSIBLE) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP
    DIRICHLET_CHARACTER_NONPRINCIPAL_NONTRIVIAL) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP
    HOLOMORPHIC_ON_DIRICHLET_LFUNCTION_NONPRINCIPAL) THEN
  SUBGOAL_THEN
   `!s. dirichlet_lfunction q c s = Cx(&0) /\ &0 < Re s ==> Re s = &1 / &2`
  ASSUME_TAC THENL
   [ASM_MESON_TAC[GRH_LFUNCTION_ZERO_HALF]; ALL_TAC] THEN
  ABBREV_TAC `l = log(&q)` THEN
  SUBGOAL_THEN `&2 <= &q /\ &1 / &2 <= l` STRIP_ASSUME_TAC THENL
   [MATCH_MP_TAC(TAUT `p /\ (p ==> q) ==> p /\ q`) THEN CONJ_TAC THENL
     [REWRITE_TAC[REAL_OF_NUM_LE] THEN ASM_ARITH_TAC; DISCH_TAC] THEN
    EXPAND_TAC "l" THEN TRANS_TAC REAL_LE_TRANS `log(&2)` THEN
    REWRITE_TAC[LOG_2_BOUNDS] THEN MATCH_MP_TAC LOG_MONO_LE_IMP THEN
    ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  ABBREV_TAC `i = inv(&2 * l)` THEN
  SUBGOAL_THEN `&0 < i /\ i <= &1 /\ i * &2 * l = &1` STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "i" THEN
    MP_TAC(SPEC `&2 * l` REAL_INV_LE_1) THEN
    MP_TAC(SPEC `&2 * l` REAL_LT_INV_EQ) THEN
    MP_TAC(SPEC `&2 * l` REAL_MUL_LINV) THEN
    ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(SPEC `dirichlet_lfunction q c` LH_LOG) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `h:complex->complex` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL [`dirichlet_lfunction q c`; `h:complex->complex`;
                 `{s | Re s > &1 / &2}`] LH_LOG_DERIV) THEN
  ASM_REWRITE_TAC[OPEN_HALFSPACE_RE_GT; IN_ELIM_THM] THEN
  DISCH_THEN(LABEL_TAC "hder") THEN
  SUBGOAL_THEN
   `!u. u IN segment[Cx(&1),Cx(&1 + i)]
        ==> Im u = &0 /\ &1 <= Re u /\ Re u <= &2`
  (LABEL_TAC "seg") THENL
   [X_GEN_TAC `u:complex` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`Cx(&1)`; `Cx(&1 + i)`; `u:complex`]
      IN_SEGMENT_COMPONENT) THEN
    ASM_REWRITE_TAC[DIMINDEX_2] THEN
    DISCH_THEN(fun th -> MP_TAC(SPEC `1` th) THEN MP_TAC(SPEC `2` th)) THEN
    REWRITE_TAC[ARITH; GSYM RE_DEF; GSYM IM_DEF; RE_CX; IM_CX] THEN
    ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`h:complex->complex`;
    `\u. complex_derivative (dirichlet_lfunction q c) u /
         dirichlet_lfunction q c u`;
    `Cx(&1)`; `Cx(&1 + i)`] COMPLEX_MVT_LINE) THEN
  REWRITE_TAC[] THEN ANTS_TAC THENL
   [X_GEN_TAC `u:complex` THEN
    DISCH_THEN(fun th -> USE_THEN "seg" (MP_TAC o C MATCH_MP th)) THEN
    STRIP_TAC THEN USE_THEN "hder" MATCH_MP_TAC THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `u:complex` (CONJUNCTS_THEN2
   (fun th -> USE_THEN "seg" (STRIP_ASSUME_TAC o C MATCH_MP th)) MP_TAC)) THEN
  REWRITE_TAC[GSYM CX_SUB; RE_MUL_CX; REAL_ARITH `(&1 + i) - &1 = i`] THEN
  ABBREV_TAC
   `D = complex_derivative (dirichlet_lfunction q c) u /
        dirichlet_lfunction q c u` THEN
  DISCH_TAC THEN
  SUBGOAL_THEN `norm(D:complex) <= &54 * abs C * l` ASSUME_TAC THENL
   [REMOVE_THEN "ld" (MP_TAC o SPECL
     [`2`; `&11 * &q`; `dirichlet_lfunction q c`]) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MP_TAC o SPECL [`&1 / &2`; `u:complex`]) THEN
    ASM_REWRITE_TAC[] THEN
    ANTS_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    MP_TAC(SPECL [`5`; `&22`; `&q`] GCS_LOG_SCALE) THEN
    ANTS_TAC THENL
     [CONV_TAC REAL_RAT_REDUCE_CONV THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN CONV_TAC NUM_REDUCE_CONV THEN
    SUBGOAL_THEN `(&11 * &q) * (abs(&0) + &2) = &22 * &q` SUBST1_TAC THENL
     [REAL_ARITH_TAC; ALL_TAC] THEN
    CONV_TAC REAL_RAT_REDUCE_CONV THEN STRIP_TAC THEN
    MP_TAC(SPECL [`C:real`; `&9 * log(&22 * &q)`; `&54 * l`]
      REAL_LE_LMUL_ABS) THEN
    ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `abs(Re(h(Cx(&1 + i))) - Re(h(Cx(&1)))) <= &27 * abs C`
  ASSUME_TAC THENL
   [ASM_REWRITE_TAC[REAL_ABS_MUL] THEN
    TRANS_TAC REAL_LE_TRANS `(&54 * abs C * l) * i` THEN CONJ_TAC THENL
     [MATCH_MP_TAC REAL_LE_MUL2 THEN REWRITE_TAC[REAL_ABS_POS] THEN
      MP_TAC(SPEC `D:complex` COMPLEX_NORM_GE_RE_IM) THEN
      ASM_REAL_ARITH_TAC;
      MATCH_MP_TAC REAL_EQ_IMP_LE THEN
      TRANS_TAC EQ_TRANS `&27 * abs C * (i * &2 * l)` THEN CONJ_TAC THENL
       [REAL_ARITH_TAC; ASM_REWRITE_TAC[REAL_MUL_RID]]];
    ALL_TAC] THEN
  MP_TAC(SPECL [`q:num`; `c:num->complex`; `&1 + i`] LFL_LFUN_NEAR_ONE) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN
   `norm(dirichlet_lfunction q c (Cx(&1))) = exp(Re(h(Cx(&1)))) /\
    norm(dseries c (Cx(&1 + i))) = exp(Re(h(Cx(&1 + i))))`
  (CONJUNCTS_THEN SUBST1_TAC) THENL
   [REWRITE_TAC[GSYM NORM_CEXP] THEN CONJ_TAC THEN AP_TERM_TAC THENL
     [FIRST_X_ASSUM MATCH_MP_TAC THEN REWRITE_TAC[RE_CX] THEN
      REAL_ARITH_TAC;
      TRANS_TAC EQ_TRANS `dirichlet_lfunction q c (Cx(&1 + i))` THEN
      CONJ_TAC THENL
       [CONV_TAC SYM_CONV THEN MATCH_MP_TAC DIRICHLET_LFUNCTION_DSERIES THEN
        ASM_REWRITE_TAC[RE_CX] THEN ASM_REAL_ARITH_TAC;
        FIRST_X_ASSUM MATCH_MP_TAC THEN REWRITE_TAC[RE_CX] THEN
        ASM_REAL_ARITH_TAC]];
    ALL_TAC] THEN
  ABBREV_TAC `a = Re(h(Cx(&1)))` THEN
  ABBREV_TAC `b = Re(h(Cx(&1 + i)))` THEN
  REWRITE_TAC[REAL_ARITH `(&1 + i) - &1 = i`] THEN STRIP_TAC THEN
  SUBGOAL_THEN `exp b * inv E <= exp a /\ exp a <= exp b * E`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "E" THEN
    REWRITE_TAC[GSYM REAL_EXP_NEG; GSYM REAL_EXP_ADD; REAL_EXP_MONO_LE] THEN
    ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `inv(&4 * l) <= exp b /\ exp b <= &4 * l`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [TRANS_TAC REAL_LE_TRANS `i / (&1 + i)` THEN ASM_REWRITE_TAC[] THEN
      ASM_SIMP_TAC[REAL_LE_RDIV_EQ; REAL_ARITH `&0 < i ==> &0 < &1 + i`] THEN
      SUBGOAL_THEN `inv(&4 * l) = i / &2` SUBST1_TAC THENL
       [EXPAND_TAC "i" THEN REWRITE_TAC[REAL_INV_MUL] THEN REAL_ARITH_TAC;
        ALL_TAC] THEN
      MP_TAC(SPECL [`i:real`; `i:real`; `&1`] REAL_LE_LMUL) THEN
      ASM_REAL_ARITH_TAC;
      TRANS_TAC REAL_LE_TRANS `(&1 + i) / i` THEN ASM_REWRITE_TAC[] THEN
      ASM_SIMP_TAC[REAL_LE_LDIV_EQ] THEN ASM_REAL_ARITH_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN `inv((&4 * E) * l) = inv(&4 * l) * inv E` SUBST1_TAC THENL
   [REWRITE_TAC[REAL_INV_MUL] THEN REAL_ARITH_TAC; ALL_TAC] THEN
  MP_TAC(SPECL [`inv(&4 * l)`; `exp b`; `inv(E:real)`] REAL_LE_RMUL) THEN
  MP_TAC(SPECL [`exp b`; `&4 * l`; `E:real`] REAL_LE_RMUL) THEN
  ASM_SIMP_TAC[REAL_LE_INV_EQ; REAL_LT_IMP_LE] THEN ASM_REAL_ARITH_TAC);;

let GRH_LFUNCTION_AT_1_LOWER = prove
 (`?a. &0 < a /\
       !q c. dirichlet_character q c /\ ~(c = chi_0 q)
             ==> a / log(&q) <= norm(dirichlet_lfunction q c (Cx(&1)))`,
  X_CHOOSE_THEN `C:real` STRIP_ASSUME_TAC GRH_LFUNCTION_AT_1_BOUNDS THEN
  EXISTS_TAC `inv C:real` THEN ASM_REWRITE_TAC[REAL_LT_INV_EQ] THEN
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th -> FIRST_X_ASSUM(MP_TAC o C MATCH_MP th)) THEN
  SIMP_TAC[real_div; REAL_INV_MUL]);;

prioritize_real();;
prioritize_num();;
