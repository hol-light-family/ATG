(* ========================================================================= *)
(* The Moebius function and a Dirichlet character: by the generalized        *)
(* Riemann hypothesis, for a non-principal character chi modulo q, the sum   *)
(* of mu(n) chi(n) over n <= x is O(q^e x^(1/2 + e)) for every e > 0, and    *)
(* the series of mu(n) chi(n) / n^s converges to 1 / L(s, chi) in the        *)
(* half-plane Re s > 1/2.                                                    *)
(*                                                                           *)
(*   GRH_MOBIUS_CHARACTER_SUM                                                *)
(*     |- !e. &0 < e                                                         *)
(*            ==> ?C. !q c x.                                                *)
(*                      dirichlet_character q c /\ ~(c = chi_0 q) /\         *)
(*                      &1 <= x                                              *)
(*                      ==> norm(vsum {n | 1 <= n /\ &n <= x}                *)
(*                                    (\n. Cx(mobius n) * c n))              *)
(*                          <= C * &q rpow e * x rpow (&1 / &2 + e)          *)
(*   GRH_MOBIUS_CHARACTER_SERIES                                             *)
(*     |- !q c s. dirichlet_character q c /\ ~(c = chi_0 q) /\               *)
(*                &1 / &2 < Re s                                             *)
(*                ==> ((\n. Cx(mobius n) * c n / Cx(&n) cpow s) sums         *)
(*                     inv(dirichlet_lfunction q c s)) (from 1)              *)
(*                                                                           *)
(* In the usual notation, for a character chi modulo q that is not           *)
(* principal, with mu the Moebius function and L(s, chi) the L-function of   *)
(* chi:                                                                      *)
(*                                                                           *)
(*   sum of mu(n) chi(n) over n <= x  =  O(q^e x^(1/2 + e))     for x >= 1,  *)
(*   mu(1) chi(1) / 1^s + mu(2) chi(2) / 2^s + ...  =  1 / L(s, chi)         *)
(*                                                       for Re s > 1/2,     *)
(*                                                                           *)
(* the first for every e > 0, with a constant that depends on e alone: not   *)
(* on q, on chi or on x. These are the statements of                         *)
(* Extras/mertens_function.ml and Extras/mobius_series.ml with a character:  *)
(* there the Mertens function M(x), the sum of mu(n) over n <= x, is         *)
(* O(x^(1/2 + e)), and the series of mu(n) / n^s converges to 1 / zeta(s)    *)
(* for Re s > 1/2, by the Riemann hypothesis (J. E. Littlewood, Comptes      *)
(* Rendus de l'Academie des Sciences 154 (1912), 263-266; E. C. Titchmarsh,  *)
(* The theory of the Riemann zeta-function, section 14.25). For estimates of *)
(* Dirichlet L-functions under the generalized Riemann hypothesis see        *)
(* H. L. Montgomery and R. C. Vaughan, Multiplicative number theory I,       *)
(* chapter 13. Conversely, the convergence of the series in the half-plane   *)
(* Re s > 1/2 shows that L(s, chi) has no zero there, since the sum of a     *)
(* convergent Dirichlet series is holomorphic. The hypothesis is a theorem   *)
(* of this repository for every Dirichlet character                          *)
(* (ERH_GRH_DIRICHLET_L_ZEROS of RH/grh_lfun.ml), so the statements have no  *)
(* hypothesis. In them:                                                      *)
(*                                                                           *)
(* - dirichlet_character q c (100/dirichlet.ml of HOL Light) says that       *)
(*   c:num->complex is a Dirichlet character modulo q: c(n + q) = c(n),      *)
(*   c(m n) = c(m) c(n), and c(n) = 0 exactly if n is not prime to q. chi_0  *)
(*   q is the principal character, 1 at the numbers prime to q; a character  *)
(*   other than chi_0 q exists only for q >= 3. The character need not be    *)
(*   primitive.                                                              *)
(* - mobius (Library/multiplicative.ml) is the Moebius function with real    *)
(*   values: mobius n is (-1)^r if n is the product of r different primes,   *)
(*   and 0 if the square of a prime divides n; mobius 1 = 1.                 *)
(* - dirichlet_lfunction q c (Multivariate/zeta.ml) is the L-function of the *)
(*   character, continued to the whole plane. For a character that is not    *)
(*   principal it is entire, and in the half-plane Re s > 0 it is the sum    *)
(*   dseries c s of the series of chi(n) / n^s                               *)
(*   (HOLOMORPHIC_ON_DIRICHLET_LFUNCTION_NONPRINCIPAL and                    *)
(*   DIRICHLET_LFUNCTION_DSERIES of Sieve/lfun_continuation.ml).             *)
(* - vsum is the sum of a finite family of complex numbers, and              *)
(*   (f sums l) (from 1) says that the series f 1 + f 2 + ... converges to   *)
(*   l. Cx embeds the real numbers in the complex numbers and & the natural  *)
(*   numbers in the real numbers; x rpow y is x^y for real numbers, and      *)
(*   Cx(&n) cpow s is n^s, that is, exp(s log n).                            *)
(* - The principal character is excluded: its L-function has a pole at 1.    *)
(*   For the modulus 1, where the principal character is the constant 1 and  *)
(*   its L-function is the zeta function, the statements of this kind are    *)
(*   MERTENS_FUNCTION_BOUND and MOBIUS_SERIES_HALFPLANE of the two files     *)
(*   named above.                                                            *)
(*                                                                           *)
(* For Re s > 1 the series of mu chi converges absolutely, for every         *)
(* character and without any hypothesis, and its sum is the inverse of the   *)
(* sum of the series of chi:                                                 *)
(*                                                                           *)
(*   MCS_MOBIUS_DSERIES                                                      *)
(*     |- !q c s. dirichlet_character q c /\ &1 < Re s                       *)
(*                ==> dseries (\n. Cx(mobius n) * c n) s = inv(dseries c s)  *)
(*                                                                           *)
(* The route. The two theorems are cases of two general theorems on a        *)
(* sequence a(n) and a function G that is holomorphic in the half-plane      *)
(* Re s > 1/2 and is the sum of the series of a(n) / n^s for Re s > 1. In    *)
(* the bounds s = sigma + i t.                                               *)
(*                                                                           *)
(* - If |a(n)| <= 1 for all n, and |G(s)| <= B (|t| + 2)^e for               *)
(*   sigma >= 1/2 + d, where 0 < e <= 1 and d > 0, then for x >= 1 the sum   *)
(*   of a(n) over n <= x is at most (129 + 30 B / e) (x + 1)^(1/2 + d + 4 e) *)
(*   in absolute value (MF_PARTIAL_SUMS_HALFPLANE of                         *)
(*   Extras/mertens_function.ml: Perron's formula for a trapezoid weight,    *)
(*   and Cauchy's theorem on a rectangle).                                   *)
(* - If for every e > 0 the sums of a(n) over n <= N are O(N^(1/2 + e)),     *)
(*   then the series of a(n) / n^s converges to G(s) for Re s > 1/2          *)
(*   (MF_SERIES_HALFPLANE of Extras/mobius_series.ml: partial summation and  *)
(*   analytic continuation).                                                 *)
(*                                                                           *)
(* Here a(n) = mu(n) chi(n) and G(s) = 1 / L(s, chi).                        *)
(*                                                                           *)
(* - The coefficients: |mu(n) chi(n)| <= 1 (MCS_MOBIUS_NORM).                *)
(* - The series for Re s > 1, for every character. The product of two        *)
(*   Dirichlet series is the series of the convolution of their              *)
(*   coefficients (DSERIES_MUL of Sieve/dseries.ml). For mu chi and chi the  *)
(*   convolution at n is the sum of mu(d) chi(d) chi(n / d) over the         *)
(*   divisors d of n, that is, chi(n) times the sum of mu(d) over the        *)
(*   divisors of n, which is 1 for n = 1 and 0 for every other n             *)
(*   (DIVISORSUM_MOBIUS of Library/multiplicative.ml). So the product of the *)
(*   two series is 1 (MCS_MOBIUS_PRODUCT), and the series of mu chi is the   *)
(*   inverse of the series of chi (MCS_MOBIUS_DSERIES).                      *)
(* - The function 1 / L(s, chi). By the generalized Riemann hypothesis       *)
(*   L(s, chi) has no zero in the half-plane Re s > 1/2                      *)
(*   (LFL_LFUNCTION_HALFPLANE_HYPS of Extras/lindelof_lfunctions.ml, from    *)
(*   GRH_LFUNCTION_ZERO_HALF of Extras/grh_character_sums.ml), so            *)
(*   1 / L(s, chi) is holomorphic there; and for Re s > 1 it is the sum of   *)
(*   the series of mu chi (MCS_INV_LFUNCTION).                               *)
(* - The bound. For e > 0 and d > 0 there is a constant C with               *)
(*   |1 / L(s, chi)| <= C (q (|t| + 2))^e for sigma >= 1/2 + d, for all q,   *)
(*   chi and t (GRH_LFUNCTION_HALFPLANE_BOUND of                             *)
(*   Extras/lindelof_lfunctions.ml). This is the bound of the first general  *)
(*   theorem with B = C q^e. The modulus enters here and nowhere else, and   *)
(*   the general theorem is linear in B: so the sums are uniform in q.       *)
(* - The sums. Given e > 0 let r = min(e, 1) / 8, and take the bound with r  *)
(*   for e and with d = 4 r. The first general theorem gives a sum of at     *)
(*   most (129 + 30 C q^r / r) (x + 1)^(1/2 + 8 r) in absolute value; and    *)
(*   q^r <= q^e, 1 <= q^e, (x + 1)^(1/2 + 8 r) <= (2 x)^(1/2 + e). This is   *)
(*   GRH_MOBIUS_CHARACTER_SUM.                                               *)
(* - The series. At the natural numbers the sums are at most                 *)
(*   C q^e N^(1/2 + e) (MCS_MOBIUS_SUM_NUM), which is what the second        *)
(*   general theorem asks for, the modulus being fixed; and for Re s > 1 the *)
(*   series converges absolutely (DSERIES_SUMS_ABS of Sieve/dseries.ml), to  *)
(*   1 / L(s, chi). This is GRH_MOBIUS_CHARACTER_SERIES.                     *)
(*                                                                           *)
(* The generalized Riemann hypothesis is used for the zeros of L(s, chi)     *)
(* (the function 1 / L(s, chi) has no pole in the half-plane Re s > 1/2)     *)
(* and for the bound of 1 / L(s, chi) there, which                           *)
(* Extras/lindelof_lfunctions.ml derives from it.                            *)
(*                                                                           *)
(* Lemmas:                                                                   *)
(*   MCS_MOBIUS_NORM       |mu(n) chi(n)| <= 1                               *)
(*   MCS_MOBIUS_PRODUCT    for Re s > 1 the series of mu chi times the       *)
(*                         series of chi is 1                                *)
(*   MCS_INV_LFUNCTION     1 / L(s, chi) is holomorphic in the half-plane    *)
(*                         Re s > 1/2, and the series of mu chi for Re s > 1 *)
(*   MCS_MOBIUS_SUM_NUM    the first theorem at the natural numbers          *)
(*                                                                           *)
(* Needs: Extras/lindelof_lfunctions.ml (GRH_LFUNCTION_HALFPLANE_BOUND,      *)
(* LFL_LFUNCTION_HALFPLANE_HYPS), Extras/mertens_function.ml                 *)
(* (MF_PARTIAL_SUMS_HALFPLANE) and Extras/mobius_series.ml                   *)
(* (MF_SERIES_HALFPLANE); Sieve/lfun_continuation.ml of this repository      *)
(* (DIRICHLET_LFUNCTION_DSERIES). Of HOL Light: Sieve/dseries.ml (dseries,   *)
(* DSERIES_MUL, DSERIES_EQ, DSERIES_SUMS_ABS), Sieve/characters.ml           *)
(* (DIRICHLET_CHARACTER_NORM_LE), 100/dirichlet.ml (dirichlet_character,     *)
(* chi_0, DIRICHLET_CHARACTER_MUL, DIRICHLET_CHARACTER_EQ_1,                 *)
(* DIRICHLET_CHARACTER_NONPRINCIPAL_NONTRIVIAL), Library/multiplicative.ml   *)
(* (mobius, REAL_ABS_MOBIUS, DIVISORSUM_MOBIUS), Multivariate/zeta.ml        *)
(* (dirichlet_lfunction), Multivariate/canal.ml (HOLOMORPHIC_ON_INV),        *)
(* Multivariate/topology.ml (sums, SERIES_VSUM) and                          *)
(* Multivariate/transcendentals.ml (rpow and its laws) with the files below  *)
(* them (complex numbers, vsum), which the first of the files named here     *)
(* loads.                                                                    *)
(* Priority: real.                                                           *)
(* ========================================================================= *)

type_invention_error := false;;
needs "Extras/lindelof_lfunctions.ml";;
type_invention_error := false;;
needs "Extras/mertens_function.ml";;
type_invention_error := false;;
needs "Extras/mobius_series.ml";;
type_invention_error := false;;
needs "Library/multiplicative.ml";;
needs "100/dirichlet.ml";;
needs "Multivariate/zeta.ml";;
needs "Sieve/dseries.ml";;
needs "Sieve/characters.ml";;
needs "Sieve/lfun_continuation.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* The Dirichlet series of mu chi, for every character chi modulo q.         *)
(*                                                                           *)
(* MCS_MOBIUS_NORM: |mu(n) chi(n)| <= 1, as |mu(n)| <= 1 (REAL_ABS_MOBIUS)   *)
(* and |chi(n)| <= 1 (DIRICHLET_CHARACTER_NORM_LE).                          *)
(* MCS_MOBIUS_PRODUCT: for Re s > 1 the product of the series of mu chi and  *)
(* of chi is 1. By DSERIES_MUL it is the series of the convolution, the sum  *)
(* of mu(d) chi(d) chi(n / d) over the divisors d of n; this is chi(n) times *)
(* the sum of mu over the divisors of n, as chi(d) chi(n / d) = chi(n), and  *)
(* that sum is 1 for n = 1 and 0 otherwise (DIVISORSUM_MOBIUS). The series   *)
(* with the first coefficient chi(1) = 1 and the others 0 has the sum 1.     *)
(* MCS_MOBIUS_DSERIES: so the series of mu chi is the inverse of the series  *)
(* of chi, which is not 0.                                                   *)
(* ------------------------------------------------------------------------- *)

let MCS_MOBIUS_NORM = prove
 (`!q c n. dirichlet_character q c ==> norm(Cx(mobius n) * c n) <= &1`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[COMPLEX_NORM_MUL; COMPLEX_NORM_CX] THEN
  GEN_REWRITE_TAC RAND_CONV [GSYM REAL_MUL_LID] THEN
  MATCH_MP_TAC REAL_LE_MUL2 THEN
  REWRITE_TAC[REAL_ABS_POS; NORM_POS_LE; REAL_ABS_MOBIUS] THEN
  ASM_MESON_TAC[DIRICHLET_CHARACTER_NORM_LE]);;

let MCS_MOBIUS_PRODUCT = prove
 (`!q c s. dirichlet_character q c /\ &1 < Re s
           ==> dseries (\n. Cx(mobius n) * c n) s * dseries c s = Cx(&1)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`\n:num. Cx(mobius n) * (c:num->complex) n`;
                 `c:num->complex`; `&1`; `&1`; `0`; `s:complex`]
    DSERIES_MUL) THEN
  ASM_REWRITE_TAC[real_pow; REAL_MUL_RID] THEN
  ANTS_TAC THENL
   [ASM_MESON_TAC[MCS_MOBIUS_NORM; DIRICHLET_CHARACTER_NORM_LE];
    DISCH_THEN(SUBST1_TAC o SYM)] THEN
  MATCH_MP_TAC EQ_TRANS THEN
  EXISTS_TAC `dseries (\n. if n = 1 then Cx(&1) else Cx(&0)) s` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC DSERIES_EQ THEN X_GEN_TAC `n:num` THEN DISCH_TAC THEN
    REWRITE_TAC[] THEN
    SUBGOAL_THEN `~(n = 0)` ASSUME_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
    MATCH_MP_TAC EQ_TRANS THEN
    EXISTS_TAC
     `vsum {d | d divides n} (\d. Cx(mobius d) * (c:num->complex) n)` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC VSUM_EQ THEN REWRITE_TAC[IN_ELIM_THM] THEN
      X_GEN_TAC `d:num` THEN DISCH_TAC THEN
      REWRITE_TAC[GSYM COMPLEX_MUL_ASSOC] THEN AP_TERM_TAC THEN
      FIRST_ASSUM(fun th ->
        REWRITE_TAC[GSYM(MATCH_MP DIRICHLET_CHARACTER_MUL th)]) THEN
      AP_TERM_TAC THEN ASM_MESON_TAC[DIVIDES_DIV_MULT; MULT_SYM];
      ALL_TAC] THEN
    ASM_SIMP_TAC[VSUM_COMPLEX_RMUL; FINITE_DIVISORS; VSUM_CX] THEN
    MP_TAC(SPEC `n:num` DIVISORSUM_MOBIUS) THEN
    ASM_REWRITE_TAC[ETA_AX] THEN DISCH_THEN SUBST1_TAC THEN
    COND_CASES_TAC THEN
    ASM_REWRITE_TAC[COMPLEX_MUL_LZERO; COMPLEX_MUL_LID] THEN
    ASM_MESON_TAC[DIRICHLET_CHARACTER_EQ_1];
    ALL_TAC] THEN
  REWRITE_TAC[dseries] THEN MATCH_MP_TAC INFSUM_UNIQUE THEN
  MATCH_MP_TAC SERIES_VSUM THEN EXISTS_TAC `{1}` THEN
  SIMP_TAC[FINITE_SING; SING_SUBSET; IN_FROM; LE_REFL; IN_SING; VSUM_SING;
           CPOW_1; complex_div; COMPLEX_INV_1; COMPLEX_MUL_LID;
           COMPLEX_MUL_LZERO; COMPLEX_VEC_0]);;

let MCS_MOBIUS_DSERIES = prove
 (`!q c s. dirichlet_character q c /\ &1 < Re s
           ==> dseries (\n. Cx(mobius n) * c n) s = inv(dseries c s)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`q:num`; `c:num->complex`; `s:complex`]
    MCS_MOBIUS_PRODUCT) THEN
  ASM_REWRITE_TAC[] THEN CONV_TAC COMPLEX_FIELD);;

(* ------------------------------------------------------------------------- *)
(* The function 1 / L(s, chi) for a non-principal character chi.             *)
(*                                                                           *)
(* MCS_INV_LFUNCTION: it is holomorphic in the half-plane Re s > 1/2, where  *)
(* dirichlet_lfunction q c is holomorphic and has no zero                    *)
(* (LFL_LFUNCTION_HALFPLANE_HYPS of Extras/lindelof_lfunctions.ml: the       *)
(* generalized Riemann hypothesis), and for Re s > 1 it is the Dirichlet     *)
(* series of mu chi, as dirichlet_lfunction q c s = dseries c s there        *)
(* (MCS_MOBIUS_DSERIES, DIRICHLET_LFUNCTION_DSERIES).                        *)
(* ------------------------------------------------------------------------- *)

let MCS_INV_LFUNCTION = prove
 (`!q c. dirichlet_character q c /\ ~(c = chi_0 q)
         ==> (\s. inv(dirichlet_lfunction q c s)) holomorphic_on
             {s | Re s > &1 / &2} /\
             (!s. &1 < Re s
                  ==> inv(dirichlet_lfunction q c s) =
                      dseries (\n. Cx(mobius n) * c n) s)`,
  REPEAT STRIP_TAC THENL
   [MATCH_MP_TAC HOLOMORPHIC_ON_INV THEN
    MP_TAC(SPECL [`q:num`; `c:num->complex`]
      LFL_LFUNCTION_HALFPLANE_HYPS) THEN
    ASM_SIMP_TAC[ETA_AX; IN_ELIM_THM; real_gt];
    MP_TAC(SPECL [`q:num`; `c:num->complex`; `s:complex`]
      MCS_MOBIUS_DSERIES) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN AP_TERM_TAC THEN
    MATCH_MP_TAC DIRICHLET_LFUNCTION_DSERIES THEN ASM_REWRITE_TAC[] THEN
    ASM_REAL_ARITH_TAC]);;

(* ------------------------------------------------------------------------- *)
(* The sums of mu(n) chi(n) over n <= x, for a character chi modulo q that   *)
(* is not principal. Given e > 0 let r = min(e, 1) / 8, and let C be the     *)
(* constant of GRH_LFUNCTION_HALFPLANE_BOUND for r and d = 4 r, so that      *)
(* |1 / L(s, chi)| <= C (q (|t| + 2))^r for Re s >= 1/2 + 4 r. Then          *)
(* MF_PARTIAL_SUMS_HALFPLANE applies to the sequence mu(n) chi(n) and the    *)
(* function 1 / L(s, chi) with B = |C| q^r, with r for e and with d = 4 r;   *)
(* its other hypotheses are MCS_MOBIUS_NORM and MCS_INV_LFUNCTION. With      *)
(* J = |C| / r the sum is at most                                            *)
(*     (129 + 30 J q^r) (x + 1)^(1/2 + 4 r + 4 r)                            *)
(* in absolute value. As q >= 1 and r <= e, q^r <= q^e and 1 <= q^e, so the  *)
(* first factor is at most (129 + 30 J) q^e; and as 8 r <= e and             *)
(* 1 <= x + 1 <= 2 x,                                                        *)
(*     (x + 1)^(1/2 + 8 r) <= (x + 1)^(1/2 + e) <= 2^(1/2 + e) x^(1/2 + e).  *)
(* ------------------------------------------------------------------------- *)

let GRH_MOBIUS_CHARACTER_SUM = prove
 (`!e. &0 < e
       ==> ?C. !q c x.
                 dirichlet_character q c /\ ~(c = chi_0 q) /\ &1 <= x
                 ==> norm(vsum {n | 1 <= n /\ &n <= x}
                               (\n. Cx(mobius n) * c n))
                     <= C * &q rpow e * x rpow (&1 / &2 + e)`,
  X_GEN_TAC `e:real` THEN DISCH_TAC THEN
  ABBREV_TAC `r = min e (&1) / &8` THEN
  SUBGOAL_THEN
   `&0 < r /\ r <= &1 /\ &0 < &4 * r /\ r <= e /\
    &1 / &2 + &4 * r + &4 * r <= &1 / &2 + e`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "r" THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  MP_TAC(SPECL [`r:real`; `&4 * r`] GRH_LFUNCTION_HALFPLANE_BOUND) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_TAC `C:real`) THEN
  EXISTS_TAC `(&129 + &30 * abs C / r) * &2 rpow (&1 / &2 + e)` THEN
  MAP_EVERY X_GEN_TAC [`q:num`; `c:num->complex`; `x:real`] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN `&1 <= &q` ASSUME_TAC THENL
   [REWRITE_TAC[REAL_OF_NUM_LE] THEN
    ASM_MESON_TAC[DIRICHLET_CHARACTER_NONPRINCIPAL_NONTRIVIAL; LE_1];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`\n. Cx(mobius n) * (c:num->complex) n`;
                 `\s. inv(dirichlet_lfunction q c s)`;
                 `abs C * &q rpow r`; `r:real`; `&4 * r`]
    MF_PARTIAL_SUMS_HALFPLANE) THEN
  ASM_SIMP_TAC[MCS_INV_LFUNCTION] THEN ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [ASM_MESON_TAC[MCS_MOBIUS_NORM];
      MATCH_MP_TAC REAL_LE_MUL THEN REWRITE_TAC[REAL_ABS_POS] THEN
      MATCH_MP_TAC RPOW_POS_LE THEN ASM_REAL_ARITH_TAC;
      X_GEN_TAC `s:complex` THEN DISCH_TAC THEN
      FIRST_X_ASSUM(MP_TAC o SPECL
       [`q:num`; `c:num->complex`; `s:complex`]) THEN
      ASM_REWRITE_TAC[RPOW_MUL] THEN DISCH_THEN(MP_TAC o CONJUNCT2) THEN
      MATCH_MP_TAC(REWRITE_RULE[IMP_CONJ_ALT] REAL_LE_TRANS) THEN
      REWRITE_TAC[GSYM REAL_MUL_ASSOC] THEN MATCH_MP_TAC REAL_LE_RMUL THEN
      CONJ_TAC THENL [REAL_ARITH_TAC; ALL_TAC] THEN
      MATCH_MP_TAC REAL_LE_MUL THEN CONJ_TAC THEN
      MATCH_MP_TAC RPOW_POS_LE THEN ASM_REAL_ARITH_TAC];
    ALL_TAC] THEN
  DISCH_THEN(MP_TAC o SPEC `x:real`) THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC(REWRITE_RULE[IMP_CONJ_ALT] REAL_LE_TRANS) THEN
  REWRITE_TAC[REAL_ARITH `(x * y) / z = (x / z) * y`] THEN
  ABBREV_TAC `J = abs C / r` THEN
  SUBGOAL_THEN
   `&0 <= J /\ &0 <= &q rpow r /\ &q rpow r <= &q rpow e /\
    &1 <= &q rpow e /\
    &0 <= (x + &1) rpow (&1 / &2 + &4 * r + &4 * r) /\
    (x + &1) rpow (&1 / &2 + &4 * r + &4 * r)
    <= &2 rpow (&1 / &2 + e) * x rpow (&1 / &2 + e)`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "J" THEN REWRITE_TAC[GSYM RPOW_MUL] THEN REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC REAL_LE_DIV;
      MATCH_MP_TAC RPOW_POS_LE;
      MATCH_MP_TAC RPOW_MONO_LE;
      MATCH_MP_TAC RPOW_LE_1;
      MATCH_MP_TAC RPOW_POS_LE;
      MATCH_MP_TAC REAL_LE_TRANS THEN
      EXISTS_TAC `(x + &1) rpow (&1 / &2 + e)` THEN CONJ_TAC THENL
       [MATCH_MP_TAC RPOW_MONO_LE; MATCH_MP_TAC RPOW_LE2]] THEN
    ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  MATCH_MP_TAC REAL_LE_TRANS THEN
  EXISTS_TAC
   `((&129 + &30 * J) * &q rpow e) *
    &2 rpow (&1 / &2 + e) * x rpow (&1 / &2 + e)` THEN
  CONJ_TAC THENL [ALL_TAC; REAL_ARITH_TAC] THEN
  MATCH_MP_TAC REAL_LE_MUL2 THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(SPECL [`J:real`; `&q rpow r`; `&q rpow e`] REAL_LE_LMUL) THEN
  MP_TAC(SPECL [`J:real`; `&q rpow r`] REAL_LE_MUL) THEN
  ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* The same at the natural numbers. For n >= 1 it is the case x = n, where   *)
(* the m with 1 <= m and m <= n are those of 1..n; for n = 0 both sides      *)
(* are 0.                                                                    *)
(* ------------------------------------------------------------------------- *)

let MCS_MOBIUS_SUM_NUM = prove
 (`!e. &0 < e
       ==> ?C. !q c n.
                 dirichlet_character q c /\ ~(c = chi_0 q)
                 ==> norm(vsum(1..n) (\m. Cx(mobius m) * c m))
                     <= C * &q rpow e * &n rpow (&1 / &2 + e)`,
  GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(X_CHOOSE_TAC `C:real` o MATCH_MP GRH_MOBIUS_CHARACTER_SUM) THEN
  EXISTS_TAC `C:real` THEN
  MAP_EVERY X_GEN_TAC [`q:num`; `c:num->complex`; `n:num`] THEN STRIP_TAC THEN
  ASM_CASES_TAC `n = 0` THENL
   [ASM_SIMP_TAC[VSUM_CLAUSES_NUMSEG; ARITH_EQ; RPOW_ZERO; NORM_0;
                 REAL_MUL_RZERO; REAL_LE_REFL;
                 REAL_ARITH `&0 < e ==> ~(&1 / &2 + e = &0)`];
    FIRST_X_ASSUM(MP_TAC o SPECL [`q:num`; `c:num->complex`; `&n`]) THEN
    ASM_SIMP_TAC[REAL_OF_NUM_LE; LE_1; GSYM numseg]]);;

(* ------------------------------------------------------------------------- *)
(* The series of mu(n) chi(n) / n^s in the half-plane Re s > 1/2:            *)
(* MF_SERIES_HALFPLANE of Extras/mobius_series.ml for a(n) = mu(n) chi(n)    *)
(* and G(s) = 1 / L(s, chi). Its hypotheses: for every e > 0 the sums of a   *)
(* over 1..n are at most (C q^e) n^(1/2 + e) (MCS_MOBIUS_SUM_NUM); G is      *)
(* holomorphic in the half-plane Re s > 1/2 (MCS_INV_LFUNCTION); and for     *)
(* Re s > 1 the series of a(n) / n^s converges to dseries a s                *)
(* (DSERIES_SUMS_ABS, as |a(n)| <= 1), which is G(s) (MCS_INV_LFUNCTION).    *)
(* ------------------------------------------------------------------------- *)

let GRH_MOBIUS_CHARACTER_SERIES = prove
 (`!q c s. dirichlet_character q c /\ ~(c = chi_0 q) /\ &1 / &2 < Re s
           ==> ((\n. Cx(mobius n) * c n / Cx(&n) cpow s) sums
                inv(dirichlet_lfunction q c s)) (from 1)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`\n. Cx(mobius n) * (c:num->complex) n`;
                 `\s. inv(dirichlet_lfunction q c s)`]
    MF_SERIES_HALFPLANE) THEN
  ASM_SIMP_TAC[MCS_INV_LFUNCTION; complex_div; GSYM COMPLEX_MUL_ASSOC] THEN
  ANTS_TAC THENL
   [ALL_TAC; DISCH_THEN(MP_TAC o SPEC `s:complex`) THEN ASM_REWRITE_TAC[]] THEN
  CONJ_TAC THENL
   [X_GEN_TAC `e:real` THEN
    DISCH_THEN(X_CHOOSE_TAC `C:real` o MATCH_MP MCS_MOBIUS_SUM_NUM) THEN
    EXISTS_TAC `C * &q rpow e` THEN ASM_SIMP_TAC[GSYM REAL_MUL_ASSOC];
    X_GEN_TAC `w:complex` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`\n. Cx(mobius n) * (c:num->complex) n`; `&1`; `0`;
                   `w:complex`] DSERIES_SUMS_ABS) THEN
    ASM_REWRITE_TAC[real_pow; REAL_MUL_RID; complex_div;
                    GSYM COMPLEX_MUL_ASSOC] THEN
    DISCH_THEN MATCH_MP_TAC THEN ASM_MESON_TAC[MCS_MOBIUS_NORM]]);;

prioritize_real();;
prioritize_num();;
