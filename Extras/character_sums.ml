(* ========================================================================= *)
(* The sums of a Dirichlet character: by the generalized Riemann hypothesis, *)
(* for a non-principal character chi modulo q, the sum of chi(n) over n <= x *)
(* is O(q^e x^(1/2 + e)) for every e > 0.                                    *)
(*                                                                           *)
(*   GRH_CHARACTER_SUM_BOUND                                                 *)
(*     |- !e. &0 < e                                                         *)
(*            ==> ?C. !q c x.                                                *)
(*                      dirichlet_character q c /\ ~(c = chi_0 q) /\         *)
(*                      &1 <= x                                              *)
(*                      ==> norm(vsum {n | 1 <= n /\ &n <= x} c)             *)
(*                          <= C * &q rpow e * x rpow (&1 / &2 + e)          *)
(*                                                                           *)
(* In the usual notation, for a character chi modulo q that is not           *)
(* principal:                                                                *)
(*                                                                           *)
(*   sum of chi(n) over n <= x  =  O(q^e x^(1/2 + e))          for x >= 1,   *)
(*                                                                           *)
(* for every e > 0, with a constant that depends on e alone: not on q, on    *)
(* chi or on x. This is the statement GRH_MOBIUS_CHARACTER_SUM of            *)
(* Extras/mobius_character_sums.ml, for the sums of mu(n) chi(n), without    *)
(* the Moebius function mu, and the proof is the same with the function      *)
(* L(s, chi) in the place of 1 / L(s, chi). Without a hypothesis the sums of *)
(* a non-principal character are at most q in absolute value, the sum over   *)
(* a period being 0 (NONPRINCIPAL_PARTIAL_SUM_BOUND of Sieve/lfun.ml of HOL  *)
(* Light), and at most 2 sqrt q (1 + log q) by the inequality of Polya and   *)
(* Vinogradov (POLYA_VINOGRADOV of Sieve/polya_vinogradov.ml of HOL Light);  *)
(* for x = q^a with a fixed a, 0 < a < 1, and e small, the bound of this     *)
(* file is smaller than both, and than the number x of the terms.            *)
(* Under the hypothesis H. L. Montgomery and R. C. Vaughan ("Exponential     *)
(* sums with multiplicative coefficients", Inventiones mathematicae 43,      *)
(* 1977) have a bound of the order of sqrt q log log q; it is not proved     *)
(* here. The statement is a consequence of the generalized Riemann           *)
(* hypothesis, which is a theorem of this repository for every Dirichlet     *)
(* character (ERH_GRH_DIRICHLET_L_ZEROS of RH/grh_lfun.ml): so it has no     *)
(* hypothesis. In it:                                                        *)
(*                                                                           *)
(* - dirichlet_character q c (100/dirichlet.ml of HOL Light) says that       *)
(*   c:num->complex is a Dirichlet character modulo q: c(n + q) = c(n),      *)
(*   c(m n) = c(m) c(n), and c(n) = 0 exactly if n is not prime to q. chi_0  *)
(*   q is the principal character, 1 at the numbers prime to q; a character  *)
(*   other than chi_0 q exists only for q >= 3. The character need not be    *)
(*   primitive.                                                              *)
(* - vsum is the sum of a finite family of complex numbers; the n with       *)
(*   1 <= n and &n <= x are the natural numbers from 1 to the real number x. *)
(*   & embeds the natural numbers in the real numbers, and x rpow y is x^y   *)
(*   for real numbers.                                                       *)
(* - The principal character is excluded: its sum over n <= x is the number  *)
(*   of the n <= x that are prime to q.                                      *)
(*                                                                           *)
(* The route. The theorem is a case of a general theorem on a sequence a(n)  *)
(* and a function G that is holomorphic in the half-plane Re s > 1/2 and is  *)
(* the sum of the series of a(n) / n^s for Re s > 1. In the bounds           *)
(* s = sigma + i t.                                                          *)
(*                                                                           *)
(* - If |a(n)| <= 1 for all n, and |G(s)| <= B (|t| + 2)^e for               *)
(*   sigma >= 1/2 + d, where 0 < e <= 1 and d > 0, then for x >= 1 the sum   *)
(*   of a(n) over n <= x is at most (129 + 30 B / e) (x + 1)^(1/2 + d + 4 e) *)
(*   in absolute value (MF_PARTIAL_SUMS_HALFPLANE of                         *)
(*   Extras/mertens_function.ml: Perron's formula for a trapezoid weight,    *)
(*   and Cauchy's theorem on a rectangle).                                   *)
(*                                                                           *)
(* Here a(n) = chi(n) and G(s) = L(s, chi).                                  *)
(*                                                                           *)
(* - The coefficients: |chi(n)| <= 1 (DIRICHLET_CHARACTER_NORM_LE of         *)
(*   Sieve/characters.ml).                                                   *)
(* - The function. dirichlet_lfunction q c (Multivariate/zeta.ml), the       *)
(*   L-function of a non-principal character on the whole plane, is entire,  *)
(*   and for Re s > 0 it is the sum dseries c s of the series of             *)
(*   chi(n) / n^s (HOLOMORPHIC_ON_DIRICHLET_LFUNCTION_NONPRINCIPAL and       *)
(*   DIRICHLET_LFUNCTION_DSERIES of Sieve/lfun_continuation.ml).             *)
(* - The bound. For e > 0 and d > 0 there is a constant C with               *)
(*   |L(s, chi)| <= C (q (|t| + 2))^e for sigma >= 1/2 + d, for all q, chi   *)
(*   and t (GRH_LFUNCTION_HALFPLANE_BOUND of                                 *)
(*   Extras/lindelof_lfunctions.ml). This is the bound of the general        *)
(*   theorem with B = |C| q^e. The modulus enters here and nowhere else, and *)
(*   the general theorem is linear in B: so the sums are uniform in q.       *)
(* - The sums. Given e > 0 let r = min(e, 1) / 8, and take the bound with r  *)
(*   for e and with d = 4 r. The general theorem gives a sum of at most      *)
(*   (129 + 30 |C| q^r / r) (x + 1)^(1/2 + 8 r) in absolute value; and       *)
(*   q^r <= q^e, 1 <= q^e, (x + 1)^(1/2 + 8 r) <= (2 x)^(1/2 + e).           *)
(*                                                                           *)
(* The generalized Riemann hypothesis is used for the bound of L(s, chi) in  *)
(* the half-planes Re s >= 1/2 + d, which Extras/lindelof_lfunctions.ml      *)
(* derives from it: L(s, chi) has no zero in the half-plane Re s > 1/2.      *)
(*                                                                           *)
(* Needs: Extras/lindelof_lfunctions.ml (GRH_LFUNCTION_HALFPLANE_BOUND) and  *)
(* Extras/mertens_function.ml (MF_PARTIAL_SUMS_HALFPLANE);                   *)
(* Sieve/lfun_continuation.ml of this repository                             *)
(* (HOLOMORPHIC_ON_DIRICHLET_LFUNCTION_NONPRINCIPAL,                         *)
(* DIRICHLET_LFUNCTION_DSERIES). Of HOL Light: Sieve/characters.ml           *)
(* (DIRICHLET_CHARACTER_NORM_LE), 100/dirichlet.ml (dirichlet_character,     *)
(* chi_0, DIRICHLET_CHARACTER_NONPRINCIPAL_NONTRIVIAL), ANT/algmisc.ml       *)
(* (REAL_LE_LMUL_ABS), Multivariate/zeta.ml (dirichlet_lfunction) and        *)
(* Multivariate/transcendentals.ml (rpow and its laws: RPOW_MUL,             *)
(* RPOW_POS_LE, RPOW_MONO_LE, RPOW_LE_1, RPOW_LE2) with the files below them *)
(* (complex numbers, vsum), which the first of the files named here loads.   *)
(* Priority: real.                                                           *)
(* ========================================================================= *)

type_invention_error := false;;
needs "Extras/lindelof_lfunctions.ml";;
type_invention_error := false;;
needs "Extras/mertens_function.ml";;
type_invention_error := false;;
needs "Multivariate/transcendentals.ml";;
type_invention_error := false;;
needs "Multivariate/zeta.ml";;
type_invention_error := false;;
needs "100/dirichlet.ml";;
type_invention_error := false;;
needs "ANT/algmisc.ml";;
type_invention_error := false;;
needs "Sieve/characters.ml";;
type_invention_error := false;;
needs "Sieve/lfun_continuation.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* The sums of chi(n) over n <= x, for a character chi modulo q that is not  *)
(* principal. Given e > 0 let r = min(e, 1) / 8, and let C be the constant   *)
(* of GRH_LFUNCTION_HALFPLANE_BOUND for r and d = 4 r, so that               *)
(* |L(s, chi)| <= C (q (|t| + 2))^r = C q^r (|t| + 2)^r for                  *)
(* Re s >= 1/2 + 4 r. Then MF_PARTIAL_SUMS_HALFPLANE applies to the sequence *)
(* chi(n) and the function L(s, chi) with B = |C| q^r, with r for e and      *)
(* with d = 4 r (C <= |C|: REAL_LE_LMUL_ABS). With J = 30 |C| / r the sum    *)
(* is at most                                                                *)
(*     (129 + J q^r) (x + 1)^(1/2 + 4 r + 4 r)                               *)
(* in absolute value. As q >= 1 and r <= e, q^r <= q^e and 1 <= q^e, so      *)
(* the first factor is at most (129 + J) q^e; and as 8 r <= e and            *)
(* 1 <= x + 1 <= 2 x,                                                        *)
(*     (x + 1)^(1/2 + 8 r) <= (x + 1)^(1/2 + e) <= (2 x)^(1/2 + e)           *)
(*                          = 2^(1/2 + e) x^(1/2 + e).                       *)
(* ------------------------------------------------------------------------- *)

let GRH_CHARACTER_SUM_BOUND = prove
 (`!e. &0 < e
       ==> ?C. !q c x.
                 dirichlet_character q c /\ ~(c = chi_0 q) /\ &1 <= x
                 ==> norm(vsum {n | 1 <= n /\ &n <= x} c)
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
  MAP_EVERY X_GEN_TAC [`q:num`; `c:num->complex`; `x:real`] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `&0 <= &30 * abs C / r /\ &0 <= &q rpow r /\ &q rpow r <= &q rpow e /\
    &1 <= &q rpow e`
  STRIP_ASSUME_TAC THENL
   [SUBGOAL_THEN `&1 <= &q` ASSUME_TAC THENL
     [REWRITE_TAC[REAL_OF_NUM_LE] THEN
      ASM_MESON_TAC[DIRICHLET_CHARACTER_NONPRINCIPAL_NONTRIVIAL; LE_1];
      ALL_TAC] THEN
    REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC REAL_LE_MUL THEN CONJ_TAC THENL
       [REAL_ARITH_TAC; MATCH_MP_TAC REAL_LE_DIV];
      MATCH_MP_TAC RPOW_POS_LE;
      MATCH_MP_TAC RPOW_MONO_LE;
      MATCH_MP_TAC RPOW_LE_1] THEN
    ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(ISPECL [`c:num->complex`; `dirichlet_lfunction q c`;
                 `abs C * &q rpow r`; `r:real`; `&4 * r`]
    MF_PARTIAL_SUMS_HALFPLANE) THEN
  ASM_SIMP_TAC[HOLOMORPHIC_ON_DIRICHLET_LFUNCTION_NONPRINCIPAL;
               DIRICHLET_LFUNCTION_DSERIES; REAL_LE_MUL; REAL_ABS_POS;
               REAL_ARITH `&1 < x ==> &0 < x`] THEN
  ANTS_TAC THENL
   [CONJ_TAC THENL [ASM_MESON_TAC[DIRICHLET_CHARACTER_NORM_LE]; ALL_TAC] THEN
    X_GEN_TAC `s:complex` THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPECL
     [`q:num`; `c:num->complex`; `s:complex`]) THEN
    ASM_REWRITE_TAC[RPOW_MUL; GSYM REAL_MUL_ASSOC] THEN
    DISCH_THEN(MP_TAC o CONJUNCT1) THEN
    MATCH_MP_TAC(REAL_ARITH `b <= c ==> a <= b ==> a <= c`) THEN
    MATCH_MP_TAC REAL_LE_LMUL_ABS THEN REWRITE_TAC[REAL_LE_REFL] THEN
    MATCH_MP_TAC REAL_LE_MUL THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC RPOW_POS_LE THEN REAL_ARITH_TAC;
    DISCH_THEN(MP_TAC o SPEC `x:real`) THEN ASM_REWRITE_TAC[]] THEN
  MATCH_MP_TAC(REAL_ARITH `b <= c ==> a <= b ==> a <= c`) THEN
  TRANS_TAC REAL_LE_TRANS
   `((&129 + &30 * abs C / r) * &q rpow e) *
    (&2 * x) rpow (&1 / &2 + e)` THEN
  CONJ_TAC THENL [ALL_TAC; REWRITE_TAC[RPOW_MUL] THEN REAL_ARITH_TAC] THEN
  MP_TAC(SPECL [`&30 * abs C / r`; `&q rpow r`; `&q rpow e`]
    REAL_LE_LMUL) THEN
  MP_TAC(SPECL [`&30 * abs C / r`; `&q rpow r`] REAL_LE_MUL) THEN
  ASM_REWRITE_TAC[] THEN REPEAT DISCH_TAC THEN
  MATCH_MP_TAC REAL_LE_MUL2 THEN REPEAT CONJ_TAC THENL
   [ASM_REAL_ARITH_TAC;
    ASM_REAL_ARITH_TAC;
    MATCH_MP_TAC RPOW_POS_LE THEN ASM_REAL_ARITH_TAC;
    TRANS_TAC REAL_LE_TRANS `(x + &1) rpow (&1 / &2 + e)` THEN CONJ_TAC THENL
     [MATCH_MP_TAC RPOW_MONO_LE; MATCH_MP_TAC RPOW_LE2] THEN
    ASM_REAL_ARITH_TAC]);;

prioritize_real();;
prioritize_num();;
