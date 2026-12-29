(* ========================================================================= *)
(* The Dirichlet series of the Moebius function in the half-plane            *)
(* Re s > 1/2: by the Riemann hypothesis it converges there, to 1 / zeta(s). *)
(*                                                                           *)
(*   MOBIUS_SERIES_HALFPLANE                                                 *)
(*     |- !s. &1 / &2 < Re s /\ ~(s = Cx(&1))                                *)
(*            ==> ((\n. Cx(mobius n) / Cx(&n) cpow s) sums                   *)
(*                 inv(riemann_zeta s)) (from 1)                             *)
(*   MOBIUS_SERIES_AT_1                                                      *)
(*     |- ((\n. Cx(mobius n) / Cx(&n)) sums Cx(&0)) (from 1)                 *)
(*   MOBIUS_SERIES_AT_1_REAL                                                 *)
(*     |- ((\n. mobius n / &n) real_sums &0) (from 1)                        *)
(*                                                                           *)
(* In the usual notation: the series                                         *)
(*                                                                           *)
(*   mu(1) / 1^s + mu(2) / 2^s + mu(3) / 3^s + ...                           *)
(*                                                                           *)
(* converges for every complex number s with Re s > 1/2, and its sum is      *)
(* 1 / zeta(s); at s = 1 the sum is 0. The last statement is this sum in     *)
(* real numbers, the classical statement that the sum of mu(n) / n is 0:     *)
(*                                                                           *)
(*   1 - 1/2 - 1/3 - 1/5 + 1/6 - 1/7 + 1/10 - 1/11 - 1/13 + 1/14 + ... = 0.  *)
(*                                                                           *)
(* For Re s > 1 the series converges absolutely, and HOL Light has its sum   *)
(* (DIRICHLET_SERIES_MOBIUS of Multivariate/zeta.ml). The sum at 1 is von    *)
(* Mangoldt's theorem of 1897 ("Beweis der Gleichung sum mu(k)/k = 0",       *)
(* Sitzungsberichte der Akademie der Wissenschaften zu Berlin), which holds  *)
(* without any hypothesis and is equivalent to the prime number theorem;     *)
(* here it comes with the rest, from the bound for the Mertens function.     *)
(* The convergence in the half-plane Re s > 1/2 is a consequence of the      *)
(* Riemann hypothesis, and is equivalent to it, since the sum of a           *)
(* convergent Dirichlet series is holomorphic (J. E. Littlewood, Comptes     *)
(* Rendus de l'Academie des Sciences 154 (1912), 263-266; E. C. Titchmarsh,  *)
(* The theory of the Riemann zeta-function, section 14.25).                  *)
(* The Riemann hypothesis is a theorem of this repository                    *)
(* (RH_MAIN_RIEMANN_HYPOTHESIS, RH/riemann_hypothesis.ml), so the statements *)
(* have no hypothesis. In them:                                              *)
(*                                                                           *)
(* - mobius (Library/multiplicative.ml of HOL Light) is the Moebius function *)
(*   with real values: mobius n is (-1)^r if n is the product of r different *)
(*   primes, and 0 if the square of a prime divides n; mobius 1 = 1.         *)
(* - (f sums l) (from 1) says that the series f 1 + f 2 + ... converges to   *)
(*   l (sums of Multivariate/topology.ml, from of Multivariate/misc.ml), and *)
(*   real_sums (Multivariate/realanalysis.ml) says it of a series of real    *)
(*   numbers. Cx embeds the real numbers in the complex numbers and & the    *)
(*   natural numbers in the real numbers; Cx(&n) cpow s is n^s, that is,     *)
(*   exp(s log n).                                                           *)
(* - riemann_zeta is the zeta function of Multivariate/zeta.ml, defined on   *)
(*   the whole plane. In HOL Light it has a value at its pole as well,       *)
(*   Euler's constant (RIEMANN_ZETA_1), so that inv(riemann_zeta(Cx(&1))) is *)
(*   not 0: the point 1 is excluded from the first statement, and the other  *)
(*   two give the sum there.                                                 *)
(*                                                                           *)
(* All three come from one statement. Z(s) = (s - 1) zeta(s) is the entire   *)
(* function rh_zeta_continuation of RH/rh_rational.ml, with Z(1) = 1, and    *)
(* (s - 1) / Z(s) is 1 / zeta(s) off the point 1 (MF_INV_ZETA_XI of          *)
(* Extras/mertens_function.ml) and 0 at 1:                                   *)
(*                                                                           *)
(*   MOBIUS_SERIES_XI                                                        *)
(*     |- !s. &1 / &2 < Re s                                                 *)
(*            ==> ((\n. Cx(mobius n) / Cx(&n) cpow s) sums                   *)
(*                 (s - Cx(&1)) / rh_zeta_continuation s) (from 1)           *)
(*                                                                           *)
(* The route is partial summation from the bound for the Mertens function    *)
(* M(n) = mu(1) + ... + mu(n), and analytic continuation (compare            *)
(* Titchmarsh, section 14.25).                                               *)
(* - The bound. For every e > 0 there is C with |M(n)| <= C n^(1/2 + e) for  *)
(*   all n (MERTENS_FUNCTION_BOUND_NUM of Extras/mertens_function.ml).       *)
(* - Partial summation. Let k > 1/2 be real and e = (k - 1/2) / 2, so that   *)
(*   |M(n)| <= C n^(k - e). By VSUM_ABEL_COMPLEX of Sieve/dseries.ml the sum *)
(*   of mu(m) / m^k over the m <= n is                                       *)
(*       M(n) / (n + 1)^k + sum of M(m) (1/m^k - 1/(m + 1)^k) over m <= n.   *)
(*   The first term is at most C in absolute value. As                       *)
(*   |1/m^k - 1/(m + 1)^k| <= k / m^(k + 1) (CPOW_DIFF_BOUND), a term of the *)
(*   sum is at most C k / m^(1 + e), and the sum of 1 / m^(1 + e) over the   *)
(*   m <= n is at most 1 + 1/e (SUM_RPOW_TAIL). So the partial sums of the   *)
(*   sequence b(n) = mu(n) / n^k are bounded (MF_PARTIAL_SUMS).              *)
(* - Convergence. A Dirichlet series whose coefficients have bounded partial *)
(*   sums converges for Re w > 0, and its sum, dseries b w, is holomorphic   *)
(*   there (DSERIES_SUMS and HOLOMORPHIC_DSERIES of Sieve/dseries.ml). As    *)
(*   b(n) / n^(s - k) = mu(n) / n^s, the series of mu converges for          *)
(*   Re s > k, and its sum f(s) = dseries b (s - k) is holomorphic in that   *)
(*   half-plane (MF_SERIES_HOLOMORPHIC).                                     *)
(* - Continuation. For Re s > 1 the sum is 1 / zeta(s) = (s - 1) / Z(s)      *)
(*   (DIRICHLET_SERIES_MOBIUS, SERIES_UNIQUE, MF_INV_ZETA_XI). By the        *)
(*   Riemann hypothesis Z has no zero in the half-plane Re s > 1/2           *)
(*   (ZH_XI_NONZERO of Extras/zeta_halfplane.ml), so (s - 1) / Z(s) is       *)
(*   holomorphic there. Two holomorphic functions on the half-plane          *)
(*   Re s > k that agree for Re s > k + 1 agree on all of it                 *)
(*   (ANALYTIC_CONTINUATION of Multivariate/cauchy.ml), so                   *)
(*   f(s) = (s - 1) / Z(s) for Re s > k. Every s with Re s > 1/2 has a k     *)
(*   with 1/2 < k < Re s: this is MOBIUS_SERIES_XI.                          *)
(* - The sum at 1 in real numbers. A series of real numbers converges to l   *)
(*   exactly when the series of the same numbers as complex numbers          *)
(*   converges to l (REAL_SUMS_COMPLEX of Multivariate/realanalysis.ml), so  *)
(*   MOBIUS_SERIES_AT_1_REAL is MOBIUS_SERIES_AT_1 read in real numbers.     *)
(* The Riemann hypothesis is used for the bound of M(n) and for the zeros of *)
(* Z.                                                                        *)
(*                                                                           *)
(* Lemmas:                                                                   *)
(*   MF_PARTIAL_SUMS         the partial sums of mu(n) / n^k are bounded for *)
(*                           real k > 1/2                                    *)
(*   MF_SERIES_HOLOMORPHIC   the series of mu converges for Re s > k, to a   *)
(*                           holomorphic function                            *)
(*                                                                           *)
(* Needs: Extras/mertens_function.ml (MERTENS_FUNCTION_BOUND_NUM,            *)
(* MF_INV_ZETA_XI) and Extras/zeta_halfplane.ml (ZH_XI_NONZERO);             *)
(* RH/rh_rational.ml (rh_zeta_continuation) and RH/rh_primes_zeta.ml         *)
(* (RH_PRIMES_ZETA_XI_HOLOMORPHIC). Of HOL Light: Sieve/dseries.ml (dseries, *)
(* DSERIES_SUMS, HOLOMORPHIC_DSERIES, VSUM_ABEL_COMPLEX, CPOW_DIFF_BOUND,    *)
(* SUM_RPOW_TAIL, NORM_DIV_CPOW_NUM, CPOW_NUM_NZ, RPOW_NUM_POS),             *)
(* Sieve/lfun.ml (CPOW_ONE_RIGHT), Multivariate/zeta.ml                      *)
(* (DIRICHLET_SERIES_MOBIUS), Library/multiplicative.ml (mobius),            *)
(* Multivariate/realanalysis.ml (real_sums, REAL_SUMS_COMPLEX) and           *)
(* Multivariate/cauchy.ml (ANALYTIC_CONTINUATION) with the files below it    *)
(* (holomorphic functions, series, real powers). The files of HOL Light are  *)
(* all read by the load of RH/riemann_hypothesis.ml, which is needed first.  *)
(* Priority: real.                                                           *)
(* ========================================================================= *)

type_invention_error := false;;
needs "RH/riemann_hypothesis.ml";;
type_invention_error := false;;
needs "Library/multiplicative.ml";;
needs "Multivariate/cauchy.ml";;
needs "Multivariate/realanalysis.ml";;
needs "Multivariate/zeta.ml";;
needs "Sieve/dseries.ml";;
needs "Sieve/lfun.ml";;
needs "RH/rh_rational.ml";;
needs "RH/rh_primes_zeta.ml";;
type_invention_error := false;;
needs "Extras/zeta_halfplane.ml";;
type_invention_error := false;;
needs "Extras/mertens_function.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* MF_PARTIAL_SUMS: for real k > 1/2 the partial sums of mu(n) / n^k are     *)
(* bounded. Let e = (k - 1/2) / 2 and |M(n)| <= C n^(k - e) for all n; then  *)
(* C >= 0, by n = 1. Summation by parts (VSUM_ABEL_COMPLEX for mu and        *)
(* b(m) = 1 / m^k, from 0 to n) turns the sum of mu(m) / m^k over the m <= n *)
(* into                                                                      *)
(*     M(n) / (n + 1)^k - sum of M(m) (1/(m + 1)^k - 1/m^k) over m <= n.     *)
(* The first term is at most C, as n^(k - e) <= (n + 1)^(k - e) and this is  *)
(* at most (n + 1)^k. A term of the sum is at most                           *)
(*     C m^(k - e) k m^(-(k + 1)) = C k m^(-(e + 1))                         *)
(* by CPOW_DIFF_BOUND, and the sum of the m^(-(e + 1)) is at most 1 + 1/e:   *)
(* the term of m = 1 is 1 and the others add up to at most 1/e               *)
(* (SUM_RPOW_TAIL).                                                          *)
(* ------------------------------------------------------------------------- *)

let MF_PARTIAL_SUMS = prove
 (`!k. &1 / &2 < k
       ==> ?Q. !n. norm(vsum(1..n) (\m. Cx(mobius m) / Cx(&m) cpow Cx k))
                   <= Q`,
  X_GEN_TAC `k:real` THEN DISCH_TAC THEN
  ABBREV_TAC `e = (k - &1 / &2) / &2` THEN
  SUBGOAL_THEN `&0 < e /\ &0 < k /\ &1 / &2 + e = k - e`
  STRIP_ASSUME_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  MP_TAC(SPEC `e:real` MERTENS_FUNCTION_BOUND_NUM) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_TAC `C:real`) THEN
  SUBGOAL_THEN `&0 <= C` ASSUME_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o SPEC `1`) THEN REWRITE_TAC[RPOW_ONE] THEN
    REAL_ARITH_TAC;
    ALL_TAC] THEN
  EXISTS_TAC `C + C * k * (&1 + inv e)` THEN X_GEN_TAC `n:num` THEN
  MP_TAC(ISPECL [`\m. Cx(mobius m)`; `\m. inv(Cx(&m) cpow Cx k)`; `0`;
                 `n:num`] VSUM_ABEL_COMPLEX) THEN
  REWRITE_TAC[LE_0; ADD_CLAUSES; VSUM_CX; SUM_CLAUSES_NUMSEG; ARITH;
              COMPLEX_MUL_LZERO; COMPLEX_SUB_RZERO; GSYM complex_div] THEN
  DISCH_THEN SUBST1_TAC THEN
  MATCH_MP_TAC(NORM_ARITH
   `norm(x:complex) <= a /\ norm(y:complex) <= b
    ==> norm(x - y) <= a + b`) THEN
  CONJ_TAC THENL
   [SIMP_TAC[NORM_DIV_CPOW_NUM; ARITH_RULE `1 <= n + 1`; COMPLEX_NORM_CX;
             RE_CX; RPOW_NEG; GSYM real_div; REAL_LE_LDIV_EQ;
             RPOW_NUM_POS] THEN
    MP_TAC(SPECL [`&n`; `&(n + 1)`; `k - e`] RPOW_LE2) THEN
    MP_TAC(SPECL [`k - e`; `k:real`; `&(n + 1)`] RPOW_MONO_LE) THEN
    ASM_SMT_TAC[REAL_LE_LMUL; REAL_LE_TRANS; REAL_POS; GSYM REAL_OF_NUM_ADD];
    ALL_TAC] THEN
  MATCH_MP_TAC REAL_LE_TRANS THEN
  EXISTS_TAC `sum(1..n) (\m. C * k * &m rpow (--(e + &1)))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC VSUM_NORM_LE THEN REWRITE_TAC[FINITE_NUMSEG; IN_NUMSEG] THEN
    X_GEN_TAC `m:num` THEN STRIP_TAC THEN
    MP_TAC(ONCE_REWRITE_RULE[NORM_SUB]
     (SPECL [`m:num`; `Cx k`] CPOW_DIFF_BOUND)) THEN
    ASM_SIMP_TAC[RE_CX; COMPLEX_NORM_CX; REAL_LT_IMP_LE; complex_div;
                 COMPLEX_MUL_LID; REAL_ARITH `&0 < k ==> abs k = k`] THEN
    DISCH_TAC THEN REWRITE_TAC[COMPLEX_NORM_MUL; COMPLEX_NORM_CX] THEN
    MATCH_MP_TAC REAL_LE_TRANS THEN
    EXISTS_TAC `(C * &m rpow (k - e)) * (k * &m rpow (--(k + &1)))` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC REAL_LE_MUL2 THEN
      ASM_REWRITE_TAC[REAL_ABS_POS; NORM_POS_LE];
      ASM_SIMP_TAC[REAL_ARITH `(C * a) * k * b = C * k * a * b`;
                   GSYM RPOW_ADD; REAL_OF_NUM_LT; LE_1; REAL_LE_REFL;
                   REAL_ARITH `(k - e) + --(k + &1) = --(e + &1)`]];
    REWRITE_TAC[SUM_LMUL] THEN MATCH_MP_TAC REAL_LE_LMUL THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC REAL_LE_LMUL THEN
    ASM_SIMP_TAC[REAL_LT_IMP_LE] THEN
    MP_TAC(SPECL [`1`; `n:num`; `e:real`] SUM_RPOW_TAIL) THEN
    ASM_REWRITE_TAC[LE_REFL; RPOW_ONE; real_div; REAL_MUL_LID] THEN
    ASM_SMT_TAC[SUM_CLAUSES_LEFT; SUM_CLAUSES_NUMSEG; RPOW_ONE;
                REAL_LE_INV_EQ]]);;

(* ------------------------------------------------------------------------- *)
(* MF_SERIES_HOLOMORPHIC: for real k > 1/2 the series of mu converges in the *)
(* half-plane Re s > k, and its sum is holomorphic there. With               *)
(* b(n) = mu(n) / n^k the sum is f(s) = dseries b (s - k): the partial sums  *)
(* of b are bounded, so the series of b converges for Re w > 0, to a         *)
(* holomorphic function (DSERIES_SUMS, HOLOMORPHIC_DSERIES), and             *)
(* b(n) / n^(s - k) = mu(n) / n^s for n >= 1.                                *)
(* ------------------------------------------------------------------------- *)

let MF_SERIES_HOLOMORPHIC = prove
 (`!k. &1 / &2 < k
       ==> ?f. f holomorphic_on {s | Re s > k} /\
               !s. k < Re s
                   ==> ((\n. Cx(mobius n) / Cx(&n) cpow s) sums f s) (from 1)`,
  GEN_TAC THEN
  DISCH_THEN(X_CHOOSE_TAC `Q:real` o MATCH_MP MF_PARTIAL_SUMS) THEN
  EXISTS_TAC
   `\s. dseries (\n. Cx(mobius n) / Cx(&n) cpow Cx k) (s - Cx k)` THEN
  CONJ_TAC THENL
   [MP_TAC(ISPECL
     [`\s. s - Cx k`; `dseries (\n. Cx(mobius n) / Cx(&n) cpow Cx k)`;
      `{s | Re s > k}`; `{s | Re s > &0}`] HOLOMORPHIC_ON_COMPOSE_GEN) THEN
    REWRITE_TAC[o_DEF] THEN DISCH_THEN MATCH_MP_TAC THEN
    SIMP_TAC[HOLOMORPHIC_ON_SUB; HOLOMORPHIC_ON_ID; HOLOMORPHIC_ON_CONST;
             IN_ELIM_THM; RE_SUB; RE_CX] THEN
    CONJ_TAC THENL [ASM_MESON_TAC[HOLOMORPHIC_DSERIES]; REAL_ARITH_TAC];
    X_GEN_TAC `s:complex` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`\n. Cx(mobius n) / Cx(&n) cpow Cx k`; `s - Cx k`;
                   `Q:real`] DSERIES_SUMS) THEN
    ASM_REWRITE_TAC[RE_SUB; RE_CX; REAL_SUB_LT] THEN
    MATCH_MP_TAC(ONCE_REWRITE_RULE[IMP_CONJ] SUMS_EQ) THEN
    SIMP_TAC[IN_FROM; CPOW_SUB; CPOW_NUM_NZ; COMPLEX_FIELD
     `~(c = Cx(&0)) /\ ~(d = Cx(&0)) ==> (a / c) / (d / c) = a / d`]]);;

(* ------------------------------------------------------------------------- *)
(* MOBIUS_SERIES_XI: for Re s > 1/2 the series of mu converges to            *)
(* (s - 1) / Z(s). Take a real k with 1/2 < k < Re s and the sum f of        *)
(* MF_SERIES_HOLOMORPHIC. Then f(w) and (w - 1) / Z(w) are holomorphic in    *)
(* the half-plane Re w > k, where Z is not 0 (ZH_XI_NONZERO). They agree for *)
(* Re w > k + 1: there the sum of the series is 1 / zeta(w)                  *)
(* (DIRICHLET_SERIES_MOBIUS), which is (w - 1) / Z(w) as w is not 1          *)
(* (MF_INV_ZETA_XI of Extras/mertens_function.ml). So they agree for         *)
(* Re w > k (ANALYTIC_CONTINUATION, with the point k + 2).                   *)
(* ------------------------------------------------------------------------- *)

let MOBIUS_SERIES_XI = prove
 (`!s. &1 / &2 < Re s
       ==> ((\n. Cx(mobius n) / Cx(&n) cpow s) sums
            (s - Cx(&1)) / rh_zeta_continuation s) (from 1)`,
  GEN_TAC THEN GEN_REWRITE_TAC LAND_CONV [REAL_LT_BETWEEN] THEN
  DISCH_THEN(X_CHOOSE_THEN `k:real` STRIP_ASSUME_TAC) THEN
  FIRST_ASSUM(X_CHOOSE_THEN `f:complex->complex` STRIP_ASSUME_TAC o
    MATCH_MP MF_SERIES_HOLOMORPHIC) THEN
  SUBGOAL_THEN
   `!w. w IN {s | Re s > k}
        ==> f w - (w - Cx(&1)) / rh_zeta_continuation w = Cx(&0)`
  MP_TAC THENL
   [ALL_TAC;
    REWRITE_TAC[IN_ELIM_THM; real_gt; COMPLEX_SUB_0] THEN
    ASM_MESON_TAC[]] THEN
  MATCH_MP_TAC ANALYTIC_CONTINUATION THEN
  MAP_EVERY EXISTS_TAC [`{s | Re s > k + &1}`; `Cx(k + &2)`] THEN
  SIMP_TAC[OPEN_HALFSPACE_RE_GT; CONVEX_CONNECTED; CONVEX_HALFSPACE_RE_GT;
           INTERIOR_LIMIT_POINT; INTERIOR_OPEN; SUBSET; IN_ELIM_THM; RE_CX;
           REAL_ARITH `k + &2 > k /\ k + &2 > k + &1`; COMPLEX_SUB_0] THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC HOLOMORPHIC_ON_SUB THEN ASM_REWRITE_TAC[ETA_AX] THEN
    MATCH_MP_TAC HOLOMORPHIC_ON_DIV THEN
    SIMP_TAC[HOLOMORPHIC_ON_SUB; HOLOMORPHIC_ON_ID; HOLOMORPHIC_ON_CONST;
             ETA_AX; IN_ELIM_THM] THEN
    ASM_SMT_TAC[HOLOMORPHIC_ON_SUBSET; SUBSET_UNIV; ZH_XI_NONZERO;
                RH_PRIMES_ZETA_XI_HOLOMORPHIC; real_gt];
    REAL_ARITH_TAC;
    ASM_SMT_TAC[SERIES_UNIQUE; DIRICHLET_SERIES_MOBIUS; MF_INV_ZETA_XI;
                RE_CX; real_gt]]);;

(* ------------------------------------------------------------------------- *)
(* The theorems: off the point 1 the sum is 1 / zeta(s) (MF_INV_ZETA_XI);    *)
(* at 1, where n^1 = n (CPOW_ONE_RIGHT), it is (1 - 1) / Z(1) = 0; and the   *)
(* same in real numbers, as Cx(mobius n / &n) = Cx(mobius n) / Cx(&n)        *)
(* (REAL_SUMS_COMPLEX, CX_DIV).                                              *)
(* ------------------------------------------------------------------------- *)

let MOBIUS_SERIES_HALFPLANE = prove
 (`!s. &1 / &2 < Re s /\ ~(s = Cx(&1))
       ==> ((\n. Cx(mobius n) / Cx(&n) cpow s) sums inv(riemann_zeta s))
           (from 1)`,
  SIMP_TAC[MF_INV_ZETA_XI; MOBIUS_SERIES_XI]);;

let MOBIUS_SERIES_AT_1 = prove
 (`((\n. Cx(mobius n) / Cx(&n)) sums Cx(&0)) (from 1)`,
  MP_TAC(SPEC `Cx(&1)` MOBIUS_SERIES_XI) THEN
  REWRITE_TAC[RE_CX; REAL_ARITH `&1 / &2 < &1`; CPOW_ONE_RIGHT;
              COMPLEX_SUB_REFL; complex_div; COMPLEX_MUL_LZERO]);;

let MOBIUS_SERIES_AT_1_REAL = prove
 (`((\n. mobius n / &n) real_sums &0) (from 1)`,
  REWRITE_TAC[REAL_SUMS_COMPLEX; o_DEF; CX_DIV; MOBIUS_SERIES_AT_1]);;

prioritize_real();;
prioritize_num();;
