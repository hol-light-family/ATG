(* ========================================================================= *)
(* The Dirichlet series of the Moebius function in the half-plane            *)
(* Re s > 1/2: by the Riemann hypothesis it converges there, to 1 / zeta(s), *)
(* and the sums of mu(n) / n are O(x^(e - 1/2)) for every e > 0.             *)
(*                                                                           *)
(*   MOBIUS_SERIES_HALFPLANE                                                 *)
(*     |- !s. &1 / &2 < Re s /\ ~(s = Cx(&1))                                *)
(*            ==> ((\n. Cx(mobius n) / Cx(&n) cpow s) sums                   *)
(*                 inv(riemann_zeta s)) (from 1)                             *)
(*                                                                           *)
(*   MOBIUS_SERIES_AT_1                                                      *)
(*     |- ((\n. Cx(mobius n) / Cx(&n)) sums Cx(&0)) (from 1)                 *)
(*                                                                           *)
(*   MOBIUS_SERIES_AT_1_REAL                                                 *)
(*     |- ((\n. mobius n / &n) real_sums &0) (from 1)                        *)
(*                                                                           *)
(*   MOBIUS_RECIPROCAL_SUM_BOUND                                             *)
(*     |- !e. &0 < e                                                         *)
(*            ==> ?C. !x. &1 <= x                                            *)
(*                        ==> abs(sum {n | 1 <= n /\ &n <= x}                *)
(*                                    (\n. mobius n / &n))                   *)
(*                            <= C * x rpow (e - &1 / &2)                    *)
(*                                                                           *)
(* In the usual notation: the series                                         *)
(*                                                                           *)
(*   mu(1) / 1^s + mu(2) / 2^s + mu(3) / 3^s + ...                           *)
(*                                                                           *)
(* converges for every complex number s with Re s > 1/2, and its sum is      *)
(* 1 / zeta(s); at s = 1 the sum is 0. The third statement is this sum in    *)
(* real numbers, the classical statement that the sum of mu(n) / n is 0:     *)
(*                                                                           *)
(*   1 - 1/2 - 1/3 - 1/5 + 1/6 - 1/7 + 1/10 - 1/11 - 1/13 + 1/14 + ... = 0,  *)
(*                                                                           *)
(* and the last one says how fast: the sum of the mu(n) / n with n <= x is   *)
(* O(x^(e - 1/2)) for every e > 0.                                           *)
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
(* The theory of the Riemann zeta-function, section 14.25). The bound for    *)
(* the sums of mu(n) / n is the bound M(x) = O(x^(1/2 + e)) for the Mertens  *)
(* function again: each follows from the other by partial summation.         *)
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
(*   not 0: the point 1 is excluded from the first statement, and the next   *)
(*   two give the sum there.                                                 *)
(*                                                                           *)
(* The first three come from one statement. Z(s) = (s - 1) zeta(s) is the    *)
(* entire function rh_zeta_continuation of RH/rh_rational.ml, with           *)
(* Z(1) = 1, and (s - 1) / Z(s) is 1 / zeta(s) off the point 1               *)
(* (MF_INV_ZETA_XI of Extras/mertens_function.ml) and 0 at 1:                *)
(*                                                                           *)
(*   MOBIUS_SERIES_XI                                                        *)
(*     |- !s. &1 / &2 < Re s                                                 *)
(*            ==> ((\n. Cx(mobius n) / Cx(&n) cpow s) sums                   *)
(*                 (s - Cx(&1)) / rh_zeta_continuation s) (from 1)           *)
(*                                                                           *)
(* This is a case of a statement on any sequence a of complex numbers whose  *)
(* sums are O(n^(1/2 + e)) for every e > 0, and any function G that is       *)
(* holomorphic in the half-plane Re s > 1/2 and is the sum of the series of  *)
(* a(n) / n^s for Re s > 1:                                                  *)
(*                                                                           *)
(*   MF_SERIES_HALFPLANE                                                     *)
(*     |- !a G. (!e. &0 < e                                                  *)
(*                   ==> ?C. !n. norm(vsum(1..n) a)                          *)
(*                               <= C * &n rpow (&1 / &2 + e)) /\            *)
(*              G holomorphic_on {s | Re s > &1 / &2} /\                     *)
(*              (!s. &1 < Re s                                               *)
(*                   ==> ((\n. a n / Cx(&n) cpow s) sums G s) (from 1))      *)
(*              ==> !s. &1 / &2 < Re s                                       *)
(*                      ==> ((\n. a n / Cx(&n) cpow s) sums G s) (from 1)    *)
(*                                                                           *)
(* The route is partial summation from the bound for the sums                *)
(* A(n) = a(1) + ... + a(n), and analytic continuation (compare Titchmarsh,  *)
(* section 14.25).                                                           *)
(* - Partial summation. Let |A(n)| <= C n^h for all n, and let k be real     *)
(*   with 0 <= h < k. By VSUM_ABEL_COMPLEX of Sieve/dseries.ml the sum of    *)
(*   a(n) / n^k over the n with N < n <= M is                                *)
(*       A(M) / (M + 1)^k - A(N) / (N + 1)^k                                 *)
(*         + sum of A(n) (1/n^k - 1/(n + 1)^k) over N < n <= M.              *)
(*   The first two terms are at most C (N + 1)^(h - k) in absolute value.    *)
(*   As |1/n^k - 1/(n + 1)^k| <= k / n^(k + 1) (CPOW_DIFF_BOUND), a term of  *)
(*   the sum is at most C k n^(h - k - 1), and these add up to at most       *)
(*   C k (1 + 1/(k - h)) (N + 1)^(h - k) (SUM_RPOW_TAIL). So the sum over    *)
(*   N < n <= M is at most K (N + 1)^(h - k) with a constant K               *)
(*   (MF_PARTIAL_SUMS). For N = 0: the partial sums of the sequence          *)
(*   b(n) = a(n) / n^k are bounded.                                          *)
(* - Convergence. A Dirichlet series whose coefficients have bounded partial *)
(*   sums converges for Re w > 0, and its sum, dseries b w, is holomorphic   *)
(*   there (DSERIES_SUMS and HOLOMORPHIC_DSERIES of Sieve/dseries.ml). Let   *)
(*   k > 1/2 and h = 1/2 + (k - 1/2) / 2. As b(n) / n^(s - k) = a(n) / n^s,  *)
(*   the series of a converges for Re s > k, and its sum                     *)
(*   f(s) = dseries b (s - k) is holomorphic in that half-plane              *)
(*   (MF_SERIES_HOLOMORPHIC).                                                *)
(* - Continuation. For Re s > k + 1 the sum is G(s) (SERIES_UNIQUE). Two     *)
(*   holomorphic functions on the half-plane Re s > k that agree for         *)
(*   Re s > k + 1 agree on all of it (ANALYTIC_CONTINUATION of               *)
(*   Multivariate/cauchy.ml), so f(s) = G(s) for Re s > k. Every s with      *)
(*   Re s > 1/2 has a k with 1/2 < k < Re s: this is MF_SERIES_HALFPLANE.    *)
(* - The Moebius function. For every e > 0 there is C with                   *)
(*   |M(n)| <= C n^(1/2 + e) for all n, where M(n) = mu(1) + ... + mu(n)     *)
(*   (MERTENS_FUNCTION_BOUND_NUM of Extras/mertens_function.ml). By the      *)
(*   Riemann hypothesis Z has no zero in the half-plane Re s > 1/2, so       *)
(*   G(s) = (s - 1) / Z(s) is holomorphic there (MF_INV_ZETA_XI_HOLOMORPHIC  *)
(*   of Extras/mertens_function.ml), and for Re s > 1 the sum of the series  *)
(*   of mu is 1 / zeta(s) = G(s) (DIRICHLET_SERIES_MOBIUS, MF_INV_ZETA_XI).  *)
(*   So MOBIUS_SERIES_XI is a case of MF_SERIES_HALFPLANE.                   *)
(* - The sum at 1 in real numbers. A series of real numbers converges to l   *)
(*   exactly when the series of the same numbers as complex numbers          *)
(*   converges to l (REAL_SUMS_COMPLEX of Multivariate/realanalysis.ml), so  *)
(*   MOBIUS_SERIES_AT_1_REAL is MOBIUS_SERIES_AT_1 read in real numbers.     *)
(* - The sums of mu(n) / n. By MF_PARTIAL_SUMS with k = 1 the sum of the     *)
(*   mu(n) / n with N < n <= M is at most C (N + 1)^(e - 1/2) in absolute    *)
(*   value (MF_RECIPROCAL_TAIL). The whole series has the sum 0, so the sum  *)
(*   over the n <= N is the limit of minus these sums as M grows             *)
(*   (REAL_SUMS_OFFSET), and is at most C (N + 1)^(e - 1/2) as well. For N   *)
(*   the integer part of x and e <= 1/2 this is at most C x^(e - 1/2).       *)
(* The Riemann hypothesis is used for the bound of M(n) and for the zeros of *)
(* Z.                                                                        *)
(*                                                                           *)
(* Lemmas:                                                                   *)
(*   MF_PARTIAL_SUMS         summation by parts: if the sums of a are        *)
(*                           O(n^h) and 0 <= h < k, the sums of a(n) / n^k   *)
(*                           over N < n <= M are O((N + 1)^(h - k))          *)
(*   MF_SERIES_HOLOMORPHIC   the series of a converges for Re s > k, to a    *)
(*                           holomorphic function                            *)
(*   MF_RECIPROCAL_TAIL      the sums of mu(n) / n over N < n <= M are       *)
(*                           O((N + 1)^(e - 1/2))                            *)
(*                                                                           *)
(* Needs: Extras/mertens_function.ml (MERTENS_FUNCTION_BOUND_NUM,            *)
(* MF_INV_ZETA_XI, MF_INV_ZETA_XI_HOLOMORPHIC) and RH/rh_rational.ml         *)
(* (rh_zeta_continuation). Of HOL Light: Sieve/dseries.ml (dseries,          *)
(* DSERIES_SUMS, HOLOMORPHIC_DSERIES, VSUM_ABEL_COMPLEX, CPOW_DIFF_BOUND,    *)
(* SUM_RPOW_TAIL, RPOW_NUM_MONO, NORM_DIV_CPOW_NUM, CPOW_NUM_NZ),            *)
(* Sieve/lfun.ml (CPOW_ONE_RIGHT), Multivariate/zeta.ml                      *)
(* (DIRICHLET_SERIES_MOBIUS), Library/multiplicative.ml (mobius),            *)
(* Library/floor.ml (FLOOR, FLOOR_POS), Multivariate/realanalysis.ml         *)
(* (real_sums, REAL_SUMS_COMPLEX, REAL_SUMS_OFFSET, REAL_SERIES_FROM,        *)
(* REALLIM_ABS, REALLIM_UBOUND) and Multivariate/cauchy.ml                   *)
(* (ANALYTIC_CONTINUATION) with the files below it (holomorphic functions,   *)
(* series, real powers). The files of HOL Light are all read by the load of  *)
(* RH/riemann_hypothesis.ml, which is needed first.                          *)
(* Priority: real.                                                           *)
(* ========================================================================= *)

type_invention_error := false;;
needs "RH/riemann_hypothesis.ml";;
type_invention_error := false;;
needs "Library/floor.ml";;
needs "Library/multiplicative.ml";;
needs "Multivariate/cauchy.ml";;
needs "Multivariate/realanalysis.ml";;
needs "Multivariate/zeta.ml";;
needs "Sieve/dseries.ml";;
needs "Sieve/lfun.ml";;
needs "RH/rh_rational.ml";;
type_invention_error := false;;
needs "Extras/mertens_function.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* MF_PARTIAL_SUMS: summation by parts with a rate. Let a be a sequence of   *)
(* complex numbers with the sums A(n) = a(1) + ... + a(n), and let           *)
(* |A(n)| <= C n^h for all n, where 0 <= h < k; put q = k - h. Then the sum  *)
(* of a(n) / n^k over the n with N < n <= M is at most K (N + 1)^(-q), with  *)
(* K = C (2 + k (1 + 1/q)). Here C >= 0, by n = 1. Summation by parts        *)
(* (VSUM_ABEL_COMPLEX for a and b(n) = 1 / n^k, from N to M) turns the sum   *)
(* into                                                                      *)
(*     A(M) / (M + 1)^k - A(N) / (N + 1)^k                                   *)
(*       - sum of A(n) (1/(n + 1)^k - 1/n^k) over N < n <= M.                *)
(* For n >= N the term A(n) / (n + 1)^k is at most                           *)
(* C n^h (n + 1)^(-k) <= C (n + 1)^(-q) <= C (N + 1)^(-q), as h >= 0         *)
(* (RPOW_NUM_MONO). A term of the sum is at most                             *)
(*     C n^h k n^(-(k + 1)) = C k n^(-(q + 1))                               *)
(* by CPOW_DIFF_BOUND, and the sum of the n^(-(q + 1)) over N < n <= M is at *)
(* most (1 + 1/q) (N + 1)^(-q): the term of n = N + 1 is at most             *)
(* (N + 1)^(-q), and the others add up to at most (N + 1)^(-q) / q           *)
(* (SUM_RPOW_TAIL).                                                          *)
(* ------------------------------------------------------------------------- *)

let MF_PARTIAL_SUMS = prove
 (`!a C h k.
        (!n. norm(vsum(1..n) a) <= C * &n rpow h) /\ &0 <= h /\ h < k
        ==> ?K. &0 <= K /\
                !N M. N <= M
                      ==> norm(vsum(N+1..M) (\n. a n / Cx(&n) cpow Cx k))
                          <= K * &(N + 1) rpow (--(k - h))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ABBREV_TAC `q = k - h` THEN
  SUBGOAL_THEN `&0 <= C /\ &0 < q /\ &0 < k /\ h + --k = --q`
  STRIP_ASSUME_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o SPEC `1`) THEN REWRITE_TAC[RPOW_ONE] THEN
    MP_TAC(ISPEC `vsum(1..1) (a:num->complex)` NORM_POS_LE) THEN
    ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  EXISTS_TAC `C * (&2 + k * (&1 + inv q))` THEN CONJ_TAC THENL
   [MATCH_MP_TAC REAL_LE_MUL THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC REAL_LE_ADD THEN REWRITE_TAC[REAL_POS] THEN
    MATCH_MP_TAC REAL_LE_MUL THEN ASM_SIMP_TAC[REAL_LT_IMP_LE] THEN
    MATCH_MP_TAC REAL_LE_ADD THEN
    ASM_SIMP_TAC[REAL_POS; REAL_LE_INV_EQ; REAL_LT_IMP_LE];
    ALL_TAC] THEN
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`a:num->complex`; `\m. inv(Cx(&m) cpow Cx k)`; `N:num`;
                 `M:num`] VSUM_ABEL_COMPLEX) THEN
  ASM_REWRITE_TAC[GSYM complex_div] THEN DISCH_THEN SUBST1_TAC THEN
  SUBGOAL_THEN
   `!n. N <= n
        ==> norm(vsum(1..n) a / Cx(&(n + 1)) cpow Cx k)
            <= C * &(N + 1) rpow (--q)`
  ASSUME_TAC THENL
   [X_GEN_TAC `n:num` THEN DISCH_TAC THEN
    SIMP_TAC[NORM_DIV_CPOW_NUM; LE_ADDR; RE_CX] THEN
    TRANS_TAC REAL_LE_TRANS
     `(C * &(n + 1) rpow h) * &(n + 1) rpow (--k)` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC REAL_LE_RMUL THEN SIMP_TAC[RPOW_POS_LE; REAL_POS] THEN
      TRANS_TAC REAL_LE_TRANS `C * &n rpow h` THEN ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC RPOW_LE2 THEN
      ASM_REWRITE_TAC[REAL_POS; REAL_OF_NUM_LE; LE_ADD];
      ASM_SIMP_TAC[GSYM REAL_MUL_ASSOC; GSYM RPOW_ADD; REAL_OF_NUM_LT;
                   ARITH_RULE `0 < n + 1`] THEN
      MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC RPOW_NUM_MONO THEN
      ASM_SIMP_TAC[REAL_LT_IMP_LE; LE_ADD_RCANCEL; LE_ADDR]];
    ALL_TAC] THEN
  MATCH_MP_TAC(NORM_ARITH
   `!c d. norm(x:complex) <= c /\ norm(y:complex) <= c /\
          norm(z:complex) <= d /\ c + c + d <= b
          ==> norm(x - y - z) <= b`) THEN
  MAP_EVERY EXISTS_TAC
   [`C * &(N + 1) rpow (--q)`;
    `C * k * (&1 + inv q) * &(N + 1) rpow (--q)`] THEN
  ASM_SIMP_TAC[LE_REFL] THEN
  CONJ_TAC THENL [ALL_TAC; REAL_ARITH_TAC] THEN
  TRANS_TAC REAL_LE_TRANS
   `sum(N+1..M) (\n. C * k * &n rpow (--(q + &1)))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC VSUM_NORM_LE THEN REWRITE_TAC[FINITE_NUMSEG; IN_NUMSEG] THEN
    X_GEN_TAC `m:num` THEN STRIP_TAC THEN
    SUBGOAL_THEN `1 <= m` ASSUME_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
    MP_TAC(ONCE_REWRITE_RULE[NORM_SUB]
     (SPECL [`m:num`; `Cx k`] CPOW_DIFF_BOUND)) THEN
    ASM_SIMP_TAC[RE_CX; COMPLEX_NORM_CX; REAL_LT_IMP_LE; complex_div;
                 COMPLEX_MUL_LID; REAL_ARITH `&0 < k ==> abs k = k`] THEN
    DISCH_TAC THEN REWRITE_TAC[COMPLEX_NORM_MUL] THEN
    TRANS_TAC REAL_LE_TRANS
     `(C * &m rpow h) * (k * &m rpow (--(k + &1)))` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC REAL_LE_MUL2 THEN ASM_REWRITE_TAC[NORM_POS_LE];
      ASM_SIMP_TAC[REAL_ARITH `(C * a) * k * b = C * k * a * b`;
                   GSYM RPOW_ADD; REAL_OF_NUM_LT; LE_1; REAL_LE_REFL;
                   REAL_ARITH `h + --(k + &1) = --((k - h) + &1)`]];
    REWRITE_TAC[SUM_LMUL] THEN
    REPEAT(MATCH_MP_TAC REAL_LE_LMUL THEN
           CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC]) THEN
    MP_TAC(SPECL [`N + 1`; `M:num`; `q:real`] SUM_RPOW_TAIL) THEN
    MP_TAC(SPECL [`--(q + &1)`; `--q`; `&(N + 1)`] RPOW_MONO_LE) THEN
    MP_TAC(SPECL [`&(N + 1)`; `--q`] RPOW_POS_LE) THEN
    ASM_REWRITE_TAC[REAL_POS; REAL_OF_NUM_LE; LE_ADDR] THEN
    ASM_CASES_TAC `N + 1 <= M` THENL
     [ASM_SIMP_TAC[SUM_CLAUSES_LEFT];
      ASM_SIMP_TAC[SUM_TRIV_NUMSEG; ARITH_RULE
       `~(N + 1 <= M) ==> M < N + 1 /\ M < (N + 1) + 1`]] THEN
    REAL_ARITH_TAC]);;

(* ------------------------------------------------------------------------- *)
(* MF_SERIES_HOLOMORPHIC: let the sums of a be O(n^(1/2 + e)) for every      *)
(* e > 0. For real k > 1/2 the series of a(n) / n^s converges in the         *)
(* half-plane Re s > k, and its sum is holomorphic there. With               *)
(* b(n) = a(n) / n^k the sum is f(s) = dseries b (s - k): the partial sums   *)
(* of b are bounded (MF_PARTIAL_SUMS with h = 1/2 + (k - 1/2) / 2 and        *)
(* N = 0), so the series of b converges for Re w > 0, to a holomorphic       *)
(* function (DSERIES_SUMS, HOLOMORPHIC_DSERIES), and                         *)
(* b(n) / n^(s - k) = a(n) / n^s for n >= 1.                                 *)
(* ------------------------------------------------------------------------- *)

let MF_SERIES_HOLOMORPHIC = prove
 (`!a k. (!e. &0 < e
              ==> ?C. !n. norm(vsum(1..n) a) <= C * &n rpow (&1 / &2 + e)) /\
         &1 / &2 < k
         ==> ?f. f holomorphic_on {s | Re s > k} /\
                 !s. k < Re s
                     ==> ((\n. a n / Cx(&n) cpow s) sums f s) (from 1)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2
   (MP_TAC o SPEC `(k - &1 / &2) / &2`) ASSUME_TAC) THEN
  ANTS_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `C:real` (fun th ->
    MP_TAC(SPEC `k:real` (MATCH_MP
     (ONCE_REWRITE_RULE[IMP_CONJ] MF_PARTIAL_SUMS) th)))) THEN
  ANTS_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `Q:real` (MP_TAC o SPEC `0` o CONJUNCT2)) THEN
  REWRITE_TAC[LE_0; ADD_CLAUSES; RPOW_ONE; REAL_MUL_RID] THEN DISCH_TAC THEN
  EXISTS_TAC
   `\s. dseries (\n. a n / Cx(&n) cpow Cx k) (s - Cx k)` THEN
  CONJ_TAC THENL
   [MP_TAC(ISPECL
     [`\s. s - Cx k`; `dseries (\n. a n / Cx(&n) cpow Cx k)`;
      `{s | Re s > k}`; `{s | Re s > &0}`] HOLOMORPHIC_ON_COMPOSE_GEN) THEN
    REWRITE_TAC[o_DEF] THEN DISCH_THEN MATCH_MP_TAC THEN
    SIMP_TAC[HOLOMORPHIC_ON_SUB; HOLOMORPHIC_ON_ID; HOLOMORPHIC_ON_CONST;
             IN_ELIM_THM; RE_SUB; RE_CX] THEN
    CONJ_TAC THENL [ASM_MESON_TAC[HOLOMORPHIC_DSERIES]; REAL_ARITH_TAC];
    X_GEN_TAC `s:complex` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`\n. a n / Cx(&n) cpow Cx k`; `s - Cx k`;
                   `Q:real`] DSERIES_SUMS) THEN
    ASM_REWRITE_TAC[RE_SUB; RE_CX; REAL_SUB_LT] THEN
    MATCH_MP_TAC(ONCE_REWRITE_RULE[IMP_CONJ] SUMS_EQ) THEN
    SIMP_TAC[IN_FROM; CPOW_SUB; CPOW_NUM_NZ; COMPLEX_FIELD
     `~(c = Cx(&0)) /\ ~(d = Cx(&0)) ==> (a / c) / (d / c) = a / d`]]);;

(* ------------------------------------------------------------------------- *)
(* MF_SERIES_HALFPLANE: let the sums of a be O(n^(1/2 + e)) for every e > 0, *)
(* and let G be holomorphic in the half-plane Re s > 1/2 and the sum of the  *)
(* series of a(n) / n^s for Re s > 1. Then that series converges to G(s)     *)
(* for Re s > 1/2. Take a real k with 1/2 < k < Re s and the sum f of        *)
(* MF_SERIES_HOLOMORPHIC. Then f and G are holomorphic in the half-plane     *)
(* Re w > k, and they agree for Re w > k + 1, where both are the sum of the  *)
(* series (SERIES_UNIQUE). So they agree for Re w > k                        *)
(* (ANALYTIC_CONTINUATION, with the point k + 2).                            *)
(* ------------------------------------------------------------------------- *)

let MF_SERIES_HALFPLANE = prove
 (`!a G. (!e. &0 < e
              ==> ?C. !n. norm(vsum(1..n) a) <= C * &n rpow (&1 / &2 + e)) /\
         G holomorphic_on {s | Re s > &1 / &2} /\
         (!s. &1 < Re s ==> ((\n. a n / Cx(&n) cpow s) sums G s) (from 1))
         ==> !s. &1 / &2 < Re s
                 ==> ((\n. a n / Cx(&n) cpow s) sums G s) (from 1)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  GEN_TAC THEN GEN_REWRITE_TAC LAND_CONV [REAL_LT_BETWEEN] THEN
  DISCH_THEN(X_CHOOSE_THEN `k:real` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL [`a:num->complex`; `k:real`] MF_SERIES_HOLOMORPHIC) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `f:complex->complex` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN
   `!w. w IN {s | Re s > k} ==> f w - G w = Cx(&0)`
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
    MATCH_MP_TAC HOLOMORPHIC_ON_SUBSET THEN
    EXISTS_TAC `{s | Re s > &1 / &2}` THEN
    ASM_REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN ASM_REAL_ARITH_TAC;
    REAL_ARITH_TAC;
    X_GEN_TAC `w:complex` THEN DISCH_TAC THEN
    MATCH_MP_TAC SERIES_UNIQUE THEN
    MAP_EVERY EXISTS_TAC
     [`\n. (a:num->complex) n / Cx(&n) cpow w`; `from 1`] THEN
    CONJ_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REAL_ARITH_TAC]);;

(* ------------------------------------------------------------------------- *)
(* MOBIUS_SERIES_XI: for Re s > 1/2 the series of mu converges to            *)
(* (s - 1) / Z(s). This is MF_SERIES_HALFPLANE for a = mu and                *)
(* G(s) = (s - 1) / Z(s): the sums of mu are O(n^(1/2 + e))                  *)
(* (MERTENS_FUNCTION_BOUND_NUM), G is holomorphic in the half-plane          *)
(* Re s > 1/2 (MF_INV_ZETA_XI_HOLOMORPHIC), and for Re s > 1 the sum of the  *)
(* series is 1 / zeta(s) (DIRICHLET_SERIES_MOBIUS), which is                 *)
(* (s - 1) / Z(s) as s is not 1 (MF_INV_ZETA_XI).                            *)
(* ------------------------------------------------------------------------- *)

let MOBIUS_SERIES_XI = prove
 (`!s. &1 / &2 < Re s
       ==> ((\n. Cx(mobius n) / Cx(&n) cpow s) sums
            (s - Cx(&1)) / rh_zeta_continuation s) (from 1)`,
  MP_TAC(ISPECL
   [`\n. Cx(mobius n)`; `\s. (s - Cx(&1)) / rh_zeta_continuation s`]
   MF_SERIES_HALFPLANE) THEN
  REWRITE_TAC[VSUM_CX; COMPLEX_NORM_CX; MERTENS_FUNCTION_BOUND_NUM;
              MF_INV_ZETA_XI_HOLOMORPHIC] THEN
  DISCH_THEN MATCH_MP_TAC THEN X_GEN_TAC `s:complex` THEN DISCH_TAC THEN
  SUBGOAL_THEN `~(s = Cx(&1))` ASSUME_TAC THENL
   [ASM_MESON_TAC[RE_CX; REAL_LT_REFL];
    ASM_SIMP_TAC[GSYM MF_INV_ZETA_XI; DIRICHLET_SERIES_MOBIUS]]);;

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

(* ------------------------------------------------------------------------- *)
(* The sums of mu(n) / n.                                                    *)
(* MF_RECIPROCAL_TAIL: the sum of mu(n) / n over N < n <= M is at most       *)
(* C (N + 1)^(e - 1/2). Let r = min(e, 1/4) and |M(n)| <= C n^(1/2 + r) for  *)
(* all n (MERTENS_FUNCTION_BOUND_NUM). MF_PARTIAL_SUMS with k = 1 and        *)
(* h = 1/2 + r gives the bound K (N + 1)^(r - 1/2), and                      *)
(* (N + 1)^(r - 1/2) <= (N + 1)^(e - 1/2).                                   *)
(* MOBIUS_RECIPROCAL_SUM_BOUND: let r = min(e, 1/2) and C the constant of    *)
(* MF_RECIPROCAL_TAIL for r; let x >= 1 and N the integer part of x. The     *)
(* series of mu(n) / n has the sum 0 (MOBIUS_SERIES_AT_1_REAL), so the sums  *)
(* over N < n <= M tend to minus the sum over n <= N as M grows              *)
(* (REAL_SUMS_OFFSET), and that sum is at most C (N + 1)^(r - 1/2) in        *)
(* absolute value (REALLIM_UBOUND). As x < N + 1 and r <= 1/2, this is at    *)
(* most C x^(r - 1/2) <= C x^(e - 1/2).                                      *)
(* ------------------------------------------------------------------------- *)

let MF_RECIPROCAL_TAIL = prove
 (`!e. &0 < e
       ==> ?C. &0 <= C /\
               !N M. N <= M
                     ==> abs(sum(N+1..M) (\n. mobius n / &n))
                         <= C * &(N + 1) rpow (e - &1 / &2)`,
  X_GEN_TAC `e:real` THEN DISCH_TAC THEN
  ABBREV_TAC `r = min e (&1 / &4)` THEN
  SUBGOAL_THEN `&0 < r /\ r <= e /\ r <= &1 / &4` STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "r" THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  MP_TAC(SPEC `r:real` MERTENS_FUNCTION_BOUND_NUM) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_TAC `C:real`) THEN
  MP_TAC(ISPECL [`\n. Cx(mobius n)`; `C:real`; `&1 / &2 + r`; `&1`]
        MF_PARTIAL_SUMS) THEN
  ASM_REWRITE_TAC[VSUM_CX; COMPLEX_NORM_CX; CPOW_ONE_RIGHT; GSYM CX_DIV] THEN
  ANTS_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `K:real` THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[] THEN
  MAP_EVERY X_GEN_TAC [`N:num`; `M:num`] THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`N:num`; `M:num`]) THEN
  ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC(REAL_ARITH `b <= c ==> a <= b ==> a <= c`) THEN
  MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC RPOW_MONO_LE THEN REWRITE_TAC[REAL_OF_NUM_LE; LE_ADDR] THEN
  ASM_REAL_ARITH_TAC);;

let MOBIUS_RECIPROCAL_SUM_BOUND = prove
 (`!e. &0 < e
       ==> ?C. !x. &1 <= x
                   ==> abs(sum {n | 1 <= n /\ &n <= x} (\n. mobius n / &n))
                       <= C * x rpow (e - &1 / &2)`,
  X_GEN_TAC `e:real` THEN DISCH_TAC THEN
  ABBREV_TAC `r = min e (&1 / &2)` THEN
  SUBGOAL_THEN `&0 < r /\ r <= e /\ r <= &1 / &2` STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "r" THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  MP_TAC(SPEC `r:real` MF_RECIPROCAL_TAIL) THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `C:real` THEN STRIP_TAC THEN
  X_GEN_TAC `x:real` THEN DISCH_TAC THEN
  MP_TAC(SPEC `x:real` FLOOR_POS) THEN
  ANTS_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_TAC `N:num`) THEN
  MP_TAC(SPEC `x:real` FLOOR) THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `(!n. &n <= x <=> n <= N) /\ 1 <= N`
   (CONJUNCTS_THEN2 (fun th -> REWRITE_TAC[th; GSYM numseg]) ASSUME_TAC)
  THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
  TRANS_TAC REAL_LE_TRANS `C * &(N + 1) rpow (r - &1 / &2)` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC(ISPEC `sequentially` REALLIM_UBOUND) THEN
    EXISTS_TAC `\M. abs(sum(N+1..M) (\n. mobius n / &n))` THEN
    REWRITE_TAC[TRIVIAL_LIMIT_SEQUENTIALLY; EVENTUALLY_SEQUENTIALLY] THEN
    CONJ_TAC THENL
     [MP_TAC(ISPECL [`\n. mobius n / &n`; `&0`; `1`; `N + 1`]
        REAL_SUMS_OFFSET) THEN
      ASM_REWRITE_TAC[MOBIUS_SERIES_AT_1_REAL; ADD_SUB;
                      ARITH_RULE `1 < N + 1 <=> 1 <= N`] THEN
      REWRITE_TAC[REAL_SERIES_FROM] THEN
      DISCH_THEN(MP_TAC o MATCH_MP REALLIM_ABS) THEN
      REWRITE_TAC[REAL_ARITH `abs(&0 - s) = abs s`];
      EXISTS_TAC `N:num` THEN ASM_SIMP_TAC[]];
    MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REWRITE_TAC[] THEN
    TRANS_TAC REAL_LE_TRANS `x rpow (r - &1 / &2)` THEN CONJ_TAC THENL
     [SUBST1_TAC(REAL_ARITH `r - &1 / &2 = --(&1 / &2 - r)`) THEN
      REWRITE_TAC[RPOW_NEG] THEN MATCH_MP_TAC REAL_LE_INV2 THEN
      CONJ_TAC THENL
       [MATCH_MP_TAC RPOW_POS_LT;
        MATCH_MP_TAC RPOW_LE2 THEN REWRITE_TAC[GSYM REAL_OF_NUM_ADD]];
      MATCH_MP_TAC RPOW_MONO_LE] THEN
    ASM_REAL_ARITH_TAC]);;

prioritize_real();;
prioritize_num();;
