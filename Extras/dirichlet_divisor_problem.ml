(* ========================================================================= *)
(* Dirichlet's divisor problem, from HOL Light's library and                 *)
(* Extras/kfree_numbers.ml alone: Dirichlet's theorem that the sum of the    *)
(* numbers of divisors tau(n) over n <= x is                                 *)
(* x log x + (2 gamma - 1) x + O(sqrt x), by the hyperbola method.           *)
(*                                                                           *)
(*   DIRICHLET_DIVISOR_PROBLEM                                               *)
(*     |- ?C. !x. &1 <= x                                                    *)
(*                ==> abs(sum {n | 1 <= n /\ &n <= x} (\n. &(tau n)) -       *)
(*                        (x * log x + (&2 * euler_mascheroni - &1) * x))    *)
(*                    <= C * sqrt x                                          *)
(*   DDP_DIVISOR_SUM                                                         *)
(*     |- !x. &1 <= x                                                        *)
(*            ==> abs(sum {n | 1 <= n /\ &n <= x} (\n. &(tau n)) -           *)
(*                    (x * log x + (&2 * euler_mascheroni - &1) * x))        *)
(*                <= &8 * sqrt x                                             *)
(*   DDP_HARMONIC_EULER                                                      *)
(*     |- !n. 1 <= n                                                         *)
(*            ==> log(&n) + euler_mascheroni <= sum(1..n) (\k. inv(&k)) /\   *)
(*                sum(1..n) (\k. inv(&k)) <= log(&n + &1) + euler_mascheroni *)
(*                                                                           *)
(* In the usual notation: let tau(n) be the number of the divisors of n,     *)
(* D(x) the sum of tau(n) over the natural numbers n with 1 <= n <= x,       *)
(* gamma = 0.5772... Euler's constant, H_n = 1 + 1/2 + ... + 1/n, and [u]    *)
(* the largest integer <= u. Then                                            *)
(*   D(x) = x log x + (2 gamma - 1) x + O(sqrt x)     for real x >= 1,       *)
(*   |D(x) - x log x - (2 gamma - 1) x| <= 8 sqrt x   for real x >= 1,       *)
(*   log n + gamma <= H_n <= log(n + 1) + gamma       for n >= 1.            *)
(* D(x) is also the number of the pairs (d,e) of natural numbers d, e >= 1   *)
(* with d e <= x, the lattice points under the hyperbola. The first          *)
(* statement is the theorem of Dirichlet (1849); see H. L. Montgomery and    *)
(* R. C. Vaughan, Multiplicative number theory I, chapter 2. The second      *)
(* statement gives a constant for it, which is not the best one. No          *)
(* hypothesis is used: this file needs HOL Light's library and               *)
(* Extras/kfree_numbers.ml, which itself stands on the library alone, so     *)
(* that its load reads no proof of a hypothesis of this repository. One      *)
(* lemma is taken from that file, KFREE_RANGE_NUMSEG (the n with             *)
(* 1 <= n <= x are 1, ..., [x]). What is known beyond the theorem is NOT     *)
(* proved here: the error term is O(x^(1/3) log x) by Voronoi (1903), and    *)
(* the exponent 1/3 has been lowered since; the least exponent is not        *)
(* known, and to find it is what is called Dirichlet's divisor problem       *)
(* today.                                                                    *)
(* Extras/piltz_divisor_problem.ml has, for every k >= 1, the number of the  *)
(* k-tuples of positive integers with product at most x with the error term  *)
(* O(x^(1/2 + e)) for every e > 0 (PILTZ_DIVISOR_PROBLEM), from the Lindelof *)
(* hypothesis, which is a theorem of this repository; D(x) is that number    *)
(* for k = 2, and the present theorem is what holds for it without any       *)
(* hypothesis. In the statements:                                            *)
(*                                                                           *)
(* - n, k, d, e, N and M are natural numbers, x is a real number, and &      *)
(*   embeds the natural numbers in the real numbers.                         *)
(* - tau is the number of the divisors of Library/multiplicative.ml of HOL   *)
(*   Light: tau n = CARD {d | d divides n} for n >= 1, and tau 0 = 0.        *)
(* - euler_mascheroni is Euler's constant gamma, defined in                  *)
(*   Multivariate/gamma.ml of HOL Light as the limit of H_n - log n          *)
(*   (EULER_MASCHERONI there).                                               *)
(* - log is the natural logarithm, sqrt the square root, inv(&k) is 1/k,     *)
(*   and floor u is the largest integer <= u, as a real number               *)
(*   (Library/floor.ml). N DIV d is the quotient of natural numbers, the     *)
(*   integer part of N / d.                                                  *)
(* - sum s f is the sum of the values of f over the finite set s, and 1..n   *)
(*   is the set of the natural numbers from 1 to n. The n with 1 <= n and    *)
(*   &n <= x are 1, ..., [x] (KFREE_RANGE_NUMSEG).                           *)
(*                                                                           *)
(* The route is the classical one, Dirichlet's hyperbola method.             *)
(* (a) For a natural number N the sum of tau(n) over n <= N is the sum of    *)
(*     [N/d] over d <= N (DDP_TAU_SUM): the pairs (d,n) with d | n and       *)
(*     n <= N are counted for each d, and d has [N/d] multiples n <= N.      *)
(*     This is SUM_SUM_DIVISORS of Sieve/nt.ml of HOL Light for the          *)
(*     function 1.                                                           *)
(* (b) Let M = [sqrt N], that is M^2 <= N < (M + 1)^2. The sum of [N/d]      *)
(*     over M < d <= N is the number of the pairs (d,e) with d > M, e >= 1   *)
(*     and d e <= N. In such a pair e <= M, because (M + 1)^2 > N; and for   *)
(*     e <= M the number of the d > M with d e <= N is [N/e] - M, because    *)
(*     M <= [N/e]. So the sum of [N/d] over d <= N is twice the sum of       *)
(*     [N/d] over d <= M, minus M^2 (DDP_HYPERBOLA): the lattice points      *)
(*     under the hyperbola are counted by columns to the left of M and by    *)
(*     rows below M, and the M^2 points of the square are in both counts.    *)
(* (c) If [x] = N, then [N/d] = [x/d] lies between x/d - 1 and x/d, so the   *)
(*     sum of [N/d] over d <= M differs from x H_M by at most M              *)
(*     (DDP_FLOOR_SUM).                                                      *)
(* (d) 1/(x + 1) <= log(x + 1) - log x <= 1/x for x > 0 (DDP_LOG_STEP).      *)
(*     So H_n - log n decreases and H_n - log(n + 1) increases               *)
(*     (DDP_HARMONIC_MONO). The first sequence tends to gamma                *)
(*     (EULER_MASCHERONI) and the second lies below it, so                   *)
(*     H_n - log(n + 1) <= gamma <= H_n - log n (DDP_HARMONIC_EULER).        *)
(* (e) Let x >= 1, y = sqrt x, N = [x] and M = [y]. Then M >= 1 and          *)
(*     M^2 <= N < (M + 1)^2, so D(x) = 2 S - M^2 by (a) and (b), where S is  *)
(*     the sum of [N/d] over d <= M, and |S - x H_M| <= M <= y by (c). As    *)
(*     log M <= log y <= log(M + 1), (d) gives                               *)
(*     |H_M - log y - gamma| <= log(M + 1) - log M <= 1/M, and x/M <= 2 y    *)
(*     because y <= 2 M. Also 0 <= x - M^2 = (y - M) (y + M) <= 2 y. With    *)
(*     log x = 2 log y,                                                      *)
(*       D(x) - x log x - (2 gamma - 1) x =                                  *)
(*       2 (S - x H_M) + 2 x (H_M - log y - gamma) + (x - M^2),              *)
(*     which is at most 2 y + 4 y + 2 y in absolute value                    *)
(*     (DDP_DIVISOR_SUM, and from it DIRICHLET_DIVISOR_PROBLEM).             *)
(*                                                                           *)
(* Lemmas:                                                                   *)
(*   DDP_LOG_STEP        1/(x + 1) <= log(x + 1) - log x <= 1/x for x > 0    *)
(*   DDP_HARMONIC_MONO   H_n - log n decreases, H_n - log(n + 1) increases   *)
(*   DDP_TAU_SUM         the sum of tau(n) over n <= N is the sum of [N/d]   *)
(*                       over d <= N                                         *)
(*   DDP_HYPERBOLA       the sum of [N/d] over d <= N is twice the sum over  *)
(*                       d <= [sqrt N], minus [sqrt N]^2                     *)
(*   DDP_FLOOR_SUM       the sum of [N/d] over d <= M differs from x H_M by  *)
(*                       at most M, if [x] = N                               *)
(*                                                                           *)
(* Needs Extras/kfree_numbers.ml (KFREE_RANGE_NUMSEG) of this repository     *)
(* and, of HOL Light: Library/floor.ml (floor, FLOOR, FLOOR_DIV_DIV,         *)
(* FLOOR_POS, REAL_FLOOR_FLOOR_DIV), Library/prime.ml (FINITE_DIVISORS),     *)
(* Library/multiplicative.ml (tau), Multivariate/transcendentals.ml (log,    *)
(* LOG_DIV, LOG_LE, LOG_LE_STRONG, LOG_MONO_LE_IMP, LOG_SQRT),               *)
(* Multivariate/realanalysis.ml (REALLIM_LBOUND, REALLIM_UBOUND),            *)
(* Multivariate/gamma.ml (euler_mascheroni, EULER_MASCHERONI) and            *)
(* Sieve/nt.ml (SUM_SUM_DIVISORS, SUM_CARD_SWAP); and of the files that      *)
(* these read, Multivariate/metric.ml (sequentially,                         *)
(* EVENTUALLY_SEQUENTIALLY, TRIVIAL_LIMIT_SEQUENTIALLY).                     *)
(* Priority: real.                                                           *)
(* ========================================================================= *)

(* This file reads Extras/kfree_numbers.ml and no other file of the          *)
(* repository. A file that needs it beside other files of the repository     *)
(* names those first: they read the proof of the Riemann hypothesis and with *)
(* it Multivariate/make_complex.ml of HOL Light, which must be read before   *)
(* the files that need parts of it.                                          *)

type_invention_error := false;;
needs "Library/floor.ml";;
type_invention_error := false;;
needs "Library/prime.ml";;
type_invention_error := false;;
needs "Library/multiplicative.ml";;
type_invention_error := false;;
needs "Multivariate/transcendentals.ml";;
type_invention_error := false;;
needs "Multivariate/realanalysis.ml";;
type_invention_error := false;;
needs "Multivariate/gamma.ml";;
type_invention_error := false;;
needs "Sieve/nt.ml";;
type_invention_error := false;;
needs "Extras/kfree_numbers.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* The harmonic numbers H_n = 1 + 1/2 + ... + 1/n against log n and Euler's  *)
(* constant gamma.                                                           *)
(*                                                                           *)
(* DDP_LOG_STEP: for real x > 0, 1/(x + 1) <= log(x + 1) - log x <= 1/x.     *)
(* The difference of the logarithms is log(1 + 1/x) <= 1/x (LOG_LE), and it  *)
(* is -log(1 - 1/(x + 1)) >= 1/(x + 1) (LOG_LE_STRONG).                      *)
(*                                                                           *)
(* DDP_HARMONIC_MONO: for 1 <= m <= n, H_n - log n <= H_m - log m and        *)
(* H_m - log(m + 1) <= H_n - log(n + 1). By induction on n - m: from n to    *)
(* n + 1 the first sequence changes by 1/(n + 1) - (log(n + 1) - log n)      *)
(* <= 0 and the second by 1/(n + 1) - (log(n + 2) - log(n + 1)) >= 0         *)
(* (DDP_LOG_STEP for n and for n + 1).                                       *)
(*                                                                           *)
(* DDP_HARMONIC_EULER: log n + gamma <= H_n <= log(n + 1) + gamma for        *)
(* n >= 1. The sequence H_m - log m tends to gamma (EULER_MASCHERONI). For   *)
(* m >= n its terms are at most H_n - log n, and at least                    *)
(* H_m - log(m + 1) >= H_n - log(n + 1) (DDP_HARMONIC_MONO); so the limit    *)
(* lies between these two numbers (REALLIM_UBOUND, REALLIM_LBOUND).          *)
(* (Beal/beal_lib_wc.ml of this repository has gamma <= H_m - log m, and     *)
(* that H_m - log m decreases, for its constant beal_wc_harmonic, as         *)
(* BEAL_WC_EULER_LE_HARMONIC_LOG and BEAL_WC_HARMONIC_LOG_ANTITONE; it reads *)
(* files of Beal/ and Tensor/, which this file does not read.)               *)
(* ------------------------------------------------------------------------- *)

let DDP_LOG_STEP = prove
 (`!x. &0 < x
       ==> inv(x + &1) <= log(x + &1) - log x /\
           log(x + &1) - log x <= inv x`,
  GEN_TAC THEN DISCH_TAC THEN
  MP_TAC(SPEC `inv x` LOG_LE) THEN
  MP_TAC(SPEC `--inv(x + &1)` LOG_LE_STRONG) THEN
  SUBGOAL_THEN
   `&1 + inv x = (x + &1) / x /\ &1 + --inv(x + &1) = x / (x + &1)`
   (CONJUNCTS_THEN SUBST1_TAC) THENL
   [UNDISCH_TAC `&0 < x` THEN CONV_TAC REAL_FIELD; ALL_TAC] THEN
  ASM_SIMP_TAC[LOG_DIV; REAL_LT_DIV; REAL_ARITH `&0 < x ==> &0 < x + &1`;
               REAL_LE_INV_EQ; REAL_LT_IMP_LE] THEN
  REAL_ARITH_TAC);;

let DDP_HARMONIC_MONO = prove
 (`!m n. 1 <= m /\ m <= n
         ==> sum(1..n) (\k. inv(&k)) - log(&n) <=
             sum(1..m) (\k. inv(&k)) - log(&m) /\
             sum(1..m) (\k. inv(&k)) - log(&m + &1) <=
             sum(1..n) (\k. inv(&k)) - log(&n + &1)`,
  GEN_TAC THEN REWRITE_TAC[IMP_CONJ; RIGHT_FORALL_IMP_THM] THEN DISCH_TAC THEN
  REWRITE_TAC[LE_EXISTS; LEFT_IMP_EXISTS_THM] THEN
  ONCE_REWRITE_TAC[SWAP_FORALL_THM] THEN REWRITE_TAC[FORALL_UNWIND_THM2] THEN
  INDUCT_TAC THEN REWRITE_TAC[ADD_CLAUSES; REAL_LE_REFL] THEN
  REWRITE_TAC[SUM_CLAUSES_NUMSEG; ARITH_RULE `1 <= SUC k`] THEN
  MP_TAC(SPEC `&(SUC(m + d))` DDP_LOG_STEP) THEN
  MP_TAC(SPEC `&(m + d)` DDP_LOG_STEP) THEN
  ASM_SIMP_TAC[REAL_OF_NUM_LT; LT_0; ARITH_RULE `1 <= m ==> 0 < m + d`] THEN
  REWRITE_TAC[GSYM REAL_OF_NUM_SUC] THEN ASM_REAL_ARITH_TAC);;

let DDP_HARMONIC_EULER = prove
 (`!n. 1 <= n
       ==> log(&n) + euler_mascheroni <= sum(1..n) (\k. inv(&k)) /\
           sum(1..n) (\k. inv(&k)) <= log(&n + &1) + euler_mascheroni`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[REAL_ARITH `l + g <= s <=> g <= s - l`;
              REAL_ARITH `s <= l + g <=> s - l <= g`] THENL
   [MATCH_MP_TAC(ISPEC `sequentially` REALLIM_UBOUND);
    MATCH_MP_TAC(ISPEC `sequentially` REALLIM_LBOUND)] THEN
  EXISTS_TAC `\n. sum(1..n) (\k. inv(&k)) - log(&n)` THEN
  REWRITE_TAC[EULER_MASCHERONI; TRIVIAL_LIMIT_SEQUENTIALLY;
              EVENTUALLY_SEQUENTIALLY] THEN
  EXISTS_TAC `n:num` THEN X_GEN_TAC `m:num` THEN DISCH_TAC THEN
  (SUBGOAL_THEN `1 <= m` ASSUME_TAC THENL [ASM_ARITH_TAC; ALL_TAC]) THEN
  MP_TAC(SPECL [`n:num`; `m:num`] DDP_HARMONIC_MONO) THEN
  MP_TAC(SPECL [`&m`; `&m + &1`] LOG_MONO_LE_IMP) THEN
  ASM_SIMP_TAC[REAL_OF_NUM_LT; LE_1] THEN REAL_ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* The lattice points under the hyperbola, for a natural number N.           *)
(*                                                                           *)
(* DDP_TAU_SUM: the sum of tau(n) over 1 <= n <= N is the sum of [N/d] over  *)
(* 1 <= d <= N. For n >= 1, tau(n) is the sum of 1 over the divisors of n,   *)
(* and SUM_SUM_DIVISORS of Sieve/nt.ml turns the sum over n <= N of the sum  *)
(* over the d | n into the sum over d <= N of the sum over the k <= [N/d]    *)
(* (n = k d).                                                                *)
(*                                                                           *)
(* DDP_HYPERBOLA: if M^2 <= N < (M + 1)^2, the sum of [N/d] over d <= N is   *)
(* twice the sum of [N/d] over d <= M, minus M^2. The sum over M < d <= N is *)
(* the sum over these d of the number of the e in 1..M with d e <= N (they   *)
(* are the e <= [N/d]: if d e <= N with d >= M + 1, then e <= M, because     *)
(* (M + 1)^2 > N). Exchanging the two counts (SUM_CARD_SWAP of Sieve/nt.ml)  *)
(* it is the sum over e <= M of the number of the d in M+1..N with           *)
(* d e <= N; these are the d with M + 1 <= d <= [N/e], and M <= [N/e]        *)
(* because e M <= M^2 <= N, so their number is [N/e] - M.                    *)
(* (Sieve/titchmarsh.ml of HOL Light has the hyperbola identity for the      *)
(* divisors of one number as HYPERBOLA_TAU; its load reads the theorems of   *)
(* Siegel and Walfisz, of Bombieri and Vinogradov and of Brun and            *)
(* Titchmarsh, many files of Sieve/ that this file does not need.)           *)
(*                                                                           *)
(* DDP_FLOOR_SUM: if floor x = N, the sum of [N/d] over d <= M differs from  *)
(* x H_M by at most M. For d >= 1, [N/d] = floor(N / d) (FLOOR_DIV_DIV) =    *)
(* floor(x / d) (REAL_FLOOR_FLOOR_DIV), which differs from x / d by at most  *)
(* 1 (FLOOR). (KFREE_FLOOR_SUM of Extras/kfree_numbers.ml is the same        *)
(* estimate for the sum of the mu(d) floor(x / d^k) over the d <= y.)        *)
(* ------------------------------------------------------------------------- *)

let DDP_TAU_SUM = prove
 (`!N. sum(1..N) (\n. &(tau n)) = sum(1..N) (\d. &(N DIV d))`,
  GEN_TAC THEN
  MP_TAC(ISPECL [`\(n:num) (d:num). &1`; `N:num`] SUM_SUM_DIVISORS) THEN
  REWRITE_TAC[SUM_CONST_NUMSEG; ADD_SUB; REAL_MUL_RID] THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN MATCH_MP_TAC SUM_EQ_NUMSEG THEN
  X_GEN_TAC `n:num` THEN STRIP_TAC THEN
  ASM_SIMP_TAC[tau; LE_1; CARD_EQ_SUM; FINITE_DIVISORS]);;

let DDP_HYPERBOLA = prove
 (`!N M. M EXP 2 <= N /\ N < (M + 1) EXP 2
         ==> sum(1..N) (\d. &(N DIV d)) =
             &2 * sum(1..M) (\d. &(N DIV d)) - &M pow 2`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `(M:num) <= N` ASSUME_TAC THENL
   [ASM_SMT_TAC[EXP_2; LE_SQUARE_REFL; LE_TRANS]; ALL_TAC] THEN
  MP_TAC(ISPECL [`\d. &(N DIV d)`; `1`; `M:num`; `N:num`] SUM_COMBINE_R) THEN
  ASM_REWRITE_TAC[ARITH_RULE `1 <= M + 1`] THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN
  MATCH_MP_TAC(REAL_ARITH `b = a - m ==> a + b = &2 * a - m`) THEN
  TRANS_TAC EQ_TRANS
   `sum(M+1..N) (\d. &(CARD {e | e IN 1..M /\ d * e <= N}))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC SUM_EQ_NUMSEG THEN X_GEN_TAC `d:num` THEN STRIP_TAC THEN
    REWRITE_TAC[REAL_OF_NUM_EQ] THEN
    GEN_REWRITE_TAC LAND_CONV [GSYM CARD_NUMSEG_1] THEN AP_TERM_TAC THEN
    REWRITE_TAC[EXTENSION; IN_ELIM_THM; IN_NUMSEG] THEN X_GEN_TAC `e:num` THEN
    MP_TAC(SPECL [`d:num`; `N:num`; `e:num`] LE_RDIV_EQ) THEN
    MP_TAC(SPECL [`M + 1`; `d:num`; `M + 1`; `e:num`] LE_MULT2) THEN
    REWRITE_TAC[GSYM EXP_2] THEN ASM_ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(ISPECL [`\d e. d * e <= (N:num)`; `M+1..N`; `1..M`]
    SUM_CARD_SWAP) THEN
  REWRITE_TAC[FINITE_NUMSEG] THEN DISCH_THEN SUBST1_TAC THEN
  SUBGOAL_THEN `&M pow 2 = sum(1..M) (\e. &M)` SUBST1_TAC THENL
   [REWRITE_TAC[SUM_CONST_NUMSEG; ADD_SUB; REAL_POW_2]; ALL_TAC] THEN
  REWRITE_TAC[GSYM SUM_SUB_NUMSEG] THEN MATCH_MP_TAC SUM_EQ_NUMSEG THEN
  X_GEN_TAC `e:num` THEN STRIP_TAC THEN REWRITE_TAC[] THEN
  MP_TAC(SPECL [`e:num`; `M:num`; `M:num`; `M:num`] LE_MULT2) THEN
  ASM_REWRITE_TAC[LE_REFL; GSYM EXP_2] THEN DISCH_TAC THEN
  SUBGOAL_THEN `{d | d IN M+1..N /\ d * e <= N} = M+1..N DIV e`
  SUBST1_TAC THENL
   [REWRITE_TAC[EXTENSION; IN_ELIM_THM; IN_NUMSEG] THEN X_GEN_TAC `d:num` THEN
    MP_TAC(SPECL [`e:num`; `N:num`; `d:num`] LE_RDIV_EQ) THEN
    MP_TAC(SPECL [`N:num`; `e:num`] DIV_LE) THEN ASM_SIMP_TAC[LE_1] THEN
    ARITH_TAC;
    SUBGOAL_THEN `M <= N DIV e` ASSUME_TAC THENL
     [ASM_SIMP_TAC[LE_RDIV_EQ; LE_1] THEN ASM_ARITH_TAC; ALL_TAC] THEN
    ASM_SIMP_TAC[CARD_NUMSEG; GSYM REAL_OF_NUM_SUB;
                 ARITH_RULE `(q + 1) - (m + 1) = q - m`]]);;

let DDP_FLOOR_SUM = prove
 (`!x N M. floor x = &N
           ==> abs(sum(1..M) (\d. &(N DIV d)) -
                   x * sum(1..M) (\d. inv(&d))) <= &M`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[GSYM SUM_LMUL; GSYM SUM_SUB_NUMSEG] THEN
  MP_TAC(ISPECL [`1..M`; `\d. &(N DIV d) - x * inv(&d)`; `&1`]
    SUM_ABS_BOUND) THEN
  REWRITE_TAC[FINITE_NUMSEG; CARD_NUMSEG_1; REAL_MUL_RID; IN_NUMSEG] THEN
  DISCH_THEN MATCH_MP_TAC THEN X_GEN_TAC `d:num` THEN STRIP_TAC THEN
  ASM_SIMP_TAC[GSYM FLOOR_DIV_DIV; LE_1] THEN
  FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN
  REWRITE_TAC[REAL_FLOOR_FLOOR_DIV; GSYM real_div] THEN
  MP_TAC(SPEC `x / &d` FLOOR) THEN REAL_ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* Dirichlet's theorem.                                                      *)
(*                                                                           *)
(* DDP_DIVISOR_SUM: |D(x) - x log x - (2 gamma - 1) x| <= 8 sqrt x for real  *)
(* x >= 1. Let y = sqrt x, N = floor x and M = floor y (FLOOR_POS, FLOOR).   *)
(* The n with 1 <= n and &n <= x are 1, ..., N (KFREE_RANGE_NUMSEG of        *)
(* Extras/kfree_numbers.ml), so D(x) is the sum of tau(n) over 1..N. From    *)
(* M <= y < M + 1, y^2 = x and N <= x < N + 1: M >= 1 and                    *)
(* M^2 <= N < (M + 1)^2. So D(x) = 2 S - M^2 with S the sum of [N/d] over    *)
(* d <= M (DDP_TAU_SUM, DDP_HYPERBOLA), and |S - x H_M| <= M                 *)
(* (DDP_FLOOR_SUM). As log M <= log y <= log(M + 1), DDP_HARMONIC_EULER and  *)
(* DDP_LOG_STEP give -1/M <= H_M - log y - gamma <= 1/M. Then x/M <= 2 y,    *)
(* because y <= 2 M; M^2 <= x; and x - M^2 = (y - M) (y + M) <= 2 y. With    *)
(* log x = 2 log y (LOG_SQRT),                                               *)
(*   D(x) - x log x - (2 gamma - 1) x =                                      *)
(*   2 (S - x H_M) + 2 x (H_M - log y - gamma) + (x - M^2),                  *)
(* at most 2 y + 4 y + 2 y in absolute value.                                *)
(*                                                                           *)
(* DIRICHLET_DIVISOR_PROBLEM: the theorem with a constant that is only said  *)
(* to exist.                                                                 *)
(* ------------------------------------------------------------------------- *)

let DDP_DIVISOR_SUM = prove
 (`!x. &1 <= x
       ==> abs(sum {n | 1 <= n /\ &n <= x} (\n. &(tau n)) -
               (x * log x + (&2 * euler_mascheroni - &1) * x))
           <= &8 * sqrt x`,
  X_GEN_TAC `x:real` THEN DISCH_TAC THEN ABBREV_TAC `y = sqrt x` THEN
  SUBGOAL_THEN `&1 <= y /\ y pow 2 = x` STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "y" THEN CONJ_TAC THENL
     [MATCH_MP_TAC REAL_LE_RSQRT THEN ASM_REAL_ARITH_TAC;
      MATCH_MP_TAC SQRT_POW_2 THEN ASM_REAL_ARITH_TAC];
    ALL_TAC] THEN
  MP_TAC(SPEC `x:real` KFREE_RANGE_NUMSEG) THEN
  MP_TAC(SPEC `y:real` FLOOR_POS) THEN
  ASM_SIMP_TAC[REAL_ARITH `&1 <= x ==> &0 <= x`] THEN
  DISCH_THEN(X_CHOOSE_TAC `M:num`) THEN
  DISCH_THEN(X_CHOOSE_THEN `N:num`
   (CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC)) THEN
  MP_TAC(SPEC `x:real` FLOOR) THEN MP_TAC(SPEC `y:real` FLOOR) THEN
  ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `1 <= M /\ M EXP 2 <= N /\ N < (M + 1) EXP 2`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[ARITH_RULE `1 <= M <=> 0 < M`;
                ARITH_RULE `M EXP 2 <= N <=> M EXP 2 < N + 1`] THEN
    REWRITE_TAC[GSYM REAL_OF_NUM_LT; GSYM REAL_OF_NUM_POW;
                GSYM REAL_OF_NUM_ADD] THEN
    MP_TAC(SPECL [`2`; `&M`; `y:real`] REAL_POW_LE2) THEN
    MP_TAC(SPECL [`2`; `y:real`; `&M + &1`] REAL_POW_LT2) THEN
    ASM_REWRITE_TAC[REAL_POS; ARITH_EQ] THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `&1 <= &M` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[REAL_OF_NUM_LE]; ALL_TAC] THEN
  REWRITE_TAC[DDP_TAU_SUM] THEN
  MP_TAC(SPECL [`N:num`; `M:num`] DDP_HYPERBOLA) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  SUBGOAL_THEN `log x = &2 * log y` SUBST1_TAC THENL
   [MP_TAC(SPEC `x:real` LOG_SQRT) THEN ASM_REWRITE_TAC[] THEN
    ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(SPECL [`x:real`; `N:num`; `M:num`] DDP_FLOOR_SUM) THEN
  MP_TAC(SPEC `M:num` DDP_HARMONIC_EULER) THEN
  MP_TAC(SPEC `&M` DDP_LOG_STEP) THEN
  MP_TAC(SPECL [`&M`; `y:real`] LOG_MONO_LE_IMP) THEN
  MP_TAC(SPECL [`y:real`; `&M + &1`] LOG_MONO_LE_IMP) THEN
  ASM_SIMP_TAC[REAL_LT_IMP_LE; REAL_ARITH `&1 <= y ==> &0 < y`] THEN
  MAP_EVERY ABBREV_TAC
   [`S = sum(1..M) (\d. &(N DIV d))`; `H = sum(1..M) (\d. inv(&d))`] THEN
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `x * inv(&M) <= &2 * y /\ &M pow 2 <= x /\ x - &M pow 2 <= &2 * y /\
    x * (H - (log y + euler_mascheroni)) <= x * inv(&M) /\
    x * --inv(&M) <= x * (H - (log y + euler_mascheroni))`
  MP_TAC THENL
   [REPEAT CONJ_TAC THENL
     [REWRITE_TAC[GSYM real_div] THEN
      ASM_SIMP_TAC[REAL_LE_LDIV_EQ; REAL_ARITH `&1 <= y ==> &0 < y`] THEN
      SUBGOAL_THEN `y * y <= y * &2 * &M` MP_TAC THENL
       [MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
      UNDISCH_TAC `y pow 2 = x` THEN REAL_ARITH_TAC;
      REWRITE_TAC[REAL_OF_NUM_POW] THEN TRANS_TAC REAL_LE_TRANS `&N` THEN
      ASM_REWRITE_TAC[REAL_OF_NUM_LE];
      SUBGOAL_THEN `(y - &M) * (y + &M) <= &1 * (y + &M)` MP_TAC THENL
       [MATCH_MP_TAC REAL_LE_RMUL THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
      UNDISCH_TAC `y pow 2 = x` THEN UNDISCH_TAC `&M <= y` THEN
      REAL_ARITH_TAC;
      MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REAL_ARITH_TAC;
      MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REAL_ARITH_TAC];
    ASM_REAL_ARITH_TAC]);;

let DIRICHLET_DIVISOR_PROBLEM = prove
 (`?C. !x. &1 <= x
           ==> abs(sum {n | 1 <= n /\ &n <= x} (\n. &(tau n)) -
                   (x * log x + (&2 * euler_mascheroni - &1) * x))
               <= C * sqrt x`,
  EXISTS_TAC `&8` THEN REWRITE_TAC[DDP_DIVISOR_SUM]);;

prioritize_real();;
prioritize_num();;
