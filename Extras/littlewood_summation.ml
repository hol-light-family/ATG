(* ========================================================================= *)
(* Summation by parts twice, and from it a bound for a Dirichlet series at   *)
(* the real points 1 < sigma <= 2 in terms of the Cesaro sums of its         *)
(* coefficients, from HOL Light's library alone.                             *)
(*                                                                           *)
(*   LW_SECOND_ABEL                                                          *)
(*     |- !c p Y M.                                                          *)
(*          Y <= M                                                           *)
(*          ==> vsum(Y+1..M) (\n. c n * p n) =                               *)
(*              vsum(Y+1..M)                                                 *)
(*                  (\n. vsum(1..n) (\j. c j * Cx(&n - &j)) *                *)
(*                       (p(n + 1) - Cx(&2) * p n + p(n - 1))) +             *)
(*              vsum(1..M+1) (\j. c j * Cx(&(M + 1) - &j)) * p M -           *)
(*              vsum(1..M) (\j. c j * Cx(&M - &j)) * p(M + 1) -              *)
(*              vsum(1..Y+1) (\j. c j * Cx(&(Y + 1) - &j)) * p Y +           *)
(*              vsum(1..Y) (\j. c j * Cx(&Y - &j)) * p(Y + 1)                *)
(*                                                                           *)
(*   LW_DSERIES_LINE                                                         *)
(*     |- ?A. !c e t E sigma.                                                *)
(*              (!n. 1 <= n ==> norm(c n) <= mangoldt n) /\                  *)
(*              abs e <= &1 /\ (e = &0 \/ &1 <= abs t) /\                    *)
(*              (!N. 1 <= N                                                  *)
(*                   ==> norm(vsum(1..N) (\n. c n * Cx(&N - &n)) -           *)
(*                            Cx e * Cx(&N) cpow (Cx(&2) - ii * Cx t) /      *)
(*                            ((Cx(&1) - ii * Cx t) * (Cx(&2) - ii * Cx t))) *)
(*                       <= E * &N rpow (&3 / &2)) /\                        *)
(*              &1 < sigma /\ sigma <= &2                                    *)
(*              ==> norm(dseries c (Cx sigma)) <= A * (&1 + log(E + &2))     *)
(*                                                                           *)
(* In the usual notation. For complex numbers c(1), c(2), ... let            *)
(*                                                                           *)
(*   B(N) = the sum of c(n) (N - n) over n <= N,                             *)
(*                                                                           *)
(* which is the sum of the partial sums c(1) + ... + c(k) over k < N, and    *)
(* N times the Cesaro mean, the sum of c(n) (1 - n/N) over n <= N. The first *)
(* statement is summation by parts twice: for all complex numbers p(0),      *)
(* p(1), ... and all natural numbers Y <= M,                                 *)
(*                                                                           *)
(*   the sum of c(n) p(n) over Y < n <= M                                    *)
(*     = the sum of B(n) (p(n + 1) - 2 p(n) + p(n - 1)) over Y < n <= M      *)
(*       + B(M + 1) p(M) - B(M) p(M + 1) - B(Y + 1) p(Y) + B(Y) p(Y + 1).    *)
(*                                                                           *)
(* The second statement: there is an absolute constant A such that, if       *)
(* |c(n)| <= Lambda(n) for all n >= 1 (Lambda is von Mangoldt's function),   *)
(* if e and t are real numbers with |e| <= 1 and with e = 0 or |t| >= 1,     *)
(* and if                                                                    *)
(*                                                                           *)
(*   |B(N) - e N^(2 - i t) / ((1 - i t) (2 - i t))| <= E N^(3/2)             *)
(*                                                                           *)
(* for all N >= 1, then for 1 < sigma <= 2                                   *)
(*                                                                           *)
(*   |the sum of c(n) n^(-sigma) over all n >= 1| <= A (1 + log(E + 2)).     *)
(*                                                                           *)
(* The bound does not depend on sigma, and it depends on E only through      *)
(* the logarithm of E; the bound that |c(n)| <= Lambda(n) alone gives is of  *)
(* the order 1/(sigma - 1). (The hypothesis at N = 1 makes E >= 0. The main  *)
(* term e N^(2 - i t) / ((1 - i t) (2 - i t)) is that of coefficients of     *)
(* the size e n^(-i t), whose series e zeta(sigma + i t) is not bounded      *)
(* near sigma = 1 for t = 0: hence the condition |t| >= 1 for e <> 0.)       *)
(*                                                                           *)
(* In the statements:                                                        *)
(*                                                                           *)
(* - c and p are functions from the natural numbers to the complex numbers,  *)
(*   Cx embeds the real numbers in the complex numbers and & the natural     *)
(*   numbers in the real numbers, ii is the imaginary unit, and vsum(a..b)   *)
(*   is the sum over the natural numbers from a to b.                        *)
(* - mangoldt is von Mangoldt's function of Examples/mangoldt.ml of HOL      *)
(*   Light, and dseries c s is the sum of the series of the c(n) / n^s over  *)
(*   n >= 1 (infsum, in Sieve/dseries.ml of HOL Light); under the            *)
(*   hypothesis on c this series converges absolutely for Re s > 1.          *)
(* - cpow is the complex power and rpow the real power with a real           *)
(*   exponent: Cx(&N) cpow (Cx(&2) - ii * Cx t) is N^(2 - i t) and           *)
(*   &N rpow (&3 / &2) is N^(3/2).                                           *)
(* - The constant A is bound by a quantifier and depends on nothing.         *)
(*                                                                           *)
(* The second theorem is the step from weighted sums to the series in the    *)
(* proof of the bounds of J. E. Littlewood (1926, 1928) on the line 1. Let   *)
(* f be an admissible function in the sense of Extras/von_koch_zeta.ml       *)
(* whose zeros in Re s > 0 lie on the line Re s = 1/2, and let the a(n) be   *)
(* the coefficients of the Dirichlet series of e/(s - 1) - f'/f(s) (for      *)
(* f(s) = (s - 1) zeta(s): e = 1 and a = Lambda; for the L-function of a     *)
(* non-principal character chi: e = 0 and a = chi Lambda). For               *)
(* c(n) = a(n) n^(-i t) the hypothesis above holds with E a constant times   *)
(* log K + (m + 1) log(|t| + 2), K and m being the constants of f            *)
(* (LW_CESARO_TWIST of Extras/littlewood_cesaro.ml), and the conclusion is   *)
(* a bound of the order log log for the logarithmic derivative to the right  *)
(* of the line 1, from which Extras/littlewood_line_one.ml takes the bounds  *)
(* on the line 1. The classical proofs (E. C. Titchmarsh, The theory of the  *)
(* Riemann zeta-function, chapter XIV; H. L. Montgomery and R. C. Vaughan,   *)
(* Multiplicative number theory I, chapter 13) take the sums with a smooth   *)
(* weight, the first of them with exp(-n/x). With the Cesaro weight 1 - n/x  *)
(* of Extras/von_koch_cesaro.ml the series is reached by summation by parts  *)
(* twice. The statement does not give the size of the constant A (the proof  *)
(* has A = 503), so that the order log log of Littlewood's bounds follows    *)
(* from it but not his constants 2 exp(gamma) and 12 exp(gamma) / pi^2,      *)
(* with Euler's constant gamma; these are not proved here. No hypothesis is  *)
(* used in this file, and it needs HOL Light's library alone: its load       *)
(* reads no other proof of this repository, and the two theorems are         *)
(* statements about sequences of complex numbers.                            *)
(*                                                                           *)
(* The route.                                                                *)
(* - Summation by parts. B(N + 1) - B(N) = c(1) + ... + c(N)                 *)
(*   (LW_SECOND_SUM_STEP), so that B(n + 2) - 2 B(n + 1) + B(n) = c(n + 1),  *)
(*   and for every sequence B with this property the identity of             *)
(*   LW_SECOND_ABEL follows by induction on M (LW_SECOND_ABEL_ABSTRACT).     *)
(* - The second difference. Let p(n) = n^(-sigma) and                        *)
(*   D(n) = p(n + 1) - 2 p(n) + p(n - 1). By Taylor's theorem to the third   *)
(*   order on the interval [n - 1, n + 1] (REAL_TAYLOR of                    *)
(*   Multivariate/realanalysis.ml), for 1 <= sigma <= 2 and n >= 2,          *)
(*     |D(n) - sigma (sigma + 1) n^(-sigma - 2)| <= 128 n^(-4)               *)
(*   (LW_SECOND_DIFFERENCE), and so |D(n)| <= 134 n^(-3)                     *)
(*   (LW_SECOND_DIFFERENCE_BOUND).                                           *)
(* - The partial sums. Let 1 <= Y <= M be natural numbers. The sum of the    *)
(*   c(n) n^(-sigma) over n <= M is split at Y, and the sum over             *)
(*   Y < n <= M is transformed by LW_SECOND_ABEL with this p.                *)
(*   The sum over n <= Y is at most the sum of Lambda(n)/n over n <= Y in    *)
(*   absolute value, which is at most log Y + 21 (MERTENS_LEMMA of           *)
(*   Examples/mangoldt.ml): LW_HEAD.                                         *)
(*   The terms at the ends: B(N + 1) p(N) - B(N) p(N + 1) is                 *)
(*   (c(1) + ... + c(N)) p(N) + B(N) (p(N) - p(N + 1)). By Chebyshev's       *)
(*   bound psi(N) <= 18 N (PSI_BOUND, ibid.) the sum of the c(n) over        *)
(*   n <= N is at most 18 N and B(N) at most 18 N^2 in absolute value, and   *)
(*   p(N) - p(N + 1) <= sigma N^(-sigma - 1) (CPOW_DIFF_BOUND of             *)
(*   Sieve/dseries.ml). So the terms at each end are at most 18 + 36         *)
(*   together: LW_BOUNDARY.                                                  *)
(*   In the sum of B(n) D(n) over Y < n <= M, B(n) is the main term          *)
(*   e n^(2 - i t) / ((1 - i t) (2 - i t)) plus a remainder that is at       *)
(*   most E n^(3/2) in absolute value. The remainders contribute at most     *)
(*   the sum of 134 E n^(-3/2) over n > Y, which is at most                  *)
(*   268 E / sqrt Y (SUM_RPOW_TAIL of Sieve/dseries.ml): LW_ERROR_TERM.      *)
(* - The main term, for e <> 0, where |t| >= 1. With s = sigma + i t,        *)
(*   n^(2 - i t) D(n) is sigma (sigma + 1) n^(-s) up to 128 n^(-2). The      *)
(*   sums of n^(-s) over Y < n <= M are at most 2/|s - 1| + 4 |s| in         *)
(*   absolute value (LW_POWER_SUM): such a sum is the difference of two      *)
(*   tails of the series of zeta(s), and the tail after the terms n <= k     *)
(*   is (k + 1)^(1 - s) / (s - 1) up to 2 |s| (NEARZETA_BOUND_SHARP of       *)
(*   100/pnt.ml). So the sum of n^(2 - i t) D(n) over Y < n <= M is at most  *)
(*   212 |t| in absolute value (LW_MAIN_SUM), and as                         *)
(*   |(1 - i t) (2 - i t)| >= 2 |t| the main term contributes at most 106    *)
(*   (LW_MAIN_TERM). Of the zeta function only this bound for the tails of   *)
(*   its series is used, and the value zeta(s) cancels in the difference;    *)
(*   no bound for zeta(sigma + i t) is needed.                               *)
(* - Together: for all natural numbers 1 <= Y <= M,                          *)
(*     |the sum of c(n) n^(-sigma) over n <= M|                              *)
(*       <= log Y + 235 + 268 E / sqrt Y                                     *)
(*   (LW_DSERIES_PARTIAL). The series converges (DSERIES_SUMS_ABS of         *)
(*   Sieve/dseries.ml, with Lambda(n) <= log n: MANGOLDT_LE_LOG of           *)
(*   Sieve/nt.ml), so its sum has the same bound, for every Y >= 1. For      *)
(*   Y = [E^2] + 2, where log Y <= 2 log(E + 2) and E <= sqrt Y, the bound   *)
(*   is at most 503 (1 + log(E + 2)).                                        *)
(*                                                                           *)
(* Lemmas:                                                                   *)
(*   LW_SECOND_SUM_STEP          B(N + 1) = B(N) + c(1) + ... + c(N)         *)
(*   LW_SECOND_ABEL_ABSTRACT     summation by parts twice for any B with     *)
(*                               B(n + 2) - 2 B(n + 1) + B(n) = c(n + 1)     *)
(*   LW_RPOW_NEG_LE              x^(-a) <= 1/x^k for x >= 1 and a >= k       *)
(*   LW_CX_RPOW_NEG              n^(-x) as a quotient of complex numbers     *)
(*   LW_SECOND_DIFFERENCE        the second difference of n^(-sigma) is      *)
(*                               sigma (sigma + 1) n^(-sigma - 2) up to      *)
(*                               128 n^(-4)                                  *)
(*   LW_SECOND_DIFFERENCE_BOUND  it is at most 134 n^(-3)                    *)
(*   LW_POWER_SUM                the sums of n^(-s) over Y < n <= M are at   *)
(*                               most 2/|s - 1| + 4 |s|, for Re s > 1        *)
(*   LW_MAIN_SUM                 the sums of n^(2 - i t) D(n) are at most    *)
(*                               212 |t|, for |t| >= 1                       *)
(*   LW_MAIN_TERM                the main term contributes at most 106       *)
(*   LW_ERROR_TERM               the remainders contribute at most           *)
(*                               268 E / sqrt Y                              *)
(*   LW_BOUNDARY                 |B(N + 1) p(N) - B(N) p(N + 1)| <= 54       *)
(*   LW_HEAD                     the sum over n <= Y is at most log Y + 21   *)
(*   LW_DSERIES_PARTIAL          the bound for the sums over n <= M          *)
(*                                                                           *)
(* Needs, of HOL Light: Examples/mangoldt.ml (mangoldt, PSI_BOUND,           *)
(* MERTENS_LEMMA), 100/pnt.ml (NEARZETA_BOUND_SHARP), Sieve/nt.ml            *)
(* (MANGOLDT_LE_LOG), Sieve/dseries.ml (dseries, DSERIES_SUMS_ABS,           *)
(* SUM_RPOW_TAIL, CPOW_DIFF_BOUND, NORM_CPOW_NUM, NORM_DIV_CPOW_NUM),        *)
(* Multivariate/realanalysis.ml (REAL_TAYLOR, REAL_DIFF_TAC),                *)
(* Multivariate/transcendentals.ml (rpow, cpow, CX_RPOW, CPOW_ADD,           *)
(* CPOW_NEG, RPOW_ADD, RPOW_NEG, RPOW_POW, RPOW_ONE, RPOW_SQRT,              *)
(* RPOW_MONO_LE, RPOW_LE_1, RPOW_POS_LE, REAL_ABS_RPOW, LOG_POS, LOG_POW,    *)
(* LOG_MONO_LE_IMP) and Library/floor.ml (FLOOR, FLOOR_POS); and of the      *)
(* files that these read, Multivariate/zeta.ml (riemann_zeta),               *)
(* Multivariate/complex_algebra.ml (Cx, ii, complex_div, COMPLEX_NORM_MUL,   *)
(* COMPLEX_NORM_DIV, COMPLEX_NORM_CX, COMPLEX_NORM_II, COMPLEX_NORM_NZ,      *)
(* COMPLEX_NORM_GE_RE_IM, CX_ADD, CX_SUB, CX_MUL, CX_NEG, RE_CX, IM_CX,      *)
(* RE_MUL_II, IM_MUL_II, VSUM_COMPLEX_LMUL, COMPLEX_RING),                   *)
(* Multivariate/vectors.ml (vsum, VSUM_NORM_LE, VSUM_EQ, VSUM_ADD,           *)
(* VSUM_SUB, VSUM_COMBINE_R, VSUM_CLAUSES_NUMSEG, NORM_ARITH),               *)
(* Multivariate/topology.ml (sums, LIM_NORM_UBOUND), Multivariate/metric.ml  *)
(* (EVENTUALLY_SEQUENTIALLY, TRIVIAL_LIMIT_SEQUENTIALLY) and                 *)
(* Multivariate/misc.ml (FROM_INTER_NUMSEG, IN_REAL_INTERVAL,                *)
(* IS_REALINTERVAL_INTERVAL); no file of the repository.                     *)
(* Priority: real.                                                           *)
(* ========================================================================= *)

(* This file reads no file of the repository. A file that needs it beside    *)
(* files of the repository names those first: they read the proof of the     *)
(* Riemann hypothesis and with it Multivariate/make_complex.ml of HOL Light, *)
(* which must be read before the files that need parts of it.                *)

type_invention_error := false;;
needs "Library/floor.ml";;
type_invention_error := false;;
needs "Multivariate/transcendentals.ml";;
type_invention_error := false;;
needs "Multivariate/realanalysis.ml";;
type_invention_error := false;;
needs "Examples/mangoldt.ml";;
type_invention_error := false;;
needs "100/pnt.ml";;
type_invention_error := false;;
needs "Sieve/nt.ml";;
type_invention_error := false;;
needs "Sieve/dseries.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* Summation by parts twice. B(N) is written                                 *)
(* vsum(1..N) (\j. c j * Cx(&N - &j)). LW_SECOND_SUM_STEP:                   *)
(* B(N + 1) = B(N) + c(1) + ... + c(N). LW_SECOND_ABEL_ABSTRACT: for every   *)
(* sequence B with B(n + 2) = 2 B(n + 1) - B(n) + c(n + 1) and every p, the  *)
(* sum of c(n) p(n) over Y < n <= Y + d is the sum of                        *)
(* B(n) (p(n + 1) - 2 p(n) + p(n - 1)) over the same n plus                  *)
(* B(Y + d + 1) p(Y + d) - B(Y + d) p(Y + d + 1) - B(Y + 1) p(Y) +           *)
(* B(Y) p(Y + 1), by induction on d. LW_SECOND_ABEL is the case of the       *)
(* sums B(N), with d = M - Y. (Summation by parts once, with the partial     *)
(* sums of the c(n) in the place of B, is VSUM_ABEL_COMPLEX of               *)
(* Sieve/dseries.ml.)                                                        *)
(* ------------------------------------------------------------------------- *)

let LW_SECOND_SUM_STEP = prove
 (`!c:num->complex N.
        vsum(1..N+1) (\j. c j * Cx(&(N + 1) - &j)) =
        vsum(1..N) (\j. c j * Cx(&N - &j)) + vsum(1..N) c`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[GSYM ADD1; VSUM_CLAUSES_NUMSEG; ARITH_RULE `1 <= SUC N`] THEN
  REWRITE_TAC[REAL_SUB_REFL; COMPLEX_MUL_RZERO; COMPLEX_ADD_RID] THEN
  SIMP_TAC[GSYM VSUM_ADD; FINITE_NUMSEG] THEN MATCH_MP_TAC VSUM_EQ THEN
  REWRITE_TAC[GSYM REAL_OF_NUM_SUC; CX_SUB; CX_ADD] THEN
  REPEAT STRIP_TAC THEN CONV_TAC COMPLEX_RING);;

let LW_SECOND_ABEL_ABSTRACT = prove
 (`!c:num->complex p B Y.
        (!n. B(n + 2) = Cx(&2) * B(n + 1) - B n + c(n + 1))
        ==> !d. vsum(Y+1..Y+d) (\n. c n * p n) =
                vsum(Y+1..Y+d)
                    (\n. B n * (p(n + 1) - Cx(&2) * p n + p(n - 1))) +
                B((Y + d) + 1) * p(Y + d) - B(Y + d) * p((Y + d) + 1) -
                B(Y + 1) * p Y + B Y * p(Y + 1)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN INDUCT_TAC THENL
   [REWRITE_TAC[ADD_CLAUSES] THEN
    SIMP_TAC[VSUM_TRIV_NUMSEG; ARITH_RULE `(Y:num) < Y + 1`] THEN
    CONV_TAC COMPLEX_RING;
    ALL_TAC] THEN
  REWRITE_TAC[ADD_CLAUSES; VSUM_CLAUSES_NUMSEG;
              ARITH_RULE `Y + 1 <= SUC(Y + d)`] THEN
  ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[ADD1; ARITH_RULE `(((Y:num) + d) + 1) - 1 = Y + d`] THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `Y + d:num`) THEN
  REWRITE_TAC[ARITH_RULE `((Y:num) + d) + 2 = ((Y + d) + 1) + 1`] THEN
  CONV_TAC COMPLEX_RING);;

let LW_SECOND_ABEL = prove
 (`!c:num->complex p Y M.
        Y <= M
        ==> vsum(Y+1..M) (\n. c n * p n) =
            vsum(Y+1..M)
                (\n. vsum(1..n) (\j. c j * Cx(&n - &j)) *
                     (p(n + 1) - Cx(&2) * p n + p(n - 1))) +
            vsum(1..M+1) (\j. c j * Cx(&(M + 1) - &j)) * p M -
            vsum(1..M) (\j. c j * Cx(&M - &j)) * p(M + 1) -
            vsum(1..Y+1) (\j. c j * Cx(&(Y + 1) - &j)) * p Y +
            vsum(1..Y) (\j. c j * Cx(&Y - &j)) * p(Y + 1)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`c:num->complex`; `p:num->complex`;
                 `\n. vsum(1..n) (\j. (c:num->complex) j * Cx(&n - &j))`;
                 `Y:num`] LW_SECOND_ABEL_ABSTRACT) THEN
  REWRITE_TAC[] THEN ANTS_TAC THENL
   [X_GEN_TAC `n:num` THEN
    REWRITE_TAC[ARITH_RULE `(n:num) + 2 = (n + 1) + 1`] THEN
    REWRITE_TAC[LW_SECOND_SUM_STEP] THEN
    REWRITE_TAC[GSYM ADD1; VSUM_CLAUSES_NUMSEG; ARITH_RULE `1 <= SUC n`] THEN
    CONV_TAC COMPLEX_RING;
    DISCH_THEN(MP_TAC o SPEC `M - Y:num`) THEN
    ASM_SIMP_TAC[ARITH_RULE `Y <= M ==> Y + M - Y = M:num`]]);;

(* ------------------------------------------------------------------------- *)
(* Two facts on powers. LW_RPOW_NEG_LE: x^(-a) <= 1/x^k for a real number    *)
(* x >= 1, a natural number k and a real number a >= k (RPOW_MONO_LE).       *)
(* LW_CX_RPOW_NEG: for a natural number n >= 1 the real power n^(-x) is the  *)
(* complex number 1/n^x of the terms of a Dirichlet series (CX_RPOW).        *)
(* ------------------------------------------------------------------------- *)

let LW_RPOW_NEG_LE = prove
 (`!x a k. &1 <= x /\ &k <= a ==> x rpow (--a) <= inv(x pow k)`,
  REPEAT STRIP_TAC THEN TRANS_TAC REAL_LE_TRANS `x rpow (-- &k)` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC RPOW_MONO_LE THEN ASM_REWRITE_TAC[REAL_LE_NEG2];
    REWRITE_TAC[RPOW_NEG; RPOW_POW; REAL_LE_REFL]]);;

let LW_CX_RPOW_NEG = prove
 (`!n x. 1 <= n ==> Cx(&n rpow (--x)) = Cx(&1) / Cx(&n) cpow (Cx x)`,
  SIMP_TAC[CX_RPOW; REAL_OF_NUM_LT; LE_1; CX_NEG; CPOW_NEG; complex_div;
          COMPLEX_MUL_LID]);;

(* ------------------------------------------------------------------------- *)
(* The second difference of n^(-sigma). (In the lemmas of this file the      *)
(* real exponent sigma is the variable u: sigma is a constant of             *)
(* Library/multiplicative.ml of HOL Light.) For 1 <= u <= 2 and n >= 2 let   *)
(* D(n) = (n + 1)^(-u) - 2 n^(-u) + (n - 1)^(-u). On the interval            *)
(* [n - 1, n + 1] the function x^(-u) has the derivatives -u x^(-u - 1),     *)
(* u (u + 1) x^(-u - 2) and -u (u + 1) (u + 2) x^(-u - 3), and the third is  *)
(* at most 24 (n/2)^(-4) = 384 n^(-4) in absolute value there, as            *)
(* x >= n - 1 >= n/2 >= 1. Taylor's theorem (REAL_TAYLOR) at the point n     *)
(* gives the values at n + 1 and at n - 1 up to 384 n^(-4) / 6 each, and in  *)
(* their sum the first derivative cancels:                                   *)
(* |D(n) - u (u + 1) n^(-u - 2)| <= 128 n^(-4) (LW_SECOND_DIFFERENCE). As    *)
(* u (u + 1) n^(-u - 2) <= 6 n^(-3), |D(n)| <= 134 n^(-3)                    *)
(* (LW_SECOND_DIFFERENCE_BOUND).                                             *)
(* ------------------------------------------------------------------------- *)

let LW_SECOND_DIFFERENCE = prove
 (`!u n. &1 <= u /\ u <= &2 /\ 2 <= n
        ==> abs(&(n + 1) rpow (--u) - &2 * &n rpow (--u) +
                &(n - 1) rpow (--u) -
                u * (u + &1) * &n rpow (--(u + &2)))
            <= &128 * &n rpow (-- &4)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`\i x. if i = 0 then x rpow (--u)
           else if i = 1 then --u * x rpow (--(u + &1))
           else if i = 2 then u * (u + &1) * x rpow (--(u + &2))
           else --(u * (u + &1) * (u + &2)) * x rpow (--(u + &3))`;
    `2`; `real_interval[&n - &1,&n + &1]`; `&384 * &n rpow (-- &4)`]
   REAL_TAYLOR) THEN
  REWRITE_TAC[IS_REALINTERVAL_INTERVAL; IN_REAL_INTERVAL] THEN
  SUBGOAL_THEN `&2 <= &n` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[REAL_OF_NUM_LE]; ALL_TAC] THEN
  ANTS_TAC THENL
   [CONJ_TAC THENL
     [MAP_EVERY X_GEN_TAC [`i:num`; `x:real`] THEN STRIP_TAC THEN
      SUBGOAL_THEN `&0 < x` ASSUME_TAC THENL
       [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
      FIRST_X_ASSUM(REPEAT_TCL DISJ_CASES_THEN SUBST1_TAC o MATCH_MP
       (ARITH_RULE `i <= 2 ==> i = 0 \/ i = 1 \/ i = 2`)) THEN
      CONV_TAC NUM_REDUCE_CONV THEN REWRITE_TAC[] THEN
      REAL_DIFF_TAC THEN ASM_REWRITE_TAC[] THEN
      REWRITE_TAC[REAL_ARITH
       `--u - &1 = --(u + &1) /\ --(u + &1) - &1 = --(u + &2) /\
        --(u + &2) - &1 = --(u + &3)`] THEN
      CONV_TAC REAL_RING;
      X_GEN_TAC `x:real` THEN STRIP_TAC THEN CONV_TAC NUM_REDUCE_CONV THEN
      SUBGOAL_THEN `&1 <= x /\ &0 < &n / &2 /\ &n / &2 <= x`
      STRIP_ASSUME_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
      REWRITE_TAC[REAL_ABS_MUL; REAL_ABS_NEG; REAL_ABS_RPOW] THEN
      ASM_SIMP_TAC[REAL_ARITH
       `&1 <= x ==> abs x = x /\ abs(x + &1) = x + &1 /\
                    abs(x + &2) = x + &2`] THEN
      TRANS_TAC REAL_LE_TRANS `(&2 * &3 * &4) * inv((&n / &2) pow 4)` THEN
      CONJ_TAC THENL
       [MATCH_MP_TAC REAL_LE_MUL2 THEN REPEAT CONJ_TAC THENL
         [REPEAT(MATCH_MP_TAC REAL_LE_MUL THEN CONJ_TAC) THEN
          ASM_REAL_ARITH_TAC;
          REPEAT(MATCH_MP_TAC REAL_LE_MUL2 THEN REPEAT CONJ_TAC) THEN
          TRY ASM_REAL_ARITH_TAC THEN
          MATCH_MP_TAC REAL_LE_MUL THEN ASM_REAL_ARITH_TAC;
          MATCH_MP_TAC RPOW_POS_LE THEN ASM_REAL_ARITH_TAC;
          TRANS_TAC REAL_LE_TRANS `inv(x pow 4)` THEN CONJ_TAC THENL
           [MATCH_MP_TAC LW_RPOW_NEG_LE THEN ASM_REAL_ARITH_TAC;
            ASM_SMT_TAC[REAL_LE_INV2; REAL_POW_LT; REAL_POW_LE2;
                        REAL_LT_IMP_LE]]];
        REWRITE_TAC[RPOW_NEG; RPOW_POW; REAL_POW_DIV; REAL_INV_DIV] THEN
        REAL_ARITH_TAC]];
    ALL_TAC] THEN
  DISCH_THEN(fun th ->
    MP_TAC(SPECL [`&n`; `&n + &1`] th) THEN
    MP_TAC(SPECL [`&n`; `&n - &1`] th)) THEN
  ASM_SIMP_TAC[GSYM REAL_OF_NUM_ADD; GSYM REAL_OF_NUM_SUB;
               ARITH_RULE `2 <= n ==> 1 <= n`] THEN
  REPEAT(ANTS_TAC THENL [ASM_REAL_ARITH_TAC; DISCH_TAC]) THEN
  REPEAT(POP_ASSUM MP_TAC) THEN
  CONV_TAC(ONCE_DEPTH_CONV EXPAND_SUM_CONV) THEN
  CONV_TAC NUM_REDUCE_CONV THEN
  REWRITE_TAC[REAL_ARITH `(n + &1) - n = &1 /\ (n - &1) - n = -- &1`] THEN
  CONV_TAC REAL_RAT_REDUCE_CONV THEN REAL_ARITH_TAC);;

let LW_SECOND_DIFFERENCE_BOUND = prove
 (`!u n. &1 <= u /\ u <= &2 /\ 2 <= n
        ==> abs(&(n + 1) rpow (--u) - &2 * &n rpow (--u) +
                &(n - 1) rpow (--u))
            <= &134 * &n rpow (-- &3)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`u:real`; `n:num`] LW_SECOND_DIFFERENCE) THEN
  ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC(REAL_ARITH
   `abs t <= &6 * c /\ b <= c
    ==> abs(x + y - t) <= &128 * b ==> abs(x + y) <= &134 * c`) THEN
  SUBGOAL_THEN `&1 <= &n` ASSUME_TAC THENL
   [REWRITE_TAC[REAL_OF_NUM_LE] THEN ASM_ARITH_TAC; ALL_TAC] THEN
  CONJ_TAC THENL
   [REWRITE_TAC[REAL_ABS_MUL; REAL_ABS_RPOW; REAL_MUL_ASSOC] THEN
    MATCH_MP_TAC REAL_LE_MUL2 THEN
    ASM_SIMP_TAC[REAL_ARITH `&1 <= x ==> abs x = x`; RPOW_POS_LE;
                 REAL_ARITH `&1 <= x ==> &0 <= x`] THEN
    REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC REAL_LE_MUL THEN ASM_REAL_ARITH_TAC;
      SUBST1_TAC(REAL_ARITH `&6 = &2 * &3`) THEN
      MATCH_MP_TAC REAL_LE_MUL2 THEN ASM_REAL_ARITH_TAC;
      MATCH_MP_TAC RPOW_MONO_LE THEN ASM_REAL_ARITH_TAC];
    MATCH_MP_TAC RPOW_MONO_LE THEN ASM_REAL_ARITH_TAC]);;

(* ------------------------------------------------------------------------- *)
(* The sums of n^(-s) over Y < n <= M, for Re s > 1 and Y >= 1, are at most  *)
(* 2/|s - 1| + 4 |s| in absolute value. Such a sum is the difference of the  *)
(* tails of the series of zeta(s) after the terms n <= Y and after the       *)
(* terms n <= M. By NEARZETA_BOUND_SHARP of 100/pnt.ml the tail after the    *)
(* terms n <= k, multiplied by s - 1, differs from (k + 1)^(1 - s) by at     *)
(* most |s (s - 1)| (1/(k + 1) + 1/Re s) (k + 1)^(-Re s) <= 2 |s (s - 1)|,   *)
(* and |(k + 1)^(1 - s)| <= 1. (HOL Light has the bound for one tail also    *)
(* as GENZETA_TAIL_BOUND in Sieve/pnt_error.ml, a file that needs            *)
(* Sieve/sw.ml and that this file does not read.)                            *)
(* ------------------------------------------------------------------------- *)

let LW_POWER_SUM = prove
 (`!s Y M. &1 < Re s /\ 1 <= Y
          ==> norm(vsum(Y+1..M) (\n. Cx(&1) / Cx(&n) cpow s))
              <= &2 / norm(s - Cx(&1)) + &4 * norm s`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `&0 < norm(s - Cx(&1))` ASSUME_TAC THENL
   [ASM_SMT_TAC[COMPLEX_NORM_NZ; COMPLEX_SUB_0; RE_CX; REAL_LT_REFL];
    ALL_TAC] THEN
  ASM_CASES_TAC `Y <= M:num` THENL
   [ALL_TAC;
    ASM_SIMP_TAC[VSUM_TRIV_NUMSEG; ARITH_RULE `~(Y <= M) ==> M < Y + 1`;
                 NORM_0; REAL_LE_ADD; REAL_LE_DIV; REAL_LE_MUL; REAL_POS;
                 NORM_POS_LE]] THEN
  SUBGOAL_THEN
   `!k. norm((s - Cx(&1)) *
             (riemann_zeta s - inv(s - Cx(&1)) -
              vsum(1..k) (\n. Cx(&1) / Cx(&n) cpow s)) +
             Cx(&1) - Cx(&1) / Cx(&(k + 1)) cpow (s - Cx(&1)))
        <= &2 * norm(s * (s - Cx(&1))) /\
        norm(Cx(&1) / Cx(&(k + 1)) cpow (s - Cx(&1))) <= &1`
  (fun th -> MP_TAC(SPEC `M:num` th) THEN MP_TAC(SPEC `Y:num` th)) THENL
   [X_GEN_TAC `k:num` THEN CONJ_TAC THENL
     [MP_TAC(SPECL [`k + 1`; `s:complex`] NEARZETA_BOUND_SHARP) THEN
      REWRITE_TAC[ADD_SUB; ADD_EQ_0; ARITH_EQ] THEN
      ANTS_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
      MATCH_MP_TAC(REAL_ARITH `b <= c ==> a <= b ==> a <= c`) THEN
      GEN_REWRITE_TAC RAND_CONV [REAL_MUL_SYM] THEN
      MATCH_MP_TAC REAL_LE_LMUL THEN REWRITE_TAC[NORM_POS_LE] THEN
      SUBGOAL_THEN `&1 <= exp(Re s * log(&(k + 1)))` ASSUME_TAC THENL
       [MP_TAC(SPECL [`&(k + 1)`; `Re s`] RPOW_LE_1) THEN
        REWRITE_TAC[rpow; REAL_OF_NUM_LT; REAL_OF_NUM_LE;
                    ARITH_RULE `0 < k + 1 /\ 1 <= k + 1`] THEN
        ASM_REAL_ARITH_TAC;
        ALL_TAC] THEN
      ASM_SIMP_TAC[REAL_LE_LDIV_EQ; REAL_ARITH `&1 <= e ==> &0 < e`] THEN
      MATCH_MP_TAC(REAL_ARITH
       `a <= &1 /\ b <= &1 /\ &1 <= e ==> a + b <= &2 * e`) THEN
      ASM_SIMP_TAC[REAL_LE_LDIV_EQ; REAL_OF_NUM_LT; ARITH_RULE `0 < k + 1`;
                   REAL_ARITH `&1 < x ==> &0 < x`] THEN
      REWRITE_TAC[REAL_MUL_LID; REAL_OF_NUM_LE] THEN
      CONJ_TAC THENL [ARITH_TAC; ASM_REAL_ARITH_TAC];
      SIMP_TAC[NORM_DIV_CPOW_NUM; ARITH_RULE `1 <= k + 1`; COMPLEX_NORM_CX;
               REAL_ABS_NUM; REAL_MUL_LID; RE_SUB; RE_CX; RPOW_NEG] THEN
      MATCH_MP_TAC REAL_INV_LE_1 THEN MATCH_MP_TAC RPOW_LE_1 THEN
      REWRITE_TAC[REAL_OF_NUM_LE; ARITH_RULE `1 <= k + 1`] THEN
      ASM_REAL_ARITH_TAC];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`\n. Cx(&1) / Cx(&n) cpow s`; `1`; `Y:num`; `M:num`]
    VSUM_COMBINE_R) THEN
  ASM_REWRITE_TAC[ARITH_RULE `1 <= Y + 1`] THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN
  ONCE_REWRITE_TAC[REAL_ARITH `v <= c / a + b <=> v - b <= c / a`] THEN
  ASM_SIMP_TAC[REAL_LE_RDIV_EQ] THEN
  REWRITE_TAC[REAL_ARITH
   `(v - &4 * b) * a <= &2 <=> a * v <= &2 + &4 * b * a`] THEN
  REWRITE_TAC[GSYM COMPLEX_NORM_MUL] THEN
  REWRITE_TAC[COMPLEX_RING
   `w * (z - i - (p + v)) + c - g =
    (w * (z - i - p) + c - g) - w * (v:complex)`] THEN
  CONV_TAC NORM_ARITH);;

(* ------------------------------------------------------------------------- *)
(* The main term. LW_MAIN_SUM: for |t| >= 1, 1 < u <= 2 and Y >= 1 the sum   *)
(* of n^(2 - i t) D(n) over Y < n <= M is at most 212 |t| in absolute        *)
(* value. For n^(2 - i t) u (u + 1) n^(-u - 2) is u (u + 1) n^(-s) with      *)
(* s = u + i t, where u (u + 1) <= 6 and the sum of the n^(-s) is at most    *)
(* 2/|s - 1| + 4 |s| <= 10 + 4 |t| (LW_POWER_SUM), and the rest is at most   *)
(* the sum of n^2 128 n^(-4) over n > Y, which is at most 128                *)
(* (LW_SECOND_DIFFERENCE, SUM_RPOW_TAIL of Sieve/dseries.ml).                *)
(* LW_MAIN_TERM: for |e| <= 1 and e = 0 or |t| >= 1, the sum of              *)
(* (e n^(2 - i t) / ((1 - i t) (2 - i t))) D(n) over Y < n <= M is at most   *)
(* 106 in absolute value, as |1 - i t| >= |t| and |2 - i t| >= 2.            *)
(* ------------------------------------------------------------------------- *)

let LW_MAIN_SUM = prove
 (`!t u Y M.
        &1 <= abs t /\ &1 < u /\ u <= &2 /\ 1 <= Y
        ==> norm(vsum(Y+1..M)
                  (\n. Cx(&n) cpow (Cx(&2) - ii * Cx t) *
                       Cx(&(n + 1) rpow (--u) - &2 * &n rpow (--u) +
                          &(n - 1) rpow (--u))))
            <= &212 * abs t`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `vsum(Y+1..M)
      (\n. Cx(&n) cpow (Cx(&2) - ii * Cx t) *
           Cx(&(n + 1) rpow (--u) - &2 * &n rpow (--u) +
              &(n - 1) rpow (--u))) =
    vsum(Y+1..M)
      (\n. Cx(&n) cpow (Cx(&2) - ii * Cx t) *
           Cx(&(n + 1) rpow (--u) - &2 * &n rpow (--u) +
              &(n - 1) rpow (--u) -
              u * (u + &1) * &n rpow (--(u + &2)))) +
    Cx(u * (u + &1)) *
    vsum(Y+1..M) (\n. Cx(&1) / Cx(&n) cpow (Cx u + ii * Cx t))`
  SUBST1_TAC THENL
   [SIMP_TAC[GSYM VSUM_COMPLEX_LMUL; GSYM VSUM_ADD; FINITE_NUMSEG] THEN
    MATCH_MP_TAC VSUM_EQ THEN X_GEN_TAC `n:num` THEN
    REWRITE_TAC[IN_NUMSEG] THEN STRIP_TAC THEN REWRITE_TAC[] THEN
    SUBGOAL_THEN
     `Cx(&1) / Cx(&n) cpow (Cx u + ii * Cx t) =
      Cx(&n) cpow (Cx(&2) - ii * Cx t) * Cx(&n rpow (--(u + &2)))`
    SUBST1_TAC THENL
     [ASM_SIMP_TAC[CX_RPOW; REAL_OF_NUM_LT; GSYM CPOW_ADD;
                   ARITH_RULE `Y + 1 <= n ==> 0 < n`] THEN
      REWRITE_TAC[complex_div; COMPLEX_MUL_LID; GSYM CPOW_NEG] THEN
      AP_TERM_TAC THEN REWRITE_TAC[CX_NEG; CX_ADD] THEN
      CONV_TAC COMPLEX_RING;
      REWRITE_TAC[CX_SUB; CX_MUL; CX_ADD] THEN CONV_TAC COMPLEX_RING];
    ALL_TAC] THEN
  MATCH_MP_TAC(NORM_ARITH
   `norm a <= &128 /\ norm b <= &60 + &24 * x /\ &1 <= x
    ==> norm(a + b) <= &212 * x`) THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [TRANS_TAC REAL_LE_TRANS
     `sum(Y+1..M) (\n. &128 * &n rpow (--(&1 + &1)))` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC VSUM_NORM_LE THEN
      REWRITE_TAC[FINITE_NUMSEG; IN_NUMSEG] THEN
      X_GEN_TAC `n:num` THEN STRIP_TAC THEN
      SUBGOAL_THEN `2 <= n /\ 1 <= n /\ &0 < &n` STRIP_ASSUME_TAC THENL
       [REWRITE_TAC[REAL_OF_NUM_LT] THEN ASM_ARITH_TAC; ALL_TAC] THEN
      ASM_SIMP_TAC[COMPLEX_NORM_MUL; NORM_CPOW_NUM; COMPLEX_NORM_CX] THEN
      REWRITE_TAC[RE_SUB; RE_CX; RE_MUL_II; IM_CX; REAL_NEG_0;
                  REAL_SUB_RZERO] THEN
      TRANS_TAC REAL_LE_TRANS `&n rpow &2 * &128 * &n rpow (-- &4)` THEN
      CONJ_TAC THENL
       [MATCH_MP_TAC REAL_LE_LMUL THEN
        ASM_SIMP_TAC[RPOW_POS_LE; REAL_LT_IMP_LE; LW_SECOND_DIFFERENCE];
        REWRITE_TAC[REAL_ARITH `a * &128 * b = &128 * a * b`] THEN
        ASM_SIMP_TAC[GSYM RPOW_ADD] THEN
        CONV_TAC REAL_RAT_REDUCE_CONV THEN REWRITE_TAC[REAL_LE_REFL]];
      REWRITE_TAC[SUM_LMUL] THEN
      MP_TAC(SPECL [`Y:num`; `M:num`; `&1`] SUM_RPOW_TAIL) THEN
      ASM_REWRITE_TAC[REAL_LT_01; REAL_DIV_1] THEN
      MP_TAC(SPECL [`&Y`; `&1`; `0`] LW_RPOW_NEG_LE) THEN
      ASM_REWRITE_TAC[REAL_OF_NUM_LE; LE_0; real_pow; REAL_INV_1] THEN
      REAL_ARITH_TAC];
    REWRITE_TAC[COMPLEX_NORM_MUL; COMPLEX_NORM_CX] THEN
    SUBST1_TAC(REAL_ARITH
     `&60 + &24 * abs t = &6 * (&10 + &4 * abs t)`) THEN
    MATCH_MP_TAC REAL_LE_MUL2 THEN REWRITE_TAC[REAL_ABS_POS; NORM_POS_LE] THEN
    CONJ_TAC THENL
     [REWRITE_TAC[REAL_ABS_MUL] THEN
      SUBST1_TAC(REAL_ARITH `&6 = &2 * &3`) THEN
      MATCH_MP_TAC REAL_LE_MUL2 THEN ASM_REAL_ARITH_TAC;
      MP_TAC(SPECL [`Cx u + ii * Cx t`; `Y:num`; `M:num`]
        LW_POWER_SUM) THEN
      ASM_REWRITE_TAC[RE_ADD; RE_CX; RE_MUL_II; IM_CX; REAL_NEG_0;
                      REAL_ADD_RID] THEN
      MATCH_MP_TAC(REAL_ARITH
       `a <= &2 /\ b <= &2 + x
        ==> v <= a + &4 * b ==> v <= &10 + &4 * x`) THEN
      CONJ_TAC THENL
       [SUBGOAL_THEN `&1 <= norm((Cx u + ii * Cx t) - Cx(&1))` ASSUME_TAC THENL
         [MP_TAC(SPEC `(Cx u + ii * Cx t) - Cx(&1)` COMPLEX_NORM_GE_RE_IM) THEN
          REWRITE_TAC[IM_ADD; IM_SUB; IM_CX; IM_MUL_II; RE_CX] THEN
          ASM_REAL_ARITH_TAC;
          ASM_SIMP_TAC[REAL_LE_LDIV_EQ; REAL_ARITH `&1 <= x ==> &0 < x`] THEN
          ASM_REAL_ARITH_TAC];
        MATCH_MP_TAC(NORM_ARITH
         `norm a <= &2 /\ norm b = x ==> norm(a + b) <= &2 + x`) THEN
        REWRITE_TAC[COMPLEX_NORM_MUL; COMPLEX_NORM_II; COMPLEX_NORM_CX] THEN
        ASM_REAL_ARITH_TAC]]]);;

let LW_MAIN_TERM = prove
 (`!e t u Y M.
        abs e <= &1 /\ (e = &0 \/ &1 <= abs t) /\
        &1 < u /\ u <= &2 /\ 1 <= Y
        ==> norm(vsum(Y+1..M)
                  (\n. (Cx e * Cx(&n) cpow (Cx(&2) - ii * Cx t) /
                        ((Cx(&1) - ii * Cx t) * (Cx(&2) - ii * Cx t))) *
                       Cx(&(n + 1) rpow (--u) - &2 * &n rpow (--u) +
                          &(n - 1) rpow (--u))))
            <= &106`,
  REPEAT GEN_TAC THEN ASM_CASES_TAC `e = &0` THENL
   [ASM_REWRITE_TAC[COMPLEX_MUL_LZERO] THEN
    REWRITE_TAC[GSYM COMPLEX_VEC_0; VSUM_0; NORM_0] THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  REWRITE_TAC[SIMPLE_COMPLEX_ARITH
   `(e * q / d) * x = (e / d) * q * (x:complex)`] THEN
  SIMP_TAC[VSUM_COMPLEX_LMUL; FINITE_NUMSEG; COMPLEX_NORM_MUL;
           COMPLEX_NORM_DIV; COMPLEX_NORM_CX] THEN
  MP_TAC(SPECL [`t:real`; `u:real`; `Y:num`; `M:num`] LW_MAIN_SUM) THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(SPEC `Cx(&1) - ii * Cx t` COMPLEX_NORM_GE_RE_IM) THEN
  MP_TAC(SPEC `Cx(&2) - ii * Cx t` COMPLEX_NORM_GE_RE_IM) THEN
  REWRITE_TAC[RE_SUB; IM_SUB; RE_CX; IM_CX; RE_MUL_II; IM_MUL_II] THEN
  MAP_EVERY ABBREV_TAC
   [`n1 = norm(Cx(&1) - ii * Cx t)`; `n2 = norm(Cx(&2) - ii * Cx t)`] THEN
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `&2 * abs t <= n1 * n2` ASSUME_TAC THENL
   [GEN_REWRITE_TAC LAND_CONV [REAL_MUL_SYM] THEN
    MATCH_MP_TAC REAL_LE_MUL2 THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  REWRITE_TAC[REAL_ARITH `e / d * v = (e * v) / d`] THEN
  ASM_SIMP_TAC[REAL_LE_LDIV_EQ; REAL_ARITH
   `&2 * abs t <= d /\ &1 <= abs t ==> &0 < d`] THEN
  TRANS_TAC REAL_LE_TRANS `&1 * &212 * abs t` THEN CONJ_TAC THENL
   [MATCH_MP_TAC REAL_LE_MUL2 THEN ASM_REWRITE_TAC[REAL_ABS_POS; NORM_POS_LE];
    ASM_REAL_ARITH_TAC]);;

(* ------------------------------------------------------------------------- *)
(* The remainders. If |f(n)| <= E n^(3/2) for all n >= 1, then for           *)
(* 1 <= u <= 2 and Y >= 1 the sum of f(n) D(n) over Y < n <= M is at most    *)
(* 268 E / sqrt Y in absolute value: each term is at most 134 E n^(-3/2)     *)
(* (LW_SECOND_DIFFERENCE_BOUND), and the sum of the n^(-3/2) over n > Y is   *)
(* at most 2 / sqrt Y (SUM_RPOW_TAIL). E >= 0 by the hypothesis at n = 1.    *)
(* ------------------------------------------------------------------------- *)

let LW_ERROR_TERM = prove
 (`!f E u Y M.
        (!n. 1 <= n ==> norm(f n) <= E * &n rpow (&3 / &2)) /\
        &1 <= u /\ u <= &2 /\ 1 <= Y
        ==> norm(vsum(Y+1..M)
                  (\n. f n *
                       Cx(&(n + 1) rpow (--u) - &2 * &n rpow (--u) +
                          &(n - 1) rpow (--u))))
            <= &268 * E * &Y rpow (--(&1 / &2))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `&0 <= E` ASSUME_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o SPEC `1`) THEN
    REWRITE_TAC[LE_REFL; RPOW_ONE; REAL_MUL_RID] THEN
    MESON_TAC[NORM_POS_LE; REAL_LE_TRANS];
    ALL_TAC] THEN
  TRANS_TAC REAL_LE_TRANS
   `sum(Y+1..M) (\n. (&134 * E) * &n rpow (--(&1 / &2 + &1)))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC VSUM_NORM_LE THEN REWRITE_TAC[FINITE_NUMSEG; IN_NUMSEG] THEN
    X_GEN_TAC `n:num` THEN STRIP_TAC THEN
    SUBGOAL_THEN `2 <= n /\ 1 <= n /\ &0 < &n` STRIP_ASSUME_TAC THENL
     [REWRITE_TAC[REAL_OF_NUM_LT] THEN ASM_ARITH_TAC; ALL_TAC] THEN
    REWRITE_TAC[COMPLEX_NORM_MUL; COMPLEX_NORM_CX] THEN
    TRANS_TAC REAL_LE_TRANS
     `(E * &n rpow (&3 / &2)) * &134 * &n rpow (-- &3)` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC REAL_LE_MUL2 THEN
      ASM_SIMP_TAC[NORM_POS_LE; REAL_ABS_POS; LW_SECOND_DIFFERENCE_BOUND];
      REWRITE_TAC[REAL_ARITH `(e * a) * &134 * b = (&134 * e) * a * b`] THEN
      ASM_SIMP_TAC[GSYM RPOW_ADD] THEN
      CONV_TAC REAL_RAT_REDUCE_CONV THEN REWRITE_TAC[REAL_LE_REFL]];
    REWRITE_TAC[SUM_LMUL] THEN
    MP_TAC(SPECL [`Y:num`; `M:num`; `&1 / &2`] SUM_RPOW_TAIL) THEN
    ASM_REWRITE_TAC[REAL_FIELD `y / (&1 / &2) = &2 * y`] THEN
    ANTS_TAC THENL [REAL_ARITH_TAC; DISCH_TAC] THEN
    MATCH_MP_TAC(REAL_ARITH
     `x <= (&134 * E) * (&2 * y) ==> x <= &268 * E * y`) THEN
    MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REWRITE_TAC[] THEN
    ASM_REAL_ARITH_TAC]);;

(* ------------------------------------------------------------------------- *)
(* The terms at the ends and the first terms, for |c(n)| <= Lambda(n).       *)
(* LW_BOUNDARY: for 1 <= u <= 2 and N >= 1,                                  *)
(* B(N + 1) N^(-u) - B(N) (N + 1)^(-u) is at most 54 in absolute value. It   *)
(* is (c(1) + ... + c(N)) N^(-u) + B(N) (N^(-u) - (N + 1)^(-u))              *)
(* (LW_SECOND_SUM_STEP), where |c(1) + ... + c(N)| <= 18 N and               *)
(* |B(N)| <= 18 N^2 by Chebyshev's bound PSI_BOUND of Examples/mangoldt.ml,  *)
(* N^(-u) <= 1/N, and N^(-u) - (N + 1)^(-u) <= u N^(-u - 1) <= 2/N^2         *)
(* (CPOW_DIFF_BOUND of Sieve/dseries.ml). LW_HEAD: for u >= 1 and Y >= 1     *)
(* the sum of c(n) n^(-u) over n <= Y is at most the sum of Lambda(n)/n in   *)
(* absolute value, which is at most log Y + 21 (MERTENS_LEMMA of             *)
(* Examples/mangoldt.ml).                                                    *)
(* ------------------------------------------------------------------------- *)

let LW_BOUNDARY = prove
 (`!c u N.
        (!n. 1 <= n ==> norm(c n) <= mangoldt n) /\
        &1 <= u /\ u <= &2 /\ 1 <= N
        ==> norm(vsum(1..N+1) (\j. c j * Cx(&(N + 1) - &j)) *
                 Cx(&N rpow (--u)) -
                 vsum(1..N) (\j. c j * Cx(&N - &j)) *
                 Cx(&(N + 1) rpow (--u))) <= &54`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[LW_SECOND_SUM_STEP] THEN
  REWRITE_TAC[COMPLEX_RING
   `(b + s) * p - b * q = s * p + b * (p - q:complex)`] THEN
  MATCH_MP_TAC(NORM_ARITH
   `norm a <= &18 /\ norm b <= &36 ==> norm(a + b) <= &54`) THEN
  REWRITE_TAC[COMPLEX_NORM_MUL] THEN
  SUBGOAL_THEN `&0 < &N` ASSUME_TAC THENL
   [REWRITE_TAC[REAL_OF_NUM_LT] THEN ASM_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN
   `norm(vsum(1..N) c) <= &18 * &N /\
    norm(vsum(1..N) (\j. c j * Cx(&N - &j))) <= (&18 * &N) * &N`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [TRANS_TAC REAL_LE_TRANS `sum(1..N) (\j. mangoldt j)` THEN
      REWRITE_TAC[ETA_AX; REWRITE_RULE[ETA_AX] PSI_BOUND] THEN
      MATCH_MP_TAC VSUM_NORM_LE THEN
      ASM_SIMP_TAC[FINITE_NUMSEG; IN_NUMSEG];
      TRANS_TAC REAL_LE_TRANS `sum(1..N) (\j. mangoldt j * &N)` THEN
      CONJ_TAC THENL
       [MATCH_MP_TAC VSUM_NORM_LE THEN
        REWRITE_TAC[FINITE_NUMSEG; IN_NUMSEG; COMPLEX_NORM_MUL;
                    COMPLEX_NORM_CX] THEN
        X_GEN_TAC `j:num` THEN STRIP_TAC THEN MATCH_MP_TAC REAL_LE_MUL2 THEN
        ASM_SIMP_TAC[NORM_POS_LE; REAL_ABS_POS] THEN ASM_SMT_TAC[];
        REWRITE_TAC[SUM_RMUL] THEN MATCH_MP_TAC REAL_LE_RMUL THEN
        REWRITE_TAC[ETA_AX; REWRITE_RULE[ETA_AX] PSI_BOUND; REAL_POS]]];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [TRANS_TAC REAL_LE_TRANS `(&18 * &N) * inv(&N)` THEN CONJ_TAC THENL
     [MATCH_MP_TAC REAL_LE_MUL2 THEN
      REWRITE_TAC[COMPLEX_NORM_CX; REAL_ABS_RPOW; REAL_ABS_NUM] THEN
      ASM_SIMP_TAC[NORM_POS_LE; RPOW_POS_LE; REAL_POS] THEN
      MP_TAC(SPECL [`&N`; `u:real`; `1`] LW_RPOW_NEG_LE) THEN
      ASM_REWRITE_TAC[REAL_POW_1; REAL_OF_NUM_LE];
      ASM_SIMP_TAC[REAL_FIELD `&0 < n ==> (&18 * n) * inv n = &18`;
                   REAL_LE_REFL]];
    TRANS_TAC REAL_LE_TRANS `((&18 * &N) * &N) * &2 * inv(&N pow 2)` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC REAL_LE_MUL2 THEN ASM_REWRITE_TAC[NORM_POS_LE] THEN
      ASM_SIMP_TAC[LW_CX_RPOW_NEG; ARITH_RULE `1 <= N + 1`] THEN
      MP_TAC(SPECL [`N:num`; `Cx u`] CPOW_DIFF_BOUND) THEN
      ASM_REWRITE_TAC[RE_CX; COMPLEX_NORM_CX] THEN
      ANTS_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
      MATCH_MP_TAC(REAL_ARITH `b <= c ==> a <= b ==> a <= c`) THEN
      MATCH_MP_TAC REAL_LE_MUL2 THEN
      ASM_SIMP_TAC[REAL_ABS_POS; RPOW_POS_LE; REAL_LT_IMP_LE] THEN
      CONJ_TAC THENL
       [ASM_REAL_ARITH_TAC;
        MATCH_MP_TAC LW_RPOW_NEG_LE THEN ASM_REWRITE_TAC[REAL_OF_NUM_LE] THEN
        ASM_REAL_ARITH_TAC];
      ASM_SIMP_TAC[REAL_LE_REFL; REAL_FIELD
       `&0 < n ==> ((&18 * n) * n) * &2 * inv(n pow 2) = &36`]]]);;

let LW_HEAD = prove
 (`!c u Y. (!n. 1 <= n ==> norm(c n) <= mangoldt n) /\ &1 <= u /\ 1 <= Y
          ==> norm(vsum(1..Y) (\n. c n / Cx(&n) cpow (Cx u)))
              <= log(&Y) + &21`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPEC `Y:num` MERTENS_LEMMA) THEN
  ASM_SIMP_TAC[ARITH_RULE `1 <= Y ==> ~(Y = 0)`] THEN
  MATCH_MP_TAC(REAL_ARITH
   `x <= s ==> abs(s - l) <= &21 ==> x <= l + &21`) THEN
  MATCH_MP_TAC VSUM_NORM_LE THEN REWRITE_TAC[FINITE_NUMSEG; IN_NUMSEG] THEN
  X_GEN_TAC `n:num` THEN STRIP_TAC THEN
  ASM_SIMP_TAC[NORM_DIV_CPOW_NUM; RE_CX; real_div] THEN
  MATCH_MP_TAC REAL_LE_MUL2 THEN
  ASM_SIMP_TAC[NORM_POS_LE; RPOW_POS_LE; REAL_POS] THEN
  MP_TAC(SPECL [`&n`; `u:real`; `1`] LW_RPOW_NEG_LE) THEN
  ASM_REWRITE_TAC[REAL_POW_1; REAL_OF_NUM_LE]);;

(* ------------------------------------------------------------------------- *)
(* The sums over n <= M. Under the hypotheses of LW_DSERIES_LINE, for all    *)
(* natural numbers 1 <= Y <= M the sum of c(n) n^(-u) over n <= M is at      *)
(* most log Y + 235 + 268 E / sqrt Y in absolute value: the sum over         *)
(* n <= Y by LW_HEAD; the rest by LW_SECOND_ABEL with p(n) = n^(-u), where   *)
(* the terms at each end are at most 54 together (LW_BOUNDARY) and where,    *)
(* in the sum of B(n) D(n), B(n) minus the main term contributes at most     *)
(* 268 E / sqrt Y (LW_ERROR_TERM) and the main term at most 106              *)
(* (LW_MAIN_TERM).                                                           *)
(* ------------------------------------------------------------------------- *)

let LW_DSERIES_PARTIAL = prove
 (`!c e t E u Y M.
        (!n. 1 <= n ==> norm(c n) <= mangoldt n) /\
        abs e <= &1 /\ (e = &0 \/ &1 <= abs t) /\
        (!N. 1 <= N
             ==> norm(vsum(1..N) (\n. c n * Cx(&N - &n)) -
                      Cx e * Cx(&N) cpow (Cx(&2) - ii * Cx t) /
                      ((Cx(&1) - ii * Cx t) * (Cx(&2) - ii * Cx t)))
                 <= E * &N rpow (&3 / &2)) /\
        &1 < u /\ u <= &2 /\ 1 <= Y /\ Y <= M
        ==> norm(vsum(1..M) (\n. c n / Cx(&n) cpow (Cx u)))
            <= log(&Y) + &235 + &268 * E * &Y rpow (--(&1 / &2))`,
  REPEAT GEN_TAC THEN DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  SUBGOAL_THEN `1 <= M /\ &1 <= u` STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL [ASM_ARITH_TAC; ASM_REAL_ARITH_TAC]; ALL_TAC] THEN
  MP_TAC(ISPECL [`\n. (c:num->complex) n / Cx(&n) cpow (Cx u)`;
                 `1`; `Y:num`; `M:num`] VSUM_COMBINE_R) THEN
  ASM_REWRITE_TAC[ARITH_RULE `1 <= Y + 1`] THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN
  SUBGOAL_THEN
   `vsum(Y+1..M) (\n. c n / Cx(&n) cpow (Cx u)) =
    vsum(Y+1..M) (\n. c n * Cx(&n rpow (--u)))`
  SUBST1_TAC THENL
   [MATCH_MP_TAC VSUM_EQ THEN REWRITE_TAC[IN_NUMSEG] THEN
    REPEAT STRIP_TAC THEN
    ASM_SIMP_TAC[LW_CX_RPOW_NEG; ARITH_RULE `Y + 1 <= n ==> 1 <= n`] THEN
    REWRITE_TAC[complex_div; COMPLEX_MUL_LID];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`c:num->complex`; `\n. Cx(&n rpow (--u))`;
                 `Y:num`; `M:num`] LW_SECOND_ABEL) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[GSYM CX_MUL; GSYM CX_SUB; GSYM CX_ADD] THEN
  MP_TAC(SPECL [`c:num->complex`; `u:real`; `Y:num`] LW_HEAD) THEN
  MP_TAC(SPECL [`c:num->complex`; `u:real`; `Y:num`] LW_BOUNDARY) THEN
  MP_TAC(SPECL [`c:num->complex`; `u:real`; `M:num`] LW_BOUNDARY) THEN
  MP_TAC(SPECL [`e:real`; `t:real`; `u:real`; `Y:num`; `M:num`]
    LW_MAIN_TERM) THEN
  MP_TAC(ISPECL
   [`\n. vsum(1..n) (\j. (c:num->complex) j * Cx(&n - &j)) -
         Cx e * Cx(&n) cpow (Cx(&2) - ii * Cx t) /
         ((Cx(&1) - ii * Cx t) * (Cx(&2) - ii * Cx t))`;
    `E:real`; `u:real`; `Y:num`; `M:num`] LW_ERROR_TERM) THEN
  ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[COMPLEX_SUB_RDISTRIB] THEN
  SIMP_TAC[VSUM_SUB; FINITE_NUMSEG] THEN
  REWRITE_TAC[COMPLEX_RING
   `x + a - b - c + d = x + (a - b) - (c - d:complex)`] THEN
  CONV_TAC NORM_ARITH);;

(* ------------------------------------------------------------------------- *)
(* The bound for the series, with A = 503. The series converges to           *)
(* dseries c (Cx sigma) (DSERIES_SUMS_ABS of Sieve/dseries.ml, with          *)
(* Lambda(n) <= log n: MANGOLDT_LE_LOG of Sieve/nt.ml), so that the bound    *)
(* of LW_DSERIES_PARTIAL passes to its sum, for every Y >= 1                 *)
(* (LIM_NORM_UBOUND). Let k be the integer part of E^2 and Y = k + 2. Then   *)
(* E^2 <= Y <= (E + 2)^2, so that E / sqrt Y <= 1 and                        *)
(* log Y <= 2 log(E + 2), and the bound is at most                           *)
(* 2 log(E + 2) + 503 <= 503 (1 + log(E + 2)).                               *)
(* ------------------------------------------------------------------------- *)

let LW_DSERIES_LINE = prove
 (`?A. !c e t E sigma.
        (!n. 1 <= n ==> norm(c n) <= mangoldt n) /\
        abs e <= &1 /\ (e = &0 \/ &1 <= abs t) /\
        (!N. 1 <= N
             ==> norm(vsum(1..N) (\n. c n * Cx(&N - &n)) -
                      Cx e * Cx(&N) cpow (Cx(&2) - ii * Cx t) /
                      ((Cx(&1) - ii * Cx t) * (Cx(&2) - ii * Cx t)))
                 <= E * &N rpow (&3 / &2)) /\
        &1 < sigma /\ sigma <= &2
        ==> norm(dseries c (Cx sigma)) <= A * (&1 + log(E + &2))`,
  EXISTS_TAC `&503` THEN
  MAP_EVERY X_GEN_TAC
   [`c:num->complex`; `e:real`; `t:real`; `E:real`; `u:real`] THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  SUBGOAL_THEN `&0 <= E` ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o SPEC `1`) THEN
    REWRITE_TAC[LE_REFL; RPOW_ONE; REAL_MUL_RID] THEN
    MESON_TAC[NORM_POS_LE; REAL_LE_TRANS];
    ALL_TAC] THEN
  MP_TAC(SPEC `E pow 2` FLOOR_POS) THEN REWRITE_TAC[REAL_LE_POW_2] THEN
  DISCH_THEN(X_CHOOSE_TAC `k:num`) THEN
  MP_TAC(SPEC `E pow 2` FLOOR) THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  ABBREV_TAC `Y = k + 2` THEN
  SUBGOAL_THEN `1 <= Y /\ E pow 2 <= &Y /\ &Y <= (E + &2) pow 2`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[REAL_ARITH `(E + &2) pow 2 = E pow 2 + &4 * E + &4`];
    ALL_TAC] THEN
  MATCH_MP_TAC(ISPEC `sequentially` LIM_NORM_UBOUND) THEN
  EXISTS_TAC
   `\M. vsum(1..M) (\n. (c:num->complex) n / Cx(&n) cpow (Cx u))` THEN
  REWRITE_TAC[TRIVIAL_LIMIT_SEQUENTIALLY] THEN CONJ_TAC THENL
   [MP_TAC(ISPECL [`c:num->complex`; `&1`; `1`; `Cx u`] DSERIES_SUMS_ABS) THEN
    ASM_REWRITE_TAC[RE_CX; REAL_MUL_LID; REAL_POW_1; sums;
                    FROM_INTER_NUMSEG] THEN
    DISCH_THEN MATCH_MP_TAC THEN X_GEN_TAC `n:num` THEN DISCH_TAC THEN
    TRANS_TAC REAL_LE_TRANS `mangoldt n` THEN ASM_SIMP_TAC[] THEN
    MP_TAC(SPEC `n:num` MANGOLDT_LE_LOG) THEN
    ASM_SIMP_TAC[ARITH_RULE `1 <= n ==> ~(n = 0)`] THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  REWRITE_TAC[EVENTUALLY_SEQUENTIALLY] THEN EXISTS_TAC `Y:num` THEN
  X_GEN_TAC `M:num` THEN DISCH_TAC THEN
  MP_TAC(SPECL [`c:num->complex`; `e:real`; `t:real`; `E:real`; `u:real`;
                `Y:num`; `M:num`] LW_DSERIES_PARTIAL) THEN
  ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC(REAL_ARITH
   `l <= &2 * L /\ x <= &1 /\ &0 <= L
    ==> v <= l + &235 + &268 * x ==> v <= &503 * (&1 + L)`) THEN
  REPEAT CONJ_TAC THENL
   [TRANS_TAC REAL_LE_TRANS `log((E + &2) pow 2)` THEN CONJ_TAC THENL
     [MATCH_MP_TAC LOG_MONO_LE_IMP THEN
      ASM_REWRITE_TAC[REAL_OF_NUM_LT] THEN ASM_ARITH_TAC;
      MATCH_MP_TAC REAL_EQ_IMP_LE THEN MATCH_MP_TAC LOG_POW THEN
      ASM_REAL_ARITH_TAC];
    REWRITE_TAC[RPOW_NEG] THEN SIMP_TAC[RPOW_SQRT; REAL_POS] THEN
    REWRITE_TAC[GSYM real_div] THEN
    SUBGOAL_THEN `&0 < sqrt(&Y)` ASSUME_TAC THENL
     [MATCH_MP_TAC SQRT_POS_LT THEN REWRITE_TAC[REAL_OF_NUM_LT] THEN
      ASM_ARITH_TAC;
      ALL_TAC] THEN
    ASM_SIMP_TAC[REAL_LE_LDIV_EQ; REAL_MUL_LID] THEN
    MATCH_MP_TAC REAL_LE_RSQRT THEN ASM_REWRITE_TAC[];
    MATCH_MP_TAC LOG_POS THEN ASM_REAL_ARITH_TAC]);;

prioritize_real();;
prioritize_num();;
