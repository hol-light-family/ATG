(* ========================================================================= *)
(* The series of M. Riesz and of G. H. Hardy and J. E. Littlewood as sums    *)
(* with the Moebius function: two identities, from HOL Light's library and   *)
(* Extras/kfree_numbers.ml alone.                                            *)
(*                                                                           *)
(*   RIESZ_SERIES_MOBIUS                                                     *)
(*     |- !x. real_summable (from 1)                                         *)
(*              (\n. mobius n / &n pow 2 * exp(--(x / &n pow 2))) /\         *)
(*            ((\k. --(&1) pow (k + 1) * x pow k /                           *)
(*                  (&(FACT(k - 1)) * Re(riemann_zeta(Cx(&(2 * k))))))       *)
(*             real_sums                                                     *)
(*             x * real_infsum (from 1)                                      *)
(*                   (\n. mobius n / &n pow 2 * exp(--(x / &n pow 2))))      *)
(*            (from 1)                                                       *)
(*   HARDY_LITTLEWOOD_SERIES_MOBIUS                                          *)
(*     |- !x. real_summable (from 1)                                         *)
(*              (\n. mobius n / &n * (exp(--(x / &n pow 2)) - &1)) /\        *)
(*            ((\k. (--x) pow k /                                            *)
(*                  (&(FACT k) * Re(riemann_zeta(Cx(&(2 * k + 1))))))        *)
(*             real_sums                                                     *)
(*             real_infsum (from 1)                                          *)
(*               (\n. mobius n / &n * (exp(--(x / &n pow 2)) - &1)))         *)
(*            (from 1)                                                       *)
(*                                                                           *)
(* In the usual notation, with mu for the Moebius function and zeta for the  *)
(* zeta function of Riemann: for every real number x the two series over n   *)
(* on the right converge, the two power series on the left converge, and     *)
(*   x / (0! zeta(2)) - x^2 / (1! zeta(4)) + x^3 / (2! zeta(6)) - ...        *)
(*       = x (the sum of the (mu(n) / n^2) exp(-x / n^2) over n >= 1),       *)
(*   -x / (1! zeta(3)) + x^2 / (2! zeta(5)) - x^3 / (3! zeta(7)) + ...       *)
(*       = the sum of the (mu(n) / n) (exp(-x / n^2) - 1) over n >= 1.       *)
(* The power series are those of the criteria for the Riemann hypothesis of  *)
(* M. Riesz ("Sur l'hypothese de Riemann", Acta Mathematica 40 (1916)) and   *)
(* of G. H. Hardy and J. E. Littlewood ("Contributions to the theory of      *)
(* the Riemann zeta-function and the theory of the distribution of           *)
(* primes", Acta Mathematica 41 (1918)); see E. C. Titchmarsh, The theory    *)
(* of the Riemann zeta-function, section 14.32. The hypothesis is            *)
(* equivalent to the bound O(x^(1/4 + e)) for the first series, and to the   *)
(* bound O(x^(-1/4 + e)) for the second, as x tends to infinity, for every   *)
(* e > 0. The terms of the power series are large for large x, and the two   *)
(* identities are the first step of both criteria: they turn the power       *)
(* series into sums over n that can be estimated.                            *)
(*                                                                           *)
(* The identities use no hypothesis: they hold for every real x, without     *)
(* the Riemann hypothesis or anything that follows from it. This file        *)
(* stands on HOL Light's library and on Extras/kfree_numbers.ml alone, and   *)
(* on no other proof of this repository; that file is on the library         *)
(* alone. Two lemmas are taken from it: KFREE_MOBIUS_SERIES_BLOCK (the sum   *)
(* of the mu(n) / n^k over n <= N is as near to 1 / zeta(k) as the sums of   *)
(* these terms over N < n <= M are small) and KFREE_POWER_TAIL (the sum of   *)
(* the 1 / n^(k+1) over N < n <= M is at most 1 / N^k).                      *)
(* Extras/riesz_criterion.ml takes from the identities the two bounds        *)
(* (RIESZ_SERIES_BOUND, HARDY_LITTLEWOOD_SERIES_BOUND), with the bound for   *)
(* the Mertens function that follows from the Riemann hypothesis: that is    *)
(* the direction of the two criteria from the hypothesis to the bounds.      *)
(* The converse direction is not proved in this repository. In the           *)
(* statements:                                                               *)
(*                                                                           *)
(* - x is a real number, n and k are natural numbers, & embeds the natural   *)
(*   numbers in the real numbers and FACT is the factorial. The series       *)
(*   start at 1: from 1 is the set of the natural numbers n >= 1.            *)
(* - mobius is the Moebius function of Library/multiplicative.ml of HOL      *)
(*   Light, with real values: mobius n is (-1)^r if n is the product of r    *)
(*   distinct primes, and 0 if n is not squarefree.                          *)
(* - riemann_zeta is the zeta function of Multivariate/zeta.ml of HOL        *)
(*   Light, a function on the complex plane; Cx embeds the real numbers in   *)
(*   the complex numbers and Re is the real part. For a natural number       *)
(*   j >= 2 the number Re(riemann_zeta(Cx(&j))) is zeta(j), the sum of the   *)
(*   n^-j over n >= 1 (REAL_SUMS_RIEMANN_ZETA_NUM there), which is at least  *)
(*   1 (RIEMANN_ZETA_NUM_GE_1): no denominator is 0.                         *)
(* - (f real_sums l) (from 1) says that the series f(1) + f(2) + ...         *)
(*   converges and that its sum is l; real_summable (from 1) f says that it  *)
(*   converges, and real_infsum (from 1) f is then its sum. So each theorem  *)
(*   has the convergence of the series over n, the convergence of the        *)
(*   power series, and the value of its sum.                                 *)
(* - In the second identity the terms of the sum over n have                 *)
(*   exp(-x / n^2) - 1, and they are of the order of 1 / n^3. The series     *)
(*   of the mu(n) / n converges too, to 0 (MOBIUS_SERIES_AT_1_REAL of        *)
(*   Extras/mobius_series.ml, from the bound for the Mertens function),      *)
(*   and with that theorem the "- 1" can be dropped:                         *)
(*   Extras/riesz_criterion.ml does so. This file does not use it.           *)
(*                                                                           *)
(* The route is the classical one: each power series is written as a         *)
(* double series, with 1 / zeta(j) as the sum of the mu(n) / n^j, and the    *)
(* order of the two summations is changed. No contour integral and no        *)
(* bound for 1 / zeta is needed.                                             *)
(* (a) The exponential series (RZ_EXP_SERIES): for real w the sum over       *)
(*     k >= 1 of the w^(k-1) / (k-1)! is exp w, and that of the w^k / k! is  *)
(*     exp w - 1 (CEXP_CONVERGES of Multivariate/transcendentals.ml).        *)
(* (b) The series of the Moebius function at the integers                    *)
(*     (RZ_MOBIUS_SERIES_TAIL): for j >= 2 the series of the mu(n) / n^j     *)
(*     has the sum 1 / zeta(j) (KFREE_MOBIUS_SERIES of                       *)
(*     Extras/kfree_numbers.ml, which is DIRICHLET_SERIES_MOBIUS of          *)
(*     Multivariate/zeta.ml in real numbers), and its partial sum to N       *)
(*     differs from 1 / zeta(j) by at most 1 / N, for all j >= 2 and         *)
(*     N >= 1: the terms after N are at most 1 / n^2 in absolute value, and  *)
(*     the sums of these are at most 1 / N (KFREE_MOBIUS_SERIES_BLOCK,       *)
(*     KFREE_POWER_TAIL).                                                    *)
(* (c) The change of the order of summation (RZ_SERIES_SWAP). Let the        *)
(*     series of the abs(c(k)) converge, let u(k) be the sum over n of the   *)
(*     v(k,n), with partial sums to N that differ from u(k) by at most       *)
(*     1 / N for all k and N, and let w(n) be the sum over k of the          *)
(*     c(k) v(k,n). Then the series of the c(k) u(k) and the series of the   *)
(*     w(n) converge, and they have the same sum. For, the partial sum to    *)
(*     N of the w(n) is the sum over k of c(k) times the partial sum to N    *)
(*     of the v(k,n), which differs from the sum of the c(k) u(k) by at      *)
(*     most (the sum of the abs(c(k))) / N.                                  *)
(* (d) With (b), for exponents a(k) >= 2 (RZ_ZETA_SERIES_SWAP): the sum      *)
(*     over k of the c(k) / zeta(a(k)) is the sum over n of the sums over k  *)
(*     of the c(k) mu(n) / n^a(k).                                           *)
(* (e) The two identities. For the first, c(k) = (-x)^(k-1) / (k-1)! and     *)
(*     a(k) = 2 k: by (a) the sum over k of the c(k) mu(n) / n^(2 k) is      *)
(*     (mu(n) / n^2) exp(-x / n^2), so that the sum over k of the            *)
(*     c(k) / zeta(2 k) is the sum over n of these; and                      *)
(*     x c(k) = (-1)^(k+1) x^k / (k-1)!. For the second, c(k) = (-x)^k / k!  *)
(*     and a(k) = 2 k + 1: the sum over k of the c(k) mu(n) / n^(2 k + 1) is *)
(*     (mu(n) / n) (exp(-x / n^2) - 1). In both cases the series of the      *)
(*     abs(c(k)) converges by (a) at w = abs x.                              *)
(*                                                                           *)
(* Lemmas:                                                                   *)
(*   RZ_EXP_SERIES            the exponential series from k = 1, in the two  *)
(*                            forms of (a)                                   *)
(*   RZ_MOBIUS_SERIES_TAIL    the partial sum to N of the series of the      *)
(*                            mu(n) / n^j is within 1 / N of 1 / zeta(j),    *)
(*                            for j >= 2                                     *)
(*   RZ_SERIES_SWAP           the change of the order of two summations      *)
(*   RZ_ZETA_SERIES_SWAP      the sum over k of the c(k) / zeta(a(k)) as a   *)
(*                            sum over n                                     *)
(*                                                                           *)
(* Needs Extras/kfree_numbers.ml (KFREE_MOBIUS_SERIES_BLOCK,                 *)
(* KFREE_POWER_TAIL) of this repository and, of HOL Light:                   *)
(* Multivariate/zeta.ml (riemann_zeta), Multivariate/realanalysis.ml (the    *)
(* series and the limits of real numbers: REAL_SUMS_COMPLEX, REAL_SUMS_EQ,   *)
(* REAL_SUMS_REINDEX, REAL_SUMS_OFFSET, REAL_SERIES_FROM, REAL_SERIES_ADD,   *)
(* REAL_SERIES_LMUL, REAL_SERIES_RMUL, REAL_SERIES_FINITE_SUM,               *)
(* REAL_SERIES_COMPARISON_BOUND, REAL_SERIES_UNIQUE, REAL_INFSUM_UNIQUE,     *)
(* REALLIM_NULL, REALLIM_NULL_COMPARISON, REALLIM_NULL_LMUL,                 *)
(* REALLIM_1_OVER_N), Multivariate/transcendentals.ml (exp, CEXP_CONVERGES,  *)
(* CX_EXP) and Library/multiplicative.ml (mobius, REAL_ABS_MOBIUS); and of   *)
(* the files that these read, Multivariate/complex_algebra.ml (Cx, Re,       *)
(* CX_DIV, CX_POW), Multivariate/metric.ml (real_sums, real_summable,        *)
(* real_infsum, EVENTUALLY_SEQUENTIALLY) and Multivariate/misc.ml (from,     *)
(* IN_FROM). Priority: real.                                                 *)
(* ========================================================================= *)

(* This file reads Extras/kfree_numbers.ml and no other file of the          *)
(* repository. A file that needs it beside other files of the repository     *)
(* names those first: they read the proof of the Riemann hypothesis and with *)
(* it Multivariate/make_complex.ml of HOL Light, which must be read before   *)
(* the files that need parts of it.                                          *)

type_invention_error := false;;
needs "Library/multiplicative.ml";;
type_invention_error := false;;
needs "Multivariate/transcendentals.ml";;
type_invention_error := false;;
needs "Multivariate/realanalysis.ml";;
type_invention_error := false;;
needs "Multivariate/zeta.ml";;
type_invention_error := false;;
needs "Extras/kfree_numbers.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* The exponential series in real numbers, in the two forms in which it is   *)
(* used: the sum over k >= 1 of the w^(k-1) / (k-1)! is exp w, and that of   *)
(* the w^k / k! is exp w - 1.                                                *)
(* ------------------------------------------------------------------------- *)

let RZ_EXP_SERIES = prove
 (`!w. ((\k. w pow (k - 1) / &(FACT(k - 1))) real_sums exp w) (from 1) /\
       ((\k. w pow k / &(FACT k)) real_sums exp w - &1) (from 1)`,
  GEN_TAC THEN
  SUBGOAL_THEN `((\k. w pow k / &(FACT k)) real_sums exp w) (from 0)`
  ASSUME_TAC THENL
   [REWRITE_TAC[REAL_SUMS_COMPLEX; o_DEF; CX_DIV; CX_POW; CX_EXP;
                CEXP_CONVERGES];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [MP_TAC(ISPECL [`1`; `\k. w pow (k - 1) / &(FACT(k - 1))`; `exp w`; `0`]
      REAL_SUMS_REINDEX) THEN
    ASM_REWRITE_TAC[ADD_SUB; ADD_CLAUSES];
    MP_TAC(ISPECL [`\k. w pow k / &(FACT k)`; `exp w`; `0`; `1`]
      REAL_SUMS_OFFSET) THEN
    ASM_REWRITE_TAC[ARITH; SUM_SING_NUMSEG; real_pow; FACT; REAL_DIV_1]]);;

(* ------------------------------------------------------------------------- *)
(* The partial sum to N of the series of the mu(n) / n^j differs from        *)
(* 1 / zeta(j) by at most 1 / N, for every j >= 2. By                        *)
(* KFREE_MOBIUS_SERIES_BLOCK it is enough that the sum of the mu(n) / n^j    *)
(* over N < n <= M is at most 1 / N in absolute value, for every M; and it   *)
(* is at most the sum of the 1 / n^2 over these n, which is at most 1 / N    *)
(* (KFREE_POWER_TAIL).                                                       *)
(* ------------------------------------------------------------------------- *)

let RZ_MOBIUS_SERIES_TAIL = prove
 (`!j N. 2 <= j /\ 1 <= N
         ==> abs(inv(Re(riemann_zeta(Cx(&j)))) -
                 sum(1..N) (\n. mobius n / &n pow j)) <= inv(&N)`,
  REPEAT STRIP_TAC THEN ONCE_REWRITE_TAC[REAL_ABS_SUB] THEN
  MATCH_MP_TAC KFREE_MOBIUS_SERIES_BLOCK THEN ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `M:num` THEN DISCH_TAC THEN MATCH_MP_TAC REAL_LE_TRANS THEN
  EXISTS_TAC `sum(N+1..M) (\n. inv(&n pow 2))` THEN CONJ_TAC THENL
   [MATCH_MP_TAC SUM_ABS_LE THEN
    REWRITE_TAC[FINITE_NUMSEG; IN_NUMSEG] THEN X_GEN_TAC `n:num` THEN
    STRIP_TAC THEN
    SUBGOAL_THEN `&1 <= &n` ASSUME_TAC THENL
     [REWRITE_TAC[REAL_OF_NUM_LE] THEN ASM_ARITH_TAC; ALL_TAC] THEN
    REWRITE_TAC[real_div; REAL_ABS_MUL; REAL_ABS_INV; REAL_ABS_POW;
                REAL_ABS_NUM] THEN
    GEN_REWRITE_TAC RAND_CONV [GSYM REAL_MUL_LID] THEN
    MATCH_MP_TAC REAL_LE_MUL2 THEN
    REWRITE_TAC[REAL_ABS_POS; REAL_ABS_MOBIUS; REAL_LE_INV_EQ] THEN
    SIMP_TAC[REAL_POW_LE; REAL_POS] THEN MATCH_MP_TAC REAL_LE_INV2 THEN
    ASM_SIMP_TAC[REAL_POW_MONO] THEN MATCH_MP_TAC REAL_POW_LT THEN
    ASM_REAL_ARITH_TAC;
    MP_TAC(SPECL [`1`; `N:num`; `M:num`] KFREE_POWER_TAIL) THEN
    ASM_REWRITE_TAC[ARITH; REAL_POW_1]]);;

(* ------------------------------------------------------------------------- *)
(* The change of the order of two summations, for iterated series. Let the   *)
(* series of the abs(c(k)) converge, let V(k,N) = v(k,1) + ... + v(k,N)      *)
(* differ from u(k) by at most 1 / N, for all k and N, and let the series    *)
(* of the c(k) v(k,n) over k have the sum w(n), for every n. Then the        *)
(* series of the w(n) converges, and its sum is the sum of the series of     *)
(* the c(k) u(k), which converges too. For, let S be the sum of the          *)
(* abs(c(k)) and W(N) = w(1) + ... + w(N). The series of the c(k) V(k,N)     *)
(* has the sum W(N) (a finite sum of series), and the series of the          *)
(* c(k) (u(k) - V(k,N)) has a sum D with abs D <= S / N (comparison). So     *)
(* the series of the c(k) u(k) has the sum W(N) + D, for every N >= 1: it    *)
(* has a sum L, and abs(W(N) - L) <= S / N.                                  *)
(* (FAMILY_SUM_SWAP of Multivariate/family_sums.ml changes the order of      *)
(* summation for a family that is summable over a product of two index       *)
(* sets, which is absolute summability of the double family. Here the        *)
(* inner sums come as series with one bound for all their tails, and no      *)
(* double family is formed.)                                                 *)
(* ------------------------------------------------------------------------- *)

let RZ_SERIES_SWAP = prove
 (`!c u v w.
        real_summable (from 1) (\k. abs(c k)) /\
        (!k N. 1 <= k /\ 1 <= N
               ==> abs(u k - sum(1..N) (\n. v k n)) <= inv(&N)) /\
        (!n. 1 <= n ==> ((\k. c k * v k n) real_sums w n) (from 1))
        ==> real_summable (from 1) w /\
            ((\k. c k * u k) real_sums real_infsum (from 1) w) (from 1)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[real_summable] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (X_CHOOSE_TAC `S:real`) STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN
   `!N. ((\k. c k * sum(1..N) (\n. v k n)) real_sums sum(1..N) w) (from 1)`
  (LABEL_TAC "a") THENL
   [GEN_TAC THEN REWRITE_TAC[GSYM SUM_LMUL] THEN
    MATCH_MP_TAC REAL_SERIES_FINITE_SUM THEN
    ASM_SIMP_TAC[FINITE_NUMSEG; IN_NUMSEG];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!N. 1 <= N
        ==> ?D. ((\k. c k * u k) real_sums sum(1..N) w + D) (from 1) /\
                abs D <= S * inv(&N)`
  ASSUME_TAC THENL
   [X_GEN_TAC `N:num` THEN DISCH_TAC THEN
    MP_TAC(ISPECL
     [`\k:num. c k * (u k - sum(1..N) (\n. v k n))`;
      `\k:num. abs(c k) * inv(&N)`; `from 1`; `S * inv(&N)`]
     REAL_SERIES_COMPARISON_BOUND) THEN
    ASM_SIMP_TAC[REAL_SERIES_RMUL; IN_FROM; REAL_ABS_MUL; REAL_LE_LMUL;
                 REAL_ABS_POS] THEN
    MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `D:real` THEN
    MATCH_MP_TAC MONO_AND THEN REWRITE_TAC[] THEN
    USE_THEN "a" (MP_TAC o SPEC `N:num`) THEN REWRITE_TAC[IMP_IMP] THEN
    DISCH_THEN(MP_TAC o MATCH_MP REAL_SERIES_ADD) THEN
    MATCH_MP_TAC(REWRITE_RULE[IMP_CONJ] REAL_SUMS_EQ) THEN
    REWRITE_TAC[] THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `?L. ((\k. c k * u k) real_sums L) (from 1)`
  (X_CHOOSE_TAC `L:real`) THENL [ASM_MESON_TAC[LE_REFL]; ALL_TAC] THEN
  SUBGOAL_THEN `(w real_sums L) (from 1)` ASSUME_TAC THENL
   [REWRITE_TAC[REAL_SERIES_FROM] THEN ONCE_REWRITE_TAC[REALLIM_NULL] THEN
    MATCH_MP_TAC REALLIM_NULL_COMPARISON THEN
    EXISTS_TAC `\N. S * inv(&N)` THEN
    SIMP_TAC[REALLIM_NULL_LMUL; REALLIM_1_OVER_N] THEN
    REWRITE_TAC[EVENTUALLY_SEQUENTIALLY] THEN EXISTS_TAC `1` THEN
    X_GEN_TAC `N:num` THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `N:num`) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `D:real` STRIP_ASSUME_TAC) THEN
    SUBGOAL_THEN `sum(1..N) w + D = L` MP_TAC THENL
     [ASM_MESON_TAC[REAL_SERIES_UNIQUE]; ASM_REAL_ARITH_TAC];
    ASM_MESON_TAC[REAL_INFSUM_UNIQUE]]);;

(* ------------------------------------------------------------------------- *)
(* Hence, for exponents a(k) >= 2 and a sequence c such that the series of   *)
(* the abs(c(k)) converges: the sum over k of the c(k) / zeta(a(k)) is the   *)
(* sum over n of the sums over k of the c(k) mu(n) / n^a(k).                 *)
(* ------------------------------------------------------------------------- *)

let RZ_ZETA_SERIES_SWAP = prove
 (`!c a w.
        real_summable (from 1) (\k. abs(c k)) /\
        (!k. 1 <= k ==> 2 <= a k) /\
        (!n. 1 <= n
             ==> ((\k. c k * mobius n / &n pow (a k)) real_sums w n) (from 1))
        ==> real_summable (from 1) w /\
            ((\k. c k / Re(riemann_zeta(Cx(&(a k))))) real_sums
             real_infsum (from 1) w) (from 1)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`c:num->real`; `\k. inv(Re(riemann_zeta(Cx(&((a:num->num) k)))))`;
    `\k n. mobius n / &n pow ((a:num->num) k)`; `w:num->real`]
   RZ_SERIES_SWAP) THEN
  ASM_SIMP_TAC[RZ_MOBIUS_SERIES_TAIL] THEN REWRITE_TAC[real_div] THEN
  SIMP_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The series of Riesz. With c(k) = (-x)^(k-1) / (k-1)! and a(k) = 2 k the   *)
(* sum over k of the c(k) mu(n) / n^(2 k) is (mu(n) / n^2) exp(-x / n^2),    *)
(* and x c(k) = (-1)^(k+1) x^k / (k-1)!.                                     *)
(* ------------------------------------------------------------------------- *)

let RIESZ_SERIES_MOBIUS = prove
 (`!x. real_summable (from 1)
         (\n. mobius n / &n pow 2 * exp(--(x / &n pow 2))) /\
       ((\k. --(&1) pow (k + 1) * x pow k /
             (&(FACT(k - 1)) * Re(riemann_zeta(Cx(&(2 * k))))))
        real_sums
        x * real_infsum (from 1)
              (\n. mobius n / &n pow 2 * exp(--(x / &n pow 2)))) (from 1)`,
  GEN_TAC THEN
  MP_TAC(ISPECL
   [`\k. (--x) pow (k - 1) / &(FACT(k - 1))`; `\k. 2 * k`;
    `\n. mobius n / &n pow 2 * exp(--(x / &n pow 2))`]
   RZ_ZETA_SERIES_SWAP) THEN
  REWRITE_TAC[] THEN ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [REWRITE_TAC[REAL_ABS_DIV; REAL_ABS_POW; REAL_ABS_NEG; REAL_ABS_NUM] THEN
      REWRITE_TAC[real_summable] THEN EXISTS_TAC `exp(abs x)` THEN
      REWRITE_TAC[RZ_EXP_SERIES];
      ARITH_TAC;
      X_GEN_TAC `n:num` THEN DISCH_TAC THEN
      MP_TAC(SPEC `mobius n / &n pow 2` (MATCH_MP REAL_SERIES_LMUL
       (CONJUNCT1(SPEC `--(x / &n pow 2)` RZ_EXP_SERIES)))) THEN
      MATCH_MP_TAC(REWRITE_RULE[IMP_CONJ] REAL_SUMS_EQ) THEN
      REWRITE_TAC[IN_FROM] THEN X_GEN_TAC `k:num` THEN DISCH_TAC THEN
      SUBGOAL_THEN `2 * k = 2 * (k - 1) + 2` SUBST1_TAC THENL
       [ASM_ARITH_TAC; ALL_TAC] THEN
      REWRITE_TAC[real_div; REAL_POW_ADD; GSYM REAL_POW_POW;
                  GSYM REAL_MUL_LNEG; REAL_POW_MUL; REAL_POW_INV;
                  REAL_INV_MUL] THEN
      REAL_ARITH_TAC];
    ALL_TAC] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `x:real` o MATCH_MP REAL_SERIES_LMUL) THEN
  MATCH_MP_TAC(REWRITE_RULE[IMP_CONJ] REAL_SUMS_EQ) THEN
  REWRITE_TAC[IN_FROM; LE_EXISTS] THEN X_GEN_TAC `k:num` THEN
  DISCH_THEN(X_CHOOSE_THEN `m:num` SUBST1_TAC) THEN
  SUBGOAL_THEN `(--x) pow m = --(&1) pow m * x pow m` ASSUME_TAC THENL
   [REWRITE_TAC[GSYM REAL_POW_MUL; GSYM REAL_NEG_MINUS1]; ALL_TAC] THEN
  ASM_REWRITE_TAC[ADD_SUB2; REAL_POW_ADD; REAL_POW_1; real_div;
                  REAL_INV_MUL] THEN
  REAL_ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* The series of Hardy and Littlewood. With c(k) = (-x)^k / k! and           *)
(* a(k) = 2 k + 1 the sum over k of the c(k) mu(n) / n^(2 k + 1) is          *)
(* (mu(n) / n) (exp(-x / n^2) - 1).                                          *)
(* ------------------------------------------------------------------------- *)

let HARDY_LITTLEWOOD_SERIES_MOBIUS = prove
 (`!x. real_summable (from 1)
         (\n. mobius n / &n * (exp(--(x / &n pow 2)) - &1)) /\
       ((\k. (--x) pow k / (&(FACT k) * Re(riemann_zeta(Cx(&(2 * k + 1))))))
        real_sums
        real_infsum (from 1)
          (\n. mobius n / &n * (exp(--(x / &n pow 2)) - &1))) (from 1)`,
  GEN_TAC THEN
  MP_TAC(ISPECL
   [`\k. (--x) pow k / &(FACT k)`; `\k. 2 * k + 1`;
    `\n. mobius n / &n * (exp(--(x / &n pow 2)) - &1)`]
   RZ_ZETA_SERIES_SWAP) THEN
  REWRITE_TAC[] THEN ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [REWRITE_TAC[REAL_ABS_DIV; REAL_ABS_POW; REAL_ABS_NEG; REAL_ABS_NUM] THEN
      REWRITE_TAC[real_summable] THEN EXISTS_TAC `exp(abs x) - &1` THEN
      REWRITE_TAC[RZ_EXP_SERIES];
      ARITH_TAC;
      X_GEN_TAC `n:num` THEN DISCH_TAC THEN
      MP_TAC(SPEC `mobius n / &n` (MATCH_MP REAL_SERIES_LMUL
       (CONJUNCT2(SPEC `--(x / &n pow 2)` RZ_EXP_SERIES)))) THEN
      MATCH_MP_TAC(REWRITE_RULE[IMP_CONJ] REAL_SUMS_EQ) THEN
      REWRITE_TAC[IN_FROM] THEN X_GEN_TAC `k:num` THEN DISCH_TAC THEN
      REWRITE_TAC[real_div; REAL_POW_ADD; GSYM REAL_POW_POW; REAL_POW_1;
                  GSYM REAL_MUL_LNEG; REAL_POW_MUL; REAL_POW_INV;
                  REAL_INV_MUL] THEN
      REAL_ARITH_TAC];
    REWRITE_TAC[real_div; REAL_INV_MUL; REAL_MUL_ASSOC]]);;

prioritize_real();;
prioritize_num();;
