(* ========================================================================= *)
(* The divisor problem of Piltz: by the Lindelof hypothesis, for every       *)
(* k >= 1 the number of the k-tuples of positive integers with product at    *)
(* most x is x P(log x) + O(x^(1/2 + e)) for every e > 0, with a             *)
(* polynomial P of degree k - 1 and leading coefficient 1 / (k - 1)!.        *)
(*                                                                           *)
(*   PILTZ_DIVISOR_PROBLEM                                                   *)
(*     |- !k. 1 <= k                                                         *)
(*            ==> ?c. c(k - 1) = inv(&(FACT(k - 1))) /\                      *)
(*                    !e. &0 < e                                             *)
(*                        ==> ?C. !x. &1 <= x                                *)
(*                                    ==> abs(&(CARD                         *)
(*                                               {f | (!i. i IN 1..k         *)
(*                                                         ==> 1 <= f i) /\  *)
(*                                                    (!i. ~(i IN 1..k)      *)
(*                                                         ==> f i = 0) /\   *)
(*                                                    &(nproduct(1..k) f)    *)
(*                                                    <= x}) -               *)
(*                                            x * sum(0..k-1)                *)
(*                                                 (\j. c j * log x pow j))  *)
(*                                        <= C * x rpow (&1 / &2 + e)        *)
(*                                                                           *)
(* A k-tuple is written as a function f on 1..k with f(i) >= 1 that is 0     *)
(* outside 1..k, so the set is that of the (n_1, ..., n_k) with all          *)
(* n_i >= 1 and n_1 ... n_k <= x. Its cardinal is the sum of d_k(n) over     *)
(* the n <= x, where d_k(n) is the number of the ways to write n as a        *)
(* product of k factors (d_2(n) is the number of the divisors of n). The     *)
(* polynomial is c_0 + c_1 u + ... + c_(k-1) u^(k-1) at u = log x; its       *)
(* coefficients do not depend on e, and c_(k-1) = 1 / (k - 1)!. For k = 1    *)
(* the tuples are the positive integers up to x: their number is the         *)
(* integer part of x, and P = 1.                                             *)
(*                                                                           *)
(* The order of the error term in this sum is the divisor problem of Piltz   *)
(* (for k = 2 it is Dirichlet's divisor problem), and the exponent 1/2 for   *)
(* every k is what the Lindelof hypothesis gives: see G. H. Hardy and        *)
(* J. E. Littlewood, "The approximate functional equation in the theory of   *)
(* the zeta-function, with applications to the divisor-problems of           *)
(* Dirichlet and Piltz", Proceedings of the London Mathematical Society      *)
(* (2) 21 (1923), 39-74, and E. C. Titchmarsh, The theory of the Riemann     *)
(* zeta-function, chapters XII and XIII.                                     *)
(*                                                                           *)
(* The statement has no hypothesis. The Lindelof hypothesis is used in the   *)
(* form that zeta(s) is O(|t|^e) in each half-plane Re s >= 1/2 + d, for     *)
(* all e > 0 and d > 0, and that is a theorem of this repository: a          *)
(* consequence (ZH_XI_OVER_S_BOUND of Extras/zeta_halfplane.ml) of the       *)
(* Riemann hypothesis, RH_MAIN_RIEMANN_HYPOTHESIS of                         *)
(* RH/riemann_hypothesis.ml. (The bound on the critical line itself is       *)
(* LINDELOF_HYPOTHESIS of Extras/lindelof_hypothesis.ml; this file does not  *)
(* need it.) It enters through PD_POLAR_GROWTH of                            *)
(* Extras/dirichlet_polar_sums.ml. The constants c_j and C are only said     *)
(* to exist. For small k better estimates are known without any hypothesis   *)
(* (for k = 2 Dirichlet's O(sqrt x), DIRICHLET_DIVISOR_PROBLEM of            *)
(* Extras/dirichlet_divisor_problem.ml, and smaller exponents since); they   *)
(* are not proved here, and neither is the converse, that these estimates    *)
(* for all k give the Lindelof hypothesis back.                              *)
(*                                                                           *)
(* Two lemmas on the number d_k(n) of the k-tuples with product n, for       *)
(* every k (for k = 0 the only tuple is the zero function, with product 1):  *)
(*                                                                           *)
(*   PD_TUPLES_DSERIES                                                       *)
(*     |- !k s. &1 < Re s                                                    *)
(*              ==> dseries (\n. Cx(&(CARD {f | (!i. i IN 1..k               *)
(*                                                 ==> 1 <= f i) /\          *)
(*                                            (!i. ~(i IN 1..k)              *)
(*                                                 ==> f i = 0) /\           *)
(*                                            nproduct(1..k) f = n}))) s =   *)
(*                  riemann_zeta s pow k                                     *)
(*                                                                           *)
(*   PD_TUPLES_BOUND                                                         *)
(*     |- !k e. &0 < e                                                       *)
(*              ==> ?A. !n. 1 <= n                                           *)
(*                          ==> &(CARD {f | (!i. i IN 1..k ==> 1 <= f i) /\  *)
(*                                          (!i. ~(i IN 1..k)                *)
(*                                               ==> f i = 0) /\             *)
(*                                          nproduct(1..k) f = n})           *)
(*                              <= A * &n rpow e                             *)
(*                                                                           *)
(* The Dirichlet series of d_k (dseries, Sieve/dseries.ml) is zeta(s)^k for  *)
(* Re s > 1, and d_k(n) is O(n^e) for every e > 0.                           *)
(*                                                                           *)
(* The route. In the bounds s = sigma + i t.                                 *)
(* - The tuples. pd_tuples k n is the set of the k-tuples with product n;    *)
(*   it is finite (PD_TUPLES_FINITE), and d_k(n) is its cardinal. A tuple    *)
(*   of length k + 1 with product n >= 1 is a tuple of length k, whose       *)
(*   product d divides n, with the last coordinate n / d: so d_(k+1)(n) is   *)
(*   the sum of d_k(d) over the divisors d of n (PD_TUPLES_SUC), and         *)
(*   d_0(n) is 1 for n = 1 and 0 otherwise (PD_TUPLES_ZERO).                 *)
(* - The size. By induction on k, with the bound C n^e for the number of     *)
(*   the divisors of n (DIVISOR_BOUND of Sieve/waring_major.ml), d_k(n) is   *)
(*   at most A n^e (PD_TUPLES_BOUND).                                        *)
(* - The Dirichlet series. The theorems of Sieve/dseries.ml on dseries a s   *)
(*   ask for coefficients bounded by a power of log n, which d_k(n) is       *)
(*   not; those of Multivariate/zeta.ml are for absolutely convergent        *)
(*   series. A sequence a that is O(n^e) for every e > 0 has an absolutely   *)
(*   convergent Dirichlet series for sigma > 1 (PD_DSERIES_ABSCONV, by       *)
(*   REAL_SUMMABLE_DIRICHLET_SERIES_BOUND with the exponent                  *)
(*   (sigma - 1) / 2). So the series converges to dseries a s                *)
(*   (PD_DSERIES_SUMS), and the series of the Dirichlet convolution of two   *)
(*   such sequences is the product of their series (PD_DSERIES_MUL, by       *)
(*   DIRICHLET_SERIES_MUL). As d_(k+1) is the convolution of d_k with the    *)
(*   constant 1, whose series is zeta (DSERIES_ZETA of Sieve/lfun.ml), the   *)
(*   series of d_k is zeta^k (PD_TUPLES_DSERIES).                            *)
(* - The pole. There are complex numbers b_0, ..., b_(k-1), with             *)
(*   b_(k-1) = (-1)^(k-1) / (k - 1)!, and an entire function G with          *)
(*   zeta(s)^k = G(s) + the sum of b_j zeta^(j)(s) for all s other than 1    *)
(*   (PD_POLAR_PART; this theorem and PD_ZETA_DERIVATIVE_DSERIES,            *)
(*   PD_POLAR_GROWTH, PD_PARTIAL_SUMS_GROWTH and PD_LOG_POWER_SUM below      *)
(*   are proved in Extras/dirichlet_polar_sums.ml). The j-th derivative      *)
(*   of zeta is the Dirichlet series of (-log n)^j for sigma > 1             *)
(*   (PD_ZETA_DERIVATIVE_DSERIES). So G is there the Dirichlet series of     *)
(*   a(n) = d_k(n) - the sum of b_j (-log n)^j (PD_POLAR_DSERIES), and       *)
(*   a(n) is O(n^e) for every e > 0 (PD_POLAR_COEFF_BOUND).                  *)
(* - The partial sums of a. G is O((|t| + 2)^e) in every half-plane          *)
(*   sigma >= 1/2 + d (PD_POLAR_GROWTH: here the Lindelof hypothesis is      *)
(*   used). A sequence that is O(n^e) for every e > 0 and whose Dirichlet    *)
(*   series continues to such a function has partial sums O(x^(1/2 + e))     *)
(*   (PD_PARTIAL_SUMS_GROWTH): the sum A(x) of the a(n) over n <= x is       *)
(*   O(x^(1/2 + e)).                                                         *)
(* - The main term. The sum of log^j n over n <= x is                        *)
(*   x Q_j(log x) + O((1 + log x)^j) with a polynomial Q_j of degree j and   *)
(*   leading coefficient 1 (PD_LOG_POWER_SUM). Hence, for real numbers       *)
(*   r_0, ..., r_m, the sum over n <= x of r_0 + r_1 log n + ... +           *)
(*   r_m log^m n is x Q(log x) + O((1 + log x)^m) with a polynomial Q of     *)
(*   degree at most m in which u^m has the coefficient r_m                   *)
(*   (PD_LOG_POLYNOMIAL_SUM).                                                *)
(* - The end. The number of the k-tuples with product at most x is the sum   *)
(*   of d_k(n) over n <= x (PD_TUPLES_COUNT). As d_k(n) is real,             *)
(*   d_k(n) = Re a(n) + the sum of r_j log^j n with r_j = (-1)^j Re b_j,     *)
(*   so the number is Re A(x) + x P(log x) + O((1 + log x)^(k-1)), and the   *)
(*   leading coefficient of P is r_(k-1) = 1 / (k - 1)!. For real x >= 1,    *)
(*   (1 + log x)^(k-1) is O(x^(1/2 + e)) (PD_LOG_POW_RPOW).                  *)
(*                                                                           *)
(* Lemmas:                                                                   *)
(*   PD_TUPLES_FINITE_LE             the tuples with product at most N are   *)
(*                                   finitely many                           *)
(*   PD_LOG_POWER_SCALED             PD_LOG_POWER_SUM for r log^j n          *)
(*                                                                           *)
(* Needs: Extras/dirichlet_polar_sums.ml (PD_POLAR_PART,                     *)
(* PD_ZETA_DERIVATIVE_DSERIES, PD_LOG_POWER_SUM, PD_PARTIAL_SUMS_GROWTH,     *)
(* PD_POLAR_GROWTH) and Extras/log_power_bound.ml (LOG_POW_LE_RPOW), a       *)
(* file on HOL Light's library alone. Of HOL Light: Sieve/waring_major.ml    *)
(* (DIVISOR_BOUND), Multivariate/zeta.ml                                     *)
(* (REAL_SUMMABLE_DIRICHLET_SERIES_BOUND,                                    *)
(* SUMMABLE_DIRICHLET_SERIES_ABSCONV, DIRICHLET_SERIES_MUL),                 *)
(* Sieve/dseries.ml (dseries, DSERIES_SUMS_ABS, DSERIES_EQ), Sieve/lfun.ml   *)
(* (DSERIES_ZETA), Sieve/nt.ml (FINITE_NUM_RANGE_LE), Library/prime.ml       *)
(* (FINITE_DIVISORS, DIVIDES_ZERO), Library/products.ml                      *)
(* (NPRODUCT_CLAUSES_NUMSEG, NPRODUCT_EQ_NUMSEG, NPRODUCT_POS_LT_NUMSEG,     *)
(* NPRODUCT_SUBSET_LE) and Multivariate/transcendentals.ml (rpow and its     *)
(* laws, LOG_POS, LOG_MUL, LOG_EXP) with the files below it                  *)
(* (SERIES_VSUM_FINITE, SERIES_FINITE_SUPPORT and SERIES_SUB of              *)
(* Multivariate/topology.ml; SERIES_COMPLEX_LMUL of Multivariate/canal.ml;   *)
(* RE_VSUM and VSUM_CX of Multivariate/complex_algebra.ml); NSUM_GROUP,      *)
(* CARD_EQ_NSUM, FINITE_FUNSPACE and BIJECTIONS_CARD_EQ are in the core.     *)
(* The Riemann hypothesis, RH_MAIN_RIEMANN_HYPOTHESIS of                     *)
(* RH/riemann_hypothesis.ml, is used through                                 *)
(* Extras/dirichlet_polar_sums.ml.                                           *)
(* Priority: real.                                                           *)
(* ========================================================================= *)

type_invention_error := false;;
needs "Extras/dirichlet_polar_sums.ml";;
type_invention_error := false;;
needs "Extras/log_power_bound.ml";;
type_invention_error := false;;
needs "Library/prime.ml";;
type_invention_error := false;;
needs "Library/products.ml";;
type_invention_error := false;;
needs "Multivariate/transcendentals.ml";;
type_invention_error := false;;
needs "Multivariate/zeta.ml";;
type_invention_error := false;;
needs "Sieve/nt.ml";;
type_invention_error := false;;
needs "Sieve/dseries.ml";;
type_invention_error := false;;
needs "Sieve/lfun.ml";;
type_invention_error := false;;
needs "Sieve/waring_major.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* Dirichlet series whose coefficients are O(n^e) for every e > 0, in the    *)
(* notation dseries a s of Sieve/dseries.ml for the sum of the               *)
(* a(n) / n^s. The theorems of that file ask for                             *)
(* |a(n)| <= B (1 + log n)^k; the three lemmas are from the theorems of      *)
(* Multivariate/zeta.ml on absolutely convergent Dirichlet series.           *)
(* PD_DSERIES_ABSCONV: for Re s > 1 the series converges absolutely          *)
(* (REAL_SUMMABLE_DIRICHLET_SERIES_BOUND, as |a(n)| <= B n^j with            *)
(* j = (Re s - 1) / 2, and j + 1 < Re s).                                    *)
(* PD_DSERIES_SUMS: so it converges, and its sum is dseries a s              *)
(* (SUMMABLE_DIRICHLET_SERIES_ABSCONV).                                      *)
(* PD_DSERIES_MUL: the series of the Dirichlet convolution of a and b is     *)
(* the product of the two series (DIRICHLET_SERIES_MUL).                     *)
(* ------------------------------------------------------------------------- *)

let PD_DSERIES_ABSCONV = prove
 (`!a s. (!e. &0 < e ==> ?B. !n. 1 <= n ==> norm(a n) <= B * &n rpow e) /\
         &1 < Re s
         ==> real_summable (from 1) (\n. norm(a n / Cx(&n) cpow s))`,
  REPEAT STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `(Re s - &1) / &2`) THEN
  ANTS_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_TAC `B:real`) THEN
  MATCH_MP_TAC REAL_SUMMABLE_DIRICHLET_SERIES_BOUND THEN
  MAP_EVERY EXISTS_TAC [`B:real`; `(Re s - &1) / &2`] THEN
  ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC);;

let PD_DSERIES_SUMS = prove
 (`!a s. (!e. &0 < e ==> ?B. !n. 1 <= n ==> norm(a n) <= B * &n rpow e) /\
         &1 < Re s
         ==> ((\n. a n / Cx(&n) cpow s) sums dseries a s) (from 1)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[dseries; SUMS_INFSUM] THEN
  MATCH_MP_TAC SUMMABLE_DIRICHLET_SERIES_ABSCONV THEN
  EXISTS_TAC `s:complex` THEN ASM_SIMP_TAC[PD_DSERIES_ABSCONV; REAL_LE_REFL]);;

let PD_DSERIES_MUL = prove
 (`!a b s.
      (!e. &0 < e ==> ?A. !n. 1 <= n ==> norm(a n) <= A * &n rpow e) /\
      (!e. &0 < e ==> ?B. !n. 1 <= n ==> norm(b n) <= B * &n rpow e) /\
      &1 < Re s
      ==> dseries (\n. vsum {d | d divides n} (\d. a d * b(n DIV d))) s =
          dseries a s * dseries b s`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[dseries] THEN
  MATCH_MP_TAC INFSUM_UNIQUE THEN
  MP_TAC(ISPECL [`a:num->complex`; `b:num->complex`; `s:complex`]
    DIRICHLET_SERIES_MUL) THEN
  ASM_SIMP_TAC[PD_DSERIES_ABSCONV]);;

(* ------------------------------------------------------------------------- *)
(* The tuples. pd_tuples k n is the set of the k-tuples of positive          *)
(* integers with product n: the functions on 1..k with values >= 1 that are  *)
(* 0 outside 1..k.                                                           *)
(* PD_TUPLES_FINITE_LE: the tuples with product at most N are finitely       *)
(* many. Each coordinate is at most the product (NPRODUCT_SUBSET_LE), and    *)
(* the functions from 1..k to 0..N that are 0 elsewhere are finitely many    *)
(* (FINITE_FUNSPACE).                                                        *)
(* PD_TUPLES_FINITE: so pd_tuples k n is finite.                             *)
(* PD_TUPLES_ZERO: the only tuple of length 0 is the zero function, and      *)
(* its product is 1.                                                         *)
(* PD_TUPLES_SUC: for n >= 1 the tuples of length k + 1 with product n are   *)
(* counted along the product d of their first k coordinates, which           *)
(* divides n (NSUM_GROUP for the function that is 1 everywhere: a finite     *)
(* set is counted along the values of a function on it). Those with a        *)
(* given d correspond to the tuples of length k with product d: put 0 at     *)
(* the place k + 1 in one direction and n / d in the other.                  *)
(* ------------------------------------------------------------------------- *)

let pd_tuples = new_definition
 `pd_tuples k n =
    {f | (!i. i IN 1..k ==> 1 <= f i) /\
         (!i. ~(i IN 1..k) ==> f i = 0) /\
         nproduct(1..k) f = n}`;;

let PD_TUPLES_FINITE_LE = prove
 (`!k N. FINITE {f | (!i. i IN 1..k ==> 1 <= f i) /\
                     (!i. ~(i IN 1..k) ==> f i = 0) /\
                     nproduct(1..k) f <= N}`,
  REPEAT GEN_TAC THEN MATCH_MP_TAC FINITE_SUBSET THEN
  EXISTS_TAC `{f | (!i. i IN 1..k ==> f i IN 0..N) /\
                   (!i. ~(i IN 1..k) ==> f i = 0)}` THEN
  SIMP_TAC[FINITE_FUNSPACE; FINITE_NUMSEG] THEN
  REWRITE_TAC[SUBSET; IN_ELIM_THM; IN_NUMSEG; LE_0] THEN
  X_GEN_TAC `f:num->num` THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `i:num` THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`f:num->num`; `{i:num}`; `1..k`] NPRODUCT_SUBSET_LE) THEN
  ASM_REWRITE_TAC[NPRODUCT_SING; FINITE_NUMSEG; SING_SUBSET; IN_NUMSEG] THEN
  ASM_ARITH_TAC);;

let PD_TUPLES_FINITE = prove
 (`!k n. FINITE(pd_tuples k n)`,
  REPEAT GEN_TAC THEN MATCH_MP_TAC FINITE_SUBSET THEN
  EXISTS_TAC `{f | (!i. i IN 1..k ==> 1 <= f i) /\
                   (!i. ~(i IN 1..k) ==> f i = 0) /\
                   nproduct(1..k) f <= n}` THEN
  REWRITE_TAC[PD_TUPLES_FINITE_LE; pd_tuples; SUBSET; IN_ELIM_THM] THEN
  MESON_TAC[LE_REFL]);;

let PD_TUPLES_ZERO = prove
 (`!n. CARD(pd_tuples 0 n) = if n = 1 then 1 else 0`,
  GEN_TAC THEN
  SUBGOAL_THEN `pd_tuples 0 n = if n = 1 then {(\i. 0)} else {}`
  SUBST1_TAC THENL
   [REWRITE_TAC[pd_tuples; NUMSEG_CLAUSES; ARITH_EQ; NOT_IN_EMPTY;
                NPRODUCT_CLAUSES] THEN
    COND_CASES_TAC THEN
    ASM_REWRITE_TAC[EXTENSION; IN_ELIM_THM; IN_SING; NOT_IN_EMPTY] THEN
    REWRITE_TAC[FUN_EQ_THM] THEN ASM_MESON_TAC[];
    COND_CASES_TAC THEN REWRITE_TAC[CARD_SING; CARD_CLAUSES]]);;

let PD_TUPLES_SUC = prove
 (`!k n. 1 <= n
         ==> CARD(pd_tuples (SUC k) n) =
             nsum {d | d divides n} (\d. CARD(pd_tuples k d))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`\f:num->num. nproduct(1..k) f`; `\f:num->num. 1`;
                 `pd_tuples (SUC k) n`; `{d | d divides n}`] NSUM_GROUP) THEN
  SIMP_TAC[GSYM CARD_EQ_NSUM; FINITE_RESTRICT; PD_TUPLES_FINITE] THEN
  ANTS_TAC THENL
   [REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; IN_ELIM_THM; pd_tuples;
                NPRODUCT_CLAUSES_NUMSEG; ARITH_RULE `1 <= SUC k`] THEN
    MESON_TAC[divides];
    DISCH_THEN(SUBST1_TAC o SYM)] THEN
  MATCH_MP_TAC NSUM_EQ THEN X_GEN_TAC `d:num` THEN
  REWRITE_TAC[IN_ELIM_THM] THEN DISCH_TAC THEN
  SUBGOAL_THEN `~(d = 0) /\ ~(n DIV d = 0) /\ d * n DIV d = n`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `1 <= n` THEN
    FIRST_X_ASSUM(X_CHOOSE_THEN `q:num` SUBST1_TAC o
      GEN_REWRITE_RULE I [divides]) THEN
    ASM_CASES_TAC `d = 0` THEN ASM_SIMP_TAC[MULT_CLAUSES; DIV_MULT; ARITH] THEN
    ASM_CASES_TAC `q = 0` THEN ASM_REWRITE_TAC[MULT_CLAUSES; ARITH];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!c h. nproduct(1..k) (\i. if i = SUC k then c else h i) =
          nproduct(1..k) h`
  ASSUME_TAC THENL
   [REPEAT GEN_TAC THEN MATCH_MP_TAC NPRODUCT_EQ_NUMSEG THEN
    REPEAT STRIP_TAC THEN REWRITE_TAC[] THEN COND_CASES_TAC THEN
    ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC;
    ALL_TAC] THEN
  MATCH_MP_TAC BIJECTIONS_CARD_EQ THEN
  MAP_EVERY EXISTS_TAC
   [`\(f:num->num) i. if i = SUC k then 0 else f i`;
    `\(g:num->num) i. if i = SUC k then n DIV d else g i`] THEN
  REWRITE_TAC[PD_TUPLES_FINITE] THEN
  ASM_REWRITE_TAC[pd_tuples; IN_ELIM_THM; IN_NUMSEG; NPRODUCT_CLAUSES_NUMSEG;
                  ARITH_RULE `1 <= SUC k`] THEN
  CONJ_TAC THENL
   [X_GEN_TAC `f:num->num` THEN STRIP_TAC THEN
    SUBGOAL_THEN `(f:num->num)(SUC k) = n DIV d` ASSUME_TAC THENL
     [ASM_MESON_TAC[EQ_MULT_LCANCEL]; ALL_TAC] THEN
    REWRITE_TAC[FUN_EQ_THM] THEN ASM_SMT_TAC[];
    X_GEN_TAC `g:num->num` THEN STRIP_TAC THEN
    REWRITE_TAC[FUN_EQ_THM] THEN ASM_SMT_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* The size and the Dirichlet series of the number d_k(n) of the tuples of   *)
(* length k with product n.                                                  *)
(* PD_TUPLES_BOUND: d_k(n) <= A n^e. By induction on k: d_0(n) <= 1, and     *)
(* d_(k+1)(n) is a sum over the divisors d of n of the terms                 *)
(* d_k(d) <= A d^(e/2) <= A n^(e/2), and the number of the divisors of n is  *)
(* at most C n^(e/2) (DIVISOR_BOUND).                                        *)
(* PD_TUPLES_DSERIES: the Dirichlet series of d_k is zeta(s)^k for           *)
(* Re s > 1. By induction on k: the series of d_0 has the one term 1, and    *)
(* d_(k+1) is the convolution of d_k with the constant 1, whose series is    *)
(* zeta (DSERIES_ZETA), so that PD_DSERIES_MUL applies.                      *)
(* ------------------------------------------------------------------------- *)

let PD_TUPLES_BOUND = prove
 (`!k e. &0 < e
         ==> ?A. !n. 1 <= n
                     ==> &(CARD {f | (!i. i IN 1..k ==> 1 <= f i) /\
                                     (!i. ~(i IN 1..k) ==> f i = 0) /\
                                     nproduct(1..k) f = n})
                         <= A * &n rpow e`,
  REWRITE_TAC[GSYM pd_tuples] THEN INDUCT_TAC THEN X_GEN_TAC `e:real` THEN
  DISCH_TAC THENL
   [EXISTS_TAC `&1` THEN X_GEN_TAC `n:num` THEN DISCH_TAC THEN
    REWRITE_TAC[PD_TUPLES_ZERO; REAL_MUL_LID] THEN
    TRANS_TAC REAL_LE_TRANS `&1` THEN CONJ_TAC THENL
     [COND_CASES_TAC THEN REWRITE_TAC[REAL_OF_NUM_LE] THEN ARITH_TAC;
      MATCH_MP_TAC RPOW_LE_1 THEN
      ASM_SIMP_TAC[REAL_OF_NUM_LE; REAL_LT_IMP_LE]];
    ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `e / &2`) THEN
  MP_TAC(SPEC `e / &2` DIVISOR_BOUND) THEN ASM_REWRITE_TAC[REAL_HALF] THEN
  DISCH_THEN(X_CHOOSE_THEN `Cw:real` STRIP_ASSUME_TAC) THEN
  DISCH_THEN(X_CHOOSE_TAC `A:real`) THEN
  SUBGOAL_THEN `&0 <= A` ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o SPEC `1`) THEN
    REWRITE_TAC[LE_REFL; RPOW_ONE; REAL_MUL_RID] THEN
    MESON_TAC[REAL_POS; REAL_LE_TRANS];
    ALL_TAC] THEN
  EXISTS_TAC `Cw * A` THEN X_GEN_TAC `n:num` THEN DISCH_TAC THEN
  ASM_SIMP_TAC[PD_TUPLES_SUC; REAL_OF_NUM_SUM; FINITE_DIVISORS; LE_1] THEN
  TRANS_TAC REAL_LE_TRANS
   `&(CARD {d | d divides n}) * A * &n rpow (e / &2)` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC SUM_BOUND THEN ASM_SIMP_TAC[FINITE_DIVISORS; LE_1] THEN
    X_GEN_TAC `d:num` THEN REWRITE_TAC[IN_ELIM_THM] THEN DISCH_TAC THEN
    TRANS_TAC REAL_LE_TRANS `A * &d rpow (e / &2)` THEN CONJ_TAC THENL
     [FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_MESON_TAC[DIVIDES_ZERO; LE_1];
      MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC RPOW_LE2 THEN REWRITE_TAC[REAL_POS; REAL_OF_NUM_LE] THEN
      CONJ_TAC THENL [ASM_MESON_TAC[DIVIDES_LE; LE_1]; ASM_REAL_ARITH_TAC]];
    TRANS_TAC REAL_LE_TRANS
     `(Cw * &n rpow (e / &2)) * A * &n rpow (e / &2)` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC REAL_LE_RMUL THEN
      ASM_SIMP_TAC[REAL_LE_MUL; RPOW_POS_LE; REAL_POS];
      MATCH_MP_TAC REAL_EQ_IMP_LE THEN
      ASM_SIMP_TAC[REAL_ARITH `(c * x) * a * x = (c * a) * x * x`;
                   GSYM RPOW_ADD; REAL_OF_NUM_LT; LE_1; REAL_HALF]]]);;

let PD_TUPLES_DSERIES = prove
 (`!k s. &1 < Re s
         ==> dseries (\n. Cx(&(CARD {f | (!i. i IN 1..k ==> 1 <= f i) /\
                                         (!i. ~(i IN 1..k) ==> f i = 0) /\
                                         nproduct(1..k) f = n}))) s =
             riemann_zeta s pow k`,
  REWRITE_TAC[GSYM pd_tuples] THEN GEN_REWRITE_TAC I [SWAP_FORALL_THM] THEN
  X_GEN_TAC `s:complex` THEN REWRITE_TAC[RIGHT_FORALL_IMP_THM] THEN
  DISCH_TAC THEN INDUCT_TAC THENL
   [REWRITE_TAC[PD_TUPLES_ZERO; complex_pow; dseries] THEN
    MATCH_MP_TAC INFSUM_UNIQUE THEN
    MP_TAC(ISPECL [`\n. Cx(&(if n = 1 then 1 else 0)) / Cx(&n) cpow s`;
                   `{1}`; `from 1`] SERIES_FINITE_SUPPORT) THEN
    SUBGOAL_THEN `{1} INTER from 1 = {1}` SUBST1_TAC THENL
     [REWRITE_TAC[EXTENSION; IN_INTER; IN_SING; IN_FROM] THEN ARITH_TAC;
      ALL_TAC] THEN
    REWRITE_TAC[FINITE_SING; VSUM_SING; IN_SING; CPOW_1; COMPLEX_DIV_1] THEN
    DISCH_THEN MATCH_MP_TAC THEN
    SIMP_TAC[complex_div; COMPLEX_MUL_LZERO; COMPLEX_VEC_0];
    ALL_TAC] THEN
  REWRITE_TAC[complex_pow] THEN
  GEN_REWRITE_TAC RAND_CONV [COMPLEX_MUL_SYM] THEN
  MP_TAC(ISPECL [`\n. Cx(&(CARD(pd_tuples k n)))`; `\n:num. Cx(&1)`;
                 `s:complex`] PD_DSERIES_MUL) THEN
  ASM_SIMP_TAC[DSERIES_ZETA; COMPLEX_NORM_CX; REAL_ABS_NUM;
               REWRITE_RULE[GSYM pd_tuples] PD_TUPLES_BOUND] THEN
  ANTS_TAC THENL
   [REPEAT STRIP_TAC THEN EXISTS_TAC `&1` THEN REWRITE_TAC[REAL_MUL_LID] THEN
    REPEAT STRIP_TAC THEN MATCH_MP_TAC RPOW_LE_1 THEN
    ASM_SIMP_TAC[REAL_OF_NUM_LE; REAL_LT_IMP_LE];
    DISCH_THEN(SUBST1_TAC o SYM)] THEN
  MATCH_MP_TAC DSERIES_EQ THEN X_GEN_TAC `n:num` THEN DISCH_TAC THEN
  ASM_SIMP_TAC[PD_TUPLES_SUC; COMPLEX_MUL_RID; VSUM_CX; REAL_OF_NUM_SUM;
               FINITE_DIVISORS; LE_1]);;

(* ------------------------------------------------------------------------- *)
(* The count up to x.                                                        *)
(* PD_TUPLES_COUNT: the tuples of length k with product at most x are        *)
(* finitely many (PD_TUPLES_FINITE_LE with a natural number N >= x), their   *)
(* products are among the n with 1 <= n <= x, which are finitely many        *)
(* (FINITE_NUM_RANGE_LE of Sieve/nt.ml), and those with product n are        *)
(* pd_tuples k n. So their number is the sum of d_k(n) over these n          *)
(* (NSUM_GROUP again).                                                       *)
(* ------------------------------------------------------------------------- *)

let PD_TUPLES_COUNT = prove
 (`!k x. &(CARD {f | (!i. i IN 1..k ==> 1 <= f i) /\
                     (!i. ~(i IN 1..k) ==> f i = 0) /\
                     &(nproduct(1..k) f) <= x}) =
         sum {n | 1 <= n /\ &n <= x} (\n. &(CARD(pd_tuples k n)))`,
  REPEAT GEN_TAC THEN
  ABBREV_TAC
   `s = {f | (!i. i IN 1..k ==> 1 <= f i) /\
             (!i. ~(i IN 1..k) ==> f i = 0) /\
             &(nproduct(1..k) f) <= x}` THEN
  SUBGOAL_THEN `FINITE(s:(num->num)->bool)` ASSUME_TAC THENL
   [X_CHOOSE_TAC `N:num` (SPEC `x:real` REAL_ARCH_SIMPLE) THEN
    MATCH_MP_TAC FINITE_SUBSET THEN
    EXISTS_TAC `{f | (!i. i IN 1..k ==> 1 <= f i) /\
                     (!i. ~(i IN 1..k) ==> f i = 0) /\
                     nproduct(1..k) f <= N}` THEN
    REWRITE_TAC[PD_TUPLES_FINITE_LE] THEN EXPAND_TAC "s" THEN
    REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN X_GEN_TAC `f:num->num` THEN
    STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[GSYM REAL_OF_NUM_LE] THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(ISPECL [`\f:num->num. nproduct(1..k) f`; `\f:num->num. 1`;
                 `s:(num->num)->bool`; `{n | 1 <= n /\ &n <= x}`]
    NSUM_GROUP) THEN
  ASM_SIMP_TAC[GSYM CARD_EQ_NSUM; FINITE_RESTRICT] THEN ANTS_TAC THENL
   [EXPAND_TAC "s" THEN
    REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; IN_ELIM_THM; IN_NUMSEG] THEN
    REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC(ARITH_RULE `0 < n ==> 1 <= n`) THEN
    MATCH_MP_TAC NPRODUCT_POS_LT_NUMSEG THEN
    ASM_MESON_TAC[ARITH_RULE `1 <= x ==> 0 < x`];
    DISCH_THEN(SUBST1_TAC o SYM)] THEN
  SIMP_TAC[REAL_OF_NUM_SUM; FINITE_NUM_RANGE_LE] THEN MATCH_MP_TAC SUM_EQ THEN
  X_GEN_TAC `n:num` THEN REWRITE_TAC[IN_ELIM_THM] THEN STRIP_TAC THEN
  AP_TERM_TAC THEN AP_TERM_TAC THEN EXPAND_TAC "s" THEN
  REWRITE_TAC[pd_tuples; EXTENSION; IN_ELIM_THM] THEN
  X_GEN_TAC `f:num->num` THEN EQ_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Sums of polynomials in log n.                                             *)
(* PD_LOG_POWER_SCALED: PD_LOG_POWER_SUM for r log^j n: the coefficients     *)
(* are multiplied by r and the constant by |r|.                              *)
(* PD_LOG_POLYNOMIAL_SUM: for real numbers r_0, ..., r_m the sum over        *)
(* n <= x of r_0 + r_1 log n + ... + r_m log^m n is                          *)
(* x (c_0 + c_1 log x + ... + c_m log^m x) + O((1 + log x)^m) with           *)
(* c_m = r_m. By induction on m: the coefficients for m + 1 are those for    *)
(* m, with 0 at the place m + 1, plus those of PD_LOG_POWER_SCALED for       *)
(* r_(m+1) log^(m+1) n; and (1 + log x)^m <= (1 + log x)^(m+1) for x >= 1.   *)
(* PD_LOG_POW_RPOW: (1 + log x)^m <= (m / d)^m exp(d) x^d for x >= 1 and     *)
(* d > 0. This is LOG_POW_LE_RPOW of Extras/log_power_bound.ml,              *)
(* log^m y <= (m / d)^m y^d for y >= 1, at y = exp(1) x, where               *)
(* log y = 1 + log x and y^d = exp(d) x^d.                                   *)
(* ------------------------------------------------------------------------- *)

let PD_LOG_POWER_SCALED = prove
 (`!r j. ?c C. c j = r /\
               !x. &1 <= x
                   ==> abs(sum {n | 1 <= n /\ &n <= x}
                               (\n. r * log(&n) pow j) -
                           x * sum(0..j) (\i. c i * log x pow i))
                       <= C * (&1 + log x) pow j`,
  REPEAT GEN_TAC THEN
  X_CHOOSE_THEN `c:num->real` (X_CHOOSE_THEN `C:real` STRIP_ASSUME_TAC)
   (SPEC `j:num` PD_LOG_POWER_SUM) THEN
  MAP_EVERY EXISTS_TAC [`\i:num. r * c i`; `abs r * C`] THEN
  ASM_REWRITE_TAC[REAL_MUL_RID] THEN X_GEN_TAC `x:real` THEN DISCH_TAC THEN
  REWRITE_TAC[SUM_LMUL; GSYM REAL_MUL_ASSOC] THEN
  REWRITE_TAC[REAL_ARITH `r * s - x * r * p = r * (s - x * p)`;
              REAL_ABS_MUL] THEN
  MATCH_MP_TAC REAL_LE_LMUL THEN ASM_SIMP_TAC[REAL_ABS_POS]);;

let PD_LOG_POLYNOMIAL_SUM = prove
 (`!r m. ?c C. c m = r m /\
               !x. &1 <= x
                   ==> abs(sum {n | 1 <= n /\ &n <= x}
                               (\n. sum(0..m) (\j. r j * log(&n) pow j)) -
                           x * sum(0..m) (\i. c i * log x pow i))
                       <= C * (&1 + log x) pow m`,
  GEN_TAC THEN INDUCT_TAC THENL
   [MP_TAC(SPECL [`(r:num->real) 0`; `0`] PD_LOG_POWER_SCALED) THEN
    REWRITE_TAC[SUM_SING_NUMSEG];
    ALL_TAC] THEN
  FIRST_X_ASSUM(X_CHOOSE_THEN `c:num->real`
   (X_CHOOSE_THEN `C:real` STRIP_ASSUME_TAC)) THEN
  X_CHOOSE_THEN `c':num->real` (X_CHOOSE_THEN `C':real` STRIP_ASSUME_TAC)
   (SPECL [`(r:num->real)(SUC m)`; `SUC m`] PD_LOG_POWER_SCALED) THEN
  MAP_EVERY EXISTS_TAC
   [`\i:num. (if i <= m then c i else &0) + c' i`; `abs C + C'`] THEN
  ASM_REWRITE_TAC[ARITH_RULE `~(SUC m <= m)`; REAL_ADD_LID] THEN
  X_GEN_TAC `x:real` THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `!u. sum(0..SUC m) (\i. ((if i <= m then c i else &0) + c' i) * u pow i) =
        sum(0..m) (\i. c i * u pow i) + sum(0..SUC m) (\i. c' i * u pow i)`
   (fun th -> REWRITE_TAC[th])
  THENL
   [GEN_TAC THEN REWRITE_TAC[REAL_ADD_RDISTRIB; SUM_ADD_NUMSEG] THEN
    AP_THM_TAC THEN AP_TERM_TAC THEN
    REWRITE_TAC[SUM_CLAUSES_NUMSEG; LE_0; ARITH_RULE `~(SUC m <= m)`;
                REAL_MUL_LZERO; REAL_ADD_RID] THEN
    MATCH_MP_TAC SUM_EQ_NUMSEG THEN SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `sum {n | 1 <= n /\ &n <= x}
        (\n. sum(0..SUC m) (\j. r j * log(&n) pow j)) =
    sum {n | 1 <= n /\ &n <= x} (\n. sum(0..m) (\j. r j * log(&n) pow j)) +
    sum {n | 1 <= n /\ &n <= x} (\n. r(SUC m) * log(&n) pow (SUC m))`
  SUBST1_TAC THENL
   [SIMP_TAC[GSYM SUM_ADD; FINITE_NUM_RANGE_LE] THEN
    REWRITE_TAC[SUM_CLAUSES_NUMSEG; LE_0];
    ALL_TAC] THEN
  MATCH_MP_TAC(REAL_ARITH
   `!ym. abs(a - x * p) <= C * ym /\ abs(b - x * q) <= C' * ys /\
         C * ym <= abs C * ys
         ==> abs((a + b) - x * (p + q)) <= (abs C + C') * ys`) THEN
  EXISTS_TAC `(&1 + log x) pow m` THEN ASM_SIMP_TAC[] THEN
  SUBGOAL_THEN `&0 <= log x` ASSUME_TAC THENL
   [ASM_SIMP_TAC[LOG_POS]; ALL_TAC] THEN
  TRANS_TAC REAL_LE_TRANS `abs C * (&1 + log x) pow m` THEN CONJ_TAC THENL
   [MATCH_MP_TAC REAL_LE_RMUL THEN CONJ_TAC THENL
     [REAL_ARITH_TAC; MATCH_MP_TAC REAL_POW_LE THEN ASM_REAL_ARITH_TAC];
    MATCH_MP_TAC REAL_LE_LMUL THEN REWRITE_TAC[REAL_ABS_POS] THEN
    MATCH_MP_TAC REAL_POW_MONO THEN CONJ_TAC THENL
     [ASM_REAL_ARITH_TAC; ARITH_TAC]]);;

let PD_LOG_POW_RPOW = prove
 (`!x m d. &1 <= x /\ &0 < d
           ==> (&1 + log x) pow m <= (&m / d) pow m * exp d * x rpow d`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`m:num`; `d:real`; `exp(&1) * x`] LOG_POW_LE_RPOW) THEN
  SUBGOAL_THEN `&0 < x /\ &1 <= exp(&1) /\ exp(&1) rpow d = exp d`
  STRIP_ASSUME_TAC THENL
   [SIMP_TAC[rpow; REAL_EXP_POS_LT; LOG_EXP; REAL_MUL_RID] THEN
    MP_TAC(SPEC `&1` REAL_EXP_LE_X) THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  ASM_SIMP_TAC[LOG_MUL; REAL_EXP_POS_LT; LOG_EXP; RPOW_MUL] THEN
  DISCH_THEN MATCH_MP_TAC THEN
  GEN_REWRITE_TAC LAND_CONV [GSYM REAL_MUL_LID] THEN
  MATCH_MP_TAC REAL_LE_MUL2 THEN ASM_REWRITE_TAC[REAL_POS]);;

(* ------------------------------------------------------------------------- *)
(* The sequence a(n) = d_k(n) - the sum over j < k of b_j (-log n)^j, for    *)
(* complex numbers b_0, ..., b_(k-1).                                        *)
(* PD_POLAR_COEFF_BOUND: a(n) is O(n^e) for every e > 0, by                  *)
(* PD_TUPLES_BOUND and log^j n <= (j / e)^j n^e (LOG_POW_LE_RPOW).           *)
(* PD_POLAR_DSERIES: if zeta(s)^k = G(s) + the sum of b_j zeta^(j)(s) for    *)
(* all s other than 1, then G is the Dirichlet series of a for Re s > 1.     *)
(* The series of d_k converges to zeta(s)^k (PD_DSERIES_SUMS,                *)
(* PD_TUPLES_DSERIES), that of (-log n)^j to the j-th derivative of zeta     *)
(* (DSERIES_SUMS_ABS, PD_ZETA_DERIVATIVE_DSERIES), and a finite              *)
(* combination of convergent series converges to the combination of the      *)
(* sums (SERIES_VSUM_FINITE).                                                *)
(* ------------------------------------------------------------------------- *)

let PD_POLAR_COEFF_BOUND = prove
 (`!k b e.
      &0 < e
      ==> ?B. !n. 1 <= n
                  ==> norm(Cx(&(CARD(pd_tuples k n))) -
                           vsum(0..k-1)
                            (\j. b j * Cx(--(&1) pow j * log(&n) pow j)))
                      <= B * &n rpow e`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`k:num`; `e:real`] PD_TUPLES_BOUND) THEN
  ASM_REWRITE_TAC[GSYM pd_tuples] THEN DISCH_THEN(X_CHOOSE_TAC `A:real`) THEN
  EXISTS_TAC
   `A + sum(0..k-1) (\j. norm(b j:complex) * (&j / e) pow j)` THEN
  X_GEN_TAC `n:num` THEN DISCH_TAC THEN
  REWRITE_TAC[REAL_ADD_RDISTRIB; GSYM SUM_RMUL] THEN
  MATCH_MP_TAC(NORM_ARITH
   `norm x <= a /\ norm y <= b ==> norm(x - y) <= a + b`) THEN
  ASM_SIMP_TAC[COMPLEX_NORM_CX; REAL_ABS_NUM] THEN
  MATCH_MP_TAC VSUM_NORM_LE THEN REWRITE_TAC[FINITE_NUMSEG] THEN
  X_GEN_TAC `j:num` THEN DISCH_TAC THEN
  REWRITE_TAC[COMPLEX_NORM_MUL; COMPLEX_NORM_CX; REAL_ABS_MUL; REAL_ABS_POW;
              REAL_ABS_NEG; REAL_ABS_NUM; REAL_POW_ONE; REAL_MUL_LID;
              GSYM REAL_MUL_ASSOC] THEN
  MATCH_MP_TAC REAL_LE_LMUL THEN
  ASM_SIMP_TAC[NORM_POS_LE; real_abs; LOG_POS; REAL_OF_NUM_LE;
               LOG_POW_LE_RPOW]);;

let PD_POLAR_DSERIES = prove
 (`!k b G s.
      (!s. ~(s = Cx(&1))
           ==> riemann_zeta s pow k =
               G s + vsum(0..k-1) (\j. b j * higher_complex_derivative j
                                               riemann_zeta s)) /\
      &1 < Re s
      ==> G s = dseries (\n. Cx(&(CARD(pd_tuples k n))) -
                             vsum(0..k-1)
                              (\j. b j * Cx(--(&1) pow j * log(&n) pow j)))
                        s`,
  REPEAT STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `s:complex`) THEN ANTS_TAC THENL
   [DISCH_THEN SUBST_ALL_TAC THEN POP_ASSUM MP_TAC THEN
    REWRITE_TAC[RE_CX] THEN REAL_ARITH_TAC;
    DISCH_THEN(SUBST1_TAC o MATCH_MP
     (COMPLEX_RING `z = g + v ==> g = z - v:complex`))] THEN
  CONV_TAC SYM_CONV THEN REWRITE_TAC[dseries] THEN
  MATCH_MP_TAC INFSUM_UNIQUE THEN
  REWRITE_TAC[complex_div; COMPLEX_SUB_RDISTRIB] THEN
  SIMP_TAC[GSYM VSUM_COMPLEX_RMUL; FINITE_NUMSEG; GSYM COMPLEX_MUL_ASSOC] THEN
  REWRITE_TAC[GSYM complex_div] THEN MATCH_MP_TAC SERIES_SUB THEN
  CONJ_TAC THENL
   [MP_TAC(ISPECL [`\n. Cx(&(CARD(pd_tuples k n)))`; `s:complex`]
      PD_DSERIES_SUMS) THEN
    ASM_SIMP_TAC[REWRITE_RULE[GSYM pd_tuples] PD_TUPLES_DSERIES;
                 COMPLEX_NORM_CX; REAL_ABS_NUM;
                 REWRITE_RULE[GSYM pd_tuples] PD_TUPLES_BOUND];
    MATCH_MP_TAC SERIES_VSUM_FINITE THEN REWRITE_TAC[FINITE_NUMSEG] THEN
    X_GEN_TAC `j:num` THEN DISCH_TAC THEN
    MATCH_MP_TAC SERIES_COMPLEX_LMUL THEN
    ASM_SIMP_TAC[PD_ZETA_DERIVATIVE_DSERIES] THEN
    MATCH_MP_TAC DSERIES_SUMS_ABS THEN
    MAP_EVERY EXISTS_TAC [`&1`; `j:num`] THEN
    ASM_REWRITE_TAC[REAL_MUL_LID] THEN X_GEN_TAC `n:num` THEN DISCH_TAC THEN
    REWRITE_TAC[COMPLEX_NORM_CX; REAL_ABS_MUL; REAL_ABS_POW; REAL_ABS_NEG;
                REAL_ABS_NUM; REAL_POW_ONE; REAL_MUL_LID] THEN
    MATCH_MP_TAC REAL_POW_LE2 THEN REWRITE_TAC[REAL_ABS_POS] THEN
    MATCH_MP_TAC(REAL_ARITH `&0 <= l ==> abs l <= &1 + l`) THEN
    ASM_SIMP_TAC[LOG_POS; REAL_OF_NUM_LE]]);;

(* ------------------------------------------------------------------------- *)
(* The theorem. PD_POLAR_PART gives the numbers b_j and the entire           *)
(* function G for k. With r_j = (-1)^j Re b_j, PD_LOG_POLYNOMIAL_SUM gives   *)
(* the coefficients c of the polynomial P, and                               *)
(* c_(k-1) = r_(k-1) = 1 / (k - 1)!. For the sequence a of the b_j,          *)
(* PD_PARTIAL_SUMS_GROWTH applies with G: a(n) is O(n^e), G is entire and    *)
(* is the Dirichlet series of a for Re s > 1, and G is O((|t| + 2)^e) in     *)
(* the half-planes Re s >= 1/2 + d (PD_POLAR_GROWTH). So the sum A(x) of     *)
(* the a(n) over n <= x is at most C2 x^(1/2 + e) in modulus. The number     *)
(* of the tuples is the sum of d_k(n) over n <= x (PD_TUPLES_COUNT), and     *)
(* d_k(n) = Re a(n) + the sum of r_j log^j n: the number is                  *)
(* Re A(x) + x P(log x) up to an error of at most C1 (1 + log x)^(k-1),      *)
(* which PD_LOG_POW_RPOW bounds by a multiple of x^(1/2 + e).                *)
(* ------------------------------------------------------------------------- *)

let PILTZ_DIVISOR_PROBLEM = prove
 (`!k. 1 <= k
       ==> ?c. c(k - 1) = inv(&(FACT(k - 1))) /\
               !e. &0 < e
                   ==> ?C. !x. &1 <= x
                               ==> abs(&(CARD {f | (!i. i IN 1..k
                                                        ==> 1 <= f i) /\
                                                   (!i. ~(i IN 1..k)
                                                        ==> f i = 0) /\
                                                   &(nproduct(1..k) f)
                                                   <= x}) -
                                       x * sum(0..k-1)
                                            (\j. c j * log x pow j))
                                   <= C * x rpow (&1 / &2 + e)`,
  X_GEN_TAC `k:num` THEN DISCH_TAC THEN
  MP_TAC(SPEC `k:num` PD_POLAR_PART) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `b:num->complex`
   (X_CHOOSE_THEN `G:complex->complex` STRIP_ASSUME_TAC)) THEN
  X_CHOOSE_THEN `c:num->real` (X_CHOOSE_THEN `C1:real` STRIP_ASSUME_TAC)
   (REWRITE_RULE[] (SPECL [`\j. Re(b j) * --(&1) pow j`; `k - 1`]
      PD_LOG_POLYNOMIAL_SUM)) THEN
  EXISTS_TAC `c:num->real` THEN CONJ_TAC THENL
   [ASM_REWRITE_TAC[RE_CX; real_div; GSYM REAL_POW_MUL;
                    REAL_ARITH `(a * b) * a = (a * a) * b`] THEN
    CONV_TAC REAL_RAT_REDUCE_CONV THEN
    REWRITE_TAC[REAL_POW_ONE; REAL_MUL_LID];
    ALL_TAC] THEN
  ABBREV_TAC
   `a = \n. Cx(&(CARD(pd_tuples k n))) -
            vsum(0..k-1) (\j. b j * Cx(--(&1) pow j * log(&n) pow j))` THEN
  SUBGOAL_THEN
   `(!e. &0 < e
         ==> ?B. !n. 1 <= n ==> norm((a:num->complex) n) <= B * &n rpow e) /\
    (!s. &1 < Re s ==> G s = dseries a s)`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "a" THEN REWRITE_TAC[PD_POLAR_COEFF_BOUND] THEN
    REPEAT STRIP_TAC THEN MATCH_MP_TAC PD_POLAR_DSERIES THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`a:num->complex`; `G:complex->complex`]
    PD_PARTIAL_SUMS_GROWTH) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [CONJ_TAC THENL
     [ASM_MESON_TAC[HOLOMORPHIC_ON_SUBSET; SUBSET_UNIV]; ALL_TAC] THEN
    MATCH_MP_TAC PD_POLAR_GROWTH THEN
    MAP_EVERY EXISTS_TAC [`k:num`; `b:num->complex`] THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MATCH_MP_TAC MONO_FORALL THEN X_GEN_TAC `e:real` THEN
  ASM_CASES_TAC `&0 < e` THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_TAC `C2:real`) THEN
  EXISTS_TAC
   `C2 + abs C1 * (&(k - 1) / (&1 / &2 + e)) pow (k - 1) *
                  exp(&1 / &2 + e)` THEN
  X_GEN_TAC `x:real` THEN DISCH_TAC THEN REWRITE_TAC[PD_TUPLES_COUNT] THEN
  SUBGOAL_THEN
   `sum {n | 1 <= n /\ &n <= x} (\n. &(CARD(pd_tuples k n))) =
    Re(vsum {n | 1 <= n /\ &n <= x} a) +
    sum {n | 1 <= n /\ &n <= x}
        (\n. sum(0..k-1) (\j. (Re(b j) * --(&1) pow j) * log(&n) pow j))`
  SUBST1_TAC THENL
   [SIMP_TAC[RE_VSUM; FINITE_NUM_RANGE_LE; GSYM SUM_ADD] THEN
    MATCH_MP_TAC SUM_EQ THEN X_GEN_TAC `n:num` THEN DISCH_TAC THEN
    EXPAND_TAC "a" THEN
    SIMP_TAC[RE_SUB; RE_CX; RE_VSUM; FINITE_NUMSEG; RE_MUL_CX;
             REAL_MUL_ASSOC; REAL_SUB_ADD];
    ALL_TAC] THEN
  REWRITE_TAC[REAL_ADD_RDISTRIB] THEN
  MATCH_MP_TAC(REAL_ARITH
   `!v c1l. abs r <= v /\ v <= c2x /\ abs(s - xp) <= c1l /\ c1l <= akx
            ==> abs((r + s) - xp) <= c2x + akx`) THEN
  MAP_EVERY EXISTS_TAC
   [`norm(vsum {n | 1 <= n /\ &n <= x} (a:num->complex))`;
    `C1 * (&1 + log x) pow (k - 1)`] THEN
  ASM_SIMP_TAC[COMPLEX_NORM_GE_RE_IM] THEN
  TRANS_TAC REAL_LE_TRANS `abs C1 * (&1 + log x) pow (k - 1)` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC REAL_LE_RMUL THEN CONJ_TAC THENL
     [REAL_ARITH_TAC; MATCH_MP_TAC REAL_POW_LE] THEN
    MP_TAC(SPEC `x:real` LOG_POS) THEN ASM_REAL_ARITH_TAC;
    REWRITE_TAC[GSYM REAL_MUL_ASSOC] THEN MATCH_MP_TAC REAL_LE_LMUL THEN
    REWRITE_TAC[REAL_ABS_POS] THEN MATCH_MP_TAC PD_LOG_POW_RPOW THEN
    ASM_REAL_ARITH_TAC]);;

prioritize_real();;
prioritize_num();;
