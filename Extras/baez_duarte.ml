(* ========================================================================= *)
(* The criterion of Baez-Duarte for the Riemann hypothesis, in the direction *)
(* from the hypothesis: the numbers of Maslanka are O(k^(-3/4 + e)) as k     *)
(* grows, for every e > 0; and these numbers as sums over n of the Moebius   *)
(* function against a kernel, an identity that uses no hypothesis.           *)
(*                                                                           *)
(*   BAEZ_DUARTE_BOUND                                                       *)
(*     |- !e. &0 < e                                                         *)
(*            ==> ?C. !k. 1 <= k                                             *)
(*                        ==> abs(sum(0..k)                                  *)
(*                                 (\j. --(&1) pow j * &(binom(k,j)) /       *)
(*                                      Re(riemann_zeta(Cx(&(2 * j + 2)))))) *)
(*                            <= C * &k rpow (--(&3 / &4) + e)               *)
(*                                                                           *)
(*   BAEZ_DUARTE_MOBIUS                                                      *)
(*     |- !k. ((\n. mobius n / &n pow 2 * (&1 - inv(&n pow 2)) pow k)        *)
(*             real_sums                                                     *)
(*             sum(0..k) (\j. --(&1) pow j * &(binom(k,j)) /                 *)
(*                            Re(riemann_zeta(Cx(&(2 * j + 2))))))           *)
(*            (from 1)                                                       *)
(*                                                                           *)
(* In the usual notation: for a natural number k let                         *)
(*                                                                           *)
(*   c(k) = 1/zeta(2) - k/zeta(4) + (k (k - 1) / 2)/zeta(6) - ...            *)
(*                                                                           *)
(* be the sum of the (-1)^j binom(k,j) / zeta(2j + 2) over j = 0, ..., k.    *)
(* For every e > 0 there is a constant C such that                           *)
(*                                                                           *)
(*   |c(k)| <= C k^(-3/4 + e)   for all k >= 1,                              *)
(*                                                                           *)
(* and for every k the number c(k) is the sum of the series                  *)
(*                                                                           *)
(*   c(k) = sum of (mu(n) / n^2) (1 - 1/n^2)^k over n >= 1,                  *)
(*                                                                           *)
(* with mu the Moebius function.                                             *)
(*                                                                           *)
(* L. Baez-Duarte proved that the Riemann hypothesis is true if and only if  *)
(* c(k) = O(k^(-3/4 + e)) for every e > 0 ("A sequential Riesz-like          *)
(* criterion for the Riemann hypothesis", International Journal of           *)
(* Mathematics and Mathematical Sciences 2005, 3527-3537); the c(k) are      *)
(* known as the numbers of Maslanka, after K. Maslanka. It is the criterion  *)
(* of M. Riesz for a sequence in the place of a function of a real           *)
(* variable: the series of Riesz is x times the sum of the                   *)
(* (mu(n) / n^2) exp(-x / n^2) (Extras/riesz_series.ml,                      *)
(* Extras/riesz_criterion.ml), and here the kernel (1 - 1/n^2)^k stands in   *)
(* the place of exp(-x / n^2). So the bound is a consequence of the Riemann  *)
(* hypothesis, and it is in fact equivalent to it. Here the hypothesis is a  *)
(* theorem (RH_MAIN_RIEMANN_HYPOTHESIS of RH/riemann_hypothesis.ml), and the *)
(* statement has no hypothesis. What is proved is the direction from the     *)
(* hypothesis to the bound; the other direction, from the bound to the       *)
(* Riemann hypothesis, is not proved here. The identity BAEZ_DUARTE_MOBIUS   *)
(* holds for every k >= 0 and uses no hypothesis: its proof cites theorems   *)
(* of HOL Light's library and KFREE_MOBIUS_SERIES of                         *)
(* Extras/kfree_numbers.ml, which is on the library alone. The constant C    *)
(* depends on e and is only said to exist.                                   *)
(*                                                                           *)
(* In the statements:                                                        *)
(*                                                                           *)
(* - k, j, n are natural numbers, & embeds the natural numbers in the real   *)
(*   numbers, binom(k,j) is the binomial coefficient (Library/binomial.ml    *)
(*   of HOL Light) and --(&1) pow j is (-1)^j. sum(0..k) f is                *)
(*   f 0 + ... + f k.                                                        *)
(* - riemann_zeta is the zeta function of Multivariate/zeta.ml, a function   *)
(*   of a complex number; Cx embeds the real numbers in the complex numbers  *)
(*   and Re is the real part: Re(riemann_zeta(Cx(&(2 * j + 2)))) is          *)
(*   zeta(2j + 2), a real number that is at least 1.                         *)
(* - mobius (Library/multiplicative.ml) is the Moebius function with real    *)
(*   values. (f real_sums l) (from 1) says that the series f 1 + f 2 + ...   *)
(*   of real numbers converges to l (Multivariate/realanalysis.ml).          *)
(* - &k rpow (--(&3 / &4) + e) is k^(-3/4 + e), the power with a real        *)
(*   exponent (Multivariate/transcendentals.ml).                             *)
(*                                                                           *)
(* The route is that of Riesz, as in Extras/riesz_criterion.ml.              *)
(* - The identity. By the binomial theorem (REAL_BINOMIAL_THEOREM),          *)
(*       (1 - 1/n^2)^k = sum of (-1)^j binom(k,j) / n^(2j) over j <= k,      *)
(*   so the term of the series is the sum over j <= k of the                 *)
(*   (-1)^j binom(k,j) mu(n) / n^(2j + 2). For each j the series of the      *)
(*   mu(n) / n^(2j + 2) has the sum 1 / zeta(2j + 2) (KFREE_MOBIUS_SERIES    *)
(*   of Extras/kfree_numbers.ml), and a finite sum of convergent series      *)
(*   converges to the sum of their sums (REAL_SERIES_FINITE_SUM).            *)
(* - Sequences that decay. RZ_MOBIUS_DECAY of Extras/riesz_criterion.ml: let *)
(*   s > 1/2, and let |g(n)| <= A n^(-s) and                                 *)
(*   |g(n + 1) - g(n)| <= B n^(-s) / n for all n >= 1. Then the sums of the  *)
(*   mu(n) g(n) over n <= N are at most C (A + B) in absolute value, with a  *)
(*   constant C that depends on s only. (It is summation by parts against    *)
(*   the Mertens function M(n) = mu(1) + ... + mu(n), for which              *)
(*   |M(n)| <= C n^(1/2 + e) by the Riemann hypothesis.)                     *)
(* - The kernel g(n) = (1/n^2) (1 - 1/n^2)^k. As 1 - v <= exp(-v),           *)
(*   (1 - v)^k <= exp(-k v) for v <= 1 (BD_POW_EXP). With v = 1/n^2 and      *)
(*   z = k / n^2,                                                            *)
(*       k g(n) = z (1 - v)^k <= z exp(-z) <= min(1, z)                      *)
(*   (BD_KERNEL_SIZE). As a function of a real u in the place of n the       *)
(*   kernel has the derivative, with v = 1/u^2,                              *)
(*       (2 / u) v (1 - v)^(k - 1) ((k + 1) v - 1),                          *)
(*   and for 0 <= v <= 1, with w = (k - 1) v, so that k v = w + v,           *)
(*       (w + v) (1 - v)^(k - 1) |w + 2v - 1| <= 6 min(1, w + v)             *)
(*   (BD_KERNEL_EXP, from (1 - v)^(k - 1) <= exp(-w) and the bounds          *)
(*   RZ_EXP_KERNEL of Extras/riesz_criterion.ml for exp(-w) times w, times   *)
(*   |w - 1| and times w |w - 1|). By the mean value theorem on the interval *)
(*   from n to n + 1 (REAL_DIFFERENTIABLE_BOUND), for k >= 1 and n >= 1,     *)
(*       k |g(n + 1) - g(n)| <= (12 / n) min(1, z)                           *)
(*   (BD_KERNEL_STEP).                                                       *)
(* - Powers of n. For 0 <= t <= 1, min(1, z) <= z^t = k^t n^(-2t)            *)
(*   (RZ_MIN_RPOW, RZ_RPOW_SCALE of Extras/riesz_criterion.ml). With         *)
(*   t = s / 2 this gives, for 1/2 < s <= 1,                                 *)
(*       |g(n)| <= k^((s - 2)/2) n^(-s),                                     *)
(*       |g(n + 1) - g(n)| <= 12 k^((s - 2)/2) n^(-s) / n                    *)
(*   (BD_KERNEL_DECAY).                                                      *)
(* - The bound. Let r = min(e, 1/4) and s = 1/2 + 2r, so that                *)
(*   (s - 2)/2 = -3/4 + r. The sums of the mu(n) g(n) over n <= N are at     *)
(*   most a constant times k^(-3/4 + r) in absolute value, for all N; they   *)
(*   are the partial sums of the series of BAEZ_DUARTE_MOBIUS, so its sum    *)
(*   c(k) is at most that (RZ_PARTIAL_SUMS_BOUND), and                       *)
(*   k^(-3/4 + r) <= k^(-3/4 + e) as k >= 1.                                 *)
(* The Riemann hypothesis is used for the bound of M(n) in RZ_MOBIUS_DECAY   *)
(* and nowhere else.                                                         *)
(*                                                                           *)
(* Lemmas:                                                                   *)
(*   BD_POW_EXP        (1 - v)^k <= exp(-k v) for v <= 1                     *)
(*   BD_KERNEL_SIZE    k g(n) <= min(1, k / n^2)                             *)
(*   BD_KERNEL_EXP     the bound for the derivative of the kernel, in the    *)
(*                     variables v and w                                     *)
(*   BD_KERNEL_STEP    the step of the kernel from n to n + 1                *)
(*   BD_KERNEL_DECAY   the kernel and its steps in powers of k and n         *)
(*                                                                           *)
(* Needs: Extras/riesz_criterion.ml (RZ_MOBIUS_DECAY, RZ_EXP_KERNEL,         *)
(* RZ_MIN_RPOW, RZ_RPOW_SCALE, RZ_PARTIAL_SUMS_BOUND), which reads           *)
(* Extras/riesz_series.ml and through it Extras/kfree_numbers.ml             *)
(* (KFREE_MOBIUS_SERIES). Of HOL Light, all in the load of these:            *)
(* Library/binomial.ml (binom, REAL_BINOMIAL_THEOREM),                       *)
(* Library/multiplicative.ml (mobius), Multivariate/transcendentals.ml       *)
(* (rpow, exp: RPOW_SUB, RPOW_POW, RPOW_ONE, RPOW_MONO_LE, REAL_EXP_LE_X,    *)
(* REAL_EXP_N), Multivariate/realanalysis.ml (real_sums,                     *)
(* REAL_SERIES_FINITE_SUM, REAL_SERIES_LMUL, REAL_SUMS_EQ,                   *)
(* REAL_DIFFERENTIABLE_BOUND, REAL_DIFF_TAC) and Multivariate/zeta.ml        *)
(* (riemann_zeta).                                                           *)
(* Priority: real.                                                           *)
(* ========================================================================= *)

type_invention_error := false;;
needs "Extras/riesz_criterion.ml";;
type_invention_error := false;;
needs "Library/binomial.ml";;
type_invention_error := false;;
needs "Library/multiplicative.ml";;
type_invention_error := false;;
needs "Multivariate/transcendentals.ml";;
type_invention_error := false;;
needs "Multivariate/realanalysis.ml";;
type_invention_error := false;;
needs "Multivariate/zeta.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* The identity. For each j <= k the series of the                           *)
(* (-1)^j binom(k,j) mu(n) / n^(2j + 2) over n has the sum                   *)
(* (-1)^j binom(k,j) / zeta(2j + 2) (KFREE_MOBIUS_SERIES, as 2j + 2 >= 2;    *)
(* REAL_SERIES_LMUL), so the series of the sums over j <= k of these terms   *)
(* has the sum c(k) (REAL_SERIES_FINITE_SUM). And that sum over j is the     *)
(* term (mu(n) / n^2) (1 - 1/n^2)^k: by REAL_BINOMIAL_THEOREM for            *)
(* (-(1/n^2) + 1)^k, with (-(1/n^2))^j = (-1)^j (1/n^2)^j and                *)
(* 1 / n^(2j + 2) = (1/n^2)^j (1/n^2).                                       *)
(* ------------------------------------------------------------------------- *)

let BAEZ_DUARTE_MOBIUS = prove
 (`!k. ((\n. mobius n / &n pow 2 * (&1 - inv(&n pow 2)) pow k) real_sums
        sum(0..k) (\j. --(&1) pow j * &(binom(k,j)) /
                       Re(riemann_zeta(Cx(&(2 * j + 2)))))) (from 1)`,
  GEN_TAC THEN
  MP_TAC(ISPECL
   [`\j n. (--(&1) pow j * &(binom(k,j))) * mobius n / &n pow (2 * j + 2)`;
    `\j. (--(&1) pow j * &(binom(k,j))) *
         inv(Re(riemann_zeta(Cx(&(2 * j + 2)))))`;
    `0..k`; `from 1`] REAL_SERIES_FINITE_SUM) THEN
  REWRITE_TAC[FINITE_NUMSEG] THEN ANTS_TAC THENL
   [X_GEN_TAC `j:num` THEN DISCH_TAC THEN MATCH_MP_TAC REAL_SERIES_LMUL THEN
    MATCH_MP_TAC KFREE_MOBIUS_SERIES THEN ARITH_TAC;
    ALL_TAC] THEN
  REWRITE_TAC[real_div; REAL_MUL_ASSOC] THEN
  MATCH_MP_TAC(REWRITE_RULE[IMP_CONJ] REAL_SUMS_EQ) THEN
  REWRITE_TAC[IN_FROM] THEN X_GEN_TAC `n:num` THEN DISCH_TAC THEN
  REWRITE_TAC[REAL_ARITH `&1 - x = --x + &1`; REAL_BINOMIAL_THEOREM;
              REAL_POW_ONE; REAL_MUL_RID; GSYM SUM_LMUL] THEN
  MATCH_MP_TAC SUM_EQ_NUMSEG THEN X_GEN_TAC `j:num` THEN STRIP_TAC THEN
  REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `(--inv(&n pow 2)) pow j = --(&1) pow j * inv(&n pow 2) pow j /\
    inv(&n pow (2 * j + 2)) = inv(&n pow 2) pow j * inv(&n pow 2)`
   (CONJUNCTS_THEN SUBST1_TAC)
  THENL
   [REWRITE_TAC[GSYM REAL_POW_MUL; GSYM REAL_NEG_MINUS1] THEN
    REWRITE_TAC[REAL_POW_ADD; GSYM REAL_POW_POW; REAL_INV_MUL;
                REAL_INV_POW];
    REAL_ARITH_TAC]);;

(* ------------------------------------------------------------------------- *)
(* The kernel g(n) = (1/n^2) (1 - 1/n^2)^k against min(1, k / n^2).          *)
(*                                                                           *)
(* BD_POW_EXP: for v <= 1, 0 <= 1 - v <= exp(-v) (REAL_EXP_LE_X), and        *)
(* the k-th powers are (1 - v)^k <= exp(-v)^k = exp(-k v) (REAL_EXP_N).      *)
(* BD_KERNEL_SIZE: let n >= 1, v = 1/n^2, so that 0 <= v <= 1, and           *)
(* z = k v >= 0. Then k g(n) = z (1 - v)^k <= z exp(-z), which is at most 1  *)
(* and at most z (RZ_EXP_KERNEL).                                            *)
(* ------------------------------------------------------------------------- *)

let BD_POW_EXP = prove
 (`!v k. v <= &1 ==> (&1 - v) pow k <= exp(--(&k * v))`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[REAL_ARITH `--(k * v) = k * --v`; REAL_EXP_N] THEN
  MATCH_MP_TAC REAL_POW_LE2 THEN
  MP_TAC(SPEC `--v` REAL_EXP_LE_X) THEN ASM_REAL_ARITH_TAC);;

let BD_KERNEL_SIZE = prove
 (`!k n. 1 <= n
         ==> &k * abs(inv(&n pow 2) * (&1 - inv(&n pow 2)) pow k)
             <= min (&1) (&k / &n pow 2)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[real_div] THEN
  SUBGOAL_THEN `&0 <= inv(&n pow 2) /\ inv(&n pow 2) <= &1` MP_TAC THENL
   [ASM_SIMP_TAC[REAL_LE_INV_EQ; REAL_LE_POW_2; REAL_INV_LE_1;
                 REAL_POW_LE_1; REAL_OF_NUM_LE];
    SPEC_TAC(`inv(&n pow 2)`,`v:real`) THEN GEN_TAC THEN STRIP_TAC] THEN
  MP_TAC(SPECL [`v:real`; `k:num`] BD_POW_EXP) THEN
  MP_TAC(SPEC `&k * v` RZ_EXP_KERNEL) THEN
  MP_TAC(SPECL [`&1 - v`; `k:num`] REAL_POW_LE) THEN
  MP_TAC(SPECL [`&k`; `v:real`] REAL_LE_MUL) THEN
  ASM_REWRITE_TAC[REAL_POS; REAL_SUB_LE] THEN
  MAP_EVERY ABBREV_TAC
   [`z = &k * v`; `e = exp(--z)`; `p = (&1 - v) pow k`] THEN
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `&k * abs(v * p) = z * p` SUBST1_TAC THENL
   [EXPAND_TAC "z" THEN REWRITE_TAC[REAL_ABS_MUL] THEN
    ASM_SIMP_TAC[REAL_ARITH `&0 <= x ==> abs x = x`; REAL_MUL_ASSOC];
    ALL_TAC] THEN
  MP_TAC(SPECL [`z:real`; `p:real`; `e:real`] REAL_LE_LMUL) THEN
  MP_TAC(SPECL [`z:real`; `e:real`; `&1`] REAL_LE_LMUL) THEN
  ASM_REAL_ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* The step of the kernel, by the mean value theorem.                        *)
(*                                                                           *)
(* BD_KERNEL_EXP: let 0 <= v <= 1, w >= 0 and 0 <= p <= exp(-w), and put     *)
(* E = exp(-w), a = |w - 1| and x = |w + 2v - 1| <= a + 2v. By               *)
(* RZ_EXP_KERNEL, E <= 1, w E <= 1, a E <= 1 and w a E <= 1. So              *)
(*   p x <= E (a + 2v) = a E + 2 v E <= 3,                                   *)
(*   w p x <= w a E + 2 v (w E) <= 1 + 2v <= 3,                              *)
(* and (w + v) p x is at most 3 (w + v) and at most 3 + 3v <= 6.             *)
(* BD_KERNEL_STEP: let k = m + 1. For u > 0 the function                     *)
(* g(u) = (1/u^2) (1 - 1/u^2)^(m + 1) has the derivative, with v = 1/u^2,    *)
(*   g'(u) = (2 / u) v (1 - v)^m (m v + 2v - 1).                             *)
(* Let n <= u <= n + 1, so that 0 <= v <= 1, 2 / u <= 2 / n and              *)
(* (m + 1) v <= z = (m + 1) / n^2. By BD_KERNEL_EXP with w = m v and         *)
(* p = (1 - v)^m <= exp(-w) (BD_POW_EXP),                                    *)
(*   (m + 1) |g'(u)| = (2 / u) (w + v) p |w + 2v - 1|                        *)
(*                  <= (2 / n) 6 min(1, w + v) <= (12 / n) min(1, z).        *)
(* So (m + 1) |g(n + 1) - g(n)| is at most this bound                        *)
(* (REAL_DIFFERENTIABLE_BOUND on the interval from n to n + 1).              *)
(* ------------------------------------------------------------------------- *)

let BD_KERNEL_EXP = prove
 (`!v w p. &0 <= v /\ v <= &1 /\ &0 <= w /\ &0 <= p /\ p <= exp(--w)
           ==> (w + v) * p * abs(w + &2 * v - &1) <= &6 * min (&1) (w + v)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPEC `w:real` RZ_EXP_KERNEL) THEN ASM_REWRITE_TAC[] THEN
  MAP_EVERY ABBREV_TAC
   [`e = exp(--w)`; `a = abs(w - &1)`; `x = abs(w + &2 * v - &1)`] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN `&0 <= x /\ x <= a + &2 * v /\ &0 <= e /\ &0 <= w + v`
  STRIP_ASSUME_TAC THENL
   [MAP_EVERY EXPAND_TAC ["a"; "x"] THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `p * x <= e * (a + &2 * v)` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_LE_MUL2 THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `w * p * x <= w * e * (a + &2 * v)` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `p * x <= &3 /\ w * p * x <= &3` STRIP_ASSUME_TAC THENL
   [MP_TAC(SPECL [`v:real`; `&1`; `e:real`; `&1`] REAL_LE_MUL2) THEN
    MP_TAC(SPECL [`v:real`; `w * e`; `&1`] REAL_LE_LMUL) THEN
    ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(SPECL [`w + v`; `p * x`; `&3`] REAL_LE_LMUL) THEN
  MP_TAC(SPECL [`v:real`; `p * x`; `&3`] REAL_LE_LMUL) THEN
  ASM_REAL_ARITH_TAC);;

let BD_KERNEL_STEP = prove
 (`!k n. 1 <= k /\ 1 <= n
         ==> &k * abs(inv(&(n + 1) pow 2) *
                      (&1 - inv(&(n + 1) pow 2)) pow k -
                      inv(&n pow 2) * (&1 - inv(&n pow 2)) pow k)
             <= &12 / &n * min (&1) (&k / &n pow 2)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2
   (X_CHOOSE_THEN `m:num` SUBST1_TAC o REWRITE_RULE[LE_EXISTS])
   ASSUME_TAC) THEN
  REWRITE_TAC[GSYM REAL_OF_NUM_ADD] THEN
  SUBGOAL_THEN `&0 < &n /\ &1 <= &n /\ &0 < &1 + &m` STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[REAL_OF_NUM_LT; REAL_OF_NUM_LE; LE_1] THEN
    MP_TAC(SPEC `m:num` REAL_POS) THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  GEN_REWRITE_TAC LAND_CONV [REAL_MUL_SYM] THEN
  ASM_SIMP_TAC[GSYM REAL_LE_RDIV_EQ] THEN
  MP_TAC(ISPECL
   [`\u. inv(u pow 2) * (&1 - inv(u pow 2)) pow (1 + m)`;
    `\u. &2 / u * inv(u pow 2) * (&1 - inv(u pow 2)) pow m *
         (&m * inv(u pow 2) + &2 * inv(u pow 2) - &1)`;
    `real_interval[&n,&n + &1]`;
    `(&12 / &n * min (&1) ((&1 + &m) / &n pow 2)) / (&1 + &m)`]
   REAL_DIFFERENTIABLE_BOUND) THEN
  REWRITE_TAC[IS_REALINTERVAL_INTERVAL; IN_REAL_INTERVAL] THEN
  ANTS_TAC THENL
   [X_GEN_TAC `u:real` THEN STRIP_TAC THEN
    SUBGOAL_THEN `&0 < u /\ &1 <= u` STRIP_ASSUME_TAC THENL
     [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    CONJ_TAC THENL
     [REAL_DIFF_TAC THEN
      REWRITE_TAC[ADD_SUB2; GSYM REAL_OF_NUM_ADD; REAL_POW_ADD] THEN
      CONV_TAC NUM_REDUCE_CONV THEN
      UNDISCH_TAC `&0 < u` THEN CONV_TAC REAL_FIELD;
      ALL_TAC] THEN
    ASM_SIMP_TAC[REAL_LE_RDIV_EQ] THEN
    SUBGOAL_THEN
     `&0 < &2 / u /\ &0 <= inv(u pow 2) /\ inv(u pow 2) <= &1 /\
      &2 / u <= &2 / &n /\
      (&1 + &m) * inv(u pow 2) <= (&1 + &m) / &n pow 2`
    STRIP_ASSUME_TAC THENL
     [ASM_SIMP_TAC[REAL_LT_DIV; REAL_ARITH `&0 < &2`; REAL_LE_INV_EQ;
                   REAL_LE_POW_2; REAL_INV_LE_1; REAL_POW_LE_1] THEN
      REWRITE_TAC[real_div] THEN CONJ_TAC THEN
      MATCH_MP_TAC REAL_LE_LMUL THEN
      ASM_SIMP_TAC[REAL_POS; REAL_LT_IMP_LE] THEN
      MATCH_MP_TAC REAL_LE_INV2 THEN
      ASM_SIMP_TAC[REAL_POW_LT; REAL_POW_LE2; REAL_LT_IMP_LE];
      ALL_TAC] THEN
    ABBREV_TAC `v = inv(u pow 2)` THEN
    MP_TAC(SPECL [`v:real`; `&m * v`; `(&1 - v) pow m`] BD_KERNEL_EXP) THEN
    MP_TAC(SPECL [`v:real`; `m:num`] BD_POW_EXP) THEN
    MP_TAC(SPECL [`&1 - v`; `m:num`] REAL_POW_LE) THEN
    MP_TAC(SPECL [`&m`; `v:real`] REAL_LE_MUL) THEN
    ASM_REWRITE_TAC[REAL_POS; REAL_SUB_LE] THEN
    DISCH_TAC THEN DISCH_TAC THEN DISCH_TAC THEN ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[REAL_ABS_MUL] THEN
    ASM_SIMP_TAC[REAL_ARITH `&0 < x ==> abs x = x`;
                 REAL_ARITH `&0 <= x ==> abs x = x`] THEN
    MAP_EVERY ABBREV_TAC
     [`p = (&1 - v) pow m`; `x = abs(&m * v + &2 * v - &1)`] THEN
    DISCH_TAC THEN
    MP_TAC(SPECL [`&2 / u`; `&2 / &n`; `(&m * v + v) * p * x`;
                  `&6 * min (&1) ((&1 + &m) / &n pow 2)`] REAL_LE_MUL2) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[REAL_LT_IMP_LE] THEN CONJ_TAC THENL
       [REPEAT(MATCH_MP_TAC REAL_LE_MUL THEN CONJ_TAC) THEN
        EXPAND_TAC "x" THEN ASM_REAL_ARITH_TAC;
        ASM_REAL_ARITH_TAC];
      REAL_ARITH_TAC];
    DISCH_THEN(MP_TAC o SPECL [`&n + &1`; `&n`]) THEN
    REWRITE_TAC[REAL_ARITH `abs((n + &1) - n) = &1`; REAL_MUL_RID] THEN
    DISCH_THEN MATCH_MP_TAC THEN REAL_ARITH_TAC]);;

(* ------------------------------------------------------------------------- *)
(* The kernel in powers of k and n. Let 1/2 < s <= 1, k >= 1, n >= 1 and     *)
(* z = k / n^2 > 0. As 0 <= s / 2 <= 1,                                      *)
(*   min(1, z) <= z^(s/2) = k^(s/2) n^(-s)                                   *)
(* (RZ_MIN_RPOW, RZ_RPOW_SCALE), and k^((s - 2)/2) = k^(s/2) / k (RPOW_SUB). *)
(* So BD_KERNEL_SIZE and BD_KERNEL_STEP, divided by k, are the two bounds,   *)
(* with the constant 12 for both. (The range 1/2 < s <= 1 is that of the     *)
(* theorem below; the proof uses 0 <= s / 2 <= 1 only.)                      *)
(* ------------------------------------------------------------------------- *)

let BD_KERNEL_DECAY = prove
 (`!s. &1 / &2 < s /\ s <= &1
       ==> ?C. !k n. 1 <= k /\ 1 <= n
                     ==> abs(inv(&n pow 2) * (&1 - inv(&n pow 2)) pow k)
                         <= C * &k rpow ((s - &2) / &2) * &n rpow (--s) /\
                         abs(inv(&(n + 1) pow 2) *
                             (&1 - inv(&(n + 1) pow 2)) pow k -
                             inv(&n pow 2) * (&1 - inv(&n pow 2)) pow k)
                         <= C * &k rpow ((s - &2) / &2) * &n rpow (--s) / &n`,
  X_GEN_TAC `s:real` THEN STRIP_TAC THEN EXISTS_TAC `&12` THEN
  MAP_EVERY X_GEN_TAC [`k:num`; `n:num`] THEN STRIP_TAC THEN
  SUBGOAL_THEN `&0 < &n /\ &0 < &k` STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[REAL_OF_NUM_LT; LE_1]; ALL_TAC] THEN
  MP_TAC(SPECL [`k:num`; `n:num`] BD_KERNEL_STEP) THEN
  MP_TAC(SPECL [`k:num`; `n:num`] BD_KERNEL_SIZE) THEN
  MP_TAC(SPECL [`&k / &n pow 2`; `s / &2`] RZ_MIN_RPOW) THEN
  ASM_SIMP_TAC[REAL_LT_DIV; REAL_POW_LT; RZ_RPOW_SCALE;
               REAL_ARITH `&2 * s / &2 = s`;
               REAL_ARITH `(s - &2) / &2 = s / &2 - &1`;
               RPOW_SUB; RPOW_POW; REAL_POW_1] THEN
  ANTS_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `&0 <= min (&1) (&k / &n pow 2)` MP_TAC THENL
   [MP_TAC(SPECL [`&k`; `&n pow 2`] REAL_LT_DIV) THEN
    ASM_SIMP_TAC[REAL_POW_LT] THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  SPEC_TAC(`min (&1) (&k / &n pow 2)`,`m:real`) THEN GEN_TAC THEN
  REPEAT STRIP_TAC THEN MATCH_MP_TAC REAL_LE_LCANCEL_IMP THEN
  EXISTS_TAC `&k` THEN
  ASM_SIMP_TAC[REAL_FIELD
   `&0 < k ==> k * &12 * a / k * b = &12 * a * b`] THEN
  MP_TAC(SPECL [`&12 / &n`; `m:real`; `&k rpow (s / &2) * &n rpow (--s)`]
    REAL_LE_LMUL) THEN
  ASM_SIMP_TAC[REAL_LE_DIV; REAL_POS] THEN ASM_REAL_ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* The theorem. Let r = min(e, 1/4) and s = 1/2 + 2r, so that                *)
(* 1/2 < s <= 1 and (s - 2)/2 = -3/4 + r; let A be the constant of           *)
(* RZ_MOBIUS_DECAY and B that of BD_KERNEL_DECAY for s; B >= 0 by its bound  *)
(* at k = n = 1. For k >= 1 the kernel g(n) = (1/n^2) (1 - 1/n^2)^k has      *)
(* |g(n)| <= B k^(-3/4 + r) n^(-s) and                                       *)
(* |g(n + 1) - g(n)| <= B k^(-3/4 + r) n^(-s) / n, so the sums of the        *)
(* mu(n) g(n) over n <= N are at most A (B + B) k^(-3/4 + r) in absolute     *)
(* value. They are the partial sums of the series of BAEZ_DUARTE_MOBIUS, so  *)
(* its sum is at most that (RZ_PARTIAL_SUMS_BOUND), and                      *)
(* k^(-3/4 + r) <= k^(-3/4 + e) (RPOW_MONO_LE).                              *)
(* ------------------------------------------------------------------------- *)

let BAEZ_DUARTE_BOUND = prove
 (`!e. &0 < e
       ==> ?C. !k. 1 <= k
                   ==> abs(sum(0..k) (\j. --(&1) pow j * &(binom(k,j)) /
                                          Re(riemann_zeta(Cx(&(2 * j + 2))))))
                       <= C * &k rpow (--(&3 / &4) + e)`,
  X_GEN_TAC `e:real` THEN DISCH_TAC THEN
  ABBREV_TAC `r = min e (&1 / &4)` THEN
  SUBGOAL_THEN `&0 < r /\ r <= e /\ r <= &1 / &4` STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "r" THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  MP_TAC(SPEC `&1 / &2 + &2 * r` RZ_MOBIUS_DECAY) THEN
  ANTS_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `A:real` STRIP_ASSUME_TAC) THEN
  MP_TAC(SPEC `&1 / &2 + &2 * r` BD_KERNEL_DECAY) THEN
  ANTS_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  REWRITE_TAC[REAL_ARITH
   `((&1 / &2 + &2 * r) - &2) / &2 = --(&3 / &4) + r`] THEN
  DISCH_THEN(X_CHOOSE_TAC `B:real`) THEN
  SUBGOAL_THEN `&0 <= B` ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o SPECL [`1`; `1`]) THEN
    REWRITE_TAC[LE_REFL; RPOW_ONE; REAL_MUL_RID] THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  EXISTS_TAC `A * (B + B)` THEN X_GEN_TAC `k:num` THEN DISCH_TAC THEN
  TRANS_TAC REAL_LE_TRANS
   `A * (B * &k rpow (--(&3 / &4) + r) + B * &k rpow (--(&3 / &4) + r))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC RZ_PARTIAL_SUMS_BOUND THEN
    EXISTS_TAC `\n. mobius n * inv(&n pow 2) * (&1 - inv(&n pow 2)) pow k` THEN
    CONJ_TAC THENL
     [MP_TAC(SPEC `k:num` BAEZ_DUARTE_MOBIUS) THEN
      REWRITE_TAC[real_div; REAL_MUL_ASSOC];
      X_GEN_TAC `N:num` THEN
      FIRST_X_ASSUM(MP_TAC o SPECL
       [`\n. inv(&n pow 2) * (&1 - inv(&n pow 2)) pow k`;
        `B * &k rpow (--(&3 / &4) + r)`; `B * &k rpow (--(&3 / &4) + r)`;
        `N:num`]) THEN
      REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
      X_GEN_TAC `n:num` THEN DISCH_TAC THEN
      FIRST_X_ASSUM(MP_TAC o SPECL [`k:num`; `n:num`]) THEN
      ASM_REWRITE_TAC[REAL_MUL_ASSOC]];
    REWRITE_TAC[REAL_ARITH `A * (B * x + B * x) = (A * (B + B)) * x`] THEN
    MATCH_MP_TAC REAL_LE_LMUL THEN CONJ_TAC THENL
     [MATCH_MP_TAC REAL_LE_MUL THEN ASM_REAL_ARITH_TAC;
      MATCH_MP_TAC RPOW_MONO_LE THEN ASM_REWRITE_TAC[REAL_OF_NUM_LE] THEN
      ASM_REAL_ARITH_TAC]]);;

prioritize_real();;
prioritize_num();;
