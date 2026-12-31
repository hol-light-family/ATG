(* ========================================================================= *)
(* The squarefree numbers under the Riemann hypothesis: the number of the    *)
(* squarefree numbers up to x is 6 x / pi^2 + O(x^(2/5 + e)), and the number *)
(* of the k-free numbers up to x is x / zeta(k) + O(x^(2/(2k+1) + e)), for   *)
(* every e > 0.                                                              *)
(*                                                                           *)
(*   SQUAREFREE_COUNT                                                        *)
(*     |- !e. &0 < e                                                         *)
(*            ==> ?C. !x. &1 <= x                                            *)
(*                        ==> abs(&(CARD {n | squarefree n /\ &n <= x}) -    *)
(*                                &6 / pi pow 2 * x)                         *)
(*                            <= C * x rpow (&2 / &5 + e)                    *)
(*                                                                           *)
(*   KFREE_COUNT                                                             *)
(*     |- !k e. 2 <= k /\ &0 < e                                             *)
(*              ==> ?C. !x. &1 <= x                                          *)
(*                          ==> abs(&(CARD {n | 1 <= n /\ &n <= x /\         *)
(*                                              (!m. m EXP k divides n       *)
(*                                                   ==> m = 1)}) -          *)
(*                                  x / Re(riemann_zeta(Cx(&k))))            *)
(*                              <= C * x rpow (&2 / (&2 * &k + &1) + e)      *)
(*                                                                           *)
(* In the usual notation: a natural number n >= 1 is squarefree if no square *)
(* m^2 with m > 1 divides it, and k-free if no k-th power m^k with m > 1     *)
(* does. Let Q_k(x) be the number of the k-free numbers n <= x, so that      *)
(* Q_2(x) is the number of the squarefree numbers up to x. For every k >= 2  *)
(* and every e > 0 there is a constant C with                                *)
(*                                                                           *)
(*   |Q_k(x) - x / zeta(k)| <= C x^(2/(2k+1) + e)      for all real x >= 1,  *)
(*                                                                           *)
(* and for k = 2, where zeta(2) = pi^2 / 6:                                  *)
(*                                                                           *)
(*   |Q_2(x) - 6 x / pi^2| <= C x^(2/5 + e)            for all real x >= 1.  *)
(*                                                                           *)
(* (Of the numbers up to 100, 61 are squarefree, and 600 / pi^2 = 60.79..)   *)
(*                                                                           *)
(* Without any hypothesis the difference is O(x^(1/k)), for the squarefree   *)
(* numbers O(sqrt x): KFREE_COUNT_ELEMENTARY and SQUAREFREE_COUNT_ELEMENTARY *)
(* of Extras/kfree_numbers.ml, the file on which this one stands. The        *)
(* exponents 2/(2k+1) and 2/5 are consequences of the Riemann hypothesis:    *)
(* they come from the bound M(x) = O(x^(1/2 + e)) for the Mertens function   *)
(* (MERTENS_FUNCTION_BOUND of Extras/mertens_function.ml, with the sources   *)
(* there), and they are A. Axer's, of 1911 (Sitzungsberichte der Akademie    *)
(* der Wissenschaften in Wien 120). The Riemann hypothesis is the theorem    *)
(* RH_MAIN_RIEMANN_HYPOTHESIS of RH/riemann_hypothesis.ml, so the statements *)
(* have no hypothesis. (Under the same hypothesis H. L. Montgomery and       *)
(* R. C. Vaughan, 1981, and others after them have lowered the exponents,    *)
(* with tools that are not used here.)                                       *)
(*                                                                           *)
(* In the statements:                                                        *)
(*                                                                           *)
(* - squarefree (Library/pocklington.ml of HOL Light): squarefree n says     *)
(*   that m EXP 2 divides n for m = 1 only, so that 0 is not squarefree and  *)
(*   1 is. The k-free numbers are written out in the same way, with 1 <= n   *)
(*   beside it, as every m EXP k divides 0.                                  *)
(* - CARD s is the number of the elements of the finite set s, and & embeds  *)
(*   the natural numbers in the real numbers: {n | squarefree n /\ &n <= x}  *)
(*   is the set of the squarefree numbers up to the real number x.           *)
(* - riemann_zeta is the zeta function of Multivariate/zeta.ml, and Cx       *)
(*   embeds the real numbers in the complex numbers. For a natural number    *)
(*   k >= 2 the value zeta(k) is real and at least 1 (REAL_RIEMANN_ZETA and  *)
(*   RIEMANN_ZETA_NUM_GE_1 there), and Re(riemann_zeta(Cx(&k))) is that real *)
(*   number; zeta(2) = pi^2 / 6 is RIEMANN_ZETA_2 of                         *)
(*   Multivariate/zeta_functional_equation.ml.                               *)
(* - x rpow y is x^y for real x > 0 and y (Multivariate/transcendentals.ml). *)
(*   The constant C depends on k and e only.                                 *)
(* - The hypothesis 1 <= x: there is no k-free number below 1, and           *)
(*   x / zeta(k) is not O(x^c) as x tends to 0 when c > 1.                   *)
(*                                                                           *)
(* Two statements on the way, with mu the Moebius function (mobius of        *)
(* Library/multiplicative.ml, with real values) and [u] the integer part of  *)
(* u (floor of Library/floor.ml):                                            *)
(*                                                                           *)
(*   KFREE_MOBIUS_TAIL                                                       *)
(*     |- !k e. 2 <= k /\ &0 < e                                             *)
(*              ==> ?C. !y. &1 <= y                                          *)
(*                          ==> abs(sum {d | 1 <= d /\ &d <= y}              *)
(*                                      (\d. mobius d / &d pow k) -          *)
(*                                  inv(Re(riemann_zeta(Cx(&k)))))           *)
(*                              <= C * y rpow (&1 / &2 + e - &k)             *)
(*                                                                           *)
(*   KFREE_LARGE_DIVISORS                                                    *)
(*     |- !k e. 2 <= k /\ &0 < e /\ e <= &1 / &2                             *)
(*              ==> ?C. !x y. &1 <= y /\ y pow k <= x                        *)
(*                            ==> abs(sum {d | y < &d /\ &d pow k <= x}      *)
(*                                        (\d. mobius d *                    *)
(*                                             floor(x / &d pow k)))         *)
(*                                <= C * x * y rpow (&1 / &2 + e - &k)       *)
(*                                                                           *)
(* The first: the sum of mu(d) / d^k over the d <= y differs from            *)
(* 1 / zeta(k) by O(y^(1/2 + e - k)). The second: the sum of mu(d) [x / d^k] *)
(* over the d > y with d^k <= x is O(x y^(1/2 + e - k)).                     *)
(*                                                                           *)
(* The route is the classical one. M(u) is the Mertens function, the sum of  *)
(* mu(d) over the d <= u.                                                    *)
(* - The count as a sum. Q_k(x) is the sum of mu(d) [x / d^k] over the       *)
(*   d >= 1 with d^k <= x (KFREE_COUNT_MOBIUS of Extras/kfree_numbers.ml; no *)
(*   hypothesis). The sum is cut at a real number y with 1 <= y and          *)
(*   y^k <= x.                                                               *)
(* - The small d. The number [x / d^k] differs from x / d^k by less than 1,  *)
(*   |mu(d)| <= 1, and there are at most y numbers d <= y. So the sum of     *)
(*   mu(d) [x / d^k] over the d <= y differs from x times the sum of         *)
(*   mu(d) / d^k over the d <= y by at most y (KFREE_FLOOR_SUM of            *)
(*   Extras/kfree_numbers.ml; no hypothesis).                                *)
(* - The sum of mu(d) / d^k. Let r = min(e, 1/2), and let                    *)
(*   |M(n)| <= C n^(1/2 + r) for all n (MERTENS_FUNCTION_BOUND_NUM). Partial *)
(*   summation, in the form MF_PARTIAL_SUMS of Extras/mobius_series.ml with  *)
(*   the exponents 1/2 + r < k, gives a constant K such that the sum of      *)
(*   mu(d) / d^k over the d with N < d <= M is at most                       *)
(*   K (N + 1)^(1/2 + r - k) in absolute value. The whole series has the sum *)
(*   1 / zeta(k) (DIRICHLET_SERIES_MOBIUS of Multivariate/zeta.ml; in real   *)
(*   numbers KFREE_MOBIUS_SERIES of Extras/kfree_numbers.ml), so the sum     *)
(*   over the d <= N differs from 1 / zeta(k) by at most the same            *)
(*   (KFREE_MOBIUS_SERIES_BLOCK there). For N the integer part of y, as      *)
(*   y < N + 1 and r <= e, this is at most K y^(1/2 + e - k):                *)
(*   KFREE_MOBIUS_TAIL.                                                      *)
(* - The large d. The number [x / d^k] is the number of the m >= 1 with      *)
(*   m d^k <= x. With the order of the two summations changed                *)
(*   (SUM_SUM_RESTRICT), the sum of mu(d) [x / d^k] over the d > y with      *)
(*   d^k <= x is the sum over the m >= 1 with m y^k <= x of the sum of mu(d) *)
(*   over the d > y with d^k <= x / m. Let z = x / y^k, so that z >= 1 and   *)
(*   the m are those up to z. The inner sum is M(w) - M(y) with              *)
(*   w = (x / m)^(1/k) = y (z / m)^(1/k) >= y, and with the constant C of    *)
(*   MERTENS_FUNCTION_BOUND it is at most                                    *)
(*       2 C w^(1/2 + e) = 2 C y^(1/2 + e) (z / m)^((1/2 + e) / k)           *)
(*                      <= 2 C y^(1/2 + e) sqrt(z / m),                      *)
(*   as z / m >= 1 and (1/2 + e) / k <= 1/2 for e <= 1/2 and k >= 2          *)
(*   (KFREE_MERTENS_ROOTS). The sum of 1 / sqrt m over the m <= z is at most *)
(*   2 sqrt z (KFREE_SUM_INV_SQRT), so the whole sum is at most              *)
(*   4 C y^(1/2 + e) z = 4 C x y^(1/2 + e - k): KFREE_LARGE_DIVISORS.        *)
(* - The choice of y. Let r = min(e, 1/2) and y = x^(2/(2k+1)). Then         *)
(*   1 <= y, y^k <= x, y <= x^(2/(2k+1) + e), and                            *)
(*       x y^(1/2 + r - k) = x^((2 + 2 r)/(2k+1)) <= x^(2/(2k+1) + e).       *)
(*   With the constants C1 of KFREE_MOBIUS_TAIL and C2 of                    *)
(*   KFREE_LARGE_DIVISORS for r, the three parts give                        *)
(*       |Q_k(x) - x / zeta(k)| <= (|C1| + |C2| + 1) x^(2/(2k+1) + e),       *)
(*   which is KFREE_COUNT.                                                   *)
(* - The squarefree numbers are the case k = 2, in the notation of the       *)
(*   library (SQUAREFREE_KFREE_RANGE and SQUAREFREE_ZETA_2 of                *)
(*   Extras/kfree_numbers.ml): SQUAREFREE_COUNT.                             *)
(* The Riemann hypothesis is used through MERTENS_FUNCTION_BOUND and         *)
(* MERTENS_FUNCTION_BOUND_NUM, and nowhere else.                             *)
(*                                                                           *)
(* Lemmas:                                                                   *)
(*   KFREE_SUM_INV_SQRT      1 / sqrt 1 + ... + 1 / sqrt N <= 2 sqrt N       *)
(*   KFREE_MERTENS_ROOTS     the sum of mu(d) over the d > y with            *)
(*                           d^k <= y^k v is at most C y^(1/2 + e) sqrt v    *)
(*   KFREE_FINITE_LARGE      there are finitely many d > y with d^k <= x     *)
(*                                                                           *)
(* Needs: Extras/mertens_function.ml (MERTENS_FUNCTION_BOUND,                *)
(* MERTENS_FUNCTION_BOUND_NUM), Extras/mobius_series.ml (MF_PARTIAL_SUMS)    *)
(* and Extras/kfree_numbers.ml (KFREE_COUNT_MOBIUS, KFREE_FLOOR_SUM,         *)
(* KFREE_RANGE_NUMSEG, KFREE_MOBIUS_SERIES_BLOCK, SQUAREFREE_KFREE_RANGE,    *)
(* SQUAREFREE_ZETA_2). Of HOL Light: Sieve/nt.ml (FINITE_NUM_RANGE_LE,       *)
(* FINITE_NUM_INTERVAL), Library/floor.ml (floor, FLOOR),                    *)
(* Library/multiplicative.ml (mobius), Multivariate/transcendentals.ml (rpow *)
(* and its laws; root with REAL_LE_ROOT, REAL_ROOT_MUL, REAL_ROOT_POW,       *)
(* REAL_ROOT_RPOW; CPOW_N) and Multivariate/zeta.ml (riemann_zeta), with the *)
(* sums over finite sets (SUM_SUM_RESTRICT) and sqrt of the core. The files  *)
(* of HOL Light are all read by the load of Extras/mertens_function.ml,      *)
(* which is needed first: it reads the proof of the Riemann hypothesis.      *)
(* Extras/kfree_numbers.ml reads no file of the repository and is needed     *)
(* last.                                                                     *)
(* Priority: real.                                                           *)
(* ========================================================================= *)

type_invention_error := false;;
needs "Extras/mertens_function.ml";;
type_invention_error := false;;
needs "Extras/mobius_series.ml";;
type_invention_error := false;;
needs "Library/floor.ml";;
type_invention_error := false;;
needs "Library/multiplicative.ml";;
type_invention_error := false;;
needs "Multivariate/transcendentals.ml";;
type_invention_error := false;;
needs "Multivariate/zeta.ml";;
type_invention_error := false;;
needs "Sieve/nt.ml";;
type_invention_error := false;;
needs "Extras/kfree_numbers.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* KFREE_MOBIUS_TAIL: the sum of mu(d) / d^k over the d <= y differs from    *)
(* 1 / zeta(k) by at most K y^(1/2 + e - k), with a constant K. Let          *)
(* r = min(e, 1/2), so that 1/2 + r <= 1 < k, and |M(n)| <= C n^(1/2 + r)    *)
(* for all n (MERTENS_FUNCTION_BOUND_NUM). MF_PARTIAL_SUMS for a = mu and    *)
(* the exponents 1/2 + r and k gives K >= 0 such that the sum of mu(d) / d^k *)
(* over N < d <= M is at most K (N + 1)^(-(k - (1/2 + r))) in absolute       *)
(* value; there d^k is written Cx(&d) cpow Cx(&k), which is Cx(&d) pow k     *)
(* (CPOW_N; both are 0 for d = 0, as k is not 0). By                         *)
(* KFREE_MOBIUS_SERIES_BLOCK the sum over the d <= N differs from            *)
(* 1 / zeta(k) by at most the same. Let N be the integer part of y           *)
(* (KFREE_RANGE_NUMSEG): the d <= y are those of 1..N, and y < N + 1, so     *)
(* (N + 1)^(-(k - (1/2 + r))) <= y^(-(k - (1/2 + r))) <= y^(1/2 + e - k), as *)
(* y >= 1 and r <= e.                                                        *)
(* ------------------------------------------------------------------------- *)

let KFREE_MOBIUS_TAIL = prove
 (`!k e. 2 <= k /\ &0 < e
         ==> ?C. !y. &1 <= y
                     ==> abs(sum {d | 1 <= d /\ &d <= y}
                                 (\d. mobius d / &d pow k) -
                             inv(Re(riemann_zeta(Cx(&k)))))
                         <= C * y rpow (&1 / &2 + e - &k)`,
  REPEAT STRIP_TAC THEN
  ABBREV_TAC `r = min e (&1 / &2)` THEN
  SUBGOAL_THEN `&0 < r /\ r <= e /\ r <= &1 / &2 /\ &2 <= &k`
  STRIP_ASSUME_TAC THENL
   [ASM_REWRITE_TAC[REAL_OF_NUM_LE] THEN EXPAND_TAC "r" THEN
    ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(SPEC `r:real` MERTENS_FUNCTION_BOUND_NUM) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_TAC `C:real`) THEN
  MP_TAC(ISPECL [`\n. Cx(mobius n)`; `C:real`; `&1 / &2 + r`; `&k`]
        MF_PARTIAL_SUMS) THEN
  ASM_REWRITE_TAC[VSUM_CX; COMPLEX_NORM_CX] THEN
  ANTS_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `!z. z cpow Cx(&k) = z pow k` (fun th -> REWRITE_TAC[th]) THENL
   [GEN_TAC THEN REWRITE_TAC[CPOW_N] THEN COND_CASES_TAC THEN
    ASM_SIMP_TAC[COMPLEX_POW_ZERO; ARITH_RULE `2 <= k ==> ~(k = 0)`];
    ALL_TAC] THEN
  REWRITE_TAC[GSYM CX_POW; GSYM CX_DIV; VSUM_CX; COMPLEX_NORM_CX] THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `K:real` THEN STRIP_TAC THEN
  X_GEN_TAC `y:real` THEN DISCH_TAC THEN
  MP_TAC(SPEC `y:real` KFREE_RANGE_NUMSEG) THEN
  ANTS_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `N:num`
   (CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC)) THEN
  MP_TAC(SPEC `y:real` FLOOR) THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  TRANS_TAC REAL_LE_TRANS `K * &(N + 1) rpow (--(&k - (&1 / &2 + r)))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC KFREE_MOBIUS_SERIES_BLOCK THEN ASM_SIMP_TAC[];
    MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REWRITE_TAC[] THEN
    TRANS_TAC REAL_LE_TRANS `y rpow (--(&k - (&1 / &2 + r)))` THEN
    CONJ_TAC THENL
     [REWRITE_TAC[RPOW_NEG] THEN MATCH_MP_TAC REAL_LE_INV2 THEN
      CONJ_TAC THENL
       [MATCH_MP_TAC RPOW_POS_LT;
        MATCH_MP_TAC RPOW_LE2 THEN REWRITE_TAC[GSYM REAL_OF_NUM_ADD]];
      MATCH_MP_TAC RPOW_MONO_LE] THEN
    ASM_REAL_ARITH_TAC]);;

(* ------------------------------------------------------------------------- *)
(* KFREE_SUM_INV_SQRT: 1 / sqrt 1 + ... + 1 / sqrt N <= 2 sqrt N, by         *)
(* induction on N. With a = sqrt N and b = sqrt(N + 1) the step is           *)
(* 1 / b <= 2 (b - a), that is, 1 <= 2 b (b - a); as b^2 = a^2 + 1, the      *)
(* difference of the two sides is (b - a)^2.                                 *)
(* ------------------------------------------------------------------------- *)

let KFREE_SUM_INV_SQRT = prove
 (`!N. sum(1..N) (\m. inv(sqrt(&m))) <= &2 * sqrt(&N)`,
  INDUCT_TAC THEN
  REWRITE_TAC[SUM_CLAUSES_NUMSEG; ARITH; SQRT_0; REAL_MUL_RZERO;
              REAL_LE_REFL] THEN
  REWRITE_TAC[ARITH_RULE `1 <= SUC N`; GSYM REAL_OF_NUM_SUC] THEN
  FIRST_X_ASSUM MP_TAC THEN
  MATCH_MP_TAC(REAL_ARITH
   `i <= &2 * (b - a) ==> s <= &2 * a ==> s + i <= &2 * b`) THEN
  MP_TAC(SPEC `&N` SQRT_WORKS) THEN MP_TAC(SPEC `&N + &1` SQRT_WORKS) THEN
  MP_TAC(SPEC `&N + &1` SQRT_POS_LT) THEN
  MP_TAC(SPEC `sqrt(&N + &1) - sqrt(&N)` REAL_LE_POW_2) THEN
  SIMP_TAC[REAL_POS; REAL_ARITH `&0 <= n ==> &0 < n + &1 /\ &0 <= n + &1`] THEN
  REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[REAL_ARITH `inv x = &1 / x`; REAL_LE_LDIV_EQ] THEN
  ASM_REAL_ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* KFREE_MERTENS_ROOTS: for k >= 2, y >= 1, v >= 1 and 0 < e <= 1/2 the sum  *)
(* of mu(d) over the d > y with d^k <= y^k v is at most                      *)
(* C y^(1/2 + e) sqrt v in absolute value, with C = 2 C0, where C0 is the    *)
(* constant of MERTENS_FUNCTION_BOUND for e; it is not negative, by x = 1.   *)
(* Let w = y v^(1/k), which is the k-th root of y^k v (REAL_ROOT_MUL,        *)
(* REAL_ROOT_POW, REAL_ROOT_RPOW); then d^k <= y^k v says d <= w             *)
(* (REAL_LE_ROOT), and y <= w as v^(1/k) >= 1. So the d in question are      *)
(* those up to w without those up to y, and the sum is M(w) - M(y)           *)
(* (SUM_DIFF), at most C0 w^(1/2 + e) + C0 y^(1/2 + e) <= 2 C0 w^(1/2 + e).  *)
(* And w^(1/2 + e) = y^(1/2 + e) v^((1/2 + e) / k) <= y^(1/2 + e) sqrt v,    *)
(* since v >= 1 and (1/2 + e) / k <= 1/2.                                    *)
(* ------------------------------------------------------------------------- *)

let KFREE_MERTENS_ROOTS = prove
 (`!e. &0 < e /\ e <= &1 / &2
       ==> ?C. &0 <= C /\
               !k y v. 2 <= k /\ &1 <= y /\ &1 <= v
                       ==> abs(sum {d | y < &d /\ &d pow k <= y pow k * v}
                                   mobius)
                           <= C * y rpow (&1 / &2 + e) * sqrt v`,
  X_GEN_TAC `e:real` THEN STRIP_TAC THEN
  FIRST_ASSUM(X_CHOOSE_TAC `C:real` o MATCH_MP MERTENS_FUNCTION_BOUND) THEN
  SUBGOAL_THEN `&0 <= C` ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o SPEC `&1`) THEN
    REWRITE_TAC[RPOW_ONE; REAL_LE_REFL] THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  EXISTS_TAC `&2 * C` THEN
  CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `~(k = 0) /\ &2 <= &k /\ &0 <= y /\ &0 <= v`
  STRIP_ASSUME_TAC THENL
   [ASM_REWRITE_TAC[REAL_OF_NUM_LE] THEN
    CONJ_TAC THENL [ASM_ARITH_TAC; ASM_REAL_ARITH_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN `!d. &d pow k <= y pow k * v <=> &d <= y * v rpow inv(&k)`
   (fun th -> REWRITE_TAC[th]) THENL
   [GEN_TAC THEN
    SUBGOAL_THEN `y * v rpow inv(&k) = root k (y pow k * v)` SUBST1_TAC THENL
     [ASM_SIMP_TAC[REAL_ROOT_MUL; REAL_ROOT_POW; REAL_ROOT_RPOW];
      ASM_SIMP_TAC[REAL_LE_ROOT; REAL_POS]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `&1 <= v rpow inv(&k) /\
    v rpow (inv(&k) * (&1 / &2 + e)) <= sqrt v`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [MP_TAC(SPECL [`&1`; `v:real`; `inv(&k)`] RPOW_LE2) THEN
      ASM_REWRITE_TAC[RPOW_ONE; REAL_LE_INV_EQ; REAL_POS];
      ASM_SIMP_TAC[GSYM RPOW_SQRT] THEN MATCH_MP_TAC RPOW_MONO_LE THEN
      ASM_REWRITE_TAC[] THEN
      TRANS_TAC REAL_LE_TRANS `inv(&2) * &1` THEN
      CONJ_TAC THENL [ALL_TAC; CONV_TAC REAL_RAT_REDUCE_CONV] THEN
      MATCH_MP_TAC REAL_LE_MUL2 THEN
      REWRITE_TAC[REAL_LE_INV_EQ; REAL_POS] THEN
      CONJ_TAC THENL [MATCH_MP_TAC REAL_LE_INV2; ALL_TAC] THEN
      ASM_REAL_ARITH_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `y <= y * v rpow inv(&k) /\
    (y * v rpow inv(&k)) rpow (&1 / &2 + e)
    <= y rpow (&1 / &2 + e) * sqrt v`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [GEN_REWRITE_TAC LAND_CONV [GSYM REAL_MUL_RID] THEN
      MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REWRITE_TAC[];
      ASM_SIMP_TAC[RPOW_MUL; RPOW_RPOW] THEN MATCH_MP_TAC REAL_LE_LMUL THEN
      ASM_SIMP_TAC[RPOW_POS_LE]];
    ALL_TAC] THEN
  ABBREV_TAC `w = y * v rpow inv(&k)` THEN
  SUBGOAL_THEN
   `{d | y < &d /\ &d <= w} =
    {n | 1 <= n /\ &n <= w} DIFF {n | 1 <= n /\ &n <= y}`
  SUBST1_TAC THENL
   [REWRITE_TAC[EXTENSION; IN_DIFF; IN_ELIM_THM; GSYM REAL_OF_NUM_LE] THEN
    GEN_TAC THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  W(MP_TAC o PART_MATCH (lhand o rand) SUM_DIFF o rand o lhand o snd) THEN
  REWRITE_TAC[FINITE_NUM_RANGE_LE; SUBSET; IN_ELIM_THM] THEN
  ANTS_TAC THENL [ASM_MESON_TAC[REAL_LE_TRANS]; DISCH_THEN SUBST1_TAC] THEN
  FIRST_X_ASSUM(fun th ->
    MP_TAC(SPEC `w:real` th) THEN MP_TAC(SPEC `y:real` th)) THEN
  SUBGOAL_THEN
   `C * y rpow (&1 / &2 + e) <= C * y rpow (&1 / &2 + e) * sqrt v /\
    C * w rpow (&1 / &2 + e) <= C * y rpow (&1 / &2 + e) * sqrt v`
  MP_TAC THENL
   [CONJ_TAC THEN MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REWRITE_TAC[] THEN
    TRANS_TAC REAL_LE_TRANS `w rpow (&1 / &2 + e)` THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC RPOW_LE2 THEN ASM_REAL_ARITH_TAC;
    ASM_REAL_ARITH_TAC]);;

(* ------------------------------------------------------------------------- *)
(* KFREE_FINITE_LARGE: for k other than 0 there are finitely many d > y      *)
(* with d^k <= x. They are the d with y < d <= the k-th root of x            *)
(* (REAL_LE_ROOT, FINITE_NUM_INTERVAL of Sieve/nt.ml).                       *)
(* ------------------------------------------------------------------------- *)

let KFREE_FINITE_LARGE = prove
 (`!k x y. ~(k = 0) ==> FINITE {d | y < &d /\ &d pow k <= x}`,
  SIMP_TAC[GSYM REAL_LE_ROOT; REAL_POS; FINITE_NUM_INTERVAL]);;

(* ------------------------------------------------------------------------- *)
(* KFREE_LARGE_DIVISORS: the sum of mu(d) [x / d^k] over the d > y with      *)
(* d^k <= x is at most 2 C x y^(1/2 + e - k) in absolute value, with the     *)
(* constant C of KFREE_MERTENS_ROOTS. Write x = y^k z, so that z >= 1, and   *)
(* let N be the integer part of z (KFREE_RANGE_NUMSEG): the m >= 1 with      *)
(* m <= z are those of 1..N.                                                 *)
(* The exchange. For a d > y with d^k <= x the number [x / d^k] is the       *)
(* number of the m >= 1 with m <= x / d^k (KFREE_RANGE_NUMSEG again), that   *)
(* is, of the m in 1..N with m d^k <= x, since d^k >= y^k. So the sum is     *)
(* the sum over these d of the sum of mu(d) over the m in 1..N with          *)
(* m d^k <= x, and by SUM_SUM_RESTRICT it is the sum over the m in 1..N of   *)
(* the sum of mu(d) over the d > y with d^k <= x and m d^k <= x, that is,    *)
(* with d^k <= y^k (z / m).                                                  *)
(* The bound. For m in 1..N we have z / m >= 1, so the inner sum is at most  *)
(* C y^(1/2 + e) sqrt z / sqrt m (KFREE_MERTENS_ROOTS with v = z / m). The   *)
(* sum of 1 / sqrt m over 1..N is at most 2 sqrt N <= 2 sqrt z               *)
(* (KFREE_SUM_INV_SQRT), and sqrt z sqrt z = z. So the whole is at most      *)
(* 2 C y^(1/2 + e) z, and y^k z y^(1/2 + e - k) = y^(1/2 + e) z (RPOW_SUB).  *)
(* ------------------------------------------------------------------------- *)

let KFREE_LARGE_DIVISORS = prove
 (`!k e. 2 <= k /\ &0 < e /\ e <= &1 / &2
         ==> ?C. !x y. &1 <= y /\ y pow k <= x
                       ==> abs(sum {d | y < &d /\ &d pow k <= x}
                                   (\d. mobius d * floor(x / &d pow k)))
                           <= C * x * y rpow (&1 / &2 + e - &k)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPEC `e:real` KFREE_MERTENS_ROOTS) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `C:real` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `&2 * C` THEN
  MAP_EVERY X_GEN_TAC [`x:real`; `y:real`] THEN STRIP_TAC THEN
  SUBGOAL_THEN `&0 < y /\ &0 < y pow k /\ ~(k = 0)` STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[REAL_POW_LT; REAL_ARITH `&1 <= y ==> &0 < y`] THEN
    ASM_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `?z. &1 <= z /\ x = y pow k * z`
   (X_CHOOSE_THEN `z:real` (CONJUNCTS_THEN2 ASSUME_TAC SUBST_ALL_TAC)) THENL
   [EXISTS_TAC `x / y pow k` THEN
    ASM_SIMP_TAC[REAL_LE_RDIV_EQ; REAL_MUL_LID; REAL_DIV_LMUL;
                 REAL_LT_IMP_NZ];
    ALL_TAC] THEN
  MP_TAC(SPEC `z:real` KFREE_RANGE_NUMSEG) THEN
  ANTS_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `N:num` STRIP_ASSUME_TAC) THEN
  MP_TAC(SPEC `z:real` FLOOR) THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `sum {d | y < &d /\ &d pow k <= y pow k * z}
        (\d. mobius d * floor((y pow k * z) / &d pow k)) =
    sum (1..N)
        (\m. sum {d | y < &d /\ &d pow k <= y pow k * z / &m} mobius)`
  SUBST1_TAC THENL
   [TRANS_TAC EQ_TRANS
     `sum {d | y < &d /\ &d pow k <= y pow k * z}
          (\d. sum {m | m IN 1..N /\ &m * &d pow k <= y pow k * z}
                   (\m. mobius d))` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC SUM_EQ THEN X_GEN_TAC `d:num` THEN
      REWRITE_TAC[IN_ELIM_THM] THEN STRIP_TAC THEN
      SIMP_TAC[SUM_CONST; FINITE_RESTRICT; FINITE_NUMSEG] THEN
      SUBGOAL_THEN `&0 < &d pow k /\ y pow k <= &d pow k`
      STRIP_ASSUME_TAC THENL
       [CONJ_TAC THENL
         [MATCH_MP_TAC REAL_POW_LT; MATCH_MP_TAC REAL_POW_LE2] THEN
        ASM_REAL_ARITH_TAC;
        ALL_TAC] THEN
      MP_TAC(SPEC `(y pow k * z) / &d pow k` KFREE_RANGE_NUMSEG) THEN
      ANTS_TAC THENL
       [MATCH_MP_TAC REAL_LE_DIV THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
      DISCH_THEN(X_CHOOSE_THEN `q:num`
       (CONJUNCTS_THEN2 SUBST1_TAC ASSUME_TAC)) THEN
      SUBGOAL_THEN
       `{m | m IN 1..N /\ &m * &d pow k <= y pow k * z} = 1..q`
      SUBST1_TAC THENL
       [FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN
        SUBST1_TAC(SYM(ASSUME `{n | 1 <= n /\ &n <= z} = 1..N`)) THEN
        REWRITE_TAC[EXTENSION; IN_ELIM_THM] THEN X_GEN_TAC `m:num` THEN
        ASM_SIMP_TAC[REAL_LE_RDIV_EQ] THEN
        MATCH_MP_TAC(TAUT `(c ==> b) ==> ((a /\ b) /\ c <=> a /\ c)`) THEN
        DISCH_TAC THEN MATCH_MP_TAC REAL_LE_LCANCEL_IMP THEN
        EXISTS_TAC `y pow k` THEN ASM_REWRITE_TAC[] THEN
        TRANS_TAC REAL_LE_TRANS `&m * &d pow k` THEN ASM_REWRITE_TAC[] THEN
        GEN_REWRITE_TAC LAND_CONV [REAL_MUL_SYM] THEN
        MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REWRITE_TAC[REAL_POS];
        REWRITE_TAC[CARD_NUMSEG_1] THEN REAL_ARITH_TAC];
      MP_TAC(ISPECL
       [`\(d:num) (m:num). &m * &d pow k <= y pow k * z`;
        `\(d:num) (m:num). mobius d`;
        `{d | y < &d /\ &d pow k <= y pow k * z}`; `1..N`]
       SUM_SUM_RESTRICT) THEN
      ASM_SIMP_TAC[FINITE_NUMSEG; KFREE_FINITE_LARGE] THEN
      DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
      MATCH_MP_TAC SUM_EQ_NUMSEG THEN X_GEN_TAC `m:num` THEN STRIP_TAC THEN
      REWRITE_TAC[ETA_AX] THEN AP_THM_TAC THEN AP_TERM_TAC THEN
      REWRITE_TAC[EXTENSION; IN_ELIM_THM] THEN X_GEN_TAC `d:num` THEN
      SUBGOAL_THEN `&0 < &m /\ &d pow k <= &m * &d pow k`
      STRIP_ASSUME_TAC THENL
       [CONJ_TAC THENL
         [REWRITE_TAC[REAL_OF_NUM_LT] THEN ASM_ARITH_TAC;
          GEN_REWRITE_TAC LAND_CONV [GSYM REAL_MUL_LID] THEN
          MATCH_MP_TAC REAL_LE_RMUL THEN
          ASM_SIMP_TAC[REAL_OF_NUM_LE; REAL_POW_LE; REAL_POS]];
        ALL_TAC] THEN
      ASM_SIMP_TAC[REAL_ARITH `a * b / c = (a * b) / c`;
                   REAL_LE_RDIV_EQ] THEN
      ASM_REAL_ARITH_TAC];
    ALL_TAC] THEN
  TRANS_TAC REAL_LE_TRANS
   `sum (1..N)
        (\m. C * y rpow (&1 / &2 + e) * sqrt z * inv(sqrt(&m)))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC SUM_ABS_LE THEN REWRITE_TAC[FINITE_NUMSEG; IN_NUMSEG] THEN
    X_GEN_TAC `m:num` THEN STRIP_TAC THEN
    SUBGOAL_THEN `&1 <= z / &m` ASSUME_TAC THENL
     [ASM_SIMP_TAC[REAL_LE_RDIV_EQ; REAL_OF_NUM_LT; LE_1; REAL_MUL_LID] THEN
      TRANS_TAC REAL_LE_TRANS `&N` THEN
      ASM_REWRITE_TAC[REAL_OF_NUM_LE];
      ALL_TAC] THEN
    FIRST_X_ASSUM(MP_TAC o SPECL [`k:num`; `y:real`; `z / &m`]) THEN
    ASM_REWRITE_TAC[] THEN REWRITE_TAC[SQRT_DIV; real_div];
    ALL_TAC] THEN
  REWRITE_TAC[SUM_LMUL] THEN
  SUBGOAL_THEN
   `(y pow k * z) * y rpow (&1 / &2 + e - &k) = y rpow (&1 / &2 + e) * z`
  SUBST1_TAC THENL
   [REWRITE_TAC[REAL_ARITH `a + e - k:real = (a + e) - k`] THEN
    ASM_SIMP_TAC[RPOW_SUB; RPOW_POW] THEN
    UNDISCH_TAC `&0 < y pow k` THEN CONV_TAC REAL_FIELD;
    ALL_TAC] THEN
  SUBGOAL_THEN `sqrt z * sum (1..N) (\m. inv(sqrt(&m))) <= &2 * z`
  ASSUME_TAC THENL
   [TRANS_TAC REAL_LE_TRANS `sqrt z * &2 * sqrt z` THEN CONJ_TAC THENL
     [MATCH_MP_TAC REAL_LE_LMUL THEN
      ASM_SIMP_TAC[SQRT_POS_LE; REAL_ARITH `&1 <= z ==> &0 <= z`] THEN
      TRANS_TAC REAL_LE_TRANS `&2 * sqrt(&N)` THEN
      REWRITE_TAC[KFREE_SUM_INV_SQRT] THEN
      MATCH_MP_TAC REAL_LE_LMUL THEN REWRITE_TAC[REAL_POS] THEN
      MATCH_MP_TAC SQRT_MONO_LE THEN ASM_REWRITE_TAC[];
      MP_TAC(SPEC `z:real` SQRT_POW_2) THEN ASM_REAL_ARITH_TAC];
    ALL_TAC] THEN
  REWRITE_TAC[REAL_ARITH `(&2 * C) * yh * z = C * yh * &2 * z`] THEN
  MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC REAL_LE_LMUL THEN
  ASM_SIMP_TAC[RPOW_POS_LE; REAL_LT_IMP_LE]);;

(* ------------------------------------------------------------------------- *)
(* KFREE_COUNT. Let r = min(e, 1/2), C1 the constant of KFREE_MOBIUS_TAIL    *)
(* and C2 that of KFREE_LARGE_DIVISORS for k and r, and a = 2/(2k+1), so     *)
(* that 0 < a <= 1 and a k = 1 - a/2. For x >= 1 let y = x^a. Then 1 <= y;   *)
(* y^k = x^(a k) <= x; y <= x^(a + e); and                                   *)
(* x y^(1/2 + r - k) = x^(1 + a (1/2 + r - k)) = x^(a + a r) <= x^(a + e).   *)
(* By KFREE_COUNT_MOBIUS the count Q is the sum of mu(d) [x / d^k] over the  *)
(* d >= 1 with d^k <= x. These d are the d <= y together with the d > y      *)
(* with d^k <= x, so Q = A + B with the two sums A and B (SUM_UNION). With   *)
(* t the sum of mu(d) / d^k over the d <= y, i = 1 / zeta(k) and             *)
(* p = y^(1/2 + r - k):                                                      *)
(*     |A - x t| <= y              (KFREE_FLOOR_SUM),                        *)
(*     |t - i| <= C1 p             (KFREE_MOBIUS_TAIL),                      *)
(*     |B| <= C2 x p               (KFREE_LARGE_DIVISORS),                   *)
(* and Q - x i = (A - x t) + B + x (t - i) is at most                        *)
(* y + |C2| x p + |C1| x p <= (|C1| + |C2| + 1) x^(a + e) in absolute value. *)
(* ------------------------------------------------------------------------- *)

let KFREE_COUNT = prove
 (`!k e. 2 <= k /\ &0 < e
         ==> ?C. !x. &1 <= x
                     ==> abs(&(CARD {n | 1 <= n /\ &n <= x /\
                                         (!m. m EXP k divides n ==> m = 1)}) -
                             x / Re(riemann_zeta(Cx(&k))))
                         <= C * x rpow (&2 / (&2 * &k + &1) + e)`,
  REPEAT STRIP_TAC THEN
  ABBREV_TAC `r = min e (&1 / &2)` THEN
  SUBGOAL_THEN `&0 < r /\ r <= e /\ r <= &1 / &2 /\ &2 <= &k`
  STRIP_ASSUME_TAC THENL
   [ASM_REWRITE_TAC[REAL_OF_NUM_LE] THEN EXPAND_TAC "r" THEN
    ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(SPECL [`k:num`; `r:real`] KFREE_LARGE_DIVISORS) THEN
  MP_TAC(SPECL [`k:num`; `r:real`] KFREE_MOBIUS_TAIL) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_TAC `C1:real`) THEN
  DISCH_THEN(X_CHOOSE_TAC `C2:real`) THEN
  EXISTS_TAC `abs C1 + abs C2 + &1` THEN X_GEN_TAC `x:real` THEN DISCH_TAC THEN
  GEN_REWRITE_TAC (LAND_CONV o RAND_CONV o RAND_CONV) [real_div] THEN
  SUBGOAL_THEN
   `&0 < &2 / (&2 * &k + &1) /\ &2 / (&2 * &k + &1) <= &1 /\
    &2 / (&2 * &k + &1) * &k = &1 - &2 / (&2 * &k + &1) / &2`
  MP_TAC THENL
   [REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC REAL_LT_DIV THEN ASM_REAL_ARITH_TAC;
      ASM_SIMP_TAC[REAL_LE_LDIV_EQ;
                   REAL_ARITH `&2 <= k ==> &0 < &2 * k + &1`] THEN
      ASM_REAL_ARITH_TAC;
      UNDISCH_TAC `&2 <= &k` THEN CONV_TAC REAL_FIELD];
    ALL_TAC] THEN
  ABBREV_TAC `a = &2 / (&2 * &k + &1)` THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `&1 <= x rpow a /\ (x rpow a) pow k <= x /\ x rpow a <= x rpow (a + e) /\
    x * (x rpow a) rpow (&1 / &2 + r - &k) <= x rpow (a + e)`
  MP_TAC THENL
   [REPEAT CONJ_TAC THENL
     [MP_TAC(SPECL [`&1`; `x:real`; `a:real`] RPOW_LE2) THEN
      REWRITE_TAC[RPOW_ONE] THEN ASM_REAL_ARITH_TAC;
      REWRITE_TAC[GSYM RPOW_POW] THEN
      ASM_SIMP_TAC[RPOW_RPOW; REAL_ARITH `&1 <= x ==> &0 <= x`] THEN
      GEN_REWRITE_TAC RAND_CONV [GSYM REAL_POW_1] THEN
      REWRITE_TAC[GSYM RPOW_POW] THEN MATCH_MP_TAC RPOW_MONO_LE THEN
      ASM_REAL_ARITH_TAC;
      MATCH_MP_TAC RPOW_MONO_LE THEN ASM_REAL_ARITH_TAC;
      ASM_SIMP_TAC[RPOW_RPOW; REAL_ARITH `&1 <= x ==> &0 <= x`] THEN
      SUBGOAL_THEN
       `x * x rpow (a * (&1 / &2 + r - &k)) =
        x rpow (&1 + a * (&1 / &2 + r - &k))`
      SUBST1_TAC THENL
       [ASM_SIMP_TAC[RPOW_ADD; REAL_ARITH `&1 <= x ==> &0 < x`; RPOW_POW;
                     REAL_POW_1];
        ALL_TAC] THEN
      MATCH_MP_TAC RPOW_MONO_LE THEN ASM_REWRITE_TAC[] THEN
      SUBGOAL_THEN `a * r <= &1 * r` MP_TAC THENL
       [MATCH_MP_TAC REAL_LE_RMUL THEN ASM_REAL_ARITH_TAC;
        ASM_REAL_ARITH_TAC]];
    ALL_TAC] THEN
  ABBREV_TAC `y = x rpow a` THEN STRIP_TAC THEN
  MP_TAC(SPECL [`k:num`; `x:real`] KFREE_COUNT_MOBIUS) THEN
  ANTS_TAC THENL
   [CONJ_TAC THENL [ASM_ARITH_TAC; ASM_REAL_ARITH_TAC]; ALL_TAC] THEN
  DISCH_THEN SUBST1_TAC THEN
  SUBGOAL_THEN
   `{d | 1 <= d /\ &d pow k <= x} =
    {d | 1 <= d /\ &d <= y} UNION {d | y < &d /\ &d pow k <= x}`
  SUBST1_TAC THENL
   [SUBGOAL_THEN `!d. &d <= y ==> &d pow k <= x` ASSUME_TAC THENL
     [REPEAT STRIP_TAC THEN TRANS_TAC REAL_LE_TRANS `y pow k` THEN
      ASM_SIMP_TAC[REAL_POW_LE2; REAL_POS];
      ALL_TAC] THEN
    REWRITE_TAC[EXTENSION; IN_UNION; IN_ELIM_THM] THEN X_GEN_TAC `d:num` THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `d:num`) THEN
    REWRITE_TAC[GSYM REAL_OF_NUM_LE] THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  W(MP_TAC o PART_MATCH (lhand o rand) SUM_UNION o lhand o rand o lhand o
    snd) THEN
  ASM_SIMP_TAC[FINITE_NUM_RANGE_LE; KFREE_FINITE_LARGE;
               ARITH_RULE `2 <= k ==> ~(k = 0)`] THEN
  ANTS_TAC THENL
   [REWRITE_TAC[DISJOINT; EXTENSION; IN_INTER; NOT_IN_EMPTY; IN_ELIM_THM] THEN
    MESON_TAC[REAL_NOT_LT];
    DISCH_THEN SUBST1_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`x:real`; `y:real`]) THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `y:real`) THEN
  MP_TAC(SPECL [`k:num`; `x:real`; `y:real`] KFREE_FLOOR_SUM) THEN
  ASM_SIMP_TAC[REAL_ARITH `&1 <= y ==> &0 <= y`] THEN
  MAP_EVERY ABBREV_TAC
   [`A = sum {d | 1 <= d /\ &d <= y} (\d. mobius d * floor(x / &d pow k))`;
    `B = sum {d | y < &d /\ &d pow k <= x}
             (\d. mobius d * floor(x / &d pow k))`;
    `t = sum {d | 1 <= d /\ &d <= y} (\d. mobius d / &d pow k)`;
    `i = inv(Re(riemann_zeta(Cx(&k))))`;
    `p = y rpow (&1 / &2 + r - &k)`;
    `q = x rpow (a + e)`] THEN
  REPEAT DISCH_TAC THEN
  SUBGOAL_THEN `&0 <= x /\ &0 <= x * p` STRIP_ASSUME_TAC THENL
   [MATCH_MP_TAC(TAUT `a /\ (a ==> b) ==> a /\ b`) THEN
    CONJ_TAC THENL [ASM_REAL_ARITH_TAC; DISCH_TAC] THEN
    MATCH_MP_TAC REAL_LE_MUL THEN ASM_REWRITE_TAC[] THEN EXPAND_TAC "p" THEN
    MATCH_MP_TAC RPOW_POS_LE THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `abs(x * t - x * i) <= x * C1 * p /\
    C1 * x * p <= abs C1 * x * p /\ abs C1 * x * p <= abs C1 * q /\
    C2 * x * p <= abs C2 * x * p /\ abs C2 * x * p <= abs C2 * q`
  MP_TAC THENL
   [REPEAT CONJ_TAC THENL
     [REWRITE_TAC[GSYM REAL_SUB_LDISTRIB; REAL_ABS_MUL] THEN
      MATCH_MP_TAC REAL_LE_MUL2 THEN ASM_REAL_ARITH_TAC;
      MATCH_MP_TAC REAL_LE_RMUL THEN ASM_REAL_ARITH_TAC;
      MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REAL_ARITH_TAC;
      MATCH_MP_TAC REAL_LE_RMUL THEN ASM_REAL_ARITH_TAC;
      MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REAL_ARITH_TAC];
    ASM_REAL_ARITH_TAC]);;

(* ------------------------------------------------------------------------- *)
(* SQUAREFREE_COUNT: the case k = 2. The squarefree n <= x are the 2-free    *)
(* n with 1 <= n <= x (SQUAREFREE_KFREE_RANGE), x / zeta(2) = 6 x / pi^2     *)
(* (SQUAREFREE_ZETA_2), and 2/(2 * 2 + 1) = 2/5.                             *)
(* ------------------------------------------------------------------------- *)

let SQUAREFREE_COUNT = prove
 (`!e. &0 < e
       ==> ?C. !x. &1 <= x
                   ==> abs(&(CARD {n | squarefree n /\ &n <= x}) -
                           &6 / pi pow 2 * x)
                       <= C * x rpow (&2 / &5 + e)`,
  MP_TAC(SPEC `2` KFREE_COUNT) THEN
  REWRITE_TAC[LE_REFL; SQUAREFREE_KFREE_RANGE; GSYM SQUAREFREE_ZETA_2] THEN
  CONV_TAC REAL_RAT_REDUCE_CONV THEN REWRITE_TAC[]);;

prioritize_real();;
prioritize_num();;
