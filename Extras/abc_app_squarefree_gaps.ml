(* ========================================================================= *)
(* Squarefree numbers in short intervals, from the abc conjecture: for every *)
(* e > 0 and all large x there is a squarefree number between x and x + x^e. *)
(*                                                                           *)
(*   ABC_APP_SQUAREFREE_SHORT_INTERVAL                                       *)
(*     |- !e. &0 < e                                                         *)
(*            ==> ?X. !x. X <= x                                             *)
(*                        ==> ?n. squarefree n /\ x < &n /\                  *)
(*                                &n <= x + x rpow e                         *)
(*                                                                           *)
(* In words: for every real number e > 0 there is X such that for every      *)
(* real number x >= X some squarefree natural number n has                   *)
(* x < n <= x + x^e. So the squarefree number that follows a large           *)
(* squarefree number s is at most s + s^e: the gaps between consecutive      *)
(* squarefree numbers are O(s^e), for every e > 0. Here squarefree is the    *)
(* predicate of Library/pocklington.ml of HOL Light (no square other than 1  *)
(* divides n), & embeds the natural numbers in the real numbers, and         *)
(* x rpow e is the power of a real number x > 0 with the real exponent e.    *)
(*                                                                           *)
(* The statement has no hypothesis: the abc conjecture is a theorem of this  *)
(* repository (ABC_RATIONAL_REDUCTION of ABC/abc_rational_deduction.ml). It  *)
(* is used here through the bound of Langevin for the radical of the values  *)
(* of a polynomial without multiple root (ABC_APP_LANGEVIN of                *)
(* Extras/abc_app_restored_belyi.ml), which rests on Belyi's theorem. The    *)
(* bound X is not explicit: the constant of ABC_APP_LANGEVIN is              *)
(* ineffective. The theorem is about large x only: for e = 1/2 and x = 7     *)
(* the interval contains the numbers 8 and 9 alone, and neither is           *)
(* squarefree.                                                               *)
(*                                                                           *)
(* That the abc conjecture bounds the gaps between the squarefree numbers    *)
(* in this way: see A. Granville, "ABC allows us to count squarefrees",      *)
(* International Mathematics Research Notices 1998, no. 19, 991-1009. The    *)
(* details of the proof below (the product of k consecutive numbers, the     *)
(* count in blocks of k numbers) are those of this file and are not said to  *)
(* be his. Without the abc conjecture the statement is known for e > 1/5     *)
(* (M. Filaseta and O. Trifonov); that is not proved here. For e > 1/2 it    *)
(* follows from the count 6 x / pi^2 + O(sqrt x) of the squarefree numbers   *)
(* up to x (SQUAREFREE_COUNT_ELEMENTARY of Extras/kfree_numbers.ml, which    *)
(* uses no hypothesis), and for e > 2/5 from the count with the error that   *)
(* the Riemann hypothesis gives (SQUAREFREE_COUNT of                         *)
(* Extras/squarefree_count.ml); these deductions are not made here either.   *)
(* What the abc conjecture adds is the small exponents. The theorems on the  *)
(* density of the squarefree values of a polynomial                          *)
(* (Extras/abc_app_squarefree_values.ml) do not give the statement: a        *)
(* density says nothing about one short interval.                            *)
(*                                                                           *)
(* The step that uses the abc conjecture is stated for itself:               *)
(*                                                                           *)
(*   ABC_APP_SQUARE_FACTORS_CONSECUTIVE                                      *)
(*     |- !k e. 2 <= k /\ &0 < e                                             *)
(*              ==> ?C. !n q. 1 <= n /\                                      *)
(*                            (!i. i IN 1..k ==> q i EXP 2 divides n + i)    *)
(*                            ==> &(nproduct(1..k) q)                        *)
(*                                <= C * &n rpow (&1 + e)                    *)
(*                                                                           *)
(* In words: if q_i^2 divides n + i for i = 1, ..., k, then the product of   *)
(* the numbers q_1, ..., q_k is at most C n^(1 + e), where C depends on k    *)
(* and e only. The exponent does not grow with k; what one has without the   *)
(* conjecture is the product of the square roots of the n + i, of the size   *)
(* n^(k/2). For k = 2 the statement is trivial, and two consecutive numbers  *)
(* would not give the theorem: it needs the bound of Langevin for a product  *)
(* of many consecutive numbers.                                              *)
(*                                                                           *)
(* The route. Write rad(m) for the radical of m, the product of the primes   *)
(* that divide m (abc_radical of ABC/abc_basic.ml).                          *)
(* - The polynomial. The product (x + 1) (x + 2) ... (x + k) is a            *)
(*   polynomial with integer coefficients a_0, ..., a_k (by induction on k,  *)
(*   with COMPLEX_POLYFUN_MUL_LINEAR of Baker/algebraic.ml of HOL Light:     *)
(*   ABC_APP_GAPS_PRODUCT_COEFFS), a_k = 1, and it has no multiple root: its *)
(*   derivative at the root -j is the product of the i - j over the i other  *)
(*   than j (HAS_COMPLEX_DERIVATIVE_CPRODUCT of the same file), which is not *)
(*   0 (ABC_APP_GAPS_PRODUCT_POLY).                                          *)
(* - The step from the abc conjecture. For k >= 2 and e > 0 the bound of     *)
(*   Langevin gives c > 0 with c n^(k - 1 - e) <= rad((n + 1) ... (n + k))   *)
(*   for all n. If q_i^2 divides n + i, then rad(n + i) q_i <= n + i         *)
(*   (ABC_APP_SQUAREFREE_RADICAL of Extras/abc_app_squarefree_values.ml),    *)
(*   and the radical of a product is at most the product of the radicals,    *)
(*   so rad((n + 1) ... (n + k)) q_1 ... q_k <= (n + 1) ... (n + k)          *)
(*   (ABC_APP_GAPS_RADICAL_SQUARES), which is at most (k + 1)^k n^k for      *)
(*   n >= 1, as n + i <= (k + 1) n. Hence                                    *)
(*   q_1 ... q_k <= ((k + 1)^k / c) n^(1 + e):                               *)
(*   ABC_APP_SQUARE_FACTORS_CONSECUTIVE.                                     *)
(* - A block of k consecutive numbers. Let C be a natural number above the   *)
(*   constant of the last step for k and e = 1, let q(m)^2 divide m for the  *)
(*   k numbers m = n + 1, ..., n + k, and let C n^2 < (Y + 1)^s. Then fewer  *)
(*   than s of these m have q(m) > Y: with 1 in the place of the q(m) <= Y   *)
(*   the product is at least (Y + 1)^j if j of the q(m) exceed Y, and it is  *)
(*   at most C n^2 (ABC_APP_GAPS_BLOCK).                                     *)
(* - The small square factors. Let q(n) >= 2 and q(n)^2 divide n for the M   *)
(*   numbers n = N + 1, ..., N + M. Those with q(n) <= Y are multiples of    *)
(*   some d^2 with 2 <= d <= Y; the multiples of d^2 among the M numbers     *)
(*   are at most M / d^2 + 1 (CARD_MULTIPLES_INTERVAL of Sieve/vaughan.ml    *)
(*   of HOL Light), and the sum of the 1 / d^2 over d >= 2 is at most 3/4    *)
(*   (SUM_INV_SQUARE_TAIL of Sieve/nt.ml). So at most 3 M / 4 + Y of the n   *)
(*   have q(n) <= Y (ABC_APP_GAPS_SMALL_FACTORS).                            *)
(* - The count. Let t >= 2, k = 24 t, C as above for this k, and             *)
(*   N >= 4 C + (k + 8)^t + 1. Let Y be the integer part of the t-th root    *)
(*   of N: Y^t <= N < (Y + 1)^t. Then Y >= k + 8, and the largest multiple   *)
(*   M = J k of k with M <= Y^2 has 8 Y < M and M <= N. Suppose that none    *)
(*   of the numbers N + 1, ..., N + M is squarefree, and for each of them    *)
(*   choose q(n) >= 2 with q(n)^2 dividing n. These numbers are J blocks of  *)
(*   k consecutive numbers above some n <= 2 N, and                          *)
(*   C n^2 <= 4 C N^2 <= N^3 < (Y + 1)^(3 t); so each block has at most      *)
(*   3 t - 1 numbers with q(n) > Y, and they are at most                     *)
(*   J (3 t - 1) = M / 8 - J in all. With the last step                      *)
(*   M <= M / 8 - J + 3 M / 4 + Y, that is, M / 8 + J <= Y: against          *)
(*   8 Y < M. So one of these numbers is squarefree, and it is at most       *)
(*   N + Y^2 (ABC_APP_GAPS_ROOT).                                            *)
(* - The theorem. Given e > 0, let m >= 1 with 1 / m < e, t = 2 m, and let   *)
(*   x be at least 1 above the bound of the last step. With N the integer    *)
(*   part of x and Y that of the t-th root of N there is a squarefree        *)
(*   number n with N < n <= N + Y^2. Then x < N + 1 <= n, and                *)
(*   Y^2 = (Y^(2 m))^(1 / m) <= x^(1 / m) <= x^e, as x >= 1.                 *)
(*                                                                           *)
(* Lemmas (the abc conjecture is used in ABC_APP_SQUARE_FACTORS_CONSECUTIVE  *)
(* and, through it, in ABC_APP_GAPS_BLOCK, ABC_APP_GAPS_ROOT and the         *)
(* theorem; the other lemmas use no conjecture):                             *)
(*   ABC_APP_GAPS_PRODUCT_COEFFS     (x + 1) ... (x + k) as a polynomial     *)
(*                                   with integer coefficients               *)
(*   ABC_APP_GAPS_PRODUCT_POLY       its leading coefficient is 1, and it    *)
(*                                   has no multiple root                    *)
(*   ABC_APP_GAPS_RADICAL_SQUARES    rad(f_1 ... f_k) q_1 ... q_k is at      *)
(*                                   most f_1 ... f_k if q_i^2 divides f_i   *)
(*   ABC_APP_GAPS_BLOCK              of k consecutive numbers above n,       *)
(*                                   fewer than s have a square factor q^2   *)
(*                                   with q > Y, if C n^2 < (Y + 1)^s        *)
(*   ABC_APP_GAPS_SMALL_FACTORS      of M consecutive numbers at most        *)
(*                                   3 M / 4 + Y have a square factor d^2    *)
(*                                   with 2 <= d <= Y                        *)
(*   ABC_APP_GAPS_ROOT               for t >= 2 and large N a squarefree     *)
(*                                   number n with N < n <= N + Y^2, where   *)
(*                                   Y^t <= N < (Y + 1)^t                    *)
(*                                                                           *)
(* Needs: ABC/abc_basic.ml (abc_radical), ABC/abc_app_belyi_lib.ml           *)
(* (ABC_APP_POLY_HAS_DERIVATIVE, ABC_APP_POLY_CX),                           *)
(* Extras/abc_app_restored.ml (ABC_APP_RADICAL_LE, ABC_APP_RADICAL_MUL_LE),  *)
(* Extras/abc_app_restored_belyi.ml (ABC_APP_LANGEVIN) and                   *)
(* Extras/abc_app_squarefree_values.ml (ABC_APP_SQUAREFREE_RADICAL). Of HOL  *)
(* Light: Library/floor.ml (INTEGER_CLOSED, FLOOR, FLOOR_POS),               *)
(* Library/prime.ml (DIVIDES_1, DIVIDES_ZERO), Library/pocklington.ml        *)
(* (squarefree), Library/products.ml (EXP_NSUM, NPRODUCT_LE_NUMSEG,          *)
(* NPRODUCT_CLAUSES_NUMSEG, NPRODUCT_CONST_NUMSEG_1, REAL_OF_NUM_NPRODUCT,   *)
(* PRODUCT_POS_LE_NUMSEG), Multivariate/transcendentals.ml (rpow, RPOW_ADD,  *)
(* RPOW_LE2, RPOW_MONO_LE, RPOW_POS_LT, RPOW_POW, RPOW_RPOW),                *)
(* Baker/algebraic.ml (COMPLEX_POLYFUN_MUL_LINEAR,                           *)
(* HAS_COMPLEX_DERIVATIVE_CPRODUCT), Sieve/nt.ml (SUM_INV_SQUARE_TAIL) and   *)
(* Sieve/vaughan.ml (CARD_MULTIPLES_INTERVAL), with the files below them:    *)
(* Multivariate/canal.ml (COMPLEX_DERIVATIVE_UNIQUE_AT, COMPLEX_DIFF_TAC),   *)
(* Multivariate/complex_algebra.ml (Cx, CX_INJ, CX_ADD, CX_MUL,              *)
(* CX_PRODUCT_GEN, CPRODUCT_EQ_0, CPRODUCT_CLAUSES_NUMSEG, COMPLEX_ENTIRE,   *)
(* COMPLEX_RING) and Multivariate/vectors.ml (vsum, VSUM_DELETE, VSUM_EQ_0,  *)
(* VSUM_EQ_NUMSEG); and of the core the natural and the real numbers with    *)
(* their sums (DIVISION, LE_EXP, EXP_MONO_LE, EXP_MONO_LT, EXP_EXP, num_MAX, *)
(* NSUM_ADD_SPLIT, NSUM_OFFSET, SUM_DELTA, SUM_SWAP_NUMSEG, REAL_ARCH_INV,   *)
(* REAL_ARCH_SIMPLE).                                                        *)
(* Priority: real.                                                           *)
(* ========================================================================= *)

type_invention_error := false;;
needs "ABC/abc_basic.ml";;
type_invention_error := false;;
needs "ABC/abc_app_belyi_lib.ml";;
type_invention_error := false;;
needs "Extras/abc_app_restored.ml";;
type_invention_error := false;;
needs "Extras/abc_app_restored_belyi.ml";;
type_invention_error := false;;
needs "Extras/abc_app_squarefree_values.ml";;
type_invention_error := false;;
needs "Library/floor.ml";;
type_invention_error := false;;
needs "Library/prime.ml";;
type_invention_error := false;;
needs "Library/pocklington.ml";;
type_invention_error := false;;
needs "Library/products.ml";;
type_invention_error := false;;
needs "Multivariate/transcendentals.ml";;
type_invention_error := false;;
needs "Baker/algebraic.ml";;
type_invention_error := false;;
needs "Sieve/nt.ml";;
type_invention_error := false;;
needs "Sieve/vaughan.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* The product (x + 1) (x + 2) ... (x + k) as a polynomial: there are        *)
(* integers a_0, ..., a_k with a_k = 1 such that the polynomial function     *)
(* with these coefficients is the product, at every complex number. By       *)
(* induction on k: the product for k + 1 is (z + (k + 1)) times that for k,  *)
(* and a polynomial function times a linear factor is a polynomial function  *)
(* whose coefficients are a_(i - 1) + (k + 1) a_i                            *)
(* (COMPLEX_POLYFUN_MUL_LINEAR).                                             *)
(* ------------------------------------------------------------------------- *)

let ABC_APP_GAPS_PRODUCT_COEFFS = prove
 (`!k. ?a:num->real.
        (!i. integer(a i)) /\ a k = &1 /\
        !z. vsum(0..k) (\i. Cx(a i) * z pow i) =
            cproduct(1..k) (\i. z + Cx(&i))`,
  INDUCT_TAC THENL
   [EXISTS_TAC `\i:num. &1` THEN
    REWRITE_TAC[INTEGER_CLOSED; VSUM_SING_NUMSEG; CPRODUCT_CLAUSES_NUMSEG;
                ARITH_EQ; complex_pow; COMPLEX_MUL_RID];
    ALL_TAC] THEN
  FIRST_X_ASSUM(X_CHOOSE_THEN `a:num->real` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `\i. (if i = 0 then &0 else (a:num->real)(i - 1)) +
                  &(SUC k) * (if i <= k then a i else &0)` THEN
  REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [GEN_TAC THEN REPEAT COND_CASES_TAC THEN ASM_SIMP_TAC[INTEGER_CLOSED];
    ASM_REWRITE_TAC[NOT_SUC; SUC_SUB1; ARITH_RULE `~(SUC k <= k)`] THEN
    REAL_ARITH_TAC;
    ALL_TAC] THEN
  X_GEN_TAC `z:complex` THEN
  REWRITE_TAC[CPRODUCT_CLAUSES_NUMSEG; ARITH_RULE `1 <= SUC k`] THEN
  FIRST_X_ASSUM(fun th -> REWRITE_TAC[GSYM th]) THEN
  MP_TAC(ISPECL [`k:num`; `\i:num. Cx(a i)`; `--Cx(&(SUC k))`; `z:complex`]
    COMPLEX_POLYFUN_MUL_LINEAR) THEN
  REWRITE_TAC[COMPLEX_RING `z - --w:complex = z + w`] THEN
  GEN_REWRITE_TAC (LAND_CONV o LAND_CONV) [COMPLEX_MUL_SYM] THEN
  DISCH_THEN SUBST1_TAC THEN
  MATCH_MP_TAC VSUM_EQ_NUMSEG THEN X_GEN_TAC `i:num` THEN STRIP_TAC THEN
  REWRITE_TAC[] THEN AP_THM_TAC THEN AP_TERM_TAC THEN
  REPEAT(COND_CASES_TAC THEN ASM_REWRITE_TAC[]) THEN
  REWRITE_TAC[CX_ADD; CX_MUL] THEN CONV_TAC COMPLEX_RING);;

(* ------------------------------------------------------------------------- *)
(* The polynomial (x + 1) (x + 2) ... (x + k) in the form that the bound of  *)
(* Langevin asks for: integer coefficients a_0, ..., a_k, the leading        *)
(* coefficient a_k = 1, the values at the real numbers, and no multiple      *)
(* root. A root is z = -j with 1 <= j <= k. The derivative of the product    *)
(* is the sum over i of the products without the factor i                    *)
(* (HAS_COMPLEX_DERIVATIVE_CPRODUCT), and it is the derivative of the        *)
(* polynomial function (ABC_APP_POLY_HAS_DERIVATIVE); at z = -j the terms    *)
(* with i other than j contain the factor z + j = 0, and the term with       *)
(* i = j is the product of the m - j over the m other than j, which is not   *)
(* 0.                                                                        *)
(* ------------------------------------------------------------------------- *)

let ABC_APP_GAPS_PRODUCT_POLY = prove
 (`!k. ?a:num->real.
        (!i. integer(a i)) /\ a k = &1 /\
        (!x. sum(0..k) (\i. a i * x pow i) = product(1..k) (\i. x + &i)) /\
        ~(?z. vsum(0..k) (\i. Cx(a i) * z pow i) = Cx(&0) /\
              vsum(1..k) (\i. Cx(&i * a i) * z pow (i - 1)) = Cx(&0))`,
  GEN_TAC THEN
  X_CHOOSE_THEN `a:num->real` STRIP_ASSUME_TAC
   (SPEC `k:num` ABC_APP_GAPS_PRODUCT_COEFFS) THEN
  EXISTS_TAC `a:num->real` THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [X_GEN_TAC `x:real` THEN GEN_REWRITE_TAC I [GSYM CX_INJ] THEN
    REWRITE_TAC[GSYM ABC_APP_POLY_CX; CX_PRODUCT_GEN; CX_ADD] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[NOT_EXISTS_THM; TAUT `~(a /\ b) <=> a ==> ~b`] THEN
  X_GEN_TAC `z:complex` THEN SIMP_TAC[CPRODUCT_EQ_0; FINITE_NUMSEG] THEN
  DISCH_THEN(X_CHOOSE_THEN `j:num` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN
   `vsum(1..k) (\i. Cx(&i * a i) * z pow (i - 1)) =
    vsum(1..k) (\i. Cx(&1) * cproduct((1..k) DELETE i) (\j. z + Cx(&j)))`
  SUBST1_TAC THENL
   [MATCH_MP_TAC COMPLEX_DERIVATIVE_UNIQUE_AT THEN
    MAP_EVERY EXISTS_TAC
     [`\z. cproduct(1..k) (\i. z + Cx(&i))`; `z:complex`] THEN
    CONJ_TAC THENL
     [MP_TAC(SPECL [`a:num->real`; `k:num`; `z:complex`]
        ABC_APP_POLY_HAS_DERIVATIVE) THEN
      ASM_REWRITE_TAC[];
      MP_TAC(ISPECL
       [`1..k`; `\(i:num) (x:complex). x + Cx(&i)`; `\i:num. Cx(&1)`;
        `z:complex`] HAS_COMPLEX_DERIVATIVE_CPRODUCT) THEN
      REWRITE_TAC[FINITE_NUMSEG] THEN DISCH_THEN MATCH_MP_TAC THEN
      REPEAT STRIP_TAC THEN COMPLEX_DIFF_TAC THEN CONV_TAC COMPLEX_RING];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`\i. Cx(&1) * cproduct((1..k) DELETE i) (\j. z + Cx(&j))`;
    `1..k`; `j:num`] VSUM_DELETE) THEN
  ASM_REWRITE_TAC[FINITE_NUMSEG] THEN
  SUBGOAL_THEN
   `vsum((1..k) DELETE j)
      (\i. Cx(&1) * cproduct((1..k) DELETE i) (\j. z + Cx(&j))) = Cx(&0)`
  SUBST1_TAC THENL
   [REWRITE_TAC[GSYM COMPLEX_VEC_0] THEN MATCH_MP_TAC VSUM_EQ_0 THEN
    X_GEN_TAC `i:num` THEN REWRITE_TAC[IN_DELETE] THEN STRIP_TAC THEN
    REWRITE_TAC[COMPLEX_VEC_0; COMPLEX_ENTIRE] THEN DISJ2_TAC THEN
    SIMP_TAC[CPRODUCT_EQ_0; FINITE_DELETE; FINITE_NUMSEG] THEN
    EXISTS_TAC `j:num` THEN ASM_REWRITE_TAC[IN_DELETE];
    ALL_TAC] THEN
  MATCH_MP_TAC(COMPLEX_RING
   `~(p = Cx(&0)) ==> Cx(&0) = s - Cx(&1) * p ==> ~(s = Cx(&0))`) THEN
  SIMP_TAC[CPRODUCT_EQ_0; FINITE_DELETE; FINITE_NUMSEG; IN_DELETE] THEN
  DISCH_THEN(X_CHOOSE_THEN `m:num` STRIP_ASSUME_TAC) THEN
  UNDISCH_TAC `~(m:num = j)` THEN REWRITE_TAC[] THEN
  REWRITE_TAC[GSYM REAL_OF_NUM_EQ; GSYM CX_INJ] THEN
  UNDISCH_TAC `z + Cx(&m) = Cx(&0)` THEN
  UNDISCH_TAC `z + Cx(&j) = Cx(&0)` THEN
  CONV_TAC COMPLEX_RING);;

(* ------------------------------------------------------------------------- *)
(* The radical of a product against square factors of its factors: if        *)
(* q_i^2 divides f_i and f_i is not 0, for i = 1, ..., k, then               *)
(* rad(f_1 ... f_k) q_1 ... q_k <= f_1 ... f_k. By induction on k: the       *)
(* radical of a product is at most the product of the radicals               *)
(* (ABC_APP_RADICAL_MUL_LE), and rad(f) q <= f if q^2 divides f              *)
(* (ABC_APP_SQUAREFREE_RADICAL).                                             *)
(* ------------------------------------------------------------------------- *)

let ABC_APP_GAPS_RADICAL_SQUARES = prove
 (`!k (f:num->num) q.
        (!i. i IN 1..k ==> ~(f i = 0) /\ q i EXP 2 divides f i)
        ==> ~(nproduct(1..k) f = 0) /\
            abc_radical(nproduct(1..k) f) * nproduct(1..k) q
            <= nproduct(1..k) f`,
  INDUCT_TAC THENL
   [REWRITE_TAC[NPRODUCT_CLAUSES_NUMSEG; ARITH_EQ; MULT_CLAUSES] THEN
    REPEAT STRIP_TAC THEN MATCH_MP_TAC ABC_APP_RADICAL_LE THEN ARITH_TAC;
    ALL_TAC] THEN
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  REWRITE_TAC[NPRODUCT_CLAUSES_NUMSEG; ARITH_RULE `1 <= SUC k`] THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`f:num->num`; `q:num->num`]) THEN
  ANTS_TAC THENL
   [X_GEN_TAC `i:num` THEN DISCH_TAC THEN FIRST_ASSUM MATCH_MP_TAC THEN
    UNDISCH_TAC `i IN 1..k` THEN REWRITE_TAC[IN_NUMSEG] THEN ARITH_TAC;
    ALL_TAC] THEN
  STRIP_TAC THEN FIRST_X_ASSUM(MP_TAC o SPEC `SUC k`) THEN
  REWRITE_TAC[IN_NUMSEG; LE_REFL; ARITH_RULE `1 <= SUC k`] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[MULT_EQ_0] THEN
  TRANS_TAC LE_TRANS
   `(abc_radical(nproduct(1..k) f) * abc_radical((f:num->num)(SUC k))) *
    (nproduct(1..k) q * q(SUC k))` THEN
  CONJ_TAC THENL
   [REWRITE_TAC[LE_MULT_RCANCEL; ABC_APP_RADICAL_MUL_LE]; ALL_TAC] THEN
  GEN_REWRITE_TAC LAND_CONV
   [ARITH_RULE `(a * b) * (c * d) = (a * c) * (b * d):num`] THEN
  MATCH_MP_TAC LE_MULT2 THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC ABC_APP_SQUAREFREE_RADICAL THEN ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The step that uses the abc conjecture: square factors of k consecutive    *)
(* numbers. If q_i^2 divides n + i for i = 1, ..., k, then                   *)
(* q_1 ... q_k <= C n^(1 + e), where C depends on k and e only. The          *)
(* polynomial (x + 1) ... (x + k) has integer coefficients, the degree       *)
(* k >= 2 and no multiple root (ABC_APP_GAPS_PRODUCT_POLY), so the bound of  *)
(* Langevin (ABC_APP_LANGEVIN, the consequence of the abc conjecture) gives  *)
(* c > 0 with c n^(k - 1 - e) <= rad(m) for the product m of the n + i;      *)
(* rad(m) q_1 ... q_k <= m (ABC_APP_GAPS_RADICAL_SQUARES), and               *)
(* m <= (k + 1)^k n^k, as n + i <= (k + 1) n for n >= 1. The constant is     *)
(* C = (k + 1)^k / c.                                                        *)
(* ------------------------------------------------------------------------- *)

let ABC_APP_SQUARE_FACTORS_CONSECUTIVE = prove
 (`!k e. 2 <= k /\ &0 < e
         ==> ?C. !n (q:num->num).
                   1 <= n /\ (!i. i IN 1..k ==> q i EXP 2 divides n + i)
                   ==> &(nproduct(1..k) q) <= C * &n rpow (&1 + e)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  X_CHOOSE_THEN `a:num->real` STRIP_ASSUME_TAC
   (SPEC `k:num` ABC_APP_GAPS_PRODUCT_POLY) THEN
  MP_TAC(SPECL [`a:num->real`; `k:num`; `e:real`] ABC_APP_LANGEVIN) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL [REAL_ARITH_TAC; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `c:real` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `(&k + &1) pow k / c` THEN
  MAP_EVERY X_GEN_TAC [`n:num`; `q:num->num`] THEN STRIP_TAC THEN
  MP_TAC(SPECL [`k:num`; `\i:num. (n:num) + i`; `q:num->num`]
    ABC_APP_GAPS_RADICAL_SQUARES) THEN
  ASM_SIMP_TAC[ADD_EQ_0; ARITH_RULE `1 <= n ==> ~(n = 0)`] THEN
  ABBREV_TAC `m = nproduct(1..k) (\i:num. (n:num) + i)` THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`n:num`; `m:num`]) THEN ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN EXPAND_TAC "m" THEN
    SIMP_TAC[REAL_OF_NUM_NPRODUCT; FINITE_NUMSEG; GSYM REAL_OF_NUM_ADD] THEN
    MATCH_MP_TAC(REAL_ARITH `&0 <= x ==> x = abs x`) THEN
    MATCH_MP_TAC PRODUCT_POS_LE_NUMSEG THEN REPEAT STRIP_TAC THEN
    REWRITE_TAC[REAL_OF_NUM_ADD; REAL_POS];
    ALL_TAC] THEN
  DISCH_TAC THEN
  SUBGOAL_THEN `&0 < &n` ASSUME_TAC THENL
   [REWRITE_TAC[REAL_OF_NUM_LT] THEN ASM_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `&m <= (&k + &1) pow k * &n pow k` ASSUME_TAC THENL
   [REWRITE_TAC[GSYM REAL_POW_MUL; REAL_OF_NUM_ADD; REAL_OF_NUM_MUL;
                REAL_OF_NUM_POW; REAL_OF_NUM_LE] THEN
    EXPAND_TAC "m" THEN REWRITE_TAC[GSYM NPRODUCT_CONST_NUMSEG_1] THEN
    MATCH_MP_TAC NPRODUCT_LE_NUMSEG THEN X_GEN_TAC `i:num` THEN
    STRIP_TAC THEN REWRITE_TAC[] THEN
    MATCH_MP_TAC(ARITH_RULE
     `k * 1 <= k * n /\ i <= k ==> n + i <= (k + 1) * n`) THEN
    ASM_REWRITE_TAC[LE_MULT_LCANCEL];
    ALL_TAC] THEN
  SUBGOAL_THEN `&n pow k = &n rpow (&k - &1 - e) * &n rpow (&1 + e)`
  SUBST_ALL_TAC THENL
   [ASM_SIMP_TAC[GSYM RPOW_ADD; GSYM RPOW_POW] THEN AP_TERM_TAC THEN
    REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 < &n rpow (&k - &1 - e)` ASSUME_TAC THENL
   [ASM_SIMP_TAC[RPOW_POS_LT]; ALL_TAC] THEN
  SUBGOAL_THEN `&(abc_radical m) * &(nproduct(1..k) q) <= &m`
  ASSUME_TAC THENL
   [ASM_REWRITE_TAC[REAL_OF_NUM_MUL; REAL_OF_NUM_LE]; ALL_TAC] THEN
  MATCH_MP_TAC REAL_LE_LCANCEL_IMP THEN
  EXISTS_TAC `c * &n rpow (&k - &1 - e)` THEN
  ASM_SIMP_TAC[REAL_LT_MUL] THEN
  TRANS_TAC REAL_LE_TRANS `&(abc_radical m) * &(nproduct(1..k) q)` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC REAL_LE_RMUL THEN ASM_REWRITE_TAC[REAL_POS]; ALL_TAC] THEN
  TRANS_TAC REAL_LE_TRANS `&m:real` THEN ASM_REWRITE_TAC[] THEN
  FIRST_X_ASSUM(MATCH_MP_TAC o MATCH_MP (REAL_ARITH
   `a <= b ==> b = c ==> a <= c`)) THEN
  UNDISCH_TAC `&0 < c` THEN CONV_TAC REAL_FIELD);;

(* ------------------------------------------------------------------------- *)
(* A block of k consecutive numbers: there is a natural number C, which      *)
(* depends on k only, such that if q(m)^2 divides m for the k numbers        *)
(* m = n + 1, ..., n + k, and C n^2 < (Y + 1)^s, then fewer than s of        *)
(* these m have q(m) > Y. The last lemma with e = 1 is applied to the        *)
(* numbers q(m) > Y and to 1 in the place of the others: their product is    *)
(* at least (Y + 1)^j if j of the q(m) exceed Y (EXP_NSUM of                 *)
(* Library/products.ml), and at most C n^2.                                  *)
(* ------------------------------------------------------------------------- *)

let ABC_APP_GAPS_BLOCK = prove
 (`!k. 2 <= k
       ==> ?C. !n (q:num->num) Y s.
                 1 <= n /\
                 (!i. i IN 1..k ==> q(n + i) EXP 2 divides n + i) /\
                 C * n EXP 2 < (Y + 1) EXP s
                 ==> nsum(1..k) (\i. if Y < q(n + i) then 1 else 0) < s`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`k:num`; `&1`] ABC_APP_SQUARE_FACTORS_CONSECUTIVE) THEN
  ASM_REWRITE_TAC[REAL_LT_01] THEN
  DISCH_THEN(X_CHOOSE_TAC `c:real`) THEN
  X_CHOOSE_TAC `C:num` (SPEC `c:real` REAL_ARCH_SIMPLE) THEN
  EXISTS_TAC `C:num` THEN REPEAT STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPECL
   [`n:num`; `\i. if Y < (q:num->num)(n + i) then q(n + i) else 1`]) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [X_GEN_TAC `i:num` THEN DISCH_TAC THEN COND_CASES_TAC THEN
    ASM_SIMP_TAC[EXP_ONE; DIVIDES_1];
    ALL_TAC] THEN
  REWRITE_TAC[REAL_ARITH `&1 + &1 = &2`; RPOW_POW] THEN DISCH_TAC THEN
  GEN_REWRITE_TAC I [GSYM NOT_LE] THEN DISCH_TAC THEN
  UNDISCH_TAC `C * n EXP 2 < (Y + 1) EXP s` THEN REWRITE_TAC[NOT_LT] THEN
  TRANS_TAC LE_TRANS
   `(Y + 1) EXP
    nsum(1..k) (\i. if Y < (q:num->num)(n + i) then 1 else 0)` THEN
  CONJ_TAC THENL
   [ASM_REWRITE_TAC[LE_EXP; ADD_EQ_0; ARITH_EQ]; ALL_TAC] THEN
  TRANS_TAC LE_TRANS
   `nproduct(1..k)
      (\i. if Y < (q:num->num)(n + i) then q(n + i) else 1)` THEN
  CONJ_TAC THENL
   [SIMP_TAC[EXP_NSUM; FINITE_NUMSEG] THEN
    MATCH_MP_TAC NPRODUCT_LE_NUMSEG THEN X_GEN_TAC `i:num` THEN
    STRIP_TAC THEN REWRITE_TAC[] THEN COND_CASES_TAC THEN
    REWRITE_TAC[EXP_1; EXP; LE_REFL] THEN ASM_ARITH_TAC;
    REWRITE_TAC[GSYM REAL_OF_NUM_LE; GSYM REAL_OF_NUM_MUL;
                GSYM REAL_OF_NUM_POW] THEN
    TRANS_TAC REAL_LE_TRANS `c * &n pow 2` THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC REAL_LE_RMUL THEN ASM_REWRITE_TAC[REAL_LE_POW_2]]);;

(* ------------------------------------------------------------------------- *)
(* The small square factors: if q(n) >= 2 and q(n)^2 divides n for the M     *)
(* numbers n = N + 1, ..., N + M, then at most 3 M / 4 + Y of them have      *)
(* q(n) <= Y. Such an n is a multiple of d^2 for d = q(n) in 2..Y; the       *)
(* multiples of d^2 among the M numbers are at most M / d^2 + 1              *)
(* (CARD_MULTIPLES_INTERVAL), and the sum of the 1 / d^2 over d >= 2 is at   *)
(* most 1/4 + 1/2 (SUM_INV_SQUARE_TAIL). No conjecture is used.              *)
(* ------------------------------------------------------------------------- *)

let ABC_APP_GAPS_SMALL_FACTORS = prove
 (`!(q:num->num) N M Y.
        (!n. n IN N+1..N+M ==> 2 <= q n /\ q n EXP 2 divides n)
        ==> 4 * nsum(N+1..N+M) (\n. if q n <= Y then 1 else 0)
            <= 3 * M + 4 * Y`,
  REPEAT STRIP_TAC THEN GEN_REWRITE_TAC I [GSYM REAL_OF_NUM_LE] THEN
  REWRITE_TAC[GSYM REAL_OF_NUM_ADD; GSYM REAL_OF_NUM_MUL;
              REAL_OF_NUM_SUM_NUMSEG] THEN
  MATCH_MP_TAC(REAL_ARITH
   `s <= &3 / &4 * m + y ==> &4 * s <= &3 * m + &4 * y`) THEN
  TRANS_TAC REAL_LE_TRANS
   `sum(N+1..N+M)
      (\n. sum(2..Y) (\d. if d EXP 2 divides n then &1 else &0))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC SUM_LE_NUMSEG THEN X_GEN_TAC `n:num` THEN STRIP_TAC THEN
    REWRITE_TAC[] THEN FIRST_X_ASSUM(MP_TAC o SPEC `n:num`) THEN
    ASM_REWRITE_TAC[IN_NUMSEG] THEN STRIP_TAC THEN
    TRANS_TAC REAL_LE_TRANS
     `sum(2..Y) (\d. if d = (q:num->num) n then &1 else &0)` THEN
    CONJ_TAC THENL
     [ASM_REWRITE_TAC[SUM_DELTA; IN_NUMSEG] THEN COND_CASES_TAC THEN
      REWRITE_TAC[REAL_LE_REFL];
      MATCH_MP_TAC SUM_LE_NUMSEG THEN X_GEN_TAC `d:num` THEN STRIP_TAC THEN
      REWRITE_TAC[] THEN COND_CASES_TAC THEN
      ASM_REWRITE_TAC[REAL_LE_REFL] THEN COND_CASES_TAC THEN
      REAL_ARITH_TAC];
    ALL_TAC] THEN
  GEN_REWRITE_TAC LAND_CONV [SUM_SWAP_NUMSEG] THEN REWRITE_TAC[] THEN
  TRANS_TAC REAL_LE_TRANS `sum(2..Y) (\d. &M * inv(&d pow 2) + &1)` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC SUM_LE_NUMSEG THEN X_GEN_TAC `d:num` THEN STRIP_TAC THEN
    REWRITE_TAC[] THEN
    MP_TAC(SPECL [`d EXP 2`; `&N`; `N + M:num`] CARD_MULTIPLES_INTERVAL) THEN
    REWRITE_TAC[REAL_OF_NUM_LE; LE_ADD; EXP_EQ_0; ARITH_EQ;
                ARITH_RULE `1 <= n <=> ~(n = 0)`] THEN
    ANTS_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
    REWRITE_TAC[GSYM REAL_OF_NUM_ADD; GSYM REAL_OF_NUM_POW; real_div;
                REAL_ARITH `(n + m) - n:real = m`] THEN
    MATCH_MP_TAC(REAL_ARITH `a = b ==> b <= c ==> a <= c`) THEN
    REWRITE_TAC[GSYM SUM_RESTRICT_SET] THEN
    SIMP_TAC[SUM_CONST; FINITE_RESTRICT; FINITE_NUMSEG; REAL_MUL_RID] THEN
    AP_TERM_TAC THEN AP_TERM_TAC THEN
    REWRITE_TAC[EXTENSION; IN_ELIM_THM; IN_NUMSEG; REAL_OF_NUM_LT;
                ARITH_RULE `N + 1 <= x <=> N < x`];
    ALL_TAC] THEN
  REWRITE_TAC[SUM_ADD_NUMSEG; SUM_LMUL; SUM_CONST_NUMSEG; REAL_MUL_RID] THEN
  MATCH_MP_TAC(REAL_ARITH
   `m * s <= m * (&3 / &4) /\ c <= y
    ==> m * s + c <= &3 / &4 * m + y`) THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC REAL_LE_LMUL THEN REWRITE_TAC[REAL_POS] THEN
    ASM_CASES_TAC `2 <= Y` THENL
     [ASM_SIMP_TAC[SUM_CLAUSES_LEFT] THEN
      MATCH_MP_TAC(REAL_ARITH
       `s <= inv(&2) ==> inv(&2 pow 2) + s <= &3 / &4`) THEN
      MATCH_MP_TAC SUM_INV_SQUARE_TAIL THEN ARITH_TAC;
      ASM_SIMP_TAC[SUM_TRIV_NUMSEG; ARITH_RULE `~(2 <= Y) ==> Y < 2`] THEN
      REAL_ARITH_TAC];
    REWRITE_TAC[REAL_OF_NUM_LE] THEN ARITH_TAC]);;

(* ------------------------------------------------------------------------- *)
(* The count: for t >= 2 and all large N, with Y the integer part of the     *)
(* t-th root of N, there is a squarefree number n with N < n <= N + Y^2.     *)
(* Let k = 24 t, C the number of ABC_APP_GAPS_BLOCK for k, and               *)
(* N >= 4 C + (k + 8)^t + 1. Then Y >= k + 8, and M = J k, the largest       *)
(* multiple of k with M <= Y^2, has 8 Y < M and M <= N. If none of the       *)
(* numbers N + 1, ..., N + M is squarefree, each of them has a square        *)
(* factor q(n)^2 with q(n) >= 2. They make J blocks of k numbers, each       *)
(* above some n <= 2 N, where C n^2 <= 4 C N^2 <= N^3 < (Y + 1)^(3 t): by    *)
(* ABC_APP_GAPS_BLOCK each block has at most 3 t - 1 numbers with            *)
(* q(n) > Y, which are J (3 t - 1) = M / 8 - J in all; and by                *)
(* ABC_APP_GAPS_SMALL_FACTORS at most 3 M / 4 + Y of the numbers have        *)
(* q(n) <= Y. So M / 8 + J <= Y, against 8 Y < M.                            *)
(* ------------------------------------------------------------------------- *)

let ABC_APP_GAPS_ROOT = prove
 (`!t. 2 <= t
       ==> ?N0. !N Y. N0 <= N /\ Y EXP t <= N /\ N < (Y + 1) EXP t
                      ==> ?n. squarefree n /\ N < n /\ n <= N + Y EXP 2`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPEC `24 * t` ABC_APP_GAPS_BLOCK) THEN
  ANTS_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_TAC `C:num`) THEN
  EXISTS_TAC `4 * C + (24 * t + 8) EXP t + 1` THEN
  MAP_EVERY X_GEN_TAC [`N:num`; `Y:num`] THEN STRIP_TAC THEN
  ABBREV_TAC `k = 24 * t` THEN
  SUBGOAL_THEN `k + 8 <= Y` ASSUME_TAC THENL
   [REWRITE_TAC[GSYM NOT_LT] THEN DISCH_TAC THEN
    UNDISCH_TAC `N < (Y + 1) EXP t` THEN REWRITE_TAC[NOT_LT] THEN
    TRANS_TAC LE_TRANS `(k + 8) EXP t` THEN CONJ_TAC THENL
     [REWRITE_TAC[EXP_MONO_LE] THEN ASM_ARITH_TAC; ASM_ARITH_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN `~(Y = 0) /\ ~(k = 0) /\ 1 <= N /\ 4 * C <= N`
  STRIP_ASSUME_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  ABBREV_TAC `J = Y EXP 2 DIV k` THEN
  ABBREV_TAC `M:num = J * k` THEN
  SUBGOAL_THEN `M <= Y EXP 2 /\ Y EXP 2 < M + k` STRIP_ASSUME_TAC THENL
   [MP_TAC(SPECL [`Y EXP 2`; `k:num`] DIVISION) THEN ASM_REWRITE_TAC[] THEN
    ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `8 * Y < M` ASSUME_TAC THENL
   [SUBGOAL_THEN `k * 1 <= k * Y /\ (k + 8) * Y <= Y EXP 2` MP_TAC THENL
     [REWRITE_TAC[EXP_2; LE_MULT_LCANCEL; LE_MULT_RCANCEL] THEN
      ASM_ARITH_TAC;
      UNDISCH_TAC `Y EXP 2 < M + k` THEN ARITH_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN `Y EXP 2 <= N` ASSUME_TAC THENL
   [TRANS_TAC LE_TRANS `Y EXP t` THEN ASM_REWRITE_TAC[LE_EXP];
    ALL_TAC] THEN
  SUBGOAL_THEN `!n. n <= 2 * N ==> C * n EXP 2 < (Y + 1) EXP (3 * t)`
  ASSUME_TAC THENL
   [X_GEN_TAC `n:num` THEN DISCH_TAC THEN
    TRANS_TAC LET_TRANS `N EXP 3` THEN CONJ_TAC THENL
     [TRANS_TAC LE_TRANS `(4 * C) * N EXP 2` THEN CONJ_TAC THENL
       [TRANS_TAC LE_TRANS `C * (2 * N) EXP 2` THEN CONJ_TAC THENL
         [ASM_REWRITE_TAC[LE_MULT_LCANCEL; EXP_MONO_LE];
          REWRITE_TAC[MULT_EXP] THEN CONV_TAC NUM_REDUCE_CONV THEN
          REWRITE_TAC[MULT_AC; LE_REFL]];
        REWRITE_TAC[ARITH_RULE `N EXP 3 = N * N EXP 2`; LE_MULT_RCANCEL] THEN
        ASM_REWRITE_TAC[]];
      ONCE_REWRITE_TAC[MULT_SYM] THEN
      ASM_REWRITE_TAC[GSYM EXP_EXP; EXP_MONO_LT; ARITH_EQ]];
    ALL_TAC] THEN
  MATCH_MP_TAC(TAUT `(~p ==> F) ==> p`) THEN
  DISCH_THEN(ASSUME_TAC o REWRITE_RULE
   [NOT_EXISTS_THM; TAUT `~(a /\ b /\ c) <=> b /\ c ==> ~a`]) THEN
  SUBGOAL_THEN
   `?q:num->num. !n. N < n /\ n <= N + M
                     ==> 2 <= q n /\ q n EXP 2 divides n`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[GSYM SKOLEM_THM] THEN X_GEN_TAC `n:num` THEN
    REWRITE_TAC[RIGHT_EXISTS_IMP_THM] THEN STRIP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `n:num`) THEN
    ANTS_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
    REWRITE_TAC[squarefree; NOT_FORALL_THM; NOT_IMP] THEN
    MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `d:num` THEN STRIP_TAC THEN
    ASM_REWRITE_TAC[] THEN ASM_CASES_TAC `d = 0` THENL
     [UNDISCH_TAC `d EXP 2 divides n` THEN
      ASM_REWRITE_TAC[EXP_2; MULT_CLAUSES; DIVIDES_ZERO] THEN ASM_ARITH_TAC;
      ASM_ARITH_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!j. j <= J
        ==> nsum(N+1..N+j*k) (\n. if Y < (q:num->num) n then 1 else 0) + j
            <= j * 3 * t`
  (MP_TAC o SPEC `J:num`) THENL
   [INDUCT_TAC THENL
     [REWRITE_TAC[MULT_CLAUSES; ADD_CLAUSES] THEN
      SIMP_TAC[NSUM_TRIV_NUMSEG; ARITH_RULE `N < N + 1`; LE_REFL];
      ALL_TAC] THEN
    DISCH_TAC THEN FIRST_X_ASSUM(MP_TAC o check (is_imp o concl)) THEN
    ANTS_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
    SUBGOAL_THEN `SUC j * k <= M` ASSUME_TAC THENL
     [EXPAND_TAC "M" THEN ASM_REWRITE_TAC[LE_MULT_RCANCEL]; ALL_TAC] THEN
    REWRITE_TAC[ARITH_RULE `N + SUC j * k = (N + j * k) + k`] THEN
    SIMP_TAC[NSUM_ADD_SPLIT; ARITH_RULE `N + 1 <= (N + j * k) + 1`] THEN
    MATCH_MP_TAC(ARITH_RULE
     `b < s ==> a + j <= j * s ==> (a + b) + SUC j <= SUC j * s`) THEN
    SUBGOAL_THEN
     `nsum((N + j * k) + 1..(N + j * k) + k)
        (\n. if Y < (q:num->num) n then 1 else 0) =
      nsum(1..k) (\i. if Y < q((N + j * k) + i) then 1 else 0)`
    SUBST1_TAC THENL
     [ONCE_REWRITE_TAC[ADD_SYM] THEN REWRITE_TAC[NSUM_OFFSET]; ALL_TAC] THEN
    FIRST_X_ASSUM(MATCH_MP_TAC o SPECL
     [`N + j * k:num`; `q:num->num`; `Y:num`; `3 * t`]) THEN
    REPEAT CONJ_TAC THENL
     [ASM_ARITH_TAC;
      X_GEN_TAC `i:num` THEN REWRITE_TAC[IN_NUMSEG] THEN STRIP_TAC THEN
      FIRST_X_ASSUM(MP_TAC o SPEC `(N + j * k) + i:num`) THEN
      ANTS_TAC THENL [ASM_ARITH_TAC; SIMP_TAC[]];
      FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_ARITH_TAC];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[LE_REFL] THEN DISCH_TAC THEN
  MP_TAC(SPECL [`q:num->num`; `N:num`; `M:num`; `Y:num`]
    ABC_APP_GAPS_SMALL_FACTORS) THEN
  ANTS_TAC THENL
   [REWRITE_TAC[IN_NUMSEG] THEN REPEAT STRIP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `n:num`) THEN
    (ANTS_TAC THENL [ASM_ARITH_TAC; SIMP_TAC[]]);
    ALL_TAC] THEN
  SUBGOAL_THEN
   `nsum(N+1..N+M) (\n. if Y < (q:num->num) n then 1 else 0) +
    nsum(N+1..N+M) (\n. if q n <= Y then 1 else 0) = M`
  MP_TAC THENL
   [REWRITE_TAC[GSYM NSUM_ADD_NUMSEG] THEN
    TRANS_TAC EQ_TRANS `nsum(N+1..N+M) (\n. 1)` THEN CONJ_TAC THENL
     [MATCH_MP_TAC NSUM_EQ_NUMSEG THEN REPEAT STRIP_TAC THEN
      REWRITE_TAC[GSYM NOT_LT] THEN COND_CASES_TAC THEN REWRITE_TAC[ARITH];
      REWRITE_TAC[NSUM_CONST_NUMSEG] THEN ARITH_TAC];
    ALL_TAC] THEN
  UNDISCH_TAC `8 * Y < M` THEN
  UNDISCH_TAC
   `nsum(N+1..N+M) (\n. if Y < (q:num->num) n then 1 else 0) + J
    <= J * 3 * t` THEN
  MAP_EVERY EXPAND_TAC ["M"; "k"] THEN ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* The theorem: for every e > 0 and all large x a squarefree number n with   *)
(* x < n <= x + x^e. Let m >= 1 with 1 / m < e, let N0 be the bound of       *)
(* ABC_APP_GAPS_ROOT for t = 2 m, and x >= N0 + 1. With N the integer part   *)
(* of x and Y the largest number with Y^(2 m) <= N there is a squarefree     *)
(* number n with N < n <= N + Y^2; x < N + 1 <= n, and                       *)
(* Y^2 = (Y^(2 m))^(1 / m) <= x^(1 / m) <= x^e, as x >= 1.                   *)
(* ------------------------------------------------------------------------- *)

let ABC_APP_SQUAREFREE_SHORT_INTERVAL = prove
 (`!e. &0 < e
       ==> ?X. !x. X <= x
                   ==> ?n. squarefree n /\ x < &n /\ &n <= x + x rpow e`,
  X_GEN_TAC `e:real` THEN DISCH_TAC THEN
  FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [REAL_ARCH_INV]) THEN
  DISCH_THEN(X_CHOOSE_THEN `m:num` STRIP_ASSUME_TAC) THEN
  MP_TAC(SPEC `2 * m` ABC_APP_GAPS_ROOT) THEN
  ANTS_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_TAC `N0:num`) THEN
  EXISTS_TAC `&N0 + &1` THEN X_GEN_TAC `x:real` THEN DISCH_TAC THEN
  SUBGOAL_THEN `&1 <= x` ASSUME_TAC THENL
   [MP_TAC(SPEC `N0:num` REAL_POS) THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  MP_TAC(SPEC `x:real` FLOOR_POS) THEN
  ANTS_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_TAC `N:num`) THEN
  MP_TAC(SPEC `x:real` FLOOR) THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(SPEC `\y. y EXP (2 * m) <= N` num_MAX) THEN REWRITE_TAC[] THEN
  MATCH_MP_TAC(TAUT `p /\ (q ==> r) ==> (p <=> q) ==> r`) THEN
  CONJ_TAC THENL
   [CONJ_TAC THENL
     [EXISTS_TAC `0` THEN
      ASM_REWRITE_TAC[EXP_ZERO; MULT_EQ_0; ARITH_EQ; LE_0];
      EXISTS_TAC `N:num` THEN X_GEN_TAC `y:num` THEN DISCH_TAC THEN
      TRANS_TAC LE_TRANS `y EXP (2 * m)` THEN ASM_REWRITE_TAC[] THEN
      GEN_REWRITE_TAC LAND_CONV [GSYM EXP_1] THEN REWRITE_TAC[LE_EXP] THEN
      COND_CASES_TAC THEN ASM_ARITH_TAC];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `Y:num` STRIP_ASSUME_TAC) THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `Y + 1`) THEN
  REWRITE_TAC[ARITH_RULE `~(Y + 1 <= Y)`; NOT_LE] THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`N:num`; `Y:num`]) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[GSYM REAL_OF_NUM_LE] THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `n:num` THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `&N + &1 <= &n /\ &n <= &N + &(Y EXP 2)`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[REAL_OF_NUM_ADD; REAL_OF_NUM_LE] THEN ASM_ARITH_TAC;
    ALL_TAC] THEN
  CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  TRANS_TAC REAL_LE_TRANS `&N + &(Y EXP 2)` THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC REAL_LE_ADD2 THEN ASM_REWRITE_TAC[] THEN
  TRANS_TAC REAL_LE_TRANS `x rpow inv(&m)` THEN CONJ_TAC THENL
   [SUBGOAL_THEN `&(Y EXP 2) = &(Y EXP (2 * m)) rpow inv(&m)`
    SUBST1_TAC THENL
     [REWRITE_TAC[GSYM REAL_OF_NUM_POW] THEN
      GEN_REWRITE_TAC (RAND_CONV o LAND_CONV) [GSYM RPOW_POW] THEN
      SIMP_TAC[RPOW_RPOW; REAL_POS] THEN
      REWRITE_TAC[GSYM REAL_OF_NUM_MUL; GSYM REAL_MUL_ASSOC] THEN
      ASM_SIMP_TAC[REAL_MUL_RINV; REAL_OF_NUM_EQ; REAL_MUL_RID; RPOW_POW];
      MATCH_MP_TAC RPOW_LE2 THEN REWRITE_TAC[REAL_POS; REAL_LE_INV_EQ] THEN
      TRANS_TAC REAL_LE_TRANS `&N` THEN ASM_REWRITE_TAC[REAL_OF_NUM_LE]];
    MATCH_MP_TAC RPOW_MONO_LE THEN ASM_REAL_ARITH_TAC]);;

prioritize_real();;
prioritize_num();;
