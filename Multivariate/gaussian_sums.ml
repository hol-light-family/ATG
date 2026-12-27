(* ========================================================================= *)
(* Sums of Gaussians over the integers and over triples of integers.         *)
(*                                                                           *)
(* For c > 0 and any real shift s the numbers exp(--(c * (n + s) pow 2)),    *)
(* n an integer, have bounded finite sums, with a bound that does not depend *)
(* on s:                                                                     *)
(*                                                                           *)
(*   GAUSSIAN_SUM_INT_BOUND: every finite sum of them is at most &2 + &2 / c *)
(*                                                                           *)
(* In three variables the exponent may be any expression in triangular form, *)
(*                                                                           *)
(*   c1 * (i + s1) pow 2 + c2 * (j + s2 i) pow 2 + c3 * (k + s3 i j) pow 2,  *)
(*                                                                           *)
(* with c1, c2, c3 > 0, in which the shift of each variable is an arbitrary  *)
(* function of the variables before it. A positive definite ternary          *)
(* quadratic form, with or without linear terms, takes this shape when the   *)
(* squares are completed in one variable after the other.                    *)
(*                                                                           *)
(*   GAUSSIAN_SUM_INT_TRIPLES_BOUND: every finite sum over triples (i,j,k)   *)
(*     of integers of the exponentials of minus that expression is at most   *)
(*     (&2 + &2 / c1) * (&2 + &2 / c2) * (&2 + &2 / c3)                      *)
(*   FAMILY_SUMMABLE_GAUSSIAN_INT_TRIPLES: the comparison test. A family     *)
(*     f:int#int#int->real^N whose norms on a set s of triples are at most B *)
(*     times such an exponential is summable over s, and the norm of its sum *)
(*     is at most B times the bound above                                    *)
(*   REAL_POW_EXP_BOUND: x pow k * exp(--x) <= &(FACT k) for &0 <= x, by     *)
(*     which a polynomial factor is absorbed into a Gaussian majorant        *)
(*                                                                           *)
(* The bounds are explicit and uniform in the shifts, so they serve for      *)
(* families that depend on parameters, such as the terms of the theta series *)
(* of a quadratic form whose coefficients range over a compact set.          *)
(*                                                                           *)
(* Auxiliary results of general use:                                         *)
(*                                                                           *)
(*   GAUSSIAN_SUM_GEOMETRIC: for &0 <= x < &1 the sum of x pow i over any    *)
(*     finite set of natural numbers i is at most inv(&1 - x)                *)
(*   GAUSSIAN_SUM_GEOMETRIC_COMPARISON: the same bound for a finite sum of   *)
(*     terms f a <= x pow (g a), where g is injective on the index set       *)
(*   GAUSSIAN_SUM_SEPARATED: a finite sum of exp(--(c * y a pow 2)) is at    *)
(*     most inv(&1 - exp(--c)) if &(g a) <= abs(y a) with g injective        *)
(*   GAUSSIAN_SUM_EXP_BOUND: inv(&1 - exp(--c)) <= &1 + &1 / c for &0 < c    *)
(*   GAUSSIAN_SUM_PAIRS_PRODUCT: a finite sum over pairs (x,y) of terms that *)
(*     are at most f x * g x y is at most a * b, if f is nonnegative, the    *)
(*     finite sums of f are at most a and those of every g x are at most b   *)
(*                                                                           *)
(* These are the estimates by which the convergence of theta series is       *)
(* reduced to that of geometric series: D. Mumford, "Tata Lectures on Theta  *)
(* I" (the convergence of the theta series in one and in several variables). *)
(* ========================================================================= *)

needs "Multivariate/family_sums.ml";;

prioritize_num();;
prioritize_real();;

(* ------------------------------------------------------------------------- *)
(* A power against the exponential. For x >= 0 every term x^k / k! of the    *)
(* exponential series is at most its sum exp x.                              *)
(* ------------------------------------------------------------------------- *)

let REAL_POW_EXP_BOUND = prove
 (`!k x. &0 <= x ==> x pow k * exp(--x) <= &(FACT k)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `((\n. x pow n / &(FACT n)) real_sums exp x) (from 0)`
  ASSUME_TAC THENL
   [REWRITE_TAC[REAL_SUMS_COMPLEX; o_DEF; CX_DIV; CX_POW; CX_EXP;
                CEXP_CONVERGES];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`\n. x pow n / &(FACT n)`; `from 0`; `{k:num}`]
    REAL_PARTIAL_SUMS_LE_INFSUM_GEN) THEN
  FIRST_ASSUM(SUBST1_TAC o MATCH_MP REAL_INFSUM_UNIQUE) THEN
  REWRITE_TAC[FINITE_SING; SING_SUBSET; IN_FROM; LE_0; SUM_SING] THEN
  ASM_SMT_TAC[REAL_LE_DIV; REAL_POW_LE; real_summable; REAL_EXP_NEG;
    real_div; REAL_LE_LDIV_EQ; REAL_EXP_POS_LT; FACT_LT]);;

(* ------------------------------------------------------------------------- *)
(* Geometric majorants. For 0 <= x < 1 the powers of x with exponents in a   *)
(* finite set of natural numbers sum to at most 1 / (1 - x); so does a       *)
(* finite family that is dominated by powers of x with distinct exponents.   *)
(* ------------------------------------------------------------------------- *)

let GAUSSIAN_SUM_GEOMETRIC = prove
 (`!x (t:num->bool).
        &0 <= x /\ x < &1 /\ FINITE t
        ==> sum t (\i. x pow i) <= inv(&1 - x)`,
  REPEAT STRIP_TAC THEN
  FIRST_X_ASSUM(X_CHOOSE_TAC `n:num` o
    GEN_REWRITE_RULE I [FINITE_SUBSET_NUMSEG]) THEN
  TRANS_TAC REAL_LE_TRANS `sum (0..n) (\i. x pow i)` THEN CONJ_TAC THENL
   [ASM_SIMP_TAC[SUM_SUBSET_SIMPLE; FINITE_NUMSEG; REAL_POW_LE];
    MATCH_MP_TAC REAL_LE_LCANCEL_IMP THEN EXISTS_TAC `&1 - x` THEN
    ASM_SIMP_TAC[SUM_GP_BASIC; REAL_MUL_RINV; REAL_SUB_LT;
      REAL_ARITH `x < &1 ==> ~(&1 - x = &0)`;
      REAL_ARITH `&1 - y <= &1 <=> &0 <= y`; REAL_POW_LE]]);;

let GAUSSIAN_SUM_GEOMETRIC_COMPARISON = prove
 (`!(f:A->real) (g:A->num) x u.
        &0 <= x /\ x < &1 /\ FINITE u /\
        (!a b. a IN u /\ b IN u /\ g a = g b ==> a = b) /\
        (!a. a IN u ==> f a <= x pow (g a))
        ==> sum u f <= inv(&1 - x)`,
  REPEAT STRIP_TAC THEN
  TRANS_TAC REAL_LE_TRANS `sum (IMAGE (g:A->num) u) (\i. x pow i)` THEN
  ASM_SMT_TAC[SUM_IMAGE; SUM_LE; o_THM; GAUSSIAN_SUM_GEOMETRIC;
    FINITE_IMAGE]);;

(* ------------------------------------------------------------------------- *)
(* Gaussians at separated points. If the points y a, for a in a finite set,  *)
(* have absolute values at least g a for distinct natural numbers g a, then  *)
(* y^2 >= g^2 >= g, so exp(-c y^2) <= exp(-c)^g, and the sum of the          *)
(* Gaussians is at most 1 / (1 - exp(-c)), which is at most 1 + 1 / c since  *)
(* exp c >= 1 + c.                                                           *)
(* ------------------------------------------------------------------------- *)

let GAUSSIAN_SUM_SEPARATED = prove
 (`!c (y:A->real) (g:A->num) u.
        &0 < c /\ FINITE u /\
        (!a b. a IN u /\ b IN u /\ g a = g b ==> a = b) /\
        (!a. a IN u ==> &(g a) <= abs(y a))
        ==> sum u (\a. exp(--(c * y a pow 2))) <= inv(&1 - exp(--c))`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC GAUSSIAN_SUM_GEOMETRIC_COMPARISON THEN
  EXISTS_TAC `g:A->num` THEN ASM_REWRITE_TAC[REAL_EXP_POS_LE] THEN
  CONJ_TAC THENL
   [ASM_SMT_TAC[REAL_EXP_0; REAL_EXP_MONO_LT];
    X_GEN_TAC `a:A` THEN DISCH_TAC THEN
    REWRITE_TAC[GSYM REAL_EXP_N; REAL_EXP_MONO_LE;
      REAL_ARITH `--(c * x) <= n * --c <=> c * n <= c * x`] THEN
    ASM_SMT_TAC[REAL_LE_LMUL_EQ; REAL_OF_NUM_POW;
      EXP_2; LE_SQUARE_REFL; REAL_LE_SQUARE_ABS; REAL_ABS_NUM]]);;

let GAUSSIAN_SUM_EXP_BOUND = prove
 (`!c. &0 < c ==> inv(&1 - exp(--c)) <= &1 + &1 / c`,
  REPEAT STRIP_TAC THEN TRANS_TAC REAL_LE_TRANS `inv(c / (&1 + c))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC REAL_LE_INV2 THEN
    ASM_SIMP_TAC[REAL_LT_DIV; REAL_ARITH `&0 < c ==> &0 < &1 + c`] THEN
    TRANS_TAC REAL_LE_TRANS `&1 - inv(&1 + c)` THEN CONJ_TAC THENL
     [MATCH_MP_TAC REAL_EQ_IMP_LE THEN UNDISCH_TAC `&0 < c` THEN
      CONV_TAC REAL_FIELD;
      REWRITE_TAC[REAL_EXP_NEG; REAL_ARITH
       `&1 - a <= &1 - b <=> b <= a`] THEN
      ASM_SMT_TAC[REAL_LE_INV2; REAL_EXP_LE_X]];
    MATCH_MP_TAC REAL_EQ_IMP_LE THEN UNDISCH_TAC `&0 < c` THEN
    CONV_TAC REAL_FIELD]);;

(* ------------------------------------------------------------------------- *)
(* The sum over the integers. Let m be the integer part of the shift s, so   *)
(* that n + s = (n + m) + x with 0 <= x < 1. If n + m >= 0 then              *)
(* abs(n + s) >= n + m, and otherwise abs(n + s) >= -(n + m) - 1 >= 0; each  *)
(* of the two parts of the sum is a sum of Gaussians at separated points.    *)
(* ------------------------------------------------------------------------- *)

let GAUSSIAN_SUM_INT_BOUND = prove
 (`!c s (u:int->bool).
        &0 < c /\ FINITE u
        ==> sum u (\n. exp(--(c * (real_of_int n + s) pow 2))) <= &2 + &2 / c`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `?m:int. real_of_int m <= s /\ s < real_of_int m + &1`
  STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[REAL_OF_INT_OF_REAL; FLOOR];
    ALL_TAC] THEN
  MATCH_MP_TAC(REAL_ARITH
   `!a b x. a + b = s /\ a <= x /\ b <= x /\ x <= &1 + &1 / c
            ==> s <= &2 + &2 / c`) THEN
  MAP_EVERY EXISTS_TAC
   [`sum {n:int | n IN u /\ &0 <= n + m}
         (\n. exp(--(c * (real_of_int n + s) pow 2)))`;
    `sum {n:int | n IN u /\ ~(&0 <= n + m)}
         (\n. exp(--(c * (real_of_int n + s) pow 2)))`;
    `inv(&1 - exp(--c))`] THEN
  ASM_SIMP_TAC[GAUSSIAN_SUM_EXP_BOUND] THEN REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC SUM_UNION_EQ THEN ASM_REWRITE_TAC[] THEN SET_TAC[];
    MATCH_MP_TAC GAUSSIAN_SUM_SEPARATED THEN
    EXISTS_TAC `\n:int. num_of_int(n + m)` THEN
    ASM_SIMP_TAC[FINITE_RESTRICT; IN_ELIM_THM] THEN ASM_SMT_TAC[];
    MATCH_MP_TAC GAUSSIAN_SUM_SEPARATED THEN
    EXISTS_TAC `\n:int. num_of_int(--(n + m) - &1)` THEN
    ASM_SIMP_TAC[FINITE_RESTRICT; IN_ELIM_THM] THEN ASM_SMT_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* Sums over pairs. Let f be nonnegative with finite sums at most a, and let *)
(* the finite sums of g x be at most b for every x. Then a finite sum over   *)
(* pairs (x,y) of terms that are at most f x * g x y is at most a * b: sum   *)
(* first over the second components y that go with a given x.                *)
(* ------------------------------------------------------------------------- *)

let GAUSSIAN_SUM_PAIRS_PRODUCT = prove
 (`!(h:A#B->real) (f:A->real) (g:A->B->real) a b u.
        FINITE u /\
        (!x. &0 <= f x) /\
        (!s. FINITE s ==> sum s f <= a) /\
        (!x t. FINITE t ==> sum t (g x) <= b) /\
        (!x y. (x,y) IN u ==> h(x,y) <= f x * g x y)
        ==> sum u h <= a * b`,
  REPEAT STRIP_TAC THEN
  TRANS_TAC REAL_LE_TRANS `sum u (\(x:A,y:B). f x * g x y)` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC SUM_LE THEN ASM_REWRITE_TAC[FORALL_PAIR_THM];
    ALL_TAC] THEN
  SUBGOAL_THEN `!x. FINITE {y | (x:A,y:B) IN u}` ASSUME_TAC THENL
   [GEN_TAC THEN MATCH_MP_TAC FINITE_SUBSET THEN
    EXISTS_TAC `IMAGE SND (u:A#B->bool)` THEN
    ASM_SMT_TAC[FINITE_IMAGE; IN_IMAGE];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `u = {x,y | x IN IMAGE FST u /\ y IN {y | (x:A,y:B) IN u}}`
   (fun th -> GEN_REWRITE_TAC (LAND_CONV o LAND_CONV) [th])
  THENL
   [ASM_SMT_TAC[IN_IMAGE];
    ALL_TAC] THEN
  ASM_SIMP_TAC[GSYM SUM_SUM_PRODUCT; FINITE_IMAGE; SUM_LMUL] THEN
  TRANS_TAC REAL_LE_TRANS `sum (IMAGE FST (u:A#B->bool)) (\x. f x * b)` THEN
  CONJ_TAC THENL
   [ASM_SIMP_TAC[SUM_LE; FINITE_IMAGE; REAL_LE_LMUL; ETA_AX];
    REWRITE_TAC[SUM_RMUL] THEN MATCH_MP_TAC REAL_LE_RMUL THEN
    ASM_SMT_TAC[FINITE_IMAGE; FINITE_EMPTY; SUM_CLAUSES]]);;

(* ------------------------------------------------------------------------- *)
(* The sum over triples of integers, with an exponent in triangular form:    *)
(* the term is a product of three Gaussians, the first in i alone, the       *)
(* second in j with a shift that depends on i, the third in k with a shift   *)
(* that depends on i and j. Sum over k, then over j, then over i.            *)
(* ------------------------------------------------------------------------- *)

let GAUSSIAN_SUM_INT_TRIPLES_BOUND = prove
 (`!c1 c2 c3 s1 (s2:int->real) (s3:int->int->real) (u:int#int#int->bool).
        &0 < c1 /\ &0 < c2 /\ &0 < c3 /\ FINITE u
        ==> sum u (\(i,j,k). exp(--(c1 * (real_of_int i + s1) pow 2 +
                                    c2 * (real_of_int j + s2 i) pow 2 +
                                    c3 * (real_of_int k + s3 i j) pow 2)))
            <= (&2 + &2 / c1) * (&2 + &2 / c2) * (&2 + &2 / c3)`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC GAUSSIAN_SUM_PAIRS_PRODUCT THEN
  EXISTS_TAC `\i. exp(--(c1 * (real_of_int i + s1) pow 2))` THEN
  EXISTS_TAC
   `\i (j,k). exp(--(c2 * (real_of_int j + s2 i) pow 2)) *
              exp(--(c3 * (real_of_int k + s3 (i:int) (j:int)) pow 2))` THEN
  ASM_SIMP_TAC[GAUSSIAN_SUM_INT_BOUND; REAL_EXP_POS_LE; FORALL_PAIR_THM] THEN
  CONJ_TAC THENL
   [MAP_EVERY X_GEN_TAC [`i:int`; `t:int#int->bool`] THEN DISCH_TAC THEN
    MATCH_MP_TAC GAUSSIAN_SUM_PAIRS_PRODUCT THEN
    EXISTS_TAC `\j. exp(--(c2 * (real_of_int j + s2 (i:int)) pow 2))` THEN
    EXISTS_TAC
     `\j k. exp(--(c3 * (real_of_int k + s3 (i:int) (j:int)) pow 2))` THEN
    ASM_SIMP_TAC[GAUSSIAN_SUM_INT_BOUND; REAL_EXP_POS_LE; REAL_LE_REFL];
    REWRITE_TAC[GSYM REAL_EXP_ADD; REAL_EXP_MONO_LE] THEN REAL_ARITH_TAC]);;

(* ------------------------------------------------------------------------- *)
(* The comparison test for families on sets of triples of integers: a family *)
(* with such a Gaussian majorant is summable, with an explicit bound for the *)
(* norm of its sum.                                                          *)
(* ------------------------------------------------------------------------- *)

let FAMILY_SUMMABLE_GAUSSIAN_INT_TRIPLES = prove
 (`!(f:int#int#int->real^N) s B c1 c2 c3 s1 (s2:int->real)
   (s3:int->int->real).
        &0 <= B /\ &0 < c1 /\ &0 < c2 /\ &0 < c3 /\
        (!i j k. (i,j,k) IN s
                 ==> norm(f(i,j,k)) <=
                     B * exp(--(c1 * (real_of_int i + s1) pow 2 +
                                c2 * (real_of_int j + s2 i) pow 2 +
                                c3 * (real_of_int k + s3 i j) pow 2)))
        ==> family_summable s f /\
            norm(family_sum s f) <=
            B * (&2 + &2 / c1) * (&2 + &2 / c2) * (&2 + &2 / c3)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!t. FINITE t /\ t SUBSET s
        ==> sum t (\x. norm((f:int#int#int->real^N) x)) <=
            B * (&2 + &2 / c1) * (&2 + &2 / c2) * (&2 + &2 / c3)`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    TRANS_TAC REAL_LE_TRANS
     `sum t (\x. B *
                 (\(i,j,k). exp(--(c1 * (real_of_int i + s1) pow 2 +
                                   c2 * (real_of_int j + s2 i) pow 2 +
                                   c3 * (real_of_int k + s3 i j) pow 2)))
                 x)` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC SUM_LE THEN ASM_REWRITE_TAC[FORALL_PAIR_THM] THEN
      ASM SET_TAC[];
      REWRITE_TAC[SUM_LMUL; ETA_AX] THEN MATCH_MP_TAC REAL_LE_LMUL THEN
      ASM_SIMP_TAC[GAUSSIAN_SUM_INT_TRIPLES_BOUND]];
    ASM_MESON_TAC[FAMILY_SUMMABLE_BOUNDED; FAMILY_SUM_NORM_LE]]);;
