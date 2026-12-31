(* ========================================================================= *)
(* The determinant of Redheffer's matrix is the Mertens function, and so, by *)
(* the Riemann hypothesis, it is O(n^(1/2 + e)) for every e > 0.             *)
(*                                                                           *)
(*   REDHEFFER_DETERMINANT                                                   *)
(*     |- !n. 1 <= n                                                         *)
(*            ==> ring_det real_ring (1..n)                                  *)
(*                  (\i j. if j = 1 \/ i divides j then &1 else &0) =        *)
(*                sum (1..n) mobius                                          *)
(*                                                                           *)
(*   REDHEFFER_DETERMINANT_BOUND                                             *)
(*     |- !e. &0 < e                                                         *)
(*            ==> ?C. !n. 1 <= n                                             *)
(*                        ==> abs(ring_det real_ring (1..n)                  *)
(*                                  (\i j. if j = 1 \/ i divides j           *)
(*                                         then &1 else &0))                 *)
(*                            <= C * &n rpow (&1 / &2 + e)                   *)
(*                                                                           *)
(* Redheffer's matrix R(n) is the n by n matrix of zeros and ones that has a *)
(* one in row i and column j exactly if j = 1 or i divides j. The matrix     *)
(* R(4) is                                                                   *)
(*                                                                           *)
(*   1 1 1 1                                                                 *)
(*   1 1 0 1                                                                 *)
(*   1 0 1 0                                                                 *)
(*   1 0 0 1                                                                 *)
(*                                                                           *)
(* with the determinant -1. The first statement says that det R(n) = M(n),   *)
(* the Mertens function: the sum of the Moebius function mu(k) over the k    *)
(* from 1 to n (here M(4) = 1 - 1 - 1 + 0). This is the theorem of R. M.     *)
(* Redheffer ("Eine explizit loesbare Optimierungsaufgabe", in Numerische    *)
(* Methoden bei Optimierungsaufgaben, Band 3, Birkhaeuser, 1977, 213-216).   *)
(* It is an identity and uses no hypothesis. The second statement is the     *)
(* bound M(n) = O(n^(1/2 + e)) read through the identity: for every e > 0    *)
(* there is a constant C with abs(det R(n)) <= C n^(1/2 + e) for all n >= 1. *)
(* The bound for M(n) follows from the Riemann hypothesis and is equivalent  *)
(* to it (J. E. Littlewood, 1912; see Extras/mertens_function.ml, with the   *)
(* sources there), so the Riemann hypothesis is equivalent to a statement on *)
(* the determinants of matrices of zeros and ones. Here the hypothesis is    *)
(* the theorem RH_MAIN_RIEMANN_HYPOTHESIS of RH/riemann_hypothesis.ml, and   *)
(* the statements have no hypothesis; it enters through                      *)
(* MERTENS_FUNCTION_BOUND_NUM of Extras/mertens_function.ml and into the     *)
(* second statement only. The other direction (that the bound for every      *)
(* e > 0 implies the Riemann hypothesis) is not proved here. In the          *)
(* statements:                                                               *)
(*                                                                           *)
(* - ring_det r s f (Library/ring_det.ml of HOL Light) is the determinant    *)
(*   over the commutative ring r of the square array f, a function of two    *)
(*   indices, on the finite index set s: the sum over the permutations p of  *)
(*   s of the sign of p times the product of the f i (p i) over the i in s.  *)
(*   Here r is real_ring, the ring of the real numbers, and s is 1..n, the   *)
(*   set of the natural numbers from 1 to n.                                 *)
(* - So the size n is a variable of the statements, and the second can say   *)
(*   that one constant C serves for all n. A matrix A:real^N^N of            *)
(*   Multivariate/determinants.ml has its size dimindex(:N) in its type, and *)
(*   a statement on det A speaks of one size; the identity in that form is   *)
(*   REDHEFFER_DETERMINANT_MATRIX below.                                     *)
(* - mobius is the Moebius function (Library/multiplicative.ml), and         *)
(*   sum (1..n) mobius is M(n). i divides j is divisibility of natural       *)
(*   numbers, & embeds the natural numbers in the real numbers, and x rpow y *)
(*   is x^y for real x > 0 and y (Multivariate/transcendentals.ml).          *)
(* - 1 <= n is needed in both statements: the determinant of the empty array *)
(*   is 1 (RING_DET_EMPTY), while M(0) = 0 and &0 rpow y = &0 for y > 0.     *)
(* - The constant C depends on e only.                                       *)
(*                                                                           *)
(* Two more forms of the identity are proved:                                *)
(*                                                                           *)
(*   REDHEFFER_DETERMINANT_INT                                               *)
(*     |- !n. 1 <= n                                                         *)
(*            ==> real_of_int(ring_det integer_ring (1..n)                   *)
(*                              (\i j. if j = 1 \/ i divides j               *)
(*                                     then &1 else &0)) =                   *)
(*                sum (1..n) mobius                                          *)
(*                                                                           *)
(*   REDHEFFER_DETERMINANT_MATRIX                                            *)
(*     |- det((lambda i j. if j = 1 \/ i divides j then &1 else &0)          *)
(*            :real^N^N) =                                                   *)
(*        sum (1..dimindex(:N)) mobius                                       *)
(*                                                                           *)
(* In the first the determinant is taken over the ring of the integers: &1   *)
(* and &0 are the integers one and zero there, the determinant is an         *)
(* integer, and real_of_int embeds the integers in the real numbers. The     *)
(* second is the identity for the matrix of Multivariate/determinants.ml     *)
(* whose size is the dimension of the type N.                                *)
(*                                                                           *)
(* The route. Write [P] for 1 if P holds and 0 otherwise. Let T be the       *)
(* n by n array with T(k,j) = mu(j/k) if k divides j, and 0 otherwise.       *)
(* - T is upper triangular, as k divides j only if k <= j, with mu(1) = 1 on *)
(*   the diagonal; so det T = 1 (RING_DET_UPPERTRIANGULAR).                  *)
(* - The product R T has the entry [i = j] + [i >= 2] mu(j) in row i and     *)
(*   column j (REDHEFFER_ENTRY): this entry is the sum of mu(j/k) over the   *)
(*   divisors k of j with k = 1 or i dividing k. For i = 1 these are all the *)
(*   divisors of j, and the sum is [j = 1]. For i >= 2 the divisor k = 1     *)
(*   gives mu(j), and the divisors k that are multiples of i give [i = j]    *)
(*   (REDHEFFER_MOBIUS_BETWEEN: there are none unless i divides j; and if    *)
(*   j = i m, then j/k runs over the divisors of m, and the sum of mu over   *)
(*   the divisors of m is [m = 1], DIVISORSUM_MOBIUS of                      *)
(*   Library/multiplicative.ml).                                             *)
(* - So R T = I + u v, the identity plus the product of the column           *)
(*   u(i) = [i >= 2] and the row v(j) = mu(j). For rectangular arrays P and  *)
(*   Q, det(I + P Q) = det(I + Q P) (the Weinstein-Aronszajn identity,       *)
(*   RING_DET_WEINSTEIN_ARONSZAJN). With P = u and Q = v the second          *)
(*   determinant has the size 1, and it is 1 + the sum of mu(i) [i >= 2]     *)
(*   over the i from 1 to n, which is M(n), as mu(1) = 1.                    *)
(* - det R = det R det T = det(R T) = M(n) (RING_DET_MUL). This is           *)
(*   REDHEFFER_DETERMINANT, and REDHEFFER_DETERMINANT_BOUND is               *)
(*   MERTENS_FUNCTION_BOUND_NUM for it.                                      *)
(* - Over the integers: the determinant over the real numbers of an array of *)
(*   integers is the image of its determinant over the integers              *)
(*   (RING_DET_REAL_OF_INT of ANT/regulator.ml). For a matrix A:real^N^N,    *)
(*   det A is the determinant over real_ring of the array of its entries on  *)
(*   1..dimindex(:N), the same sum over the permutations (DET_RING_DET).     *)
(*                                                                           *)
(* Lemmas:                                                                   *)
(*   REDHEFFER_MOBIUS_BETWEEN  the sum of mu(j/k) over the k with i | k and  *)
(*                             k | j is [i = j]                              *)
(*   REDHEFFER_ENTRY           the entries of R T                            *)
(*   DET_RING_DET              det A as a determinant of Library/ring_det.ml *)
(*                                                                           *)
(* Needs: Extras/mertens_function.ml (MERTENS_FUNCTION_BOUND_NUM). Of HOL    *)
(* Light: Library/ring_det.ml (ring_det, ring_sign, RING_DET_MUL,            *)
(* RING_DET_UPPERTRIANGULAR, RING_DET_WEINSTEIN_ARONSZAJN, RING_DET_SING,    *)
(* RING_DET_EQ), Library/ringtheory.ml (real_ring, integer_ring,             *)
(* REAL_RING_CLAUSES, REAL_RING_SUM, REAL_RING_PRODUCT), ANT/regulator.ml    *)
(* (RING_DET_REAL_OF_INT), Library/multiplicative.ml (mobius,                *)
(* DIVISORSUM_MOBIUS, MOBIUS_1), Library/prime.ml (DIVIDES_TRANS,            *)
(* DIVIDES_LMUL, FINITE_DIVISORS), Library/products.ml (PRODUCT_EQ_1),       *)
(* Library/permutations.ml (sign), Multivariate/determinants.ml (det),       *)
(* Multivariate/transcendentals.ml (rpow) and the core (DIVIDES_LE_STRONG,   *)
(* DIVIDES_DIV_SELF, DIVIDES_DIV_DIVIDES, DIV_BY_DIV and MULT_DIV of int.ml, *)
(* SUM_EQ_GENERAL_INVERSES, SUM_UNION and SUM_RESTRICT_SET of iterate.ml,    *)
(* LAMBDA_BETA and DIMINDEX_GE_1 of cart.ml). The load of                    *)
(* Extras/mertens_function.ml reads all of these files.                      *)
(* Priority: real.                                                           *)
(* ========================================================================= *)

type_invention_error := false;;
needs "Extras/mertens_function.ml";;
type_invention_error := false;;
needs "Library/permutations.ml";;
needs "Library/products.ml";;
needs "Library/prime.ml";;
needs "Library/multiplicative.ml";;
needs "Library/ringtheory.ml";;
needs "Library/ring_det.ml";;
needs "Multivariate/determinants.ml";;
needs "Multivariate/transcendentals.ml";;
needs "ANT/regulator.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* REDHEFFER_MOBIUS_BETWEEN: for i, j >= 1 the sum of mu(j/k) over the k     *)
(* that divide j and are multiples of i is 1 if i = j and 0 otherwise. If i  *)
(* does not divide j there is no such k, and i = j is false. If j = i m, the *)
(* map k -> j/k carries these k to the divisors d of m and back              *)
(* (j/(j/k) = k; i divides k exactly if j/k divides j/i = m:                 *)
(* DIVIDES_DIV_DIVIDES), so the sum is that of mu(d) over the divisors d of  *)
(* m, which is 1 if m = 1 and 0 otherwise (DIVISORSUM_MOBIUS); and m = 1     *)
(* exactly if i = j.                                                         *)
(* ------------------------------------------------------------------------- *)

let REDHEFFER_MOBIUS_BETWEEN = prove
 (`!i j. 1 <= i /\ 1 <= j
         ==> sum {k | k divides j /\ i divides k} (\k. mobius(j DIV k)) =
             if i = j then &1 else &0`,
  REPEAT STRIP_TAC THEN ASM_CASES_TAC `(i:num) divides j` THENL
   [ALL_TAC;
    SUBGOAL_THEN `{k | k divides j /\ i divides k} = {}` SUBST1_TAC THENL
     [REWRITE_TAC[EXTENSION; IN_ELIM_THM; NOT_IN_EMPTY] THEN
      ASM_MESON_TAC[DIVIDES_TRANS];
      REWRITE_TAC[SUM_CLAUSES] THEN ASM_MESON_TAC[DIVIDES_REFL]]] THEN
  FIRST_X_ASSUM(X_CHOOSE_THEN `m:num` SUBST_ALL_TAC o
    GEN_REWRITE_RULE I [divides]) THEN
  SUBGOAL_THEN `~(i = 0) /\ ~(m = 0) /\ 1 <= m /\ ~(i * m = 0)`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[MULT_EQ_0; ARITH_RULE `1 <= m <=> ~(m = 0)`] THEN
    UNDISCH_TAC `1 <= i * m` THEN UNDISCH_TAC `1 <= i` THEN
    REWRITE_TAC[ARITH_RULE `1 <= m <=> ~(m = 0)`; MULT_EQ_0] THEN
    CONV_TAC TAUT;
    ALL_TAC] THEN
  MATCH_MP_TAC EQ_TRANS THEN
  EXISTS_TAC `sum {d | d divides m} (\d. mobius d)` THEN CONJ_TAC THENL
   [MATCH_MP_TAC SUM_EQ_GENERAL_INVERSES THEN
    MAP_EVERY EXISTS_TAC
     [`\k:num. (i * m) DIV k`; `\d:num. (i * m) DIV d`] THEN
    REWRITE_TAC[IN_ELIM_THM] THEN CONJ_TAC THENL
     [X_GEN_TAC `d:num` THEN DISCH_TAC THEN
      SUBGOAL_THEN `(d:num) divides (i * m)` ASSUME_TAC THENL
       [ASM_MESON_TAC[DIVIDES_LMUL]; ALL_TAC] THEN
      ASM_SIMP_TAC[DIVIDES_DIV_SELF; DIV_BY_DIV] THEN
      ASM_SIMP_TAC[MULT_DIV] THEN CONV_TAC NUMBER_RULE;
      X_GEN_TAC `k:num` THEN STRIP_TAC THEN
      ASM_SIMP_TAC[DIV_BY_DIV] THEN
      MP_TAC(SPECL [`(i:num) * m`; `k:num`; `m:num`] DIVIDES_DIV_DIVIDES) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
      UNDISCH_TAC `(i:num) divides k` THEN CONV_TAC NUMBER_RULE];
    ASM_SIMP_TAC[DIVISORSUM_MOBIUS] THEN
    GEN_REWRITE_TAC
     (RAND_CONV o RATOR_CONV o RATOR_CONV o RAND_CONV o LAND_CONV)
     [ARITH_RULE `i = i * 1`] THEN
    ASM_REWRITE_TAC[EQ_MULT_LCANCEL] THEN MESON_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* REDHEFFER_ENTRY: for 1 <= i and 1 <= j <= n the sum over the k from 1 to  *)
(* n of R(i,k) T(k,j), where R(i,k) = [k = 1 or i divides k] and             *)
(* T(k,j) = mu(j/k) [k divides j], is [i = j] + [i >= 2] mu(j). The sum is   *)
(* that of mu(j/k) over the divisors k of j with k = 1 or i dividing k (a    *)
(* divisor of j is at most j <= n). For i = 1 these are all the divisors of  *)
(* j, and REDHEFFER_MOBIUS_BETWEEN with i = 1 gives [1 = j]. For i >= 2 the  *)
(* set is the disjoint union of {1} and of the divisors of j that are        *)
(* multiples of i: the first gives mu(j), the second [i = j] by              *)
(* REDHEFFER_MOBIUS_BETWEEN.                                                 *)
(* ------------------------------------------------------------------------- *)

let REDHEFFER_ENTRY = prove
 (`!n i j. 1 <= i /\ 1 <= j /\ j <= n
           ==> sum (1..n)
                   (\k. (if k = 1 \/ i divides k then &1 else &0) *
                        (if k divides j then mobius(j DIV k) else &0)) =
               (if i = j then &1 else &0) +
               (if 2 <= i then &1 else &0) * mobius j`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[MESON[REAL_MUL_LID; REAL_MUL_LZERO; REAL_MUL_RZERO]
   `(if p then &1 else &0) * (if q then x else &0) =
    if q /\ p then x else &0`] THEN
  REWRITE_TAC[GSYM SUM_RESTRICT_SET] THEN
  SUBGOAL_THEN
   `{k | k IN 1..n /\ k divides j /\ (k = 1 \/ i divides k)} =
    {k | k divides j /\ (k = 1 \/ i divides k)}`
  SUBST1_TAC THENL
   [REWRITE_TAC[EXTENSION; IN_ELIM_THM; IN_NUMSEG] THEN X_GEN_TAC `k:num` THEN
    ASM_CASES_TAC `(k:num) divides j` THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC(TAUT `p ==> (p /\ q <=> q)`) THEN
    FIRST_X_ASSUM(MP_TAC o MATCH_MP DIVIDES_LE_STRONG) THEN ASM_ARITH_TAC;
    ALL_TAC] THEN
  ASM_CASES_TAC `i = 1` THENL
   [ASM_REWRITE_TAC[DIVIDES_1; ARITH_RULE `~(2 <= 1)`; REAL_MUL_LZERO;
                    REAL_ADD_RID] THEN
    MP_TAC(SPECL [`1`; `j:num`] REDHEFFER_MOBIUS_BETWEEN) THEN
    ASM_REWRITE_TAC[DIVIDES_1; LE_REFL];
    ALL_TAC] THEN
  SUBGOAL_THEN `2 <= i` ASSUME_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  ASM_REWRITE_TAC[REAL_MUL_LID] THEN
  SUBGOAL_THEN
   `{k | k divides j /\ (k = 1 \/ i divides k)} =
    {1} UNION {k | k divides j /\ i divides k}`
  SUBST1_TAC THENL
   [REWRITE_TAC[EXTENSION; IN_ELIM_THM; IN_UNION; IN_SING] THEN
    MESON_TAC[DIVIDES_1];
    ALL_TAC] THEN
  SUBGOAL_THEN `FINITE {k | k divides j /\ i divides k}` ASSUME_TAC THENL
   [MATCH_MP_TAC FINITE_SUBSET THEN EXISTS_TAC `{k:num | k divides j}` THEN
    ASM_SIMP_TAC[FINITE_DIVISORS; ARITH_RULE `1 <= j ==> ~(j = 0)`] THEN
    SET_TAC[];
    ALL_TAC] THEN
  W(MP_TAC o PART_MATCH (lhand o rand) SUM_UNION o lhand o snd) THEN
  ASM_REWRITE_TAC[FINITE_SING] THEN ANTS_TAC THENL
   [REWRITE_TAC[SET_RULE `DISJOINT {a:num} s <=> ~(a IN s)`; IN_ELIM_THM;
                DIVIDES_ONE] THEN
    ASM_ARITH_TAC;
    DISCH_THEN SUBST1_TAC] THEN
  ASM_SIMP_TAC[REDHEFFER_MOBIUS_BETWEEN; ARITH_RULE `2 <= i ==> 1 <= i`;
               SUM_SING; DIV_1] THEN
  REAL_ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* REDHEFFER_DETERMINANT: det R(n) = M(n) for n >= 1. By RING_DET_MUL the    *)
(* determinant of the array of the sums of REDHEFFER_ENTRY is det R det T.   *)
(* The array T is upper triangular, as T(k,j) = 0 unless k divides j, and    *)
(* then k <= j; its diagonal entries are mu(k/k) = mu(1) = 1, so det T = 1   *)
(* (RING_DET_UPPERTRIANGULAR). By REDHEFFER_ENTRY the product is the array   *)
(* [i = j] + [i >= 2] mu(j), which is the left side of                       *)
(* RING_DET_WEINSTEIN_ARONSZAJN for the index sets 1..n and {0}, with        *)
(* p(i,0) = [i >= 2] and q(0,j) = mu(j). The right side is the determinant   *)
(* on {0} of 1 + the sum of mu(i) [i >= 2] over the i from 1 to n            *)
(* (RING_DET_SING). The term i = 1 of that sum is 0, and mu(1) = 1 takes its *)
(* place: the value is M(n).                                                 *)
(*                                                                           *)
(* REDHEFFER_DETERMINANT_BOUND: the bound of MERTENS_FUNCTION_BOUND_NUM of   *)
(* Extras/mertens_function.ml for abs(M(n)), with the same constant.         *)
(* ------------------------------------------------------------------------- *)

let REDHEFFER_DETERMINANT = prove
 (`!n. 1 <= n
       ==> ring_det real_ring (1..n)
                    (\i j. if j = 1 \/ i divides j then &1 else &0) =
           sum (1..n) mobius`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`real_ring`; `1..n`;
    `\i j:num. if j = 1 \/ i divides j then &1 else &0:real`;
    `\k j:num. if k divides j then mobius(j DIV k) else &0`]
   RING_DET_MUL) THEN
  REWRITE_TAC[REAL_RING_CLAUSES; IN_UNIV; FINITE_NUMSEG; REAL_RING_SUM] THEN
  SUBGOAL_THEN
   `ring_det real_ring (1..n)
             (\k j. if k divides j then mobius(j DIV k) else &0) = &1`
  SUBST1_TAC THENL
   [W(MP_TAC o PART_MATCH (lhand o rand) RING_DET_UPPERTRIANGULAR o
      lhand o snd) THEN
    REWRITE_TAC[FINITE_NUMSEG; IN_NUMSEG; REAL_RING_CLAUSES;
                REAL_RING_PRODUCT] THEN
    ANTS_TAC THENL
     [REPEAT STRIP_TAC THEN COND_CASES_TAC THEN REWRITE_TAC[] THEN
      FIRST_X_ASSUM(MP_TAC o MATCH_MP DIVIDES_LE_STRONG) THEN ASM_ARITH_TAC;
      DISCH_THEN SUBST1_TAC THEN MATCH_MP_TAC PRODUCT_EQ_1 THEN
      REWRITE_TAC[IN_NUMSEG; DIVIDES_REFL] THEN
      SIMP_TAC[DIV_REFL; ARITH_RULE `1 <= i ==> ~(i = 0)`; MOBIUS_1]];
    REWRITE_TAC[REAL_MUL_RID] THEN DISCH_THEN(SUBST1_TAC o SYM)] THEN
  MP_TAC(ISPECL
   [`real_ring`; `1..n`; `{0}`;
    `\(i:num) (j:num). if 2 <= i then &1 else &0:real`;
    `\(j:num) (i:num). mobius i`] RING_DET_WEINSTEIN_ARONSZAJN) THEN
  REWRITE_TAC[REAL_RING_CLAUSES; IN_UNIV; FINITE_NUMSEG; FINITE_SING;
              REAL_RING_SUM; SUM_SING] THEN
  SIMP_TAC[RING_DET_SING; REAL_RING_CLAUSES; IN_UNIV] THEN
  DISCH_TAC THEN MATCH_MP_TAC EQ_TRANS THEN
  EXISTS_TAC
   `ring_det real_ring (1..n)
     (\i i'. (if i = i' then &1 else &0) +
             (if 2 <= i then &1 else &0) * mobius i')` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC RING_DET_EQ THEN REWRITE_TAC[IN_NUMSEG] THEN
    REPEAT STRIP_TAC THEN MATCH_MP_TAC REDHEFFER_ENTRY THEN
    ASM_REWRITE_TAC[];
    ASM_REWRITE_TAC[]] THEN
  ASM_SIMP_TAC[SUM_CLAUSES_LEFT; MOBIUS_1; ARITH_RULE `~(2 <= 1)`] THEN
  REWRITE_TAC[REAL_MUL_RZERO; REAL_ADD_LID; ARITH_RULE `1 + 1 = 2`] THEN
  AP_TERM_TAC THEN MATCH_MP_TAC SUM_EQ_NUMSEG THEN
  SIMP_TAC[REAL_MUL_RID]);;

let REDHEFFER_DETERMINANT_BOUND = prove
 (`!e. &0 < e
       ==> ?C. !n. 1 <= n
                   ==> abs(ring_det real_ring (1..n)
                             (\i j. if j = 1 \/ i divides j then &1 else &0))
                       <= C * &n rpow (&1 / &2 + e)`,
  GEN_TAC THEN DISCH_THEN(MP_TAC o MATCH_MP MERTENS_FUNCTION_BOUND_NUM) THEN
  MATCH_MP_TAC MONO_EXISTS THEN SIMP_TAC[REDHEFFER_DETERMINANT]);;

(* ------------------------------------------------------------------------- *)
(* REDHEFFER_DETERMINANT_INT: the identity over the ring of the integers.    *)
(* The array of the integers one and zero is carried by real_of_int to the   *)
(* array of the real numbers one and zero, and the determinant over the real *)
(* numbers of the image is the image of the determinant over the integers    *)
(* (RING_DET_REAL_OF_INT).                                                   *)
(* ------------------------------------------------------------------------- *)

let REDHEFFER_DETERMINANT_INT = prove
 (`!n. 1 <= n
       ==> real_of_int(ring_det integer_ring (1..n)
                         (\i j. if j = 1 \/ i divides j then &1 else &0)) =
           sum (1..n) mobius`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(SUBST1_TAC o SYM o MATCH_MP REDHEFFER_DETERMINANT) THEN
  SIMP_TAC[GSYM RING_DET_REAL_OF_INT; FINITE_NUMSEG] THEN
  MATCH_MP_TAC RING_DET_EQ THEN REPEAT STRIP_TAC THEN REWRITE_TAC[] THEN
  COND_CASES_TAC THEN REWRITE_TAC[int_of_num_th]);;

(* ------------------------------------------------------------------------- *)
(* DET_RING_DET: for a matrix A:real^N^N, det A                              *)
(* (Multivariate/determinants.ml) is the determinant of Library/ring_det.ml  *)
(* over real_ring of the array of the entries A$i$j on the index set         *)
(* 1..dimindex(:N). Both are by definition the sum over the permutations p   *)
(* of 1..dimindex(:N) of the sign of p times the product of the A$i$(p i);   *)
(* the sign of the one is the real number sign p and that of the other is    *)
(* ring_sign real_ring p, which is 1 for an even and -1 for an odd           *)
(* permutation as well.                                                      *)
(*                                                                           *)
(* REDHEFFER_DETERMINANT_MATRIX: the identity for the matrix of real^N^N     *)
(* with the entries of Redheffer's matrix, of the size dimindex(:N) >= 1     *)
(* (DIMINDEX_GE_1). By DET_RING_DET its determinant is that of the array of  *)
(* its entries, which are those of R (LAMBDA_BETA), and                      *)
(* REDHEFFER_DETERMINANT applies.                                            *)
(* ------------------------------------------------------------------------- *)

let DET_RING_DET = prove
 (`!A:real^N^N. det A = ring_det real_ring (1..dimindex(:N)) (\i j. A$i$j)`,
  GEN_TAC THEN
  REWRITE_TAC[det; ring_det; REAL_RING_SUM; REAL_RING_PRODUCT;
              REAL_RING_CLAUSES; ring_sign; sign] THEN
  MATCH_MP_TAC SUM_EQ THEN REWRITE_TAC[IN_ELIM_THM] THEN
  REPEAT STRIP_TAC THEN COND_CASES_TAC THEN REWRITE_TAC[]);;

let REDHEFFER_DETERMINANT_MATRIX = prove
 (`det((lambda i j. if j = 1 \/ i divides j then &1 else &0):real^N^N) =
   sum (1..dimindex(:N)) mobius`,
  REWRITE_TAC[DET_RING_DET] THEN
  MP_TAC(SPEC `dimindex(:N)` REDHEFFER_DETERMINANT) THEN
  REWRITE_TAC[DIMINDEX_GE_1] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  MATCH_MP_TAC RING_DET_EQ THEN SIMP_TAC[IN_NUMSEG; LAMBDA_BETA]);;

prioritize_real();;
prioritize_num();;
