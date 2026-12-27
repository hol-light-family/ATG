(* ========================================================================= *)
(* The analytic core of Beal/pbeal_x4b.ml: Gaussian sums over the integer    *)
(* points for a positive definite quadratic form on a finite index set, and  *)
(* the number of integer points in a ball that follows from them, with the   *)
(* sharp constant.                                                           *)
(*                                                                           *)
(* Main result (PBEAL_X4B_COUNT). Let s be a finite index set of any type K  *)
(* with D = #s >= 64, A a symmetric positive definite real matrix on s       *)
(* (pbeal_x4b_pd s A) with diagonal entries at most M, Q the quadratic form  *)
(* of A (pbeal_x4b_qf s A), and R > 0 with 90 D^2 M <= R^2. Then some finite *)
(* set U of integer points (functions K->real with integer values on s and   *)
(* 0 elsewhere: pbeal_x4b_lat s) with Q <= R^2 on U has                      *)
(*   #U >= exp(D (log(R / sqrt D) + log(2 pi e) / 2) - log(det A) / 2        *)
(*             - 4 sqrt D - log 2).                                          *)
(* The main term is the logarithm of the volume of the ball of radius R in   *)
(* dimension D divided by the covolume sqrt(det A), up to O(log D).          *)
(*                                                                           *)
(* Method: a Gaussian sum and the theta inversion; no ball volume, no        *)
(* Stirling, no measure in variable dimension. It serves PBEAL_X4_BALL of    *)
(* Beal/pbeal_x4b.ml (HEIGHT, Section 7.2, the lemma on alphabets).          *)
(*                                                                           *)
(* Proof.                                                                    *)
(* Part A. From THETA_INVERSION_EVEN (Multivariate/poisson_summation.ml):    *)
(* for 0 < c <= 1 and every real s the sum over the integers z of            *)
(* exp(-c (z + s)^2) lies between sqrt(pi/c) (1 - c) and sqrt(pi/c) (1 + c)  *)
(* (PBEAL_X4B_THETA_1D), in the form of bounds for finite sets of integers   *)
(* (PBEAL_X4B_THETA_UPPER, PBEAL_X4B_THETA_LOWER).                           *)
(* Part B. For A positive definite on s with diagonal entries at most M, and *)
(* be > 0 with be M <= 1: det A > 0, every finite set U of integer points    *)
(* has                                                                       *)
(*   sum over U of exp(-be Q(m)) sqrt(det A) <= (sqrt(pi/be) (1 + be M))^#s  *)
(* (PBEAL_X4B_GAUSS_UPPER), and for every e > 0 some finite U has            *)
(*   sum over U of exp(-be Q(m)) sqrt(det A) >= (sqrt(pi/be) (1 - be M))^#s  *)
(*   - e                                                                     *)
(* (PBEAL_X4B_GAUSS_LOWER). By induction on s: one variable is summed by     *)
(* Part A after completing the square, the rest is the Schur complement      *)
(* (QUADRATIC_FORM_COMPLETE_SQUARE, QUADRATIC_FORM_SCHUR_POSITIVE,           *)
(* REAL_DET_SCHUR_COMPLEMENT of ANT/linear_forms.ml); the pivots are at most *)
(* M because the diagonal of a Schur complement does not increase. The       *)
(* induction takes the place of a triangular decomposition, which is never   *)
(* named; the product of the pivots is det A by the determinant lemma, so    *)
(* no Gram-Schmidt process is needed. The error per variable is the crude    *)
(* be * pivot.                                                               *)
(* Part C. Chernoff on both sides (PBEAL_X4B_CHERNOFF): for be1 <= be <=     *)
(* be2 some finite set U of integer points with Q <= r has                   *)
(*   #U exp(-be r1) sqrt(det A) >= (sqrt(pi/be) (1 - be M))^#s - e           *)
(*      - exp((be2 - be) r1) (sqrt(pi/be2) (1 + be2 M))^#s                   *)
(*      - exp(-(be - be1) r) (sqrt(pi/be1) (1 + be1 M))^#s.                  *)
(* Part D. The calculus (PBEAL_X4B_PARAMS, PBEAL_X4B_COUNT). With de =       *)
(* 4 / sqrt D (at most 1/2), be = D (1 + de) / (2 R^2), be2 = be (1 + de),   *)
(* be1 = be (1 - de / 2), r = R^2, r1 = R^2 (1 - de) / (1 + de) and P =      *)
(* sqrt(pi/be)^D: D be M <= 1/120, so the first term is at least (79/80) P   *)
(* (Bernoulli), the second at most exp(-D de^2 / 4 + 1/80) P = exp(-4 +      *)
(* 1/80) P <= (41/640) P (by log(1 + x) >= x - x^2 / 2), the third at most   *)
(* exp(-D de^2 / 8 + 1/80) P = exp(-2 + 1/80) P <= (41/160) P (by            *)
(* -log(1 - u) <= u + u^2 for u <= 1/2); with e = P / 10 the right side of   *)
(* Part C is at least P / 2, and exp(be r1) P = exp(D (1 - de) / 2) P is at  *)
(* least exp(D (log(R / sqrt D) + log(2 pi e) / 2) - 4 sqrt D) because       *)
(* log(1 + de) <= de and D de = 4 sqrt D.                                    *)
(*                                                                           *)
(* The constants pbeal_x4b_zint, pbeal_x4b_lat, pbeal_x4b_qf, pbeal_x4b_pd,  *)
(* pbeal_x4b_drop, pbeal_x4b_put are internal to this file and               *)
(* Beal/pbeal_x4b.ml. Of general use: the two GAUSS theorems are the         *)
(* Gaussian lattice sum with relative error (1 +- be M)^dim for any          *)
(* positive definite form in any dimension (the index set is a variable).    *)
(* Inputs: Multivariate/poisson_summation.ml (THETA_INVERSION_EVEN),         *)
(* ANT/linear_forms.ml (the Schur complement), Library/ring_det.ml           *)
(* (ring_det).                                                               *)
(*                                                                           *)
(* Overload priority: prioritize_real, then prioritize_num (numerals are     *)
(* natural numbers unless the context forces reals).                         *)
(* ========================================================================= *)

needs "Beal/pbeal_prelude.ml";;
needs "Library/ring_det.ml";;
needs "Multivariate/poisson_summation.ml";;
needs "ANT/linear_forms.ml";;

prioritize_real();;
prioritize_num();;

(* ------------------------------------------------------------------------- *)
(* Part A. The Gaussian sum over the integers with a shift: from the theta   *)
(* inversion, for 0 < c <= 1 the sum over z in Z of exp(-c (z + s)^2) lies   *)
(* between sqrt(pi/c) (1 - c) and sqrt(pi/c) (1 + c), uniformly in s.        *)
(* ------------------------------------------------------------------------- *)

let PBEAL_X4B_THETA_1D = prove
 (`!c s. &0 < c /\ c <= &1
         ==> ?S. ((\n. exp(--(c * (&n + s) pow 2)) +
                       exp(--(c * (&n + &1 - s) pow 2))) real_sums S)
                 (from 0) /\
                 sqrt(pi / c) * (&1 - c) <= S /\
                 S <= sqrt(pi / c) * (&1 + c)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`c / pi`; `s:real`] THETA_INVERSION_EVEN) THEN
  ASM_SIMP_TAC[REAL_LT_DIV; PI_POS] THEN
  SUBGOAL_THEN `!x. pi * c / pi * x = c * x` (fun th -> REWRITE_TAC[th]) THENL
   [MP_TAC PI_POS THEN CONV_TAC REAL_FIELD; ALL_TAC] THEN
  ABBREV_TAC `L = pi / (c / pi)` THEN
  SUBGOAL_THEN `!n. pi * &n pow 2 / (c / pi) = &n pow 2 * L`
   (fun th -> REWRITE_TAC[th])
  THENL [EXPAND_TAC "L" THEN REWRITE_TAC[real_div] THEN REAL_ARITH_TAC;
         ALL_TAC] THEN
  SUBGOAL_THEN `inv(sqrt(c / pi)) = sqrt(pi / c)` SUBST1_TAC THENL
   [REWRITE_TAC[GSYM SQRT_INV; REAL_INV_DIV]; ALL_TAC] THEN
  ABBREV_TAC
   `q = real_infsum (from 1)
          (\n. exp(--(&n pow 2 * L)) * cos(&2 * pi * &n * s))` THEN
  STRIP_TAC THEN EXISTS_TAC `sqrt(pi / c) * (&1 + &2 * q)` THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `abs q <= c / &8` ASSUME_TAC THENL
   [ALL_TAC;
    ASM_SMT_TAC[REAL_LE_LMUL; SQRT_POS_LE; REAL_LE_DIV; PI_POS_LE]] THEN
  SUBGOAL_THEN `&9 / c <= L` ASSUME_TAC THENL
   [EXPAND_TAC "L" THEN REWRITE_TAC[real_div; REAL_INV_MUL; REAL_INV_INV;
      REAL_ARITH `(p:real) * ic * p = (p * p) * ic`] THEN
    MATCH_MP_TAC REAL_LE_RMUL THEN
    ASM_SIMP_TAC[REAL_LE_INV_EQ; REAL_LT_IMP_LE] THEN
    MATCH_MP_TAC(REAL_ARITH `&3 <= p /\ &3 * &3 <= p * p ==> &9 <= p * p`) THEN
    SUBGOAL_THEN `&3 <= pi` ASSUME_TAC THENL
     [MP_TAC PI_APPROX_32 THEN REAL_ARITH_TAC; ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC REAL_LE_MUL2 THEN
    ASM_REWRITE_TAC[] THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 < L` ASSUME_TAC THENL
   [ASM_SMT_TAC[REAL_LT_DIV];
    ALL_TAC] THEN
  ABBREV_TAC `r = exp(--L)` THEN
  SUBGOAL_THEN `&0 < r /\ r <= c / &9` STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[REAL_EXP_POS_LT; REAL_EXP_NEG; REAL_INV_DIV; REAL_LE_INV2;
     REAL_LT_DIV; REAL_EXP_LE_X];
    ALL_TAC] THEN
  SUBGOAL_THEN `r < &1` ASSUME_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  TRANS_TAC REAL_LE_TRANS `r pow 1 / (&1 - r)` THEN CONJ_TAC THENL
   [MATCH_MP_TAC REAL_SERIES_BOUND THEN
    MAP_EVERY EXISTS_TAC
     [`\n. exp(--(&n pow 2 * L)) * cos(&2 * pi * &n * s)`;
      `\k:num. r pow k`; `from 1`] THEN
    REPEAT CONJ_TAC THENL
     [EXPAND_TAC "q" THEN ASM_REWRITE_TAC[REAL_SUMS_INFSUM];
      MATCH_MP_TAC REAL_SUMS_GP THEN ASM_REAL_ARITH_TAC;
      X_GEN_TAC `k:num` THEN REWRITE_TAC[IN_FROM] THEN DISCH_TAC THEN
      REWRITE_TAC[REAL_ABS_MUL; REAL_ABS_EXP] THEN
      TRANS_TAC REAL_LE_TRANS `exp(--(&k pow 2 * L)) * &1` THEN
      CONJ_TAC THENL
       [ASM_SIMP_TAC[REAL_LE_LMUL; REAL_EXP_POS_LE; COS_BOUND];
        ALL_TAC] THEN
      EXPAND_TAC "r" THEN
      REWRITE_TAC[GSYM REAL_EXP_N; REAL_MUL_RID; REAL_EXP_MONO_LE;
        REAL_ARITH `--(k2 * L) <= k * --L <=> k * L <= k2 * L`] THEN
      MATCH_MP_TAC REAL_LE_RMUL THEN ASM_SIMP_TAC[REAL_LT_IMP_LE;
        REAL_POW_2] THEN
      GEN_REWRITE_TAC LAND_CONV [GSYM REAL_MUL_LID] THEN
      ASM_SIMP_TAC[REAL_LE_RMUL; REAL_POS; REAL_OF_NUM_LE]];
    ASM_SIMP_TAC[REAL_POW_1; REAL_LE_LDIV_EQ; REAL_SUB_LT] THEN
    SUBGOAL_THEN `r * (&1 + c / &8) <= c / &9 * &9 / &8` MP_TAC THENL
     [MATCH_MP_TAC REAL_LE_MUL2 THEN ASM_REAL_ARITH_TAC;
      REAL_ARITH_TAC]]);;

let pbeal_x4b_zint = new_definition
 `pbeal_x4b_zint N =
    IMAGE (\n. &n) (0..N) UNION IMAGE (\n. --(&n + &1)) (0..N)`;;

let PBEAL_X4B_ZINT = prove
 (`!N. FINITE(pbeal_x4b_zint N) /\
       (!z. z IN pbeal_x4b_zint N ==> integer z) /\
       (!z. integer z /\ abs z <= &N ==> z IN pbeal_x4b_zint N) /\
       (!c s. sum (pbeal_x4b_zint N) (\z. exp(--(c * (z + s) pow 2))) =
              sum (0..N) (\n. exp(--(c * (&n + s) pow 2)) +
                              exp(--(c * (&n + &1 - s) pow 2))))`,
  GEN_TAC THEN SIMP_TAC[pbeal_x4b_zint; FINITE_UNION; FINITE_IMAGE;
    FINITE_NUMSEG] THEN
  REPEAT CONJ_TAC THENL
   [REWRITE_TAC[IN_UNION; IN_IMAGE] THEN REPEAT STRIP_TAC THEN
    ASM_SIMP_TAC[INTEGER_CLOSED];
    X_GEN_TAC `z:real` THEN REWRITE_TAC[integer] THEN
    DISCH_THEN(CONJUNCTS_THEN2 (X_CHOOSE_TAC `n:num`) ASSUME_TAC) THEN
    REWRITE_TAC[IN_UNION; IN_IMAGE; IN_NUMSEG; LE_0] THEN
    ASM_CASES_TAC `&0 <= z` THENL
     [ASM_SMT_TAC[];
      DISJ2_TAC THEN EXISTS_TAC `n - 1` THEN
      ASM_SMT_TAC[]];
    REPEAT GEN_TAC THEN
    W(MP_TAC o PART_MATCH (lhand o rand) SUM_UNION o lhand o snd) THEN
    SIMP_TAC[FINITE_IMAGE; FINITE_NUMSEG] THEN ANTS_TAC THENL
     [REWRITE_TAC[SET_RULE
       `DISJOINT (IMAGE (f:A->B) s) (IMAGE g s) <=>
        !x y. x IN s /\ y IN s ==> ~(f x = g y)`] THEN
      ASM_SMT_TAC[];
      DISCH_THEN SUBST1_TAC] THEN
    SIMP_TAC[SUM_ADD_NUMSEG] THEN BINOP_TAC THEN
    ASM_SMT_TAC[SUM_IMAGE; SUM_EQ_NUMSEG; o_THM]]);;

let PBEAL_X4B_THETA_UPPER = prove
 (`!c s Z0. &0 < c /\ c <= &1 /\ FINITE Z0 /\ (!z. z IN Z0 ==> integer z)
            ==> sum Z0 (\z. exp(--(c * (z + s) pow 2)))
                <= sqrt(pi / c) * (&1 + c)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPEC_ALL PBEAL_X4B_THETA_1D) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `S:real` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL [`\z:real. abs z`; `Z0:real->bool`]
    UPPER_BOUND_FINITE_SET_REAL) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_TAC `B:real`) THEN
  MP_TAC(SPEC `B:real` REAL_ARCH_SIMPLE) THEN
  DISCH_THEN(X_CHOOSE_TAC `N:num`) THEN
  TRANS_TAC REAL_LE_TRANS `S:real` THEN ASM_REWRITE_TAC[] THEN
  TRANS_TAC REAL_LE_TRANS
   `sum (pbeal_x4b_zint N) (\z. exp(--(c * (z + s) pow 2)))` THEN
  CONJ_TAC THENL
   [ASM_SMT_TAC[SUM_SUBSET_SIMPLE; PBEAL_X4B_ZINT; REAL_EXP_POS_LE];
    REWRITE_TAC[PBEAL_X4B_ZINT] THEN
    ASM_SMT_TAC[REAL_INFSUM_UNIQUE; REAL_PARTIAL_SUMS_LE_INFSUM;
      FROM_INTER_NUMSEG; REAL_EXP_POS_LE; real_summable]]);;

let PBEAL_X4B_THETA_LOWER = prove
 (`!c s e. &0 < c /\ c <= &1 /\ &0 < e
           ==> ?Z0. FINITE Z0 /\ (!z. z IN Z0 ==> integer z) /\
                    sqrt(pi / c) * (&1 - c) - e
                    <= sum Z0 (\z. exp(--(c * (z + s) pow 2)))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPEC_ALL PBEAL_X4B_THETA_1D) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `S:real` STRIP_ASSUME_TAC) THEN
  FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [REAL_SERIES_FROM]) THEN
  REWRITE_TAC[REALLIM_SEQUENTIALLY] THEN
  DISCH_THEN(MP_TAC o SPEC `e:real`) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `N:num` (MP_TAC o SPEC `N:num`)) THEN
  REWRITE_TAC[LE_REFL] THEN DISCH_TAC THEN
  EXISTS_TAC `pbeal_x4b_zint N` THEN
  REWRITE_TAC[PBEAL_X4B_ZINT] THEN ASM_REAL_ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* Part B. Gaussian sums over the integer points for a positive definite     *)
(* quadratic form on a finite index set s (any type K), by induction on s    *)
(* with the Schur complement (ANT/linear_forms.ml).                          *)
(* ------------------------------------------------------------------------- *)

let pbeal_x4b_lat = new_definition
 `pbeal_x4b_lat (s:K->bool) =
    {m:K->real | (!i. i IN s ==> integer(m i)) /\
                 (!i. ~(i IN s) ==> m i = &0)}`;;

let pbeal_x4b_qf = new_definition
 `pbeal_x4b_qf (s:K->bool) (A:K->K->real) (x:K->real) =
    sum s (\i. sum s (\j. A i j * x i * x j))`;;

let pbeal_x4b_pd = new_definition
 `pbeal_x4b_pd (s:K->bool) (A:K->K->real) <=>
    (!i j. i IN s /\ j IN s ==> A i j = A j i) /\
    (!x. (?i. i IN s /\ ~(x i = &0)) ==> &0 < pbeal_x4b_qf s A x)`;;

let pbeal_x4b_drop = new_definition
 `pbeal_x4b_drop (a:K) (m:K->real) = \i. if i = a then &0 else m i`;;

let pbeal_x4b_put = new_definition
 `pbeal_x4b_put (a:K) (z:real) (m:K->real) = \i. if i = a then z else m i`;;

let PBEAL_X4B_PD_SCHUR = prove
 (`!a t (A:K->K->real).
        FINITE t /\ ~(a IN t) /\ pbeal_x4b_pd (a INSERT t) A
        ==> &0 < A a a /\
            (!i. i IN t ==> A i a = A a i) /\
            pbeal_x4b_pd t (\i j. A i j - A i a * A a j / A a a) /\
            (!i. i IN t ==> A i i - A i a * A a i / A a a <= A i i)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[pbeal_x4b_pd; pbeal_x4b_qf] THEN
  STRIP_TAC THEN
  MP_TAC(SPEC_ALL QUADRATIC_FORM_SCHUR_POSITIVE) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  CONJ_TAC THENL [ASM_MESON_TAC[IN_INSERT]; ALL_TAC] THEN
  X_GEN_TAC `i:K` THEN DISCH_TAC THEN
  ASM_SIMP_TAC[IN_INSERT] THEN
  ASM_SMT_TAC[real_div; REAL_MUL_ASSOC; REAL_POW_2; REAL_LE_MUL; REAL_LE_POW_2;
    REAL_LE_INV_EQ]);;

let PBEAL_X4B_POINT = prove
 (`!a t (A:K->K->real) be m.
        FINITE t /\ ~(a IN t) /\ ~(A a a = &0) /\
        (!i. i IN t ==> A i a = A a i)
        ==> exp(--(be * pbeal_x4b_qf (a INSERT t) A m)) =
            exp(--((be * A a a) *
                   (m a + sum t (\j. A a j * pbeal_x4b_drop a m j) / A a a)
                   pow 2)) *
            exp(--(be * pbeal_x4b_qf t
                          (\i j. A i j - A i a * A a j / A a a)
                          (pbeal_x4b_drop a m)))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[GSYM REAL_EXP_ADD] THEN AP_TERM_TAC THEN
  REWRITE_TAC[pbeal_x4b_qf] THEN
  MP_TAC(ISPECL [`a:K`; `t:K->bool`; `A:K->K->real`; `m:K->real`]
    QUADRATIC_FORM_COMPLETE_SQUARE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  SUBGOAL_THEN
   `sum t (\j. (A:K->K->real) a j * pbeal_x4b_drop a m j) =
    sum t (\j. A a j * m j) /\
    sum t (\i. sum t (\j. (A i j - A i a * A a j / A a a) *
                          pbeal_x4b_drop a m i * pbeal_x4b_drop a m j)) =
    sum t (\i. sum t (\j. (A i j - A i a * A a j / A a a) * m i * m j))`
  (CONJUNCTS_THEN SUBST1_TAC) THENL
   [CONJ_TAC THEN REPEAT(MATCH_MP_TAC SUM_EQ THEN REWRITE_TAC[] THEN
                         GEN_TAC THEN DISCH_TAC) THEN
    ASM_SMT_TAC[pbeal_x4b_drop];
    REAL_ARITH_TAC]);;

let PBEAL_X4B_LAT_DROP = prove
 (`!a t (m:K->real).
        ~(a IN t) /\ m IN pbeal_x4b_lat (a INSERT t)
        ==> pbeal_x4b_drop a m IN pbeal_x4b_lat t /\ integer(m a)`,
  REWRITE_TAC[pbeal_x4b_lat; pbeal_x4b_drop; IN_ELIM_THM; IN_INSERT] THEN
  ASM_SMT_TAC[]);;

let PBEAL_X4B_LAT_PUT = prove
 (`!a t (m:K->real) z.
        ~(a IN t) /\ m IN pbeal_x4b_lat t /\ integer z
        ==> pbeal_x4b_put a z m IN pbeal_x4b_lat (a INSERT t) /\
            pbeal_x4b_drop a (pbeal_x4b_put a z m) = m /\
            pbeal_x4b_put a z m a = z`,
  REWRITE_TAC[pbeal_x4b_lat; pbeal_x4b_drop; pbeal_x4b_put; IN_ELIM_THM;
              IN_INSERT; FUN_EQ_THM] THEN
  ASM_SMT_TAC[]);;

let PBEAL_X4B_FIBRE_UPPER = prove
 (`!a t (A:K->K->real) be U m'.
        FINITE t /\ ~(a IN t) /\ &0 < A a a /\
        (!i. i IN t ==> A i a = A a i) /\ &0 < be /\ be * A a a <= &1 /\
        FINITE U /\ U SUBSET pbeal_x4b_lat (a INSERT t)
        ==> sum {m | m IN U /\ pbeal_x4b_drop a m = m'}
                (\m. exp(--(be * pbeal_x4b_qf (a INSERT t) A m)))
            <= (sqrt(pi / (be * A a a)) * (&1 + be * A a a)) *
               exp(--(be * pbeal_x4b_qf t
                             (\i j. A i j - A i a * A a j / A a a) m'))`,
  REPEAT STRIP_TAC THEN
  ABBREV_TAC `W = {m:K->real | m IN U /\ pbeal_x4b_drop a m = m'}` THEN
  SUBGOAL_THEN `FINITE(W:(K->real)->bool) /\ W SUBSET U` STRIP_ASSUME_TAC
  THENL
   [ASM_SMT_TAC[FINITE_SUBSET];
    ALL_TAC] THEN
  ABBREV_TAC `l = sum t (\j. (A:K->K->real) a j * m' j) / A a a` THEN
  TRANS_TAC REAL_LE_TRANS
   `sum (W:(K->real)->bool)
        (\m. exp(--((be * A a a) * (m a + l) pow 2)) *
             exp(--(be * pbeal_x4b_qf t
                           (\i j. (A:K->K->real) i j - A i a * A a j / A a a)
                           m')))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC REAL_EQ_IMP_LE THEN MATCH_MP_TAC SUM_EQ THEN
    X_GEN_TAC `m:K->real` THEN EXPAND_TAC "W" THEN
    ASM_SIMP_TAC[IN_ELIM_THM; PBEAL_X4B_POINT; REAL_LT_IMP_NZ];
    ALL_TAC] THEN
  REWRITE_TAC[SUM_RMUL] THEN MATCH_MP_TAC REAL_LE_RMUL THEN
  REWRITE_TAC[REAL_EXP_POS_LE] THEN
  MP_TAC(ISPECL
   [`\m:K->real. m a`; `\z. exp(--((be * (A:K->K->real) a a) *
                                  (z + l) pow 2))`;
    `W:(K->real)->bool`] SUM_IMAGE) THEN
  ANTS_TAC THENL
   [EXPAND_TAC "W" THEN ASM_SMT_TAC[FUN_EQ_THM; pbeal_x4b_drop];
    REWRITE_TAC[o_DEF] THEN DISCH_THEN(SUBST1_TAC o SYM)] THEN
  MATCH_MP_TAC PBEAL_X4B_THETA_UPPER THEN
  ASM_SIMP_TAC[REAL_LT_MUL; FINITE_IMAGE; FORALL_IN_IMAGE] THEN
  ASM_SMT_TAC[PBEAL_X4B_LAT_DROP]);;

let PBEAL_X4B_LAT_EMPTY = prove
 (`pbeal_x4b_lat ({}:K->bool) = {(\i. &0)}`,
  REWRITE_TAC[pbeal_x4b_lat; NOT_IN_EMPTY; EXTENSION; IN_ELIM_THM; IN_SING] THEN
  REWRITE_TAC[FUN_EQ_THM]);;

let PBEAL_X4B_SQRT_CANCEL = prove
 (`!be a. &0 < a ==> sqrt(pi / (be * a)) * sqrt a = sqrt(pi / be)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[GSYM SQRT_MUL] THEN AP_TERM_TAC THEN
  REWRITE_TAC[real_div; REAL_INV_MUL] THEN
  UNDISCH_TAC `&0 < a` THEN CONV_TAC REAL_FIELD);;

let PBEAL_X4B_STEP_ARITH = prove
 (`!X0 K1 S' sa sd P p1 p2.
        X0 <= K1 * S' /\ &0 <= S' /\ &0 <= sa /\ &0 <= sd /\
        K1 * sa = p1 /\ &0 <= p1 /\ p1 <= p2 /\ S' * sd <= P
        ==> X0 * sa * sd <= p2 * P`,
  REPEAT STRIP_TAC THEN
  TRANS_TAC REAL_LE_TRANS `(K1 * S') * sa * (sd:real)` THEN CONJ_TAC THENL
   [MATCH_MP_TAC REAL_LE_RMUL THEN ASM_SIMP_TAC[REAL_LE_MUL]; ALL_TAC] THEN
  SUBGOAL_THEN `(K1 * S') * sa * sd = p1 * (S' * (sd:real))` SUBST1_TAC THENL
   [EXPAND_TAC "p1" THEN REAL_ARITH_TAC; ALL_TAC] THEN
  MATCH_MP_TAC REAL_LE_MUL2 THEN ASM_SIMP_TAC[REAL_LE_MUL]);;

let PBEAL_X4B_GAUSS_UPPER = prove
 (`!s:K->bool.
        FINITE s
        ==> !A M be.
                pbeal_x4b_pd s A /\ (!i. i IN s ==> A i i <= M) /\
                &0 < be /\ be * M <= &1
                ==> &0 < ring_det real_ring s A /\
                    !U. FINITE U /\ U SUBSET pbeal_x4b_lat s
                        ==> sum U (\m. exp(--(be * pbeal_x4b_qf s A m))) *
                            sqrt(ring_det real_ring s A)
                            <= (sqrt(pi / be) * (&1 + be * M)) pow (CARD s)`,
  MATCH_MP_TAC FINITE_INDUCT_STRONG THEN CONJ_TAC THENL
   [REPEAT GEN_TAC THEN STRIP_TAC THEN
    REWRITE_TAC[RING_DET_EMPTY; REAL_RING_CLAUSES; SQRT_1; CARD_CLAUSES;
                real_pow; REAL_MUL_RID; pbeal_x4b_qf; SUM_CLAUSES;
                REAL_MUL_RZERO; REAL_NEG_0; REAL_EXP_0; REAL_LT_01] THEN
    ASM_SMT_TAC[SUM_CONST; CARD_SUBSET;
      PBEAL_X4B_LAT_EMPTY; FINITE_SING; CARD_SING];
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`a:K`; `t:K->bool`] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "ih") STRIP_ASSUME_TAC) THEN
  REPEAT GEN_TAC THEN
  STRIP_TAC THEN
  MP_TAC(SPEC_ALL PBEAL_X4B_PD_SCHUR) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  ABBREV_TAC `A' = \i j. (A:K->K->real) i j - A i a * A a j / A a a` THEN
  SUBGOAL_THEN `be * (A:K->K->real) a a <= be * M` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_LE_LMUL THEN ASM_SIMP_TAC[REAL_LT_IMP_LE; IN_INSERT];
      ALL_TAC] THEN
  SUBGOAL_THEN `be * (A:K->K->real) a a <= &1` ASSUME_TAC THENL
   [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  USE_THEN "ih" (MP_TAC o SPECL [`A':K->K->real`; `M:real`; `be:real`]) THEN
  ANTS_TAC THENL
   [ASM_SMT_TAC[];
    STRIP_TAC] THEN
  ASM_SIMP_TAC[REAL_DET_SCHUR_COMPLEMENT; REAL_LT_IMP_NZ; CARD_CLAUSES;
    REAL_LT_MUL] THEN
  X_GEN_TAC `U:(K->real)->bool` THEN STRIP_TAC THEN
  REWRITE_TAC[SQRT_MUL; real_pow] THEN
  SUBGOAL_THEN
   `FINITE(IMAGE (pbeal_x4b_drop (a:K)) U) /\
    IMAGE (pbeal_x4b_drop (a:K)) U SUBSET pbeal_x4b_lat t`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[FINITE_IMAGE; SUBSET; FORALL_IN_IMAGE] THEN
    ASM_SMT_TAC[PBEAL_X4B_LAT_DROP];
    ALL_TAC] THEN
  ABBREV_TAC `Ut = IMAGE (pbeal_x4b_drop (a:K)) U` THEN
  MATCH_MP_TAC PBEAL_X4B_STEP_ARITH THEN
  MAP_EVERY EXISTS_TAC
   [`sqrt(pi / (be * (A:K->K->real) a a)) * (&1 + be * A a a)`;
    `sum (Ut:(K->real)->bool)
         (\m. exp(--(be * pbeal_x4b_qf t (A':K->K->real) m)))`;
    `sqrt(pi / be) * (&1 + be * (A:K->K->real) a a)`] THEN
  ASM_SIMP_TAC[SUM_POS_LE; REAL_EXP_POS_LE; SQRT_POS_LE; REAL_LT_IMP_LE] THEN
  SUBGOAL_THEN `&0 <= sqrt(pi / be)` ASSUME_TAC THENL
   [ASM_SMT_TAC[SQRT_POS_LE; REAL_LE_DIV; PI_POS_LE];
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 <= be * (A:K->K->real) a a` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_LE_MUL THEN ASM_SIMP_TAC[REAL_LT_IMP_LE]; ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [MP_TAC(ISPECL
     [`pbeal_x4b_drop (a:K)`;
      `\m:K->real. exp(--(be * pbeal_x4b_qf (a INSERT t) (A:K->K->real) m))`;
      `U:(K->real)->bool`; `Ut:(K->real)->bool`] SUM_GROUP) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN EXPAND_TAC "Ut" THEN REWRITE_TAC[SUBSET_REFL];
      DISCH_THEN(SUBST1_TAC o SYM)] THEN
    REWRITE_TAC[GSYM SUM_LMUL] THEN MATCH_MP_TAC SUM_LE THEN
    ASM_REWRITE_TAC[] THEN X_GEN_TAC `m':K->real` THEN DISCH_TAC THEN
    EXPAND_TAC "A'" THEN ASM_SIMP_TAC[PBEAL_X4B_FIBRE_UPPER];
    ONCE_REWRITE_TAC[REAL_ARITH `(x * y) * z:real = (x * z) * y`] THEN
    ASM_SIMP_TAC[PBEAL_X4B_SQRT_CANCEL];
    MATCH_MP_TAC REAL_LE_MUL THEN ASM_REAL_ARITH_TAC;
    MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REAL_ARITH_TAC]);;

let PBEAL_X4B_FIBRE_SUM = prove
 (`!a t (A:K->K->real) be m' Z0.
        FINITE t /\ ~(a IN t) /\ ~(A a a = &0) /\
        (!i. i IN t ==> A i a = A a i) /\
        m' IN pbeal_x4b_lat t /\ (!z. z IN Z0 ==> integer z)
        ==> sum (IMAGE (\z. pbeal_x4b_put a z m') Z0)
                (\m. exp(--(be * pbeal_x4b_qf (a INSERT t) A m))) =
            sum Z0 (\z. exp(--((be * A a a) *
                               (z + sum t (\j. A a j * m' j) / A a a)
                               pow 2))) *
            exp(--(be * pbeal_x4b_qf t
                          (\i j. A i j - A i a * A a j / A a a) m'))`,
  REPEAT STRIP_TAC THEN
  W(MP_TAC o PART_MATCH (lhand o rand) SUM_IMAGE o lhand o snd) THEN
  ANTS_TAC THENL
   [ASM_SMT_TAC[pbeal_x4b_put];
    DISCH_THEN SUBST1_TAC] THEN
  ASM_SIMP_TAC[SUM_RMUL; o_DEF; PBEAL_X4B_POINT; PBEAL_X4B_LAT_PUT]);;

let PBEAL_X4B_LOWER_ARITH = prove
 (`!X0 u e2 S' sa sd p1 Pt e1 Ub e.
        (u - e2) * S' <= X0 /\ &0 <= S' /\ &0 <= sa /\ &0 <= sd /\
        p1 <= u * sa /\ &0 <= p1 /\ Pt - e1 <= S' * sd /\ S' * sd <= Ub /\
        p1 * e1 <= e / &2 /\ (e2 * sa) * Ub <= e / &2 /\ &0 <= e2
        ==> p1 * Pt - e <= X0 * sa * sd`,
  REPEAT STRIP_TAC THEN
  TRANS_TAC REAL_LE_TRANS `((u - e2) * S') * sa * (sd:real)` THEN
  CONJ_TAC THENL
   [ALL_TAC;
    MATCH_MP_TAC REAL_LE_RMUL THEN ASM_SIMP_TAC[REAL_LE_MUL]] THEN
  ABBREV_TAC `S0 = S' * (sd:real)` THEN
  SUBGOAL_THEN
   `((u - e2) * S') * sa * (sd:real) = (u * sa) * S0 - (e2 * sa) * S0`
  SUBST1_TAC THENL [EXPAND_TAC "S0" THEN REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN
   `p1 * (Pt - e1) <= p1 * (S0:real) /\ p1 * S0 <= (u * sa) * S0 /\
    (e2 * sa) * S0 <= (e2 * sa) * Ub`
  MP_TAC THENL
   [ASM_SMT_TAC[REAL_LE_RMUL; REAL_LE_MUL];
    ASM_REAL_ARITH_TAC]);;

let PBEAL_X4B_GAUSS_LOWER = prove
 (`!s:K->bool.
        FINITE s
        ==> !A M be.
                pbeal_x4b_pd s A /\ (!i. i IN s ==> A i i <= M) /\
                &0 < be /\ be * M <= &1
                ==> !e. &0 < e
                        ==> ?U. FINITE U /\ U SUBSET pbeal_x4b_lat s /\
                                (sqrt(pi / be) * (&1 - be * M)) pow (CARD s) -
                                e
                                <= sum U (\m. exp(--(be *
                                                   pbeal_x4b_qf s A m))) *
                                   sqrt(ring_det real_ring s A)`,
  MATCH_MP_TAC FINITE_INDUCT_STRONG THEN CONJ_TAC THENL
   [REPEAT STRIP_TAC THEN EXISTS_TAC `{(\i:K. &0)}` THEN
    REWRITE_TAC[RING_DET_EMPTY; REAL_RING_CLAUSES; SQRT_1; CARD_CLAUSES;
                real_pow; REAL_MUL_RID; pbeal_x4b_qf; SUM_CLAUSES;
                REAL_MUL_RZERO; REAL_NEG_0; REAL_EXP_0; FINITE_SING;
                PBEAL_X4B_LAT_EMPTY; SUBSET_REFL; SUM_SING] THEN
    ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`a:K`; `t:K->bool`] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "ih") STRIP_ASSUME_TAC) THEN
  REPEAT GEN_TAC THEN
  STRIP_TAC THEN X_GEN_TAC `e:real` THEN DISCH_TAC THEN
  MP_TAC(SPEC_ALL PBEAL_X4B_PD_SCHUR) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  ABBREV_TAC `A' = \i j. (A:K->K->real) i j - A i a * A a j / A a a` THEN
  SUBGOAL_THEN `be * (A:K->K->real) a a <= be * M` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_LE_LMUL THEN ASM_SIMP_TAC[REAL_LT_IMP_LE; IN_INSERT];
      ALL_TAC] THEN
  SUBGOAL_THEN `be * (A:K->K->real) a a <= &1` ASSUME_TAC THENL
   [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `&0 < be * (A:K->K->real) a a` ASSUME_TAC THENL
   [ASM_SIMP_TAC[REAL_LT_MUL]; ALL_TAC] THEN
  SUBGOAL_THEN `!i:K. i IN t ==> (A':K->K->real) i i <= M` ASSUME_TAC THENL
   [ASM_SMT_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPEC `t:K->bool` PBEAL_X4B_GAUSS_UPPER) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SPECL [`A':K->K->real`; `M:real`; `be:real`]) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "up")) THEN
  SUBGOAL_THEN `&0 <= sqrt(pi / be)` ASSUME_TAC THENL
   [ASM_SMT_TAC[SQRT_POS_LE; REAL_LE_DIV; PI_POS_LE];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `&0 <= sqrt(pi / be) * (&1 - be * M) /\
    &0 <= (sqrt(pi / be) * (&1 + be * M)) pow CARD(t:K->bool) /\
    &0 < sqrt((A:K->K->real) a a)`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[SQRT_POS_LT; REAL_LE_MUL; REAL_POW_LE];
    ALL_TAC] THEN
  ABBREV_TAC `p1 = sqrt(pi / be) * (&1 - be * M)` THEN
  ABBREV_TAC `Ub = (sqrt(pi / be) * (&1 + be * M)) pow CARD(t:K->bool)` THEN
  ABBREV_TAC `sa = sqrt((A:K->K->real) a a)` THEN
  SUBGOAL_THEN
   `&0 < e / (&2 * (p1 + &1)) /\ &0 < e / (&2 * (Ub + &1) * sa) /\
    p1 * e / (&2 * (p1 + &1)) <= e / &2 /\
    (e / (&2 * (Ub + &1) * sa) * sa) * Ub <= e / &2`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC REAL_LT_DIV THEN ASM_REAL_ARITH_TAC;
      ASM_SMT_TAC[REAL_LT_DIV; REAL_LT_MUL];
      SUBGOAL_THEN `p1 * e / (&2 * (p1 + &1)) = (p1 / (p1 + &1)) * e / &2`
      SUBST1_TAC THENL
       [REWRITE_TAC[real_div; REAL_INV_MUL] THEN REAL_ARITH_TAC; ALL_TAC] THEN
      GEN_REWRITE_TAC RAND_CONV [GSYM REAL_MUL_LID] THEN
      ASM_SMT_TAC[REAL_LE_RMUL; REAL_LE_LDIV_EQ];
      SUBGOAL_THEN
       `(e / (&2 * (Ub + &1) * sa) * sa) * Ub = (Ub / (Ub + &1)) * e / &2`
      SUBST1_TAC THENL
       [REWRITE_TAC[real_div; REAL_INV_MUL] THEN
        UNDISCH_TAC `&0 < sa` THEN CONV_TAC REAL_FIELD;
        ALL_TAC] THEN
      GEN_REWRITE_TAC RAND_CONV [GSYM REAL_MUL_LID] THEN
      ASM_SMT_TAC[REAL_LE_RMUL; REAL_LE_LDIV_EQ]];
    ALL_TAC] THEN
  ABBREV_TAC `e1 = e / (&2 * (p1 + &1))` THEN
  ABBREV_TAC `e2 = e / (&2 * (Ub + &1) * sa)` THEN
  USE_THEN "ih" (MP_TAC o SPECL [`A':K->K->real`; `M:real`; `be:real`]) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(MP_TAC o SPEC `e1:real`) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `Ut:(K->real)->bool` STRIP_ASSUME_TAC) THEN
  MP_TAC(GEN `m':K->real` (SPECL
   [`be * (A:K->K->real) a a`;
    `sum t (\j. (A:K->K->real) a j * m' j) / A a a`; `e2:real`]
   PBEAL_X4B_THETA_LOWER)) THEN
  ASM_REWRITE_TAC[SKOLEM_THM; FORALL_AND_THM] THEN
  DISCH_THEN(X_CHOOSE_THEN `Z:(K->real)->real->bool` STRIP_ASSUME_TAC) THEN
  ABBREV_TAC
   `U = {pbeal_x4b_put (a:K) z m' | m' IN Ut /\ z IN Z m'}` THEN
  EXISTS_TAC `U:(K->real)->bool` THEN
  SUBGOAL_THEN `FINITE(U:(K->real)->bool)` ASSUME_TAC THENL
   [EXPAND_TAC "U" THEN
    ONCE_REWRITE_TAC[SET_RULE
     `{pbeal_x4b_put (a:K) z m' | m' IN Ut /\ z IN Z m'} =
      {(\m' z. pbeal_x4b_put a z m') m' z | m' IN Ut /\ z IN Z m'}`] THEN
    MATCH_MP_TAC FINITE_PRODUCT_DEPENDENT THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `(U:(K->real)->bool) SUBSET pbeal_x4b_lat (a INSERT t)`
  ASSUME_TAC THENL
   [EXPAND_TAC "U" THEN REWRITE_TAC[SUBSET; FORALL_IN_GSPEC] THEN
    ASM_SMT_TAC[PBEAL_X4B_LAT_PUT];
    ALL_TAC] THEN
  ASM_SIMP_TAC[REAL_DET_SCHUR_COMPLEMENT; REAL_LT_IMP_NZ; CARD_CLAUSES;
    SQRT_MUL; real_pow] THEN
  MATCH_MP_TAC PBEAL_X4B_LOWER_ARITH THEN
  MAP_EVERY EXISTS_TAC
   [`sqrt(pi / (be * (A:K->K->real) a a)) * (&1 - be * A a a)`;
    `e2:real`;
    `sum (Ut:(K->real)->bool)
         (\m. exp(--(be * pbeal_x4b_qf t (A':K->K->real) m)))`;
    `e1:real`; `Ub:real`] THEN
  ASM_SIMP_TAC[SUM_POS_LE; REAL_EXP_POS_LE; SQRT_POS_LE; REAL_LT_IMP_LE] THEN
  REPEAT CONJ_TAC THENL
   [MP_TAC(ISPECL
     [`pbeal_x4b_drop (a:K)`;
      `\m:K->real. exp(--(be * pbeal_x4b_qf (a INSERT t) (A:K->K->real) m))`;
      `U:(K->real)->bool`; `Ut:(K->real)->bool`] SUM_GROUP) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN EXPAND_TAC "U" THEN
      REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; FORALL_IN_GSPEC] THEN
      REPEAT GEN_TAC THEN STRIP_TAC THEN
      MP_TAC(ISPECL [`a:K`; `t:K->bool`; `m':K->real`; `z:real`]
        PBEAL_X4B_LAT_PUT) THEN
      ASM_SMT_TAC[];
      DISCH_THEN(SUBST1_TAC o SYM)] THEN
    REWRITE_TAC[GSYM SUM_LMUL] THEN MATCH_MP_TAC SUM_LE THEN
    ASM_REWRITE_TAC[] THEN X_GEN_TAC `m':K->real` THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `{m | m IN U /\ pbeal_x4b_drop (a:K) m = m'} =
      IMAGE (\z. pbeal_x4b_put a z m') (Z m')`
    SUBST1_TAC THENL
     [EXPAND_TAC "U" THEN
      REWRITE_TAC[EXTENSION; IN_IMAGE; IN_ELIM_THM] THEN
      X_GEN_TAC `m:K->real` THEN EQ_TAC THENL
       [DISCH_THEN(CONJUNCTS_THEN2
         (X_CHOOSE_THEN `z:real` (X_CHOOSE_THEN `m'':K->real`
            STRIP_ASSUME_TAC)) MP_TAC) THEN
        ASM_REWRITE_TAC[] THEN
        MP_TAC(ISPECL [`a:K`; `t:K->bool`; `m'':K->real`; `z:real`]
          PBEAL_X4B_LAT_PUT) THEN
        ASM_SMT_TAC[];
        DISCH_THEN(X_CHOOSE_THEN `z:real` STRIP_ASSUME_TAC) THEN
        MP_TAC(ISPECL [`a:K`; `t:K->bool`; `m':K->real`; `z:real`]
          PBEAL_X4B_LAT_PUT) THEN
        ASM_SMT_TAC[]];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`a:K`; `t:K->bool`; `A:K->K->real`; `be:real`;
                   `m':K->real`; `(Z:(K->real)->real->bool) m'`]
      PBEAL_X4B_FIBRE_SUM) THEN
    ASM_SMT_TAC[REAL_LE_RMUL; REAL_EXP_POS_LE];
    ONCE_REWRITE_TAC[REAL_ARITH `(x * y) * z:real = (x * z) * y`] THEN
    ASM_SMT_TAC[PBEAL_X4B_SQRT_CANCEL; REAL_LE_LMUL];
    EXPAND_TAC "p1" THEN FIRST_ASSUM ACCEPT_TAC]);;

(* ------------------------------------------------------------------------- *)
(* Part C. Chernoff on both sides: many integer points with r1 < Q <= r.     *)
(* ------------------------------------------------------------------------- *)

let PBEAL_X4B_SUM_UNION_LE = prove
 (`!(f:A->real) s t.
        FINITE s /\ FINITE t /\ (!x. &0 <= f x)
        ==> sum (s UNION t) f <= sum s f + sum t f`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `(s:A->bool) UNION t = s UNION (t DIFF s)` SUBST1_TAC THENL
   [SET_TAC[]; ALL_TAC] THEN
  MP_TAC(ISPECL [`f:A->real`; `s:A->bool`; `(t:A->bool) DIFF s`]
    SUM_UNION) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[FINITE_DIFF] THEN SET_TAC[]; DISCH_THEN SUBST1_TAC] THEN
  ASM_SMT_TAC[SUM_SUBSET_SIMPLE]);;

let PBEAL_X4B_CHERNOFF = prove
 (`!(s:K->bool) A M be be1 be2 r1 r e.
        FINITE s /\ pbeal_x4b_pd s A /\ (!i. i IN s ==> A i i <= M) /\
        &0 < be1 /\ be1 <= be /\ be <= be2 /\ be2 * M <= &1 /\ &0 <= M /\
        &0 < e
        ==> ?U. FINITE U /\ U SUBSET pbeal_x4b_lat s /\
                (!m. m IN U ==> pbeal_x4b_qf s A m <= r) /\
                (sqrt(pi / be) * (&1 - be * M)) pow (CARD s) - e -
                exp((be2 - be) * r1) *
                (sqrt(pi / be2) * (&1 + be2 * M)) pow (CARD s) -
                exp(--((be - be1) * r)) *
                (sqrt(pi / be1) * (&1 + be1 * M)) pow (CARD s)
                <= &(CARD U) * exp(--(be * r1)) *
                   sqrt(ring_det real_ring s A)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `&0 < be /\ &0 < be2` STRIP_ASSUME_TAC THENL
   [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `be * M <= &1 /\ be1 * M <= &1` STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN TRANS_TAC REAL_LE_TRANS `be2 * M:real` THEN
    ASM_SMT_TAC[REAL_LE_RMUL];
    ALL_TAC] THEN
  MP_TAC(SPEC_ALL PBEAL_X4B_GAUSS_UPPER) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(LABEL_TAC "up") THEN
  MP_TAC(SPEC_ALL PBEAL_X4B_GAUSS_LOWER) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SPECL [`A:K->K->real`; `M:real`; `be:real`]) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o SPEC `e:real`) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `U0:(K->real)->bool` STRIP_ASSUME_TAC) THEN
  ABBREV_TAC `Q = pbeal_x4b_qf (s:K->bool) A` THEN
  ABBREV_TAC `sd = sqrt(ring_det real_ring (s:K->bool) A)` THEN
  SUBGOAL_THEN `&0 <= sd` ASSUME_TAC THENL
   [ASM_SMT_TAC[SQRT_POS_LE];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `U0 SUBSET {m:K->real | m IN U0 /\ (r1:real) < Q m /\ Q m <= r} UNION
              ({m | m IN U0 /\ Q m <= r1} UNION {m | m IN U0 /\ r < Q m})`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[];
    ALL_TAC] THEN
  ABBREV_TAC `Um = {m:K->real | m IN U0 /\ (r1:real) < Q m /\ Q m <= r}` THEN
  ABBREV_TAC `Ul = {m:K->real | m IN U0 /\ Q m <= (r1:real)}` THEN
  ABBREV_TAC `Uh = {m:K->real | m IN U0 /\ (r:real) < Q m}` THEN
  SUBGOAL_THEN
   `(Um:(K->real)->bool) SUBSET U0 /\ Ul SUBSET U0 /\ Uh SUBSET U0`
  STRIP_ASSUME_TAC THENL
   [MAP_EVERY EXPAND_TAC ["Um"; "Ul"; "Uh"] THEN SET_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `FINITE(Um:(K->real)->bool) /\ FINITE(Ul:(K->real)->bool) /\
    FINITE(Uh:(K->real)->bool)`
  STRIP_ASSUME_TAC THENL [ASM_SMT_TAC[FINITE_SUBSET]; ALL_TAC] THEN
  EXISTS_TAC `Um:(K->real)->bool` THEN ASM_REWRITE_TAC[] THEN
  REPEAT CONJ_TAC THENL
   [ASM_SMT_TAC[];
    EXPAND_TAC "Um" THEN ASM_SMT_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `sum U0 (\m:K->real. exp(--(be * Q m))) <=
    sum Um (\m. exp(--(be * Q m))) + sum Ul (\m. exp(--(be * Q m))) +
    sum Uh (\m. exp(--(be * Q m)))`
  ASSUME_TAC THENL
   [TRANS_TAC REAL_LE_TRANS
     `sum (Um UNION (Ul UNION Uh)) (\m:K->real. exp(--(be * Q m)))` THEN
    ASM_SMT_TAC[SUM_SUBSET_SIMPLE; FINITE_UNION; REAL_EXP_POS_LE;
      PBEAL_X4B_SUM_UNION_LE];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `sum Um (\m:K->real. exp(--(be * Q m))) <= &(CARD Um) * exp(--(be * r1))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC SUM_BOUND THEN ASM_REWRITE_TAC[] THEN
    EXPAND_TAC "Um" THEN REWRITE_TAC[IN_ELIM_THM; REAL_EXP_MONO_LE] THEN
    ASM_SMT_TAC[REAL_LE_NEG2; REAL_LE_LMUL];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `sum Ul (\m:K->real. exp(--(be * Q m))) * sd
    <= exp((be2 - be) * r1) *
       (sqrt(pi / be2) * (&1 + be2 * M)) pow CARD(s:K->bool)`
  ASSUME_TAC THENL
   [TRANS_TAC REAL_LE_TRANS
     `exp((be2 - be) * r1) *
      sum Ul (\m:K->real. exp(--(be2 * Q m))) * sd` THEN
    CONJ_TAC THENL
     [REWRITE_TAC[REAL_MUL_ASSOC] THEN MATCH_MP_TAC REAL_LE_RMUL THEN
      ASM_REWRITE_TAC[GSYM SUM_LMUL] THEN MATCH_MP_TAC SUM_LE THEN
      ASM_REWRITE_TAC[GSYM REAL_EXP_ADD; REAL_EXP_MONO_LE] THEN
      EXPAND_TAC "Ul" THEN REWRITE_TAC[IN_ELIM_THM] THEN REPEAT STRIP_TAC THEN
      REWRITE_TAC[REAL_ARITH
       `--(be * q) <= (be2 - be) * r1 + --(be2 * q) <=>
        (be2 - be) * q <= (be2 - be) * r1`] THEN
      MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REAL_ARITH_TAC;
      MATCH_MP_TAC REAL_LE_LMUL THEN REWRITE_TAC[REAL_EXP_POS_LE] THEN
      MAP_EVERY EXPAND_TAC ["Q"; "sd"] THEN
      USE_THEN "up" (MP_TAC o SPECL [`A:K->K->real`; `M:real`; `be2:real`]) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
      DISCH_THEN(MATCH_MP_TAC o CONJUNCT2) THEN
      ASM_SMT_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `sum Uh (\m:K->real. exp(--(be * Q m))) * sd
    <= exp(--((be - be1) * r)) *
       (sqrt(pi / be1) * (&1 + be1 * M)) pow CARD(s:K->bool)`
  ASSUME_TAC THENL
   [TRANS_TAC REAL_LE_TRANS
     `exp(--((be - be1) * r)) *
      sum Uh (\m:K->real. exp(--(be1 * Q m))) * sd` THEN
    CONJ_TAC THENL
     [REWRITE_TAC[REAL_MUL_ASSOC] THEN MATCH_MP_TAC REAL_LE_RMUL THEN
      ASM_REWRITE_TAC[GSYM SUM_LMUL] THEN MATCH_MP_TAC SUM_LE THEN
      ASM_REWRITE_TAC[GSYM REAL_EXP_ADD; REAL_EXP_MONO_LE] THEN
      EXPAND_TAC "Uh" THEN REWRITE_TAC[IN_ELIM_THM] THEN REPEAT STRIP_TAC THEN
      REWRITE_TAC[REAL_ARITH
       `--(be * q) <= --((be - be1) * r) + --(be1 * q) <=>
        (be - be1) * r <= (be - be1) * q`] THEN
      MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REAL_ARITH_TAC;
      MATCH_MP_TAC REAL_LE_LMUL THEN REWRITE_TAC[REAL_EXP_POS_LE] THEN
      MAP_EVERY EXPAND_TAC ["Q"; "sd"] THEN
      USE_THEN "up" (MP_TAC o SPECL [`A:K->K->real`; `M:real`; `be1:real`]) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
      DISCH_THEN(MATCH_MP_TAC o CONJUNCT2) THEN
      ASM_SMT_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `sum U0 (\m:K->real. exp(--(be * Q m))) * sd <=
    (sum Um (\m. exp(--(be * Q m))) + sum Ul (\m. exp(--(be * Q m))) +
     sum Uh (\m. exp(--(be * Q m)))) * sd /\
    sum Um (\m:K->real. exp(--(be * Q m))) * sd <=
    (&(CARD Um) * exp(--(be * r1))) * sd`
  MP_TAC THENL
   [CONJ_TAC THEN MATCH_MP_TAC REAL_LE_RMUL THEN ASM_REWRITE_TAC[];
    ASM_REAL_ARITH_TAC]);;

(* ------------------------------------------------------------------------- *)
(* Part D. The calculus: scalar inequalities, the choice of the parameters   *)
(* in the Chernoff bound (D = #s >= 64, de = 4 / sqrt D, be = D (1 + de) /   *)
(* (2 R^2), be2 = be (1 + de), be1 = be (1 - de / 2), r1 = R^2 (1 - de) /    *)
(* (1 + de), under 90 D^2 M <= R^2), and the count of the integer points     *)
(* with Q <= R^2 (PBEAL_X4B_COUNT).                                          *)
(* ------------------------------------------------------------------------- *)

let PBEAL_X4B_BERNOULLI = prove
 (`!n (x:real). x <= &1 ==> &1 - &n * x <= (&1 - x) pow n`,
  INDUCT_TAC THEN GEN_TAC THEN DISCH_TAC THENL
   [REWRITE_TAC[real_pow] THEN REAL_ARITH_TAC; ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `x:real`) THEN ASM_REWRITE_TAC[] THEN
  DISCH_TAC THEN REWRITE_TAC[real_pow; GSYM REAL_OF_NUM_SUC] THEN
  TRANS_TAC REAL_LE_TRANS `(&1 - x) * (&1 - &n * x)` THEN CONJ_TAC THENL
   [MATCH_MP_TAC(REAL_ARITH
     `&0 <= n * x * x
      ==> &1 - (n + &1) * x <= (&1 - x) * (&1 - n * x)`) THEN
    MATCH_MP_TAC REAL_LE_MUL THEN REWRITE_TAC[REAL_POS; REAL_LE_SQUARE];
    MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REAL_ARITH_TAC]);;

let PBEAL_X4B_POW_EXP = prove
 (`!n (x:real). &0 <= x ==> (&1 + x) pow n <= exp(&n * x)`,
  ASM_SMT_TAC[REAL_EXP_N; REAL_POW_LE2; REAL_EXP_LE_X]);;

let PBEAL_X4B_SQRT_POW = prove
 (`!n (x:real). &0 < x ==> sqrt x pow n = exp(&n / &2 * log x)`,
  ASM_SMT_TAC[REAL_EXP_N; LOG_SQRT; EXP_LOG; SQRT_POS_LT]);;

let PBEAL_X4B_LOG_LOWER2 = prove
 (`!x. &0 <= x ==> x - x pow 2 / &2 <= log(&1 + x)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`\x. log(&1 + x) - (x - x pow 2 / &2)`;
    `\x. x pow 2 / (&1 + x)`; `real_interval[&0,x]`;
    `&0`; `x:real`]
   HAS_REAL_DERIVATIVE_INCREASING_IMP) THEN
  REWRITE_TAC[IS_REALINTERVAL_INTERVAL; IN_REAL_INTERVAL] THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[REAL_LE_REFL] THEN CONJ_TAC THEN X_GEN_TAC `y:real` THEN
    STRIP_TAC THENL
     [MATCH_MP_TAC HAS_REAL_DERIVATIVE_ATREAL_WITHIN THEN REAL_DIFF_TAC THEN
      CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
      CONV_TAC NUM_REDUCE_CONV THEN
      SUBGOAL_THEN `~(&1 + y = &0)` MP_TAC THENL
       [ASM_REAL_ARITH_TAC; CONV_TAC REAL_FIELD];
      ASM_SMT_TAC[REAL_LE_DIV; REAL_LE_POW_2]];
    REWRITE_TAC[REAL_ADD_RID; LOG_1] THEN REAL_ARITH_TAC]);;

let PBEAL_X4B_LOG_UPPER2 = prove
 (`!u. &0 <= u /\ u <= &1 / &2 ==> --log(&1 - u) <= u + u pow 2`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`\x. x + x pow 2 + log(&1 - x)`;
    `\x. x * (&1 - &2 * x) / (&1 - x)`; `real_interval[&0,u]`;
    `&0`; `u:real`]
   HAS_REAL_DERIVATIVE_INCREASING_IMP) THEN
  REWRITE_TAC[IS_REALINTERVAL_INTERVAL; IN_REAL_INTERVAL] THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[REAL_LE_REFL] THEN CONJ_TAC THEN X_GEN_TAC `y:real` THEN
    STRIP_TAC THENL
     [MATCH_MP_TAC HAS_REAL_DERIVATIVE_ATREAL_WITHIN THEN REAL_DIFF_TAC THEN
      CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
      CONV_TAC NUM_REDUCE_CONV THEN
      SUBGOAL_THEN `~(&1 - y = &0)` MP_TAC THENL
       [ASM_REAL_ARITH_TAC; CONV_TAC REAL_FIELD];
      ASM_SMT_TAC[REAL_LE_MUL; REAL_LE_DIV]];
    REWRITE_TAC[REAL_SUB_RZERO; LOG_1] THEN REAL_ARITH_TAC]);;

let PBEAL_X4B_EXP_NUM = prove
 (`exp(-- &4 + &1 / &80) <= &41 / &640 /\
   exp(-- &2 + &1 / &80) <= &41 / &160`,
  SUBGOAL_THEN `&2 <= exp(&1)` ASSUME_TAC THENL
   [MP_TAC(SPEC `&1` REAL_EXP_LE_X) THEN REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `exp(&1 / &80) <= &41 / &40` ASSUME_TAC THENL
   [MP_TAC(SPEC `&1 / &80` REAL_EXP_BOUND_LEMMA) THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `exp(-- &1) <= &1 / &2` ASSUME_TAC THENL
   [ASM_SMT_TAC[REAL_EXP_NEG; REAL_LE_INV2];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `-- &4 + &1 / &80 = &4 * -- &1 + &1 / &80 /\
    -- &2 + &1 / &80 = &2 * -- &1 + &1 / &80`
   (CONJUNCTS_THEN SUBST1_TAC) THENL [REAL_ARITH_TAC; ALL_TAC] THEN
  REWRITE_TAC[REAL_EXP_ADD; REAL_EXP_N] THEN CONJ_TAC THENL
   [SUBGOAL_THEN `&41 / &640 = (&1 / &2) pow 4 * &41 / &40` SUBST1_TAC THENL
     [CONV_TAC REAL_RAT_REDUCE_CONV; ALL_TAC];
    SUBGOAL_THEN `&41 / &160 = (&1 / &2) pow 2 * &41 / &40` SUBST1_TAC THENL
     [CONV_TAC REAL_RAT_REDUCE_CONV; ALL_TAC]] THEN
  ASM_SIMP_TAC[REAL_LE_MUL2; REAL_EXP_POS_LE; REAL_POW_LE; REAL_POW_LE2]);;

let PBEAL_X4B_PARAMS = prove
 (`!n (R:real) M.
        64 <= n /\ &0 < R /\ &0 <= M /\ &90 * &n pow 2 * M <= R pow 2
        ==> ?be be1 be2 r1.
              &0 < be1 /\ be1 <= be /\ be <= be2 /\ be2 * M <= &1 /\
              &79 / &80 * sqrt(pi / be) pow n
              <= (sqrt(pi / be) * (&1 - be * M)) pow n /\
              exp((be2 - be) * r1) *
              (sqrt(pi / be2) * (&1 + be2 * M)) pow n
              <= &41 / &640 * sqrt(pi / be) pow n /\
              exp(--((be - be1) * R pow 2)) *
              (sqrt(pi / be1) * (&1 + be1 * M)) pow n
              <= &41 / &160 * sqrt(pi / be) pow n /\
              exp(&n * (log(R / sqrt(&n)) + log(&2 * pi * exp(&1)) / &2) -
                  &4 * sqrt(&n))
              <= sqrt(pi / be) pow n * exp(be * r1)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `&64 <= &n` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[REAL_OF_NUM_LE]; ALL_TAC] THEN
  ABBREV_TAC `D:real = &n` THEN
  SUBGOAL_THEN
   `sqrt D pow 2 = D /\ &8 <= sqrt D /\ log(sqrt D) = log D / &2`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC SQRT_POW_2 THEN ASM_REAL_ARITH_TAC;
      MATCH_MP_TAC REAL_LE_RSQRT THEN ASM_REAL_ARITH_TAC;
      MATCH_MP_TAC LOG_SQRT THEN ASM_REAL_ARITH_TAC];
    ALL_TAC] THEN
  ABBREV_TAC `sD = sqrt D` THEN
  SUBGOAL_THEN `&0 < sD /\ &0 < D` STRIP_ASSUME_TAC THENL
   [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN
   `&4 / sD * sD = &4 /\ &0 < &4 / sD /\ &4 / sD <= &1 / &2`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[REAL_DIV_RMUL; REAL_LT_IMP_NZ; REAL_LT_DIV;
                 REAL_LE_LDIV_EQ; REAL_ARITH `&0 < &4`] THEN
    ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  ABBREV_TAC `de = &4 / sD` THEN
  SUBGOAL_THEN `D * de = &4 * sD /\ D * de pow 2 = &16`
   (CONJUNCTS_THEN2 (LABEL_TAC "dde") (LABEL_TAC "dd2"))
  THENL
   [UNDISCH_TAC `de * sD = &4` THEN UNDISCH_TAC `sD pow 2 = D` THEN
    CONV_TAC REAL_RING;
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 < R pow 2` ASSUME_TAC THENL
   [ASM_SIMP_TAC[REAL_POW_LT]; ALL_TAC] THEN
  SUBGOAL_THEN
   `&0 < D * (&1 + de) / (&2 * R pow 2) /\
    (D * (&1 + de) / (&2 * R pow 2)) * (&2 * R pow 2) = D * (&1 + de)`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [MATCH_MP_TAC REAL_LT_MUL THEN ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC REAL_LT_DIV THEN ASM_REAL_ARITH_TAC;
      UNDISCH_TAC `&0 < R pow 2` THEN CONV_TAC REAL_FIELD];
    ALL_TAC] THEN
  ABBREV_TAC `be = D * (&1 + de) / (&2 * R pow 2)` THEN
  SUBGOAL_THEN `D * be * M <= &1 / &120` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_LE_RCANCEL_IMP THEN EXISTS_TAC `&2 * R pow 2` THEN
    CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    SUBGOAL_THEN
     `(D * be * M) * (&2 * R pow 2) = (D pow 2 * M) * (&1 + de)`
    SUBST1_TAC THENL
     [UNDISCH_TAC `be * (&2 * R pow 2) = D * (&1 + de)` THEN
      CONV_TAC REAL_RING;
      ALL_TAC] THEN
    TRANS_TAC REAL_LE_TRANS `(D pow 2 * M) * &3 / &2` THEN CONJ_TAC THENL
     [MATCH_MP_TAC REAL_LE_LMUL THEN CONJ_TAC THENL
       [MATCH_MP_TAC REAL_LE_MUL THEN ASM_REWRITE_TAC[REAL_LE_POW_2];
        ASM_REAL_ARITH_TAC];
      ASM_REAL_ARITH_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 <= be * M /\ &0 <= be * de` STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN MATCH_MP_TAC REAL_LE_MUL THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 <= D * be * M` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_LE_MUL THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `be * M <= &1 / &120` ASSUME_TAC THENL
   [TRANS_TAC REAL_LE_TRANS `D * be * M:real` THEN ASM_REWRITE_TAC[] THEN
    GEN_REWRITE_TAC LAND_CONV [GSYM REAL_MUL_LID] THEN
    MATCH_MP_TAC REAL_LE_RMUL THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `D * (be * (&1 + de)) * M <= &1 / &80 /\
    D * (be * (&1 - de / &2)) * M <= &1 / &80 /\
    (be * (&1 + de)) * M <= &1`
   (CONJUNCTS_THEN2 (LABEL_TAC "c2")
     (CONJUNCTS_THEN2 (LABEL_TAC "c1") ASSUME_TAC))
  THENL
   [REPEAT CONJ_TAC THENL
     [SUBGOAL_THEN
       `D * (be * (&1 + de)) * M = (D * be * M) * (&1 + de)`
      SUBST1_TAC THENL [REAL_ARITH_TAC; ALL_TAC] THEN
      TRANS_TAC REAL_LE_TRANS `&1 / &120 * &3 / &2` THEN
      CONJ_TAC THENL [ALL_TAC; REAL_ARITH_TAC] THEN
      MATCH_MP_TAC REAL_LE_MUL2 THEN ASM_REAL_ARITH_TAC;
      SUBGOAL_THEN
       `D * (be * (&1 - de / &2)) * M = (D * be * M) * (&1 - de / &2)`
      SUBST1_TAC THENL [REAL_ARITH_TAC; ALL_TAC] THEN
      TRANS_TAC REAL_LE_TRANS `&1 / &120 * &1` THEN
      CONJ_TAC THENL [ALL_TAC; REAL_ARITH_TAC] THEN
      MATCH_MP_TAC REAL_LE_MUL2 THEN ASM_REAL_ARITH_TAC;
      SUBGOAL_THEN `(be * (&1 + de)) * M = (be * M) * (&1 + de)`
      SUBST1_TAC THENL [REAL_ARITH_TAC; ALL_TAC] THEN
      TRANS_TAC REAL_LE_TRANS `&1 / &120 * &3 / &2` THEN
      CONJ_TAC THENL [ALL_TAC; REAL_ARITH_TAC] THEN
      MATCH_MP_TAC REAL_LE_MUL2 THEN ASM_REAL_ARITH_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `&0 < pi / be /\ &0 < pi / (be * (&1 + de)) /\
    &0 < pi / (be * (&1 - de / &2))`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THEN MATCH_MP_TAC REAL_LT_DIV THEN
    REWRITE_TAC[PI_POS] THEN TRY(MATCH_MP_TAC REAL_LT_MUL) THEN
    ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `log(pi / (be * (&1 + de))) = log(pi / be) - log(&1 + de) /\
    log(pi / (be * (&1 - de / &2))) = log(pi / be) - log(&1 - de / &2)`
  STRIP_ASSUME_TAC THENL
   [SUBGOAL_THEN `!c. pi / (be * c) = (pi / be) / c`
     (fun th -> REWRITE_TAC[th])
    THENL
     [REWRITE_TAC[real_div; REAL_INV_MUL; REAL_MUL_ASSOC]; ALL_TAC] THEN
    CONJ_TAC THEN MATCH_MP_TAC LOG_DIV THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `log(pi / be) =
    log(&2) + log pi + &2 * log R - log D - log(&1 + de)`
  (LABEL_TAC "L" o SYM) THENL
   [SUBGOAL_THEN `pi / be = (&2 * pi * R pow 2) / (D * (&1 + de))`
    SUBST1_TAC THENL
     [UNDISCH_TAC `be * (&2 * R pow 2) = D * (&1 + de)` THEN
      UNDISCH_TAC `&0 < be` THEN UNDISCH_TAC `&0 < D` THEN
      UNDISCH_TAC `&0 < de` THEN CONV_TAC REAL_FIELD;
      ALL_TAC] THEN
    SUBGOAL_THEN `&0 < &1 + de` ASSUME_TAC THENL
     [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    ASM_SIMP_TAC[LOG_DIV; LOG_MUL; LOG_POW; REAL_LT_MUL; PI_POS;
                 REAL_ARITH `&0 < &2`] THEN
    REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `log(R / sD) = log R - log D / &2 /\
    log(&2 * pi * exp(&1)) = log(&2) + log pi + &1`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [ASM_SIMP_TAC[LOG_DIV];
      SIMP_TAC[LOG_MUL; REAL_LT_MUL; PI_POS; REAL_EXP_POS_LT;
               REAL_ARITH `&0 < &2`; LOG_EXP]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `D * (de - de pow 2 / &2) <= D * log(&1 + de) /\
    D * --log(&1 - de / &2) <= D * (de / &2 + (de / &2) pow 2) /\
    D * log(&1 + de) <= D * de`
   (CONJUNCTS_THEN2 (LABEL_TAC "l2lo")
     (CONJUNCTS_THEN2 (LABEL_TAC "l1up") (LABEL_TAC "l2up")))
  THENL
   [REPEAT CONJ_TAC THEN MATCH_MP_TAC REAL_LE_LMUL THEN
    (CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC]) THENL
     [MATCH_MP_TAC PBEAL_X4B_LOG_LOWER2 THEN ASM_REAL_ARITH_TAC;
      MATCH_MP_TAC PBEAL_X4B_LOG_UPPER2 THEN ASM_REAL_ARITH_TAC;
      MATCH_MP_TAC LOG_LE THEN ASM_REAL_ARITH_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(be * (&1 + de) - be) * (R pow 2 * (&1 - de) / (&1 + de)) =
    D * de * (&1 - de) / &2 /\
    (be - be * (&1 - de / &2)) * R pow 2 = D * (&1 + de) * de / &4 /\
    be * (R pow 2 * (&1 - de) / (&1 + de)) = D * (&1 - de) / &2`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `be * (&2 * R pow 2) = D * (&1 + de)` THEN
    UNDISCH_TAC `&0 < de` THEN CONV_TAC REAL_FIELD;
    ALL_TAC] THEN
  MAP_EVERY EXISTS_TAC
   [`be:real`; `be * (&1 - de / &2)`; `be * (&1 + de)`;
    `R pow 2 * (&1 - de) / (&1 + de)`] THEN
  ASM_SIMP_TAC[REAL_POW_MUL; PBEAL_X4B_SQRT_POW] THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC REAL_LT_MUL THEN ASM_REAL_ARITH_TAC;
    ASM_REAL_ARITH_TAC;
    ASM_REAL_ARITH_TAC;
    GEN_REWRITE_TAC LAND_CONV [REAL_MUL_SYM] THEN
    MATCH_MP_TAC REAL_LE_LMUL THEN REWRITE_TAC[REAL_EXP_POS_LE] THEN
    TRANS_TAC REAL_LE_TRANS `&1 - &n * (be * M)` THEN CONJ_TAC THENL
     [ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC;
      MATCH_MP_TAC PBEAL_X4B_BERNOULLI THEN ASM_REAL_ARITH_TAC];
    TRANS_TAC REAL_LE_TRANS
     `exp(-- &4 + &1 / &80) * exp(D / &2 * log(pi / be))` THEN
    CONJ_TAC THENL
     [ALL_TAC;
      ASM_SIMP_TAC[REAL_LE_RMUL; REAL_EXP_POS_LE; PBEAL_X4B_EXP_NUM]] THEN
    TRANS_TAC REAL_LE_TRANS
     `exp(D * de * (&1 - de) / &2) *
      exp(D / &2 * (log(pi / be) - log(&1 + de))) *
      exp(&n * (be * (&1 + de)) * M)` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC REAL_LE_LMUL THEN REWRITE_TAC[REAL_EXP_POS_LE] THEN
      MATCH_MP_TAC REAL_LE_LMUL THEN REWRITE_TAC[REAL_EXP_POS_LE] THEN
      MATCH_MP_TAC PBEAL_X4B_POW_EXP THEN
      MATCH_MP_TAC REAL_LE_MUL THEN ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC REAL_LE_MUL THEN ASM_REAL_ARITH_TAC;
      ASM_REWRITE_TAC[GSYM REAL_EXP_ADD; REAL_EXP_MONO_LE] THEN
      USE_THEN "l2lo" MP_TAC THEN USE_THEN "dd2" MP_TAC THEN
      USE_THEN "c2" MP_TAC THEN REAL_ARITH_TAC];
    TRANS_TAC REAL_LE_TRANS
     `exp(-- &2 + &1 / &80) * exp(D / &2 * log(pi / be))` THEN
    CONJ_TAC THENL
     [ALL_TAC;
      ASM_SIMP_TAC[REAL_LE_RMUL; REAL_EXP_POS_LE; PBEAL_X4B_EXP_NUM]] THEN
    TRANS_TAC REAL_LE_TRANS
     `exp(--(D * (&1 + de) * de / &4)) *
      exp(D / &2 * (log(pi / be) - log(&1 - de / &2))) *
      exp(&n * (be * (&1 - de / &2)) * M)` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC REAL_LE_LMUL THEN REWRITE_TAC[REAL_EXP_POS_LE] THEN
      MATCH_MP_TAC REAL_LE_LMUL THEN REWRITE_TAC[REAL_EXP_POS_LE] THEN
      MATCH_MP_TAC PBEAL_X4B_POW_EXP THEN
      MATCH_MP_TAC REAL_LE_MUL THEN ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC REAL_LE_MUL THEN ASM_REAL_ARITH_TAC;
      ASM_REWRITE_TAC[GSYM REAL_EXP_ADD; REAL_EXP_MONO_LE] THEN
      USE_THEN "l1up" MP_TAC THEN USE_THEN "dd2" MP_TAC THEN
      USE_THEN "c1" MP_TAC THEN REAL_ARITH_TAC];
    ASM_REWRITE_TAC[GSYM REAL_EXP_ADD; REAL_EXP_MONO_LE] THEN
    USE_THEN "L" (SUBST1_TAC o SYM) THEN
    USE_THEN "l2up" MP_TAC THEN USE_THEN "dde" MP_TAC THEN
    REAL_ARITH_TAC]);;

let PBEAL_X4B_COUNT_ARITH = prove
 (`!N a sd P eX:real.
        &0 < a /\ &0 < sd /\ eX <= P * a /\ P / &2 <= N * inv(a) * sd
        ==> eX * inv(sd) * inv(&2) <= N`,
  REPEAT STRIP_TAC THEN
  TRANS_TAC REAL_LE_TRANS `(P * a) * inv(sd) * inv(&2)` THEN CONJ_TAC THENL
   [ASM_SMT_TAC[REAL_LE_RMUL; REAL_LE_INV_EQ];
    ALL_TAC] THEN
  TRANS_TAC REAL_LE_TRANS `(N * inv(a) * sd) * (a * inv(sd))` THEN
  CONJ_TAC THENL
   [SUBGOAL_THEN `(P * a) * inv sd * inv(&2) = (P / &2) * (a * inv sd)`
    SUBST1_TAC THENL [REAL_ARITH_TAC; ALL_TAC] THEN
    ASM_SMT_TAC[REAL_LE_RMUL; REAL_LE_MUL; REAL_LE_INV_EQ];
    MATCH_MP_TAC REAL_EQ_IMP_LE THEN
    UNDISCH_TAC `&0 < a` THEN UNDISCH_TAC `&0 < sd` THEN
    CONV_TAC REAL_FIELD]);;

let PBEAL_X4B_COUNT = prove
 (`!(s:K->bool) A M R.
        FINITE s /\ pbeal_x4b_pd s A /\ (!i. i IN s ==> A i i <= M) /\
        &0 <= M /\ 64 <= CARD s /\ &0 < R /\
        &90 * &(CARD s) pow 2 * M <= R pow 2
        ==> ?U. FINITE U /\ U SUBSET pbeal_x4b_lat s /\
                (!m. m IN U ==> pbeal_x4b_qf s A m <= R pow 2) /\
                exp(&(CARD s) *
                    (log(R / sqrt(&(CARD s))) + log(&2 * pi * exp(&1)) / &2) -
                    log(ring_det real_ring s A) / &2 -
                    &4 * sqrt(&(CARD s)) - log(&2))
                <= &(CARD U)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`CARD(s:K->bool)`; `R:real`; `M:real`] PBEAL_X4B_PARAMS) THEN
  ASM_REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 (LABEL_TAC "x0") (CONJUNCTS_THEN2 (LABEL_TAC "x2")
       (CONJUNCTS_THEN2 (LABEL_TAC "x3") (LABEL_TAC "x4")))))))) THEN
  SUBGOAL_THEN `&0 < sqrt(pi / be) pow CARD(s:K->bool)` ASSUME_TAC THENL
   [ASM_SMT_TAC[REAL_POW_LT; SQRT_POS_LT; REAL_LT_DIV; PI_POS];
    ALL_TAC] THEN
  ABBREV_TAC `P = sqrt(pi / be) pow CARD(s:K->bool)` THEN
  MP_TAC(ISPECL
   [`s:K->bool`; `A:K->K->real`; `M:real`; `be:real`; `be1:real`;
    `be2:real`; `r1:real`; `R pow 2`; `P / &10`] PBEAL_X4B_CHERNOFF) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `U:(K->real)->bool` THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "ch")))) THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(SPEC_ALL PBEAL_X4B_GAUSS_UPPER) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SPECL [`A:K->K->real`; `M:real`; `be2:real`]) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  REWRITE_TAC[REAL_ARITH `a - l / &2 - b - c:real = (a - b) + --(l / &2) + --c`;
    REAL_EXP_ADD] THEN
  SUBGOAL_THEN
   `exp(--(log(ring_det real_ring (s:K->bool) A) / &2)) =
    inv(sqrt(ring_det real_ring s A)) /\
    exp(--log(&2)) = inv(&2)`
   (CONJUNCTS_THEN SUBST1_TAC)
  THENL
   [ASM_SIMP_TAC[REAL_EXP_NEG; GSYM LOG_SQRT; EXP_LOG; SQRT_POS_LT;
      REAL_ARITH `&0 < &2`];
    ALL_TAC] THEN
  MATCH_MP_TAC PBEAL_X4B_COUNT_ARITH THEN
  MAP_EVERY EXISTS_TAC [`exp(be * r1)`; `P:real`] THEN
  ASM_SMT_TAC[REAL_EXP_POS_LT; SQRT_POS_LT; REAL_EXP_NEG]);;

