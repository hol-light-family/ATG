(* ========================================================================= *)
(* The Segre bound BEAL_DEG_SEGRE_THEORY_BOUND (below: the law): the         *)
(* determinant estimate in the form the Segre application uses, for all      *)
(* arena fields, index sets and families of local models. Before it:         *)
(* expectations over a product of finite sets (BEAL_DEG_SEGRE_SPLIT,         *)
(* _MARGINAL, _DEVIATION), the two elementary estimates of the Segre count   *)
(* (BEAL_DEG_SEGRE_COUNT_LIP, _COUNT_GE), the bound function of the Segre    *)
(* application with its continuity (BEAL_DEG_SEGRE_CONTINUOUS_BOUND), its    *)
(* value at the exposures (BEAL_DEG_SEGRE_BOUND_ZERO) and the inequality     *)
(* between the bound and the uniform composition mean of the count           *)
(* (BEAL_DEG_SEGRE_BOUND_LE_MEAN).                                           *)
(*                                                                           *)
(* The law is a closed theorem with all the typing as hypotheses; there is   *)
(* no HOL constant for it. Every file that uses the law has the needs line   *)
(* of this file, Beal/beal_degree_segre.ml (Beal/beal_segre_trial.ml         *)
(* applies it, in BEAL_SEGRE_MESH_BOUND_TRIAL_LEGS).                         *)
(*                                                                           *)
(* The proof of the law: BEAL_DEG_TRIAL_GAIN of                              *)
(* Beal/beal_degree_exposed_determinant.ml at the trial                      *)
(* (u,L,b,S,d,h,(\i. s),(\i. a)) whose scores and exposures do not depend    *)
(* on the input, with the gains                                              *)
(* g = \w j k. e j / b w * &(beal_deg_segre_count K k) and                   *)
(* G j = beal_deg_segre_bound K (e j); the continuity of G j is              *)
(* BEAL_DEG_SEGRE_CONTINUOUS_BOUND, its value at the exposures is            *)
(* BEAL_DEG_SEGRE_BOUND_ZERO, and the last hypothesis holds where the zoom   *)
(* b w is positive: the net penalty is monotone by BEAL_DEG_SEGRE_COUNT_LIP  *)
(* with 0 <= e j <= s j (two monotonicity steps and REAL_ARITH), and G j is  *)
(* below the mean of the gains by BEAL_DEG_SEGRE_BOUND_LE_MEAN.              *)
(*                                                                           *)
(*   beal_deg_segre_sign i            the sign of the input i                *)
(*   beal_deg_segre_bound K e x       the bound function                     *)
(* The inputs have no constant: they are the index set                       *)
(* ixprod (ixnums 2) (ixnums K).                                             *)
(*                                                                           *)
(* Encoding of the law: that of Beal/beal_degree_degree_bound.ml (its        *)
(* header).                                                                  *)
(* - The ultrafilter is u:(W)net with lib_ultrafilter u, the family of       *)
(*   local models L:W->beal_lm with !w. beal_lm_local_model p (L w) (field   *)
(*   and characteristic 0 are parts of it), the zoom b:W->real.              *)
(* - The index set of the lines is J:U->bool with FINITE J; the hypotheses   *)
(*   on s, e, a are for j IN J.                                              *)
(* - The inputs are the index set ixprod (ixnums 2) (ixnums K) (pairs of a   *)
(*   truth value and a number below K; false = Ixn 0, true = Ixn 1); the     *)
(*   sectors are S:idx->beal_sector, used on that set; the legs are M with   *)
(*   beal_deg_legs L J (..) M; the scores, the same for every input, are     *)
(*   \i:idx. s.                                                              *)
(* - The inequality is beal_asym_le (beal_deg_flat u) between the constant   *)
(*   sequence and the difference of the representatives at the indices. The  *)
(*   argument 2 K of sqrt is nonnegative; the sum over J is sum J.           *)
(* Encoding of the other statements.                                         *)
(* - BEAL_DEG_SEGRE_SPLIT, _MARGINAL, _DEVIATION. The index set is a finite  *)
(*   set J:C->bool of any type; the family of finite sets is X:C->idx->bool  *)
(*   with FINITE (X j) for j IN J (and X j nonempty in _MARGINAL and         *)
(*   _DEVIATION; _SPLIT has no such hypothesis); the product is the set of   *)
(*   codes ixpi J X and the coordinate i of x is ixapp J x i; the other      *)
(*   indices are J DELETE i and the other coordinates of x are the code      *)
(*   ixfun (J DELETE i) (ixapp J x); the expectation over a finite set is    *)
(*   sum / CARD (as beal_wc_expect and beal_deg_mean).                       *)
(* - beal_deg_segre_sign i is if ixfst i = Ixn 1 then -- &1 else &1 (true =  *)
(*   Ixn 1), a function on idx.                                              *)
(* - BEAL_DEG_SEGRE_COUNT_LIP: k <= k' is the order of the values on the     *)
(*   index set.                                                              *)
(* - beal_deg_segre_bound: x is x:real#(idx->real), read on the index set    *)
(*   only; K is an explicit argument (as in beal_deg_segre_count). HOL sqrt  *)
(*   is odd; the argument of the root is nonnegative at every point where    *)
(*   the law uses the bound ((0, a) with 0 <= a in                           *)
(*   BEAL_DEG_SEGRE_BOUND_ZERO, (1 / b, d / n / b) with 0 < b in             *)
(*   BEAL_DEG_SEGRE_BOUND_LE_MEAN), and the bound is continuous everywhere.  *)
(* - BEAL_DEG_SEGRE_CONTINUOUS_BOUND: continuity at every point (x0,y0) in   *)
(*   the form of the hypothesis of BEAL_DEG_TRIAL_GAIN: for every eps > 0    *)
(*   there is dl > 0 with abs(bound (x,y) - bound (x0,y0)) < eps whenever    *)
(*   abs(x - x0) < dl and abs(y i - y0 i) < dl for i in the index set (the   *)
(*   maximum metric; y is not constrained outside the index set).            *)
(* - BEAL_DEG_SEGRE_BOUND_LE_MEAN: d:idx->num, n is not 0; the mean is       *)
(*   beal_deg_mean (Beal/beal_degree_ordinary_determinant.ml), the sum over  *)
(*   beal_deg_keys divided by CARD.                                          *)
(* Auxiliary statements: BEAL_DEG_SEGRE_EXPECT_ABS_SQ (the mean of absolute  *)
(* values is at most the root mean square; for BEAL_DEG_SEGRE_DEVIATION),    *)
(* BEAL_DEG_SEGRE_SUM_SWAP2 (the interchange of a sum with a double sum),    *)
(* BEAL_DEG_SEGRE_SUM_INPUTS (the sum over the inputs as the sum of the two  *)
(* half sums), BEAL_DEG_SEGRE_SIGN (the values and the square of the sign),  *)
(* BEAL_DEG_SEGRE_SUM_NUM (the sums of k and of sign * k as the two half     *)
(* sums of the count), BEAL_DEG_SEGRE_SEQ_LIM and                            *)
(* BEAL_DEG_SEGRE_SEQ_CONTINUOUS (a function on real#(idx->real) that is     *)
(* sequentially continuous at a point is continuous there in the eps, dl     *)
(* form).                                                                    *)
(* The other proofs. BEAL_DEG_SEGRE_SPLIT: BEAL_CONE_BATCH_IXPI_INSERT (a    *)
(* bijection from ixprod (X i) (ixpi (J DELETE i) X) onto ixpi J X) with the *)
(* sum over ixprod. BEAL_DEG_SEGRE_CONTINUOUS_BOUND: the limit of the bound  *)
(* along sequences by the limit rules REALLIM_SUM, _MUL, _POW and            *)
(* REAL_CONTINUOUS_AT_SQRT, then BEAL_DEG_SEGRE_SEQ_CONTINUOUS.              *)
(* Inputs: Beal/beal_degree_degree_bound.ml (the vocabulary of the law;      *)
(* through it Beal/beal_lib_wc.ml: BEAL_WC_EXPECT_VAL,                       *)
(* BEAL_WC_EXPECT_SQ_LE), Beal/beal_degree_exposed_determinant.ml            *)
(* (BEAL_DEG_TRIAL_GAIN, the trial tuple; through it beal_deg_mean,          *)
(* beal_deg_net, beal_deg_keys, beal_deg_parts),                             *)
(* Beal/beal_cone_batch.ml (BEAL_CONE_BATCH_IXPI_INSERT). The law uses the   *)
(* cost laws (through BEAL_DEG_TRIAL_GAIN): the file needs                   *)
(* Beal/beal_cone.ml.                                                        *)
(* No file that this file needs may use the law.                             *)
(* Arithmetic priority: real; natural number variables are annotated.        *)
(* ========================================================================= *)

type_invention_error := false;;
needs "Beal/pbeal_prelude.ml";;
needs "Beal/beal_prelude.ml";;
needs "Beal/beal_degree_degree_bound.ml";;
needs "Beal/beal_degree_exposed_determinant.ml";;
needs "Beal/beal_cone_batch.ml";;
needs "Beal/beal_cone.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* Expectations over a product of finite sets (the expectation over a        *)
(* finite set is sum / CARD).                                                *)
(* ------------------------------------------------------------------------- *)

(* The coordinate i of a product is independent of the other coordinates.    *)
(* The functions of the other coordinates are functions g of the codes in    *)
(* ixpi (J DELETE i) X                                                       *)
let BEAL_DEG_SEGRE_SPLIT = prove
 (`!(J:C->bool) (X:C->idx->bool) i (f:idx->real) (g:idx->real).
        FINITE J /\ (!j. j IN J ==> FINITE (X j)) /\ i IN J
        ==> sum (ixpi J X)
                (\x. f (ixapp J x i) * g (ixfun (J DELETE i) (ixapp J x))) /
            &(CARD (ixpi J X)) =
            (sum (X i) f / &(CARD (X i))) *
            (sum (ixpi (J DELETE i) X) g / &(CARD (ixpi (J DELETE i) X)))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `FINITE ((J:C->bool) DELETE i) /\
    FINITE (ixpi (J DELETE i) (X:C->idx->bool)) /\
    FINITE (ixprod (X i) (ixpi (J DELETE i) X))`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[FINITE_DELETE; TR_BASIC_FINITE_IXPI; TR_BASIC_FINITE_IXPROD];
    ALL_TAC] THEN
  ABBREV_TAC
   `ph = \p. ixfun (J:C->bool)
               (\j. if j = i then ixfst p
                    else ixapp (J DELETE i) (ixsnd p) j)` THEN
  SUBGOAL_THEN
   `!y z. y IN (X:C->idx->bool) i /\ z IN ixpi (J DELETE i) X
          ==> f (ixapp J ((ph:idx->idx) (ixpair y z)) i) *
              g (ixfun (J DELETE i) (ixapp J (ph (ixpair y z)))) =
              f y * g z`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN EXPAND_TAC "ph" THEN
    ASM_SIMP_TAC[TR_BASIC_IXPAIR; TR_BASIC_IXAPP_IXFUN] THEN AP_TERM_TAC THEN
    AP_TERM_TAC THEN
    ASM_SMT_TAC[TR_BASIC_IXFUN_EQ; TR_BASIC_IXAPP_IXFUN;
      TR_BASIC_IXFUN_IXAPP];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`i:C`; `(J:C->bool) DELETE i`; `X:C->idx->bool`]
    BEAL_CONE_BATCH_IXPI_INSERT) THEN
  ASM_REWRITE_TAC[IN_DELETE] THEN
  SUBGOAL_THEN `(i:C) INSERT (J DELETE i) = J` SUBST1_TAC THENL
   [UNDISCH_TAC `(i:C) IN J` THEN SET_TAC[]; ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN REWRITE_TAC[BIJ; INJ; SURJ] THEN
  DISCH_THEN(CONJUNCTS_THEN2
   (CONJUNCTS_THEN2 (LABEL_TAC "mem") (LABEL_TAC "inj"))
   (LABEL_TAC "surj" o CONJUNCT2)) THEN
  SUBGOAL_THEN
   `ixpi (J:C->bool) X =
    IMAGE (ph:idx->idx) (ixprod (X i) (ixpi (J DELETE i) X))`
  SUBST1_TAC THENL
   [ASM_SMT_TAC[IN_IMAGE];
    ALL_TAC] THEN
  W(MP_TAC o PART_MATCH (lhand o rand) SUM_IMAGE o lhand o lhand o snd) THEN
  ANTS_TAC THENL [USE_THEN "inj" ACCEPT_TAC; DISCH_THEN SUBST1_TAC] THEN
  W(MP_TAC o PART_MATCH (lhand o rand) CARD_IMAGE_INJ o
    rand o rand o lhand o snd) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN USE_THEN "inj" ACCEPT_TAC;
    DISCH_THEN SUBST1_TAC] THEN
  REMOVE_THEN "inj" (K ALL_TAC) THEN
  ASM_SIMP_TAC[TR_BASIC_CARD_IXPROD] THEN
  MP_TAC(ISPECL
   [`real_ring`; `(X:C->idx->bool) i`;
    `ixpi ((J:C->bool) DELETE i) (X:C->idx->bool)`;
    `(\x. (f:idx->real) (ixapp (J:C->bool) x i) *
          g (ixfun (J DELETE i) (ixapp J x))) o (ph:idx->idx)`]
   TR_TENSOR_LAYOUT_RING_SUM_IXPROD) THEN
  ASM_SIMP_TAC[REAL_RING_SUM; REAL_RING_CLAUSES; IN_UNIV] THEN
  DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[o_THM] THEN
  ASM_SMT_TAC[SUM_RMUL; SUM_EQ; SUM_LMUL; REAL_OF_NUM_MUL; real_div;
    REAL_INV_MUL]);;

(* The expectation of a function of one coordinate *)
let BEAL_DEG_SEGRE_MARGINAL = prove
 (`!(J:C->bool) (X:C->idx->bool) i (f:idx->real).
        FINITE J /\ (!j. j IN J ==> FINITE (X j) /\ ~(X j = {})) /\ i IN J
        ==> sum (ixpi J X) (\x. f (ixapp J x i)) / &(CARD (ixpi J X)) =
            sum (X i) f / &(CARD (X i))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`J:C->bool`; `X:C->idx->bool`; `i:C`; `f:idx->real`;
                 `\z:idx. &1`] BEAL_DEG_SEGRE_SPLIT) THEN
  SUBGOAL_THEN
   `FINITE (ixpi ((J:C->bool) DELETE i) (X:C->idx->bool)) /\
    ~(ixpi (J DELETE i) X = {})`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[TR_BASIC_FINITE_IXPI; FINITE_DELETE; TR_BASIC_IXPI_EQ_EMPTY];
    ASM_SIMP_TAC[SUM_CONST; REAL_MUL_RID; REAL_DIV_REFL; REAL_OF_NUM_EQ;
      CARD_EQ_0]]);;

(* The mean of the absolute values is at most the root mean square (for      *)
(* BEAL_DEG_SEGRE_DEVIATION)                                                 *)
let BEAL_DEG_SEGRE_EXPECT_ABS_SQ = prove
 (`!(s:C->bool) (f:C->real).
        FINITE s
        ==> (sum s (\x. abs(f x)) / &(CARD s)) pow 2 <=
            sum s (\x. f x pow 2) / &(CARD s)`,
  REPEAT STRIP_TAC THEN ASM_CASES_TAC `s:C->bool = {}` THENL
   [ASM_REWRITE_TAC[SUM_CLAUSES; CARD_CLAUSES] THEN
    CONV_TAC REAL_RAT_REDUCE_CONV;
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 < &(CARD(s:C->bool))` ASSUME_TAC THENL
   [ASM_SIMP_TAC[REAL_OF_NUM_LT; LT_NZ; CARD_EQ_0]; ALL_TAC] THEN
  ABBREV_TAC `c = sum s (\x:C. abs(f x)) / &(CARD s)` THEN
  SUBGOAL_THEN `&0 <= sum s (\x:C. (abs(f x) - c) pow 2)` MP_TAC THENL
   [MATCH_MP_TAC SUM_POS_LE THEN REWRITE_TAC[REAL_LE_POW_2]; ALL_TAC] THEN
  ASM_SIMP_TAC[REAL_ARITH `(abs a - c) pow 2 = (a pow 2 - (&2 * c) * abs a) + c
    pow 2`; SUM_ADD; SUM_SUB; SUM_LMUL; SUM_CONST] THEN
  SUBGOAL_THEN `sum s (\x:C. abs(f x)) = &(CARD s) * c` SUBST1_TAC THENL
   [EXPAND_TAC "c" THEN UNDISCH_TAC `&0 < &(CARD(s:C->bool))` THEN
    CONV_TAC REAL_FIELD;
    ALL_TAC] THEN
  ASM_SIMP_TAC[REAL_LE_RDIV_EQ] THEN REAL_ARITH_TAC);;

(* The interchange of a sum with a double sum *)
let BEAL_DEG_SEGRE_SUM_SWAP2 = prove
 (`!(P:A->bool) (J:C->bool) (H:C->C->A->real).
        FINITE P /\ FINITE J
        ==> sum P (\x. sum J (\i. sum J (\j. H i j x))) =
            sum J (\i. sum J (\j. sum P (\x. H i j x)))`,
  REPEAT STRIP_TAC THEN
  W(MP_TAC o PART_MATCH (lhand o rand) SUM_SWAP o lhand o snd) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  MATCH_MP_TAC SUM_EQ THEN X_GEN_TAC `i:C` THEN DISCH_TAC THEN
  REWRITE_TAC[] THEN
  W(MP_TAC o PART_MATCH (lhand o rand) SUM_SWAP o lhand o snd) THEN
  ASM_REWRITE_TAC[]);;

(* The mean absolute value of a sum of independent coordinates with means    *)
(* mu i and variances at most v i                                            *)
let BEAL_DEG_SEGRE_DEVIATION = prove
 (`!(J:C->bool) (X:C->idx->bool) mu v (f:C->idx->real).
        FINITE J /\ (!j. j IN J ==> FINITE (X j) /\ ~(X j = {})) /\
        (!i. i IN J ==> sum (X i) (f i) / &(CARD (X i)) = mu i) /\
        (!i. i IN J
             ==> sum (X i) (\y. f i y pow 2) / &(CARD (X i)) - mu i pow 2
                 <= v i)
        ==> sum (ixpi J X) (\x. abs(sum J (\i. f i (ixapp J x i)))) /
            &(CARD (ixpi J X)) <=
            sqrt(sum J mu pow 2 + sum J v)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `FINITE (ixpi (J:C->bool) (X:C->idx->bool))` ASSUME_TAC THENL
   [MATCH_MP_TAC TR_BASIC_FINITE_IXPI THEN ASM_SIMP_TAC[]; ALL_TAC] THEN
  MATCH_MP_TAC REAL_LE_RSQRT THEN
  MP_TAC(ISPECL
   [`ixpi (J:C->bool) (X:C->idx->bool)`;
    `\x:idx. sum (J:C->bool) (\i. (f:C->idx->real) i (ixapp J x i))`]
   BEAL_DEG_SEGRE_EXPECT_ABS_SQ) THEN
  ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC(REAL_ARITH `b <= c ==> a <= b ==> a <= c`) THEN
  ABBREV_TAC
   `ee = \(i:C) (j:C).
            sum (ixpi (J:C->bool) X)
                (\x. (f:C->idx->real) i (ixapp J x i) * f j (ixapp J x j)) /
            &(CARD (ixpi J X))` THEN
  SUBGOAL_THEN
   `sum (ixpi (J:C->bool) X)
        (\x. sum J (\i. (f:C->idx->real) i (ixapp J x i)) pow 2) /
    &(CARD (ixpi J X)) =
    sum J (\i. sum J (\j. (ee:C->C->real) i j))`
  SUBST1_TAC THENL
   [EXPAND_TAC "ee" THEN
    ASM_SIMP_TAC[REAL_POW_2; real_div; GSYM SUM_RMUL; GSYM SUM_LMUL;
      BEAL_DEG_SEGRE_SUM_SWAP2];
    ALL_TAC] THEN
  TRANS_TAC REAL_LE_TRANS `sum J (\i:C. v i + mu i * sum J mu)` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC SUM_LE THEN ASM_REWRITE_TAC[] THEN
    X_GEN_TAC `i:C` THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `sum J (\j:C. (ee:C->C->real) i j) =
      sum J (\j. (if j = i then ee i i - mu i * mu i else &0) +
                 mu i * mu j)`
    SUBST1_TAC THENL
     [MATCH_MP_TAC SUM_EQ THEN X_GEN_TAC `j:C` THEN DISCH_TAC THEN
      REWRITE_TAC[] THEN COND_CASES_TAC THENL
       [ASM_REWRITE_TAC[] THEN REAL_ARITH_TAC; ALL_TAC] THEN
      REWRITE_TAC[REAL_ADD_LID] THEN EXPAND_TAC "ee" THEN
      MP_TAC(ISPECL
       [`J:C->bool`; `X:C->idx->bool`; `i:C`; `(f:C->idx->real) i`;
        `\z:idx. (f:C->idx->real) j (ixapp ((J:C->bool) DELETE i) z j)`]
       BEAL_DEG_SEGRE_SPLIT) THEN
      ASM_SIMP_TAC[TR_BASIC_IXAPP_IXFUN; FINITE_DELETE; IN_DELETE;
        BEAL_DEG_SEGRE_MARGINAL];
      ALL_TAC] THEN
    ASM_SIMP_TAC[SUM_ADD; SUM_DELTA; SUM_LMUL; REAL_LE_RADD] THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `i:C`) THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC(REAL_ARITH
     `a = b ==> b - c pow 2 <= d ==> a - c * c <= d`) THEN
    EXPAND_TAC "ee" THEN
    MP_TAC(ISPECL
     [`J:C->bool`; `X:C->idx->bool`; `i:C`;
      `\y:idx. (f:C->idx->real) i y * f i y`] BEAL_DEG_SEGRE_MARGINAL) THEN
    ASM_SIMP_TAC[REAL_POW_2];
    ASM_SIMP_TAC[SUM_ADD; SUM_RMUL] THEN REAL_ARITH_TAC]);;

(* ------------------------------------------------------------------------- *)
(* The inputs, the sign, and the two estimates of the Segre count. The       *)
(* inputs have no constant: they are the index set                           *)
(* ixprod (ixnums 2) (ixnums K) (false = Ixn 0, true = Ixn 1), as in the law *)
(* and in beal_deg_segre_count.                                              *)
(* ------------------------------------------------------------------------- *)

let beal_deg_segre_sign = new_definition
 `beal_deg_segre_sign (i:idx) = if ixfst i = Ixn 1 then -- &1 else &1`;;

(* The sum over the inputs is the sum of the two half sums *)
let BEAL_DEG_SEGRE_SUM_INPUTS = prove
 (`!(K:num) (f:idx->real).
        sum (ixprod (ixnums 2) (ixnums K)) f =
        sum {i | i < K} (\i. f (ixpair (Ixn 0) (Ixn i))) +
        sum {i | i < K} (\i. f (ixpair (Ixn 1) (Ixn i)))`,
  REPEAT GEN_TAC THEN
  MP_TAC(ISPECL [`real_ring`; `ixnums 2`; `ixnums K`; `f:idx->real`]
    TR_TENSOR_LAYOUT_RING_SUM_IXPROD) THEN
  REWRITE_TAC[REAL_RING_SUM; REAL_RING_CLAUSES; IN_UNIV;
              TR_BASIC_FINITE_IXNUMS] THEN
  DISCH_THEN SUBST1_TAC THEN
  SUBGOAL_THEN `ixnums 2 = {Ixn 0, Ixn 1}` SUBST1_TAC THENL
   [ASM_SMT_TAC[TR_BASIC_IN_IXNUMS];
    ALL_TAC] THEN
  ASM_SMT_TAC[SUM_CLAUSES; FINITE_INSERT; FINITE_EMPTY; ixnums; SUM_IMAGE;
    o_DEF]);;

(* The values and the square of the sign *)
let BEAL_DEG_SEGRE_SIGN = prove
 (`(!i. beal_deg_segre_sign (ixpair (Ixn 0) i) = &1) /\
   (!i. beal_deg_segre_sign (ixpair (Ixn 1) i) = -- &1) /\
   (!i. beal_deg_segre_sign i pow 2 = &1)`,
  ASM_SMT_TAC[beal_deg_segre_sign; TR_BASIC_IXPAIR]);;

(* The sum of k and the signed sum of k over the inputs, by the two half     *)
(* sums that beal_deg_segre_count is made of                                 *)
let BEAL_DEG_SEGRE_SUM_NUM = prove
 (`!(K:num) (k:idx->num).
        sum (ixprod (ixnums 2) (ixnums K)) (\i. &(k i)) =
        &(nsum {i | i < K} (\i. k (ixpair (Ixn 0) (Ixn i)))) +
        &(nsum {i | i < K} (\i. k (ixpair (Ixn 1) (Ixn i)))) /\
        sum (ixprod (ixnums 2) (ixnums K))
            (\i. beal_deg_segre_sign i * &(k i)) =
        &(nsum {i | i < K} (\i. k (ixpair (Ixn 0) (Ixn i)))) -
        &(nsum {i | i < K} (\i. k (ixpair (Ixn 1) (Ixn i))))`,
  ASM_SIMP_TAC[BEAL_DEG_SEGRE_SUM_INPUTS; BEAL_DEG_SEGRE_SIGN; REAL_MUL_LID;
    REAL_MUL_LNEG; SUM_NEG; real_sub; REAL_OF_NUM_SUM; FINITE_NUMSEG_LT]);;

let BEAL_DEG_SEGRE_COUNT_LIP = prove
 (`!(K:num) k k'.
        (!i. i IN ixprod (ixnums 2) (ixnums K) ==> k i <= k' i)
        ==> &(beal_deg_segre_count K k') - &(beal_deg_segre_count K k) <=
            sum (ixprod (ixnums 2) (ixnums K)) (\i. &(k' i)) -
            sum (ixprod (ixnums 2) (ixnums K)) (\i. &(k i))`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[BEAL_DEG_SEGRE_SUM_NUM; beal_deg_segre_count] THEN
  SUBGOAL_THEN
   `nsum {i | i < K} (\i. k (ixpair (Ixn 0) (Ixn i))) <=
    nsum {i | i < K} (\i. k' (ixpair (Ixn 0) (Ixn i))) /\
    nsum {i | i < K} (\i. k (ixpair (Ixn 1) (Ixn i))) <=
    nsum {i | i < K} (\i. k' (ixpair (Ixn 1) (Ixn i)))`
  MP_TAC THENL
   [CONJ_TAC THEN MATCH_MP_TAC NSUM_LE THEN
    REWRITE_TAC[FINITE_NUMSEG_LT; IN_ELIM_THM] THEN
    ASM_SMT_TAC[TR_BASIC_IXPAIR_IN_IXPROD; TR_BASIC_IN_IXNUMS];
    ALL_TAC] THEN
  ASM_SMT_TAC[]);;

let BEAL_DEG_SEGRE_COUNT_GE = prove
 (`!(K:num) k.
        sum (ixprod (ixnums 2) (ixnums K)) (\i. &(k i)) -
        abs(sum (ixprod (ixnums 2) (ixnums K))
                (\i. beal_deg_segre_sign i * &(k i))) -
        &2 * &K <= &2 * &(beal_deg_segre_count K k)`,
  ASM_SMT_TAC[BEAL_DEG_SEGRE_SUM_NUM; beal_deg_segre_count]);;

(* ------------------------------------------------------------------------- *)
(* The bound function: continuity, the comparison with the mean of the       *)
(* count, the value at the exposures.                                        *)
(* ------------------------------------------------------------------------- *)

let beal_deg_segre_bound = new_definition
 `beal_deg_segre_bound (K:num) (e:real) (x:real#(idx->real)) =
    e / &2 *
    (sum (ixprod (ixnums 2) (ixnums K)) (\i. SND x i) -
     sqrt(sum (ixprod (ixnums 2) (ixnums K))
              (\i. beal_deg_segre_sign i * SND x i) pow 2 +
          sum (ixprod (ixnums 2) (ixnums K))
              (\i. SND x i * (SND x i + FST x))) -
     &2 * &K * FST x)`;;

(* A sequence within 1 / (n + 1) of l tends to l *)
let BEAL_DEG_SEGRE_SEQ_LIM = prove
 (`!(s:num->real) l.
        (!n. abs(s n - l) < inv(&(n + 1))) ==> (s ---> l) sequentially`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[REALLIM_SEQUENTIALLY] THEN
  X_GEN_TAC `e:real` THEN GEN_REWRITE_TAC LAND_CONV [REAL_ARCH_INV] THEN
  DISCH_THEN(X_CHOOSE_THEN `N:num` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `N:num` THEN X_GEN_TAC `n:num` THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `n:num`) THEN
  SUBGOAL_THEN `inv(&(n + 1)) <= inv(&N)` MP_TAC THENL
   [MATCH_MP_TAC REAL_LE_INV2 THEN
    REWRITE_TAC[REAL_OF_NUM_LT; REAL_OF_NUM_LE] THEN ASM_ARITH_TAC;
    ASM_REAL_ARITH_TAC]);;

(* Sequential continuity at a point gives continuity there in the maximum    *)
(* metric over an index set, in the form of the hypothesis of                *)
(* BEAL_DEG_TRIAL_GAIN                                                       *)
let BEAL_DEG_SEGRE_SEQ_CONTINUOUS = prove
 (`!(I':idx->bool) (ff:real#(idx->real)->real) x0 y0.
        (!xs ys. (xs ---> x0) sequentially /\
                 (!i. i IN I' ==> ((\n. ys n i) ---> y0 i) sequentially)
                 ==> ((\n. ff (xs n,ys n)) ---> ff (x0,y0)) sequentially)
        ==> !e. &0 < e
                ==> ?dl. &0 < dl /\
                         !x y. abs(x - x0) < dl /\
                               (!i. i IN I' ==> abs(y i - y0 i) < dl)
                               ==> abs(ff (x,y) - ff (x0,y0)) < e`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN X_GEN_TAC `e:real` THEN DISCH_TAC THEN
  REFUTE_THEN(MP_TAC o REWRITE_RULE
   [NOT_EXISTS_THM; TAUT `~(a /\ b) <=> a ==> ~b`; NOT_FORALL_THM;
    NOT_IMP; REAL_NOT_LT]) THEN
  DISCH_THEN(MP_TAC o REWRITE_RULE
   [REAL_LT_INV_EQ; REAL_OF_NUM_LT; ARITH_RULE `0 < n + 1`; SKOLEM_THM] o
   GEN `n:num` o SPEC `inv(&(n + 1))`) THEN
  DISCH_THEN(X_CHOOSE_THEN `xs:num->real`
   (X_CHOOSE_TAC `ys:num->idx->real`)) THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`xs:num->real`; `ys:num->idx->real`]) THEN
  ANTS_TAC THENL
   [ASM_SMT_TAC[BEAL_DEG_SEGRE_SEQ_LIM];
    ALL_TAC] THEN
  DISCH_THEN(MP_TAC o SPEC `e:real` o REWRITE_RULE[REALLIM_SEQUENTIALLY]) THEN
  ASM_SMT_TAC[]);;

let BEAL_DEG_SEGRE_CONTINUOUS_BOUND = prove
 (`!(K:num) e x0 y0 eps.
        &0 < eps
        ==> ?dl. &0 < dl /\
                 !x y. abs(x - x0) < dl /\
                       (!i. i IN ixprod (ixnums 2) (ixnums K)
                            ==> abs(y i - y0 i) < dl)
                       ==> abs(beal_deg_segre_bound K e (x,y) -
                               beal_deg_segre_bound K e (x0,y0)) < eps`,
  REPEAT GEN_TAC THEN SPEC_TAC(`eps:real`,`eps:real`) THEN
  MATCH_MP_TAC BEAL_DEG_SEGRE_SEQ_CONTINUOUS THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[beal_deg_segre_bound] THEN
  ABBREV_TAC `I' = ixprod (ixnums 2) (ixnums K)` THEN
  SUBGOAL_THEN `FINITE (I':idx->bool)` ASSUME_TAC THENL
   [EXPAND_TAC "I'" THEN
    SIMP_TAC[TR_BASIC_FINITE_IXPROD; TR_BASIC_FINITE_IXNUMS];
    ALL_TAC] THEN
  MATCH_MP_TAC REALLIM_LMUL THEN
  MATCH_MP_TAC REALLIM_SUB THEN CONJ_TAC THENL
   [ALL_TAC;
    REPEAT(MATCH_MP_TAC REALLIM_LMUL) THEN ASM_REWRITE_TAC[]] THEN
  MATCH_MP_TAC REALLIM_SUB THEN CONJ_TAC THENL
   [ASM_SIMP_TAC[REALLIM_SUM];
    ALL_TAC] THEN
  MATCH_MP_TAC REALLIM_REAL_CONTINUOUS_FUNCTION THEN
  REWRITE_TAC[REAL_CONTINUOUS_AT_SQRT] THEN
  MATCH_MP_TAC REALLIM_ADD THEN CONJ_TAC THENL
   [MATCH_MP_TAC REALLIM_POW THEN
    ASM_SIMP_TAC[REALLIM_SUM; REALLIM_LMUL];
    MATCH_MP_TAC REALLIM_SUM THEN ASM_SIMP_TAC[REALLIM_MUL; REALLIM_ADD]]);;

let BEAL_DEG_SEGRE_BOUND_LE_MEAN = prove
 (`!(K:num) e b d (n:num).
        &0 <= e /\ &0 < b /\ ~(n = 0)
        ==> beal_deg_segre_bound K e (&1 / b,(\i. &(d i) / &n / b)) <=
            beal_deg_mean (ixprod (ixnums 2) (ixnums K)) d n
              (\k. e / b * &(beal_deg_segre_count K k))`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[beal_deg_segre_bound; beal_deg_mean; beal_deg_keys] THEN
  ABBREV_TAC `I' = ixprod (ixnums 2) (ixnums K)` THEN
  SUBGOAL_THEN `FINITE (I':idx->bool)` ASSUME_TAC THENL
   [EXPAND_TAC "I'" THEN
    SIMP_TAC[TR_BASIC_FINITE_IXPROD; TR_BASIC_FINITE_IXNUMS];
    ALL_TAC] THEN
  ABBREV_TAC `P = ixpi (I':idx->bool) (\i. beal_wc n (d i))` THEN
  SUBGOAL_THEN `FINITE (P:idx->bool) /\ ~(P = {})` STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "P" THEN ASM_SIMP_TAC[TR_BASIC_FINITE_IXPI; BEAL_WC_FINITE;
      TR_BASIC_IXPI_EQ_EMPTY; BEAL_WC_NONEMPTY];
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 < &(CARD (P:idx->bool))` ASSUME_TAC THENL
   [ASM_SIMP_TAC[REAL_OF_NUM_LT; LT_NZ; CARD_EQ_0]; ALL_TAC] THEN
  (* the mean of one part *)
  SUBGOAL_THEN
   `!i:idx. sum (beal_wc n (d i)) (\k. &(beal_wc_val n k 0) / b) /
            &(CARD (beal_wc n (d i))) = &(d i) / &n / b`
  ASSUME_TAC THENL
   [X_GEN_TAC `i:idx` THEN
    MP_TAC(SPECL [`n:num`; `(d:idx->num) i`; `0`] BEAL_WC_EXPECT_VAL) THEN
    ASM_REWRITE_TAC[LT_NZ; beal_wc_expect] THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN
    REWRITE_TAC[real_div; SUM_RMUL] THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  (* the variance of one part *)
  SUBGOAL_THEN
   `!i:idx. sum (beal_wc n (d i))
                (\k. (beal_deg_segre_sign i * &(beal_wc_val n k 0) / b)
                     pow 2) /
            &(CARD (beal_wc n (d i))) -
            (beal_deg_segre_sign i * &(d i) / &n / b) pow 2 <=
            &(d i) / &n / b * (&(d i) / &n / b + &1 / b)`
  ASSUME_TAC THENL
   [X_GEN_TAC `i:idx` THEN
    MP_TAC(SPECL [`n:num`; `(d:idx->num) i`; `0`] BEAL_WC_EXPECT_SQ_LE) THEN
    ASM_REWRITE_TAC[LT_NZ; beal_wc_expect; REAL_POW_MUL; BEAL_DEG_SEGRE_SIGN;
      REAL_MUL_LID; real_div; SUM_RMUL] THEN
    ASM_SMT_TAC[REAL_LE_LMUL; REAL_LE_POW_2];
    ALL_TAC] THEN
  (* the deviation *)
  MP_TAC(ISPECL
   [`I':idx->bool`; `\i:idx. beal_wc n (d i)`;
    `\i:idx. beal_deg_segre_sign i * &(d i) / &n / b`;
    `\i:idx. &(d i) / &n / b * (&(d i) / &n / b + &1 / b)`;
    `\(i:idx) (k:idx). beal_deg_segre_sign i * &(beal_wc_val n k 0) / b`]
   BEAL_DEG_SEGRE_DEVIATION) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [ASM_SIMP_TAC[BEAL_WC_FINITE; BEAL_WC_NONEMPTY; SUM_LMUL;
      REAL_ARITH `(a * s) / c = a * s / c`];
    DISCH_THEN(LABEL_TAC "dev")] THEN
  (* the mean of the sum of the parts (BEAL_DEG_SEGRE_MARGINAL) *)
  SUBGOAL_THEN
   `sum P (\m. sum I' (\i:idx. &(beal_wc_val n (ixapp I' m i) 0) / b)) /
    &(CARD (P:idx->bool)) =
    sum I' (\i. &(d i) / &n / b)`
  (LABEL_TAC "marg") THENL
   [W(MP_TAC o PART_MATCH (lhand o rand) SUM_SWAP o lhand o lhand o snd) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    REWRITE_TAC[real_div; GSYM SUM_RMUL] THEN MATCH_MP_TAC SUM_EQ THEN
    X_GEN_TAC `i:idx` THEN DISCH_TAC THEN REWRITE_TAC[SUM_RMUL;
      GSYM real_div] THEN
    MP_TAC(ISPECL
     [`I':idx->bool`; `\i:idx. beal_wc n (d i)`; `i:idx`;
      `\k:idx. &(beal_wc_val n k 0) / b`] BEAL_DEG_SEGRE_MARGINAL) THEN
    ASM_SIMP_TAC[BEAL_WC_FINITE; BEAL_WC_NONEMPTY] THEN
    REWRITE_TAC[real_div; SUM_RMUL];
    ALL_TAC] THEN
  (* the pointwise bound, from BEAL_DEG_SEGRE_COUNT_GE *)
  SUBGOAL_THEN
   `!m:idx. e / &2 *
            (sum I' (\i. &(beal_wc_val n (ixapp I' m i) 0) / b) -
             abs(sum I' (\i. beal_deg_segre_sign i *
                             &(beal_wc_val n (ixapp I' m i) 0) / b)) -
             &2 * &K * &1 / b) <=
            e / b * &(beal_deg_segre_count K (beal_deg_parts n I' m 0))`
  (LABEL_TAC "pt") THENL
   [X_GEN_TAC `m:idx` THEN
    MP_TAC(SPECL [`K:num`; `beal_deg_parts n (I':idx->bool) m 0`]
      BEAL_DEG_SEGRE_COUNT_GE) THEN
    ASM_REWRITE_TAC[beal_deg_parts; real_div; REAL_MUL_ASSOC; SUM_RMUL;
      REAL_ABS_MUL; REAL_ABS_INV] THEN
    ASM_SIMP_TAC[REAL_ARITH `&0 < b ==> abs b = b`] THEN
    ABBREV_TAC
     `aa = sum I' (\i:idx. &(beal_wc_val n (ixapp I' m i) 0))` THEN
    ABBREV_TAC
     `ss = sum I' (\i:idx. beal_deg_segre_sign i *
                           &(beal_wc_val n (ixapp I' m i) 0))` THEN
    ABBREV_TAC
     `cc = &(beal_deg_segre_count K (beal_deg_parts n I' m 0))` THEN
    DISCH_TAC THEN
    MP_TAC(ISPECL [`e / &2 * inv b`; `aa - abs ss - &2 * &K`; `&2 * cc`]
      REAL_LE_LMUL) THEN
    ASM_SMT_TAC[REAL_LE_MUL; REAL_LE_INV_EQ];
    ALL_TAC] THEN
  (* the two steps of the chain of inequalities *)
  TRANS_TAC REAL_LE_TRANS
   `sum P (\m:idx. e / &2 *
            (sum I' (\i. &(beal_wc_val n (ixapp I' m i) 0) / b) -
             abs(sum I' (\i. beal_deg_segre_sign i *
                             &(beal_wc_val n (ixapp I' m i) 0) / b)) -
             &2 * &K * &1 / b)) / &(CARD (P:idx->bool))` THEN
  CONJ_TAC THENL
   [ALL_TAC;
    ASM_SMT_TAC[REAL_LE_DIV2_EQ; SUM_LE]] THEN
  ASM_SIMP_TAC[SUM_LMUL; SUM_SUB; SUM_CONST] THEN
  ABBREV_TAC
   `sa = sum P (\m:idx. sum I'
                 (\i:idx. &(beal_wc_val n (ixapp I' m i) 0) / b))` THEN
  ABBREV_TAC
   `sb = sum P (\m:idx. abs(sum I'
                 (\i:idx. beal_deg_segre_sign i *
                          &(beal_wc_val n (ixapp I' m i) 0) / b)))` THEN
  ABBREV_TAC
   `qq = sqrt(sum I' (\i:idx. beal_deg_segre_sign i * &(d i) / &n / b) pow 2 +
              sum I' (\i. &(d i) / &n / b * (&(d i) / &n / b + &1 / b)))` THEN
  ABBREV_TAC `mm = sum I' (\i:idx. &(d i) / &n / b)` THEN
  SUBGOAL_THEN
   `(e / &2 * (sa - sb - &2 * &K * &(CARD (P:idx->bool)) * &1 / b)) /
    &(CARD P) =
    e / &2 * (sa / &(CARD P) - sb / &(CARD P) - &2 * &K * &1 / b)`
  SUBST1_TAC THENL
   [UNDISCH_TAC `&0 < &(CARD (P:idx->bool))` THEN CONV_TAC REAL_FIELD;
    ALL_TAC] THEN
  MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REAL_ARITH_TAC);;

let BEAL_DEG_SEGRE_BOUND_ZERO = prove
 (`!(K:num) e a.
        &0 <= a
        ==> beal_deg_segre_bound K e (&0,(\i. a)) =
            (&2 * &K - sqrt(&2 * &K)) / &2 * (e * a)`,
  REPEAT STRIP_TAC THEN
  SIMP_TAC[beal_deg_segre_bound; REAL_ADD_RID; SUM_RMUL;
    BEAL_DEG_SEGRE_SUM_INPUTS; BEAL_DEG_SEGRE_SIGN; SUM_CONST;
    FINITE_NUMSEG_LT; CARD_NUMSEG_LT] THEN
  SUBGOAL_THEN
   `((&K * &1) * a + (&K * -- &1) * a) pow 2 + (&K * a) * a + (&K * a) * a =
    (&2 * &K) * a pow 2`
  SUBST1_TAC THENL [REAL_ARITH_TAC; ALL_TAC] THEN
  ASM_SIMP_TAC[SQRT_MUL; POW_2_SQRT] THEN REAL_ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* The law.                                                                  *)
(* ------------------------------------------------------------------------- *)

(* The determinant estimate consequence for the Segre application. s, a and  *)
(* e can vary by line but not input; d is the floor site, h j the site of    *)
(* all queries at line j; a j is the exposure for every input at line j; the *)
(* hypothesis beal_deg_bonus calls for monomial membership with gain         *)
(* e j / b * beal_deg_segre_count.                                           *)
let BEAL_DEG_SEGRE_THEORY_BOUND = prove
 (`!p (u:(W)net) (L:W->beal_lm) b (J:U->bool) (K:num) S d h s a e
    (M:W#(B)beal_lm_iota->U->(idx->B)->bool).
        lib_ultrafilter u /\ (!w. beal_lm_local_model p (L w)) /\
        beal_deg_rate p u L b /\
        FINITE J /\
        beal_deg_legs L J (ixprod (ixnums 2) (ixnums K)) M /\
        (!j. j IN J ==> &0 < s j) /\
        (!j. j IN J ==> e j <= s j) /\
        (!j. j IN J ==> &0 <= e j) /\
        (!j. j IN J ==> &0 <= a j) /\
        (!i. i IN ixprod (ixnums 2) (ixnums K)
             ==> beal_deg_exposed u L b J (S i) d h s a) /\
        beal_deg_bonus u L b J (ixprod (ixnums 2) (ixnums K)) (\i. s) M
          (\w j k. e j / b w * &(beal_deg_segre_count K k))
        ==> beal_asym_le (beal_deg_flat u)
              (\z. (&2 * &K - sqrt(&2 * &K)) / &2 * sum J (\j. e j * a j))
              (\z. beal_deg_multi_cost L J (ixprod (ixnums 2) (ixnums K))
                     S d h M z -
                   beal_deg_multi_cost L J (ixprod (ixnums 2) (ixnums K))
                     S d h
                     (beal_deg_plain L b (ixprod (ixnums 2) (ixnums K))
                                     (\i. s)) z)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `(&2 * &K - sqrt(&2 * &K)) / &2 * sum J (\j:U. e j * a j) =
    sum J (\j. beal_deg_segre_bound K (e j) (&0,(\i:idx. a j)))`
  SUBST1_TAC THENL
   [ASM_SMT_TAC[SUM_LMUL; SUM_EQ; BEAL_DEG_SEGRE_BOUND_ZERO];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`p:num`; `ixprod (ixnums 2) (ixnums K)`; `J:U->bool`;
    `((u:(W)net),(L:W->beal_lm),(b:W->real),(S:idx->beal_sector),(d:real^2),
      (h:U->real^2),(\i:idx. (s:U->real)),(\i:idx. (a:U->real))):beal_trial`;
    `M:W#(B)beal_lm_iota->U->(idx->B)->bool`;
    `\(w:W) (j:U) (k:idx->num). e j / b w * &(beal_deg_segre_count K k)`;
    `\j:U. beal_deg_segre_bound K (e j)`]
   BEAL_DEG_TRIAL_GAIN) THEN
  REWRITE_TAC[beal_deg_trial; BEAL_DEG_TRIAL_MK; beal_deg_trial_cost;
              beal_deg_trial_raw; beal_deg_trial_scores] THEN
  DISCH_THEN MATCH_MP_TAC THEN ASM_SIMP_TAC[TR_BASIC_FINITE_IXPROD;
    TR_BASIC_FINITE_IXNUMS] THEN
  CONJ_TAC THENL
   [X_GEN_TAC `j:U` THEN DISCH_TAC THEN
    MP_TAC(SPECL [`K:num`; `(e:U->real) j`; `&0`; `\i:idx. (a:U->real) j`]
      BEAL_DEG_SEGRE_CONTINUOUS_BOUND) THEN
    REWRITE_TAC[REAL_SUB_RZERO];
    ALL_TAC] THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP BEAL_DEG_RATE_POS) THEN
  MATCH_MP_TAC(REWRITE_RULE[IMP_CONJ] EVENTUALLY_MONO) THEN
  X_GEN_TAC `w:W` THEN REWRITE_TAC[] THEN DISCH_TAC THEN
  X_GEN_TAC `j:U` THEN DISCH_TAC THEN CONJ_TAC THENL
   [ALL_TAC;
    ASM_SIMP_TAC[BEAL_DEG_SEGRE_BOUND_LE_MEAN]] THEN
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  REWRITE_TAC[beal_deg_net; SUM_RMUL] THEN
  MP_TAC(SPEC_ALL BEAL_DEG_SEGRE_COUNT_LIP) THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `sum (ixprod (ixnums 2) (ixnums K)) (\i. &((k:idx->num) i)) <=
    sum (ixprod (ixnums 2) (ixnums K)) (\i. &((k':idx->num) i))`
  MP_TAC THENL
   [ASM_SMT_TAC[SUM_LE; TR_BASIC_FINITE_IXPROD; TR_BASIC_FINITE_IXNUMS];
    ALL_TAC] THEN
  ABBREV_TAC
   `sk = sum (ixprod (ixnums 2) (ixnums K)) (\i. &((k:idx->num) i))` THEN
  ABBREV_TAC
   `sk' = sum (ixprod (ixnums 2) (ixnums K))
              (\i. &((k':idx->num) i))` THEN
  ABBREV_TAC `ck = &(beal_deg_segre_count K k)` THEN
  ABBREV_TAC `ck' = &(beal_deg_segre_count K k')` THEN
  REPEAT DISCH_TAC THEN
  MP_TAC(ISPECL [`(e:U->real) j / (b:W->real) w`; `ck' - ck:real`;
                 `sk' - sk:real`] REAL_LE_LMUL) THEN
  MP_TAC(ISPECL [`(e:U->real) j / (b:W->real) w`;
                 `(s:U->real) j / (b:W->real) w`;
                 `sk' - sk:real`] REAL_LE_RMUL) THEN
  ASM_SIMP_TAC[REAL_LE_DIV; REAL_LT_IMP_LE; REAL_LE_DIV2_EQ] THEN
  ASM_REAL_ARITH_TAC);;

type_invention_error := false;;
