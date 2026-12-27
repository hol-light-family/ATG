(* ------------------------------------------------------------------------- *)
(* Clipping a product of numerical expansions: each factor is a sum of short *)
(* integer terms times powers of two; products with too many low factors are *)
(* dropped at a small error, positive combined exponents vanish modulo 2,    *)
(* and the high factors of surviving products are sparse.                    *)
(*                                                                           *)
(* Encoding:                                                                 *)
(* - The index set is a finite set Ix of a type K, with a family of finite   *)
(*   sets J i; the functions j that choose a member of J i for each i are    *)
(*   the members of cartesian_product Ix J. The products kept by             *)
(*   tr_tensor_diagonal_clip are given by a set comprehension.               *)
(* - tr_tensor_diagonal_clip takes the index set Ix as its first argument.   *)
(* - Integer powers of two are real_zpow; bounds on integers are bounds on   *)
(*   the absolute value of int.                                              *)
(* Real arithmetic: priority prioritize_real.                                *)
(* ------------------------------------------------------------------------- *)
(* Pruned for this repository: 16 of the 17 theorems of this file are kept.  *)

type_invention_error := false;;
needs "Tensor/tr_tensor_diagonal_near.ml";;
needs "Tensor/tr_tensor_diagonal_grammar_socket.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

let TR_TENSOR_DIAGONAL_PROD_TWO_ZPOW = prove
 (`!(s:K->bool) (e:K->int).
     FINITE s ==> product s (\i. &2 zpow e i) = &2 zpow isum s e`,
  GEN_TAC THEN GEN_TAC THEN SPEC_TAC(`s:K->bool`,`s:K->bool`) THEN
  MATCH_MP_TAC FINITE_INDUCT_STRONG THEN
  SIMP_TAC[PRODUCT_CLAUSES; ISUM_CLAUSES; REAL_ZPOW_0; REAL_ZPOW_ADD; REAL_OF_NUM_EQ; ARITH_EQ]);;

let TR_TENSOR_DIAGONAL_ERR_EQ_ZPOW = prove
 (`!n. tr_tensor_diagonal_err n = &2 zpow (--(&n))`,
  REWRITE_TAC[tr_tensor_diagonal_err; REAL_ZPOW_NEG; REAL_ZPOW_NUM]);;

let TR_TENSOR_DIAGONAL_ABS_PROD_LE_TWO_ZPOW = prove
 (`!(s:K->bool) (f:K->real) e m.
     FINITE s /\ (!i. i IN s ==> abs (f i) <= &2 zpow e i) /\ isum s e <= m
     ==> abs (product s f) <= &2 zpow m`,
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[GSYM PRODUCT_ABS] THEN
  TRANS_TAC REAL_LE_TRANS `product (s:K->bool) (\i. &2 zpow e i)` THEN
  ASM_SMT_TAC[PRODUCT_LE; TR_TENSOR_DIAGONAL_PROD_TWO_ZPOW; REAL_ZPOW_MONO]);;

let TR_TENSOR_DIAGONAL_ABS_SUM_LE_TWO_ZPOW = prove
 (`!(s:K->bool) (f:K->real) e b m.
     FINITE s /\ (!i. i IN s ==> abs (f i) <= &2 zpow e) /\
     CARD s <= 2 EXP b /\ &b + e <= m
     ==> abs (sum s f) <= &2 zpow m`,
  REPEAT STRIP_TAC THEN
  TRANS_TAC REAL_LE_TRANS `&(CARD (s:K->bool)) * &2 zpow e` THEN
  CONJ_TAC THENL [MATCH_MP_TAC SUM_ABS_BOUND THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  TRANS_TAC REAL_LE_TRANS `&2 zpow (&b + e)` THEN ASM_SMT_TAC[REAL_ZPOW_ADD;
    REAL_ZPOW_NUM; REAL_LE_RMUL; REAL_ZPOW_LE; REAL_OF_NUM_POW;
    REAL_ZPOW_MONO]);;

let tr_tensor_diagonal_clip = new_definition
 `tr_tensor_diagonal_clip (Ix:K->bool) B L w N (d:int) (e:K->int) <=>
    --(&L) * &w * &N <= d /\
    B * CARD {i | i IN Ix /\ &2 * e i <= --(&L) * &w} <= N /\
    d + isum Ix e <= &0`;;

let TR_TENSOR_DIAGONAL_CLIP_LOWER = prove
 (`!(Ix:K->bool) B L w N d e.
     FINITE Ix /\ tr_tensor_diagonal_clip Ix B L w N d e /\
     (!i. i IN Ix ==> --(&L) * &w <= e i) /\ CARD Ix <= N
     ==> --(&2) * &L * &w * &N <= d + isum Ix e`,
  REPEAT GEN_TAC THEN REWRITE_TAC[tr_tensor_diagonal_clip] THEN STRIP_TAC THEN
  SUBGOAL_THEN `&(CARD (Ix:K->bool)) * (--(&L) * &w) <= isum Ix (e:K->int)` ASSUME_TAC THENL
   [ASM_SIMP_TAC[GSYM ISUM_CONST] THEN MATCH_MP_TAC ISUM_LE THEN ASM_SIMP_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `&(CARD (Ix:K->bool)) * (&L * &w) <= &N * (&L * &w):int` ASSUME_TAC THENL
   [ASM_SMT_TAC[INT_LE_RMUL; INT_LE_MUL]; ALL_TAC] THEN
  ASM_SMT_TAC[]);;

let TR_TENSOR_DIAGONAL_CLIP_HIGH_BOUND = prove
 (`!(Ix:K->bool) B L w N d e.
     FINITE Ix /\ tr_tensor_diagonal_clip Ix B L w N d e /\
     (!i. i IN Ix ==> --(&L) * &w <= e i) /\ CARD Ix <= N /\ 0 < L /\ 0 < w
     ==> B * CARD {i | i IN Ix /\ &2 * &B * &L * &w <= e i} <= N`,
  REPEAT GEN_TAC THEN REWRITE_TAC[tr_tensor_diagonal_clip] THEN STRIP_TAC THEN
  SUBGOAL_THEN `isum (Ix:K->bool) (\i. if &2 * &B * &L * &w <= e i then &2 * &B * &L * &w else &0)
    <=
                isum Ix (\i. e i + &L * &w)` MP_TAC THENL
   [ASM_SMT_TAC[ISUM_LE; INT_LE_MUL]; ALL_TAC] THEN
  ASM_SIMP_TAC[GSYM ISUM_RESTRICT_SET; ISUM_ADD; ISUM_CONST; FINITE_RESTRICT] THEN
  ABBREV_TAC `h = CARD {i | i IN Ix /\ &2 * &B * &L * &w <= (e:K->int) i}` THEN DISCH_TAC THEN
  SUBGOAL_THEN `&(CARD (Ix:K->bool)) * (&L * &w) <= &N * (&L * &w):int` ASSUME_TAC THENL
   [MATCH_MP_TAC INT_LE_RMUL THEN ASM_SIMP_TAC[INT_OF_NUM_LE; INT_LE_MUL; INT_POS]; ALL_TAC] THEN
  SUBGOAL_THEN `(&2 * &L * &w) * &(B * h) <= (&2 * &L * &w) * &N:int` MP_TAC THENL
   [REWRITE_TAC[GSYM INT_OF_NUM_MUL] THEN ASM_SMT_TAC[]; ALL_TAC] THEN
  ASM_SMT_TAC[INT_LT_MUL; INT_OF_NUM_LT; INT_LE_LMUL_EQ; INT_OF_NUM_LE]);;

let TR_TENSOR_DIAGONAL_NEAR_OMIT_POS = prove
 (`!d v. &0 < d ==> tr_tensor_diagonal_near (&0) (&2 zpow d * real_of_int v) (&0)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `?n. d = &n + &1:int` (X_CHOOSE_THEN `n:num` SUBST1_TAC) THENL
   [EXISTS_TAC `num_of_int (d - &1)` THEN
    SIMP_TAC[INT_OF_NUM_OF_INT; ASSUME `&0 < d:int`; INT_ARITH `&0 < d:int ==> &0 <= d - &1`] THEN
    INT_ARITH_TAC;
    ALL_TAC] THEN
  REWRITE_TAC[tr_tensor_diagonal_near] THEN
  EXISTS_TAC `(&2:int) pow n * v` THEN
  REWRITE_TAC[INT_OF_NUM_ADD; REAL_ZPOW_NUM; int_mul_th; int_pow_th; int_of_num_th; REAL_POW_ADD;
    REAL_POW_1] THEN REAL_ARITH_TAC);;

let TR_TENSOR_DIAGONAL_NEAR_OMIT_POS_SUM = prove
 (`!(s:K->bool) (e:K->int) (v:K->int).
     FINITE s
     ==> tr_tensor_diagonal_near (&0) (sum s (\i. &2 zpow e i * real_of_int (v i)))
                      (sum {i | i IN s /\ e i <= &0}
                           (\i. &2 zpow e i * real_of_int (v i)))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[SUM_RESTRICT_SET] THEN
  ASM_SMT_TAC[TR_TENSOR_DIAGONAL_NEAR_SUM; SUM_0; TR_TENSOR_DIAGONAL_NEAR_REFL;
    TR_TENSOR_DIAGONAL_NEAR_OMIT_POS]);;

let TR_TENSOR_DIAGONAL_CLIP_PRODUCT_SUM = prove
 (`!(k:A->bool) (s:A->B->bool) (f:A->B->real).
     FINITE k /\ (!i. i IN k ==> FINITE (s i))
     ==> product k (\i. sum (s i) (f i)) =
         sum (cartesian_product k s) (\g. product k (\i. f i (g i)))`,
  MATCH_ACCEPT_TAC TR_TENSOR_DIAGONAL_GSOCK_PRODUCT_SUM);;

let TR_TENSOR_DIAGONAL_CLIP_REAL_OF_INT_IPRODUCT = prove
 (`!(s:A->bool) (f:A->int).
     FINITE s ==> real_of_int (iproduct s f) = product s (\i. real_of_int (f i))`,
  MATCH_ACCEPT_TAC TR_TENSOR_DIAGONAL_GSOCK_REAL_IPRODUCT);;

let TR_TENSOR_DIAGONAL_CLIP_FACTOR_BOUNDS = prove
 (`!(J0:M->bool) (e:M->int) (v:M->int) x B C L w.
     FINITE J0 /\ 0 < B /\ 8 * B * (C + 2) <= L /\ CARD J0 <= 2 EXP (C * w) /\
     abs x <= &2 pow (C * w) /\ (!j. j IN J0 ==> abs (v j) <= &2 pow (C * w)) /\
     x = sum J0 (\j. &2 zpow e j * real_of_int (v j))
     ==> abs (sum {j | j IN J0 /\ &2 * e j <= --(&L) * &w} (\j. &2 zpow e j * real_of_int (v j)))
           <= &2 zpow ((&(C * w) + &1) - &2 * &B * (&C + &2) * &w) /\
         abs (sum {j | j IN J0 /\ ~(&2 * e j <= --(&L) * &w)} (\j. &2 zpow e j * real_of_int (v j)))
           <= &2 zpow (&(C * w) + &1)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `&8 * &B * (&C + &2) * &w <= &L * &w:int` ASSUME_TAC THENL
   [ASM_SMT_TAC[INT_MUL_ASSOC; INT_LE_RMUL; INT_OF_NUM_MUL; INT_OF_NUM_LE]; ALL_TAC] THEN
  SUBGOAL_THEN `&1 * (&C + &2) * &w <= &B * (&C + &2) * &w:int` ASSUME_TAC THENL
   [ASM_SIMP_TAC[INT_LE_RMUL; INT_OF_NUM_LE; INT_OF_NUM_ADD; INT_OF_NUM_MUL; INT_POS; LE_1];
    ALL_TAC] THEN
  SUBGOAL_THEN `abs (sum {j | j IN (J0:M->bool) /\ &2 * (e:M->int) j <= --(&L) * &w}
                         (\j. &2 zpow e j * real_of_int ((v:M->int) j)))
                <= &2 zpow (--(&2 * &B * (&C + &2) * &w))` ASSUME_TAC THENL
   [MATCH_MP_TAC TR_TENSOR_DIAGONAL_ABS_SUM_LE_TWO_ZPOW THEN
    EXISTS_TAC `&(C * w) - &4 * &B * (&C + &2) * &w:int` THEN EXISTS_TAC `C * w:num` THEN
    ASM_SIMP_TAC[FINITE_RESTRICT] THEN REPEAT CONJ_TAC THENL
     [X_GEN_TAC `j:M` THEN REWRITE_TAC[IN_ELIM_THM] THEN STRIP_TAC THEN
      REWRITE_TAC[REAL_ABS_MUL; REAL_ABS_ZPOW; REAL_ABS_NUM] THEN
      TRANS_TAC REAL_LE_TRANS `&2 zpow (e:M->int) j * &2 pow (C * w)` THEN
      ASM_SMT_TAC[REAL_LE_LMUL; REAL_ZPOW_LE; REAL_ZPOW_NUM; REAL_ZPOW_ADD; REAL_ZPOW_MONO];
      TRANS_TAC LE_TRANS `CARD (J0:M->bool)` THEN
      ASM_SIMP_TAC[CARD_SUBSET; SUBSET_RESTRICT];
      ASM_SMT_TAC[INT_OF_NUM_MUL]];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [ASM_SMT_TAC[REAL_LE_TRANS; REAL_ZPOW_MONO; INT_POS];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `x = sum {j | j IN (J0:M->bool) /\ &2 * (e:M->int) j <= --(&L) * &w}
            (\j. &2 zpow e j * real_of_int ((v:M->int) j)) +
        sum {j | j IN J0 /\ ~(&2 * e j <= --(&L) * &w)}
            (\j. &2 zpow e j * real_of_int (v j))`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[GSYM SUM_CASES; COND_ID]; ALL_TAC] THEN
  MATCH_MP_TAC REAL_LE_TRANS THEN
  EXISTS_TAC `&2 pow (C * w) + &2 zpow (--(&2 * &B * (&C + &2) * &w))` THEN CONJ_TAC THENL
   [ASM_SMT_TAC[]; ALL_TAC] THEN
  SIMP_TAC[REAL_ZPOW_ADD; REAL_OF_NUM_EQ; ARITH_EQ; REAL_ZPOW_NUM; REAL_ZPOW_1] THEN
  MATCH_MP_TAC(REAL_ARITH `y <= x ==> x + y <= x * &2`) THEN
  ASM_SMT_TAC[REAL_ZPOW_NUM; REAL_ZPOW_MONO; INT_OF_NUM_MUL]);;

let TR_TENSOR_DIAGONAL_CLIP_TAIL = prove
 (`!(Ix:K->bool) (J:K->M->bool) (f:K->M->real) (low:K->M->bool) (P:(K->bool)->bool) a fee b.
     FINITE Ix /\ (!i. i IN Ix ==> FINITE (J i)) /\
     (!i. i IN Ix ==> abs (sum {j | j IN J i /\ low i j} (f i)) <= &2 zpow (a - fee)) /\
     (!i. i IN Ix ==> abs (sum {j | j IN J i /\ ~low i j} (f i)) <= &2 zpow a) /\
     (!S. S SUBSET Ix /\ P S ==> &(CARD Ix) * (a + &1) - &(CARD S) * fee <= b)
     ==> abs (sum {g | g IN cartesian_product Ix J /\ P {i | i IN Ix /\ low i (g i)}}
                  (\g. product Ix (\i. f i (g i)))) <= &2 zpow b`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `FINITE {g | g IN cartesian_product (Ix:K->bool) (J:K->M->bool) /\
                            (P:(K->bool)->bool) {i | i IN Ix /\ (low:K->M->bool) i (g i)}}`
  ASSUME_TAC THENL
   [MATCH_MP_TAC FINITE_RESTRICT THEN ASM_SIMP_TAC[FINITE_CARTESIAN_PRODUCT_FINITE]; ALL_TAC] THEN
  SUBGOAL_THEN `FINITE {S | S SUBSET (Ix:K->bool) /\ (P:(K->bool)->bool) S} /\
                CARD {S | S SUBSET Ix /\ P S} <= 2 EXP CARD Ix` STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[FINITE_SUBSET; FINITE_POWERSET; CARD_SUBSET; CARD_POWERSET]; ALL_TAC] THEN
  MP_TAC(ISPECL [`\g:K->M. {i | i IN (Ix:K->bool) /\ (low:K->M->bool) i (g i)}`;
                 `\g:K->M. product (Ix:K->bool) (\i. (f:K->M->real) i (g i))`;
                 `{g | g IN cartesian_product (Ix:K->bool) (J:K->M->bool) /\
                       (P:(K->bool)->bool) {i | i IN Ix /\ (low:K->M->bool) i (g i)}}`;
                 `{S | S SUBSET (Ix:K->bool) /\ (P:(K->bool)->bool) S}`] SUM_GROUP) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[SUBSET; FORALL_IN_IMAGE; IN_ELIM_THM];
    DISCH_THEN(SUBST1_TAC o SYM)] THEN
  MATCH_MP_TAC TR_TENSOR_DIAGONAL_ABS_SUM_LE_TWO_ZPOW THEN
  EXISTS_TAC `b - &(CARD (Ix:K->bool)):int` THEN EXISTS_TAC `CARD (Ix:K->bool)` THEN
  ASM_REWRITE_TAC[INT_ARITH `&n + b - &n:int <= b`] THEN
  X_GEN_TAC `S:K->bool` THEN DISCH_THEN(STRIP_ASSUME_TAC o REWRITE_RULE[IN_ELIM_THM]) THEN
  SUBGOAL_THEN
   `{x | x IN {g | g IN cartesian_product (Ix:K->bool) (J:K->M->bool) /\
                   (P:(K->bool)->bool) {i | i IN Ix /\ (low:K->M->bool) i (g i)}} /\
         {i | i IN Ix /\ low i (x i)} = S} =
    cartesian_product Ix (\i. {j | j IN J i /\ (low i j <=> i IN S)})`
  (fun th -> REWRITE_TAC[th]) THENL
   [REWRITE_TAC[EXTENSION; IN_ELIM_THM; IN_CARTESIAN_PRODUCT] THEN X_GEN_TAC `g:K->M` THEN
    EQ_TAC THENL
     [ASM_SMT_TAC[];
      STRIP_TAC THEN
      SUBGOAL_THEN `{i | i IN (Ix:K->bool) /\ (low:K->M->bool) i ((g:K->M) i)} = S` ASSUME_TAC THENL
       [ASM_SMT_TAC[]; ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[SUBSET]]];
    ALL_TAC] THEN
  ASM_SIMP_TAC[GSYM TR_TENSOR_DIAGONAL_CLIP_PRODUCT_SUM; FINITE_RESTRICT] THEN
  MATCH_MP_TAC TR_TENSOR_DIAGONAL_ABS_PROD_LE_TWO_ZPOW THEN
  EXISTS_TAC `\i:K. if i IN S then (a:int) - fee else a` THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [ASM_SMT_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `isum (Ix:K->bool) (\i. if i IN S then (a:int) - fee else a) =
                &(CARD Ix) * a - &(CARD (S:K->bool)) * fee` SUBST1_TAC THENL
   [SUBGOAL_THEN `(\i:K. if i IN S then (a:int) - fee else a) = (\i. a - (if i IN S then fee else &0))`
    SUBST1_TAC THENL
     [REWRITE_TAC[FUN_EQ_THM] THEN GEN_TAC THEN COND_CASES_TAC THEN INT_ARITH_TAC; ALL_TAC] THEN
    ASM_SIMP_TAC[ISUM_SUB; ISUM_CONST] THEN AP_TERM_TAC THEN
    REWRITE_TAC[GSYM ISUM_RESTRICT_SET] THEN
    SUBGOAL_THEN `{i | i IN (Ix:K->bool) /\ i IN S} = S` SUBST1_TAC THENL
     [ASM SET_TAC[]; ALL_TAC] THEN
    ASM_SMT_TAC[ISUM_CONST; FINITE_SUBSET];
    ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `S:K->bool`) THEN ASM_REWRITE_TAC[] THEN INT_ARITH_TAC);;

let TR_TENSOR_DIAGONAL_CLIP_COST = prove
 (`!n s B C N w.
     n <= N /\ ~(B * s <= N) /\ 0 < w
     ==> &n * ((&(C * w) + &1) + &1) - &s * (&2 * &B * (&C + &2) * &w) <= --(&(C * w * N)):int`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `&n * (&C * &w + &2) <= &N * (&C * &w + &2):int` ASSUME_TAC THENL
   [ASM_MESON_TAC[INT_LE_RMUL; INT_OF_NUM_LE; INT_OF_NUM_MUL; INT_OF_NUM_ADD; INT_POS];
    ALL_TAC] THEN
  SUBGOAL_THEN `(&N + &1) * (&2 * (&C + &2) * &w) <= (&B * &s) * (&2 * (&C + &2) * &w):int`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[INT_LE_RMUL; INT_OF_NUM_MUL]; ALL_TAC] THEN
  SUBGOAL_THEN `&N * &2 <= &N * (&4 * &w):int` ASSUME_TAC THENL
   [ASM_SMT_TAC[INT_LE_LMUL]; ALL_TAC] THEN
  REWRITE_TAC[GSYM INT_OF_NUM_MUL] THEN
  ASM_SMT_TAC[INT_OF_NUM_MUL]);;

let TR_TENSOR_DIAGONAL_CLIP_ABS_PRODUCT_BOUND = prove
 (`!(Ix:K->bool) (x:K->real) C w N.
     FINITE Ix /\ CARD Ix <= N /\ (!i. i IN Ix ==> abs (x i) <= &2 pow (C * w))
     ==> abs (product Ix x) <= &2 zpow (&(C * w * N))`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC TR_TENSOR_DIAGONAL_ABS_PROD_LE_TWO_ZPOW THEN
  EXISTS_TAC `\i:K. &(C * w):int` THEN ASM_SIMP_TAC[REAL_ZPOW_NUM; ISUM_CONST; INT_OF_NUM_MUL;
    INT_OF_NUM_LE] THEN
  ASM_MESON_TAC[LE_TRANS; LE_MULT_RCANCEL; MULT_AC; LE_REFL]);;

let TR_TENSOR_DIAGONAL_CLIP_PROD = prove
 (`!(Ix:K->bool) (J:K->M->bool) B C L w N d (e:K->M->int) (v:K->M->int) x.
     FINITE Ix /\ (!i. i IN Ix ==> FINITE (J i)) /\
     0 < B /\ 0 < w /\ 8 * B * (C + 2) <= L /\ d <= &0 /\ CARD Ix <= N /\
     (!i. i IN Ix ==> CARD (J i) <= 2 EXP (C * w)) /\
     (!i. i IN Ix ==> abs (x i) <= &2 pow (C * w)) /\
     (!i j. i IN Ix /\ j IN J i ==> abs (v i j) <= &2 pow (C * w)) /\
     (!i. i IN Ix ==> x i = sum (J i) (\j. &2 zpow e i j * real_of_int (v i j)))
     ==> tr_tensor_diagonal_near (tr_tensor_diagonal_err (C * w * N))
           (&2 zpow d * product Ix x)
           (sum {j | j IN cartesian_product Ix J /\
                     tr_tensor_diagonal_clip Ix B L w N d (\i. e i (j i))}
                (\j. &2 zpow (d + isum Ix (\i. e i (j i))) *
                     real_of_int (iproduct Ix (\i. v i (j i)))))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `2 * C <= L` ASSUME_TAC THENL
   [MP_TAC(SPECL [`1`; `B:num`; `C + 2`] LE_MULT_RCANCEL) THEN ASM_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `&2 * &C * &w * &N <= &L * &w * &N:int` ASSUME_TAC THENL
   [ASM_SMT_TAC[INT_MUL_ASSOC; INT_LE_RMUL]; ALL_TAC] THEN
  ASM_CASES_TAC `--(&L) * &w * &N <= (d:int)` THENL
   [ALL_TAC;
    ASM_REWRITE_TAC[tr_tensor_diagonal_clip; EMPTY_GSPEC; SUM_CLAUSES] THEN
    MATCH_MP_TAC TR_TENSOR_DIAGONAL_NEAR_OF_ABS THEN
    REWRITE_TAC[REAL_SUB_RZERO; TR_TENSOR_DIAGONAL_ERR_EQ_ZPOW; REAL_ABS_MUL; REAL_ABS_ZPOW;
                REAL_ABS_NUM] THEN
    TRANS_TAC REAL_LE_TRANS `&2 zpow d * &2 zpow (&(C * w * N))` THEN
    ASM_SMT_TAC[REAL_LE_LMUL; REAL_ZPOW_LE; TR_TENSOR_DIAGONAL_CLIP_ABS_PRODUCT_BOUND;
      REAL_ZPOW_ADD; REAL_ZPOW_MONO; INT_OF_NUM_MUL]] THEN
  SUBGOAL_THEN
   `!j. j IN cartesian_product (Ix:K->bool) (J:K->M->bool)
        ==> &2 zpow (d + isum Ix (\i. (e:K->M->int) i (j i))) *
            real_of_int (iproduct Ix (\i. (v:K->M->int) i (j i))) =
            &2 zpow d * product Ix (\i. &2 zpow e i (j i) * real_of_int (v i (j i)))`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    ASM_SIMP_TAC[PRODUCT_MUL; TR_TENSOR_DIAGONAL_PROD_TWO_ZPOW;
      TR_TENSOR_DIAGONAL_CLIP_REAL_OF_INT_IPRODUCT; REAL_ZPOW_ADD; REAL_OF_NUM_EQ; ARITH_EQ] THEN
    REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `&2 zpow d * product Ix (x:K->real) =
    sum {j | j IN cartesian_product (Ix:K->bool) (J:K->M->bool) /\
             B * CARD {i | i IN Ix /\ &2 * (e:K->M->int) i (j i) <= --(&L) * &w} <= N}
        (\j. &2 zpow (d + isum Ix (\i. e i (j i))) *
             real_of_int (iproduct Ix (\i. (v:K->M->int) i (j i)))) +
    &2 zpow d *
    sum {j | j IN cartesian_product Ix J /\
             ~(B * CARD {i | i IN Ix /\ &2 * e i (j i) <= --(&L) * &w} <= N)}
        (\j. product Ix (\i. &2 zpow e i (j i) * real_of_int (v i (j i))))`
  SUBST1_TAC THENL
   [SUBGOAL_THEN `product Ix (x:K->real) =
                  product Ix (\i. sum ((J:K->M->bool) i)
                    (\j. &2 zpow (e:K->M->int) i j * real_of_int ((v:K->M->int) i j)))`
    SUBST1_TAC THENL [MATCH_MP_TAC PRODUCT_EQ THEN ASM_SIMP_TAC[]; ALL_TAC] THEN
    ASM_SIMP_TAC[TR_TENSOR_DIAGONAL_CLIP_PRODUCT_SUM; GSYM SUM_LMUL] THEN
    MP_TAC(BETA_RULE(ISPECL [`cartesian_product (Ix:K->bool) (J:K->M->bool)`;
      `\j:K->M. B * CARD {i | i IN Ix /\ &2 * (e:K->M->int) i (j i) <= --(&L) * &w} <= N`]
      SUM_CASES)) THEN
    DISCH_THEN(fun th -> ASM_SIMP_TAC[GSYM th; FINITE_CARTESIAN_PRODUCT_FINITE]) THEN
    MATCH_MP_TAC SUM_EQ THEN ASM_SIMP_TAC[COND_ID];
    ALL_TAC] THEN
  MATCH_MP_TAC TR_TENSOR_DIAGONAL_NEAR_MONO THEN
  EXISTS_TAC `tr_tensor_diagonal_err (C * w * N) + &0` THEN
  CONJ_TAC THENL [ALL_TAC; REAL_ARITH_TAC] THEN
  TRANS_TAC TR_TENSOR_DIAGONAL_NEAR_TRANS `sum {j | j IN cartesian_product (Ix:K->bool)
    (J:K->M->bool) /\ B * CARD {i | i IN Ix /\ &2 * (e:K->M->int) i (j i) <= --(&L) * &w} <= N} (\j.
    &2 zpow (d + isum Ix (\i. e i (j i))) * real_of_int (iproduct Ix (\i. (v:K->M->int) i (j i))))`
    THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC TR_TENSOR_DIAGONAL_NEAR_OF_ABS THEN
    REWRITE_TAC[REAL_ARITH `(a + b) - a:real = b`; TR_TENSOR_DIAGONAL_ERR_EQ_ZPOW; REAL_ABS_MUL;
      REAL_ABS_ZPOW; REAL_ABS_NUM] THEN
    TRANS_TAC REAL_LE_TRANS `&1 * &2 zpow (--(&(C * w * N)))` THEN CONJ_TAC THENL
     [MATCH_MP_TAC REAL_LE_MUL2 THEN SIMP_TAC[REAL_ZPOW_LE; REAL_POS; REAL_ABS_POS] THEN
      CONJ_TAC THENL
       [GEN_REWRITE_TAC RAND_CONV [GSYM(SPEC `&2` REAL_ZPOW_0)] THEN
        MATCH_MP_TAC REAL_ZPOW_MONO THEN ASM_REWRITE_TAC[] THEN REAL_ARITH_TAC;
        ALL_TAC] THEN
      MP_TAC(BETA_RULE(ISPECL
        [`Ix:K->bool`; `J:K->M->bool`;
         `\i:K j:M. &2 zpow (e:K->M->int) i j * real_of_int ((v:K->M->int) i j)`;
         `\i:K j:M. &2 * (e:K->M->int) i j <= --(&L) * &w`;
         `\S:K->bool. ~(B * CARD S <= N)`;
         `&(C * w) + &1:int`; `&2 * &B * (&C + &2) * &w:int`; `--(&(C * w * N)):int`]
        TR_TENSOR_DIAGONAL_CLIP_TAIL)) THEN
      DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
       [ALL_TAC; ALL_TAC; ASM_SMT_TAC[TR_TENSOR_DIAGONAL_CLIP_COST]] THEN
      X_GEN_TAC `i:K` THEN DISCH_TAC THEN
      MP_TAC(ISPECL [`(J:K->M->bool) i`; `(e:K->M->int) i`; `(v:K->M->int) i`; `(x:K->real) i`;
                     `B:num`; `C:num`; `L:num`; `w:num`] TR_TENSOR_DIAGONAL_CLIP_FACTOR_BOUNDS) THEN
      ASM_SIMP_TAC[];
      REAL_ARITH_TAC];
    ALL_TAC] THEN
  MP_TAC(BETA_RULE(ISPECL
    [`{j | j IN cartesian_product (Ix:K->bool) (J:K->M->bool) /\
           B * CARD {i | i IN Ix /\ &2 * (e:K->M->int) i (j i) <= --(&L) * &w} <= N}`;
     `\j:K->M. d + isum (Ix:K->bool) (\i. (e:K->M->int) i (j i))`;
     `\j:K->M. iproduct (Ix:K->bool) (\i. (v:K->M->int) i (j i))`]
    TR_TENSOR_DIAGONAL_NEAR_OMIT_POS_SUM)) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[FINITE_RESTRICT; FINITE_CARTESIAN_PRODUCT_FINITE]; ALL_TAC] THEN
  MATCH_MP_TAC EQ_IMP THEN AP_TERM_TAC THEN AP_THM_TAC THEN AP_TERM_TAC THEN
  ASM_SMT_TAC[tr_tensor_diagonal_clip]);;
