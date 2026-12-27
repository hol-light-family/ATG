(* ========================================================================= *)
(* The invariant beal_cal_tree_run_valid along the selection tree: the       *)
(* moment generating function of the depths is multiplicative on a product   *)
(* of index sets, small for small increments, and controls the lower tail    *)
(* of the depths; the root is valid at the level 0; validity passes to the   *)
(* erased node and to the child for a small move, one level up. (The         *)
(* one-letter increment uses the quadratic estimate for the exponential.)    *)
(*                                                                           *)
(* Encoding (see Beal/beal_calibration_tree_definitions.ml).                 *)
(* - Functions on a finite index set are f, h:idx->real with index sets A,   *)
(*   A' (FINITE and, in places, ~(A = {})); the product of A and A' is       *)
(*   ixprod A A' (components ixfst i, ixsnd i); expectations are             *)
(*   sum A f / &(CARD A).                                                    *)
(* - The exponents of the powers of a rate are integers: beal_rate_r g i     *)
(*   with i:int (in BEAL_CAL_TREE_STEP_SUM also k is an integer: the         *)
(*   statement has no field).                                                *)
(* - The erased node of x is the node x on the label set {}; the child of    *)
(*   x on (A,J) is on                                                        *)
(*   (beal_cal_state_ix s A, ixsum J (beal_cal_tree_gal k)).                 *)
(* - BEAL_CAL_TREE_RUN_IX_STEP is proved for every code i (no hypothesis on  *)
(*   i: the increment of every code is at most 2).                           *)
(* - BEAL_CAL_TREE_RUN_VALID_ROOT is proved from number_field k alone (no    *)
(*   hypothesis on fam, no input).                                           *)
(* - BEAL_CAL_TREE_RUN_VALID_ERASE has no hypothesis beyond the validity of  *)
(*   x.                                                                      *)
(* Inputs: Beal/beal_calibration_tree_price.ml (BEAL_CAL_TREE_RUN_WIDTH_ADD  *)
(* for the condition scale of BEAL_CAL_TREE_RUN_VALID_CHILD), with it the    *)
(* definitions file and the frame and move files                             *)
(* (BEAL_CAL_TREE_FRAME_SOUND_ROOT, _FRAME_SOUND_ERASE, _FRAME_SOUND_TENSOR, *)
(* BEAL_CAL_TREE_MOVE_SOUND).                                                *)
(* Auxiliary lemmas (prefix BEAL_CAL_TREE_VALIDITY_):                        *)
(* BEAL_CAL_TREE_VALIDITY_SUM_IXPROD_MUL (a sum over a                       *)
(* product index set), _MEAN_ADD, _DIV_MUL, _EXP_QUAD (exp u <= &1 + u +     *)
(* &2 * u pow 2 for u <= &1 / &2: the quadratic estimate), _TAIL_POINT,      *)
(* _TAIL_RATE (the two halves of BEAL_CAL_TREE_MGF_TAIL), _FORALL_IN_IXSUM,  *)
(* _MGF_NONNEG, _LETTER_NONEMPTY.                                            *)
(* Arithmetic priority: real.                                                *)
(* ========================================================================= *)

type_invention_error := false;;
needs "Beal/pbeal_prelude.ml";;
needs "Beal/beal_prelude.ml";;
needs "Beal/beal_calibration_tree_price.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* The moment generating function of the depths.                             *)
(* ------------------------------------------------------------------------- *)

(* A sum over a product index set of a product of functions of the components *)
let BEAL_CAL_TREE_VALIDITY_SUM_IXPROD_MUL = prove
 (`!A L (F':idx->real) (G:idx->real).
        FINITE A /\ FINITE L
        ==> sum (ixprod A L) (\i. F' (ixfst i) * G (ixsnd i)) =
            sum A F' * sum L G`,
  ASM_SIMP_TAC[RH_PRICE_ARCH_SUM_IXPROD_LEMMA; TR_BASIC_IXPAIR; SUM_LMUL;
    SUM_RMUL]);;

(* The mean of a sum of functions of the components *)
let BEAL_CAL_TREE_VALIDITY_MEAN_ADD = prove
 (`!sa sb ca cb.
        ~(ca = &0) /\ ~(cb = &0)
        ==> (cb * sa + ca * sb) / (ca * cb) = sa / ca + sb / cb`,
  CONV_TAC REAL_FIELD);;

(* The quotient of a product by a product *)
let BEAL_CAL_TREE_VALIDITY_DIV_MUL = prove
 (`!sa sb ca cb. (sa * sb) / (ca * cb) = sa / ca * sb / cb`,
  REWRITE_TAC[real_div; REAL_INV_MUL] THEN REAL_ARITH_TAC);;

let BEAL_CAL_TREE_MGF_PRODUCT = prove
 (`!g A A' (f:idx->real) (h:idx->real).
        FINITE A /\ ~(A = {}) /\ FINITE A' /\ ~(A' = {})
        ==> beal_cal_tree_mgf (ixprod A A') g
              (\i. f (ixfst i) + h (ixsnd i)) =
            beal_cal_tree_mgf A g f * beal_cal_tree_mgf A' g h`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[beal_cal_tree_mgf; ETA_AX] THEN
  ASM_SIMP_TAC[BEAL_CAL_TREE_PRICE_SUM_IXPROD_ADD; TR_BASIC_CARD_IXPROD;
               GSYM REAL_OF_NUM_MUL] THEN
  ASM_SIMP_TAC[BEAL_CAL_TREE_VALIDITY_MEAN_ADD; REAL_OF_NUM_EQ; CARD_EQ_0] THEN
  REWRITE_TAC[REAL_ARITH
   `c * ((m + m') - (a + b)) = c * (m - a) + c * (m' - b)`; REAL_EXP_ADD] THEN
  ASM_SMT_TAC[BEAL_CAL_TREE_VALIDITY_SUM_IXPROD_MUL;
    BEAL_CAL_TREE_VALIDITY_DIV_MUL]);;

let BEAL_CAL_TREE_STEP_SUM = prove
 (`!g (i:int) (j:int) (k:int).
        i < k /\ j < k
        ==> beal_rate_r g i + beal_rate_r g j < beal_rate_r g k`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `beal_rate_r g k = beal_rate_r g (k - &1) * beal_rate_r g (&1)`
  SUBST1_TAC THENL
   [REWRITE_TAC[GSYM BEAL_RATE_R_ADD] THEN AP_TERM_TAC THEN INT_ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(SPECL [`beal_rate_r g (k - &1)`; `&2`; `beal_rate_r g (&1)`]
    REAL_LT_LMUL) THEN
  ASM_SMT_TAC[BEAL_RATE_R_POS; BEAL_RATE_BIG; BEAL_RATE_R_MONOTONE]);;

(* A quadratic upper estimate for the exponential (from &1 - u <= exp(--u))  *)
let BEAL_CAL_TREE_VALIDITY_EXP_QUAD = prove
 (`!u. u <= &1 / &2 ==> exp u <= &1 + u + &2 * u pow 2`,
  REPEAT STRIP_TAC THEN
  TRANS_TAC REAL_LE_TRANS `inv(&1 - u)` THEN CONJ_TAC THENL
   [ASM_SMT_TAC[REAL_EXP_LE_X; REAL_EXP_NEG; REAL_LE_INV2];
    REWRITE_TAC[REAL_ARITH `inv x = &1 / x`] THEN
    SUBGOAL_THEN `&0 < &1 - u` ASSUME_TAC THENL
     [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    ASM_SIMP_TAC[REAL_LE_LDIV_EQ] THEN
    MP_TAC(SPECL [`u pow 2`; `&1 - &2 * u`] REAL_LE_MUL) THEN
    REWRITE_TAC[REAL_LE_POW_2] THEN
    ANTS_TAC THENL [ASM_REAL_ARITH_TAC; REAL_ARITH_TAC]]);;

let BEAL_CAL_TREE_MGF_POINT = prove
 (`!g x y.
        abs x <= beal_rate_r g (&1) /\ abs y <= beal_rate_r g (&1)
        ==> exp(beal_rate_r g (-- &5200) * (x - y)) <=
            beal_rate_r g (-- &10100) + &1 +
            beal_rate_r g (-- &5200) * (x - y)`,
  REPEAT STRIP_TAC THEN
  ABBREV_TAC `u = beal_rate_r g (-- &5200) * (x - y)` THEN
  SUBGOAL_THEN `abs u <= beal_rate_r g (-- &5198)` ASSUME_TAC THENL
   [EXPAND_TAC "u" THEN REWRITE_TAC[REAL_ABS_MUL] THEN
    SUBGOAL_THEN `beal_rate_r g (-- &5198) =
                  beal_rate_r g (-- &5200) * beal_rate_r g (&2)`
    SUBST1_TAC THENL
     [ASM_SMT_TAC[BEAL_RATE_R_ADD];
      ALL_TAC] THEN
    MP_TAC(SPECL [`g:beal_rate`; `-- &5200:int`] BEAL_RATE_R_POS) THEN
    DISCH_TAC THEN
    ASM_SIMP_TAC[REAL_ARITH `&0 < c ==> abs c = c`; REAL_LE_LMUL_EQ] THEN
    ASM_SMT_TAC[BEAL_CAL_TREE_STEP_SUM];
    ALL_TAC] THEN
  SUBGOAL_THEN `beal_rate_r g (-- &5198) <= &1 / &2` ASSUME_TAC THENL
   [TRANS_TAC REAL_LE_TRANS `beal_rate_r g (-- &1)` THEN CONJ_TAC THENL
     [MATCH_MP_TAC BEAL_RATE_R_MONOTONE THEN CONV_TAC INT_REDUCE_CONV;
      MP_TAC(SPECL [`g:beal_rate`; `-- &1:int`; `&1:int`] BEAL_RATE_R_ADD) THEN
      CONV_TAC INT_REDUCE_CONV THEN REWRITE_TAC[BEAL_RATE_R_ZERO] THEN
      MP_TAC(SPECL [`beal_rate_r g (-- &1)`; `&2`; `beal_rate_r g (&1)`]
        REAL_LE_LMUL) THEN
      ASM_SMT_TAC[BEAL_RATE_BIG]];
    ALL_TAC] THEN
  MP_TAC(SPEC `u:real` BEAL_CAL_TREE_VALIDITY_EXP_QUAD) THEN
  ANTS_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `u pow 2 <= beal_rate_r g (-- &10396)` ASSUME_TAC THENL
   [ASM_SMT_TAC[BEAL_RATE_R_POW; REAL_POW2_ABS; REAL_POW_LE2];
    ALL_TAC] THEN
  MP_TAC(SPECL [`g:beal_rate`; `-- &10396:int`; `-- &10396:int`;
                `-- &10100:int`] BEAL_CAL_TREE_STEP_SUM) THEN
  CONV_TAC INT_REDUCE_CONV THEN ASM_REAL_ARITH_TAC);;

let BEAL_CAL_TREE_MGF_SMALL = prove
 (`!g A (f:idx->real).
        FINITE A /\ ~(A = {}) /\
        (!i. i IN A ==> abs(f i) <= beal_rate_r g (&1))
        ==> beal_cal_tree_mgf A g f <= exp(beal_rate_r g (-- &10100))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[beal_cal_tree_mgf; ETA_AX] THEN
  SUBGOAL_THEN `&0 < &(CARD(A:idx->bool))` ASSUME_TAC THENL
   [ASM_SIMP_TAC[REAL_OF_NUM_LT; LT_NZ; CARD_EQ_0]; ALL_TAC] THEN
  SUBGOAL_THEN `abs(sum A (f:idx->real) / &(CARD A)) <= beal_rate_r g (&1)`
  MP_TAC THENL
   [ASM_SMT_TAC[REAL_ABS_DIV; REAL_ABS_NUM; REAL_LE_LDIV_EQ; SUM_ABS_LE;
     SUM_CONST];
    ALL_TAC] THEN
  ABBREV_TAC `m = sum A (f:idx->real) / &(CARD A)` THEN DISCH_TAC THEN
  TRANS_TAC REAL_LE_TRANS
   `sum A (\i:idx. beal_rate_r g (-- &10100) + &1 +
                   beal_rate_r g (-- &5200) * (m - f i)) / &(CARD A)` THEN
  CONJ_TAC THENL
   [ASM_SMT_TAC[REAL_LE_DIV2_EQ; SUM_LE; BEAL_CAL_TREE_MGF_POINT];
    ALL_TAC] THEN
  ASM_SIMP_TAC[SUM_ADD; SUM_CONST; SUM_LMUL; SUM_SUB] THEN
  SUBGOAL_THEN
   `(&(CARD(A:idx->bool)) * beal_rate_r g (-- &10100) +
     &(CARD A) * &1 +
     beal_rate_r g (-- &5200) * (&(CARD A) * m - sum A (f:idx->real))) /
    &(CARD A) =
    beal_rate_r g (-- &10100) + &1`
  SUBST1_TAC THENL
   [UNDISCH_TAC `sum A (f:idx->real) / &(CARD A) = m` THEN
    UNDISCH_TAC `&0 < &(CARD(A:idx->bool))` THEN CONV_TAC REAL_FIELD;
    MP_TAC(SPEC `beal_rate_r g (-- &10100)` REAL_EXP_LE_X) THEN
    REAL_ARITH_TAC]);;

(* The pointwise estimate of BEAL_CAL_TREE_MGF_TAIL *)
let BEAL_CAL_TREE_VALIDITY_TAIL_POINT = prove
 (`!g x y.
        beal_rate_r g (-- &5200) * max (x - beal_rate_r g (&6000) - y) (&0) <=
        exp(--(beal_rate_r g (&800))) *
        exp(beal_rate_r g (-- &5200) * (x - y))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[GSYM REAL_EXP_ADD] THEN
  ASM_SMT_TAC[BEAL_RATE_R_ADD; REAL_EXP_POS_LE; REAL_EXP_LE_X]);;

(* The numerical heart of BEAL_CAL_TREE_MGF_TAIL *)
let BEAL_CAL_TREE_VALIDITY_TAIL_RATE = prove
 (`!g (l:num).
        &l <= beal_rate_r g (&10000)
        ==> exp(--(beal_rate_r g (&800))) *
            exp(&l * beal_rate_r g (-- &10100)) <=
            beal_rate_r g (-- &5200) * beal_rate_r g (-- &9000000)`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[GSYM REAL_EXP_ADD; GSYM BEAL_RATE_R_ADD] THEN
  CONV_TAC(DEPTH_CONV INT_ADD_CONV) THEN
  MP_TAC(SPECL [`g:beal_rate`; `-- &9005200:int`] BEAL_RATE_R_POS) THEN
  DISCH_THEN(fun th ->
    GEN_REWRITE_TAC RAND_CONV [GSYM(MATCH_MP EXP_LOG th)]) THEN
  REWRITE_TAC[REAL_EXP_MONO_LE] THEN
  GEN_REWRITE_TAC (RAND_CONV) [BEAL_RATE_LOG_R] THEN
  REWRITE_TAC[int_neg_th; int_of_num_th] THEN
  SUBGOAL_THEN `&l * beal_rate_r g (-- &10100) <= beal_rate_r g (-- &100)`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[BEAL_RATE_R_ADD; REAL_LE_RMUL; REAL_LT_IMP_LE; BEAL_RATE_R_POS];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `&9005200 * log(beal_rate_r g (&1)) <= beal_rate_r g (&2)`
  ASSUME_TAC THENL
   [SUBGOAL_THEN
     `beal_rate_r g (&2) = beal_rate_r g (&1) * beal_rate_r g (&1)`
    SUBST1_TAC THENL
     [ASM_SMT_TAC[BEAL_RATE_R_ADD];
      ALL_TAC] THEN
    MP_TAC(SPEC `g:beal_rate` BEAL_RATE_BIG) THEN DISCH_TAC THEN
    MP_TAC(SPEC `beal_rate_r g (&1) - &1` LOG_LE) THEN
    ASM_SMT_TAC[REAL_LE_MUL2; BEAL_RATE_LOG_BIG_P];
    ALL_TAC] THEN
  ASM_SMT_TAC[BEAL_CAL_TREE_STEP_SUM]);;

let BEAL_CAL_TREE_MGF_TAIL = prove
 (`!g A (l:num) (f:idx->real).
        FINITE A /\ &l <= beal_rate_r g (&10000) /\
        beal_cal_tree_mgf A g f <= exp(&l * beal_rate_r g (-- &10100))
        ==> sum A (\i. max (sum A (\j. f j) / &(CARD A) -
                            beal_rate_r g (&6000) - f i) (&0)) /
            &(CARD A) <=
            beal_rate_r g (-- &9000000)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`g:beal_rate`; `-- &5200:int`] BEAL_RATE_R_POS) THEN
  DISCH_TAC THEN
  FIRST_ASSUM(fun th ->
    GEN_REWRITE_TAC I [GSYM(MATCH_MP REAL_LE_LMUL_EQ th)]) THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP BEAL_CAL_TREE_VALIDITY_TAIL_RATE) THEN
  MATCH_MP_TAC(REAL_ARITH `x <= y ==> y <= z ==> x <= z`) THEN
  TRANS_TAC REAL_LE_TRANS
   `exp(--(beal_rate_r g (&800))) * beal_cal_tree_mgf A g f` THEN
  CONJ_TAC THENL
   [ALL_TAC;
    MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REWRITE_TAC[REAL_EXP_POS_LE]] THEN
  REWRITE_TAC[beal_cal_tree_mgf; real_div; REAL_MUL_ASSOC] THEN
  ASM_SMT_TAC[REAL_LE_RMUL; REAL_LE_INV_EQ; SUM_LMUL; SUM_LE;
    BEAL_CAL_TREE_VALIDITY_TAIL_POINT]);;

(* ------------------------------------------------------------------------- *)
(* Validity of the root, of the erased node and of a child.                  *)
(* ------------------------------------------------------------------------- *)

let BEAL_CAL_TREE_RUN_VALID_ROOT = prove
 (`!k s g fam.
        number_field k
        ==> beal_cal_tree_run_valid k s g fam {ixunit} {} 0
              (beal_cal_tree_run_root k g fam)`,
  REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[beal_cal_tree_run_valid; BEAL_CAL_TREE_RUN_ROOT_CLAUSES;
               BEAL_CAL_TREE_FRAME_SOUND_ROOT; NOT_IN_EMPTY; LE_0;
               BEAL_CAL_TREE_FRAME_ROOT_CLAUSES; beal_cal_tree_mgf;
               SUM_SING; CARD_SING; REAL_DIV_1; REAL_SUB_REFL;
               REAL_MUL_RZERO; REAL_MUL_LZERO; REAL_ABS_NUM;
               REAL_LE_REFL; MULT_CLAUSES; ADD_CLAUSES; LE_REFL]);;

let BEAL_CAL_TREE_RUN_DEVIATION = prove
 (`!g (l:num) x y b.
        abs(x - b) <= &l * beal_rate_r g (&1) /\
        abs y <= beal_rate_r g (&1)
        ==> abs(x + y - b) <= &(l + 1) * beal_rate_r g (&1)`,
  REWRITE_TAC[GSYM REAL_OF_NUM_ADD] THEN REAL_ARITH_TAC);;

(* For every code i: no hypothesis on i *)
let BEAL_CAL_TREE_RUN_IX_STEP = prove
 (`!g (l:num) (n:num) i.
        beal_rate_n g 500000 <= n /\ n <= beal_rate_n g 500000 + 2 * l
        ==> beal_rate_n g 500000 <= n + beal_cal_tree_inc i /\
            n + beal_cal_tree_inc i <= beal_rate_n g 500000 + 2 * (l + 1)`,
  ASM_SMT_TAC[beal_cal_tree_inc; ixcase]);;

(* The erased node is x on the label set {} *)
let BEAL_CAL_TREE_RUN_VALID_ERASE = prove
 (`!k s g fam A J (l:num) x.
        beal_cal_tree_run_valid k s g fam A J l x
        ==> beal_cal_tree_run_valid k s g fam A {} l x`,
  ASM_SIMP_TAC[beal_cal_tree_run_valid; NOT_IN_EMPTY;
    BEAL_CAL_TREE_FRAME_SOUND_ERASE]);;

(* The moment generating function is nonnegative *)
let BEAL_CAL_TREE_VALIDITY_MGF_NONNEG = prove
 (`!A g (h:idx->real). &0 <= beal_cal_tree_mgf A g h`,
  REPEAT GEN_TAC THEN REWRITE_TAC[beal_cal_tree_mgf] THEN
  ASM_SMT_TAC[REAL_LE_DIV; SUM_POS_LE; REAL_EXP_POS_LE]);;

let BEAL_CAL_TREE_VALIDITY_LETTER_NONEMPTY = prove
 (`!m:num. ~(beal_cal_letter m = {})`,
  ASM_SMT_TAC[BEAL_CAL_LETTER_FINITE; CARD_CLAUSES]);;

let BEAL_CAL_TREE_RUN_VALID_CHILD = prove
 (`!k emb s C (D:num) g e fam A J (l:num) x a.
        beal_spectral_field k /\ beal_spectral_input k emb s /\
        beal_cal_tree_run k s C D g e fam /\
        FINITE A /\ ~(A = {}) /\ FINITE J /\ beal_cal_tree_node k A J x /\
        beal_cal_tree_move k s D a /\
        beal_cal_tree_run_valid k s g fam A J l x /\
        l < beal_rate_n g 10000 /\
        beal_cal_tree_move_small k s D a g
        ==> beal_cal_tree_run_valid k s g fam (beal_cal_state_ix s A)
              (ixsum J (beal_cal_tree_gal k)) (l + 1)
              (beal_cal_tree_run_child k s D g A l x a)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_SPECTRAL_FIELD_NUMBER_FIELD) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_CAL_TREE_NODE_F) THEN
  SUBGOAL_THEN
   `beal_cal_tree_frame k (beal_cal_letter (beal_spectral_input_m s))
      (beal_cal_tree_gal k)
      (beal_cal_tree_move_frame k s D a (beal_cal_tree_band s g l)) /\
    beal_cal_tree_frame_sound k (beal_cal_letter (beal_spectral_input_m s))
      (beal_cal_tree_gal k)
      (beal_cal_tree_move_frame k s D a (beal_cal_tree_band s g l))`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[BEAL_CAL_TREE_MOVE_FRAME; BEAL_CAL_TREE_MOVE_SOUND];
    ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [beal_cal_tree_run_valid]) THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (LABEL_TAC "ix") (CONJUNCTS_THEN2 (LABEL_TAC "scale")
    (CONJUNCTS_THEN2
      (X_CHOOSE_THEN `tag:idx->num`
        (CONJUNCTS_THEN2 (LABEL_TAC "tagb") (LABEL_TAC "tagi")))
      (CONJUNCTS_THEN2 (LABEL_TAC "len") (CONJUNCTS_THEN2 (LABEL_TAC "h")
        (CONJUNCTS_THEN2 (LABEL_TAC "reb") (LABEL_TAC "mom"))))))))) THEN
  FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [beal_cal_tree_move_small]) THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "sh")
    (CONJUNCTS_THEN2 (LABEL_TAC "slen") (LABEL_TAC "st"))) THEN
  REWRITE_TAC[beal_cal_tree_run_valid; BEAL_CAL_TREE_RUN_CHILD_CLAUSES;
              beal_cal_state_ix; BEAL_CAL_TREE_FRAME_TENSOR_CLAUSES;
              BEAL_CAL_TREE_MOVE_FRAME_CLAUSES] THEN
  REPEAT CONJ_TAC THENL
   [(* level *)
    ASM_ARITH_TAC;
    (* sound *)
    ASM_SIMP_TAC[BEAL_CAL_TREE_FRAME_SOUND_TENSOR; BEAL_CAL_LETTER_FINITE];
    (* ix *)
    REWRITE_TAC[TR_BASIC_FORALL_IN_IXPROD; TR_BASIC_IXPAIR] THEN
    ASM_SMT_TAC[BEAL_CAL_TREE_RUN_IX_STEP];
    (* scale *)
    REWRITE_TAC[TR_BASIC_FORALL_IN_IXPROD; TR_BASIC_IXPAIR] THEN
    MAP_EVERY X_GEN_TAC [`b:idx`; `i:idx`] THEN STRIP_TAC THEN
    REMOVE_THEN "scale" (MP_TAC o SPEC `b:idx`) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN SUBST1_TAC THEN
    FIRST_ASSUM(fun th ->
      REWRITE_TAC[MATCH_MP BEAL_CAL_TREE_RUN_WIDTH_ADD th]) THEN
    REWRITE_TAC[beal_cal_tree_shift] THEN REAL_ARITH_TAC;
    (* tags *)
    EXISTS_TAC `ixcase (tag:idx->num) (\j:idx. l)` THEN CONJ_TAC THENL
     [REWRITE_TAC[BEAL_CONE_ENVIRONMENT_FORALL_IN_IXSUM; TR_BASIC_IXCASE;
                  BEAL_CAL_TREE_FRAME_TENSOR_CLAUSES;
                  BEAL_CAL_TREE_FRAME_TENSOR_REB_CLAUSES;
                  BEAL_CAL_TREE_FRAME_PASSIVE_CLAUSES;
                  BEAL_CAL_TREE_MOVE_FRAME_CLAUSES;
                  BEAL_PACKET_SLOT_CLAUSES] THEN
      ASM_SMT_TAC[];
      REWRITE_TAC[TR_BASIC_IN_IXSUM] THEN REPEAT GEN_TAC THEN
      DISCH_THEN(CONJUNCTS_THEN2
       (DISJ_CASES_THEN (X_CHOOSE_THEN `p:idx` STRIP_ASSUME_TAC))
       (CONJUNCTS_THEN2
         (DISJ_CASES_THEN (X_CHOOSE_THEN `p':idx` STRIP_ASSUME_TAC))
         MP_TAC)) THEN
      ASM_REWRITE_TAC[TR_BASIC_IXCASE; BEAL_CAL_TREE_FRAME_TENSOR_CLAUSES;
                      BEAL_CAL_TREE_FRAME_TENSOR_REB_CLAUSES;
                      BEAL_CAL_TREE_FRAME_PASSIVE_CLAUSES;
                      BEAL_CAL_TREE_MOVE_FRAME_CLAUSES;
                      BEAL_PACKET_SLOT_CLAUSES; TR_BASIC_IXSUM_INJ] THENL
       [STRIP_TAC THEN USE_THEN "tagi" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
        ASM_SMT_TAC[];
        ASM_SMT_TAC[];
        ASM_SMT_TAC[BEAL_CAL_TREE_GAL_DECODE]]];
    (* len *)
    ASM_SMT_TAC[TR_BASIC_IXPROD_FST_SND; BEAL_CAL_TREE_RUN_DEVIATION];
    (* h *)
    ASM_SMT_TAC[TR_BASIC_IXPROD_FST_SND; BEAL_CAL_TREE_RUN_DEVIATION];
    (* rebate *)
    REWRITE_TAC[TR_BASIC_IN_IXSUM] THEN
    MAP_EVERY X_GEN_TAC [`j:idx`; `b:idx`] THEN
    DISCH_THEN(CONJUNCTS_THEN2
     (DISJ_CASES_THEN (X_CHOOSE_THEN `p:idx` STRIP_ASSUME_TAC)) ASSUME_TAC) THEN
    FIRST_X_ASSUM(STRIP_ASSUME_TAC o MATCH_MP TR_BASIC_IXPROD_FST_SND) THEN
    ASM_REWRITE_TAC[BEAL_CAL_TREE_FRAME_TENSOR_CLAUSES;
                    BEAL_CAL_TREE_FRAME_TENSOR_REB_CLAUSES;
                    BEAL_CAL_TREE_FRAME_PASSIVE_CLAUSES;
                    BEAL_CAL_TREE_MOVE_FRAME_CLAUSES] THEN
    ASM_SMT_TAC[];
    (* moment *)
    MP_TAC(ISPECL
     [`g:beal_rate`; `A:idx->bool`;
      `beal_cal_letter (beal_spectral_input_m s)`;
      inst [`:complex`,`:K`]
       `beal_cal_tree_frame_h (beal_cal_tree_node_f (x:beal_cal_tree_node))`;
      `beal_cal_act_h (beal_cal_tree_move_act a)`]
     BEAL_CAL_TREE_MGF_PRODUCT) THEN
    ASM_REWRITE_TAC[BEAL_CAL_LETTER_FINITE;
                    BEAL_CAL_TREE_VALIDITY_LETTER_NONEMPTY] THEN
    DISCH_THEN SUBST1_TAC THEN
    REWRITE_TAC[GSYM REAL_OF_NUM_ADD; REAL_ADD_RDISTRIB; REAL_MUL_LID;
                REAL_EXP_ADD] THEN
    ASM_SMT_TAC[REAL_LE_MUL2; BEAL_CAL_TREE_VALIDITY_MGF_NONNEG;
      BEAL_CAL_TREE_MGF_SMALL; BEAL_CAL_LETTER_FINITE;
      BEAL_CAL_TREE_VALIDITY_LETTER_NONEMPTY]]);;

type_invention_error := false;;
