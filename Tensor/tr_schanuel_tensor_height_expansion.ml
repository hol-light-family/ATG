(* ========================================================================= *)
(* Tile expansion. Local bounds of finite sums and of tensor products over a *)
(* finite index set (TR_SCHANUEL_TENSOR_HEIGHT_LOCAL_BOUND_SUM,              *)
(* _LOCAL_BOUND_PI), dyadic bounds of finite products (_DYADIC_BOUND_PROD),  *)
(* price bounds required on nonzero tensors only                             *)
(* (tr_schanuel_tensor_height_at_most) with their monotonicity, product and  *)
(* sum rules (TR_SCHANUEL_TENSOR_HEIGHT_AT_MOST_MONO, _AT_MOST_PROD,         *)
(* _AT_MOST_PI, _AT_MOST_SUM), and the criterion for a power bound from      *)
(* binary splittings at every column (one bit of summation per copy, paid by *)
(* the width on the pricing side and by one unit of mass):                   *)
(* TR_SCHANUEL_TENSOR_HEIGHT_POWER_BOUND_BINARY.                             *)
(*                                                                           *)
(*   tr_schanuel_tensor_height_at_most k p x b   p x <= b unless x is zero   *)
(*                                                                           *)
(* Encoding (Tensor/tr_schanuel_tensor_height_powers.ml,                     *)
(* Tensor/tr_schanuel_tensor_height_local.ml).                               *)
(* - number_field k supplies the characteristic zero. Vectors are functions  *)
(*   on FINITE index sets of any types; the sum of the vectors v y is the    *)
(*   pointwise ring sum, the tensor product over Ys is tr_tensor_tpi k Ys v  *)
(*   (the ring product over Ys).                                             *)
(* - The columns t are restricted to                                         *)
(*   t IN tr_schanuel_tensor_height_local_index k where the proof uses that  *)
(*   SOME g is an embedding.                                                 *)
(* - tr_schanuel_tensor_height_at_most compares x with                       *)
(*   tr_schanuel_tensor_price_obj_zero k;                                    *)
(*   TR_SCHANUEL_TENSOR_HEIGHT_AT_MOST_PROD and _AT_MOST_PI are over finite  *)
(*   sets of any type and over the numbers below n (the layout               *)
(*   tr_tensor_layout_pow L n and tr_tensor_tpi k {i | i < n} v).            *)
(* - TR_SCHANUEL_TENSOR_HEIGHT_AT_MOST_SUM (its proof cites the summation    *)
(*   law TR_SCHANUEL_TENSOR_PRICE_PRICE_SUMMATION of                         *)
(*   Tensor/tr_schanuel_tensor_price_labels.ml): the site map g on a finite  *)
(*   index set Ig with tr_tensor_layout_supp L SUBSET IMAGE g Ig; the        *)
(*   summand index set is a finite set Ys of any type (nonempty whenever the *)
(*   sum is nonzero).                                                        *)
(* - TR_SCHANUEL_TENSOR_HEIGHT_POWER_BOUND_BINARY: the two parts are w T and *)
(*   w F, and v is their ring sum on the format; the weighted prices are     *)
(*   indexed by a set Ds:D->bool of any type. Steps of its proof:            *)
(*   TR_SCHANUEL_TENSOR_HEIGHT_EXPANSION_TALLY_LEMMA and                     *)
(*   _EXPANSION_FIBER_BITS_LEMMA.                                            *)
(* Arithmetic priority: real.                                                *)
(* ========================================================================= *)
(* Pruned for this repository: 16 of the 17 theorems of this file are kept.  *)

type_invention_error := false;;
needs "Tensor/tr_schanuel_tensor_height_powers.ml";;
needs "Tensor/tr_tensor_price_sums.ml";;
needs "Tensor/tr_schanuel_tensor_price_labels.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* Local bounds of sums and products.                                        *)
(* ------------------------------------------------------------------------- *)

let TR_SCHANUEL_TENSOR_HEIGHT_EXPANSION_SUM_SQ_LEMMA = prove
 (`!(s:C->bool) c. FINITE s ==> sum s c pow 2 <= &(CARD s) * sum s (\i. c i pow 2)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `?c2:C->real. !i. (c:C->real) i pow 2 = c2 i` STRIP_ASSUME_TAC THENL
   [EXISTS_TAC `\i:C. (c:C->real) i pow 2` THEN REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `&0 <= sum s (\i:C. sum s (\j:C. ((c:C->real) i - c j) pow 2))`
  MP_TAC THENL
   [ASM_SIMP_TAC[REAL_LE_POW_2; SUM_POS_LE];
    ALL_TAC] THEN
  MATCH_MP_TAC(REAL_ARITH `x = &2 * (b - a) ==> &0 <= x ==> a <= b`) THEN
  ASM_SIMP_TAC[REAL_ARITH `(x - y) pow 2 = (x pow 2 + y pow 2) - &2 * x * y`; SUM_SUB; SUM_ADD;
    SUM_LMUL; SUM_RMUL; SUM_CONST; REAL_POW_2] THEN REAL_ARITH_TAC);;

let TR_SCHANUEL_TENSOR_HEIGHT_LOCAL_BOUND_SUM = prove
 (`!(k:A ring) (X:B->bool) (Ys:C->bool) t (v:C->B->A) a.
        number_field k /\ FINITE X /\ FINITE Ys /\
        t IN tr_schanuel_tensor_height_local_index k /\
        (!y x. y IN Ys /\ x IN X ==> v y x IN ring_carrier k) /\
        (!y. y IN Ys ==> tr_schanuel_tensor_height_local_bound k X t (v y) a)
        ==> tr_schanuel_tensor_height_local_bound k X t
              (\x. ring_sum k Ys (\y. v y x)) (a + tr_tensor_bits Ys)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP TR_SCHANUEL_TENSOR_HEIGHT_SPAN_NF_LEMMA) THEN
  MP_TAC(ISPEC `Ys:C->bool` TR_TENSOR_BITS_NONNEG) THEN DISCH_TAC THEN
  TR_SCHANUEL_TENSOR_HEIGHT_LOCAL_INDEX_TAC THENL
   [ASM_SMT_TAC[TR_SCHANUEL_TENSOR_HEIGHT_DYADIC_BOUND_MONO;
      TR_SCHANUEL_TENSOR_HEIGHT_DYADIC_BOUND_SUM];
    ALL_TAC] THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP TR_SCHANUEL_TENSOR_HEIGHT_EMBEDDING_HOM) THEN
  TRANS_TAC REAL_LE_TRANS `sum (X:B->bool) (\x. &(CARD (Ys:C->bool)) *
                sum Ys (\y. norm((g:A->complex)((v:C->B->A) y x)) pow 2))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC SUM_LE THEN ASM_REWRITE_TAC[] THEN X_GEN_TAC `x:B` THEN
    DISCH_TAC THEN
    MATCH_MP_TAC REAL_LE_TRANS THEN
    ASM_SMT_TAC[NORM_POS_LE; REAL_POW_LE2; TR_SCHANUEL_TENSOR_HEIGHT_SPAN_EMB_SUM_LEMMA;
      TR_SCHANUEL_TENSOR_HEIGHT_EXPANSION_SUM_SQ_LEMMA];
    ALL_TAC] THEN
  ASM_SIMP_TAC[SUM_LMUL] THEN
  W(MP_TAC o PART_MATCH (lhand o rand) SUM_SWAP o rand o lhand o snd) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  TRANS_TAC REAL_LE_TRANS `&(CARD (Ys:C->bool)) * sum Ys (\y:C. (&2 rpow a) pow 2)` THEN
  CONJ_TAC THENL
   [ASM_SIMP_TAC[REAL_POS; REAL_LE_LMUL; SUM_LE];
    ALL_TAC] THEN
  ASM_SIMP_TAC[SUM_CONST; TR_SCHANUEL_TENSOR_HEIGHT_TWO_ADD; REAL_POW_MUL] THEN
  ASM_SMT_TAC[REAL_MUL_ASSOC; REAL_LE_RMUL; REAL_POW_2; TR_TENSOR_CARD_LE_RPOW_BITS;
    REAL_POW_LE2; REAL_LE_POW_2]);;

let TR_SCHANUEL_TENSOR_HEIGHT_DYADIC_BOUND_PROD = prove
 (`!(k:A ring) (s:C->bool) a v.
        number_field k /\ FINITE s /\
        (!i. i IN s ==> tr_schanuel_tensor_height_dyadic_bound k (a i) (v i))
        ==> tr_schanuel_tensor_height_dyadic_bound k (sum s a)
              (ring_product k s v)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[IMP_CONJ] THEN DISCH_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP TR_SCHANUEL_TENSOR_HEIGHT_SPAN_NF_LEMMA) THEN
  SPEC_TAC(`s:C->bool`,`s:C->bool`) THEN MATCH_MP_TAC FINITE_INDUCT_STRONG THEN
  SIMP_TAC[SUM_CLAUSES; RING_PRODUCT_CLAUSES; FORALL_IN_INSERT; NOT_IN_EMPTY] THEN
  ASM_SMT_TAC[TR_SCHANUEL_TENSOR_HEIGHT_DYADIC_BOUND_OF_INT;
    TR_SCHANUEL_TENSOR_HEIGHT_INTEGRAL_CLAUSES; tr_schanuel_tensor_height_dyadic_bound;
    TR_SCHANUEL_TENSOR_HEIGHT_DYADIC_BOUND_MUL]);;

let TR_SCHANUEL_TENSOR_HEIGHT_LOCAL_BOUND_PI = prove
 (`!(k:A ring) (Ys:B->bool) (X:B->idx->bool) t (v:B->idx->A) a.
        number_field k /\ FINITE Ys /\ (!y. y IN Ys ==> FINITE (X y)) /\
        t IN tr_schanuel_tensor_height_local_index k /\
        (!y x. y IN Ys /\ x IN X y ==> v y x IN ring_carrier k) /\
        (!y. y IN Ys ==> tr_schanuel_tensor_height_local_bound k (X y) t (v y) (a y))
        ==> tr_schanuel_tensor_height_local_bound k (ixpi Ys X) t
              (tr_tensor_tpi k Ys v) (sum Ys a)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP TR_SCHANUEL_TENSOR_HEIGHT_SPAN_NF_LEMMA) THEN
  TR_SCHANUEL_TENSOR_HEIGHT_LOCAL_INDEX_TAC THENL
   [ASM_SIMP_TAC[TR_TENSOR_TPI_APPLY; TR_SCHANUEL_TENSOR_HEIGHT_DYADIC_BOUND_PROD;
                 TR_BASIC_IXAPP_IN_IXPI];
    ALL_TAC] THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP TR_SCHANUEL_TENSOR_HEIGHT_EMBEDDING_HOM) THEN
  ASM_SIMP_TAC[GSYM TR_SCHANUEL_TENSOR_HEIGHT_PRODUCT_TWO_RPOW; GSYM PRODUCT_POW] THEN
  TRANS_TAC REAL_LE_TRANS `product (Ys:B->bool) (\y. sum ((X:B->idx->bool) y) (\x.
    norm((g:A->complex)((v:B->idx->A) y x)) pow 2))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC REAL_EQ_IMP_LE THEN
    ASM_SIMP_TAC[TR_SCHANUEL_TENSOR_HEIGHT_PRODUCT_SUM_IXPI] THEN
    MATCH_MP_TAC SUM_EQ THEN X_GEN_TAC `x:idx` THEN DISCH_TAC THEN
    REWRITE_TAC[TR_TENSOR_TPI_APPLY] THEN
    MP_TAC(ISPECL [`\y:B. (v:B->idx->A) y (ixapp Ys x y)`; `Ys:B->bool`]
      (MATCH_MP RING_HOMOMORPHISM_PRODUCT
        (ASSUME `ring_homomorphism (k,complex_ring) (g:A->complex)`))) THEN
    ASM_SIMP_TAC[TR_BASIC_IXAPP_IN_IXPI] THEN DISCH_THEN SUBST1_TAC THEN
    ASM_SIMP_TAC[COMPLEX_RING_PRODUCT; NORM_CPRODUCT; GSYM PRODUCT_POW; o_THM];
    ASM_SIMP_TAC[REAL_LE_POW_2; PRODUCT_LE; SUM_POS_LE]]);;

(* ------------------------------------------------------------------------- *)
(* Price bounds on nonzero tensors.                                          *)
(* ------------------------------------------------------------------------- *)

let tr_schanuel_tensor_height_at_most = new_definition
 `tr_schanuel_tensor_height_at_most (k:A ring) (p:(S)layout#(idx->A)->real)
     (x:(S)layout#(idx->A)) (b:real) <=>
    ~(x = tr_schanuel_tensor_price_obj_zero k) ==> p x <= b`;;

let TR_SCHANUEL_TENSOR_HEIGHT_AT_MOST_MONO = prove
 (`!(k:A ring) (p:(S)layout#(idx->A)->real) x b b'.
        tr_schanuel_tensor_height_at_most k p x b /\ b <= b'
        ==> tr_schanuel_tensor_height_at_most k p x b'`,
  REWRITE_TAC[tr_schanuel_tensor_height_at_most] THEN MESON_TAC[REAL_LE_TRANS]);;

let TR_SCHANUEL_TENSOR_HEIGHT_EXPANSION_OBJ_PRODUCT_ZERO_LEMMA = prove
 (`!(k:A ring) (Ys:C->bool) (x:C->(S)layout#(idx->A)) i.
        FINITE Ys /\ i IN Ys /\
        (!j. j IN Ys ==> x j IN tr_schanuel_tensor_price_obj k) /\
        x i = tr_schanuel_tensor_price_obj_zero k
        ==> tr_schanuel_tensor_price_obj_product k Ys x =
            tr_schanuel_tensor_price_obj_zero k`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `Ys = (i:C) INSERT (Ys DELETE i)` SUBST1_TAC THENL
   [ASM SET_TAC[]; ALL_TAC] THEN
  ASM_SMT_TAC[TR_SCHANUEL_TENSOR_PRICE_OBJ_PRODUCT_INSERT; FINITE_DELETE;
    TR_SCHANUEL_TENSOR_PRICE_OBJ_MUL_LZERO; TR_SCHANUEL_TENSOR_PRICE_OBJ_PRODUCT_IN]);;

let TR_SCHANUEL_TENSOR_HEIGHT_AT_MOST_PROD = prove
 (`!(k:A ring) (p:(S)layout#(idx->A)->real) (Ys:C->bool) x b.
        field k /\ tr_schanuel_tensor_price_is_price k p /\ FINITE Ys /\
        (!i. i IN Ys
             ==> x i IN tr_schanuel_tensor_price_obj k /\
                 tr_schanuel_tensor_height_at_most k p (x i) (b i))
        ==> tr_schanuel_tensor_height_at_most k p
              (tr_schanuel_tensor_price_obj_product k Ys x) (sum Ys b)`,
  ASM_SMT_TAC[tr_schanuel_tensor_height_at_most; REAL_LE_TRANS;
    TR_SCHANUEL_TENSOR_PRICE_PRICE_PROD_LE; SUM_LE;
    TR_SCHANUEL_TENSOR_HEIGHT_EXPANSION_OBJ_PRODUCT_ZERO_LEMMA]);;

let TR_SCHANUEL_TENSOR_HEIGHT_AT_MOST_PI = prove
 (`!(k:A ring) (p:(S)layout#(idx->A)->real) (L:(S)layout) n v b.
        field k /\ tr_schanuel_tensor_price_is_price k p /\
        (!i x. i < n /\ x IN tr_tensor_layout_fmt L ==> v i x IN ring_carrier k) /\
        (!i. i < n
             ==> tr_schanuel_tensor_height_at_most k p
                   (tr_schanuel_tensor_price_raw_obj k (L,v i)) (b i))
        ==> tr_schanuel_tensor_height_at_most k p
              (tr_schanuel_tensor_price_raw_obj k
                 (tr_tensor_layout_pow L n,tr_tensor_tpi k {i | i < n} v))
              (sum {i | i < n} b)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `{i:num | i < n}`;
                 `\i:num. ((L:(S)layout),(v:num->idx->A) i)`]
    TR_SCHANUEL_TENSOR_PRICE_RAW_PI_OBJ) THEN
  ASM_SIMP_TAC[FINITE_NUMSEG_LT; IN_ELIM_THM; tr_schanuel_tensor_price_raw;
    tr_schanuel_tensor_price_raw_pi; ETA_AX; tr_tensor_layout_pow;
    TR_SCHANUEL_TENSOR_HEIGHT_AT_MOST_PROD; TR_SCHANUEL_TENSOR_PRICE_RAW_OBJ_IN]);;

let TR_SCHANUEL_TENSOR_HEIGHT_AT_MOST_SUM = prove
 (`!(k:A ring) (p:(S)layout#(idx->A)->real) (L:(S)layout) (Ig:B->bool) g
    (Ys:C->bool) v b.
        tr_schanuel_tensor_price_is_price k p /\
        FINITE Ig /\ tr_tensor_layout_supp L SUBSET IMAGE g Ig /\ FINITE Ys /\
        (!y x. y IN Ys /\ x IN tr_tensor_layout_fmt L ==> v y x IN ring_carrier k) /\
        (!y. y IN Ys
             ==> tr_schanuel_tensor_height_at_most k p
                   (tr_schanuel_tensor_price_raw_obj k (L,v y)) b)
        ==> tr_schanuel_tensor_height_at_most k p
              (tr_schanuel_tensor_price_raw_obj k
                 (L,(\x. ring_sum k Ys (\y. v y x))))
              (b + tr_schanuel_tensor_price_price_width k p Ig g * tr_tensor_bits Ys)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[tr_schanuel_tensor_height_at_most] THEN
  STRIP_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `?y. y IN Ys /\
        ~(tr_schanuel_tensor_price_raw_obj k ((L:(S)layout),(v:C->idx->A) y) =
          tr_schanuel_tensor_price_obj_zero k)`
  STRIP_ASSUME_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o check (is_neg o concl)) THEN
    REWRITE_TAC[TR_SCHANUEL_TENSOR_PRICE_RAW_OBJ_ZERO_IFF] THEN
    ONCE_REWRITE_TAC[GSYM CONTRAPOS_THM] THEN
    REWRITE_TAC[NOT_EXISTS_THM; TAUT `~(a /\ ~b) <=> a ==> b`] THEN
    DISCH_TAC THEN X_GEN_TAC `x:idx` THEN DISCH_TAC THEN
    TRANS_TAC EQ_TRANS `ring_sum k (Ys:C->bool) (\y. ring_0 (k:A ring))` THEN
    ASM_SMT_TAC[RING_SUM_EQ; RING_SUM_0];
    ALL_TAC] THEN
  FIRST_ASSUM(X_CHOOSE_TAC `e:idx->C` o MATCH_MP TR_TENSOR_ENUM_LEMMA) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [BIJ]) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[INJ; SURJ]) THEN
  MP_TAC(ISPECL [`k:A ring`; `p:(S)layout#(idx->A)->real`; `L:(S)layout`;
                 `ixnums (CARD (Ys:C->bool))`;
                 `\m x. (v:C->idx->A) ((e:idx->C) m) x`; `Ig:B->bool`; `g:B->S`]
    TR_SCHANUEL_TENSOR_PRICE_PRICE_SUMMATION) THEN
  ANTS_TAC THENL
   [ASM_SMT_TAC[TR_BASIC_FINITE_IXNUMS];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `m:idx` STRIP_ASSUME_TAC o BETA_RULE) THEN
  SUBGOAL_THEN
   `tr_schanuel_tensor_price_raw_obj k
      ((L:(S)layout),(\x. ring_sum k (Ys:C->bool) (\y. (v:C->idx->A) y x))) =
    tr_schanuel_tensor_price_raw_obj k
      (L,(\x. ring_sum k (ixnums (CARD Ys)) (\m. v ((e:idx->C) m) x)))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC TR_SCHANUEL_TENSOR_PRICE_BASIC_RAW_OBJ_CONGR THEN
    X_GEN_TAC `x:idx` THEN DISCH_TAC THEN REWRITE_TAC[] THEN
    SUBGOAL_THEN `Ys = IMAGE (e:idx->C) (ixnums (CARD (Ys:C->bool)))` MP_TAC THENL
     [ASM SET_TAC[]; ALL_TAC] THEN
    ASM_SMT_TAC[RING_SUM_IMAGE; o_DEF];
    ALL_TAC] THEN
  SUBGOAL_THEN `tr_tensor_bits (Ys:C->bool) = tr_tensor_bits (ixnums (CARD Ys))`
  SUBST1_TAC THENL
   [ASM_SMT_TAC[TR_TENSOR_BITS_CONGR];
    ALL_TAC] THEN
  ASM_SMT_TAC[ETA_AX; TR_SCHANUEL_TENSOR_PRICE_PRICE_ZERO;
    TR_SCHANUEL_TENSOR_PRICE_PRICE_NONNEG; TR_SCHANUEL_TENSOR_PRICE_RAW_OBJ_IN;
    tr_schanuel_tensor_price_raw]);;

(* ------------------------------------------------------------------------- *)
(* Power bounds from binary splittings.                                      *)
(* ------------------------------------------------------------------------- *)

let TR_SCHANUEL_TENSOR_HEIGHT_EXPANSION_BOOL_SUM_LEMMA = prove
 (`!(k:A ring) (f:bool->A).
        f T IN ring_carrier k /\ f F IN ring_carrier k
        ==> ring_sum k (:bool) f = ring_add k (f T) (f F)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `(:bool) = {T,F}` SUBST1_TAC THENL
   [REWRITE_TAC[EXTENSION; IN_UNIV; IN_INSERT; NOT_IN_EMPTY] THEN MESON_TAC[];
    ALL_TAC] THEN
  ASM_SMT_TAC[RING_SUM_CLAUSES; FINITE_INSERT; FINITE_EMPTY; RING_ADD_RZERO]);;

let TR_SCHANUEL_TENSOR_HEIGHT_EXPANSION_TALLY_LEMMA = prove
 (`!n (g:num->bool) (j:bool->int).
        sum {i | i < n} (\i. real_of_int (j (g i))) =
        &(CARD {i | i < n /\ g i}) * real_of_int (j T) +
        &(n - CARD {i | i < n /\ g i}) * real_of_int (j F)`,
  REPEAT GEN_TAC THEN
  SUBGOAL_THEN
   `!i. real_of_int ((j:bool->int) ((g:num->bool) i)) =
        if g i then real_of_int (j T) else real_of_int (j F)`
  (fun th -> REWRITE_TAC[th]) THENL
   [GEN_TAC THEN COND_CASES_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SIMP_TAC[SUM_CASES; FINITE_NUMSEG_LT; SUM_CONST; FINITE_RESTRICT; IN_ELIM_THM] THEN
  SUBGOAL_THEN
   `CARD {i | i < n /\ ~(g:num->bool) i} = n - CARD {i | i < n /\ g i}`
  SUBST1_TAC THENL
   [MP_TAC(ISPECL [`{i | i < n /\ (g:num->bool) i}`;
                   `{i | i < n /\ ~(g:num->bool) i}`] CARD_UNION) THEN
    ANTS_TAC THENL
     [REPEAT CONJ_TAC THENL
       [MATCH_MP_TAC FINITE_SUBSET THEN
        ASM_SMT_TAC[FINITE_NUMSEG_LT];
        MATCH_MP_TAC FINITE_SUBSET THEN
        ASM_SMT_TAC[FINITE_NUMSEG_LT];
        SET_TAC[]];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `{i | i < n /\ (g:num->bool) i} UNION {i | i < n /\ ~g i} = {i | i < n}`
    SUBST1_TAC THENL [SET_TAC[]; ALL_TAC] THEN
    REWRITE_TAC[CARD_NUMSEG_LT] THEN ARITH_TAC;
    REWRITE_TAC[]]);;

let TR_SCHANUEL_TENSOR_HEIGHT_EXPANSION_WORDS_LEMMA = prove
 (`!n. FINITE (cartesian_product {i:num | i < n} (\i. (:bool))) /\
       CARD (cartesian_product {i:num | i < n} (\i. (:bool))) = 2 EXP n`,
  ASM_SMT_TAC[TR_BASIC_CARD_CARTESIAN_PRODUCT; FINITE_NUMSEG_LT; FINITE_BOOL; NPRODUCT_CONST;
    CARD_BOOL; CARD_NUMSEG_LT]);;

let TR_SCHANUEL_TENSOR_HEIGHT_EXPANSION_FIBER_BITS_LEMMA = prove
 (`!n (P:(num->bool)->bool).
        FINITE {gg | gg IN cartesian_product {i:num | i < n} (\i. (:bool)) /\ P gg} /\
        tr_tensor_bits
          {gg | gg IN cartesian_product {i:num | i < n} (\i. (:bool)) /\ P gg}
        <= &n`,
  REPEAT GEN_TAC THEN
  MP_TAC(SPEC `n:num` TR_SCHANUEL_TENSOR_HEIGHT_EXPANSION_WORDS_LEMMA) THEN
  STRIP_TAC THEN
  SUBGOAL_THEN
   `{gg | gg IN cartesian_product {i:num | i < n} (\i. (:bool)) /\ P gg} SUBSET
    cartesian_product {i:num | i < n} (\i. (:bool))`
  ASSUME_TAC THENL [SET_TAC[]; ALL_TAC] THEN
  ASM_SMT_TAC[FINITE_SUBSET; TR_TENSOR_BITS_SUBSINGLETON; TR_TENSOR_BITS_LE_IFF; RPOW_POW;
    REAL_OF_NUM_POW; CARD_SUBSET]);;

let TR_SCHANUEL_TENSOR_HEIGHT_EXPANSION_BINARY_SUM_LEMMA = prove
 (`!(k:A ring) (X:idx->bool) n (v:idx->A) (w:bool->idx->A) x.
        (!i x. x IN X ==> w i x IN ring_carrier k) /\
        (!x. x IN X ==> v x = ring_add k (w T x) (w F x)) /\
        x IN ixpow X n
        ==> tr_tensor_tpow k v n x =
            ring_sum k (ixnums (n + 1))
              (\p. ring_sum k
                     {gg | gg IN cartesian_product {i:num | i < n} (\i. (:bool)) /\
                           Ixn (CARD {i | i < n /\ gg i}) = p}
                     (\gg. tr_tensor_tpi k {i | i < n} (\i. w (gg i)) x))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPEC `n:num` TR_SCHANUEL_TENSOR_HEIGHT_EXPANSION_WORDS_LEMMA) THEN
  STRIP_TAC THEN
  REWRITE_TAC[TR_TENSOR_TPOW_APPLY; TR_TENSOR_TPI_APPLY] THEN
  TRANS_TAC EQ_TRANS
   `ring_product k {i:num | i < n}
      (\i. ring_sum k (:bool) (\y. (w:bool->idx->A) y (ixapp {i | i < n} x i)))` THEN
  CONJ_TAC THENL
   [ASM_SMT_TAC[TR_SCHANUEL_TENSOR_HEIGHT_EXPANSION_BOOL_SUM_LEMMA;
                RING_PRODUCT_EQ; TR_SCHANUEL_TENSOR_HEIGHT_IXPOW_APP];
    ALL_TAC] THEN
  ASM_SIMP_TAC[TR_TENSOR_LAYOUT_PRODUCT_SUM_LEMMA; FINITE_NUMSEG_LT; FINITE_BOOL; IN_ELIM_THM;
    TR_SCHANUEL_TENSOR_HEIGHT_IXPOW_APP] THEN
  W(MP_TAC o PART_MATCH (lhand o rand)
    (ISPECL [`k:A ring`; `\gg:num->bool. Ixn (CARD {i | i < n /\ gg i})`]
       RING_SUM_IMAGE_GEN) o
    lhand o snd) THEN
  ASM_SIMP_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  CONV_TAC SYM_CONV THEN MATCH_MP_TAC RING_SUM_SUPERSET THEN CONJ_TAC THENL
   [REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; TR_BASIC_IN_IXNUMS] THEN
    ASM_SMT_TAC[CARD_NUMSEG_LT; CARD_SUBSET; FINITE_NUMSEG_LT];
    X_GEN_TAC `p:idx` THEN REWRITE_TAC[IN_IMAGE] THEN STRIP_TAC THEN
    TRANS_TAC EQ_TRANS `ring_sum (k:A ring) {} (\gg:num->bool.
       ring_product k {i:num | i < n} (\i. (w:bool->idx->A) (gg i)
         (ixapp {i | i < n} x i)))` THEN
    CONJ_TAC THENL
     [AP_THM_TAC THEN AP_TERM_TAC THEN ASM SET_TAC[];
      REWRITE_TAC[RING_SUM_CLAUSES]]]);;

let TR_SCHANUEL_TENSOR_HEIGHT_POWER_BOUND_BINARY = prove
 (`!(k:A ring) (Ds:D->bool) (pr:D->(S)layout#(idx->A)->real) sl (L:(S)layout)
    v (Ig:B->bool) (g:B->S) u a b.
        number_field k /\ tr_schanuel_tensor_height_weighted_prices k Ds pr sl /\
        tr_schanuel_tensor_price_raw k (L,v) /\
        tr_schanuel_tensor_height_integral_entries k (tr_tensor_layout_fmt L) v /\
        FINITE Ig /\ tr_tensor_layout_supp L SUBSET IMAGE g Ig /\
        tr_schanuel_tensor_height_tax k u <= a /\
        (!t. t IN tr_schanuel_tensor_height_local_index k
             ==> ?(w:bool->idx->A) (j:bool->int).
                   (!i x. x IN tr_tensor_layout_fmt L ==> w i x IN ring_carrier k) /\
                   (!x. x IN tr_tensor_layout_fmt L
                        ==> v x = ring_add k (w T x) (w F x)) /\
                   !i. tr_schanuel_tensor_height_local_bound k
                         (tr_tensor_layout_fmt L) t (w i)
                         (u t - &1 + real_of_int (j i)) /\
                       !kk. kk IN Ds
                            ==> tr_schanuel_tensor_height_at_most k (pr kk)
                                  (tr_schanuel_tensor_price_raw_obj k (L,w i))
                                  (b kk -
                                   tr_schanuel_tensor_price_price_width k (pr kk) Ig g -
                                   sl kk * real_of_int (j i)))
        ==> tr_schanuel_tensor_height_power_bound k Ds pr sl
              (tr_schanuel_tensor_price_raw_obj k (L,v)) a b`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[tr_schanuel_tensor_height_power_bound] THEN DISCH_TAC THEN
  MAP_EVERY EXISTS_TAC [`L:(S)layout`; `v:idx->A`] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP TR_SCHANUEL_TENSOR_HEIGHT_SPAN_NF_LEMMA) THEN
  MP_TAC(SPEC_ALL TR_TENSOR_LAYOUT_FINITE) THEN DISCH_TAC THEN
  ASM_SIMP_TAC[TR_SCHANUEL_TENSOR_PRICE_OBJ_RES_REFL; TR_SCHANUEL_TENSOR_PRICE_RAW_OBJ_IN] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[tr_schanuel_tensor_price_raw; FST; SND]) THEN
  EXISTS_TAC `2` THEN X_GEN_TAC `n:num` THEN
  REWRITE_TAC[tr_schanuel_tensor_height_local_expansion] THEN CONJ_TAC THENL
   [ASM_SIMP_TAC[TR_TENSOR_LAYOUT_REL_POW; TR_SCHANUEL_TENSOR_HEIGHT_INTEGRAL_ENTRIES_POW];
    ALL_TAC] THEN
  EXISTS_TAC `\t:(A->complex)option. &n * (u:(A->complex)option->real) t` THEN
  CONJ_TAC THENL
   [ASM_SIMP_TAC[TR_SCHANUEL_TENSOR_HEIGHT_TAX_SCALE; REAL_POS; REAL_LE_LMUL];
    ALL_TAC] THEN
  X_GEN_TAC `t:(A->complex)option` THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o C MATCH_MP
    (ASSUME `(t:(A->complex)option) IN tr_schanuel_tensor_height_local_index k`)) THEN
  DISCH_THEN(X_CHOOSE_THEN `w:bool->idx->A` (X_CHOOSE_THEN `j:bool->int`
    STRIP_ASSUME_TAC)) THEN
  REWRITE_TAC[TR_TENSOR_LAYOUT_REL_POW] THEN
  MAP_EVERY EXISTS_TAC
   [`ixnums (n + 1)`;
    `\p x. ring_sum k {gg | gg IN cartesian_product {i:num | i < n} (\i. (:bool)) /\
                            Ixn (CARD {i | i < n /\ gg i}) = p}
             (\gg. tr_tensor_tpi k {i | i < n} (\i. (w:bool->idx->A) (gg i)) x)`;
    `\p. &(@c. p = Ixn c) * (j:bool->int) T + &(n - (@c. p = Ixn c)) * j F`] THEN
  REWRITE_TAC[TR_BASIC_FINITE_IXNUMS; TR_BASIC_CARD_IXNUMS] THEN REPEAT CONJ_TAC THENL
   [REWRITE_TAC[TR_SCHANUEL_TENSOR_HEIGHT_TWO_CHARGE; REAL_OF_NUM_POW; REAL_OF_NUM_LE; EXP_2;
      LE_SQUARE_REFL];
    REPEAT STRIP_TAC THEN REWRITE_TAC[RING_SUM];
    X_GEN_TAC `x:idx` THEN DISCH_TAC THEN
  MATCH_MP_TAC TR_SCHANUEL_TENSOR_HEIGHT_EXPANSION_BINARY_SUM_LEMMA THEN
  EXISTS_TAC `tr_tensor_layout_fmt (L:(S)layout)` THEN ASM_SIMP_TAC[];
    X_GEN_TAC `p:idx` THEN REWRITE_TAC[TR_BASIC_IN_IXNUMS] THEN
  DISCH_THEN(X_CHOOSE_THEN `c:num` (CONJUNCTS_THEN2 ASSUME_TAC SUBST_ALL_TAC)) THEN
  SUBGOAL_THEN `(@c'. Ixn c = Ixn c') = c` SUBST1_TAC THENL
   [MATCH_MP_TAC SELECT_UNIQUE THEN REWRITE_TAC[TR_BASIC_IDX_INJ] THEN MESON_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[TR_BASIC_IDX_INJ; int_add_th; int_mul_th; int_of_num_th] THEN
  MP_TAC(ISPECL [`n:num`; `\gg:num->bool. CARD {i | i < n /\ gg i} = c`]
    TR_SCHANUEL_TENSOR_HEIGHT_EXPANSION_FIBER_BITS_LEMMA) THEN
  REWRITE_TAC[] THEN STRIP_TAC THEN
    SUBGOAL_THEN
   `!gg. gg IN cartesian_product {i:num | i < n} (\i. (:bool)) /\
         CARD {i | i < n /\ gg i} = c
         ==> tr_schanuel_tensor_height_local_bound k
               (ixpow (tr_tensor_layout_fmt (L:(S)layout)) n) t
               (tr_tensor_tpi k {i | i < n} (\i. (w:bool->idx->A) (gg i)))
               (&n * ((u:(A->complex)option->real) t - &1) +
                (&c * real_of_int ((j:bool->int) T) + &(n - c) * real_of_int (j F)))`
  ASSUME_TAC THENL
   [X_GEN_TAC `gg:num->bool` THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `{i:num | i < n}`; `\i:num. tr_tensor_layout_fmt (L:(S)layout)`;
                   `t:(A->complex)option`; `\i:num. (w:bool->idx->A) (gg i)`;
                   `\i:num. (u:(A->complex)option->real) t - &1 +
                            real_of_int ((j:bool->int) (gg i))`]
      TR_SCHANUEL_TENSOR_HEIGHT_LOCAL_BOUND_PI) THEN
    ASM_SIMP_TAC[SUM_ADD; FINITE_NUMSEG_LT; SUM_CONST; CARD_NUMSEG_LT;
      TR_SCHANUEL_TENSOR_HEIGHT_EXPANSION_TALLY_LEMMA; ixpow];
    ALL_TAC] THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC TR_SCHANUEL_TENSOR_HEIGHT_LOCAL_BOUND_MONO THEN
  EXISTS_TAC
   `(&n * ((u:(A->complex)option->real) t - &1) +
     (&c * real_of_int ((j:bool->int) T) + &(n - c) * real_of_int (j F))) +
    tr_tensor_bits
      {gg | gg IN cartesian_product {i:num | i < n} (\i. (:bool)) /\
            CARD {i | i < n /\ gg i} = c}` THEN
  CONJ_TAC THENL
       [ASM_SIMP_TAC[TR_SCHANUEL_TENSOR_HEIGHT_LOCAL_BOUND_SUM; TR_BASIC_FINITE_IXPOW;
          TR_TENSOR_TPI_APPLY; RING_PRODUCT; IN_ELIM_THM; ETA_AX];
        ASM_SMT_TAC[]];
      DISCH_TAC THEN REWRITE_TAC[tr_schanuel_tensor_height_weighted_prices_within] THEN
  X_GEN_TAC `kk:D` THEN DISCH_TAC THEN
  SUBGOAL_THEN `tr_schanuel_tensor_price_is_price k
                  ((pr:D->(S)layout#(idx->A)->real) kk) /\ &0 <= (sl:D->real) kk`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[tr_schanuel_tensor_height_weighted_prices]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!gg. gg IN cartesian_product {i:num | i < n} (\i. (:bool)) /\
         CARD {i | i < n /\ gg i} = c
         ==> tr_schanuel_tensor_height_at_most k ((pr:D->(S)layout#(idx->A)->real) kk)
               (tr_schanuel_tensor_price_raw_obj k
                 (tr_tensor_layout_pow (L:(S)layout) n,
                  tr_tensor_tpi k {i | i < n} (\i. (w:bool->idx->A) (gg i))))
               (&n * ((b:D->real) kk -
                      tr_schanuel_tensor_price_price_width k (pr kk) (Ig:B->bool) (g:B->S)) -
                (sl:D->real) kk *
                (&c * real_of_int ((j:bool->int) T) + &(n - c) * real_of_int (j F)))`
  ASSUME_TAC THENL
   [X_GEN_TAC `gg:num->bool` THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `(pr:D->(S)layout#(idx->A)->real) kk`; `L:(S)layout`;
                   `n:num`; `\i:num. (w:bool->idx->A) ((gg:num->bool) i)`;
                   `\i:num. (b:D->real) kk -
                     tr_schanuel_tensor_price_price_width k
                       ((pr:D->(S)layout#(idx->A)->real) kk) (Ig:B->bool) (g:B->S) -
                     (sl:D->real) kk * real_of_int ((j:bool->int) ((gg:num->bool) i))`]
      TR_SCHANUEL_TENSOR_HEIGHT_AT_MOST_PI) THEN
    ASM_SIMP_TAC[] THEN
    SUBGOAL_THEN
     `sum {i:num | i < n}
        (\i. (b:D->real) kk -
             tr_schanuel_tensor_price_price_width k
               ((pr:D->(S)layout#(idx->A)->real) kk) (Ig:B->bool) (g:B->S) -
             (sl:D->real) kk * real_of_int ((j:bool->int) ((gg:num->bool) i))) =
      &n * (b kk - tr_schanuel_tensor_price_price_width k (pr kk) Ig g) -
      sl kk * (&c * real_of_int (j T) + &(n - c) * real_of_int (j F))`
    SUBST1_TAC THENL
     [SIMP_TAC[SUM_SUB; FINITE_NUMSEG_LT; SUM_CONST; CARD_NUMSEG_LT; SUM_LMUL] THEN
      ASM_SMT_TAC[TR_SCHANUEL_TENSOR_HEIGHT_EXPANSION_TALLY_LEMMA];
      ALL_TAC] THEN
    DISCH_THEN ACCEPT_TAC;
    ALL_TAC] THEN
      MP_TAC(ISPECL [`k:A ring`; `(pr:D->(S)layout#(idx->A)->real) kk`;
                 `tr_tensor_layout_pow (L:(S)layout) n`; `Ig:B->bool`; `g:B->S`;
                 `{gg | gg IN cartesian_product {i:num | i < n} (\i. (:bool)) /\
                        CARD {i | i < n /\ gg i} = c}`;
                 `\gg x. tr_tensor_tpi k {i:num | i < n}
                           (\i. (w:bool->idx->A) ((gg:num->bool) i)) x`;
                 `&n * ((b:D->real) kk -
                        tr_schanuel_tensor_price_price_width k
                          ((pr:D->(S)layout#(idx->A)->real) kk) (Ig:B->bool) (g:B->S)) -
                  (sl:D->real) kk *
                  (&c * real_of_int ((j:bool->int) T) + &(n - c) * real_of_int (j F))`]
    TR_SCHANUEL_TENSOR_HEIGHT_AT_MOST_SUM) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[TR_TENSOR_TPI_APPLY; RING_PRODUCT; ETA_AX; IN_ELIM_THM] THEN
    ASM_SMT_TAC[TR_TENSOR_LAYOUT_SUPP_POW];
    ALL_TAC] THEN
      ASM_REWRITE_TAC[tr_schanuel_tensor_height_at_most; int_add_th; int_mul_th; int_of_num_th;
        REAL_SUB_LDISTRIB] THEN
  MATCH_MP_TAC(REAL_ARITH
   `wb <= nw ==> pp <= (nb - nw) - sc + wb ==> pp + sc <= nb`) THEN
  GEN_REWRITE_TAC RAND_CONV [REAL_MUL_SYM] THEN
  ASM_SIMP_TAC[REAL_LE_LMUL; TR_SCHANUEL_TENSOR_PRICE_PRICE_WIDTH_NONNEG]]]);;
