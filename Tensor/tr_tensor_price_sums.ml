(* ========================================================================= *)
(* Adding price bounds. A block power of a sum expands into words; words of  *)
(* the same type (letter counts) are permutations of each other, hence       *)
(* mutual restrictions, so TR_TENSOR_TP_SUM_RES prices a type class at       *)
(* width times the log of its size; there are only polynomially many types,  *)
(* so TR_TENSOR_TP_OF_BLOCKS combines them without further loss.             *)
(* Consequences: sums with Kraft lengths (TR_TENSOR_TP_SUM_LENGTH) and       *)
(* uniform sums (TR_TENSOR_TP_SUM).                                          *)
(*                                                                           *)
(*   tr_tensor_word_type n f i    the number of the j < n with f j = i       *)
(*                                                                           *)
(* Encoding (conventions of Tensor/tr_tensor_price.ml and                    *)
(* Tensor/tr_tensor_price_power.ml): the distance d : S # S -> real comes    *)
(* first; tensors are idx -> complex, equal on their formats.                *)
(* - Words of length n are functions f:num->B (values for j < n matter);     *)
(*   the type of f is the function tr_tensor_word_type n f : B -> num (a     *)
(*   value at most n); equality of types is equality of these functions. A   *)
(*   permutation of the positions is a bijection of the numbers below n.     *)
(* - The sets of letters are finite sets J:B->bool of any type B. In         *)
(*   TR_TENSOR_EVENTUALLY_BITS_TYPES the types are counted in the set of     *)
(*   the functions a:B->num with a i <= n on J and a i = 0 off J (it         *)
(*   contains the types of the words with letters in J). In                  *)
(*   TR_TENSOR_BITS_WORD_TYPE_FIBER the words of the type of f are the       *)
(*   g IN cartesian_product {j | j < n} (\j. J) of the same type as f.       *)
(* - The product of the TT (f j) on the power tr_tensor_layout_pow L n is    *)
(*   tr_tensor_tpi over the numbers below n; for all sufficiently large n    *)
(*   is ?N. !n. N <= n ==> ... .                                             *)
(* Arithmetic priority: real.                                                *)
(* ========================================================================= *)
(* Pruned for this repository: 10 of the 15 theorems of this file are kept.  *)

type_invention_error := false;;
needs "Tensor/tr_tensor_price_power.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* Types of words.                                                           *)
(* ------------------------------------------------------------------------- *)

let tr_tensor_word_type = new_definition
 `tr_tensor_word_type n (f:num->B) (i:B) = CARD {j | j < n /\ f j = i}`;;

let TR_TENSOR_WORD_TYPE_LE = prove
 (`!n (f:num->B) i. tr_tensor_word_type n f i <= n`,
  ASM_SMT_TAC[tr_tensor_word_type; CARD_NUMSEG_LT; CARD_SUBSET;
    FINITE_NUMSEG_LT]);;

let TR_TENSOR_PERM_OF_WORD_TYPE_EQ = prove
 (`!n (f:num->B) g.
        tr_tensor_word_type n f = tr_tensor_word_type n g
        ==> ?e. BIJ e {j:num | j < n} {j | j < n} /\
                !j. j < n ==> g (e j) = f j`,
  REPEAT GEN_TAC THEN REWRITE_TAC[FUN_EQ_THM; tr_tensor_word_type] THEN
  DISCH_TAC THEN
  SUBGOAL_THEN
   `!i:B. ?b. (!x. x IN {j:num | j < n /\ (f:num->B) j = i}
                   ==> b x IN {j:num | j < n /\ (g:num->B) j = i}) /\
              (!y. y IN {j:num | j < n /\ g j = i}
                   ==> ?x. x IN {j:num | j < n /\ f j = i} /\ b x = y) /\
              (!x y. x IN {j:num | j < n /\ f j = i} /\
                     y IN {j:num | j < n /\ f j = i} /\ b x = b y ==> x = y)`
  MP_TAC THENL
   [GEN_TAC THEN MATCH_MP_TAC CARD_EQ_BIJECTION THEN
    ASM_REWRITE_TAC[] THEN CONJ_TAC THEN MATCH_MP_TAC FINITE_SUBSET THEN
    ASM_SMT_TAC[FINITE_NUMSEG_LT];
    REWRITE_TAC[SKOLEM_THM; IN_ELIM_THM; FORALL_AND_THM] THEN
    DISCH_THEN(X_CHOOSE_THEN `b:B->num->num` STRIP_ASSUME_TAC) THEN
    EXISTS_TAC `\j. (b:B->num->num) (f j) j` THEN
    ASM_SMT_TAC[BIJ; INJ; SURJ]]);;

let TR_TENSOR_EVENTUALLY_POLY_LE = prove
 (`!k e. &0 < e
         ==> ?N. !n. N <= n ==> &(n + 1) pow k <= &2 rpow (e * &n)`,
  REPEAT STRIP_TAC THEN ASM_CASES_TAC `k = 0` THENL
   [EXISTS_TAC `0` THEN ASM_SMT_TAC[real_pow; RPOW_LE_1; REAL_LE_MUL];
    ALL_TAC] THEN
  ABBREV_TAC `c = e * log(&2)` THEN
  MP_TAC REALLIM_LOG_OVER_N THEN REWRITE_TAC[REALLIM_SEQUENTIALLY] THEN
  DISCH_THEN(MP_TAC o SPEC `c / (&2 * &k)`) THEN ANTS_TAC THENL
   [ASM_SMT_TAC[REAL_LT_DIV; REAL_LT_MUL; LOG_POS_LT];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_TAC `N:num`) THEN EXISTS_TAC `N + 1` THEN
  X_GEN_TAC `n:num` THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `n + 1`) THEN
  ANTS_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  REWRITE_TAC[REAL_SUB_RZERO] THEN DISCH_TAC THEN
  SUBGOAL_THEN `&0 < &(n + 1)` ASSUME_TAC THENL
   [REWRITE_TAC[REAL_OF_NUM_LT] THEN ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `&(n + 1) pow k = exp(&k * log(&(n + 1)))` SUBST1_TAC THENL
   [ASM_SIMP_TAC[GSYM RPOW_POW; rpow]; ALL_TAC] THEN
  SUBGOAL_THEN `&2 rpow (e * &n) = exp(c * &n)` SUBST1_TAC THENL
   [ASM_SMT_TAC[rpow];
    ALL_TAC] THEN
  REWRITE_TAC[REAL_EXP_MONO_LE] THEN
  SUBGOAL_THEN `log(&(n + 1)) <= c / (&2 * &k) * &(n + 1)` ASSUME_TAC THENL
   [ASM_SIMP_TAC[GSYM REAL_LE_LDIV_EQ] THEN
    ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  TRANS_TAC REAL_LE_TRANS `c * &(n + 1) / &2` THEN
  CONJ_TAC THENL
   [TRANS_TAC REAL_LE_TRANS `&k * (c / (&2 * &k) * &(n + 1))` THEN CONJ_TAC THENL
     [MATCH_MP_TAC REAL_LE_LMUL THEN ASM_SIMP_TAC[REAL_POS];
      MATCH_MP_TAC REAL_EQ_IMP_LE THEN UNDISCH_TAC `~(k = 0)` THEN
      REWRITE_TAC[GSYM REAL_OF_NUM_EQ] THEN CONV_TAC REAL_FIELD];
    ASM_SMT_TAC[REAL_LE_LMUL; REAL_LT_MUL; LOG_POS_LT]]);;

let TR_TENSOR_PRICE_SUMS_TYPES_LEMMA = prove
 (`!(J:B->bool) n.
        FINITE J
        ==> {a:B->num | !i. if i IN J then a i <= n else a i = 0} HAS_SIZE
            (n + 1) EXP CARD J /\
            ~({a:B->num | !i. if i IN J then a i <= n else a i = 0} = {})`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN CONJ_TAC THENL
   [SUBGOAL_THEN
     `{a:B->num | !i. if i IN J then a i <= n else a i = 0} =
      {a | (!i. i IN J ==> a i IN {k | k <= n}) /\
           (!i. ~(i IN J) ==> a i = 0)}`
    SUBST1_TAC THENL
     [ASM_SMT_TAC[];
      ASM_SIMP_TAC[HAS_SIZE_FUNSPACE; HAS_SIZE_NUMSEG_LE; HAS_SIZE]];
    REWRITE_TAC[GSYM MEMBER_NOT_EMPTY; IN_ELIM_THM] THEN
    EXISTS_TAC `\i:B. 0` THEN REWRITE_TAC[LE_0; COND_ID]]);;

let TR_TENSOR_EVENTUALLY_BITS_TYPES = prove
 (`!(J:B->bool) e.
        FINITE J /\ &0 < e
        ==> ?N. !n. N <= n
                    ==> tr_tensor_bits
                          {a:B->num | !i. if i IN J then a i <= n else a i = 0}
                        <= e * &n`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`CARD(J:B->bool)`; `e:real`] TR_TENSOR_EVENTUALLY_POLY_LE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_TAC `N:num`) THEN
  EXISTS_TAC `N:num` THEN ASM_SMT_TAC[TR_TENSOR_PRICE_SUMS_TYPES_LEMMA; HAS_SIZE;
    TR_TENSOR_BITS_LE_IFF; REAL_OF_NUM_POW]);;

let TR_TENSOR_BITS_WORD_TYPE_FIBER = prove
 (`!n (J:B->bool) f l.
        FINITE J /\ (!j. j < n ==> f j IN J) /\
        sum J (\i. &2 rpow (--(l i))) <= &1
        ==> tr_tensor_bits
              {g | g IN cartesian_product {j:num | j < n} (\j. J) /\
                   tr_tensor_word_type n g = tr_tensor_word_type n f}
            <= sum {j | j < n} (\j. l (f j))`,
  REPEAT STRIP_TAC THEN
  ABBREV_TAC `W = cartesian_product {j:num | j < n} (\j. J:B->bool)` THEN
  ABBREV_TAC `Fb = {g | g IN W /\
                        tr_tensor_word_type n g =
                        tr_tensor_word_type n (f:num->B)}` THEN
  SUBGOAL_THEN `FINITE(W:(num->B)->bool)` ASSUME_TAC THENL
   [ASM_SMT_TAC[FINITE_CARTESIAN_PRODUCT_FINITE; FINITE_NUMSEG_LT];
    ALL_TAC] THEN
  SUBGOAL_THEN `(Fb:(num->B)->bool) SUBSET W` ASSUME_TAC THENL
   [EXPAND_TAC "Fb" THEN SET_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `FINITE(Fb:(num->B)->bool)` ASSUME_TAC THENL
   [ASM_SMT_TAC[FINITE_SUBSET]; ALL_TAC] THEN
  SUBGOAL_THEN `~(Fb:(num->B)->bool = {})` ASSUME_TAC THENL
   [REWRITE_TAC[GSYM MEMBER_NOT_EMPTY] THEN
    EXISTS_TAC `RESTRICTION {j:num | j < n} (f:num->B)` THEN
    EXPAND_TAC "Fb" THEN EXPAND_TAC "W" THEN
    ASM_REWRITE_TAC[IN_ELIM_THM; RESTRICTION_IN_CARTESIAN_PRODUCT; FUN_EQ_THM;
      tr_tensor_word_type; RESTRICTION] THEN
    X_GEN_TAC `i:B` THEN AP_TERM_TAC THEN ASM_SMT_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `sum W (\g. &2 rpow (--(sum {j:num | j < n} (\j. (l:B->real) (g j)))))
    <= &1`
  ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_LE_TRANS THEN
    EXISTS_TAC `sum (J:B->bool) (\i. &2 rpow (--((l:B->real) i))) pow n` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC REAL_EQ_IMP_LE THEN TRANS_TAC EQ_TRANS `sum W (\g. product
        {j:num | j < n} (\j. &2 rpow (--((l:B->real) ((g:num->B) j)))))` THEN
      CONJ_TAC THENL
       [MATCH_MP_TAC SUM_EQ THEN ASM_SMT_TAC[SUM_NEG;
         TR_TENSOR_PRICE_SUMS_RPOW_SUM_LEMMA; FINITE_NUMSEG_LT];
        MP_TAC(ISPECL [`real_ring`; `{j:num | j < n}`; `\j:num. (J:B->bool)`;
                       `\(j:num) (i:B). &2 rpow (--((l:B->real) i))`]
          RING_SUM_PRODUCT_CARTESIAN_PRODUCT) THEN
        ASM_REWRITE_TAC[FINITE_NUMSEG_LT; REAL_RING_CLAUSES; IN_UNIV;
                        REAL_RING_SUM; REAL_RING_PRODUCT] THEN
        DISCH_THEN SUBST1_TAC THEN
        SIMP_TAC[PRODUCT_CONST; FINITE_NUMSEG_LT; CARD_NUMSEG_LT]];
      ASM_SMT_TAC[REAL_POW_1_LE; SUM_POS_LE; RPOW_POS_LE]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!g. g IN Fb
        ==> sum {j:num | j < n} (\j. (l:B->real) (g j)) =
            sum {j | j < n} (\j. l ((f:num->B) j))`
  ASSUME_TAC THENL
   [X_GEN_TAC `g:num->B` THEN EXPAND_TAC "Fb" THEN REWRITE_TAC[IN_ELIM_THM] THEN
    DISCH_THEN(MP_TAC o MATCH_MP TR_TENSOR_PERM_OF_WORD_TYPE_EQ o CONJUNCT2) THEN
    DISCH_THEN(X_CHOOSE_THEN `e:num->num` STRIP_ASSUME_TAC) THEN
    TRANS_TAC EQ_TRANS `sum {j:num | j < n} ((\j. (l:B->real) ((f:num->B) j)) o
      (e:num->num))` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC SUM_EQ THEN ASM_SIMP_TAC[IN_ELIM_THM; o_THM];
      CONV_TAC SYM_CONV THEN MATCH_MP_TAC SUM_BIJECTION THEN
      UNDISCH_TAC `BIJ (e:num->num) {j | j < n} {j | j < n}` THEN
      REWRITE_TAC[BIJ; INJ; SURJ; IN_ELIM_THM; EXISTS_UNIQUE_THM] THEN
      MESON_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `&(CARD(Fb:(num->B)->bool)) *
    &2 rpow (--(sum {j:num | j < n} (\j. (l:B->real) ((f:num->B) j)))) <= &1`
  MP_TAC THENL
   [TRANS_TAC REAL_LE_TRANS `sum (W:(num->B)->bool) (\g. &2 rpow (--(sum {j:num | j
      < n} (\j. (l:B->real) (g j)))))` THEN
    ASM_REWRITE_TAC[] THEN
    TRANS_TAC REAL_LE_TRANS `sum (Fb:(num->B)->bool) (\g. &2 rpow (--(sum {j:num |
      j < n} (\j. (l:B->real) (g j)))))` THEN
    ASM_SIMP_TAC[REAL_EQ_IMP_LE; SUM_CONST; SUM_SUBSET_SIMPLE; RPOW_POS_LE;
      REAL_POS];
    ALL_TAC] THEN
  ASM_SMT_TAC[TR_TENSOR_BITS_LE_IFF; RPOW_NEG; real_div; REAL_LE_LDIV_EQ;
    RPOW_POS_LT]);;

let TR_TENSOR_RES_OF_WORD_TYPE_EQ = prove
 (`!n (f:num->B) g (L:(S)layout) TT.
        tr_tensor_word_type n f = tr_tensor_word_type n g
        ==> tr_tensor_layout_res complex_ring (tr_tensor_layout_pow L n)
              (tr_tensor_tpi complex_ring {j | j < n} (\j. TT (f j)))
              (tr_tensor_layout_pow L n)
              (tr_tensor_tpi complex_ring {j | j < n} (\j. TT (g j)))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(MP_TAC o MATCH_MP TR_TENSOR_PERM_OF_WORD_TYPE_EQ) THEN
  DISCH_THEN(X_CHOOSE_THEN `e:num->num` STRIP_ASSUME_TAC) THEN
  MATCH_MP_TAC TR_TENSOR_LAYOUT_RES_CONGR THEN
  EXISTS_TAC
   `\y. tr_tensor_tpi complex_ring {j:num | j < n}
          (\j. (TT:B->idx->complex) ((f:num->B) j))
          ((\x. ixfun {i:num | i < n}
                  (\i. ixapp {i:num | i < n} x ((e:num->num) i))) y)` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC TR_TENSOR_LAYOUT_RES_PULL THEN
    ASM_SMT_TAC[COMPLEX_RING_CLAUSES; TR_TENSOR_PRICE_POWER_LOCAL_REINDEX;
      BIJ; INJ];
    ALL_TAC] THEN
  X_GEN_TAC `y:idx` THEN DISCH_TAC THEN
  SIMP_TAC[TR_TENSOR_TENSORS_COMPLEX; FINITE_NUMSEG_LT] THEN
  TRANS_TAC EQ_TRANS `cproduct {j:num | j < n} (\j. (TT:B->idx->complex)
    ((f:num->B) j) (ixapp {j | j < n} y ((e:num->num) j)))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC CPRODUCT_EQ THEN
    SIMP_TAC[IN_ELIM_THM; TR_TENSOR_PRICE_POWER_IXAPP_IXFUN];
    ALL_TAC] THEN
  SUBGOAL_THEN `IMAGE (e:num->num) {j | j < n} = {j | j < n}` MP_TAC THENL
   [UNDISCH_TAC `BIJ (e:num->num) {j | j < n} {j | j < n}` THEN
    REWRITE_TAC[BIJ; INJ; SURJ] THEN SET_TAC[];
    DISCH_THEN(fun th -> GEN_REWRITE_TAC (RAND_CONV o LAND_CONV) [GSYM th])] THEN
  ASM_SMT_TAC[CPRODUCT_IMAGE; BIJ; INJ; CPRODUCT_EQ; o_THM]);;

(* ------------------------------------------------------------------------- *)
(* Price bounds for sums.                                                    *)
(* ------------------------------------------------------------------------- *)

let TR_TENSOR_TP_SUM_LENGTH = prove
 (`!d (L:(S)layout) (J:B->bool) TT w p l.
        FINITE J /\ tr_tensor_width d (tr_tensor_layout_supp L) w /\
        sum J (\i. &2 rpow (--(l i))) <= &1 /\
        (!i. i IN J ==> tr_tensor_tp d L (TT i) (p - w * l i))
        ==> tr_tensor_tp d L (\x. vsum J (\i. TT i x)) p`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP TR_TENSOR_WIDTH_NONNEG) THEN
  MATCH_MP_TAC(INST_TYPE [`:B->num`,`:B`] TR_TENSOR_TP_OF_BLOCKS) THEN
  X_GEN_TAC `e:real` THEN DISCH_TAC THEN
  MP_TAC(SPEC_ALL TR_TENSOR_EVENTUALLY_BITS_TYPES) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_THEN `N:num` (LABEL_TAC "N")) THEN
  ABBREV_TAC `n = N + 1` THEN
  SUBGOAL_THEN `N:num <= n /\ 0 < n` STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "n" THEN ARITH_TAC; ALL_TAC] THEN
  ABBREV_TAC `W = cartesian_product {j:num | j < n} (\j. J:B->bool)` THEN
  SUBGOAL_THEN `FINITE(W:(num->B)->bool)` ASSUME_TAC THENL
   [ASM_SMT_TAC[FINITE_CARTESIAN_PRODUCT_FINITE; FINITE_NUMSEG_LT];
    ALL_TAC] THEN
  MAP_EVERY EXISTS_TAC
   [`n:num`;
    `{a:B->num | !i. if i IN J then a i <= n else a i = 0}`;
    `\a:B->num. \y. vsum {g | g IN W /\ tr_tensor_word_type n g = a}
                       (\g. tr_tensor_tpi complex_ring {j:num | j < n}
                              (\j. (TT:B->idx->complex) (g j)) y)`] THEN
  REPEAT CONJ_TAC THENL
   [ASM_REWRITE_TAC[];
    MP_TAC(SPEC_ALL TR_TENSOR_PRICE_SUMS_TYPES_LEMMA) THEN
    ASM_SIMP_TAC[HAS_SIZE];
    USE_THEN "N" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    X_GEN_TAC `a:B->num` THEN DISCH_TAC THEN REWRITE_TAC[] THEN
    ASM_CASES_TAC `{g | g IN W /\ tr_tensor_word_type n g = (a:B->num)} = {}`
    THENL
     [ASM_REWRITE_TAC[VSUM_CLAUSES; COMPLEX_VEC_0; TR_TENSOR_TP_ZERO];
      ALL_TAC] THEN
    FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [GSYM MEMBER_NOT_EMPTY]) THEN
    REWRITE_TAC[IN_ELIM_THM] THEN
    DISCH_THEN(X_CHOOSE_THEN `f:num->B` STRIP_ASSUME_TAC) THEN
    SUBGOAL_THEN `!j. j < n ==> (f:num->B) j IN J` ASSUME_TAC THENL
     [UNDISCH_TAC `(f:num->B) IN W` THEN EXPAND_TAC "W" THEN
      REWRITE_TAC[cartesian_product; IN_ELIM_THM] THEN MESON_TAC[];
      ALL_TAC] THEN
    MATCH_MP_TAC TR_TENSOR_TP_MONO THEN
    EXISTS_TAC
     `sum {j:num | j < n} (\j. p - w * (l:B->real) ((f:num->B) j)) +
      w * tr_tensor_bits {g | g IN W /\ tr_tensor_word_type n g = (a:B->num)}` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC TR_TENSOR_TP_SUM_RES THEN
      MAP_EVERY EXISTS_TAC
       [`tr_tensor_layout_pow (L:(S)layout) n`;
        `tr_tensor_tpi complex_ring {j:num | j < n}
           (\j. (TT:B->idx->complex) ((f:num->B) j))`] THEN
      REPEAT CONJ_TAC THENL
       [REWRITE_TAC[tr_tensor_layout_pow] THEN MATCH_MP_TAC TR_TENSOR_TP_TPI THEN
        ASM_SIMP_TAC[FINITE_NUMSEG_LT; IN_ELIM_THM];
        ASM_SMT_TAC[FINITE_SUBSET];
        ASM_SIMP_TAC[TR_TENSOR_WIDTH_SUBSET; UNION_SUBSET;
          TR_TENSOR_LAYOUT_SUPP_POW];
        ASM_SIMP_TAC[IN_ELIM_THM; ETA_AX; TR_TENSOR_RES_OF_WORD_TYPE_EQ]];
      MP_TAC(SPEC_ALL TR_TENSOR_BITS_WORD_TYPE_FIBER) THEN
      ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
      MP_TAC(ISPECL
       [`w:real`;
        `tr_tensor_bits {g | g IN W /\ tr_tensor_word_type n g = (a:B->num)}`;
        `sum {j:num | j < n} (\j. (l:B->real) ((f:num->B) j))`]
       REAL_LE_LMUL) THEN
      ASM_REWRITE_TAC[] THEN
      SUBGOAL_THEN `&0 <= e * &n` MP_TAC THENL
       [MATCH_MP_TAC REAL_LE_MUL THEN ASM_SIMP_TAC[REAL_LT_IMP_LE; REAL_POS];
        ALL_TAC] THEN
      SIMP_TAC[SUM_SUB; FINITE_NUMSEG_LT; SUM_CONST; SUM_LMUL;
               CARD_NUMSEG_LT] THEN
      REAL_ARITH_TAC];
    X_GEN_TAC `x:idx` THEN DISCH_TAC THEN
    ASM_SIMP_TAC[TR_TENSOR_PRICE_POWER_TPOW_VSUM] THEN
    CONV_TAC SYM_CONV THEN MATCH_MP_TAC VSUM_GROUP THEN
    ASM_REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; IN_ELIM_THM] THEN
    X_GEN_TAC `g:num->B` THEN EXPAND_TAC "W" THEN
    REWRITE_TAC[cartesian_product; IN_ELIM_THM] THEN STRIP_TAC THEN
    X_GEN_TAC `i:B` THEN COND_CASES_TAC THENL
     [REWRITE_TAC[TR_TENSOR_WORD_TYPE_LE]; ALL_TAC] THEN
    REWRITE_TAC[tr_tensor_word_type] THEN
    SUBGOAL_THEN `{j:num | j < n /\ (g:num->B) j = i} = {}`
      (fun th -> REWRITE_TAC[th; CARD_CLAUSES]) THEN
    ASM_SMT_TAC[]]);;

let TR_TENSOR_TP_SUM = prove
 (`!d (L:(S)layout) (J:B->bool) TT w p.
        FINITE J /\ tr_tensor_width d (tr_tensor_layout_supp L) w /\
        (!i. i IN J ==> tr_tensor_tp d L (TT i) p)
        ==> tr_tensor_tp d L (\x. vsum J (\i. TT i x))
              (p + w * tr_tensor_bits J)`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC TR_TENSOR_TP_SUM_LENGTH THEN
  MAP_EVERY EXISTS_TAC [`w:real`; `\i:B. tr_tensor_bits(J:B->bool)`] THEN
  ASM_SIMP_TAC[REAL_ARITH `(p + w * b) - w * b = p`; SUM_CONST; RPOW_NEG] THEN
  ASM_SMT_TAC[real_div; REAL_LE_LDIV_EQ; RPOW_POS_LT;
    TR_TENSOR_CARD_LE_RPOW_BITS]);;
