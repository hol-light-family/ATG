(* ========================================================================= *)
(* Roots of price upper bounds. Short supplies of a block combine over       *)
(* repetitions of the block (TR_TENSOR_SHORT_SUPPLY_POW_ADD, _POW_MUL);      *)
(* tr_tensor_rate d L TT p r records supplies along affine lines with a      *)
(* fixed overhead; a price upper bound follows from arbitrarily good         *)
(* growing blocks (TR_TENSOR_TP_OF_BLOCKS).                                  *)
(*                                                                           *)
(* Encoding (conventions of Tensor/tr_tensor_price.ml): the distance d : S # *)
(* S -> real comes first; tensors are idx -> complex, equal on their         *)
(* formats; the families of n members of a format X are the format ixpow X   *)
(* n; index sets are finite sets J of any type B                             *)
(* (TR_TENSOR_SHORT_SUPPLY_SUM, TR_TENSOR_RATE_SUM,                          *)
(* TR_TENSOR_SHORT_SUPPLY_WORD, TR_TENSOR_TP_OF_BLOCKS: this theorem is      *)
(* polymorphic in B, so the existential in its hypothesis is over finite     *)
(* sets of the type B chosen by the user). Arithmetic priority: real.        *)
(* ========================================================================= *)

type_invention_error := false;;
needs "Tensor/tr_tensor_price_basic.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* Short supplies: congruence, finite products and sums, the format bound.   *)
(* ------------------------------------------------------------------------- *)

let TR_TENSOR_SHORT_SUPPLY_PROD = prove
 (`!d (L:(S)layout) (s:B->bool) TT p r.
        FINITE s /\
        (!i. i IN s ==> tr_tensor_short_supply d L (TT i) (p i) (r i))
        ==> tr_tensor_short_supply d L (\x. cproduct s (\i. TT i x))
              (sum s p) (sum s r)`,
  GEN_TAC THEN GEN_TAC THEN REWRITE_TAC[IMP_CONJ; RIGHT_FORALL_IMP_THM] THEN
  MATCH_MP_TAC FINITE_INDUCT_STRONG THEN ASM_SIMP_TAC[CPRODUCT_CLAUSES; SUM_CLAUSES;
    TR_TENSOR_SUPPLY_SHORT; TR_TENSOR_LAYOUT_PURE_SUPPLY; TR_TENSOR_LAYOUT_PURE_CONST;
    COMPLEX_RING_CLAUSES; IN_UNIV; FORALL_IN_INSERT; TR_TENSOR_SHORT_SUPPLY_MUL;
    ETA_AX]);;

let TR_TENSOR_SHORT_SUPPLY_SUM = prove
 (`!d (L:(S)layout) (J:B->bool) TT p r.
        FINITE J /\ (!i. i IN J ==> tr_tensor_short_supply d L (TT i) p r)
        ==> tr_tensor_short_supply d L (\x. vsum J (\i. TT i x)) p
              (tr_tensor_bits J + r)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o REWRITE_RULE[tr_tensor_short_supply;
    RIGHT_IMP_EXISTS_THM; SKOLEM_THM]) THEN
  DISCH_THEN(X_CHOOSE_THEN `K:B->idx->bool`
      (X_CHOOSE_THEN `U:B->idx->idx->complex` ASSUME_TAC)) THEN
  MATCH_MP_TAC(INST_TYPE [`:B#idx`,`:B`] TR_TENSOR_SHORT_SUPPLY_INTRO) THEN
  MAP_EVERY EXISTS_TAC
   [`{i,j | i IN J /\ j IN (K:B->idx->bool) i}`;
    `\q:B#idx. (U:B->idx->idx->complex) (FST q) (SND q)`] THEN
  ASM_SIMP_TAC[FINITE_PRODUCT_DEPENDENT] THEN REPEAT CONJ_TAC THENL
   [ASM_SIMP_TAC[CARD_PRODUCT_DEPENDENT_NSUM; REAL_OF_NUM_SUM] THEN
    TRANS_TAC REAL_LE_TRANS `sum (J:B->bool) (\i. &2 rpow r)` THEN CONJ_TAC THENL
     [ASM_SMT_TAC[SUM_LE]; ALL_TAC] THEN
    ASM_SIMP_TAC[SUM_CONST; RPOW_ADD; REAL_ARITH `&0 < &2`; REAL_LE_RMUL;
      TR_TENSOR_CARD_LE_RPOW_BITS; RPOW_POS_LE; REAL_POS];
    REWRITE_TAC[IN_ELIM_PAIR_THM; FORALL_PAIR_THM] THEN ASM_MESON_TAC[];
    X_GEN_TAC `x:idx` THEN DISCH_TAC THEN
    TRANS_TAC EQ_TRANS `vsum J (\i. vsum ((K:B->idx->bool) i) (\j.
      (U:B->idx->idx->complex) i j x))` THEN
    CONJ_TAC THENL
     [ASM_SMT_TAC[VSUM_EQ];
      ASM_SIMP_TAC[VSUM_VSUM_PRODUCT] THEN AP_TERM_TAC THEN
      REWRITE_TAC[FUN_EQ_THM; FORALL_PAIR_THM]]]);;

let TR_TENSOR_SHORT_SUPPLY_FORMAT = prove
 (`!d (L:(S)layout) TT.
        tr_tensor_short_supply d L TT (&0)
          (tr_tensor_bits (tr_tensor_layout_fmt L))`,
  REPEAT GEN_TAC THEN
  MATCH_MP_TAC(INST_TYPE [`:idx`,`:B`] TR_TENSOR_SHORT_SUPPLY_INTRO) THEN
  MAP_EVERY EXISTS_TAC
   [`tr_tensor_layout_fmt (L:(S)layout)`;
    `\i x. (TT:idx->complex) i * (if x = i then Cx(&1) else Cx(&0))`] THEN
  SIMP_TAC[TR_TENSOR_LAYOUT_FINITE; TR_TENSOR_CARD_LE_RPOW_BITS] THEN
  CONJ_TAC THENL
   [X_GEN_TAC `i:idx` THEN DISCH_TAC THEN
    MATCH_MP_TAC TR_TENSOR_LAYOUT_PURE_SUPPLY THEN
    MP_TAC(ISPECL [`complex_ring`; `L:(S)layout`; `\x:idx. (TT:idx->complex) i`;
      `\x:idx. if x = i then ring_1 complex_ring else ring_0 complex_ring`]
      TR_TENSOR_LAYOUT_PURE_MUL) THEN
    REWRITE_TAC[COMPLEX_RING_CLAUSES] THEN DISCH_THEN MATCH_MP_TAC THEN
    ASM_SMT_TAC[TR_TENSOR_LAYOUT_PURE_CONST; COMPLEX_RING_CLAUSES;
      TR_TENSOR_LAYOUT_PURE_EQ_CX; TR_TENSOR_LAYOUT_LOCAL_ID;
      TR_TENSOR_LAYOUT_LOCAL_CONST];
    X_GEN_TAC `x:idx` THEN DISCH_TAC THEN TRANS_TAC EQ_TRANS `vsum (tr_tensor_layout_fmt
      (L:(S)layout)) (\x'. if x' = x then (TT:idx->complex) x else Cx(&0))` THEN
    CONJ_TAC THENL
     [ASM_REWRITE_TAC[GSYM COMPLEX_VEC_0; VSUM_DELTA];
      ASM_SMT_TAC[VSUM_EQ; COMPLEX_MUL_RID; COMPLEX_MUL_RZERO]]]);;

let TR_TENSOR_PRICE_POWER_IXPOW_APP = prove
 (`!(X:idx->bool) n x i.
        x IN ixpow X n /\ i < n ==> ixapp {i | i < n} x i IN X`,
  MATCH_ACCEPT_TAC TR_BASIC_IXAPP_IN_IXPOW);;

let TR_TENSOR_PRICE_POWER_IXFUN_IN_IXPOW = prove
 (`!(X:idx->bool) n g.
        ixfun {i | i < n} g IN ixpow X n <=> !i. i < n ==> g i IN X`,
  MATCH_ACCEPT_TAC TR_BASIC_IXFUN_IN_IXPOW);;

let TR_TENSOR_PRICE_POWER_IXAPP_IXFUN = prove
 (`!n (g:num->idx) i. i < n ==> ixapp {i | i < n} (ixfun {i | i < n} g) i = g i`,
  MATCH_ACCEPT_TAC TR_BASIC_IXAPP_IXFUN_LT);;

let TR_TENSOR_PRICE_POWER_LOCAL_REINDEX = prove
 (`!(L:(S)layout) n k sg.
        (!i. i < k ==> sg i < n)
        ==> tr_tensor_layout_local (tr_tensor_layout_pow L n)
              (tr_tensor_layout_pow L k)
              (\x. ixfun {i | i < k} (\i. ixapp {i | i < n} x (sg i)))`,
  ASM_SIMP_TAC[tr_tensor_layout_local; TR_TENSOR_LAYOUT_REL_POW;
    TR_TENSOR_PRICE_POWER_IXFUN_IN_IXPOW; TR_TENSOR_PRICE_POWER_IXAPP_IXFUN;
    TR_TENSOR_PRICE_POWER_IXPOW_APP]);;

let TR_TENSOR_PRICE_POWER_LOCAL_SPLIT = prove
 (`!(L:(S)layout) m n.
        tr_tensor_layout_local (tr_tensor_layout_pow L (m * n))
          (tr_tensor_layout_pow (tr_tensor_layout_pow L n) m)
          (\x. ixfun {i | i < m}
                 (\i. ixfun {j | j < n}
                        (\j. ixapp {k | k < m * n} x (i * n + j))))`,
  REPEAT GEN_TAC THEN
  SUBGOAL_THEN `!i j:num. i < m /\ j < n ==> i * n + j < (m:num) * (n:num)`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN TRANS_TAC LTE_TRANS `SUC i * n` THEN
    ASM_REWRITE_TAC[MULT_CLAUSES; LT_ADD_LCANCEL; LE_MULT_RCANCEL] THEN
    ASM_ARITH_TAC;
    ALL_TAC] THEN
  ASM_SIMP_TAC[tr_tensor_layout_local; TR_TENSOR_LAYOUT_REL_POW;
    TR_TENSOR_PRICE_POWER_IXFUN_IN_IXPOW; TR_TENSOR_PRICE_POWER_IXAPP_IXFUN;
    TR_TENSOR_PRICE_POWER_IXPOW_APP]);;

let TR_TENSOR_PRICE_POWER_CPRODUCT_ADD = prove
 (`!m n (f:num->complex).
        cproduct {i | i < m + n} f =
        cproduct {i | i < m} f * cproduct {i | i < n} (\i. f (m + i))`,
  REPEAT GEN_TAC THEN
  SUBGOAL_THEN
   `{i:num | i < m + n} = {i | i < m} UNION IMAGE (\i. m + i) {i | i < n}`
  SUBST1_TAC THENL
   [REWRITE_TAC[EXTENSION; IN_UNION; IN_IMAGE; IN_ELIM_THM] THEN
    X_GEN_TAC `k:num` THEN EQ_TAC THENL
     [DISCH_TAC THEN ASM_CASES_TAC `k:num < m` THEN ASM_REWRITE_TAC[] THEN
      EXISTS_TAC `k - m:num` THEN ASM_ARITH_TAC;
      STRIP_TAC THEN ASM_ARITH_TAC];
    ALL_TAC] THEN
  W(MP_TAC o PART_MATCH (lhand o rand) CPRODUCT_UNION o lhand o snd) THEN
  ANTS_TAC THENL
   [SIMP_TAC[FINITE_NUMSEG_LT; FINITE_IMAGE; DISJOINT; EXTENSION; IN_INTER; IN_IMAGE;
      IN_ELIM_THM; NOT_IN_EMPTY] THEN ARITH_TAC;
    DISCH_THEN SUBST1_TAC] THEN
  ASM_SMT_TAC[CPRODUCT_IMAGE; o_DEF]);;

let TR_TENSOR_PRICE_POWER_CPRODUCT_MUL = prove
 (`!m n (f:num->complex).
        cproduct {i | i < m} (\i. cproduct {j | j < n} (\j. f (i * n + j))) =
        cproduct {k | k < m * n} f`,
  INDUCT_TAC THENL
   [REWRITE_TAC[MULT_CLAUSES; LT; EMPTY_GSPEC; CPRODUCT_CLAUSES];
    ALL_TAC] THEN
  REPEAT GEN_TAC THEN ASM_SIMP_TAC[NUMSEG_CLAUSES_LT; CPRODUCT_CLAUSES;
    FINITE_NUMSEG_LT; IN_ELIM_THM; LT_REFL; MULT_CLAUSES;
    TR_TENSOR_PRICE_POWER_CPRODUCT_ADD] THEN
  MATCH_ACCEPT_TAC COMPLEX_MUL_SYM);;

(* ------------------------------------------------------------------------- *)
(* Combining blocks.                                                         *)
(* ------------------------------------------------------------------------- *)

let TR_TENSOR_SHORT_SUPPLY_POW_ADD = prove
 (`!d (L:(S)layout) TT m n p1 r1 p2 r2.
        tr_tensor_short_supply d (tr_tensor_layout_pow L m)
          (tr_tensor_tpow complex_ring TT m) p1 r1 /\
        tr_tensor_short_supply d (tr_tensor_layout_pow L n)
          (tr_tensor_tpow complex_ring TT n) p2 r2
        ==> tr_tensor_short_supply d (tr_tensor_layout_pow L (m + n))
              (tr_tensor_tpow complex_ring TT (m + n)) (p1 + p2) (r1 + r2)`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC TR_TENSOR_SHORT_SUPPLY_CONGR THEN
  EXISTS_TAC
   `\x. tr_tensor_tpow complex_ring TT m
          (ixfun {i | i < m} (\i. ixapp {i | i < m + n} x i)) *
        tr_tensor_tpow complex_ring TT n
          (ixfun {i | i < n} (\i. ixapp {i | i < m + n} x (m + i)))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC TR_TENSOR_SHORT_SUPPLY_MUL THEN CONJ_TAC THEN
    MATCH_MP_TAC TR_TENSOR_SHORT_SUPPLY_PULL THENL
     [EXISTS_TAC `tr_tensor_layout_pow (L:(S)layout) m`;
      EXISTS_TAC `tr_tensor_layout_pow (L:(S)layout) n`] THEN
    ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC TR_TENSOR_PRICE_POWER_LOCAL_REINDEX THEN ARITH_TAC;
    X_GEN_TAC `x:idx` THEN DISCH_TAC THEN
    REWRITE_TAC[TR_TENSOR_TENSORS_COMPLEX; TR_TENSOR_PRICE_POWER_CPRODUCT_ADD] THEN
    BINOP_TAC THEN MATCH_MP_TAC CPRODUCT_EQ THEN
    SIMP_TAC[IN_ELIM_THM; TR_TENSOR_PRICE_POWER_IXAPP_IXFUN]]);;

let TR_TENSOR_SHORT_SUPPLY_POW_MUL = prove
 (`!d (L:(S)layout) TT m n p r.
        tr_tensor_short_supply d
          (tr_tensor_layout_pow (tr_tensor_layout_pow L n) m)
          (tr_tensor_tpow complex_ring (tr_tensor_tpow complex_ring TT n) m) p r
        ==> tr_tensor_short_supply d (tr_tensor_layout_pow L (m * n))
              (tr_tensor_tpow complex_ring TT (m * n)) p r`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC TR_TENSOR_SHORT_SUPPLY_CONGR THEN
  EXISTS_TAC
   `\x. tr_tensor_tpow complex_ring (tr_tensor_tpow complex_ring TT n) m
          (ixfun {i | i < m}
             (\i. ixfun {j | j < n}
                    (\j. ixapp {k | k < m * n} x (i * n + j))))` THEN
  CONJ_TAC THENL
   [ASM_SIMP_TAC[TR_TENSOR_SHORT_SUPPLY_PULL; TR_TENSOR_PRICE_POWER_LOCAL_SPLIT];
    X_GEN_TAC `x:idx` THEN DISCH_TAC THEN
    REWRITE_TAC[TR_TENSOR_TENSORS_COMPLEX; GSYM TR_TENSOR_PRICE_POWER_CPRODUCT_MUL] THEN
    MATCH_MP_TAC CPRODUCT_EQ THEN X_GEN_TAC `i:num` THEN
    REWRITE_TAC[IN_ELIM_THM] THEN DISCH_TAC THEN
    ASM_SIMP_TAC[TR_TENSOR_PRICE_POWER_IXAPP_IXFUN] THEN
    MATCH_MP_TAC CPRODUCT_EQ THEN
    SIMP_TAC[IN_ELIM_THM; TR_TENSOR_PRICE_POWER_IXAPP_IXFUN]]);;

(* ------------------------------------------------------------------------- *)
(* Rates.                                                                    *)
(* ------------------------------------------------------------------------- *)

let tr_tensor_rate = new_definition
 `tr_tensor_rate (d:S#S->real) (L:(S)layout) (TT:idx->complex) p r <=>
    ?c. !n. tr_tensor_short_supply d (tr_tensor_layout_pow L n)
              (tr_tensor_tpow complex_ring TT n) (p * &n + c) (r * &n + c)`;;

let TR_TENSOR_RATE_MONO = prove
 (`!d (L:(S)layout) TT p1 r1 p2 r2.
        tr_tensor_rate d L TT p1 r1 /\ p1 <= p2 /\ r1 <= r2
        ==> tr_tensor_rate d L TT p2 r2`,
  REPEAT GEN_TAC THEN REWRITE_TAC[tr_tensor_rate] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (X_CHOOSE_TAC `c:real`) STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `c:real` THEN ASM_SMT_TAC[TR_TENSOR_SHORT_SUPPLY_MONO; REAL_LE_RADD;
    REAL_LE_RMUL]);;

let TR_TENSOR_SHORT_SUPPLY_INITIAL = prove
 (`!d (L:(S)layout) TT p r n.
        ?c. &0 <= c /\
            !i. i < n
                ==> tr_tensor_short_supply d (tr_tensor_layout_pow L i)
                      (tr_tensor_tpow complex_ring TT i) (p * &i + c) (r * &i + c)`,
  GEN_TAC THEN GEN_TAC THEN GEN_TAC THEN GEN_TAC THEN GEN_TAC THEN
  INDUCT_TAC THENL
   [EXISTS_TAC `&0` THEN REWRITE_TAC[REAL_LE_REFL; LT]; ALL_TAC] THEN
  FIRST_X_ASSUM(X_CHOOSE_THEN `c:real` STRIP_ASSUME_TAC) THEN
  ABBREV_TAC `b = tr_tensor_bits
                    (tr_tensor_layout_fmt (tr_tensor_layout_pow (L:(S)layout) n))` THEN
  EXISTS_TAC `max c (max (--(p * &n)) (b - r * &n))` THEN
  CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  X_GEN_TAC `i:num` THEN REWRITE_TAC[LT] THEN STRIP_TAC THENL
   [FIRST_X_ASSUM SUBST_ALL_TAC THEN
    MATCH_MP_TAC TR_TENSOR_SHORT_SUPPLY_MONO THEN
    MAP_EVERY EXISTS_TAC [`&0`; `b:real`] THEN
    ASM_SMT_TAC[TR_TENSOR_SHORT_SUPPLY_FORMAT];
    ASM_SMT_TAC[TR_TENSOR_SHORT_SUPPLY_MONO]]);;

let TR_TENSOR_TP_RATE = prove
 (`!d (L:(S)layout) TT p e.
        tr_tensor_tp d L TT p /\ &0 < e ==> tr_tensor_rate d L TT (p + e) e`,
  REPEAT STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `e:real` o REWRITE_RULE[tr_tensor_tp]) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_TAC `N:num`) THEN
  MP_TAC(ISPECL [`d:S#S->real`; `L:(S)layout`; `TT:idx->complex`;
                 `p + e:real`; `e:real`; `N:num`]
    TR_TENSOR_SHORT_SUPPLY_INITIAL) THEN
  DISCH_THEN(X_CHOOSE_THEN `c:real` STRIP_ASSUME_TAC) THEN
  REWRITE_TAC[tr_tensor_rate] THEN EXISTS_TAC `c:real` THEN
  ASM_SMT_TAC[TR_TENSOR_SHORT_SUPPLY_MONO]);;

let TR_TENSOR_TP_OF_RATE = prove
 (`!d (L:(S)layout) TT p.
        (!e. &0 < e ==> tr_tensor_rate d L TT (p + e) e)
        ==> tr_tensor_tp d L TT p`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[tr_tensor_tp] THEN
  X_GEN_TAC `e:real` THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `e / &2`) THEN
  ASM_REWRITE_TAC[REAL_HALF; tr_tensor_rate] THEN
  DISCH_THEN(X_CHOOSE_TAC `c:real`) THEN
  MP_TAC(SPEC `c / (e / &2)` REAL_ARCH_SIMPLE) THEN
  DISCH_THEN(X_CHOOSE_TAC `N:num`) THEN EXISTS_TAC `N:num` THEN
  X_GEN_TAC `n:num` THEN DISCH_TAC THEN
  MATCH_MP_TAC TR_TENSOR_SHORT_SUPPLY_MONO THEN
  MAP_EVERY EXISTS_TAC [`(p + e / &2) * &n + c:real`; `e / &2 * &n + c:real`] THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `c <= &n * e / &2` MP_TAC THENL
   [ASM_SMT_TAC[REAL_LE_LDIV_EQ];
    REAL_ARITH_TAC]);;

let TR_TENSOR_RATE_OF_TPOW = prove
 (`!d (L:(S)layout) TT p r m.
        0 < m /\
        tr_tensor_rate d (tr_tensor_layout_pow L m)
          (tr_tensor_tpow complex_ring TT m) (p * &m) (r * &m)
        ==> tr_tensor_rate d L TT p r`,
  REPEAT GEN_TAC THEN REWRITE_TAC[tr_tensor_rate] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (X_CHOOSE_TAC `c:real`)) THEN
  MP_TAC(ISPECL [`d:S#S->real`; `L:(S)layout`; `TT:idx->complex`;
                 `p:real`; `r:real`; `m:num`] TR_TENSOR_SHORT_SUPPLY_INITIAL) THEN
  DISCH_THEN(X_CHOOSE_THEN `c':real` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `c + c':real` THEN X_GEN_TAC `n:num` THEN
  MP_TAC(ISPECL [`n:num`; `m:num`] DIVISION) THEN
  ASM_SIMP_TAC[ARITH_RULE `0 < m ==> ~(m = 0)`] THEN
  ABBREV_TAC `a = n DIV m` THEN ABBREV_TAC `b = n MOD m` THEN
  DISCH_THEN(CONJUNCTS_THEN2 SUBST1_TAC ASSUME_TAC) THEN
  MATCH_MP_TAC TR_TENSOR_SHORT_SUPPLY_MONO THEN
  MAP_EVERY EXISTS_TAC
   [`((p * &m) * &a + c) + (p * &b + c'):real`;
    `((r * &m) * &a + c) + (r * &b + c'):real`] THEN
  CONJ_TAC THENL
   [ASM_SMT_TAC[TR_TENSOR_SHORT_SUPPLY_POW_ADD; TR_TENSOR_SHORT_SUPPLY_POW_MUL];
    REWRITE_TAC[GSYM REAL_OF_NUM_ADD; GSYM REAL_OF_NUM_MUL] THEN
    REAL_ARITH_TAC]);;

let TR_TENSOR_TP_OF_TPOW = prove
 (`!d (L:(S)layout) TT p m.
        0 < m /\
        tr_tensor_tp d (tr_tensor_layout_pow L m)
          (tr_tensor_tpow complex_ring TT m) (&m * p)
        ==> tr_tensor_tp d L TT p`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC TR_TENSOR_TP_OF_RATE THEN
  X_GEN_TAC `e:real` THEN DISCH_TAC THEN
  MATCH_MP_TAC TR_TENSOR_RATE_OF_TPOW THEN EXISTS_TAC `m:num` THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC TR_TENSOR_RATE_MONO THEN
  MAP_EVERY EXISTS_TAC [`&m * p + e * &m:real`; `e * &m:real`] THEN
  ASM_SMT_TAC[TR_TENSOR_TP_RATE; REAL_LT_MUL]);;

let TR_TENSOR_PRICE_POWER_CPRODUCT_GROUP = prove
 (`!f:A->B g s t.
        FINITE s /\ IMAGE f s SUBSET t
        ==> cproduct t (\y. cproduct {x | x IN s /\ f x = y} g) = cproduct s g`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`f:A->B`; `g:A->complex`; `s:A->bool`] CPRODUCT_IMAGE_GEN) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  MATCH_MP_TAC CPRODUCT_SUPERSET THEN ASM_REWRITE_TAC[] THEN
  REPEAT STRIP_TAC THEN MATCH_MP_TAC CPRODUCT_EQ_1 THEN ASM SET_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Words, sums of rates, blocks.                                             *)
(* ------------------------------------------------------------------------- *)

let TR_TENSOR_SHORT_SUPPLY_WORD = prove
 (`!d (L:(S)layout) (Iz:B->bool) Tp p r c n f.
        FINITE Iz /\
        (!i m. i IN Iz
               ==> tr_tensor_short_supply d (tr_tensor_layout_pow L m)
                     (tr_tensor_tpow complex_ring (Tp i) m)
                     (p i * &m + c i) (r i * &m + c i)) /\
        (!j. j < n ==> f j IN Iz)
        ==> tr_tensor_short_supply d (tr_tensor_layout_pow L n)
              (tr_tensor_tpi complex_ring {j | j < n} (\j. Tp (f j)))
              (sum {j | j < n} (\j. p (f j)) + sum Iz c)
              (sum {j | j < n} (\j. r (f j)) + sum Iz c)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `!i. i IN Iz
        ==> tr_tensor_short_supply d (tr_tensor_layout_pow (L:(S)layout) n)
              (\x. cproduct {j | j IN {j | j < n} /\ (f:num->B) j = i}
                     (\j. (Tp:B->idx->complex) i (ixapp {j | j < n} x j)))
              (sum {j | j IN {j | j < n} /\ f j = i} (\j. p (f j)) + c i)
              (sum {j | j IN {j | j < n} /\ f j = i} (\j. r (f j)) + c i)`
  ASSUME_TAC THENL
   [X_GEN_TAC `i:B` THEN DISCH_TAC THEN
    ABBREV_TAC `Fb = {j | j IN {j | j < n} /\ (f:num->B) j = i}` THEN
    SUBGOAL_THEN `FINITE(Fb:num->bool)` ASSUME_TAC THENL
     [EXPAND_TAC "Fb" THEN ASM_SIMP_TAC[FINITE_RESTRICT; FINITE_NUMSEG_LT];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`Fb:num->bool`; `CARD(Fb:num->bool)`] HAS_SIZE_INDEX) THEN
    ASM_REWRITE_TAC[HAS_SIZE] THEN
    ABBREV_TAC `m = CARD(Fb:num->bool)` THEN
    DISCH_THEN(X_CHOOSE_THEN `e:num->num` STRIP_ASSUME_TAC) THEN
    SUBGOAL_THEN `!j. j IN Fb ==> j < n /\ (f:num->B) j = i` ASSUME_TAC THENL
     [EXPAND_TAC "Fb" THEN SIMP_TAC[IN_ELIM_THM]; ALL_TAC] THEN
    SUBGOAL_THEN `Fb = IMAGE (e:num->num) {k | k < m}` ASSUME_TAC THENL
     [ASM_SMT_TAC[IN_IMAGE];
      ALL_TAC] THEN
    MATCH_MP_TAC TR_TENSOR_SHORT_SUPPLY_CONGR THEN
    EXISTS_TAC
     `\x. tr_tensor_tpow complex_ring ((Tp:B->idx->complex) i) m
            (ixfun {k | k < m} (\k. ixapp {j | j < n} x ((e:num->num) k)))` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC TR_TENSOR_SHORT_SUPPLY_MONO THEN
      MAP_EVERY EXISTS_TAC [`(p:B->real) i * &m + c i`; `(r:B->real) i * &m + c i`] THEN
      CONJ_TAC THENL
       [MATCH_MP_TAC TR_TENSOR_SHORT_SUPPLY_PULL THEN
        EXISTS_TAC `tr_tensor_layout_pow (L:(S)layout) m` THEN
        ASM_SMT_TAC[TR_TENSOR_PRICE_POWER_LOCAL_REINDEX];
        ALL_TAC] THEN
      SUBGOAL_THEN `!g:B->real. sum Fb (\j. g ((f:num->B) j)) = g i * &m`
       (fun th -> REWRITE_TAC[th; REAL_LE_REFL]) THEN
      GEN_TAC THEN MATCH_MP_TAC EQ_TRANS THEN
      EXISTS_TAC `sum (Fb:num->bool) (\j. (g:B->real) i)` THEN ASM_SMT_TAC[SUM_EQ;
        SUM_CONST];
      X_GEN_TAC `x:idx` THEN DISCH_TAC THEN
      REWRITE_TAC[TR_TENSOR_TENSORS_COMPLEX] THEN
      TRANS_TAC EQ_TRANS `cproduct {k | k < m} (\k. (Tp:B->idx->complex) i (ixapp {j | j
        < n} x ((e:num->num) k)))` THEN
      CONJ_TAC THENL
       [MATCH_MP_TAC CPRODUCT_EQ THEN
        SIMP_TAC[IN_ELIM_THM; TR_TENSOR_PRICE_POWER_IXAPP_IXFUN];
        ASM_SMT_TAC[CPRODUCT_IMAGE; o_DEF]]];
    ALL_TAC] THEN
  MATCH_MP_TAC TR_TENSOR_SHORT_SUPPLY_CONGR THEN
  EXISTS_TAC
   `\x. cproduct (Iz:B->bool)
          (\i. cproduct {j | j IN {j | j < n} /\ (f:num->B) j = i}
                 (\j. (Tp:B->idx->complex) i (ixapp {j | j < n} x j)))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC TR_TENSOR_SHORT_SUPPLY_MONO THEN
    MAP_EVERY EXISTS_TAC
     [`sum (Iz:B->bool)
         (\i. sum {j | j IN {j | j < n} /\ (f:num->B) j = i} (\j. p (f j)) + c i)`;
      `sum (Iz:B->bool)
         (\i. sum {j | j IN {j | j < n} /\ (f:num->B) j = i} (\j. r (f j)) + c i)`] THEN
    CONJ_TAC THENL
     [ASM_SIMP_TAC[TR_TENSOR_SHORT_SUPPLY_PROD];
      ASM_SIMP_TAC[SUM_ADD; SUM_GROUP; FINITE_NUMSEG_LT; SUBSET; FORALL_IN_IMAGE;
        IN_ELIM_THM; REAL_LE_REFL]];
    X_GEN_TAC `x:idx` THEN DISCH_TAC THEN
    SIMP_TAC[TR_TENSOR_TENSORS_COMPLEX; FINITE_NUMSEG_LT] THEN
    TRANS_TAC EQ_TRANS `cproduct (Iz:B->bool) (\i. cproduct {j | j IN {j | j < n} /\
      (f:num->B) j = i} (\j. (Tp:B->idx->complex) (f j) (ixapp {j | j < n} x j)))` THEN
    CONJ_TAC THENL
     [ASM_SMT_TAC[CPRODUCT_EQ];
      MATCH_MP_TAC TR_TENSOR_PRICE_POWER_CPRODUCT_GROUP THEN
      ASM_REWRITE_TAC[FINITE_NUMSEG_LT; SUBSET; FORALL_IN_IMAGE; IN_ELIM_THM]]]);;

let TR_TENSOR_PRICE_POWER_BITS_CARTESIAN = prove
 (`!(J:B->bool) n.
        FINITE J
        ==> tr_tensor_bits (cartesian_product {j | j < n} (\j. J)) =
            &n * tr_tensor_bits J`,
  REPEAT STRIP_TAC THEN ASM_CASES_TAC `J:B->bool = {}` THENL
   [ASM_SMT_TAC[CARTESIAN_PRODUCT_EMPTY; TR_TENSOR_BITS_SUBSINGLETON;
     CARTESIAN_PRODUCT_EQ_EMPTY];
    ASM_SIMP_TAC[TR_TENSOR_BITS_EQ; CARTESIAN_PRODUCT_EQ_EMPTY;
      TR_BASIC_CARD_CARTESIAN_PRODUCT; FINITE_NUMSEG_LT; NPRODUCT_CONST; CARD_NUMSEG_LT;
      GSYM REAL_OF_NUM_POW; LOG_POW; REAL_OF_NUM_LT; LE_1; CARD_EQ_0] THEN
    REAL_ARITH_TAC]);;

let TR_TENSOR_PRICE_POWER_RATE_CONGR = prove
 (`!d (L:(S)layout) TT U p r.
        tr_tensor_rate d L TT p r /\
        (!x. x IN tr_tensor_layout_fmt L ==> TT x = U x)
        ==> tr_tensor_rate d L U p r`,
  REPEAT GEN_TAC THEN REWRITE_TAC[tr_tensor_rate] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (X_CHOOSE_TAC `c:real`) ASSUME_TAC) THEN
  EXISTS_TAC `c:real` THEN ASM_SMT_TAC[TR_TENSOR_SHORT_SUPPLY_CONGR;
    TR_TENSOR_LAYOUT_REL_POW; TR_TENSOR_TENSORS_COMPLEX; CPRODUCT_EQ;
    TR_TENSOR_PRICE_POWER_IXPOW_APP]);;

let TR_TENSOR_PRICE_POWER_TPOW_VSUM = prove
 (`!(J:B->bool) (TT:B->idx->complex) n x.
        FINITE J
        ==> tr_tensor_tpow complex_ring (\x. vsum J (\i. TT i x)) n x =
            vsum (cartesian_product {j:num | j < n} (\j. J))
                 (\f. tr_tensor_tpi complex_ring {j | j < n} (\j. TT (f j)) x)`,
  REPEAT STRIP_TAC THEN
  SIMP_TAC[TR_TENSOR_TENSORS_COMPLEX; FINITE_NUMSEG_LT] THEN
  MP_TAC(ISPECL [`complex_ring`; `{j:num | j < n}`; `\j:num. (J:B->bool)`;
                 `\(j:num) (i:B). (TT:B->idx->complex) i
                                    (ixapp {j:num | j < n} x j)`]
    RING_SUM_PRODUCT_CARTESIAN_PRODUCT) THEN
  ASM_SIMP_TAC[FINITE_NUMSEG_LT; COMPLEX_RING_CLAUSES; IN_UNIV; COMPLEX_RING_SUM;
    COMPLEX_RING_PRODUCT; FINITE_CARTESIAN_PRODUCT_FINITE]);;

let TR_TENSOR_RATE_SUM = prove
 (`!d (L:(S)layout) (J:B->bool) TT p r.
        FINITE J /\ (!i. i IN J ==> tr_tensor_rate d L (TT i) p r)
        ==> tr_tensor_rate d L (\x. vsum J (\i. TT i x)) p
              (tr_tensor_bits J + r)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o REWRITE_RULE[tr_tensor_rate; RIGHT_IMP_EXISTS_THM;
    SKOLEM_THM]) THEN
  DISCH_THEN(X_CHOOSE_TAC `c:B->real`) THEN
  REWRITE_TAC[tr_tensor_rate] THEN EXISTS_TAC `sum (J:B->bool) c` THEN
  X_GEN_TAC `n:num` THEN
  ABBREV_TAC `W = cartesian_product {j:num | j < n} (\j. J:B->bool)` THEN
  SUBGOAL_THEN `FINITE(W:(num->B)->bool)` ASSUME_TAC THENL
   [ASM_SMT_TAC[TR_BASIC_CARD_CARTESIAN_PRODUCT; FINITE_NUMSEG_LT];
    ALL_TAC] THEN
  MATCH_MP_TAC TR_TENSOR_SHORT_SUPPLY_CONGR THEN
  EXISTS_TAC
   `\x. vsum (W:(num->B)->bool)
          (\f. tr_tensor_tpi complex_ring {j | j < n}
                 (\j. (TT:B->idx->complex) (f j)) x)` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC TR_TENSOR_SHORT_SUPPLY_MONO THEN
    MAP_EVERY EXISTS_TAC
     [`p * &n + sum (J:B->bool) c`;
      `tr_tensor_bits (W:(num->B)->bool) + (r * &n + sum (J:B->bool) c)`] THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC TR_TENSOR_SHORT_SUPPLY_SUM THEN ASM_REWRITE_TAC[] THEN
      X_GEN_TAC `f:num->B` THEN EXPAND_TAC "W" THEN
      REWRITE_TAC[cartesian_product; IN_ELIM_THM] THEN STRIP_TAC THEN
      MP_TAC(ISPECL [`d:S#S->real`; `L:(S)layout`; `J:B->bool`;
                     `TT:B->idx->complex`; `\i:B. (p:real)`; `\i:B. (r:real)`;
                     `c:B->real`; `n:num`; `f:num->B`]
        TR_TENSOR_SHORT_SUPPLY_WORD) THEN
      ASM_SIMP_TAC[SUM_CONST; FINITE_NUMSEG_LT; CARD_NUMSEG_LT; ETA_AX; REAL_MUL_SYM];
      ASM_SMT_TAC[TR_TENSOR_PRICE_POWER_BITS_CARTESIAN]];
    EXPAND_TAC "W" THEN ASM_SIMP_TAC[TR_TENSOR_PRICE_POWER_TPOW_VSUM]]);;

let TR_TENSOR_TP_OF_BLOCKS = prove
 (`!d (L:(S)layout) TT p.
        (!e. &0 < e
             ==> ?n (J:B->bool) U.
                   0 < n /\ FINITE J /\ tr_tensor_bits J <= e * &n /\
                   (!i. i IN J
                        ==> tr_tensor_tp d (tr_tensor_layout_pow L n) (U i)
                              ((p + e) * &n)) /\
                   (!x. x IN tr_tensor_layout_fmt (tr_tensor_layout_pow L n)
                        ==> tr_tensor_tpow complex_ring TT n x =
                            vsum J (\i. U i x)))
        ==> tr_tensor_tp d L TT p`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC TR_TENSOR_TP_OF_RATE THEN
  X_GEN_TAC `e:real` THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `e / &2`) THEN ASM_REWRITE_TAC[REAL_HALF] THEN
  DISCH_THEN(X_CHOOSE_THEN `n:num` (X_CHOOSE_THEN `J:B->bool`
    (X_CHOOSE_THEN `U:B->idx->complex` STRIP_ASSUME_TAC))) THEN
  MATCH_MP_TAC TR_TENSOR_RATE_OF_TPOW THEN EXISTS_TAC `n:num` THEN
  ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC TR_TENSOR_PRICE_POWER_RATE_CONGR THEN
  EXISTS_TAC `\x. vsum (J:B->bool) (\i. (U:B->idx->complex) i x)` THEN
  CONJ_TAC THENL [ALL_TAC; ASM_SIMP_TAC[]] THEN
  MATCH_MP_TAC TR_TENSOR_RATE_MONO THEN
  MAP_EVERY EXISTS_TAC
   [`(p + e / &2) * &n + e / &2 * &n`;
    `tr_tensor_bits (J:B->bool) + e / &2 * &n`] THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC TR_TENSOR_RATE_SUM THEN ASM_SMT_TAC[TR_TENSOR_TP_RATE; REAL_LT_MUL];
    REAL_ARITH_TAC;
    ASM_REAL_ARITH_TAC]);;
