(* ========================================================================= *)
(* Width on triples (Lemma 4.3). Twice the width of three sites is at most   *)
(* the perimeter of the triangle, first for tensor prices (coordinate        *)
(* restriction of three wires to a shared label along a 3-AP-free set,       *)
(* Behrend's construction), then for all rate systems by base change (the    *)
(* triangle width law).                                                      *)
(* (The numbers of statements are those of the preprint "Arithmetic tensor   *)
(* geometry" of OpenAI, edition of 11 December 2026.)                        *)
(*                                                                           *)
(*   RH_TENSOR_RATE_TRIPLE_TRI          the bound for tensor prices          *)
(*   RH_TENSOR_RATE_TRIANGLE_WIDTH_LAW  the triangle width law               *)
(*                                                                           *)
(* Encoding (Tensor/rh_tensor_rate_copy_law.ml and                           *)
(* Tensor/rh_tensor_rate_base_change.ml).                                    *)
(* - The three sites are a:num->S on the index set of the numbers i < 3      *)
(*   (as in rh_tensor_rate_triangle_width_law); the width of a for a price p *)
(*   is tr_schanuel_tensor_price_price_width k p over that index set, and    *)
(*   the distance is tr_schanuel_tensor_price_price_d k p.                   *)
(* - RH_TENSOR_RATE_TRIANGLE_WIDTH_LAW states the polymorphic predicate      *)
(*   rh_tensor_rate_triangle_width_law (:A) (:S): the law holds for all      *)
(*   types.                                                                  *)
(* - Internal: the restriction of the three wires to the shared label is     *)
(*   RH_TENSOR_RATE_TRIANGLE_PULL, with the alphabet ixnums (3 * n) of the   *)
(*   wires and the label set of codes ixpair (Ixn i) (Ixn t), i < n, t in a  *)
(*   3-AP-free set Sb of numbers below n (the arithmetic is arithmetic on    *)
(*   Ixn codes; the arithmetic lemma is RH_TENSOR_RATE_TRIANGLE_VALID).      *)
(* - The Behrend set: RH_TENSOR_RATE_TRIANGLE_BEHREND, for m >= 2 and        *)
(*   n = 2^(m(m+1)), the numbers with m digits below 2^m in base 2^(m+1) on  *)
(*   one sphere (pigeonhole over the sums of squares): 3-AP-free, below n,   *)
(*   with 2^(2m^2-2m) <= n * CARD Sb. This is a bound along the subsequence  *)
(*   n = 2^(m(m+1)) only, CARD Sb >= n^(1 - O(1/m)), which suffices for      *)
(*   RH_TENSOR_RATE_TRIPLE_TRI.                                              *)
(* - RH_TENSOR_RATE_TRIPLE_TRI follows from the explicit inequality          *)
(*   (2m^2 - 2m) w <= (m(m+1) + 2) D for m >= 2, w the width and D the       *)
(*   perimeter (RH_TENSOR_RATE_TRIANGLE_STEP, bits estimates _BITS_GE,       *)
(*   _BITS_LE), by an Archimedean argument (RH_TENSOR_RATE_TRIANGLE_LIMIT).  *)
(*   Other internal lemmas: base-B digits (_DIGITS_BOUND, _DIGITS_UNIQUE),   *)
(*   spheres (_SPHERE), pigeonhole (_PIGEON), _FORALL3, _SELECT, _MUL_COND.  *)
(* Arithmetic priority: real.                                                *)
(* ========================================================================= *)

type_invention_error := false;;
needs "Tensor/rh_tensor_rate_copy_law.ml";;
needs "Tensor/rh_tensor_rate_base_change.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

let RH_TENSOR_RATE_TRIANGLE_DIGITS_BOUND = prove
 (`!B k (a:num->num).
        (!i. i < k ==> a i < B)
        ==> nsum {i | i < k} (\i. a i * B EXP i) < B EXP k`,
  GEN_TAC THEN INDUCT_TAC THEN
  REWRITE_TAC[NSUM_CLAUSES_NUMSEG_LT; EXP; ARITH_RULE `0 < 1`] THEN
  X_GEN_TAC `a:num->num` THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `a:num->num`) THEN
  ANTS_TAC THENL [ASM_MESON_TAC[ARITH_RULE `i < k ==> i < SUC k`]; DISCH_TAC] THEN
  TRANS_TAC LTE_TRANS `B EXP k + (a:num->num) k * B EXP k` THEN
  CONJ_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  ASM_SMT_TAC[ARITH_RULE `x + a * x = (a + 1) * x`; LE_MULT_RCANCEL]);;

let RH_TENSOR_RATE_TRIANGLE_DIGITS_UNIQUE = prove
 (`!B k (a:num->num) b.
        (!i. i < k ==> a i < B /\ b i < B) /\
        nsum {i | i < k} (\i. a i * B EXP i) = nsum {i | i < k} (\i. b i * B EXP i)
        ==> !i. i < k ==> a i = b i`,
  GEN_TAC THEN INDUCT_TAC THEN REWRITE_TAC[NSUM_CLAUSES_NUMSEG_LT; LT] THEN POP_ASSUM(fun ih ->
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPEC_ALL RH_TENSOR_RATE_TRIANGLE_DIGITS_BOUND) THEN
  MP_TAC(SPECL [`B:num`; `k:num`; `b:num->num`] RH_TENSOR_RATE_TRIANGLE_DIGITS_BOUND) THEN
  ASM_SIMP_TAC[] THEN REPEAT DISCH_TAC THEN
  SUBGOAL_THEN
   `(a:num->num) k = b k /\
    nsum {i | i < k} (\i. a i * B EXP i) = nsum {i | i < k} (\i. b i * B EXP i)`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[DIVMOD_UNIQ]; ALL_TAC] THEN
  X_GEN_TAC `i:num` THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(SPECL [`a:num->num`; `b:num->num`] ih) THEN ASM_SIMP_TAC[]));;

let RH_TENSOR_RATE_TRIANGLE_SPHERE = prove
 (`!k (u:num->num) v w.
        (!i. i < k ==> u i + w i = 2 * v i) /\
        nsum {i | i < k} (\i. u i * u i) = nsum {i | i < k} (\i. v i * v i) /\
        nsum {i | i < k} (\i. w i * w i) = nsum {i | i < k} (\i. v i * v i)
        ==> !i. i < k ==> u i = v i`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `!i. i < k ==> (u:num->num) i = w i` ASSUME_TAC THENL
   [ALL_TAC;
    ASM_SMT_TAC[]] THEN
  MP_TAC(ISPECL [`\i. (&((u:num->num) i) - &((w:num->num) i)) pow 2`;
                 `{i:num | i < k}`] SUM_POS_EQ_0) THEN
  REWRITE_TAC[FINITE_NUMSEG_LT; REAL_LE_POW_2; IN_ELIM_THM; REAL_POW_EQ_0; ARITH_EQ; REAL_SUB_0;
    REAL_OF_NUM_EQ] THEN
  DISCH_THEN MATCH_MP_TAC THEN
  SUBGOAL_THEN
   `sum {i:num | i < k} (\i. (&((u:num->num) i) - &((w:num->num) i)) pow 2) =
    &2 * sum {i | i < k} (\i. &(u i * u i)) + &2 * sum {i | i < k} (\i. &(w i * w i)) -
    sum {i | i < k} (\i. &4 * &((v:num->num) i * v i))`
  SUBST1_TAC THENL
   [SIMP_TAC[GSYM SUM_LMUL; GSYM SUM_ADD; GSYM SUM_SUB; FINITE_NUMSEG_LT] THEN
    MATCH_MP_TAC SUM_EQ THEN X_GEN_TAC `i:num` THEN
    REWRITE_TAC[IN_ELIM_THM] THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `i:num`) THEN
    ASM_REWRITE_TAC[GSYM REAL_OF_NUM_EQ; GSYM REAL_OF_NUM_ADD; GSYM REAL_OF_NUM_MUL] THEN
    CONV_TAC REAL_RING;
    ALL_TAC] THEN
  ASM_SMT_TAC[SUM_LMUL; GSYM REAL_OF_NUM_SUM; FINITE_NUMSEG_LT]);;

let RH_TENSOR_RATE_TRIANGLE_PIGEON = prove
 (`!(f:A->B) s t.
        FINITE s /\ FINITE t /\ ~(t = {}) /\ IMAGE f s SUBSET t
        ==> ?y. y IN t /\ CARD s <= CARD t * CARD {x | x IN s /\ f x = y}`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `CARD (s:A->bool) = nsum t (\y:B. CARD {x | x IN s /\ f x = y})`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[CARD_EQ_NSUM; GSYM NSUM_GROUP] THEN
    MATCH_MP_TAC NSUM_EQ THEN ASM_SMT_TAC[CARD_EQ_NSUM; FINITE_SUBSET];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `~(!y:B. y IN t ==> CARD t * CARD {x:A | x IN s /\ f x = y} < CARD s)`
  MP_TAC THENL
   [ALL_TAC; REWRITE_TAC[NOT_FORALL_THM; NOT_IMP; NOT_LT]] THEN
  DISCH_TAC THEN
  MP_TAC(ISPECL [`\y:B. CARD (t:B->bool) * CARD {x:A | x IN s /\ f x = y}`;
                 `\y:B. CARD (s:A->bool)`; `t:B->bool`] NSUM_LT_ALL) THEN
  ASM_SMT_TAC[NSUM_LMUL; NSUM_CONST]);;

let RH_TENSOR_RATE_TRIANGLE_BEHREND = prove
 (`!m. 2 <= m
       ==> ?S. S SUBSET {t:num | t < 2 EXP (m * (m + 1))} /\
               (!x y z. x IN S /\ y IN S /\ z IN S /\ x + z = 2 * y ==> x = y) /\
               2 EXP (2 * m * m - 2 * m) <= 2 EXP (m * (m + 1)) * CARD S`,
  (GEN_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN `FINITE (cartesian_product {i:num | i < m} (\i. {j:num | j < 2 EXP m})) /\ CARD (cartesian_product {i:num | i < m} (\i. {j:num | j < 2 EXP m})) = 2 EXP (m * m)` STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[TR_BASIC_CARD_CARTESIAN_PRODUCT; FINITE_NUMSEG_LT; CARD_NUMSEG_LT; NPRODUCT_CONST;
      EXP_EXP];
    ALL_TAC] THEN
  SUBGOAL_THEN `!v:num->num. v IN (cartesian_product {i:num | i < m} (\i. {j:num | j < 2 EXP m})) ==> !i. i < m ==> v i < 2 EXP m`
  ASSUME_TAC THENL
   [REWRITE_TAC[cartesian_product; IN_ELIM_THM] THEN MESON_TAC[]; ALL_TAC] THEN
  MP_TAC(ISPECL [`(\v:num->num. nsum {i:num | i < m} (\i. v i * v i))`; `(cartesian_product {i:num | i < m} (\i. {j:num | j < 2 EXP m}))`; `{r:num | r < m * 2 EXP (2 * m)}`] RH_TENSOR_RATE_TRIANGLE_PIGEON) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[FINITE_NUMSEG_LT; GSYM MEMBER_NOT_EMPTY; IN_ELIM_THM] THEN
    CONJ_TAC THENL
     [EXISTS_TAC `0` THEN
      ASM_SMT_TAC[MULT_EQ_0; EXP_EQ_0];
      ALL_TAC] THEN
    REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; IN_ELIM_THM] THEN
    X_GEN_TAC `v:num->num` THEN DISCH_TAC THEN
    TRANS_TAC LET_TRANS `m * (2 EXP (2 * m) - 1)` THEN
    CONJ_TAC THENL
     [MP_TAC(ISPECL [`{i:num | i < m}`; `\i. (v:num->num) i * v i`;
                     `2 EXP (2 * m) - 1`] NSUM_BOUND) THEN
      REWRITE_TAC[FINITE_NUMSEG_LT; CARD_NUMSEG_LT; IN_ELIM_THM] THEN
      DISCH_THEN MATCH_MP_TAC THEN X_GEN_TAC `i:num` THEN DISCH_TAC THEN
      MATCH_MP_TAC(ARITH_RULE `a < b ==> a <= b - 1`) THEN
      ASM_SMT_TAC[ARITH_RULE `2 * m = m + m`; EXP_ADD; LT_MULT2];
      ASM_SMT_TAC[EXP_EQ_0]];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `R:num` STRIP_ASSUME_TAC)) THEN
  (RULE_ASSUM_TAC(REWRITE_RULE[CARD_NUMSEG_LT; IN_ELIM_THM]) THEN
  SUBGOAL_THEN `2 EXP m < 2 EXP (m + 1)` ASSUME_TAC THENL
   [ASM_SMT_TAC[EXP_ADD; EXP_EQ_0];
    ALL_TAC]) THEN
  SUBGOAL_THEN `!u v. u IN (cartesian_product {i:num | i < m} (\i. {j:num | j < 2 EXP m})) /\ v IN (cartesian_product {i:num | i < m} (\i. {j:num | j < 2 EXP m})) /\ (\v:num->num. nsum {i:num | i < m} (\i. v i * (2 EXP (m + 1)) EXP i)) u = (\v:num->num. nsum {i:num | i < m} (\i. v i * (2 EXP (m + 1)) EXP i)) v ==> u = v`
  (LABEL_TAC "encinj") THENL
   [REPEAT GEN_TAC THEN STRIP_TAC THEN
    MP_TAC(SPECL [`2 EXP (m + 1)`; `m:num`; `u:num->num`; `v:num->num`]
      RH_TENSOR_RATE_TRIANGLE_DIGITS_UNIQUE) THEN
    ANTS_TAC THENL
     [ASM_SMT_TAC[];
      DISCH_TAC] THEN
    UNDISCH_TAC `(u:num->num) IN (cartesian_product {i:num | i < m} (\i. {j:num | j < 2 EXP m}))` THEN UNDISCH_TAC `(v:num->num) IN (cartesian_product {i:num | i < m} (\i. {j:num | j < 2 EXP m}))` THEN
    REWRITE_TAC[cartesian_product; IN_ELIM_THM; EXTENSIONAL] THEN
    ASM_SMT_TAC[FUN_EQ_THM];
    ALL_TAC] THEN
  REMOVE_THEN "encinj" (LABEL_TAC "encinj" o BETA_RULE) THEN
  EXISTS_TAC
   `IMAGE (\v:num->num. nsum {i:num | i < m} (\i. v i * (2 EXP (m + 1)) EXP i))
      {v:num->num | v IN (cartesian_product {i:num | i < m} (\i. {j:num | j < 2 EXP m})) /\
                    (\v:num->num. nsum {i:num | i < m} (\i. v i * v i)) v = R}` THEN
  REPEAT CONJ_TAC THENL
   [(REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; IN_ELIM_THM] THEN
  X_GEN_TAC `v:num->num` THEN STRIP_TAC THEN
  SUBGOAL_THEN `2 EXP (m * (m + 1)) = (2 EXP (m + 1)) EXP m` SUBST1_TAC THENL
   [REWRITE_TAC[EXP_EXP] THEN AP_TERM_TAC THEN ARITH_TAC; ALL_TAC] THEN
  MATCH_MP_TAC RH_TENSOR_RATE_TRIANGLE_DIGITS_BOUND THEN
  REPEAT STRIP_TAC THEN TRANS_TAC LT_TRANS `2 EXP m` THEN
  ASM_SIMP_TAC[]);
    (REMOVE_THEN "encinj" (K ALL_TAC) THEN
  REWRITE_TAC[IMP_CONJ; RIGHT_FORALL_IMP_THM; FORALL_IN_IMAGE] THEN
  X_GEN_TAC `u:num->num` THEN REWRITE_TAC[IN_ELIM_THM] THEN STRIP_TAC THEN
  X_GEN_TAC `v:num->num` THEN STRIP_TAC THEN
  X_GEN_TAC `w:num->num` THEN STRIP_TAC THEN
  DISCH_TAC THEN
  MP_TAC(SPECL [`2 EXP (m + 1)`; `m:num`; `\i. (u:num->num) i + (w:num->num) i`;
                `\i. 2 * (v:num->num) i`] RH_TENSOR_RATE_TRIANGLE_DIGITS_UNIQUE) THEN
  REWRITE_TAC[] THEN ANTS_TAC THENL
   [CONJ_TAC THENL
     [ASM_SMT_TAC[EXP_ADD];
      ASM_SIMP_TAC[RIGHT_ADD_DISTRIB; GSYM MULT_ASSOC; NSUM_ADD; FINITE_NUMSEG_LT; NSUM_LMUL]];
    DISCH_TAC] THEN
  MP_TAC(SPECL [`m:num`; `u:num->num`; `v:num->num`; `w:num->num`]
    RH_TENSOR_RATE_TRIANGLE_SPHERE) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
  MATCH_MP_TAC NSUM_EQ THEN ASM_SIMP_TAC[IN_ELIM_THM]);
    (MP_TAC(ISPECL [`(\v:num->num. nsum {i:num | i < m} (\i. v i * (2 EXP (m + 1)) EXP i))`; `{v:num->num | v IN (cartesian_product {i:num | i < m} (\i. {j:num | j < 2 EXP m})) /\ nsum {i:num | i < m} (\i. v i * v i) = R}`] CARD_IMAGE_INJ) THEN REWRITE_TAC[] THEN
  ANTS_TAC THENL
   [ASM_SMT_TAC[FINITE_SUBSET];
    DISCH_THEN SUBST1_TAC] THEN
  REMOVE_THEN "encinj" (K ALL_TAC) THEN
  SUBGOAL_THEN `2 * m <= m * m` ASSUME_TAC THENL
   [REWRITE_TAC[LE_MULT_RCANCEL] THEN ASM_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `2 * m * m - 2 * m = m * m + (m * m - 2 * m) /\
                m * (m + 1) = 3 * m + (m * m - 2 * m)`
  (CONJUNCTS_THEN SUBST1_TAC) THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  REWRITE_TAC[EXP_ADD] THEN
  ONCE_REWRITE_TAC[ARITH_RULE `(a * e) * c:num = (a * c) * e`] THEN
  REWRITE_TAC[LE_MULT_RCANCEL] THEN DISJ1_TAC THEN
  MATCH_MP_TAC LE_TRANS THEN EXISTS_TAC `(m * 2 EXP (2 * m)) * CARD {v:num->num | v IN (cartesian_product {i:num | i < m} (\i. {j:num | j < 2 EXP m})) /\ nsum {i:num | i < m} (\i. v i * v i) = R}` THEN
  CONJ_TAC THENL
   [ASM_SMT_TAC[];
    REWRITE_TAC[LE_MULT_RCANCEL] THEN ASM_SMT_TAC[ARITH_RULE `3 * m = m + 2 * m`; EXP_ADD;
                                                  LE_MULT_RCANCEL; LT_POW2_REFL]])]);;

let RH_TENSOR_RATE_TRIANGLE_VALID = prove
 (`!(Sb:num->bool) i0 t0 i1 t1 i2 t2.
     (!x y z. x IN Sb /\ y IN Sb /\ z IN Sb /\ x + z = 2 * y ==> x = y) /\
     t0 IN Sb /\ t1 IN Sb /\ t2 IN Sb
     ==> (i0 = i1 /\ i1 + t1 = i2 + t2 /\ i2 + 2 * t2 = i0 + 2 * t0 <=>
          i0 = i1 /\ t0 = t1 /\ i0 = i2 /\ t0 = t2)`,
  ASM_SMT_TAC[]);;

let RH_TENSOR_RATE_TRIANGLE_FORALL3 = prove
 (`!P. (!i j. i < 3 /\ j < 3 ==> P i j) <=>
       P 0 0 /\ P 0 1 /\ P 0 2 /\ P 1 0 /\ P 1 1 /\ P 1 2 /\
       P 2 0 /\ P 2 1 /\ P 2 2`,
  ASM_SMT_TAC[]);;

let RH_TENSOR_RATE_TRIANGLE_SELECT = prove
 (`!a:num. (@i. a = i) = a`,
  GEN_TAC THEN MATCH_MP_TAC SELECT_UNIQUE THEN MESON_TAC[]);;

let RH_TENSOR_RATE_TRIANGLE_MUL_COND = prove
 (`!(k:A ring) p q.
        ring_mul k (if p then ring_1 k else ring_0 k)
                   (if q then ring_1 k else ring_0 k) =
        if p /\ q then ring_1 k else ring_0 k`,
  ASM_SMT_TAC[RING_MUL_LID; RING_MUL_LZERO; RING_0; RING_1]);;

let RH_TENSOR_RATE_TRIANGLE_PULL = prove
 (`!(k:A ring) (a:num->S) n (Sb:num->bool).
     field k /\ Sb SUBSET {t | t < n} /\
     (!x y z. x IN Sb /\ y IN Sb /\ z IN Sb /\ x + z = 2 * y ==> x = y)
     ==> tr_schanuel_tensor_price_obj_res k
           (tr_schanuel_tensor_price_obj_mul k
              (tr_schanuel_tensor_price_obj_mul k
                 (tr_schanuel_tensor_price_raw_obj k (tr_schanuel_tensor_price_raw_edge (k:A ring) ((a:num->S) 0) (a 1) (ixnums (3 * n))))
                 (tr_schanuel_tensor_price_raw_obj k (tr_schanuel_tensor_price_raw_edge (k:A ring) ((a:num->S) 1) (a 2) (ixnums (3 * n)))))
              (tr_schanuel_tensor_price_raw_obj k (tr_schanuel_tensor_price_raw_edge (k:A ring) ((a:num->S) 2) (a 0) (ixnums (3 * n)))))
           (tr_schanuel_tensor_price_raw_obj k (tr_schanuel_tensor_price_raw_label (k:A ring) {i:num | i < 3} (a:num->S) {ixpair (Ixn i) (Ixn t) | i < n /\ t IN (Sb:num->bool)}))`,
  (REPEAT GEN_TAC THEN STRIP_TAC THEN
  SIMP_TAC[GSYM TR_SCHANUEL_TENSOR_PRICE_RAW_PROD_OBJ; TR_SCHANUEL_TENSOR_PRICE_RAW_EDGE_RAW;
    TR_SCHANUEL_TENSOR_PRICE_RAW_PROD_RAW; TR_SCHANUEL_TENSOR_PRICE_OBJ_RES_OBJ;
    TR_SCHANUEL_TENSOR_PRICE_RAW_LABEL_RAW] THEN
  REWRITE_TAC[tr_schanuel_tensor_price_raw_prod; tr_schanuel_tensor_price_raw_edge;
              tr_schanuel_tensor_price_raw_label]) THEN
  (FIRST_X_ASSUM(LABEL_TAC "sbn" o REWRITE_RULE[SUBSET; IN_ELIM_THM] o
    check (fun th -> try fst(dest_const(fst(strip_comb(concl th)))) = "SUBSET"
                     with _ -> false)) THEN
  SUBGOAL_THEN `!i. (@i':num. Ixn i = Ixn i') = i` (LABEL_TAC "un") THENL
   [ASM_SMT_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `FINITE {ixpair (Ixn i) (Ixn t) | i < n /\ t IN (Sb:num->bool)}` ASSUME_TAC THENL
   [MATCH_MP_TAC FINITE_SUBSET THEN EXISTS_TAC `ixprod (ixnums n) (ixnums n)` THEN
    ASM_SMT_TAC[TR_BASIC_FINITE_IXPROD; TR_BASIC_FINITE_IXNUMS; TR_BASIC_IXPAIR_IN_IXPROD;
      TR_BASIC_IN_IXNUMS];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!i t. i < n /\ t IN Sb
          ==> (\x:idx. Ixn ((\x:idx. @i:num. x = Ixn i) (ixfst x))) (ixpair (Ixn i) (Ixn t)) = Ixn i /\
              (\x:idx. Ixn ((\x:idx. @i:num. x = Ixn i) (ixfst x) + (\x:idx. @i:num. x = Ixn i) (ixsnd x))) (ixpair (Ixn i) (Ixn t)) = Ixn (i + t) /\
              (\x:idx. Ixn ((\x:idx. @i:num. x = Ixn i) (ixfst x) + 2 * (\x:idx. @i:num. x = Ixn i) (ixsnd x))) (ixpair (Ixn i) (Ixn t)) = Ixn (i + 2 * t) /\
              Ixn i IN (ixnums (3 * n)) /\ Ixn (i + t) IN (ixnums (3 * n)) /\ Ixn (i + 2 * t) IN (ixnums (3 * n))`
  (LABEL_TAC "bcd") THENL
   [ASM_SMT_TAC[TR_BASIC_IXPAIR; TR_BASIC_IN_IXNUMS];
    ALL_TAC]) THEN
  ((SUBGOAL_THEN
   `!x. x IN ixpi {i:num | i < 3} (\i. {ixpair (Ixn i) (Ixn t) | i < n /\ t IN (Sb:num->bool)})
        ==> ?i0 t0 i1 t1 i2 t2.
              i0 < n /\ t0 IN Sb /\ i1 < n /\ t1 IN Sb /\ i2 < n /\ t2 IN Sb /\
              ixapp {i:num | i < 3} x 0 = ixpair (Ixn i0) (Ixn t0) /\
              ixapp {i:num | i < 3} x 1 = ixpair (Ixn i1) (Ixn t1) /\
              ixapp {i:num | i < 3} x 2 = ixpair (Ixn i2) (Ixn t2)`
  (LABEL_TAC "comp") THENL
   [REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `!j. j < 3 ==> ixapp {i:num | i < 3} x j IN {ixpair (Ixn i) (Ixn t) | i < n /\ t IN (Sb:num->bool)}` MP_TAC THENL
     [ASM_SMT_TAC[TR_BASIC_IXAPP_IN_IXPI; FINITE_NUMSEG_LT]; ALL_TAC] THEN
    ASM_SMT_TAC[];
    ALL_TAC] THEN
  MATCH_MP_TAC TR_TENSOR_LAYOUT_RES_CONGR THEN
  EXISTS_TAC `\y. (tr_tensor_tmul (k:A ring) (tr_tensor_tmul k (tr_tensor_wire k) (tr_tensor_wire k)) (tr_tensor_wire k)) ((\y:idx. ixpair (ixpair (ixpair ((\x:idx. Ixn ((\x:idx. @i:num. x = Ixn i) (ixfst x))) (ixapp {i:num | i < 3} y 0)) ((\x:idx. Ixn ((\x:idx. @i:num. x = Ixn i) (ixfst x))) (ixapp {i:num | i < 3} y 1))) (ixpair ((\x:idx. Ixn ((\x:idx. @i:num. x = Ixn i) (ixfst x) + (\x:idx. @i:num. x = Ixn i) (ixsnd x))) (ixapp {i:num | i < 3} y 1)) ((\x:idx. Ixn ((\x:idx. @i:num. x = Ixn i) (ixfst x) + (\x:idx. @i:num. x = Ixn i) (ixsnd x))) (ixapp {i:num | i < 3} y 2)))) (ixpair ((\x:idx. Ixn ((\x:idx. @i:num. x = Ixn i) (ixfst x) + 2 * (\x:idx. @i:num. x = Ixn i) (ixsnd x))) (ixapp {i:num | i < 3} y 2)) ((\x:idx. Ixn ((\x:idx. @i:num. x = Ixn i) (ixfst x) + 2 * (\x:idx. @i:num. x = Ixn i) (ixsnd x))) (ixapp {i:num | i < 3} y 0)))) y)` THEN CONJ_TAC THENL
   [MATCH_MP_TAC TR_TENSOR_LAYOUT_RES_PULL THEN CONJ_TAC THENL
     [ASM_SMT_TAC[TR_TENSOR_TMUL_APPLY; TR_TENSOR_WIRE_APPLY; RING_MUL; RING_0; RING_1];
      ALL_TAC];
    ALL_TAC]) THENL
   [(REWRITE_TAC[tr_tensor_layout_local] THEN
  MAP_EVERY X_GEN_TAC [`s0:S`; `x:idx`; `y:idx`] THEN
  SIMP_TAC[TR_TENSOR_LAYOUT_REL_SHARED; FINITE_NUMSEG_LT; ASSUME `FINITE {ixpair (Ixn i) (Ixn t) | i < n /\ t IN (Sb:num->bool)}`] THEN
  STRIP_TAC THEN
  USE_THEN "comp" (fun th -> MP_TAC(MP (SPEC `x:idx` th) (ASSUME `(x:idx) IN ixpi {i:num | i < 3} (\i. {ixpair (Ixn i) (Ixn t) | i < n /\ t IN (Sb:num->bool)})`))) THEN
  DISCH_THEN(X_CHOOSE_THEN `i0:num` (X_CHOOSE_THEN `t0:num` (X_CHOOSE_THEN `i1:num`
    (X_CHOOSE_THEN `t1:num` (X_CHOOSE_THEN `i2:num` (X_CHOOSE_THEN `t2:num`
    STRIP_ASSUME_TAC)))))) THEN
  USE_THEN "comp" (fun th -> MP_TAC(MP (SPEC `y:idx` th) (ASSUME `(y:idx) IN ixpi {i:num | i < 3} (\i. {ixpair (Ixn i) (Ixn t) | i < n /\ t IN (Sb:num->bool)})`))) THEN
  DISCH_THEN(X_CHOOSE_THEN `j0:num` (X_CHOOSE_THEN `u0:num` (X_CHOOSE_THEN `j1:num`
    (X_CHOOSE_THEN `u1:num` (X_CHOOSE_THEN `j2:num` (X_CHOOSE_THEN `u2:num`
    STRIP_ASSUME_TAC))))))) THEN
    (SUBGOAL_THEN `(t0:num) < n /\ (t1:num) < n /\ (t2:num) < n /\
                (u0:num) < n /\ (u1:num) < n /\ (u2:num) < n` STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[]; ALL_TAC] THEN
  FIRST_X_ASSUM((fun th -> MP_TAC(SPEC `0` th) THEN MP_TAC(SPEC `1` th) THEN
                           MP_TAC(SPEC `2` th)) o
    check (free_in `s0:S` o concl)) THEN
  ASM_REWRITE_TAC[IN_ELIM_THM; ARITH; TR_BASIC_IXPAIR; TR_BASIC_IDX_INJ;
    TR_TENSOR_LAYOUT_REL_PROD_PAIR] THEN
  SIMP_TAC[TR_TENSOR_LAYOUT_REL_WIRE; TR_BASIC_FINITE_IXNUMS] THEN
  REWRITE_TAC[TR_BASIC_IN_IXNUMS; TR_BASIC_IDX_INJ; RH_TENSOR_RATE_TRIANGLE_SELECT;
              MESON[] `(?i':num. i' < m /\ a = i') <=> a < m`] THEN
  REPEAT DISCH_TAC THEN ASM_ARITH_TAC);
    (X_GEN_TAC `y:idx` THEN
  SIMP_TAC[TR_TENSOR_LAYOUT_REL_SHARED; FINITE_NUMSEG_LT; ASSUME `FINITE {ixpair (Ixn i) (Ixn t) | i < n /\ t IN (Sb:num->bool)}`] THEN
  DISCH_TAC THEN
  USE_THEN "comp" (fun th -> MP_TAC(MP (SPEC `y:idx` th) (ASSUME `(y:idx) IN ixpi {i:num | i < 3} (\i. {ixpair (Ixn i) (Ixn t) | i < n /\ t IN (Sb:num->bool)})`))) THEN
  DISCH_THEN(X_CHOOSE_THEN `i0:num` (X_CHOOSE_THEN `t0:num` (X_CHOOSE_THEN `i1:num`
    (X_CHOOSE_THEN `t1:num` (X_CHOOSE_THEN `i2:num` (X_CHOOSE_THEN `t2:num`
    STRIP_ASSUME_TAC)))))) THEN
  ASM_REWRITE_TAC[TR_BASIC_IXPAIR] THEN
  REWRITE_TAC[TR_TENSOR_TMUL_APPLY; TR_TENSOR_WIRE_APPLY; TR_BASIC_IDX_INJ;
    RH_TENSOR_RATE_TRIANGLE_MUL_COND] THEN
  REWRITE_TAC[TR_TENSOR_SHARED_APPLY; IN_ELIM_THM; RH_TENSOR_RATE_TRIANGLE_FORALL3] THEN
  ASM_REWRITE_TAC[TR_BASIC_IXPAIR; TR_BASIC_IDX_INJ] THEN
  AP_THM_TAC THEN AP_THM_TAC THEN AP_TERM_TAC THEN
  MP_TAC(SPEC_ALL RH_TENSOR_RATE_TRIANGLE_VALID) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN(fun th -> REWRITE_TAC[GSYM CONJ_ASSOC; th])] THEN
  ARITH_TAC)]));;

let RH_TENSOR_RATE_TRIANGLE_BITS_GE = prove
 (`!(X:A->bool) N. FINITE X /\ 2 EXP N <= CARD X ==> &N <= tr_tensor_bits X`,
  ASM_SMT_TAC[CARD_CLAUSES; EXP_EQ_0; TR_TENSOR_BITS_EQ; REAL_LE_RDIV_EQ; LOG_POS_LT;
    LOG_POW; LOG_MONO_LE_IMP; REAL_OF_NUM_POW]);;

let RH_TENSOR_RATE_TRIANGLE_BITS_LE = prove
 (`!(X:A->bool) N. FINITE X /\ ~(X = {}) /\ CARD X <= 2 EXP N
                   ==> tr_tensor_bits X <= &N`,
  ASM_SMT_TAC[TR_TENSOR_BITS_EQ; REAL_LE_LDIV_EQ; LOG_POS_LT; GSYM LOG_POW;
              LOG_MONO_LE_IMP; REAL_OF_NUM_POW; CARD_EQ_0]);;

let RH_TENSOR_RATE_TRIANGLE_STEP = prove
 (`!(k:A ring) (p:(S)layout#(idx->A)->real) (a:num->S) m.
     field k /\ tr_schanuel_tensor_price_is_price k p /\ 2 <= m
     ==> &(2 * m * m - 2 * m) * (tr_schanuel_tensor_price_price_width (k:A ring) (p:(S)layout#(idx->A)->real) {i:num | i < 3} (a:num->S)) <= &(m * (m + 1) + 2) * (tr_schanuel_tensor_price_price_d (k:A ring) (p:(S)layout#(idx->A)->real) ((a:num->S) 0) (a 1) + tr_schanuel_tensor_price_price_d k p (a 1) (a 2) + tr_schanuel_tensor_price_price_d k p (a 2) (a 0))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPEC `m:num` RH_TENSOR_RATE_TRIANGLE_BEHREND) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `Sb:num->bool`
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "ap") ASSUME_TAC))) THEN
  MP_TAC(ISPECL [`k:A ring`; `a:num->S`; `2 EXP (m * (m + 1))`; `Sb:num->bool`]
    RH_TENSOR_RATE_TRIANGLE_PULL) THEN
  ASM_REWRITE_TAC[] THEN REMOVE_THEN "ap" (K ALL_TAC) THEN
  SUBGOAL_THEN `3 * 2 EXP (m * (m + 1)) <= 2 EXP (m * (m + 1) + 2) /\
                ~(2 EXP (m * (m + 1)) = 0)`
  MP_TAC THENL [REWRITE_TAC[EXP_ADD; EXP_EQ_0] THEN ARITH_TAC; ALL_TAC] THEN
  ABBREV_TAC `n = 2 EXP (m * (m + 1))` THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `FINITE {ixpair (Ixn i) (Ixn t) | i < n /\ t IN (Sb:num->bool)} /\
    CARD {ixpair (Ixn i) (Ixn t) | i < n /\ t IN (Sb:num->bool)} = n * CARD Sb`
  MP_TAC THENL
   [SUBGOAL_THEN `{ixpair (Ixn i) (Ixn t) | i < n /\ t IN (Sb:num->bool)} =
                  IMAGE (\(i,t). ixpair (Ixn i) (Ixn t)) ({i | i < n} CROSS Sb)`
    SUBST1_TAC THENL
     [REWRITE_TAC[EXTENSION; IN_IMAGE; EXISTS_PAIR_THM; IN_CROSS; IN_ELIM_THM] THEN
      MESON_TAC[];
      ALL_TAC] THEN
    ASM_SIMP_TAC[FINITE_IMAGE; FINITE_CROSS; FINITE_NUMSEG_LT; CARD_IMAGE_INJ; CARD_CROSS;
      CARD_NUMSEG_LT; FORALL_PAIR_THM; TR_BASIC_IXPAIR; TR_BASIC_IDX_INJ; FINITE_SUBSET];
    ALL_TAC] THEN
  ABBREV_TAC `X = {ixpair (Ixn i) (Ixn t) | i < n /\ t IN (Sb:num->bool)}` THEN
  STRIP_TAC THEN
  SUBGOAL_THEN `~(X:idx->bool = {}) /\ FINITE (ixnums (3 * n)) /\
                ~(ixnums (3 * n) = {}) /\ CARD (ixnums (3 * n)) = 3 * n`
  MP_TAC THENL
   [ASM_SMT_TAC[CARD_EQ_0; TR_BASIC_FINITE_IXNUMS; TR_BASIC_CARD_IXNUMS; EXP_EQ_0]; ALL_TAC] THEN
  ABBREV_TAC `Y = ixnums (3 * n)` THEN STRIP_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(MP_TAC o SPEC `p:(S)layout#(idx->A)->real` o MATCH_MP (ONCE_REWRITE_RULE
   [TAUT `a /\ b /\ c /\ d ==> e <=> d ==> a /\ b /\ c ==> e`]
   TR_SCHANUEL_TENSOR_PRICE_PRICE_RES)) THEN
  W(MP_TAC o PART_MATCH (lhand o rand) TR_SCHANUEL_TENSOR_PRICE_PRICE_MUL_LE o
    rand o rand o lhand o snd) THEN
  W(MP_TAC o PART_MATCH (lhand o rand) TR_SCHANUEL_TENSOR_PRICE_PRICE_MUL_LE o
    lhand o rand o rand o lhand o snd) THEN
  ASM_SIMP_TAC[TR_SCHANUEL_TENSOR_PRICE_OBJ_MUL_IN; TR_SCHANUEL_TENSOR_PRICE_BASIC_EDGE_OBJ_IN;
               TR_SCHANUEL_TENSOR_PRICE_BASIC_LABEL_OBJ_IN; FINITE_NUMSEG_LT;
               TR_SCHANUEL_TENSOR_PRICE_PRICE_LABEL; TR_SCHANUEL_TENSOR_PRICE_PRICE_EDGE] THEN
  ASM_SMT_TAC[REAL_LE_LMUL; RH_TENSOR_RATE_TRIANGLE_BITS_GE; RH_TENSOR_RATE_TRIANGLE_BITS_LE;
    TR_SCHANUEL_TENSOR_PRICE_PRICE_WIDTH_NONNEG; TR_SCHANUEL_TENSOR_PRICE_PRICE_D_NONNEG]);;

let RH_TENSOR_RATE_TRIANGLE_LIMIT = prove
 (`!w D. &0 <= D /\
         (!m. 2 <= m ==> &(2 * m * m - 2 * m) * w <= &(m * (m + 1) + 2) * D)
         ==> &2 * w <= D`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `!m. 2 <= m ==> &(2 * m * m - 2 * m) = &2 * &m * &m - &2 * &m`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[REAL_OF_NUM_SUB; REAL_OF_NUM_MUL]; ALL_TAC] THEN
  REWRITE_TAC[GSYM REAL_NOT_LT] THEN DISCH_TAC THEN
  MP_TAC(SPEC `(&2 * w + &3 * D) / (&2 * w - D)` REAL_ARCH_SIMPLE) THEN
  DISCH_THEN(X_CHOOSE_TAC `N:num`) THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `N + 2` o check (fun th ->
    free_in `w:real` (concl th) && is_forall (concl th))) THEN
  ASM_SIMP_TAC[ARITH_RULE `2 <= N + 2`; GSYM REAL_OF_NUM_MUL; GSYM REAL_OF_NUM_ADD] THEN
  DISCH_TAC THEN
  SUBGOAL_THEN `&0 < &2 * w - D` ASSUME_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  UNDISCH_TAC `(&2 * w + &3 * D) / (&2 * w - D) <= &N` THEN
  ASM_SIMP_TAC[REAL_LE_LDIV_EQ] THEN DISCH_TAC THEN
  MP_TAC(SPECL [`&N + &1`; `D:real`] REAL_LE_MUL) THEN
  MP_TAC(SPECL [`&N + &2`; `&2 * w + &3 * D`; `&N * (&2 * w - D)`] REAL_LE_LMUL) THEN
  ASM_SMT_TAC[]);;

let RH_TENSOR_RATE_TRIPLE_TRI = prove
 (`!(k:A ring) (p:(S)layout#(idx->A)->real) (a:num->S).
        field k /\ tr_schanuel_tensor_price_is_price k p
        ==> &2 * tr_schanuel_tensor_price_price_width k p {i:num | i < 3} a <=
            tr_schanuel_tensor_price_price_d k p (a 0) (a 1) +
            tr_schanuel_tensor_price_price_d k p (a 1) (a 2) +
            tr_schanuel_tensor_price_price_d k p (a 2) (a 0)`,
  ASM_SMT_TAC[RH_TENSOR_RATE_TRIANGLE_LIMIT; TR_SCHANUEL_TENSOR_PRICE_PRICE_D_NONNEG;
    RH_TENSOR_RATE_TRIANGLE_STEP]);;

let RH_TENSOR_RATE_TRIANGLE_WIDTH_LAW = prove
 (`rh_tensor_rate_triangle_width_law (:A) (:S)`,
  REWRITE_TAC[rh_tensor_rate_triangle_width_law] THEN REPEAT STRIP_TAC THEN
  MP_TAC(SPEC_ALL RH_TENSOR_RATE_RATES_BIG) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `l:(((real->num)->A)#((real->num)->A)->bool) ring`
    (X_CHOOSE_THEN `sg:A->(((real->num)->A)#((real->num)->A)->bool)`
      (X_CHOOSE_THEN `q:(S)layout#(idx->(((real->num)->A)#((real->num)->A)->bool))->real`
        STRIP_ASSUME_TAC))) THEN
  MP_TAC(ISPECL [`k:A ring`; `l:(((real->num)->A)#((real->num)->A)->bool) ring`;
                 `sg:A->(((real->num)->A)#((real->num)->A)->bool)`; `(:S)`;
                 `p:(S)layout#(idx->A)->real`;
                 `q:(S)layout#(idx->(((real->num)->A)#((real->num)->A)->bool))->real`;
                 `{i:num | i < 3}`; `a:num->S`]
    RH_TENSOR_RATE_PRICE_LIFT_WIDTH) THEN
  MAP_EVERY (fun (u,v) ->
    MP_TAC(ISPECL [`k:A ring`; `l:(((real->num)->A)#((real->num)->A)->bool) ring`;
                   `sg:A->(((real->num)->A)#((real->num)->A)->bool)`; `(:S)`;
                   `p:(S)layout#(idx->A)->real`;
                   `q:(S)layout#(idx->(((real->num)->A)#((real->num)->A)->bool))->real`;
                   u; v] RH_TENSOR_RATE_PRICE_LIFT_D))
   [`(a:num->S) 0`,`(a:num->S) 1`; `(a:num->S) 1`,`(a:num->S) 2`;
    `(a:num->S) 2`,`(a:num->S) 0`] THEN
  ASM_SMT_TAC[FINITE_NUMSEG_LT; RH_TENSOR_RATE_TRIPLE_TRI;
    rh_tensor_rate_price_lift]);;
