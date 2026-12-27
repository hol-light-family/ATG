(* ========================================================================= *)
(* Polynomial growth of products of block-unitriangular matrices: if each    *)
(* of l factors has entries of norm at most B, the entries of the product    *)
(* have norm at most (1 + l (CARD s) B) to the power CARD s                  *)
(* (TR_MATRIX_ENTRY_NORM_PROD_LE).                                           *)
(*                                                                           *)
(* Encoding.                                                                 *)
(* - Matrices, block orders and unitriangularity as in                       *)
(*   Tensor/tr_shared_matrix_block_unitriangular.ml (the block order is the  *)
(*   relation rel with tr_matrix_block_order s rel).                         *)
(* - The norm is a function nm:A->real on the ring r with the explicit       *)
(*   hypotheses: nonnegative, nm 0 = 0, nm 1 = 1, subadditive and            *)
(*   submultiplicative on the carrier. ABC/abc_transport_box_dilation.ml     *)
(*   uses the theorem with real_ring and abs.                                *)
(* - The list l of matrices is a HOL list; its product is                    *)
(*   ITLIST (rmatrix_mul r s s s) l (rmatrix_1 r s), the length LENGTH l,    *)
(*   and the conditions on the members are stated with ALL.                  *)
(* Priority: real, the bounds are real.                                      *)
(* ========================================================================= *)

type_invention_error := false;;
needs "Tensor/tr_shared_matrix_block_unitriangular.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

let TR_MATRIX_GROWTH_NORM_RING_SUM_LE = prove
 (`!(r:A ring) (nm:A->real) (k:I->bool) f.
        nm (ring_0 r) = &0 /\
        (!x y. x IN ring_carrier r /\ y IN ring_carrier r
               ==> nm (ring_add r x y) <= nm x + nm y) /\
        FINITE k /\ (!i. i IN k ==> f i IN ring_carrier r)
        ==> nm (ring_sum r k f) <= sum k (\i. nm (f i))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  UNDISCH_TAC `!i. i IN k ==> (f:I->A) i IN ring_carrier r` THEN
  SPEC_TAC(`f:I->A`, `f:I->A`) THEN
  UNDISCH_TAC `FINITE (k:I->bool)` THEN SPEC_TAC(`k:I->bool`, `k:I->bool`) THEN
  MATCH_MP_TAC FINITE_INDUCT_STRONG THEN
  ASM_SMT_TAC[RING_SUM_CLAUSES; SUM_CLAUSES; RING_SUM]);;

let TR_MATRIX_GROWTH_ITLIST_IN_RMATRIX = prove
 (`!(r:A ring) (s:K->bool) l.
        ITLIST (rmatrix_mul r s s s) l (rmatrix_1 r s) IN rmatrix r s s`,
  GEN_TAC THEN GEN_TAC THEN LIST_INDUCT_TAC THEN
  REWRITE_TAC[ITLIST; RMATRIX_1; RMATRIX_MUL]);;

let TR_MATRIX_GROWTH_DUAL_DEPTH_LT = prove
 (`!(s:K->bool) (rel:K->K->bool) i k.
        FINITE s /\ tr_matrix_block_order s rel /\
        i IN s /\ k IN s /\ rel i k
        ==> CARD {j | j IN s /\ rel k j} < CARD {j | j IN s /\ rel i j}`,
  REWRITE_TAC[tr_matrix_block_order] THEN
  REPEAT STRIP_TAC THEN MATCH_MP_TAC CARD_PSUBSET THEN
  ASM_SIMP_TAC[FINITE_RESTRICT] THEN
  REWRITE_TAC[PSUBSET_ALT; SUBSET; IN_ELIM_THM] THEN ASM_MESON_TAC[]);;

let TR_MATRIX_GROWTH_ARITH = prove
 (`!x c a b d.
        &1 <= x /\ &0 <= c /\ a <= x pow (d + 1) /\ b <= c * x pow d
        ==> a + b <= (x + c) pow (d + 1)`,
  REWRITE_TAC[REAL_POW_ADD; REAL_POW_1] THEN REPEAT STRIP_TAC THEN
  TRANS_TAC REAL_LE_TRANS `x pow d * (x + c)` THEN CONJ_TAC THENL
   [ASM_REAL_ARITH_TAC;
    MATCH_MP_TAC REAL_LE_RMUL THEN CONJ_TAC THENL
     [MATCH_MP_TAC REAL_POW_LE2 THEN ASM_REAL_ARITH_TAC;
      ASM_REAL_ARITH_TAC]]);;

let TR_MATRIX_GROWTH_INDUCT = prove
 (`!(r:A ring) (nm:A->real) (s:K->bool) (rel:K->K->bool) (B:real) l.
        FINITE s /\ tr_matrix_block_order s rel /\
        (!x. x IN ring_carrier r ==> &0 <= nm x) /\
        nm (ring_0 r) = &0 /\ nm (ring_1 r) = &1 /\
        (!x y. x IN ring_carrier r /\ y IN ring_carrier r
               ==> nm (ring_add r x y) <= nm x + nm y) /\
        (!x y. x IN ring_carrier r /\ y IN ring_carrier r
               ==> nm (ring_mul r x y) <= nm x * nm y) /\
        &0 <= B /\
        ALL (\a. (!x y. x IN s /\ y IN s ==> a x y IN ring_carrier r) /\
                 tr_matrix_block_unitriangular r s a rel /\
                 (!x y. x IN s /\ y IN s ==> nm (a x y) <= B)) l
        ==> !i j. i IN s /\ j IN s
                  ==> nm (ITLIST (rmatrix_mul r s s s) l (rmatrix_1 r s) i j) <=
                      (&1 + &(LENGTH l) * (&(CARD s) * B)) pow
                      (CARD {k | k IN s /\ rel i k} + 1)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [tr_matrix_block_order]) THEN
  UNDISCH_TAC
   `ALL (\a. (!x y. x IN s /\ y IN s ==> a x y IN ring_carrier r) /\
             tr_matrix_block_unitriangular r s a rel /\
             (!x y. x IN s /\ y IN s ==> (nm:A->real) (a x y) <= B))
        (l:(K->K->A)list)` THEN
  SPEC_TAC(`l:(K->K->A)list`, `l:(K->K->A)list`) THEN
  LIST_INDUCT_TAC THEN REWRITE_TAC[ALL; ITLIST; LENGTH] THENL
   [ASM_SMT_TAC[RMATRIX_1_COMPONENT; REAL_POW_ONE];
    ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 STRIP_ASSUME_TAC MP_TAC) THEN
  FIRST_X_ASSUM(fun ih -> DISCH_THEN(ASSUME_TAC o MATCH_MP ih)) THEN
  ASSUME_TAC(ISPECL [`r:A ring`; `s:K->bool`; `t:(K->K->A)list`]
    TR_MATRIX_GROWTH_ITLIST_IN_RMATRIX) THEN
  ABBREV_TAC `Q = ITLIST (rmatrix_mul r s s s) t (rmatrix_1 (r:A ring)
    (s:K->bool))` THEN
  MAP_EVERY X_GEN_TAC [`i:K`; `j:K`] THEN STRIP_TAC THEN
  REWRITE_TAC[GSYM REAL_OF_NUM_SUC;
              REAL_ARITH `&1 + (n + &1) * c = (&1 + n * c) + c`] THEN
  ABBREV_TAC `X = &1 + &(LENGTH(t:(K->K->A)list)) * &(CARD(s:K->bool)) * B` THEN
  SUBGOAL_THEN `!x y. x IN s /\ y IN s ==> (Q:K->K->A) x y IN ring_carrier r`
  ASSUME_TAC THENL [ASM_SMT_TAC[RMATRIX_ENTRY]; ALL_TAC] THEN
  SUBGOAL_THEN
   `rmatrix_mul r s s s h Q i j =
    ring_add r ((Q:K->K->A) i j)
      (ring_sum r (s DELETE i) (\k. ring_mul r ((h:K->K->A) i k) (Q k j)))`
  SUBST1_TAC THENL
   [ASM_SIMP_TAC[RMATRIX_MUL_COMPONENT] THEN
    GEN_REWRITE_TAC (LAND_CONV o RATOR_CONV o RAND_CONV)
     [MATCH_MP (SET_RULE `(x:K) IN s ==> s = x INSERT (s DELETE x)`)
               (ASSUME `(i:K) IN s`)] THEN
    ASM_SMT_TAC[RING_SUM_CLAUSES; FINITE_DELETE; tr_matrix_block_unitriangular;
      RING_MUL_LID];
    ALL_TAC] THEN
  TRANS_TAC REAL_LE_TRANS
   `(nm:A->real) ((Q:K->K->A) i j) +
    nm (ring_sum r (s DELETE i) (\k. ring_mul r ((h:K->K->A) i k) (Q k j)))` THEN
  CONJ_TAC THENL [ASM_SIMP_TAC[RING_SUM]; ALL_TAC] THEN
  MATCH_MP_TAC TR_MATRIX_GROWTH_ARITH THEN
  SUBGOAL_THEN `&0 <= &(CARD(s:K->bool)) * B` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_LE_MUL THEN ASM_REWRITE_TAC[REAL_POS]; ALL_TAC] THEN
  SUBGOAL_THEN `&1 <= X` ASSUME_TAC THENL
   [EXPAND_TAC "X" THEN ASM_SMT_TAC[REAL_LE_MUL]; ALL_TAC] THEN
  ASM_SIMP_TAC[] THEN
  TRANS_TAC REAL_LE_TRANS
   `sum (s DELETE i) (\k. (nm:A->real) (ring_mul r ((h:K->K->A) i k)
                                         ((Q:K->K->A) k (j:K))))` THEN
  CONJ_TAC THENL
   [MP_TAC(ISPECL [`r:A ring`; `nm:A->real`; `s DELETE (i:K)`;
                   `\k. ring_mul r ((h:K->K->A) i k) ((Q:K->K->A) k (j:K))`]
      TR_MATRIX_GROWTH_NORM_RING_SUM_LE) THEN
    REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
    ASM_SIMP_TAC[FINITE_DELETE; IN_DELETE; RING_MUL];
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 <= X pow CARD {k | k IN s /\ (rel:K->K->bool) i k}`
  ASSUME_TAC THENL [MATCH_MP_TAC REAL_POW_LE THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  TRANS_TAC REAL_LE_TRANS
   `sum (s DELETE i) (\k:K. B * X pow CARD {k | k IN s /\ (rel:K->K->bool) i k})`
     THEN
  CONJ_TAC THENL
   [ALL_TAC;
    ASM_SIMP_TAC[SUM_CONST; FINITE_DELETE; CARD_DELETE] THEN
    ASM_SMT_TAC[REAL_LE_MUL]] THEN
  MATCH_MP_TAC SUM_LE THEN ASM_SIMP_TAC[FINITE_DELETE; IN_DELETE] THEN
  X_GEN_TAC `k:K` THEN STRIP_TAC THEN
  ASM_CASES_TAC `(rel:K->K->bool) i k` THENL
   [ALL_TAC;
    ASM_SMT_TAC[tr_matrix_block_unitriangular; REAL_LE_MUL]] THEN
  TRANS_TAC REAL_LE_TRANS
   `(nm:A->real) ((h:K->K->A) i k) * nm ((Q:K->K->A) k (j:K))` THEN
  CONJ_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  MATCH_MP_TAC REAL_LE_MUL2 THEN ASM_SIMP_TAC[] THEN
  TRANS_TAC REAL_LE_TRANS `X pow (CARD {j | j IN s /\ (rel:K->K->bool) k j} + 1)`
    THEN
  ASM_SIMP_TAC[] THEN MATCH_MP_TAC REAL_POW_MONO THEN ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[ARITH_RULE `a + 1 <= b <=> a < b`] THEN
  MATCH_MP_TAC TR_MATRIX_GROWTH_DUAL_DEPTH_LT THEN ASM_REWRITE_TAC[]);;

let TR_MATRIX_ENTRY_NORM_PROD_LE = prove
 (`!(r:A ring) (nm:A->real) (s:K->bool) (rel:K->K->bool)
    (l:(K->K->A)list) (B:real) i j.
        FINITE s /\ tr_matrix_block_order s rel /\
        (!x. x IN ring_carrier r ==> &0 <= nm x) /\
        nm (ring_0 r) = &0 /\ nm (ring_1 r) = &1 /\
        (!x y. x IN ring_carrier r /\ y IN ring_carrier r
               ==> nm (ring_add r x y) <= nm x + nm y) /\
        (!x y. x IN ring_carrier r /\ y IN ring_carrier r
               ==> nm (ring_mul r x y) <= nm x * nm y) /\
        &0 <= B /\
        ALL (\a. (!x y. x IN s /\ y IN s ==> a x y IN ring_carrier r) /\
                 tr_matrix_block_unitriangular r s a rel /\
                 (!x y. x IN s /\ y IN s ==> nm (a x y) <= B)) l /\
        i IN s /\ j IN s
        ==> nm (ITLIST (rmatrix_mul r s s s) l (rmatrix_1 r s) i j) <=
            (&1 + &(LENGTH l) * (&(CARD s) * B)) pow (CARD s)`,
  REPEAT STRIP_TAC THEN
  TRANS_TAC REAL_LE_TRANS
   `(&1 + &(LENGTH(l:(K->K->A)list)) * (&(CARD(s:K->bool)) * B)) pow
    (CARD {k | k IN s /\ (rel:K->K->bool) i k} + 1)` THEN
  CONJ_TAC THENL
   [MP_TAC(SPEC_ALL TR_MATRIX_GROWTH_INDUCT) THEN
    ASM_SMT_TAC[];
    MATCH_MP_TAC REAL_POW_MONO THEN CONJ_TAC THENL
     [ASM_SMT_TAC[REAL_LE_MUL];
      REWRITE_TAC[ARITH_RULE `a + 1 <= b <=> a < b`] THEN
      MATCH_MP_TAC CARD_PSUBSET THEN
      ASM_REWRITE_TAC[PSUBSET_ALT; SUBSET; IN_ELIM_THM] THEN
      CONJ_TAC THENL
       [MESON_TAC[];
        EXISTS_TAC `i:K` THEN ASM_SMT_TAC[tr_matrix_block_order]]]]);;
