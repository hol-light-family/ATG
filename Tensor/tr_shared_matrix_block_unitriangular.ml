(* ========================================================================= *)
(* Upper block-unitriangular matrices: square matrices that agree with the   *)
(* identity off the strict region of a block order, the block depth of an    *)
(* index, determinant 1 and the inverse.                                     *)
(*                                                                           *)
(* Encoding.                                                                 *)
(* - Matrices are those of Library/rmatrix.ml: a square matrix over the      *)
(*   finite index set s:K->bool is m:K->K->A; the theorems assume its        *)
(*   entries on s in the carrier instead of m IN rmatrix r s s, so that they *)
(*   apply to submatrices directly.                                          *)
(* - The block order is a strict relation rel:K->K->bool on indices: for a   *)
(*   block function b into an order, rel i j stands for b i < b j (the       *)
(*   reversed order is the reversed relation, the order of b o f the         *)
(*   relation of f i and f j). The theorems that need the order assume the   *)
(*   predicate tr_matrix_block_order s rel: rel is irreflexive and           *)
(*   transitive on s. TR_MATRIX_BLOCK_ORDER_REAL gives it for real block     *)
(*   functions.                                                              *)
(* - Block-unitriangular is tr_matrix_block_unitriangular r s m rel, the     *)
(*   block depth of i is tr_matrix_block_depth s rel i, the number of j in s *)
(*   with rel j i.                                                           *)
(* - That m is a unit is ring_unit r (ring_det r s m), and its inverse is    *)
(*   rmatrix_inv r s m, the cofactor inverse; the products are               *)
(*   rmatrix_mul r s s s.                                                    *)
(* Priority: num, block depths are natural numbers.                          *)
(* ========================================================================= *)
(* Pruned for this repository: 10 of the 20 theorems of this file are kept.  *)

type_invention_error := false;;
needs "Tensor/lib_prelude.ml";;
prioritize_real();;
prioritize_complex();;
prioritize_num();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* Block orders, unitriangular matrices, block depth.                        *)
(* ------------------------------------------------------------------------- *)

let tr_matrix_block_order = new_definition
 `tr_matrix_block_order (s:K->bool) (rel:K->K->bool) <=>
        (!i. i IN s ==> ~rel i i) /\
        (!i j k. i IN s /\ j IN s /\ k IN s /\ rel i j /\ rel j k
                 ==> rel i k)`;;

let TR_MATRIX_BLOCK_ORDER_REAL = prove
 (`!(s:K->bool) (b:K->real). tr_matrix_block_order s (\i j. b i < b j)`,
  REWRITE_TAC[tr_matrix_block_order; REAL_LT_REFL] THEN
  MESON_TAC[REAL_LT_TRANS]);;

let tr_matrix_block_unitriangular = new_definition
 `tr_matrix_block_unitriangular (r:A ring) (s:K->bool) (m:K->K->A)
                                (rel:K->K->bool) <=>
        !i j. i IN s /\ j IN s /\ ~rel i j
              ==> m i j = if i = j then ring_1 r else ring_0 r`;;

let tr_matrix_block_depth = new_definition
 `tr_matrix_block_depth (s:K->bool) (rel:K->K->bool) (i:K) =
        CARD {j | j IN s /\ rel j i}`;;

(* ------------------------------------------------------------------------- *)
(* Block depth.                                                              *)
(* ------------------------------------------------------------------------- *)

let TR_MATRIX_BLOCK_DEPTH_LT = prove
 (`!(s:K->bool) (rel:K->K->bool) i j.
        FINITE s /\ tr_matrix_block_order s rel /\
        i IN s /\ j IN s /\ rel i j
        ==> tr_matrix_block_depth s rel i < tr_matrix_block_depth s rel j`,
  REWRITE_TAC[tr_matrix_block_order; tr_matrix_block_depth] THEN
  REPEAT STRIP_TAC THEN MATCH_MP_TAC CARD_PSUBSET THEN
  ASM_SIMP_TAC[FINITE_RESTRICT] THEN
  REWRITE_TAC[PSUBSET_ALT; SUBSET; IN_ELIM_THM] THEN ASM_MESON_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Unitriangular matrices.                                                   *)
(* ------------------------------------------------------------------------- *)

let TR_MATRIX_BLOCK_PERMUTES_I = prove
 (`!(s:K->bool) (rel:K->K->bool) p.
        FINITE s /\ tr_matrix_block_order s rel /\ p permutes s /\
        (!i. i IN s ==> p i = i \/ rel i (p i))
        ==> p = I`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[FUN_EQ_THM; I_THM] THEN
  X_GEN_TAC `i0:K` THEN ASM_CASES_TAC `(p:K->K) i0 = i0` THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `(i0:K) IN s` ASSUME_TAC THENL
   [ASM_SMT_TAC[permutes]; ALL_TAC] THEN
  MP_TAC(ISPECL [`tr_matrix_block_depth (s:K->bool) rel`;
                 `tr_matrix_block_depth (s:K->bool) rel o (p:K->K)`;
                 `s:K->bool`] NSUM_LT) THEN
  ASM_REWRITE_TAC[o_THM; NOT_IMP] THEN CONJ_TAC THENL
   [CONJ_TAC THENL
     [ASM_SMT_TAC[TR_MATRIX_BLOCK_DEPTH_LT;
       PERMUTES_IN_IMAGE];
      EXISTS_TAC `i0:K` THEN ASM_SMT_TAC[TR_MATRIX_BLOCK_DEPTH_LT;
        PERMUTES_IN_IMAGE]];
    ASM_SMT_TAC[NSUM_PERMUTE]]);;

let TR_MATRIX_BLOCK_UNITRIANGULAR_DET = prove
 (`!(r:A ring) (s:K->bool) (m:K->K->A) (rel:K->K->bool).
        FINITE s /\ tr_matrix_block_order s rel /\
        (!i j. i IN s /\ j IN s ==> m i j IN ring_carrier r) /\
        tr_matrix_block_unitriangular r s m rel
        ==> ring_det r s m = ring_1 r`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[ring_det] THEN
  TRANS_TAC EQ_TRANS
   `ring_sum (r:A ring) {p | p permutes (s:K->bool)}
      (\p. if p = I then ring_1 r else ring_0 r)` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `p:K->K` THEN
    REWRITE_TAC[IN_ELIM_THM] THEN DISCH_TAC THEN
    COND_CASES_TAC THEN ASM_REWRITE_TAC[RING_SIGN_I; I_THM] THENL
     [ASM_SMT_TAC[RING_MUL_LID; RING_PRODUCT; RING_PRODUCT_EQ_1;
       tr_matrix_block_unitriangular; tr_matrix_block_order];
      ALL_TAC] THEN
    SUBGOAL_THEN `?i:K. i IN s /\ ~(p i = i) /\ ~rel i (p i)`
    STRIP_ASSUME_TAC THENL
     [ASM_SMT_TAC[TR_MATRIX_BLOCK_PERMUTES_I]; ALL_TAC] THEN
    SUBGOAL_THEN `ring_product r s (\i. (m:K->K->A) i (p i)) = ring_0 r`
    SUBST1_TAC THENL
     [MATCH_MP_TAC RING_PRODUCT_ZERO THEN EXISTS_TAC `i:K` THEN
      ASM_SMT_TAC[tr_matrix_block_unitriangular; PERMUTES_IN_IMAGE];
      SIMP_TAC[RING_MUL_RZERO; RING_SIGN]];
    REWRITE_TAC[RING_SUM_DELTA; IN_ELIM_THM; PERMUTES_I; RING_1]]);;

let TR_MATRIX_BLOCK_UNITRIANGULAR_IS_UNIT = prove
 (`!(r:A ring) (s:K->bool) (m:K->K->A) (rel:K->K->bool).
        FINITE s /\ tr_matrix_block_order s rel /\
        (!i j. i IN s /\ j IN s ==> m i j IN ring_carrier r) /\
        tr_matrix_block_unitriangular r s m rel
        ==> ring_unit r (ring_det r s m)`,
  SMT_TAC[TR_MATRIX_BLOCK_UNITRIANGULAR_DET; RING_UNIT_1]);;

let TR_MATRIX_BLOCK_RMATRIX_INV = prove
 (`!(r:A ring) (s:K->bool) (m:K->K->A).
        FINITE s /\ (!i j. i IN s /\ j IN s ==> m i j IN ring_carrier r) /\
        ring_unit r (ring_det r s m)
        ==> rmatrix_mul r s s s (rmatrix_inv r s m) m = rmatrix_1 r s /\
            rmatrix_mul r s s s m (rmatrix_inv r s m) = rmatrix_1 r s`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ABBREV_TAC `mm = RESTRICTION s (\i. RESTRICTION s ((m:K->K->A) i))` THEN
  SUBGOAL_THEN `!i j. i IN s /\ j IN s ==> (mm:K->K->A) i j = m i j`
  ASSUME_TAC THENL
   [EXPAND_TAC "mm" THEN SIMP_TAC[RESTRICTION]; ALL_TAC] THEN
  SUBGOAL_THEN `(mm:K->K->A) IN rmatrix r s s` ASSUME_TAC THENL
   [EXPAND_TAC "mm" THEN
    REWRITE_TAC[IN_RMATRIX; EXTENSIONAL; IN_ELIM_THM; RESTRICTION] THEN
    SIMP_TAC[RESTRICTION] THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_det r s (mm:K->K->A) = ring_det r s m` ASSUME_TAC THENL
   [MATCH_MP_TAC RING_DET_EQ THEN ASM_SIMP_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `rmatrix_inv r s (mm:K->K->A) = rmatrix_inv r s m`
  ASSUME_TAC THENL
   [ASM_REWRITE_TAC[rmatrix_inv] THEN
    REPEAT(AP_TERM_TAC THEN ABS_TAC) THEN AP_TERM_TAC THEN
    MATCH_MP_TAC RING_COFACTOR_EQ THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `s:K->bool`; `mm:K->K->A`] RMATRIX_MUL_LINV) THEN
  MP_TAC(ISPECL [`r:A ring`; `s:K->bool`; `mm:K->K->A`] RMATRIX_MUL_RINV) THEN
  ASM_REWRITE_TAC[] THEN REPEAT DISCH_TAC THEN
  CONJ_TAC THEN MATCH_MP_TAC RMATRIX_EQ THEN
  MAP_EVERY EXISTS_TAC [`r:A ring`; `s:K->bool`; `s:K->bool`] THEN
  REWRITE_TAC[RMATRIX_MUL; RMATRIX_1] THEN
  MAP_EVERY X_GEN_TAC [`i:K`; `j:K`] THEN STRIP_TAC THENL
   [UNDISCH_TAC
     `rmatrix_mul r s s s (rmatrix_inv r s (m:K->K->A)) mm = rmatrix_1 r s`;
    UNDISCH_TAC
     `rmatrix_mul r s s s (mm:K->K->A) (rmatrix_inv r s m) = rmatrix_1 r s`]
  THEN DISCH_THEN(MP_TAC o C AP_THM `j:K` o C AP_THM `i:K`) THEN
  ASM_SMT_TAC[RMATRIX_MUL_COMPONENT; RING_SUM_EQ]);;

let TR_MATRIX_BLOCK_UNITRIANGULAR_MUL_INV = prove
 (`!(r:A ring) (s:K->bool) (m:K->K->A) (rel:K->K->bool).
        FINITE s /\ tr_matrix_block_order s rel /\
        (!i j. i IN s /\ j IN s ==> m i j IN ring_carrier r) /\
        tr_matrix_block_unitriangular r s m rel
        ==> rmatrix_mul r s s s m (rmatrix_inv r s m) = rmatrix_1 r s`,
  ASM_SMT_TAC[TR_MATRIX_BLOCK_UNITRIANGULAR_IS_UNIT;
    TR_MATRIX_BLOCK_RMATRIX_INV]);;
