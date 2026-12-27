(* ========================================================================= *)
(* Support file of the calibration files: matrices indexed by sums and       *)
(* products of index sets (sets of idx codes): the block matrix, the         *)
(* Kronecker product, their entries and their determinants, and a pair read  *)
(* as a vector on the two codes Ixn 0, Ixn 1.                                *)
(*                                                                           *)
(*   beal_cal_mat_vec2 (a,b) j         the value at the code j (Ixn 0 or     *)
(*                                     Ixn 1) of a vector kept as a pair     *)
(*   beal_cal_mat_from_blocks a b c d  the block matrix, on ixsum X Y        *)
(*   beal_cal_mat_kron r a b           the Kronecker product, on ixprod X Y  *)
(*   BEAL_CAL_MAT_FROM_BLOCKS          the entries of the block matrix       *)
(*   BEAL_CAL_MAT_KRON                 the entries of the Kronecker product  *)
(*   BEAL_CAL_MAT_FROM_BLOCKS_DET      the determinant of a block upper      *)
(*                                     triangular matrix                     *)
(*   BEAL_CAL_MAT_KRON_DET             the determinant of a Kronecker        *)
(*                                     product                               *)
(*   BEAL_CAL_RING_SUM_IXSUM           a ring sum over ixsum X Y is the sum  *)
(*                                     of the sums over the two blocks       *)
(*   BEAL_CAL_RING_SUM_UNIT_ROW        a row of the unit matrix against a    *)
(*                                     vector                                *)
(*   BEAL_CAL_MAT_NORMALIZE            a matrix that is a function on the    *)
(*                                     index set agrees there with a         *)
(*                                     normalized matrix of the same         *)
(*                                     determinant and inverse               *)
(*                                                                           *)
(* Encoding.                                                                 *)
(* - A matrix over a ring r indexed by finite index sets is a function       *)
(*   a:idx->idx->R on the index sets (sets of idx codes), NOT normalized     *)
(*   (the convention of Beal/beal_packet.ml for the argument B of            *)
(*   beal_packet_taps and of Beal/beal_width_laws.ml): statements constrain  *)
(*   it on the index sets, and two functions that agree there stand for the  *)
(*   same matrix. The unit matrix is written out,                            *)
(*   (\i j. if i = j then ring_1 r else ring_0 r) (the form of RING_DET_I),  *)
(*   the zero matrix is (\i j. ring_0 r), the determinant is                 *)
(*   ring_det r X a (Library/ring_det.ml), and that a is invertible is       *)
(*   ring_unit r (ring_det r X a) (the convention of                         *)
(*   Beal/beal_width_laws.ml).                                               *)
(* - The sum of two index sets is ixsum X Y with ixinl, ixinr, the product   *)
(*   is ixprod X Y with ixpair, ixfst, ixsnd (Tensor/tr_basic.ml). The index *)
(*   set with two elements is ixnums 2 (codes Ixn 0, Ixn 1); a vector on it  *)
(*   that is kept as a pair (the rows of beal_spectral_input_l, the rows of  *)
(*   a flag) is read at a code by beal_cal_mat_vec2.                         *)
(* - The block matrix is defined for all codes by ixcase (junk outside the   *)
(*   index set ixsum X Y); the Kronecker product reads the two components of *)
(*   a code by ixfst, ixsnd (junk outside ixprod X Y). The Kronecker product *)
(*   of a matrix with the unit matrix written out is, after beta reduction,  *)
(*   the term of Beal/beal_width_laws.ml (the slice conditions of            *)
(*   beal_width_api).                                                        *)
(* The two determinant statements are proved from RING_DET_BLOCK_TRIANGULAR, *)
(* RING_DET_KRONECKER and RING_DET_REINDEX of Library/ring_det.ml.           *)
(* Inputs: the preludes (Tensor/tr_basic.ml, Library/ring_det.ml).           *)
(* Used in Beal/beal_calibration_move.ml and the calibration files above it, *)
(* in Beal/beal_calibration_tree_frame.ml (Kronecker products of frames) and *)
(* in Beal/beal_calibration_sweep_setup.ml (BEAL_CAL_MAT_NORMALIZE).         *)
(* Arithmetic priority: real.                                                *)
(* ========================================================================= *)

type_invention_error := false;;
needs "Beal/pbeal_prelude.ml";;
needs "Beal/beal_prelude.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* The definitions.                                                          *)
(* ------------------------------------------------------------------------- *)

(* The value at the code j (Ixn 0 or Ixn 1) of a vector that is kept as the  *)
(* pair of its two components                                                *)
let beal_cal_mat_vec2 = new_definition
 `beal_cal_mat_vec2 (p:R#R) (j:idx) = if j = Ixn 0 then FST p else SND p`;;

(* The block matrix of a, b, c, d, on ixsum X Y *)
let beal_cal_mat_from_blocks = new_definition
 `beal_cal_mat_from_blocks (a:idx->idx->R) (b:idx->idx->R)
                           (c:idx->idx->R) (d:idx->idx->R) =
    ixcase (\i. ixcase (a i) (b i)) (\i. ixcase (c i) (d i))`;;

(* The Kronecker product of a and b, on ixprod X Y *)
let beal_cal_mat_kron = new_definition
 `beal_cal_mat_kron (r:R ring) (a:idx->idx->R) (b:idx->idx->R) =
    \x y. ring_mul r (a (ixfst x) (ixfst y)) (b (ixsnd x) (ixsnd y))`;;

(* ------------------------------------------------------------------------- *)
(* The entries.                                                              *)
(* ------------------------------------------------------------------------- *)

(* The two components of a pair read as a vector on the codes Ixn 0, Ixn 1 *)
let BEAL_CAL_MAT_VEC2 = prove
 (`!(a:R) b. beal_cal_mat_vec2 (a,b) (Ixn 0) = a /\
             beal_cal_mat_vec2 (a,b) (Ixn 1) = b`,
  ASM_SMT_TAC[beal_cal_mat_vec2]);;

(* The entries of the block matrix *)
let BEAL_CAL_MAT_FROM_BLOCKS = prove
 (`!(a:idx->idx->R) b c d i j.
        beal_cal_mat_from_blocks a b c d (ixinl i) (ixinl j) = a i j /\
        beal_cal_mat_from_blocks a b c d (ixinl i) (ixinr j) = b i j /\
        beal_cal_mat_from_blocks a b c d (ixinr i) (ixinl j) = c i j /\
        beal_cal_mat_from_blocks a b c d (ixinr i) (ixinr j) = d i j`,
  REWRITE_TAC[beal_cal_mat_from_blocks; TR_BASIC_IXCASE]);;

(* The entries of the Kronecker product *)
let BEAL_CAL_MAT_KRON = prove
 (`!(r:R ring) a b i i' j j'.
        beal_cal_mat_kron r a b (ixpair i i') (ixpair j j') =
        ring_mul r (a i j) (b i' j')`,
  REWRITE_TAC[beal_cal_mat_kron; TR_BASIC_IXPAIR]);;

(* ------------------------------------------------------------------------- *)
(* The determinants.                                                         *)
(* ------------------------------------------------------------------------- *)

(* The determinant of a block upper triangular matrix (the block c vanishes  *)
(* on Y x X)                                                                 *)
let BEAL_CAL_MAT_FROM_BLOCKS_DET = prove
 (`!(r:R ring) X Y a b c d.
        FINITE X /\ FINITE Y /\
        (!i j. i IN X /\ j IN X ==> a i j IN ring_carrier r) /\
        (!i j. i IN X /\ j IN Y ==> b i j IN ring_carrier r) /\
        (!i j. i IN Y /\ j IN X ==> c i j = ring_0 r) /\
        (!i j. i IN Y /\ j IN Y ==> d i j IN ring_carrier r)
        ==> ring_det r (ixsum X Y) (beal_cal_mat_from_blocks a b c d) =
            ring_mul r (ring_det r X a) (ring_det r Y d)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`r:R ring`; `IMAGE ixinr (Y:idx->bool)`; `IMAGE ixinl (X:idx->bool)`;
    `beal_cal_mat_from_blocks (a:idx->idx->R) b c d`]
   RING_DET_BLOCK_TRIANGULAR) THEN
  ASM_SIMP_TAC[FINITE_IMAGE] THEN ANTS_TAC THENL
   [REWRITE_TAC[DISJOINT; EXTENSION; IN_INTER; NOT_IN_EMPTY; IN_IMAGE;
                IN_UNION] THEN
    ASM_SMT_TAC[TR_BASIC_IXSUM_INJ; BEAL_CAL_MAT_FROM_BLOCKS; RING_0];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ixsum (X:idx->bool) Y = IMAGE ixinr Y UNION IMAGE ixinl X`
  SUBST1_TAC THENL
   [REWRITE_TAC[ixsum] THEN MATCH_ACCEPT_TAC UNION_COMM; ALL_TAC] THEN
  DISCH_THEN SUBST1_TAC THEN
  ASM_SIMP_TAC[RING_DET_REINDEX; TR_BASIC_IXSUM_INJ; BEAL_CAL_MAT_FROM_BLOCKS;
    ETA_AX] THEN MATCH_MP_TAC RING_MUL_SYM THEN
  REWRITE_TAC[RING_DET]);;

let BEAL_CAL_MAT_KRON_DET = prove
 (`!(r:R ring) X Y a b.
        FINITE X /\ FINITE Y /\
        (!i j. i IN X /\ j IN X ==> a i j IN ring_carrier r) /\
        (!i j. i IN Y /\ j IN Y ==> b i j IN ring_carrier r)
        ==> ring_det r (ixprod X Y) (beal_cal_mat_kron r a b) =
            ring_mul r (ring_pow r (ring_det r X a) (CARD Y))
                       (ring_pow r (ring_det r Y b) (CARD X))`,
  REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[GSYM RING_DET_KRONECKER] THEN
  SUBGOAL_THEN
   `ixprod X Y = IMAGE (\p. ixpair (FST p) (SND p)) (X CROSS Y)`
  SUBST1_TAC THENL
   [REWRITE_TAC[ixprod; EXTENSION; IN_IMAGE; IN_ELIM_THM; EXISTS_PAIR_THM;
                IN_CROSS] THEN MESON_TAC[];
    ALL_TAC] THEN
  ASM_SIMP_TAC[RING_DET_REINDEX; FINITE_CROSS; FORALL_PAIR_THM;
    TR_BASIC_IXPAIR; beal_cal_mat_kron]);;

(* ------------------------------------------------------------------------- *)
(* Ring sums over the index sets.                                            *)
(* ------------------------------------------------------------------------- *)

(* A ring sum over a sum of index sets splits into the two blocks *)
let BEAL_CAL_RING_SUM_IXSUM = prove
 (`!(r:R ring) X Y (f:idx->R).
        FINITE X /\ FINITE Y
        ==> ring_sum r (ixsum X Y) f =
            ring_add r (ring_sum r X (\x. f (ixinl x)))
                       (ring_sum r Y (\y. f (ixinr y)))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[ixsum] THEN
  W(MP_TAC o PART_MATCH (lhand o rand) RING_SUM_UNION o lhand o snd) THEN
  ASM_SMT_TAC[FINITE_IMAGE; DISJOINT; IN_IMAGE; TR_BASIC_IXSUM_INJ;
    RING_SUM_IMAGE; o_DEF]);;

(* A row of the unit matrix against an integral vector *)
let BEAL_CAL_RING_SUM_UNIT_ROW = prove
 (`!(r:R ring) X (v:idx->R) i.
        i IN X /\ (!j. j IN X ==> v j IN ring_carrier r)
        ==> ring_sum r X
              (\j. ring_mul r (if i = j then ring_1 r else ring_0 r) (v j)) =
            v i`,
  REPEAT STRIP_TAC THEN
  TRANS_TAC EQ_TRANS
   `ring_sum (r:R ring) X
      (\j:idx. if j = i then (v:idx->R) i else ring_0 r)` THEN
  CONJ_TAC THENL
   [ASM_SMT_TAC[RING_SUM_EQ; RING_MUL_LID; RING_MUL_LZERO];
    ASM_SIMP_TAC[RING_SUM_DELTA]]);;

(* ------------------------------------------------------------------------- *)
(* A matrix that is a function on the index set.                             *)
(* ------------------------------------------------------------------------- *)

(* It agrees on the index set with a normalized matrix, which has the same   *)
(* determinant and the same inverse (for index sets of any type)             *)
let BEAL_CAL_MAT_NORMALIZE = prove
 (`!(r:R ring) (X:K->bool) (M:K->K->R).
        (!a b. a IN X /\ b IN X ==> M a b IN ring_carrier r)
        ==> ?M'. M' IN rmatrix r X X /\
                 (!a b. a IN X /\ b IN X ==> M' a b = M a b) /\
                 ring_det r X M' = ring_det r X M /\
                 rmatrix_inv r X M' = rmatrix_inv r X M`,
  REPEAT STRIP_TAC THEN
  ABBREV_TAC
   `M' = RESTRICTION X (\i. RESTRICTION X (\j. (M:K->K->R) i j))` THEN
  EXISTS_TAC `M':K->K->R` THEN
  SUBGOAL_THEN `!a b. a IN X /\ b IN X ==> (M':K->K->R) a b = M a b`
  ASSUME_TAC THENL
   [EXPAND_TAC "M'" THEN SIMP_TAC[RMATRIX_RESTRICTION_COMPONENT]; ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_det r X (M':K->K->R) = ring_det r X M /\
    (!i j. ring_cofactor r X (M':K->K->R) i j = ring_cofactor r X M i j)`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[RING_DET_EQ; RING_COFACTOR_EQ]; ALL_TAC] THEN
  ASM_REWRITE_TAC[rmatrix_inv] THEN EXPAND_TAC "M'" THEN
  ASM_REWRITE_TAC[RMATRIX_RESTRICTION]);;

type_invention_error := false;;
