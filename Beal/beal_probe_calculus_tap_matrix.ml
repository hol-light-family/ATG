(* ========================================================================= *)
(* The supply predicate beal_pc_world_has_tap_mod of sector taps under       *)
(* multiplication by a natural number (which scales the modulus too) and     *)
(* under multiplication of a vector of values by a matrix of integers of the *)
(* field; a unimodular matrix does not change the supply of the vector. The  *)
(* file lives in the directory of the probe calculus but is ABOVE its        *)
(* interface: only public constants beal_pc_...                              *)
(*                                                                           *)
(*   BEAL_PC_WORLD_HAS_TAP_MOD_NAT_CAST_MUL                                  *)
(*       the product of the value with a natural number n, at the modulus    *)
(*       m * n                                                               *)
(*   BEAL_PC_WORLD_HAS_TAP_MOD_MUL_VEC                                       *)
(*       the row a of the product of a matrix M and a vector x whose         *)
(*       components are supplied                                             *)
(*   BEAL_PC_WORLD_HAS_TAP_MOD_MUL_VEC_IFF                                   *)
(*       for a unimodular matrix M all rows of the product of M and x are    *)
(*       supplied if and only if all components of x are                     *)
(*   BEAL_PC_TAP_MATRIX_INV_MUL_VEC                                          *)
(*       over a ring r, a left inverse M' of the matrix M recovers a vector  *)
(*       from its image (the algebra of the proof of                         *)
(*       BEAL_PC_WORLD_HAS_TAP_MOD_MUL_VEC_IFF: matrices and a vector with   *)
(*       entries in the carrier on the finite index set J)                   *)
(*                                                                           *)
(* Encoding (Beal/beal_sector_tap_definitions.ml and                         *)
(* Beal/beal_sector_tap_basic.ml have the details of                         *)
(* beal_pc_world_has_tap_mod).                                               *)
(* - The field is k:K ring with field k; O_K is ring_carrier                 *)
(*   (ring_of_integers k), with the operations of k; the cast of a natural   *)
(*   number n into O_K is ring_of_num k n.                                   *)
(* - A matrix over O_K is a function M:C->B->K (C the type of the rows, B    *)
(*   the type of the columns), NOT normalized (the convention of             *)
(*   Beal/beal_calibration_support_matrix.ml and Beal/beal_width_laws.ml):   *)
(*   the index set of the columns is a finite set J:B->bool, and the         *)
(*   statements constrain the entries M a j for j IN J only. A vector value  *)
(*   is x:I->beal_pc_samples->B->K, used at j IN J only. The row a of the    *)
(*   product of M and x i w is                                               *)
(*   ring_sum k J (\j. ring_mul k (M a j) (x i w j)).                        *)
(* - That a square matrix M over O_K (index set J) is unimodular is          *)
(*   ring_unit (ring_of_integers k) (ring_det (ring_of_integers k) J M)      *)
(*   (Library/ring_det.ml; the convention of the two files named above).     *)
(*   RING_DET_UNIT_INVERSE gives the inverse matrix with entries in O_K.     *)
(* - beal_pc_world_has_tap_mod is NORMALIZED (it implies beal_pc_world L W   *)
(*   and the typing of its value): the rule of Beal/beal_sector_tap_basic.ml *)
(*   for the side hypotheses is followed.                                    *)
(* - BEAL_PC_WORLD_HAS_TAP_MOD_MUL_VEC: for an empty J the sum is zero, so   *)
(*   the world is a hypothesis (as in                                        *)
(*   BEAL_PC_WORLD_HAS_TAP_MOD_SUM). The entries M a j, j IN J,              *)
(*   are integers of k.                                                      *)
(* - BEAL_PC_WORLD_HAS_TAP_MOD_MUL_VEC_IFF: the typing of x (x i w j an      *)
(*   integer for j IN J) is a hypothesis, because the left side does not     *)
(*   give it; the world is a hypothesis (for J = {} both sides are true).    *)
(* Inputs: Beal/beal_sector_tap_basic.ml (it loads the definitions of sector *)
(* taps and the public laws of the probe calculus).                          *)
(* Proofs. BEAL_PC_WORLD_HAS_TAP_MOD_NAT_CAST_MUL from the projections of    *)
(* beal_pc_world_has_tap_mod (BEAL_PC_WORLD_HAS_TAP_MOD_WORLD, _TYPED, _VAL, *)
(* _FLOOR, _SEND) and BEAL_PC_WORLD_TYPED_MAP, BEAL_PC_WORLD_AT_MAP;         *)
(* BEAL_PC_WORLD_HAS_TAP_MOD_MUL_VEC from                                    *)
(* BEAL_PC_WORLD_HAS_TAP_MOD_SUM and _MUL_LEFT;                              *)
(* BEAL_PC_WORLD_HAS_TAP_MOD_MUL_VEC_IFF from _MUL_VEC at the inverse matrix *)
(* and BEAL_PC_WORLD_HAS_TAP_MOD_CONGR.                                      *)
(* Arithmetic priority: real.                                                *)
(* ========================================================================= *)

type_invention_error := false;;
needs "Beal/pbeal_prelude.ml";;
needs "Beal/beal_prelude.ml";;
needs "Beal/beal_sector_tap_basic.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* Multiplication by a natural number.                                       *)
(* ------------------------------------------------------------------------- *)

(* multiplication scaling the modulus too                                    *)
let BEAL_PC_WORLD_HAS_TAP_MOD_NAT_CAST_MUL = prove
 (`!(L:beal_series) (k:K ring) W c d (m:num) x (n:num).
        beal_pc_series L /\ field k /\
        beal_pc_world_has_tap_mod L k W c d m x
        ==> beal_pc_world_has_tap_mod L k W c d (m * n)
              (\i w. ring_mul k (ring_of_num k n) (x i w))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `ring_of_num (k:K ring) n IN ring_carrier (ring_of_integers k) /\
    ring_of_num (k:K ring) m IN ring_carrier (ring_of_integers k)`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[RING_OF_NUM; RING_OF_INTEGERS];
    ALL_TAC] THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_PC_WORLD_HAS_TAP_MOD_WORLD) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_PC_WORLD_HAS_TAP_MOD_VAL) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_PC_WORLD_HAS_TAP_MOD_TYPED) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_PC_WORLD_HAS_TAP_MOD_FLOOR) THEN
  SUBGOAL_THEN
   `!z. z IN ring_carrier (ring_of_integers (k:K ring))
        ==> ring_mul k (ring_of_num k n) z IN
            ring_carrier (ring_of_integers k)`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[RING_MUL; RING_OF_INTEGERS];
    ALL_TAC] THEN
  GEN_REWRITE_TAC I [beal_pc_world_has_tap_mod] THEN
  ASM_SIMP_TAC[] THEN REPEAT CONJ_TAC THENL
   [ASM_SIMP_TAC[BEAL_PC_WORLD_TYPED_MAP];
    ASM_SIMP_TAC[BEAL_PC_WORLD_AT_MAP];
    ALL_TAC] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`L:beal_series`; `k:K ring`; `W:beal_pc_world`; `c:beal_cut`; `d:real`;
    `m:num`; `x:I->beal_pc_samples->K`; `G:I->(idx)group`;
    `\(i:I) (z:K). (ph:I->K->idx) i (ring_mul k (ring_of_num k n) z)`]
   BEAL_PC_WORLD_HAS_TAP_MOD_SEND) THEN
  REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
  CONJ_TAC THENL
   [X_GEN_TAC `i:I` THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `i:I` o
      check (free_in `group_homomorphism:(K group#idx group)->(K->idx)->bool` o concl)) THEN
    MP_TAC(ISPEC `ring_of_integers (k:K ring)` RING_MUL_RZERO) THEN
    MP_TAC(ISPEC `ring_of_integers (k:K ring)` RING_MUL_RNEG) THEN
    MP_TAC(ISPEC `ring_of_integers (k:K ring)` RING_ADD_LDISTRIB) THEN
    ASM_SIMP_TAC[group_homomorphism; RING_ADDITIVE_GROUP; SUBSET; FORALL_IN_IMAGE;
      RING_OF_INTEGERS];
    ASM_SMT_TAC[RING_OF_NUM_MUL; RING_MUL_ASSOC; RING_OF_INTEGERS]]);;

(* ------------------------------------------------------------------------- *)
(* Multiplication of a vector of values by a matrix of integers.             *)
(* ------------------------------------------------------------------------- *)

(* the row a of the product of the matrix M and the vector x (J the index    *)
(* set of the columns)                                                       *)
let BEAL_PC_WORLD_HAS_TAP_MOD_MUL_VEC = prove
 (`!(L:beal_series) (k:K ring) W c d m (J:B->bool) (M:C->B->K) x (a:C).
        beal_pc_series L /\ field k /\ beal_pc_world L W /\ FINITE J /\
        (!j. j IN J ==> M a j IN ring_carrier (ring_of_integers k)) /\
        (!j. j IN J
             ==> beal_pc_world_has_tap_mod L k W c d m (\i w. x i w j))
        ==> beal_pc_world_has_tap_mod L k W c d m
              (\i w. ring_sum k J (\j. ring_mul k (M a j) (x i w j)))`,
  ASM_SIMP_TAC[BEAL_PC_WORLD_HAS_TAP_MOD_SUM; BEAL_PC_WORLD_HAS_TAP_MOD_MUL_LEFT]);;

(* Over a ring r, a left inverse M' of the matrix M recovers a vector from   *)
(* its image (the algebra of the proof of                                    *)
(* BEAL_PC_WORLD_HAS_TAP_MOD_MUL_VEC_IFF)                                    *)
let BEAL_PC_TAP_MATRIX_INV_MUL_VEC = prove
 (`!(r:K ring) (J:B->bool) (M:B->B->K) (M':B->B->K) (xv:B->K) j.
        FINITE J /\
        (!a b. a IN J /\ b IN J ==> M a b IN ring_carrier r) /\
        (!a b. a IN J /\ b IN J ==> M' a b IN ring_carrier r) /\
        (!b. b IN J ==> xv b IN ring_carrier r) /\
        (!a b. a IN J /\ b IN J
               ==> ring_sum r J (\c. ring_mul r (M' a c) (M c b)) =
                   (if a = b then ring_1 r else ring_0 r)) /\
        j IN J
        ==> ring_sum r J
              (\a. ring_mul r (M' j a)
                     (ring_sum r J (\b. ring_mul r (M a b) (xv b)))) =
            xv j`,
  REPEAT STRIP_TAC THEN
  TRANS_TAC EQ_TRANS
   `ring_sum r J
      (\a:B. ring_sum r J
               (\b:B. ring_mul r ((M':B->B->K) j a)
                        (ring_mul r ((M:B->B->K) a b) ((xv:B->K) b))))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC RING_SUM_EQ THEN ASM_SMT_TAC[RING_SUM_LMUL; RING_MUL];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`r:K ring`;
    `\(a:B) (b:B). ring_mul r ((M':B->B->K) j a)
                     (ring_mul r ((M:B->B->K) a b) ((xv:B->K) b))`;
    `J:B->bool`; `J:B->bool`] RING_SUM_SWAP) THEN
  REWRITE_TAC[] THEN ANTS_TAC THENL
   [ASM_SIMP_TAC[RING_MUL]; DISCH_THEN SUBST1_TAC] THEN
  TRANS_TAC EQ_TRANS
   `ring_sum r J (\b:B. if b = j then (xv:B->K) j else ring_0 r)` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `b:B` THEN DISCH_TAC THEN
    TRANS_TAC EQ_TRANS
     `ring_mul r
        (ring_sum r J (\a:B. ring_mul r ((M':B->B->K) j a) ((M:B->B->K) a b)))
        ((xv:B->K) b)` THEN
    CONJ_TAC THENL
     [MP_TAC(ISPECL
       [`r:K ring`; `\a:B. ring_mul r ((M':B->B->K) j a) ((M:B->B->K) a b)`;
        `(xv:B->K) b`; `J:B->bool`] RING_SUM_RMUL) THEN
      REWRITE_TAC[] THEN ANTS_TAC THENL
       [ASM_SIMP_TAC[RING_MUL]; DISCH_THEN(SUBST1_TAC o SYM)] THEN
      MATCH_MP_TAC RING_SUM_EQ THEN ASM_SMT_TAC[RING_MUL_ASSOC];
      ASM_SMT_TAC[RING_MUL_LID; RING_MUL_LZERO]];
    ASM_SIMP_TAC[RING_SUM_DELTA]]);;

(* A unimodular matrix does not change the supply of the vector (the         *)
(* determinant of M is a unit of O_K; the typing of x is a hypothesis)       *)
let BEAL_PC_WORLD_HAS_TAP_MOD_MUL_VEC_IFF = prove
 (`!(L:beal_series) (k:K ring) W c d m (J:B->bool) (M:B->B->K) x.
        beal_pc_series L /\ field k /\ beal_pc_world L W /\ FINITE J /\
        (!a j. a IN J /\ j IN J
               ==> M a j IN ring_carrier (ring_of_integers k)) /\
        ring_unit (ring_of_integers k)
                  (ring_det (ring_of_integers k) J M) /\
        (!i w j. j IN J ==> x i w j IN ring_carrier (ring_of_integers k))
        ==> ((!a. a IN J
                  ==> beal_pc_world_has_tap_mod L k W c d m
                        (\i w. ring_sum k J
                                 (\j. ring_mul k (M a j) (x i w j)))) <=>
             (!j. j IN J
                  ==> beal_pc_world_has_tap_mod L k W c d m
                        (\i w. x i w j)))`,
  REPEAT STRIP_TAC THEN EQ_TAC THENL
   [DISCH_TAC;
    ASM_SMT_TAC[BEAL_PC_WORLD_HAS_TAP_MOD_MUL_VEC]] THEN
  MP_TAC(ISPECL [`ring_of_integers (k:K ring)`; `J:B->bool`; `M:B->B->K`]
    RING_DET_UNIT_INVERSE) THEN
  ASM_REWRITE_TAC[RING_OF_INTEGERS] THEN
  DISCH_THEN(X_CHOOSE_THEN `M':B->B->K` STRIP_ASSUME_TAC) THEN
  X_GEN_TAC `j:B` THEN DISCH_TAC THEN
  MATCH_MP_TAC BEAL_PC_WORLD_HAS_TAP_MOD_CONGR THEN
  EXISTS_TAC
   `\(i:I) (w:beal_pc_samples).
       ring_sum k J
         (\a. ring_mul (k:K ring) ((M':B->B->K) j a)
                (ring_sum k J (\b. ring_mul k ((M:B->B->K) a b) (x i w b))))` THEN
  ASM_SIMP_TAC[] THEN CONJ_TAC THENL
   [MP_TAC(ISPECL
     [`L:beal_series`; `k:K ring`; `W:beal_pc_world`; `c:beal_cut`; `d:real`;
      `m:num`; `J:B->bool`; `M':B->B->K`;
      `\(i:I) (w:beal_pc_samples) (a:B).
          ring_sum k J (\b. ring_mul (k:K ring) ((M:B->B->K) a b) (x i w b))`;
      `j:B`] BEAL_PC_WORLD_HAS_TAP_MOD_MUL_VEC) THEN
    REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  MATCH_MP_TAC ALWAYS_EVENTUALLY THEN X_GEN_TAC `i:I` THEN
  REWRITE_TAC[FUN_EQ_THM] THEN X_GEN_TAC `w:beal_pc_samples` THEN
  MATCH_MP_TAC BEAL_PC_TAP_MATRIX_INV_MUL_VEC THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPEC `k:K ring` RING_OF_INTEGERS_SUBSET) THEN
  DISCH_TAC THEN
  REPEAT CONJ_TAC THENL
   [ASM_SMT_TAC[]; ASM_SMT_TAC[]; ASM_SMT_TAC[]; ALL_TAC] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`k:K ring`; `J:B->bool`;
    `\c:B. ring_mul (k:K ring) ((M':B->B->K) a c) ((M:B->B->K) c b)`]
   RING_SUM_RING_OF_INTEGERS) THEN
  ASM_SMT_TAC[RING_MUL; RING_OF_INTEGERS]);;

type_invention_error := false;;
