(* ========================================================================= *)
(* The archimedean costs of the pure, mixed and negative moves, PART 2 OF 2: *)
(* volumes via the graph metric, the costs of the pure and mixed moves, the  *)
(* negative move, and THE END STATEMENT                                      *)
(*                                                                           *)
(*   BEAL_CAL_MOVES_API:                                                     *)
(*     !k emb s. beal_spectral_field k /\ beal_spectral_input k emb s        *)
(*               ==> beal_cal_moves_api k s                                  *)
(*                                                                           *)
(* which is the hypothesis beal_cal_moves_api k s of                         *)
(* Beal/beal_calibration_tree_close.ml and                                   *)
(* Beal/beal_calibration_tree_select.ml, discharged in                       *)
(* Beal/beal_calibration_calibrate.ml. It is proved here from                *)
(* BEAL_CAL_GS_EXISTS_PURE, _EVENTUALLY_MIX, _EXISTS_NEG.                    *)
(* All definitions are in part 1, Beal/beal_calibration_move_costs.ml, with  *)
(* the table of the constants and the encoding; read its header.             *)
(*                                                                           *)
(* The theorems.                                                             *)
(* - Volumes via the graph metric: BEAL_CAL_GS_SUM_LOCAL_J, _XI_EQ, _XI_POS, *)
(*   _XI_NE, _XI_COMPONENT, _XI_INV_COMPONENT (the entries of Xi and of its  *)
(*   products with the inverse), _DET_GRAM_C, _VOL_C, _ROWS_CIPHER,          *)
(*   _PROJ_EQ, _ORTH_PROJ, _ORTH_PROJ_COMPONENT (the same entry by entry),   *)
(*   _GRAM_PROJ, _VOL_PROJ, _DET_GRAM_ROWS.                                  *)
(* - Costs of the pure and mixed moves: BEAL_CAL_GS_HEAD_LEN,                *)
(*   _ORTH_TOTAL_ZERO (the lengths of an orthogonalization of a square       *)
(*   matrix of determinant 1 add up to 0), _EXISTS_PURE,                     *)
(*   _BASIS_A_DET, _BASIS_A_HEAD, _SEG_INJECTIVE, _SEG_LT, _SEG_ROWS,        *)
(*   _SEG_DET, _SEG_LEN, _PRED_FLAG, _FLAG_H_FRONT, _SUM_FEE (the sum of     *)
(*   the fees over the embeddings, the companion of _SUM_LOCAL_J),           *)
(*   _EXISTS_MIX, _TENDSTO_TOLL, _EVENTUALLY_MIX.                            *)
(* - The negative move: BEAL_CAL_GS_BACKWARD_DET, _NEGATIVE_MOVE (the triple *)
(*   beal_cal_gs_negative_move k s n B is a transmission), _SENT_EQ,         *)
(*   _SENT_POS, _PRED_NEGATIVE, _H_STAR, _H_DUMMY, _APPROX_SENT, _VOL_SMUL,  *)
(*   _EXISTS_SENT_LE, _EXISTS_NEG.                                           *)
(*                                                                           *)
(* Encoding (in addition to part 1).                                         *)
(* - A certificate with a given value is ?V. beal_cal_act_vol k m a w V /\   *)
(*   beal_cal_act_vol_pred k m a V = x; for all sufficiently large D is      *)
(*   ?D0:num. !D:num. D0 <= D ==> .. and the limit of a real sequence is     *)
(*   (f ---> l) sequentially, exactly as in beal_cal_moves_api               *)
(*   (Beal/beal_calibration_move_bounds.ml); that there is a transmission is *)
(*   ?tt. beal_cal_trans k s tt.                                             *)
(* - Convergence of matrices (BEAL_CAL_GS_APPROX_SENT) is convergence of     *)
(*   every entry on the index sets.                                          *)
(* - The integer matrix B is B:idx->idx->complex with entries in             *)
(*   ring_carrier (ring_of_integers k) on                                    *)
(*   ixnums 2 x ixnums (beal_spectral_input_m s) (a hypothesis of every      *)
(*   statement with B); the sequence b of BEAL_CAL_GS_APPROX_SENT is         *)
(*   b:num->idx->idx->complex.                                               *)
(* - The conjugate embedding of sg is RESTRICTION (ring_carrier k)           *)
(*   (cnj o sg) (COMPLEX_EMBEDDINGS_CNJ), as in                              *)
(*   Beal/beal_calibration_lattice_approximation.ml.                         *)
(* - The form alpha Xi^-1 alpha^T in BEAL_CAL_GS_SEG_DET is written out as a *)
(*   double vsum over ixnums 2; BEAL_CAL_GS_XI_INV_FORM of part 1 turns it   *)
(*   into the expression of beal_spectral_flag_fee.                          *)
(* - BEAL_CAL_GS_EXISTS_PURE, _EXISTS_NEG have the hypothesis t <= U only    *)
(*   (beal_cal_moves_api adds &0 <= t).                                      *)
(* - BEAL_CAL_GS_SUM_LOCAL_J and _H_DUMMY are stated without the validity of *)
(*   the input, _BASIS_A_DET and _BASIS_A_HEAD for every v (flags are a      *)
(*   type, as BEAL_CAL_CIPHER_FLAG_DET), _FLAG_H_FRONT for every tuple s and *)
(*   every v (it has no k): they do not use more.                            *)
(* The proofs: BEAL_CAL_GS_H_STAR by the explicit inverse of a 2 by 2        *)
(* matrix; _EXISTS_SENT_LE through limits along a net (BEAL_CAL_GS_VOL_LIM,  *)
(* from BEAL_HERMITIAN_DET_LIM); _BACKWARD_DET, _NEGATIVE_MOVE and _SENT_EQ  *)
(* in complex arithmetic (BEAL_CAL_GS_INT_DET, _INT_MUL, _BACKWARD_ROW).     *)
(* Inputs: Beal/beal_calibration_move_costs.ml and what it needs;            *)
(* Beal/beal_calibration_move_costs_b_a.ml (support lemmas of the proofs,    *)
(* split off).                                                               *)
(* Arithmetic priority: real.                                                *)
(* ========================================================================= *)
(* Pruned for this repository: 46 of the 47 theorems of this file are kept.  *)

type_invention_error := false;;
needs "Beal/pbeal_prelude.ml";;
needs "Beal/beal_prelude.ml";;
needs "Beal/beal_calibration_move_costs.ml";;
needs "Beal/beal_calibration_move_costs_b_a.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* Volumes via the graph metric. The cipher rows are C = [I, -L] and         *)
(* Y = [0, I]; the residual proj of Y after eliminating C has the Gram       *)
(* matrix inverse to the graph metric Xi.                                    *)
(* ------------------------------------------------------------------------- *)

let BEAL_CAL_GS_SUM_LOCAL_J = prove
 (`!k s. beal_spectral_field k
         ==> sum (complex_embeddings k) (\sg. beal_cal_gs_local_j s sg) =
             &(extension_degree (subfield_generated k {},k) I) *
             beal_spectral_input_j k s`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP COMPLEX_EMBEDDINGS_HAS_SIZE o
    MATCH_MP BEAL_SPECTRAL_FIELD_NUMBER_FIELD) THEN
  REWRITE_TAC[HAS_SIZE] THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[beal_spectral_input_j; beal_cal_gs_local_j] THEN
  ASM_CASES_TAC
   `extension_degree (subfield_generated (k:complex ring) {},k) I = 0` THENL
   [ASM_SMT_TAC[CARD_EQ_0; SUM_CLAUSES];
    POP_ASSUM MP_TAC THEN REWRITE_TAC[GSYM REAL_OF_NUM_EQ] THEN
    CONV_TAC REAL_FIELD]);;

(* Xi = 1 + L^H * L, with L = beal_cal_gs_linear s sg *)
let BEAL_CAL_GS_XI_EQ = prove
 (`!k emb s sg.
        beal_spectral_field k /\ beal_spectral_input k emb s /\
        sg IN complex_embeddings k
        ==> beal_cal_gs_xi s sg =
            rmatrix_add complex_ring (ixnums 2) (ixnums 2)
              (rmatrix_1 complex_ring (ixnums 2))
              (rmatrix_mul complex_ring (ixnums 2)
                 (beal_cal_x_coord (beal_spectral_input_m s)) (ixnums 2)
                 (rmatrix_adjoint cnj
                    (beal_cal_x_coord (beal_spectral_input_m s)) (ixnums 2)
                    (beal_cal_gs_linear s sg))
                 (beal_cal_gs_linear s sg))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`k:complex ring`; `sg:complex->complex`]
    BEAL_SPECTRAL_FIELD_HOM_CLAUSES) THEN
  ASM_SIMP_TAC[BEAL_CAL_ARCH_APPROX_EMBEDDING_HOM] THEN
  DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  MATCH_MP_TAC RMATRIX_EQ THEN
  MAP_EVERY EXISTS_TAC [`complex_ring`; `ixnums 2`; `ixnums 2`] THEN
  REWRITE_TAC[BEAL_CAL_GS_XI_RMATRIX] THEN CONJ_TAC THENL
   [REWRITE_TAC[rmatrix_add; RMATRIX_RESTRICTION_COMPLEX]; ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`a:idx`; `b:idx`] THEN STRIP_TAC THEN
  ASM_SIMP_TAC[BEAL_CAL_GS_XI; RMATRIX_ADD_COMPONENT; RMATRIX_1_COMPONENT;
    BEAL_HERMITIAN_MUL_COMPONENT; BEAL_CAL_X_COORD_FINITE; COMPLEX_RING_CLAUSES;
    BEAL_CAL_X_COORD_ROWS; RMATRIX_ADJOINT_COMPONENT; BEAL_CAL_GS_LINEAR] THEN
  FIRST_ASSUM(fun th -> REWRITE_TAC[MATCH_MP BEAL_SPECTRAL_INPUT_XI_IX th]) THEN
  UNDISCH_TAC `(b:idx) IN ixnums 2` THEN UNDISCH_TAC `(a:idx) IN ixnums 2` THEN
  REWRITE_TAC[TR_BASIC_IN_IXNUMS;
              ARITH_RULE `(i:num) < 2 <=> i = 0 \/ i = 1`] THEN
  REPEAT STRIP_TAC THEN
  ASM_REWRITE_TAC[beal_cal_mat_vec2; TR_BASIC_IDX_INJ] THEN
  CONV_TAC NUM_REDUCE_CONV THEN REWRITE_TAC[COMPLEX_ADD_LID]);;

let BEAL_CAL_GS_XI_POS = prove
 (`!k emb s sg.
        beal_spectral_field k /\ beal_spectral_input k emb s /\
        sg IN complex_embeddings k
        ==> rmatrix_posdef (ixnums 2) (beal_cal_gs_xi s sg)`,
  ASM_SMT_TAC[BEAL_CAL_GS_XI_EQ; BEAL_HERMITIAN_POSDEF_ONE_ADD_GRAM;
    BEAL_CAL_X_COORD_FINITE; TR_BASIC_FINITE_IXNUMS]);;

let BEAL_CAL_GS_XI_NE = prove
 (`!k emb s sg.
        beal_spectral_field k /\ beal_spectral_input k emb s /\
        sg IN complex_embeddings k
        ==> ~(ring_det complex_ring (ixnums 2) (beal_cal_gs_xi s sg) =
              Cx(&0))`,
  ASM_SMT_TAC[BEAL_CAL_GS_XI_POS; RING_DET_POSDEF; TR_BASIC_FINITE_IXNUMS; RE_CX]);;

(* The entries of Xi and of the products of Xi with its inverse (unfoldings  *)
(* of BEAL_CAL_GS_XI_EQ and of the inverse)                                  *)
let BEAL_CAL_GS_XI_COMPONENT = prove
 (`!k emb s sg a b.
        beal_spectral_field k /\ beal_spectral_input k emb s /\
        sg IN complex_embeddings k /\ a IN ixnums 2 /\ b IN ixnums 2
        ==> beal_cal_gs_xi s sg a b =
            (if a = b then Cx(&1) else Cx(&0)) +
            vsum (beal_cal_x_coord (beal_spectral_input_m s))
                 (\l. cnj (beal_cal_gs_linear s sg l a) *
                      beal_cal_gs_linear s sg l b)`,
  ASM_SIMP_TAC[BEAL_CAL_GS_XI_EQ; RMATRIX_ADD_COMPONENT; RMATRIX_1_COMPONENT;
    BEAL_HERMITIAN_MUL_COMPONENT; BEAL_CAL_X_COORD_FINITE; COMPLEX_RING_CLAUSES;
      RMATRIX_ADJOINT_COMPONENT]);;

let BEAL_CAL_GS_XI_INV_COMPONENT = prove
 (`!k emb s sg i b.
        beal_spectral_field k /\ beal_spectral_input k emb s /\
        sg IN complex_embeddings k /\ i IN ixnums 2 /\ b IN ixnums 2
        ==> vsum (ixnums 2)
              (\a. rmatrix_inv complex_ring (ixnums 2)
                     (beal_cal_gs_xi s sg) i a *
                   beal_cal_gs_xi s sg a b) =
            (if i = b then Cx(&1) else Cx(&0)) /\
            vsum (ixnums 2)
              (\a. beal_cal_gs_xi s sg i a *
                   rmatrix_inv complex_ring (ixnums 2)
                     (beal_cal_gs_xi s sg) a b) =
            (if i = b then Cx(&1) else Cx(&0))`,
  ASM_SMT_TAC[BEAL_HERMITIAN_INV_MUL; TR_BASIC_FINITE_IXNUMS; BEAL_CAL_GS_XI_NE;
    BEAL_HERMITIAN_MUL_COMPONENT; RMATRIX_1_COMPONENT; COMPLEX_RING_CLAUSES]);;

let BEAL_CAL_GS_DET_GRAM_C = prove
 (`!k emb s sg.
        beal_spectral_field k /\ beal_spectral_input k emb s /\
        sg IN complex_embeddings k
        ==> ring_det complex_ring (beal_cal_x_coord (beal_spectral_input_m s))
              (beal_cal_gs_gram (beal_cal_x_coord (beal_spectral_input_m s))
                 (beal_cal_coord (beal_spectral_input_m s))
                 (beal_cal_gs_c s sg)) =
            ring_det complex_ring (ixnums 2) (beal_cal_gs_xi s sg)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(SUBST1_TAC o MATCH_MP BEAL_CAL_GS_XI_EQ) THEN
  MP_TAC(ISPECL
   [`beal_cal_x_coord (beal_spectral_input_m s)`; `ixnums 2`;
    `beal_cal_gs_linear s sg`;
    `rmatrix_adjoint cnj (beal_cal_x_coord (beal_spectral_input_m s))
                     (ixnums 2) (beal_cal_gs_linear s sg)`]
   BEAL_HERMITIAN_DET_ONE_ADD_MUL_COMM) THEN
  REWRITE_TAC[BEAL_CAL_X_COORD_FINITE; TR_BASIC_FINITE_IXNUMS] THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN MATCH_MP_TAC RING_DET_EQ THEN
  MAP_EVERY X_GEN_TAC [`x:idx`; `x':idx`] THEN STRIP_TAC THEN
  ASM_SIMP_TAC[BEAL_CAL_GS_GRAM_COMPONENT; BEAL_CAL_COORD_FINITE; RMATRIX_ADD_COMPONENT;
    RMATRIX_1_COMPONENT; BEAL_HERMITIAN_MUL_COMPONENT; TR_BASIC_FINITE_IXNUMS;
    COMPLEX_RING_CLAUSES; beal_cal_coord; BEAL_HERMITIAN_VSUM_IXSUM;
    BEAL_CAL_X_COORD_FINITE; BEAL_CAL_GS_C_CLAUSES; BEAL_CAL_GS_LINEAR;
    CONJUNCT2(CONJUNCT2 COMPLEX_DELTA_MUL); BEAL_CAL_GS_VSUM_DELTA; CNJ_NEG;
    COMPLEX_NEG_MUL2] THEN
  BINOP_TAC THENL
   [GEN_REWRITE_TAC (LAND_CONV o RATOR_CONV o LAND_CONV) [EQ_SYM_EQ] THEN
    REWRITE_TAC[];
    MATCH_MP_TAC VSUM_EQ THEN
    ASM_SIMP_TAC[RMATRIX_ADJOINT_COMPONENT; BEAL_CAL_GS_LINEAR]]);;

let BEAL_CAL_GS_VOL_C = prove
 (`!k emb s sg.
        beal_spectral_field k /\ beal_spectral_input k emb s /\
        sg IN complex_embeddings k
        ==> beal_cal_gs_vol (beal_cal_x_coord (beal_spectral_input_m s))
              (beal_cal_coord (beal_spectral_input_m s))
              (beal_cal_gs_c s sg) =
            beal_cal_gs_local_j s sg`,
  ASM_SMT_TAC[BEAL_CAL_GS_DET_GRAM_C; beal_cal_gs_vol; beal_cal_gs_local_j;
    BEAL_CAL_GS_XI_DET]);;

(* The image of beal_cal_cipher k s under sg has the rows C and Y (entry by  *)
(* entry on beal_cal_coord; the two blocks of rows are ixcase on the row     *)
(* index)                                                                    *)
let BEAL_CAL_GS_ROWS_CIPHER = prove
 (`!k emb s sg.
        beal_spectral_field k /\ beal_spectral_input k emb s /\
        sg IN complex_embeddings k
        ==> !i j. i IN beal_cal_coord (beal_spectral_input_m s) /\
                  j IN beal_cal_coord (beal_spectral_input_m s)
                  ==> sg (beal_cal_cipher k s i j) =
                      ixcase (beal_cal_gs_c s sg) beal_cal_gs_y i j`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`k:complex ring`; `sg:complex->complex`]
    BEAL_SPECTRAL_FIELD_HOM_CLAUSES) THEN
  ASM_SIMP_TAC[BEAL_CAL_ARCH_APPROX_EMBEDDING_HOM] THEN
  STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP BEAL_SPECTRAL_FIELD_INT_CLAUSES) THEN
  SUBGOAL_THEN
   `!x y. x IN beal_cal_x_coord (beal_spectral_input_m s)
          ==> beal_cal_mat_vec2 (beal_spectral_input_l_ix s x) y IN
              ring_carrier k`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[beal_cal_mat_vec2; BEAL_SPECTRAL_INPUT_L_IX_INT; BEAL_CAL_X_COORD_ROWS;
     BEAL_SPECTRAL_FIELD_INT_CLOSED];
    ALL_TAC] THEN
  REWRITE_TAC[beal_cal_coord; TR_BASIC_IN_IXSUM] THEN REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[BEAL_CAL_CIPHER_CLAUSES; TR_BASIC_IXCASE;
               BEAL_CAL_GS_C_CLAUSES; BEAL_CAL_GS_Y_CLAUSES] THEN
  TRY COND_CASES_TAC THEN ASM_REWRITE_TAC[]);;

(* proj = [H, Xi^-1] by columns (entry by entry; the two blocks of columns   *)
(* are ixcase on the column index)                                           *)
let BEAL_CAL_GS_PROJ_EQ = prove
 (`!k emb s sg.
        beal_spectral_field k /\ beal_spectral_input k emb s /\
        sg IN complex_embeddings k
        ==> !i j. i IN ixnums 2 /\
                  j IN beal_cal_coord (beal_spectral_input_m s)
                  ==> beal_cal_gs_proj s sg i j =
                      ixcase (beal_cal_gs_h s sg i)
                             (rmatrix_inv complex_ring (ixnums 2)
                                (beal_cal_gs_xi s sg) i) j`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN X_GEN_TAC `i:idx` THEN
  REWRITE_TAC[IMP_CONJ; RIGHT_FORALL_IMP_THM] THEN DISCH_TAC THEN
  REWRITE_TAC[BEAL_CAL_FORALL_IN_COORD] THEN CONJ_TAC THEN
  X_GEN_TAC `j:idx` THEN DISCH_TAC THEN
  ASM_SIMP_TAC[BEAL_CAL_GS_PROJ_COMPONENT; BEAL_CAL_IN_COORD; BEAL_CAL_GS_Y_CLAUSES;
    BEAL_CAL_GS_C_CLAUSES; TR_BASIC_IXCASE; BEAL_CAL_GS_VSUM_DELTA; COMPLEX_ADD_LID;
    GSYM BEAL_CAL_GS_LINEAR; COMPLEX_MUL_RNEG; VSUM_NEG] THEN
  TRANS_TAC EQ_TRANS
   `(if i = j then Cx(&1) else Cx(&0)) +
    --vsum (beal_cal_x_coord (beal_spectral_input_m s))
       (\l. (rmatrix_inv complex_ring (ixnums 2) (beal_cal_gs_xi s sg)
               i (Ixn 0) * cnj (beal_cal_gs_linear s sg l (Ixn 0)) +
             rmatrix_inv complex_ring (ixnums 2) (beal_cal_gs_xi s sg)
               i (Ixn 1) * cnj (beal_cal_gs_linear s sg l (Ixn 1))) *
            beal_cal_gs_linear s sg l j)` THEN
  CONJ_TAC THENL
   [ASM_SIMP_TAC[BEAL_CAL_GS_H_COMPONENT; BEAL_HERMITIAN_VSUM_IXNUMS_2];
    ALL_TAC] THEN
  SIMP_TAC[BEAL_CAL_GS_VSUM_LIN2; BEAL_CAL_X_COORD_FINITE] THEN
  MP_TAC(SPECL [`k:complex ring`; `emb:(complex->bool)->complex->real`;
                `s:beal_input`; `sg:complex->complex`; `i:idx`; `j:idx`]
    BEAL_CAL_GS_XI_INV_COMPONENT) THEN
  ASM_REWRITE_TAC[BEAL_HERMITIAN_VSUM_IXNUMS_2] THEN
  DISCH_THEN(MP_TAC o CONJUNCT1) THEN
  MP_TAC(SPECL [`k:complex ring`; `emb:(complex->bool)->complex->real`;
                `s:beal_input`; `sg:complex->complex`; `Ixn 0`; `j:idx`]
    BEAL_CAL_GS_XI_COMPONENT) THEN
  MP_TAC(SPECL [`k:complex ring`; `emb:(complex->bool)->complex->real`;
                `s:beal_input`; `sg:complex->complex`; `Ixn 1`; `j:idx`]
    BEAL_CAL_GS_XI_COMPONENT) THEN
  ASM_REWRITE_TAC[BEAL_CAL_GS_IXNUMS_2] THEN
  DISCH_THEN SUBST1_TAC THEN DISCH_THEN SUBST1_TAC THEN
  UNDISCH_TAC `j IN ixnums 2` THEN REWRITE_TAC[BEAL_CAL_GS_IXNUMS_2] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[BEAL_CAL_GS_IXNUMS_2] THEN
  CONV_TAC COMPLEX_RING);;

(* proj * C^H = 0 *)
let BEAL_CAL_GS_ORTH_PROJ = prove
 (`!k emb s sg.
        beal_spectral_field k /\ beal_spectral_input k emb s /\
        sg IN complex_embeddings k
        ==> rmatrix_mul complex_ring (ixnums 2)
              (beal_cal_coord (beal_spectral_input_m s))
              (beal_cal_x_coord (beal_spectral_input_m s))
              (beal_cal_gs_proj s sg)
              (rmatrix_adjoint cnj
                 (beal_cal_x_coord (beal_spectral_input_m s))
                 (beal_cal_coord (beal_spectral_input_m s))
                 (beal_cal_gs_c s sg)) =
            rmatrix_0 complex_ring (ixnums 2)
              (beal_cal_x_coord (beal_spectral_input_m s))`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_CAL_GS_PROJ_EQ) THEN
  MATCH_MP_TAC RMATRIX_EQ THEN
  MAP_EVERY EXISTS_TAC
   [`complex_ring`; `ixnums 2`;
    `beal_cal_x_coord (beal_spectral_input_m s)`] THEN
  REWRITE_TAC[RMATRIX_MUL; RMATRIX_0] THEN
  MAP_EVERY X_GEN_TAC [`i:idx`; `x:idx`] THEN STRIP_TAC THEN
  ASM_SIMP_TAC[BEAL_HERMITIAN_MUL_COMPONENT; BEAL_CAL_COORD_FINITE; RMATRIX_0_COMPONENT;
    COMPLEX_RING_CLAUSES; RMATRIX_ADJOINT_COMPONENT; beal_cal_coord;
    BEAL_HERMITIAN_VSUM_IXSUM; BEAL_CAL_X_COORD_FINITE; TR_BASIC_FINITE_IXNUMS;
    TR_BASIC_IXCASE; BEAL_CAL_GS_C_CLAUSES; CONJUNCT2(CONJUNCT2 COMPLEX_DELTA_MUL);
    BEAL_CAL_GS_VSUM_DELTA; BEAL_CAL_GS_H_COMPONENT; BEAL_CAL_GS_LINEAR; CNJ_NEG;
    COMPLEX_MUL_RNEG; VSUM_NEG; COMPLEX_ADD_RINV]);;

(* BEAL_CAL_GS_ORTH_PROJ, entry by entry *)
let BEAL_CAL_GS_ORTH_PROJ_COMPONENT = prove
 (`!k emb s sg i l.
        beal_spectral_field k /\ beal_spectral_input k emb s /\
        sg IN complex_embeddings k /\ i IN ixnums 2 /\
        l IN beal_cal_x_coord (beal_spectral_input_m s)
        ==> vsum (beal_cal_coord (beal_spectral_input_m s))
                 (\j. beal_cal_gs_proj s sg i j *
                      cnj (beal_cal_gs_c s sg l j)) = Cx(&0)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPEC_ALL BEAL_CAL_GS_ORTH_PROJ) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o C AP_THM `l:idx` o C AP_THM `i:idx`) THEN
  ASM_SIMP_TAC[BEAL_HERMITIAN_MUL_COMPONENT; BEAL_CAL_COORD_FINITE;
               RMATRIX_0_COMPONENT; COMPLEX_RING_CLAUSES;
               RMATRIX_ADJOINT_COMPONENT]);;

(* The Gram matrix of proj is Xi^-1 *)
let BEAL_CAL_GS_GRAM_PROJ = prove
 (`!k emb s sg.
        beal_spectral_field k /\ beal_spectral_input k emb s /\
        sg IN complex_embeddings k
        ==> beal_cal_gs_gram (ixnums 2)
              (beal_cal_coord (beal_spectral_input_m s))
              (beal_cal_gs_proj s sg) =
            rmatrix_inv complex_ring (ixnums 2) (beal_cal_gs_xi s sg)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MATCH_MP_TAC RMATRIX_EQ THEN
  MAP_EVERY EXISTS_TAC [`complex_ring`; `ixnums 2`; `ixnums 2`] THEN
  REWRITE_TAC[BEAL_CAL_GS_GRAM_RMATRIX; RMATRIX_INV] THEN
  MAP_EVERY X_GEN_TAC [`i:idx`; `i':idx`] THEN STRIP_TAC THEN
  ASM_SIMP_TAC[BEAL_CAL_GS_GRAM_COMPONENT; BEAL_CAL_COORD_FINITE] THEN
  TRANS_TAC EQ_TRANS
   `vsum (beal_cal_coord (beal_spectral_input_m s))
         (\j. beal_cal_gs_proj s sg i j * cnj (beal_cal_gs_y i' j)) +
    vsum (beal_cal_x_coord (beal_spectral_input_m s))
         (\l. cnj (beal_cal_gs_h s sg i' l) *
              vsum (beal_cal_coord (beal_spectral_input_m s))
                   (\j. beal_cal_gs_proj s sg i j *
                        cnj (beal_cal_gs_c s sg l j)))` THEN
  CONJ_TAC THENL
   [SIMP_TAC[GSYM VSUM_COMPLEX_LMUL; BEAL_CAL_COORD_FINITE] THEN
    W(MP_TAC o PART_MATCH (lhand o rand) VSUM_SWAP o rand o rand o snd) THEN
    REWRITE_TAC[BEAL_CAL_COORD_FINITE; BEAL_CAL_X_COORD_FINITE] THEN
    DISCH_THEN SUBST1_TAC THEN
    SIMP_TAC[GSYM VSUM_ADD; BEAL_CAL_COORD_FINITE] THEN
    MATCH_MP_TAC VSUM_EQ THEN X_GEN_TAC `j:idx` THEN DISCH_TAC THEN
    REWRITE_TAC[] THEN
    GEN_REWRITE_TAC (LAND_CONV o RAND_CONV o RAND_CONV)
     [MATCH_MP BEAL_CAL_GS_PROJ_COMPONENT
       (CONJ (ASSUME `i' IN ixnums 2`)
             (ASSUME `j IN beal_cal_coord (beal_spectral_input_m s)`))] THEN
    SIMP_TAC[CNJ_ADD; CNJ_VSUM; BEAL_CAL_X_COORD_FINITE; CNJ_MUL;
             COMPLEX_ADD_LDISTRIB; GSYM VSUM_COMPLEX_LMUL] THEN
    AP_TERM_TAC THEN MATCH_MP_TAC VSUM_EQ THEN REPEAT STRIP_TAC THEN
    REWRITE_TAC[] THEN CONV_TAC COMPLEX_RING;
    ALL_TAC] THEN
  ASM_SIMP_TAC[COMPLEX_MUL_RZERO; BEAL_CAL_GS_ORTH_PROJ_COMPONENT] THEN
  REWRITE_TAC[GSYM COMPLEX_VEC_0; VSUM_0; VECTOR_ADD_RID] THEN
  REWRITE_TAC[beal_cal_coord] THEN
  SIMP_TAC[BEAL_HERMITIAN_VSUM_IXSUM; BEAL_CAL_X_COORD_FINITE;
           TR_BASIC_FINITE_IXNUMS; BEAL_CAL_GS_Y_CLAUSES; CNJ_CX;
           COMPLEX_MUL_RZERO; CONJUNCT2(CONJUNCT2 COMPLEX_DELTA_MUL)] THEN
  REWRITE_TAC[GSYM COMPLEX_VEC_0; VSUM_0; VECTOR_ADD_LID] THEN
  ASM_REWRITE_TAC[COMPLEX_VEC_0; BEAL_CAL_GS_VSUM_DELTA] THEN
  ASM_SMT_TAC[BEAL_CAL_GS_PROJ_EQ; BEAL_CAL_IN_COORD; TR_BASIC_IXCASE]);;

let BEAL_CAL_GS_VOL_PROJ = prove
 (`!k emb s sg.
        beal_spectral_field k /\ beal_spectral_input k emb s /\
        sg IN complex_embeddings k
        ==> beal_cal_gs_vol (ixnums 2)
              (beal_cal_coord (beal_spectral_input_m s))
              (beal_cal_gs_proj s sg) =
            --(beal_cal_gs_local_j s sg)`,
  ASM_SMT_TAC[BEAL_CAL_GS_XI_NE; BEAL_CAL_GS_GRAM_PROJ; beal_cal_gs_vol;
    beal_cal_gs_local_j; BEAL_HERMITIAN_DET_INV; TR_BASIC_FINITE_IXNUMS;
    BEAL_CAL_GS_XI_DET; COMPLEX_NORM_INV; lib_rlog; REAL_INV_EQ_0; REAL_ABS_NORM;
    LOG_INV]);;

(* The Gram determinant of the rows C and ff * Y (ff a matrix on             *)
(* W x ixnums 2, W any finite index set)                                     *)
let BEAL_CAL_GS_DET_GRAM_ROWS = prove
 (`!k emb s sg W (ff:idx->idx->complex).
        beal_spectral_field k /\ beal_spectral_input k emb s /\
        sg IN complex_embeddings k /\ FINITE W
        ==> ring_det complex_ring
              (ixsum (beal_cal_x_coord (beal_spectral_input_m s)) W)
              (beal_cal_gs_gram
                 (ixsum (beal_cal_x_coord (beal_spectral_input_m s)) W)
                 (beal_cal_coord (beal_spectral_input_m s))
                 (ixcase (beal_cal_gs_c s sg)
                    (rmatrix_mul complex_ring W (ixnums 2)
                       (beal_cal_coord (beal_spectral_input_m s))
                       ff beal_cal_gs_y))) =
            ring_det complex_ring (ixnums 2) (beal_cal_gs_xi s sg) *
            ring_det complex_ring W
              (rmatrix_mul complex_ring W (ixnums 2) W
                 (rmatrix_mul complex_ring W (ixnums 2) (ixnums 2) ff
                    (rmatrix_inv complex_ring (ixnums 2)
                       (beal_cal_gs_xi s sg)))
                 (rmatrix_adjoint cnj W (ixnums 2) ff))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ABBREV_TAC
   `Lm = beal_cal_mat_from_blocks
           (\(i:idx) (j:idx). if i = j then Cx(&1) else Cx(&0))
           (\(i:idx) (j:idx). Cx(&0))
           (rmatrix_mul complex_ring W (ixnums 2)
              (beal_cal_x_coord (beal_spectral_input_m s))
              (ff:idx->idx->complex) (beal_cal_gs_h s sg))
           (\(i:idx) (j:idx). if i = j then Cx(&1) else Cx(&0))` THEN
  SUBGOAL_THEN
   `ring_det complex_ring
      (ixsum (beal_cal_x_coord (beal_spectral_input_m s)) W)
      (Lm:idx->idx->complex) = Cx(&1)`
  ASSUME_TAC THENL
   [EXPAND_TAC "Lm" THEN
    W(MP_TAC o PART_MATCH (lhand o rand)
       BEAL_HERMITIAN_FROM_BLOCKS_DET_LOWER o lhand o snd) THEN
    ASM_SMT_TAC[BEAL_CAL_X_COORD_FINITE; COMPLEX_RING_CLAUSES; BEAL_CAL_GS_DET_I;
      COMPLEX_MUL_LID];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!i j. i IN ixsum (beal_cal_x_coord (beal_spectral_input_m s)) W /\
          j IN beal_cal_coord (beal_spectral_input_m s)
          ==> rmatrix_mul complex_ring
                (ixsum (beal_cal_x_coord (beal_spectral_input_m s)) W)
                (ixsum (beal_cal_x_coord (beal_spectral_input_m s)) W)
                (beal_cal_coord (beal_spectral_input_m s))
                (Lm:idx->idx->complex)
                (ixcase (beal_cal_gs_c s sg)
                   (rmatrix_mul complex_ring W (ixnums 2)
                      (beal_cal_coord (beal_spectral_input_m s))
                      (ff:idx->idx->complex) beal_cal_gs_y)) i j =
              ixcase (beal_cal_gs_c s sg)
                   (rmatrix_mul complex_ring W (ixnums 2)
                      (beal_cal_coord (beal_spectral_input_m s))
                      ff (beal_cal_gs_proj s sg)) i j`
  ASSUME_TAC THENL
   [REWRITE_TAC[IMP_CONJ; RIGHT_FORALL_IMP_THM; TR_BASIC_IN_IXSUM] THEN
    GEN_TAC THEN STRIP_TAC THEN X_GEN_TAC `j:idx` THEN DISCH_TAC THEN
    ASM_SIMP_TAC[BEAL_HERMITIAN_MUL_COMPONENT; TR_BASIC_FINITE_IXSUM;
                 BEAL_CAL_X_COORD_FINITE; TR_BASIC_IXINL_IN_IXSUM;
                 BEAL_HERMITIAN_VSUM_IXSUM; TR_BASIC_IXCASE] THEN
    EXPAND_TAC "Lm" THEN
    ASM_SIMP_TAC[BEAL_CAL_MAT_FROM_BLOCKS; BEAL_CAL_GS_VSUM_DELTA;
                 COMPLEX_MUL_LZERO] THEN
    REWRITE_TAC[GSYM COMPLEX_VEC_0; VSUM_0; VECTOR_ADD_RID] THEN
    ASM_SIMP_TAC[BEAL_CAL_GS_MUL_IXNUMS_2; BEAL_CAL_GS_VSUM_LIN2;
                 BEAL_CAL_X_COORD_FINITE; BEAL_CAL_GS_PROJ_COMPONENT;
                 BEAL_CAL_GS_IXNUMS_2] THEN
    BEAL_CAL_GS_VSUM_RING_TAC;
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`ixsum (beal_cal_x_coord (beal_spectral_input_m s)) W`;
    `beal_cal_coord (beal_spectral_input_m s)`;
    `Lm:idx->idx->complex`;
    `ixcase (beal_cal_gs_c s sg)
            (rmatrix_mul complex_ring W (ixnums 2)
               (beal_cal_coord (beal_spectral_input_m s))
               (ff:idx->idx->complex) beal_cal_gs_y)`]
   BEAL_CAL_GS_DET_GRAM_MUL) THEN
  ASM_SIMP_TAC[TR_BASIC_FINITE_IXSUM; BEAL_CAL_X_COORD_FINITE;
               BEAL_CAL_COORD_FINITE] THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN
  FIRST_ASSUM(SUBST1_TAC o REWRITE_RULE[ETA_AX] o
    MATCH_MP BEAL_CAL_GS_GRAM_CONG) THEN
  POP_ASSUM(K ALL_TAC) THEN POP_ASSUM(K ALL_TAC) THEN POP_ASSUM(K ALL_TAC) THEN
  ABBREV_TAC
   `G = beal_cal_gs_gram
          (ixsum (beal_cal_x_coord (beal_spectral_input_m s)) W)
          (beal_cal_coord (beal_spectral_input_m s))
          (ixcase (beal_cal_gs_c s sg)
             (rmatrix_mul complex_ring W (ixnums 2)
                (beal_cal_coord (beal_spectral_input_m s))
                (ff:idx->idx->complex) (beal_cal_gs_proj s sg)))` THEN
  TRANS_TAC EQ_TRANS
   `ring_det complex_ring
      (ixsum (beal_cal_x_coord (beal_spectral_input_m s)) W)
      (beal_cal_mat_from_blocks
         (beal_cal_gs_gram (beal_cal_x_coord (beal_spectral_input_m s))
            (beal_cal_coord (beal_spectral_input_m s)) (beal_cal_gs_c s sg))
         (\x w. (G:idx->idx->complex) (ixinl x) (ixinr w))
         (\(w:idx) (x:idx). Cx(&0))
         (rmatrix_mul complex_ring W (ixnums 2) W
            (rmatrix_mul complex_ring W (ixnums 2) (ixnums 2)
               (ff:idx->idx->complex)
               (rmatrix_inv complex_ring (ixnums 2) (beal_cal_gs_xi s sg)))
            (rmatrix_adjoint cnj W (ixnums 2) ff)))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC RING_DET_EQ THEN
    REWRITE_TAC[IMP_CONJ; RIGHT_FORALL_IMP_THM; TR_BASIC_IN_IXSUM] THEN
    REPEAT STRIP_TAC THEN
    ASM_REWRITE_TAC[BEAL_CAL_MAT_FROM_BLOCKS] THEN EXPAND_TAC "G" THEN
    ASM_SIMP_TAC[BEAL_CAL_GS_GRAM_COMPONENT; BEAL_CAL_COORD_FINITE;
                 TR_BASIC_IXINL_IN_IXSUM; TR_BASIC_IXCASE] THENL
     [ASM_SIMP_TAC[BEAL_CAL_GS_MUL_IXNUMS_2; BEAL_CAL_GS_VSUM_LIN2;
                   BEAL_CAL_COORD_FINITE; BEAL_CAL_GS_IXNUMS_2;
                     BEAL_CAL_GS_ORTH_PROJ_COMPONENT] THEN
      CONV_TAC COMPLEX_RING;
      MP_TAC(ISPECL
       [`W:idx->bool`; `ixnums 2`;
        `beal_cal_coord (beal_spectral_input_m s)`;
        `ff:idx->idx->complex`; `beal_cal_gs_proj s sg`]
       BEAL_CAL_GS_GRAM_MUL) THEN
      ASM_SIMP_TAC[TR_BASIC_FINITE_IXNUMS; BEAL_CAL_COORD_FINITE;
        BEAL_CAL_GS_GRAM_PROJ] THEN
      DISCH_THEN(SUBST1_TAC o SYM) THEN
      ASM_SIMP_TAC[BEAL_CAL_GS_GRAM_COMPONENT; BEAL_CAL_COORD_FINITE]];
    ALL_TAC] THEN
  ASM_SMT_TAC[BEAL_CAL_MAT_FROM_BLOCKS_DET; BEAL_CAL_X_COORD_FINITE; COMPLEX_RING_CLAUSES;
    BEAL_CAL_GS_DET_GRAM_C]);;

(* ------------------------------------------------------------------------- *)
(* Costs for the pure and mixed moves, from BEAL_CAL_GS_ORTH_INITIAL on the  *)
(* prefixes of the rows: the cipher rows (BEAL_CAL_GS_HEAD_LEN) and the      *)
(* cipher rows with the first flag row (BEAL_CAL_GS_SEG_LEN).                *)
(* ------------------------------------------------------------------------- *)

(* The sum of the lengths over the cipher rows (the hypothesis that the      *)
(* first rows of A are C is stated entry by entry)                           *)
let BEAL_CAL_GS_HEAD_LEN = prove
 (`!k emb s sg A L.
        beal_spectral_field k /\ beal_spectral_input k emb s /\
        sg IN complex_embeddings k /\
        beal_cal_gs_orth (beal_cal_coord (beal_spectral_input_m s))
                         (beal_cal_coord (beal_spectral_input_m s))
                         (beal_cal_gs_front (beal_spectral_input_m s)) A L /\
        (!i j. i IN beal_cal_x_coord (beal_spectral_input_m s) /\
               j IN beal_cal_coord (beal_spectral_input_m s)
               ==> A (ixinl i) j = beal_cal_gs_c s sg i j)
        ==> sum (beal_cal_x_coord (beal_spectral_input_m s))
                (\i. beal_cal_gs_orth_len
                       (beal_cal_coord (beal_spectral_input_m s))
                       (beal_cal_coord (beal_spectral_input_m s))
                       A L (ixinl i)) =
            beal_cal_gs_local_j s sg`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`beal_cal_coord (beal_spectral_input_m s)`;
    `beal_cal_coord (beal_spectral_input_m s)`;
    `beal_cal_x_coord (beal_spectral_input_m s)`;
    `beal_cal_gs_front (beal_spectral_input_m s)`;
    `A:idx->idx->complex`; `L:idx->idx->complex`; `ixinl`]
   BEAL_CAL_GS_ORTH_INITIAL) THEN
  ASM_SMT_TAC[BEAL_CAL_COORD_FINITE; BEAL_CAL_X_COORD_FINITE; TR_BASIC_IXSUM_INJ;
    beal_cal_coord; TR_BASIC_IN_IXSUM; IN_IMAGE; BEAL_CAL_GS_FRONT_LT;
    BEAL_CAL_GS_VOL_CONG; BEAL_CAL_GS_VOL_C]);;

let BEAL_CAL_GS_EXISTS_PURE_LEMMA_1 = prove
 (`!(m:num) U t i j.
        t <= U /\ i IN beal_cal_coord m /\ j IN beal_cal_coord m /\
        beal_cal_gs_front m j < beal_cal_gs_front m i
        ==> beal_cal_pure_h U t i <= beal_cal_pure_h U t j`,
  ASM_SMT_TAC[beal_cal_coord; TR_BASIC_IN_IXSUM; TR_BASIC_IN_IXNUMS;
    BEAL_CAL_GS_FRONT_CLAUSES; BEAL_CAL_PURE_H; BEAL_CAL_GS_X_ENUM_LT]);;

(* The lengths of an orthogonalization of a square matrix of determinant 1   *)
(* add up to 0 (BEAL_CAL_GS_ORTH_TOTAL, BEAL_CAL_GS_VOL_ZERO)                *)
let BEAL_CAL_GS_ORTH_TOTAL_ZERO = prove
 (`!X (r:idx->num) (A:idx->idx->complex) L.
        beal_cal_gs_orth X X r A L
        ==> FINITE X /\ ring_det complex_ring X A = Cx(&1)
            ==> sum X (\x. beal_cal_gs_orth_len X X A L x) = &0`,
  ASM_SMT_TAC[BEAL_CAL_GS_ORTH_TOTAL; BEAL_CAL_GS_VOL_ZERO]);;

let BEAL_CAL_GS_EXISTS_PURE = prove
 (`!k emb s U t w.
        beal_spectral_field k /\ beal_spectral_input k emb s /\ t <= U
        ==> ?V. beal_cal_act_vol k (beal_spectral_input_m s)
                  (beal_cal_act_pure k s U t) w V /\
                beal_cal_act_vol_pred k (beal_spectral_input_m s)
                  (beal_cal_act_pure k s U t) V =
                (U - t) *
                &(extension_degree (subfield_generated k {},k) I) *
                beal_spectral_input_j k s`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[beal_cal_act_pure] THEN
  MP_TAC(ISPECL
   [`k:complex ring`; `beal_spectral_input_m s`; `beal_cal_cipher k s`;
    `beal_cal_pure_h U t`; `w:real`;
    `beal_cal_gs_front (beal_spectral_input_m s)`;
    `\sg:complex->complex. (U - t) * beal_cal_gs_local_j s sg`]
   BEAL_CAL_GS_LIFT_X_ONLY) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[BEAL_SPECTRAL_FIELD_NUMBER_FIELD] THEN
    REPEAT CONJ_TAC THENL
     [REPEAT STRIP_TAC THEN ASM_SIMP_TAC[BEAL_CAL_CIPHER];
      ASM_SIMP_TAC[BEAL_CAL_CIPHER_DET];
      MESON_TAC[BEAL_CAL_GS_FRONT_INJECTIVE];
      REPEAT STRIP_TAC THEN ASM_SIMP_TAC[BEAL_CAL_GS_EXISTS_PURE_LEMMA_1];
      ALL_TAC] THEN
    REPEAT GEN_TAC THEN
    STRIP_TAC THEN
    ABBREV_TAC
     `A = \(p:idx) (q:idx). (sg:complex->complex) (beal_cal_cipher k s p q)` THEN
    FIRST_ASSUM(MP_TAC o MATCH_MP BEAL_CAL_GS_ORTH_TOTAL_ZERO) THEN
    ANTS_TAC THENL
     [ASM_SMT_TAC[BEAL_CAL_COORD_FINITE; BEAL_CAL_GS_DET_MAP; BEAL_CAL_CIPHER;
       BEAL_CAL_CIPHER_DET];
      ALL_TAC] THEN
    MP_TAC(SPEC_ALL BEAL_CAL_GS_HEAD_LEN) THEN
    ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
     [ASM_SMT_TAC[BEAL_CAL_GS_ROWS_CIPHER; BEAL_CAL_IN_COORD; TR_BASIC_IXCASE];
      ALL_TAC] THEN
    SIMP_TAC[beal_cal_coord; CONJUNCT1 TR_TENSOR_SUM_IXSUM_LEMMA;
             BEAL_CAL_X_COORD_FINITE; TR_BASIC_FINITE_IXNUMS;
             BEAL_CAL_PURE_H; SUM_LMUL] THEN
    CONV_TAC REAL_RING;
    ALL_TAC] THEN
  ASM_SMT_TAC[SUM_LMUL; BEAL_CAL_GS_SUM_LOCAL_J]);;

(* For every v: the determinant of a flag is 1 *)
let BEAL_CAL_GS_BASIS_A_DET = prove
 (`!k emb s v sg.
        beal_spectral_field k /\ beal_spectral_input k emb s /\
        sg IN complex_embeddings k
        ==> ring_det complex_ring (beal_cal_coord (beal_spectral_input_m s))
                     (beal_cal_gs_basis_a k s v sg) =
            Cx(&1)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[beal_cal_gs_basis_a] THEN
  ASM_SMT_TAC[BEAL_CAL_GS_DET_MAP; BEAL_CAL_CIPHER_FLAG; BEAL_CAL_CIPHER_FLAG_DET]);;

(* The first rows of beal_cal_gs_basis_a k s v sg are C (for every v)        *)
let BEAL_CAL_GS_BASIS_A_HEAD = prove
 (`!k emb s v sg.
        beal_spectral_field k /\ beal_spectral_input k emb s /\
        sg IN complex_embeddings k
        ==> !i j. i IN beal_cal_x_coord (beal_spectral_input_m s) /\
                  j IN beal_cal_coord (beal_spectral_input_m s)
                  ==> beal_cal_gs_basis_a k s v sg (ixinl i) j =
                      beal_cal_gs_c s sg i j`,
  ASM_SMT_TAC[BEAL_SPECTRAL_FIELD_HOM_CLAUSES; BEAL_CAL_ARCH_APPROX_EMBEDDING_HOM;
    BEAL_SPECTRAL_FIELD_INT_CLAUSES; beal_cal_mat_vec2; BEAL_SPECTRAL_INPUT_L_IX_INT;
    BEAL_CAL_X_COORD_ROWS; BEAL_SPECTRAL_FIELD_INT_CLOSED; beal_cal_coord;
    TR_BASIC_IN_IXSUM; BEAL_CAL_GS_BASIS_A; BEAL_CAL_CIPHER_FLAG_CLAUSES;
    BEAL_CAL_GS_C_CLAUSES]);;

(* beal_cal_gs_seg is injective on ixsum (beal_cal_x_coord m) {ixunit} *)
let BEAL_CAL_GS_SEG_INJECTIVE = prove
 (`!(m:num) i j.
        i IN ixsum (beal_cal_x_coord m) {ixunit} /\
        j IN ixsum (beal_cal_x_coord m) {ixunit} /\
        beal_cal_gs_seg i = beal_cal_gs_seg j
        ==> i = j`,
  ASM_SMT_TAC[TR_BASIC_IN_IXSUM; BEAL_CAL_GS_SEG_CLAUSES; TR_BASIC_IXSUM_INJ]);;

let BEAL_CAL_GS_SEG_LT_LEMMA_1 = prove
 (`(!(m:num) x.
        x IN beal_cal_x_coord m
        ==> ixinl x IN
            IMAGE beal_cal_gs_seg (ixsum (beal_cal_x_coord m) {ixunit})) /\
   (!m:num. ixinr (Ixn 0) IN
            IMAGE beal_cal_gs_seg (ixsum (beal_cal_x_coord m) {ixunit}))`,
  REWRITE_TAC[IN_IMAGE] THEN REPEAT STRIP_TAC THENL
   [EXISTS_TAC `ixinl (x:idx)`; EXISTS_TAC `ixinr ixunit`] THEN
  ASM_REWRITE_TAC[BEAL_CAL_GS_SEG_CLAUSES; TR_BASIC_IXINL_IN_IXSUM;
                  IN_SING]);;

let BEAL_CAL_GS_SEG_LT = prove
 (`!(m:num) i j.
        i IN ixsum (beal_cal_x_coord m) {ixunit} /\
        j IN beal_cal_coord m /\
        ~(j IN IMAGE beal_cal_gs_seg (ixsum (beal_cal_x_coord m) {ixunit}))
        ==> beal_cal_gs_front m (beal_cal_gs_seg i) < beal_cal_gs_front m j`,
  ASM_SMT_TAC[beal_cal_coord; TR_BASIC_IN_IXSUM; TR_BASIC_IN_IXNUMS;
    BEAL_CAL_GS_SEG_LT_LEMMA_1; BEAL_CAL_GS_SEG_CLAUSES; BEAL_CAL_GS_FRONT_CLAUSES;
    BEAL_CAL_GS_X_ENUM_LT]);;

(* The rows beal_cal_gs_seg i of beal_cal_gs_basis_a k s v sg are the rows   *)
(* C and beal_cal_gs_flg s v * Y (entry by entry)                            *)
let BEAL_CAL_GS_SEG_ROWS = prove
 (`!k emb s v sg.
        beal_spectral_field k /\ beal_spectral_input k emb s /\
        v IN tr_arith_fin_place k /\ sg IN complex_embeddings k
        ==> !i j. i IN ixsum (beal_cal_x_coord (beal_spectral_input_m s))
                             {ixunit} /\
                  j IN beal_cal_coord (beal_spectral_input_m s)
                  ==> beal_cal_gs_basis_a k s v sg (beal_cal_gs_seg i) j =
                      ixcase (beal_cal_gs_c s sg)
                             (rmatrix_mul complex_ring {ixunit} (ixnums 2)
                                (beal_cal_coord (beal_spectral_input_m s))
                                (beal_cal_gs_flg s v) beal_cal_gs_y) i j`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`k:complex ring`; `sg:complex->complex`]
    BEAL_SPECTRAL_FIELD_HOM_CLAUSES) THEN
  ASM_SIMP_TAC[BEAL_CAL_ARCH_APPROX_EMBEDDING_HOM] THEN
  STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP BEAL_SPECTRAL_FIELD_INT_CLAUSES) THEN
  REWRITE_TAC[IMP_CONJ; RIGHT_FORALL_IMP_THM; TR_BASIC_IN_IXSUM; IN_SING] THEN
  GEN_TAC THEN STRIP_TAC THEN X_GEN_TAC `j:idx` THEN DISCH_TAC THEN
  ASM_REWRITE_TAC[BEAL_CAL_GS_SEG_CLAUSES; TR_BASIC_IXCASE] THENL
   [ASM_SIMP_TAC[BEAL_CAL_GS_BASIS_A_HEAD];
    ALL_TAC] THEN
  ASM_SIMP_TAC[BEAL_CAL_GS_MUL_IXNUMS_2; IN_SING; BEAL_CAL_GS_FLG;
               BEAL_CAL_GS_BASIS_A] THEN
  UNDISCH_TAC `j IN beal_cal_coord (beal_spectral_input_m s)` THEN
  REWRITE_TAC[beal_cal_coord; TR_BASIC_IN_IXSUM; BEAL_CAL_GS_IXNUMS_2] THEN
  STRIP_TAC THEN
  ASM_SIMP_TAC[BEAL_CAL_CIPHER_FLAG_CLAUSES; BEAL_CAL_GS_Y_CLAUSES; BEAL_CAL_GS_IXNUMS_2;
    BEAL_CAL_MAT_VEC2; beal_cal_gs_alpha; COMPLEX_MUL_RZERO; COMPLEX_MUL_RID;
    COMPLEX_ADD_LID; COMPLEX_ADD_RID]);;

(* The Gram determinant of these rows (alpha Xi^-1 alpha^T written out) *)
let BEAL_CAL_GS_SEG_DET = prove
 (`!k emb s v sg.
        beal_spectral_field k /\ beal_spectral_input k emb s /\
        v IN tr_arith_fin_place k /\ sg IN complex_embeddings k
        ==> ring_det complex_ring
              (ixsum (beal_cal_x_coord (beal_spectral_input_m s)) {ixunit})
              (beal_cal_gs_gram
                 (ixsum (beal_cal_x_coord (beal_spectral_input_m s)) {ixunit})
                 (beal_cal_coord (beal_spectral_input_m s))
                 (\i j. beal_cal_gs_basis_a k s v sg (beal_cal_gs_seg i) j)) =
            ring_det complex_ring (ixnums 2) (beal_cal_gs_xi s sg) *
            vsum (ixnums 2)
                 (\b. vsum (ixnums 2)
                           (\a. beal_cal_gs_alpha s v a *
                                rmatrix_inv complex_ring (ixnums 2)
                                  (beal_cal_gs_xi s sg) a b) *
                      beal_cal_gs_alpha s v b)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `beal_cal_gs_gram
      (ixsum (beal_cal_x_coord (beal_spectral_input_m s)) {ixunit})
      (beal_cal_coord (beal_spectral_input_m s))
      (\i j. beal_cal_gs_basis_a k s v sg (beal_cal_gs_seg i) j) =
    beal_cal_gs_gram
      (ixsum (beal_cal_x_coord (beal_spectral_input_m s)) {ixunit})
      (beal_cal_coord (beal_spectral_input_m s))
      (ixcase (beal_cal_gs_c s sg)
              (rmatrix_mul complex_ring {ixunit} (ixnums 2)
                 (beal_cal_coord (beal_spectral_input_m s))
                 (beal_cal_gs_flg s v) beal_cal_gs_y))`
  SUBST1_TAC THENL
   [ASM_SMT_TAC[BEAL_CAL_GS_GRAM_CONG; BEAL_CAL_GS_SEG_ROWS];
    ALL_TAC] THEN
  ASM_SIMP_TAC[BEAL_CAL_GS_DET_GRAM_ROWS; FINITE_SING; RING_DET_SING; COMPLEX_RING_CLAUSES;
    IN_UNIV; BEAL_HERMITIAN_MUL_COMPONENT; TR_BASIC_FINITE_IXNUMS; IN_SING;
    RMATRIX_ADJOINT_COMPONENT; BEAL_CAL_GS_FLG; beal_cal_gs_alpha; CNJ_CX]);;

let BEAL_CAL_GS_SEG_LEN = prove
 (`!k emb s v sg L.
        beal_spectral_field k /\ beal_spectral_input k emb s /\
        v IN tr_arith_fin_place k /\ sg IN complex_embeddings k /\
        beal_cal_gs_orth (beal_cal_coord (beal_spectral_input_m s))
                         (beal_cal_coord (beal_spectral_input_m s))
                         (beal_cal_gs_front (beal_spectral_input_m s))
                         (beal_cal_gs_basis_a k s v sg) L
        ==> sum (beal_cal_x_coord (beal_spectral_input_m s))
                (\i. beal_cal_gs_orth_len
                       (beal_cal_coord (beal_spectral_input_m s))
                       (beal_cal_coord (beal_spectral_input_m s))
                       (beal_cal_gs_basis_a k s v sg) L (ixinl i)) +
            beal_cal_gs_orth_len
              (beal_cal_coord (beal_spectral_input_m s))
              (beal_cal_coord (beal_spectral_input_m s))
              (beal_cal_gs_basis_a k s v sg) L (ixinr (Ixn 0)) =
            beal_cal_gs_local_j s sg / &2 +
            beal_spectral_flag_fee (beal_spectral_input_flag s v)
                                   (beal_spectral_input_xi s sg)`,
  REPEAT STRIP_TAC THEN
  ABBREV_TAC
   `Z = ixsum (beal_cal_x_coord (beal_spectral_input_m s)) {ixunit}` THEN
  SUBGOAL_THEN
   `FINITE (Z:idx->bool) /\
    (!z. z IN Z
         ==> beal_cal_gs_seg z IN beal_cal_coord (beal_spectral_input_m s))`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[TR_BASIC_FINITE_IXSUM; BEAL_CAL_X_COORD_FINITE; FINITE_SING;
     TR_BASIC_IN_IXSUM; BEAL_CAL_GS_SEG_CLAUSES; BEAL_CAL_IN_COORD;
     BEAL_CAL_GS_IXNUMS_2];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`beal_cal_coord (beal_spectral_input_m s)`;
    `beal_cal_coord (beal_spectral_input_m s)`; `Z:idx->bool`;
    `beal_cal_gs_front (beal_spectral_input_m s)`;
    `beal_cal_gs_basis_a k s v sg`; `L:idx->idx->complex`;
    `beal_cal_gs_seg`] BEAL_CAL_GS_ORTH_INITIAL) THEN
  ASM_REWRITE_TAC[BEAL_CAL_COORD_FINITE] THEN ANTS_TAC THENL
   [ASM_SMT_TAC[BEAL_CAL_GS_SEG_INJECTIVE; BEAL_CAL_GS_SEG_LT];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `~(ring_det complex_ring Z
        (beal_cal_gs_gram Z (beal_cal_coord (beal_spectral_input_m s))
           (\z y. beal_cal_gs_basis_a k s v sg (beal_cal_gs_seg z) y)) =
      Cx(&0))`
  MP_TAC THENL
   [FIRST_ASSUM(MP_TAC o ISPECL [`beal_cal_coord (beal_spectral_input_m s)`;
      `beal_cal_gs_basis_a k s v sg`] o MATCH_MP BEAL_CAL_GS_GRAM_ROWS) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    MP_TAC(ISPECL
     [`Z:idx->bool`;
      `rmatrix_reindex beal_cal_gs_seg beal_cal_gs_seg Z Z
         (beal_cal_gs_gram (beal_cal_coord (beal_spectral_input_m s))
            (beal_cal_coord (beal_spectral_input_m s))
            (beal_cal_gs_basis_a k s v sg))`] RING_DET_POSDEF) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN MATCH_MP_TAC RMATRIX_POSDEF_REINDEX THEN
      EXISTS_TAC `beal_cal_coord (beal_spectral_input_m s)` THEN
      ASM_REWRITE_TAC[BEAL_CAL_COORD_FINITE; SUBSET; FORALL_IN_IMAGE] THEN
      ASM_SMT_TAC[BEAL_CAL_GS_SEG_INJECTIVE; BEAL_CAL_GS_ORTH_POS];
      DISCH_THEN(fun th -> DISCH_TAC THEN MP_TAC th) THEN
      ASM_REWRITE_TAC[RE_CX; REAL_LT_REFL]];
    ALL_TAC] THEN
  DISCH_THEN(fun th -> DISCH_THEN(fun eq -> MP_TAC th THEN MP_TAC eq)) THEN
  REWRITE_TAC[beal_cal_gs_vol] THEN
  MP_TAC(SPEC_ALL BEAL_CAL_GS_SEG_DET) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  EXPAND_TAC "Z" THEN
  SIMP_TAC[CONJUNCT1 TR_TENSOR_SUM_IXSUM_LEMMA; BEAL_CAL_X_COORD_FINITE;
           FINITE_SING; SUM_SING; BEAL_CAL_GS_SEG_CLAUSES] THEN
  DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[COMPLEX_ENTIRE; DE_MORGAN_THM; COMPLEX_NORM_MUL; GSYM COMPLEX_NORM_ZERO] THEN
  STRIP_TAC THEN
  ASM_SIMP_TAC[LIB_RLOG_MUL; beal_cal_gs_local_j; beal_spectral_flag_fee;
    BEAL_CAL_GS_XI_DET] THEN
  MP_TAC(ISPECL
   [`s:beal_input`; `sg:complex->complex`;
    `Cx(real_of_int
         (FST(beal_spectral_flag_alpha (beal_spectral_input_flag s v)))),
     Cx(real_of_int
         (SND(beal_spectral_flag_alpha (beal_spectral_input_flag s v))))`]
   BEAL_CAL_GS_XI_INV_FORM) THEN
  ASM_SMT_TAC[BEAL_HERMITIAN_VSUM_IXNUMS_2; BEAL_CAL_MAT_VEC2; BEAL_CAL_GS_ALPHA]);;

let BEAL_CAL_GS_PRED_FLAG = prove
 (`!k emb s v sg U t L.
        beal_spectral_field k /\ beal_spectral_input k emb s /\
        v IN tr_arith_fin_place k /\ sg IN complex_embeddings k /\
        beal_cal_gs_orth (beal_cal_coord (beal_spectral_input_m s))
                         (beal_cal_coord (beal_spectral_input_m s))
                         (beal_cal_gs_front (beal_spectral_input_m s))
                         (beal_cal_gs_basis_a k s v sg) L
        ==> sum (beal_cal_coord (beal_spectral_input_m s))
                (\i. beal_cal_flag_h s U t v i *
                     beal_cal_gs_orth_len
                       (beal_cal_coord (beal_spectral_input_m s))
                       (beal_cal_coord (beal_spectral_input_m s))
                       (beal_cal_gs_basis_a k s v sg) L i) =
            (U - t) * beal_cal_gs_local_j s sg +
            beal_spectral_flag_w (beal_spectral_input_flag s v) *
            beal_spectral_flag_fee (beal_spectral_input_flag s v)
                                   (beal_spectral_input_xi s sg)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP BEAL_CAL_GS_ORTH_TOTAL_ZERO) THEN
  ASM_SIMP_TAC[BEAL_CAL_COORD_FINITE; BEAL_CAL_GS_BASIS_A_DET] THEN
  MP_TAC(SPECL
   [`k:complex ring`; `emb:(complex->bool)->complex->real`; `s:beal_input`;
    `sg:complex->complex`; `beal_cal_gs_basis_a k s v sg`;
    `L:idx->idx->complex`] BEAL_CAL_GS_HEAD_LEN) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[BEAL_CAL_GS_BASIS_A_HEAD];
    ALL_TAC] THEN
  MP_TAC(SPEC_ALL BEAL_CAL_GS_SEG_LEN) THEN
  ASM_REWRITE_TAC[beal_cal_coord] THEN
  SIMP_TAC[CONJUNCT1 TR_TENSOR_SUM_IXSUM_LEMMA; BEAL_CAL_X_COORD_FINITE;
           TR_BASIC_FINITE_IXNUMS; BEAL_CAL_GS_SUM_IXNUMS_2;
           BEAL_CAL_FLAG_H; SUM_LMUL] THEN
  REWRITE_TAC[GSYM beal_cal_coord] THEN
  CONV_TAC REAL_RING);;

let BEAL_CAL_GS_FLAG_H_FRONT = prove
 (`!s v U t i j.
        t + beal_spectral_flag_w (beal_spectral_input_flag s v) / &2 <= U /\
        i IN beal_cal_coord (beal_spectral_input_m s) /\
        j IN beal_cal_coord (beal_spectral_input_m s) /\
        beal_cal_gs_front (beal_spectral_input_m s) j <
        beal_cal_gs_front (beal_spectral_input_m s) i
        ==> beal_cal_flag_h s U t v i <= beal_cal_flag_h s U t v j`,
  ASM_SMT_TAC[BEAL_SPECTRAL_FLAG_W_NONNEG; beal_cal_coord; TR_BASIC_IN_IXSUM;
    TR_BASIC_IN_IXNUMS; BEAL_CAL_GS_FRONT_CLAUSES; BEAL_CAL_FLAG_H;
    BEAL_CAL_GS_X_ENUM_LT]);;

(* The sum of the fees over the embeddings                                   *)
let BEAL_CAL_GS_SUM_FEE = prove
 (`!k s v. beal_spectral_field k
           ==> sum (complex_embeddings k)
                   (\sg. beal_spectral_flag_fee (beal_spectral_input_flag s v)
                                                (beal_spectral_input_xi s sg)) =
               &(extension_degree (subfield_generated k {},k) I) *
               beal_spectral_input_s k s v`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP COMPLEX_EMBEDDINGS_HAS_SIZE o
    MATCH_MP BEAL_SPECTRAL_FIELD_NUMBER_FIELD) THEN
  REWRITE_TAC[HAS_SIZE] THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[beal_spectral_input_s] THEN
  ASM_CASES_TAC
   `extension_degree (subfield_generated (k:complex ring) {},k) I = 0` THENL
   [ASM_SMT_TAC[CARD_EQ_0; SUM_CLAUSES];
    POP_ASSUM MP_TAC THEN REWRITE_TAC[GSYM REAL_OF_NUM_EQ] THEN
    CONV_TAC REAL_FIELD]);;

let BEAL_CAL_GS_EXISTS_MIX = prove
 (`!k emb s v U t w.
        beal_spectral_field k /\ beal_spectral_input k emb s /\
        v IN tr_arith_fin_place k /\
        &0 <= t - beal_spectral_flag_w (beal_spectral_input_flag s v) / &2 /\
        t + beal_spectral_flag_w (beal_spectral_input_flag s v) / &2 <= U
        ==> ?V. beal_cal_act_vol k (beal_spectral_input_m s)
                  (beal_cal_act_mix k s U t v) w V /\
                beal_cal_act_vol_pred k (beal_spectral_input_m s)
                  (beal_cal_act_mix k s U t v) V =
                (U - t) *
                &(extension_degree (subfield_generated k {},k) I) *
                beal_spectral_input_j k s +
                &(extension_degree (subfield_generated k {},k) I) *
                beal_spectral_flag_w (beal_spectral_input_flag s v) *
                beal_spectral_input_s k s v +
                &(extension_degree (subfield_generated k {},k) I) *
                sum (beal_cal_coord (beal_spectral_input_m s))
                    (\i. beal_cal_flag_h s U t v i) *
                beal_cal_gs_toll w (&1)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`k:complex ring`; `beal_spectral_input_m s`;
    `beal_cal_act_mix k s U t v`; `w:real`; `&1`;
    `beal_cal_flag_h s U t v`;
    `beal_cal_gs_front (beal_spectral_input_m s)`;
    `beal_cal_gs_basis_a k s v`;
    `\sg:complex->complex.
        (U - t) * beal_cal_gs_local_j s sg +
        beal_spectral_flag_w (beal_spectral_input_flag s v) *
        beal_spectral_flag_fee (beal_spectral_input_flag s v)
                               (beal_spectral_input_xi s sg)`]
   BEAL_CAL_GS_EXISTS_LIFT) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[BEAL_SPECTRAL_FIELD_NUMBER_FIELD;
                 BEAL_CAL_ACT_MIX_CLAUSES] THEN
    REPEAT CONJ_TAC THENL
     [ASM_SIMP_TAC[BEAL_CAL_ACT_MIX];
      ASM_SMT_TAC[beal_cal_letter; TR_BASIC_IN_IXSUM; BEAL_CAL_GS_EMBEDDING_01;
        BEAL_CAL_MAT_FROM_BLOCKS; BEAL_CAL_GS_BASIS_A; COMPLEX_MUL_LID];
      REPEAT STRIP_TAC THEN ASM_SIMP_TAC[BEAL_CAL_GS_BASIS_A_DET];
      DISCH_THEN(K ALL_TAC) THEN X_GEN_TAC `j:idx` THEN DISCH_TAC THEN
      MP_TAC(SPECL
       [`k:complex ring`; `s:beal_input`; `U:real`; `t:real`;
        `v:complex->bool`; `ixinl (j:idx)`] BEAL_CAL_ACT_MIX_H_MEM) THEN
      ASM_SIMP_TAC[BEAL_CAL_ACT_MIX_CLAUSES; TR_BASIC_IXCASE];
      MESON_TAC[BEAL_CAL_GS_FRONT_INJECTIVE];
      ASM_SMT_TAC[BEAL_CAL_GS_FLAG_H_FRONT];
      REPEAT STRIP_TAC THEN ASM_SIMP_TAC[BEAL_CAL_GS_PRED_FLAG]];
    ALL_TAC] THEN
  MATCH_MP_TAC MONO_EXISTS THEN GEN_TAC THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[] THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP COMPLEX_EMBEDDINGS_HAS_SIZE o
    MATCH_MP BEAL_SPECTRAL_FIELD_NUMBER_FIELD) THEN
  REWRITE_TAC[HAS_SIZE] THEN STRIP_TAC THEN
  ASM_SIMP_TAC[SUM_ADD; SUM_LMUL; BEAL_CAL_GS_SUM_LOCAL_J;
               BEAL_CAL_GS_SUM_FEE] THEN
  REAL_ARITH_TAC);;

(* The toll tends to 0 (log (&D): the limit does not see D = 0) *)
let BEAL_CAL_GS_TENDSTO_TOLL = prove
 (`((\D:num. beal_cal_gs_toll (-- &2 * log (&D)) (&1)) ---> &0) sequentially`,
  MATCH_MP_TAC REALLIM_NULL_COMPARISON THEN
  EXISTS_TAC `\n:num. inv(&n)` THEN
  REWRITE_TAC[REALLIM_1_OVER_N; EVENTUALLY_SEQUENTIALLY] THEN
  EXISTS_TAC `1` THEN X_GEN_TAC `D:num` THEN DISCH_TAC THEN
  REWRITE_TAC[beal_cal_gs_toll; REAL_POW_ONE; REAL_MUL_LID] THEN
  SUBGOAL_THEN
   `&0 < exp (&2 * -- &2 * log (&D)) /\
    exp (&2 * -- &2 * log (&D)) <= inv(&D)`
  MP_TAC THENL
   [ASM_SMT_TAC[REAL_EXP_POS_LT; REAL_EXP_MONO_LE; REAL_EXP_NEG; EXP_LOG; LOG_POS];
    ALL_TAC] THEN
  ASM_SMT_TAC[LOG_LE; LOG_POS]);;

(* Gives the second conjunct of beal_cal_moves_api (the mixed move) *)
let BEAL_CAL_GS_EVENTUALLY_MIX = prove
 (`!k emb s v U t e.
        beal_spectral_field k /\ beal_spectral_input k emb s /\
        v IN tr_arith_fin_place k /\
        &0 <= t - beal_spectral_flag_w (beal_spectral_input_flag s v) / &2 /\
        t + beal_spectral_flag_w (beal_spectral_input_flag s v) / &2 <= U /\
        &0 < e
        ==> ?D0:num. !D:num. D0 <= D
              ==> ?V. beal_cal_act_vol k (beal_spectral_input_m s)
                        (beal_cal_act_mix k s U t v) (-- &2 * log (&D)) V /\
                      beal_cal_act_vol_pred k (beal_spectral_input_m s)
                        (beal_cal_act_mix k s U t v) V <=
                      (U - t) *
                      &(extension_degree (subfield_generated k {},k) I) *
                      beal_spectral_input_j k s +
                      &(extension_degree (subfield_generated k {},k) I) *
                      beal_spectral_flag_w (beal_spectral_input_flag s v) *
                      beal_spectral_input_s k s v + e`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPEC
   `&(extension_degree (subfield_generated (k:complex ring) {},k) I) *
    sum (beal_cal_coord (beal_spectral_input_m s))
        (\i. beal_cal_flag_h s U t v i)`
   (MATCH_MP REALLIM_LMUL BEAL_CAL_GS_TENDSTO_TOLL)) THEN
  REWRITE_TAC[REAL_MUL_RZERO; REALLIM_SEQUENTIALLY; REAL_SUB_RZERO] THEN
  DISCH_THEN(MP_TAC o SPEC `e:real`) THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `N:num` THEN DISCH_TAC THEN
  X_GEN_TAC `D:num` THEN DISCH_TAC THEN
  MP_TAC(SPECL
   [`k:complex ring`; `emb:(complex->bool)->complex->real`; `s:beal_input`;
    `v:complex->bool`; `U:real`; `t:real`; `-- &2 * log (&D)`]
   BEAL_CAL_GS_EXISTS_MIX) THEN
  ASM_SMT_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The negative move. The two padded rows allow a unimodular completion;     *)
(* the initial segment (beal_cal_gs_sent) is the pair n Y + [B I] C, and B   *)
(* is chosen by archimedean rounding so that this pair approximates n times  *)
(* the projected rows.                                                       *)
(* ------------------------------------------------------------------------- *)

let BEAL_CAL_GS_BACKWARD_DET = prove
 (`!k emb s (n:num) B.
        beal_spectral_field k /\ beal_spectral_input k emb s /\
        (!i j. i IN ixnums 2 /\ j IN ixnums (beal_spectral_input_m s)
               ==> B i j IN ring_carrier (ring_of_integers k))
        ==> ring_det (ring_of_integers k)
                     (beal_cal_coord (beal_spectral_input_m s))
                     (beal_cal_gs_backward k s n B) =
            ring_1 (ring_of_integers k)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPEC_ALL BEAL_CAL_GS_BACKWARD_FACTOR) THEN
  ASM_SIMP_TAC[BEAL_HERMITIAN_DET_MUL; BEAL_CAL_COORD_FINITE; BEAL_CAL_CIPHER;
    BEAL_CAL_CIPHER_DET; BEAL_CAL_GS_INT_DET; BEAL_CAL_GS_BACKWARD_FACTOR_DET;
    BEAL_SPECTRAL_FIELD_INT_CLAUSES; COMPLEX_MUL_LID]);;

(* The triple beal_cal_gs_negative_move k s n B is a transmission            *)
let BEAL_CAL_GS_NEGATIVE_MOVE = prove
 (`!k emb s (n:num) B.
        beal_spectral_field k /\ beal_spectral_input k emb s /\ 0 < n /\
        (!i j. i IN ixnums 2 /\ j IN ixnums (beal_spectral_input_m s)
               ==> B i j IN ring_carrier (ring_of_integers k))
        ==> beal_cal_trans k s (beal_cal_gs_negative_move k s n B)`,
  REPEAT STRIP_TAC THEN
  ASM_REWRITE_TAC[beal_cal_trans; BEAL_CAL_GS_NEGATIVE_MOVE_CLAUSES] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP BEAL_SPECTRAL_FIELD_INT_CLAUSES) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP BEAL_SPECTRAL_FIELD_INT_CLOSED) THEN
  SUBGOAL_THEN
   `!i j. i IN ixnums 2 /\
          j IN beal_cal_x_coord (beal_spectral_input_m s)
          ==> ixcase ((B:idx->idx->complex) i)
                     (\j. if i = j then Cx(&1) else Cx(&0)) j IN
              ring_carrier (ring_of_integers k)`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[beal_cal_x_coord; TR_BASIC_IN_IXSUM; TR_BASIC_IXCASE];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [REWRITE_TAC[BEAL_CAL_GS_BACKWARD_INTEGER];
    ASM_SMT_TAC[BEAL_CAL_GS_BACKWARD_DET; RING_UNIT_1];
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    MP_TAC(SPEC_ALL BEAL_CAL_GS_BACKWARD_ROW) THEN
    ASM_SIMP_TAC[] THEN DISCH_THEN(K ALL_TAC) THEN
    GEN_REWRITE_TAC LAND_CONV [COMPLEX_ADD_SYM] THEN ASM_SIMP_TAC[BEAL_CAL_GS_INT_SUM;
      BEAL_CAL_X_COORD_FINITE; BEAL_CAL_CIPHER; BEAL_CAL_IN_COORD]]);;

(* sent = n . Y + [B, 1] * C, with the image of B under sg and [B, 1] by     *)
(* columns (entry by entry)                                                  *)
let BEAL_CAL_GS_SENT_EQ = prove
 (`!k emb s (n:num) B sg.
        beal_spectral_field k /\ beal_spectral_input k emb s /\
        (!i j. i IN ixnums 2 /\ j IN ixnums (beal_spectral_input_m s)
               ==> B i j IN ring_carrier (ring_of_integers k)) /\
        sg IN complex_embeddings k
        ==> !i j. i IN ixnums 2 /\
                  j IN beal_cal_coord (beal_spectral_input_m s)
                  ==> beal_cal_gs_sent k s n B sg i j =
                      Cx(&n) * beal_cal_gs_y i j +
                      rmatrix_mul complex_ring (ixnums 2)
                        (beal_cal_x_coord (beal_spectral_input_m s))
                        (beal_cal_coord (beal_spectral_input_m s))
                        (\p. ixcase (\q. sg (B p q))
                                    (\q. if p = q then Cx(&1) else Cx(&0)))
                        (beal_cal_gs_c s sg) i j`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_CAL_ARCH_APPROX_EMBEDDING_HOM) THEN
  MP_TAC(SPECL [`k:complex ring`; `sg:complex->complex`]
    BEAL_SPECTRAL_FIELD_HOM_CLAUSES) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP BEAL_SPECTRAL_FIELD_CLOSED) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP BEAL_SPECTRAL_FIELD_INT_CLOSED) THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPEC_ALL BEAL_CAL_GS_BACKWARD_ROW) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SPECL [`i:idx`; `j:idx`]) THEN
  ASM_REWRITE_TAC[BEAL_CAL_GS_SENT] THEN DISCH_THEN SUBST1_TAC THEN
  SUBGOAL_THEN
   `!l. l IN beal_cal_coord (beal_spectral_input_m s)
        ==> beal_cal_cipher k s l j IN ring_carrier k /\
            sg (beal_cal_cipher k s l j) =
            ixcase (beal_cal_gs_c s sg) beal_cal_gs_y l j`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[BEAL_CAL_CIPHER; BEAL_CAL_GS_ROWS_CIPHER];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!x. x IN beal_cal_x_coord (beal_spectral_input_m s)
        ==> ixcase ((B:idx->idx->complex) i)
                   (\q. if i = q then Cx(&1) else Cx(&0)) x IN
            ring_carrier k /\
            sg (ixcase (B i) (\q. if i = q then Cx(&1) else Cx(&0)) x) =
            ixcase (\q. sg (B i q))
                   (\q. if i = q then Cx(&1) else Cx(&0)) x`
  ASSUME_TAC THENL
   [REWRITE_TAC[beal_cal_x_coord; TR_BASIC_IN_IXSUM] THEN
    GEN_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[TR_BASIC_IXCASE] THENL
     [FIRST_X_ASSUM(MATCH_MP_TAC o GEN_REWRITE_RULE I [SUBSET]) THEN
      ASM_SIMP_TAC[];
      COND_CASES_TAC THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:complex ring`; `sg:complex->complex`;
    `beal_cal_x_coord (beal_spectral_input_m s)`;
    `\x. ixcase ((B:idx->idx->complex) i)
                (\q. if i = q then Cx(&1) else Cx(&0)) x *
         beal_cal_cipher k s (ixinl x) j`] BEAL_CAL_GS_HOM_VSUM) THEN
  ASM_REWRITE_TAC[BEAL_CAL_X_COORD_FINITE] THEN ANTS_TAC THENL
   [ASM_SMT_TAC[BEAL_CAL_IN_COORD];
    STRIP_TAC] THEN
  ASM_SIMP_TAC[BEAL_CAL_IN_COORD; TR_BASIC_IXCASE;
               BEAL_HERMITIAN_MUL_COMPONENT; BEAL_CAL_X_COORD_FINITE] THEN
  GEN_REWRITE_TAC LAND_CONV [COMPLEX_ADD_SYM] THEN AP_TERM_TAC THEN
  MATCH_MP_TAC VSUM_EQ THEN ASM_SIMP_TAC[BEAL_CAL_IN_COORD; TR_BASIC_IXCASE]);;

let BEAL_CAL_GS_SENT_POS = prove
 (`!k emb s (n:num) B sg.
        beal_spectral_field k /\ beal_spectral_input k emb s /\
        (!i j. i IN ixnums 2 /\ j IN ixnums (beal_spectral_input_m s)
               ==> B i j IN ring_carrier (ring_of_integers k)) /\
        sg IN complex_embeddings k
        ==> rmatrix_posdef (ixnums 2)
              (beal_cal_gs_gram (ixnums 2)
                 (beal_cal_coord (beal_spectral_input_m s))
                 (beal_cal_gs_sent k s n B sg))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`beal_cal_coord (beal_spectral_input_m s)`;
    `beal_cal_coord (beal_spectral_input_m s)`; `ixnums 2`;
    `\(p:idx) (q:idx). (sg:complex->complex)
                        (beal_cal_gs_backward k s n B p q)`;
    `ixinr`] BEAL_CAL_GS_GRAM_ROWS) THEN
  REWRITE_TAC[BEAL_CAL_IN_COORD; GSYM beal_cal_gs_sent] THEN
  DISCH_THEN SUBST1_TAC THEN
  MATCH_MP_TAC RMATRIX_POSDEF_REINDEX THEN
  EXISTS_TAC `beal_cal_coord (beal_spectral_input_m s)` THEN
  REWRITE_TAC[BEAL_CAL_COORD_FINITE; SUBSET; FORALL_IN_IMAGE;
              BEAL_CAL_IN_COORD; TR_BASIC_IXSUM_INJ] THEN
  CONJ_TAC THENL [SIMP_TAC[]; ALL_TAC] THEN
  MATCH_MP_TAC BEAL_CAL_GS_GRAM_POS THEN
  REWRITE_TAC[BEAL_CAL_COORD_FINITE] THEN
  MP_TAC(ISPECL
   [`k:complex ring`; `beal_spectral_input_m s`;
    `beal_cal_gs_backward k s n B`; `sg:complex->complex`]
   BEAL_CAL_GS_DET_MAP) THEN
  ASM_REWRITE_TAC[BEAL_CAL_GS_BACKWARD_INTEGER] THEN ANTS_TAC THENL
   [ASM_SIMP_TAC[BEAL_CAL_GS_BACKWARD_DET];
    DISCH_THEN SUBST1_TAC THEN CONV_TAC COMPLEX_RING]);;

let BEAL_CAL_GS_PRED_NEGATIVE = prove
 (`!k emb s (n:num) B sg U t L.
        beal_spectral_field k /\ beal_spectral_input k emb s /\
        (!i j. i IN ixnums 2 /\ j IN ixnums (beal_spectral_input_m s)
               ==> B i j IN ring_carrier (ring_of_integers k)) /\
        sg IN complex_embeddings k /\
        beal_cal_gs_orth (beal_cal_coord (beal_spectral_input_m s))
                         (beal_cal_coord (beal_spectral_input_m s))
                         (beal_cal_gs_back (beal_spectral_input_m s))
                         (\p q. sg (beal_cal_gs_backward k s n B p q)) L
        ==> sum (beal_cal_coord (beal_spectral_input_m s))
                (\i. beal_cal_pure_h (--U) (--t) i *
                     beal_cal_gs_orth_len
                       (beal_cal_coord (beal_spectral_input_m s))
                       (beal_cal_coord (beal_spectral_input_m s))
                       (\p q. sg (beal_cal_gs_backward k s n B p q)) L i) =
            (U - t) *
            beal_cal_gs_vol (ixnums 2)
              (beal_cal_coord (beal_spectral_input_m s))
              (beal_cal_gs_sent k s n B sg)`,
  REPEAT STRIP_TAC THEN
  ABBREV_TAC
   `A = \(p:idx) (q:idx). (sg:complex->complex)
                          (beal_cal_gs_backward k s n B p q)` THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP BEAL_CAL_GS_ORTH_TOTAL_ZERO) THEN
  ANTS_TAC THENL
   [REWRITE_TAC[BEAL_CAL_COORD_FINITE] THEN EXPAND_TAC "A" THEN
    MP_TAC(ISPECL
     [`k:complex ring`; `beal_spectral_input_m s`;
      `beal_cal_gs_backward k s n B`; `sg:complex->complex`]
     BEAL_CAL_GS_DET_MAP) THEN
    ASM_SMT_TAC[BEAL_CAL_GS_BACKWARD_INTEGER; BEAL_CAL_GS_BACKWARD_DET];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`beal_cal_coord (beal_spectral_input_m s)`;
    `beal_cal_coord (beal_spectral_input_m s)`; `ixnums 2`;
    `beal_cal_gs_back (beal_spectral_input_m s)`;
    `A:idx->idx->complex`; `L:idx->idx->complex`; `ixinr`]
   BEAL_CAL_GS_ORTH_INITIAL) THEN
  ASM_REWRITE_TAC[BEAL_CAL_COORD_FINITE; TR_BASIC_FINITE_IXNUMS;
                  BEAL_CAL_IN_COORD; TR_BASIC_IXSUM_INJ] THEN
  ANTS_TAC THENL
   [ASM_SMT_TAC[beal_cal_coord; TR_BASIC_IN_IXSUM; IN_IMAGE; BEAL_CAL_GS_BACK_LT];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(\z y. (A:idx->idx->complex) (ixinr z) y) = beal_cal_gs_sent k s n B sg`
  SUBST1_TAC THENL
   [EXPAND_TAC "A" THEN REWRITE_TAC[beal_cal_gs_sent]; ALL_TAC] THEN
  REWRITE_TAC[beal_cal_coord] THEN
  SIMP_TAC[CONJUNCT1 TR_TENSOR_SUM_IXSUM_LEMMA; BEAL_CAL_X_COORD_FINITE;
           TR_BASIC_FINITE_IXNUMS; BEAL_CAL_PURE_H; SUM_LMUL] THEN
  REWRITE_TAC[GSYM beal_cal_coord] THEN CONV_TAC REAL_RING);;

(* H at the conjugate embedding is the conjugate of H *)
let BEAL_CAL_GS_H_STAR = prove
 (`!k emb s sg.
        beal_spectral_field k /\ beal_spectral_input k emb s /\
        sg IN complex_embeddings k
        ==> beal_cal_gs_h s (RESTRICTION (ring_carrier k) (cnj o sg)) =
            rmatrix_map cnj (ixnums 2)
              (beal_cal_x_coord (beal_spectral_input_m s))
              (beal_cal_gs_h s sg)`,
  REPEAT STRIP_TAC THEN
  ABBREV_TAC `sg' = RESTRICTION (ring_carrier k) (cnj o (sg:complex->complex))` THEN
  SUBGOAL_THEN `(sg':complex->complex) IN complex_embeddings k` ASSUME_TAC THENL
   [ASM_SMT_TAC[COMPLEX_EMBEDDINGS_CNJ];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!x a. x IN beal_cal_x_coord (beal_spectral_input_m s)
          ==> beal_cal_gs_linear s sg' x a =
              cnj (beal_cal_gs_linear s sg x a)`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN ASM_SMT_TAC[BEAL_CAL_GS_LINEAR; RESTRICTION; o_THM;
     BEAL_SPECTRAL_FIELD_INT_CLOSED; beal_cal_mat_vec2;
     BEAL_SPECTRAL_INPUT_L_IX_INT; BEAL_CAL_X_COORD_ROWS];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!a b. a IN ixnums 2 /\ b IN ixnums 2
          ==> beal_cal_gs_xi s sg' a b = cnj (beal_cal_gs_xi s sg a b)`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[BEAL_CAL_GS_XI_COMPONENT; CNJ_ADD; CNJ_VSUM; BEAL_CAL_X_COORD_FINITE;
      CNJ_MUL; COMPLEX_DELTA_MUL];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!i a. i IN ixnums 2 /\ a IN ixnums 2
          ==> rmatrix_inv complex_ring (ixnums 2) (beal_cal_gs_xi s sg') i a =
              cnj (rmatrix_inv complex_ring (ixnums 2)
                     (beal_cal_gs_xi s sg) i a)`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[BEAL_CAL_GS_IXNUMS_2; BEAL_HERMITIAN_INV_2; BEAL_HERMITIAN_DET_2; CNJ_DIV;
     CNJ_SUB; CNJ_MUL; CNJ_NEG];
    ALL_TAC] THEN
  MATCH_MP_TAC RMATRIX_EQ THEN
  MAP_EVERY EXISTS_TAC
   [`complex_ring`; `ixnums 2`;
    `beal_cal_x_coord (beal_spectral_input_m s)`] THEN
  ASM_SIMP_TAC[beal_cal_gs_h; RMATRIX_MUL; rmatrix_map; RMATRIX_RESTRICTION_COMPLEX;
    RMATRIX_MAP_COMPONENT; BEAL_CAL_GS_H_COMPONENT; BEAL_HERMITIAN_VSUM_IXNUMS_2;
    BEAL_CAL_GS_IXNUMS_2; CNJ_ADD; CNJ_MUL]);;

(* H is 0 in the columns of the two padding rows (for every tuple s) *)
let BEAL_CAL_GS_H_DUMMY = prove
 (`!k s sg i j.
        beal_spectral_field k /\ sg IN complex_embeddings k /\
        i IN ixnums 2 /\ j IN ixnums 2
        ==> beal_cal_gs_h s sg i (ixinr j) = Cx(&0)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`k:complex ring`; `sg:complex->complex`]
    BEAL_SPECTRAL_FIELD_HOM_CLAUSES) THEN
  ASM_SIMP_TAC[BEAL_CAL_ARCH_APPROX_EMBEDDING_HOM] THEN
  DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  ASM_SIMP_TAC[beal_cal_gs_h; BEAL_HERMITIAN_MUL_COMPONENT;
               TR_BASIC_FINITE_IXNUMS; BEAL_CAL_IN_X_COORD] THEN
  ASM_SMT_TAC[COMPLEX_VEC_0; VSUM_EQ_0; RMATRIX_ADJOINT_COMPONENT; BEAL_CAL_GS_LINEAR;
    BEAL_SPECTRAL_INPUT_L_IX; beal_cal_mat_vec2; CNJ_CX; COMPLEX_MUL_RZERO;
      BEAL_CAL_IN_X_COORD]);;

(* There are integer matrices b n with sent / n tending to proj              *)
(* (convergence of matrices is convergence of every entry)                   *)
let BEAL_CAL_GS_APPROX_SENT = prove
 (`!k emb s.
        beal_spectral_field k /\ beal_spectral_input k emb s
        ==> ?b:num->idx->idx->complex.
              (!(n:num) i j.
                   i IN ixnums 2 /\ j IN ixnums (beal_spectral_input_m s)
                   ==> b n i j IN ring_carrier (ring_of_integers k)) /\
              (!sg i j.
                   sg IN complex_embeddings k /\ i IN ixnums 2 /\
                   j IN beal_cal_coord (beal_spectral_input_m s)
                   ==> ((\n. inv (Cx(&n)) *
                             beal_cal_gs_sent k s n (b n) sg i j) -->
                        beal_cal_gs_proj s sg i j) sequentially)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `?xx:idx->idx->num->complex.
        !i j. i IN ixnums 2 /\ j IN ixnums (beal_spectral_input_m s)
              ==> (!n. xx i j n IN ring_carrier (ring_of_integers k)) /\
                  (!sg. sg IN complex_embeddings k
                        ==> ((\n. inv (Cx(&n)) * sg (xx i j n)) -->
                             beal_cal_gs_h s sg i (ixinl j)) sequentially)`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[GSYM SKOLEM_THM; RIGHT_EXISTS_IMP_THM; BEAL_CAL_ARCH_APPROX_APPROXIMATE;
      BEAL_SPECTRAL_FIELD_NUMBER_FIELD; BEAL_CAL_GS_H_STAR; RMATRIX_MAP_COMPONENT;
      BEAL_CAL_IN_X_COORD];
    ALL_TAC] THEN
  EXISTS_TAC `\(n:num) (i:idx) (j:idx). (xx:idx->idx->num->complex) i j n` THEN
  ASM_SIMP_TAC[] THEN
  REPEAT GEN_TAC THEN
  STRIP_TAC THEN
  ABBREV_TAC
   `ee = \(n:num) (x:idx).
            ixcase (\q. (sg:complex->complex)
                        ((xx:idx->idx->num->complex) i q n))
                   (\q. if i = q then Cx(&1) else Cx(&0)) x` THEN
  MATCH_MP_TAC LIM_TRANSFORM_EVENTUALLY THEN
  EXISTS_TAC
   `\n:num. beal_cal_gs_y i j +
            vsum (beal_cal_x_coord (beal_spectral_input_m s))
                 (\x. (inv (Cx(&n)) * (ee:num->idx->complex) n x) *
                      beal_cal_gs_c s sg x j)` THEN
  CONJ_TAC THENL
   [REWRITE_TAC[EVENTUALLY_SEQUENTIALLY] THEN EXISTS_TAC `1` THEN
  X_GEN_TAC `n:num` THEN DISCH_TAC THEN
  MP_TAC(SPECL [`k:complex ring`; `emb:(complex->bool)->complex->real`;
                `s:beal_input`; `n:num`;
                `\(i:idx) (j:idx). (xx:idx->idx->num->complex) i j n`;
                `sg:complex->complex`] BEAL_CAL_GS_SENT_EQ) THEN
  ASM_SIMP_TAC[] THEN DISCH_THEN(K ALL_TAC) THEN
  ASM_SIMP_TAC[BEAL_HERMITIAN_MUL_COMPONENT; BEAL_CAL_X_COORD_FINITE] THEN
  EXPAND_TAC "ee" THEN
  REWRITE_TAC[COMPLEX_ADD_LDISTRIB; GSYM COMPLEX_MUL_ASSOC] THEN
  ASM_SMT_TAC[VSUM_COMPLEX_LMUL; BEAL_CAL_X_COORD_FINITE; COMPLEX_MUL_ASSOC;
    COMPLEX_MUL_LID; COMPLEX_MUL_LINV; CX_INJ];
    ASM_SIMP_TAC[BEAL_CAL_GS_PROJ_COMPONENT] THEN
  MATCH_MP_TAC LIM_ADD THEN REWRITE_TAC[LIM_CONST] THEN
  MP_TAC(ISPECL
   [`sequentially`;
    `\(x:idx) (n:num). (inv (Cx(&n)) * (ee:num->idx->complex) n x) *
                       beal_cal_gs_c s sg x j`;
    `\x:idx. beal_cal_gs_h s sg i x * beal_cal_gs_c s sg x j`;
    `beal_cal_x_coord (beal_spectral_input_m s)`] LIM_VSUM) THEN
  REWRITE_TAC[BEAL_CAL_X_COORD_FINITE] THEN DISCH_THEN MATCH_MP_TAC THEN
  X_GEN_TAC `x:idx` THEN DISCH_TAC THEN MATCH_MP_TAC LIM_COMPLEX_RMUL THEN
  UNDISCH_TAC `x IN beal_cal_x_coord (beal_spectral_input_m s)` THEN
  REWRITE_TAC[beal_cal_x_coord; TR_BASIC_IN_IXSUM] THEN STRIP_TAC THEN
  EXPAND_TAC "ee" THEN ASM_SIMP_TAC[TR_BASIC_IXCASE; BEAL_CAL_GS_H_DUMMY;
    LIM_NULL_COMPLEX_RMUL; LIM_INV_N]]);;

(* The log covolume of a multiple (z . A is \i j. z * A i j) *)
let BEAL_CAL_GS_VOL_SMUL = prove
 (`!X Y (A:idx->idx->complex) z.
        FINITE X /\ FINITE Y /\
        ~(ring_det complex_ring X (beal_cal_gs_gram X Y A) = Cx(&0)) /\
        ~(z = Cx(&0))
        ==> beal_cal_gs_vol X Y (\i j. z * A i j) =
            beal_cal_gs_vol X Y A + &(CARD X) * log (norm z)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[beal_cal_gs_vol] THEN
  SUBGOAL_THEN
   `ring_det complex_ring X
      (beal_cal_gs_gram X Y (\i j. z * (A:idx->idx->complex) i j)) =
    (z * cnj z) pow (CARD X) *
    ring_det complex_ring X (beal_cal_gs_gram X Y A)`
  SUBST1_TAC THENL
   [ASM_SIMP_TAC[GSYM BEAL_HERMITIAN_DET_CMUL] THEN
    MATCH_MP_TAC RING_DET_EQ THEN REPEAT STRIP_TAC THEN
    ASM_SIMP_TAC[BEAL_CAL_GS_GRAM_COMPONENT; GSYM VSUM_COMPLEX_LMUL] THEN
    MATCH_MP_TAC VSUM_EQ THEN REPEAT STRIP_TAC THEN
    REWRITE_TAC[CNJ_MUL] THEN CONV_TAC COMPLEX_RING;
    ALL_TAC] THEN
  REWRITE_TAC[COMPLEX_NORM_MUL; COMPLEX_NORM_POW; COMPLEX_NORM_CNJ] THEN
  ASM_SMT_TAC[LIB_RLOG_MUL; REAL_POW_EQ_0; REAL_ENTIRE; LIB_RLOG_POW; LIB_RLOG_POS;
    COMPLEX_NORM_NZ]);;

let BEAL_CAL_GS_EXISTS_SENT_LE = prove
 (`!k emb s u e.
        beal_spectral_field k /\ beal_spectral_input k emb s /\ &0 < e
        ==> ?n:num.
              0 < n /\
              ?B. (!i j. i IN ixnums 2 /\ j IN ixnums (beal_spectral_input_m s)
                         ==> B i j IN ring_carrier (ring_of_integers k)) /\
                  sum (complex_embeddings k)
                      (\sg. u * beal_cal_gs_vol (ixnums 2)
                                  (beal_cal_coord (beal_spectral_input_m s))
                                  (beal_cal_gs_sent k s n B sg)) <=
                  u * &(extension_degree (subfield_generated k {},k) I) *
                  (&2 * log (&n) - beal_spectral_input_j k s) + e`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPEC_ALL BEAL_CAL_GS_APPROX_SENT) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `b:num->idx->idx->complex` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN
   `!sg. sg IN complex_embeddings k
         ==> ((\n. beal_cal_gs_vol (ixnums 2)
                     (beal_cal_coord (beal_spectral_input_m s))
                     (beal_cal_gs_sent k s n (b n) sg) - &2 * log (&n)) --->
              --(beal_cal_gs_local_j s sg)) sequentially`
  ASSUME_TAC THENL
   [X_GEN_TAC `sg:complex->complex` THEN DISCH_TAC THEN
    ASM_SIMP_TAC[GSYM BEAL_CAL_GS_VOL_PROJ] THEN
    MATCH_MP_TAC REALLIM_TRANSFORM_EVENTUALLY THEN
    EXISTS_TAC
     `\n. beal_cal_gs_vol (ixnums 2)
            (beal_cal_coord (beal_spectral_input_m s))
            (\i j. inv (Cx(&n)) * beal_cal_gs_sent k s n (b n) sg i j)` THEN
    CONJ_TAC THENL
     [REWRITE_TAC[EVENTUALLY_SEQUENTIALLY] THEN EXISTS_TAC `1` THEN
      ASM_SMT_TAC[BEAL_CAL_GS_VOL_SMUL; TR_BASIC_FINITE_IXNUMS; BEAL_CAL_COORD_FINITE;
        TR_BASIC_CARD_IXNUMS; RING_DET_POSDEF; BEAL_CAL_GS_SENT_POS; RE_CX;
        COMPLEX_INV_EQ_0; COMPLEX_NORM_INV; COMPLEX_NORM_CX; LOG_INV];
      ALL_TAC] THEN
    ASM_SIMP_TAC[BEAL_CAL_GS_VOL_LIM; TR_BASIC_FINITE_IXNUMS; BEAL_CAL_COORD_FINITE;
      BEAL_CAL_GS_GRAM_PROJ; BEAL_CAL_GS_XI_NE; BEAL_HERMITIAN_DET_INV; COMPLEX_INV_EQ_0];
    ALL_TAC] THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP COMPLEX_EMBEDDINGS_HAS_SIZE o
    MATCH_MP BEAL_SPECTRAL_FIELD_NUMBER_FIELD) THEN
  REWRITE_TAC[HAS_SIZE] THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`sequentially`;
    `\(sg:complex->complex) (n:num).
        beal_cal_gs_vol (ixnums 2)
          (beal_cal_coord (beal_spectral_input_m s))
          (beal_cal_gs_sent k s n ((b:num->idx->idx->complex) n) sg) -
        &2 * log (&n)`;
    `\sg:complex->complex. --(beal_cal_gs_local_j s sg)`;
    `complex_embeddings (k:complex ring)`] REALLIM_SUM) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SPEC `u:real` o MATCH_MP REALLIM_LMUL) THEN
  REWRITE_TAC[REALLIM_SEQUENTIALLY] THEN
  DISCH_THEN(MP_TAC o SPEC `e:real`) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `N:num` (MP_TAC o SPEC `N + 1`)) THEN
  REWRITE_TAC[ARITH_RULE `N <= N + 1`] THEN DISCH_TAC THEN
  EXISTS_TAC `N + 1` THEN REWRITE_TAC[ARITH_RULE `0 < N + 1`] THEN
  EXISTS_TAC `(b:num->idx->idx->complex) (N + 1)` THEN ASM_SIMP_TAC[] THEN
  POP_ASSUM MP_TAC THEN
  ASM_SIMP_TAC[SUM_SUB; SUM_NEG; SUM_CONST; SUM_LMUL;
               BEAL_CAL_GS_SUM_LOCAL_J] THEN
  ASM_SMT_TAC[]);;

let BEAL_CAL_GS_EXISTS_NEG_LEMMA_1 = prove
 (`!(m:num) U t i j.
        t <= U /\ i IN beal_cal_coord m /\ j IN beal_cal_coord m /\
        beal_cal_gs_back m j < beal_cal_gs_back m i
        ==> beal_cal_pure_h (--U) (--t) i <= beal_cal_pure_h (--U) (--t) j`,
  ASM_SMT_TAC[beal_cal_coord; TR_BASIC_IN_IXSUM; TR_BASIC_IN_IXNUMS;
    BEAL_CAL_GS_BACK_CLAUSES; BEAL_CAL_PURE_H]);;

(* Gives the third conjunct of beal_cal_moves_api (the negative move) *)
let BEAL_CAL_GS_EXISTS_NEG = prove
 (`!k emb s U t e.
        beal_spectral_field k /\ beal_spectral_input k emb s /\
        t <= U /\ &0 < e
        ==> ?tt. beal_cal_trans k s tt /\
                 !w. ?V. beal_cal_act_vol k (beal_spectral_input_m s)
                           (beal_cal_act_neg k U t tt) w V /\
                         beal_cal_act_vol_pred k (beal_spectral_input_m s)
                           (beal_cal_act_neg k U t tt) V <=
                         (U - t) *
                         &(extension_degree (subfield_generated k {},k) I) *
                         (&2 * log (&(beal_cal_trans_n tt)) -
                          beal_spectral_input_j k s) + e`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL
   [`k:complex ring`; `emb:(complex->bool)->complex->real`; `s:beal_input`;
    `U - t`; `e:real`] BEAL_CAL_GS_EXISTS_SENT_LE) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `n:num` (CONJUNCTS_THEN2 ASSUME_TAC
    (X_CHOOSE_THEN `B:idx->idx->complex` STRIP_ASSUME_TAC))) THEN
  EXISTS_TAC `beal_cal_gs_negative_move k s n B` THEN CONJ_TAC THENL
   [ASM_SIMP_TAC[BEAL_CAL_GS_NEGATIVE_MOVE];
    ALL_TAC] THEN
  X_GEN_TAC `w:real` THEN
  REWRITE_TAC[beal_cal_act_neg; BEAL_CAL_GS_NEGATIVE_MOVE_CLAUSES] THEN
  MP_TAC(ISPECL
   [`k:complex ring`; `beal_spectral_input_m s`;
    `beal_cal_gs_backward k s n B`; `beal_cal_pure_h (--U) (--t)`; `w:real`;
    `beal_cal_gs_back (beal_spectral_input_m s)`;
    `\sg:complex->complex.
        (U - t) *
        beal_cal_gs_vol (ixnums 2) (beal_cal_coord (beal_spectral_input_m s))
                        (beal_cal_gs_sent k s n B sg)`]
   BEAL_CAL_GS_LIFT_X_ONLY) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[BEAL_SPECTRAL_FIELD_NUMBER_FIELD;
                 BEAL_CAL_GS_BACKWARD_INTEGER] THEN
    REPEAT CONJ_TAC THENL
     [ASM_SIMP_TAC[BEAL_CAL_GS_BACKWARD_DET];
      MESON_TAC[BEAL_CAL_GS_BACK_INJECTIVE];
      REPEAT STRIP_TAC THEN ASM_SIMP_TAC[BEAL_CAL_GS_EXISTS_NEG_LEMMA_1];
      REPEAT STRIP_TAC THEN ASM_SIMP_TAC[BEAL_CAL_GS_PRED_NEGATIVE]];
    ALL_TAC] THEN
  ASM_SMT_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* THE END STATEMENT (the one that Beal/beal_calibration_calibrate.ml uses). *)
(* ------------------------------------------------------------------------- *)

(* The archimedean costs of the non-idle moves *)
let BEAL_CAL_MOVES_API = prove
 (`!k emb s.
        beal_spectral_field k /\ beal_spectral_input k emb s
        ==> beal_cal_moves_api k s`,
  ASM_SIMP_TAC[beal_cal_moves_api; BEAL_CAL_GS_EXISTS_PURE; BEAL_CAL_GS_EVENTUALLY_MIX;
    BEAL_CAL_GS_EXISTS_NEG]);;

type_invention_error := false;;
