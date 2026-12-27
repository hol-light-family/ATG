(* ========================================================================= *)
(* The noise estimate of the sweep: the residual length certificate of a     *)
(* valid sweep datum, the noisy taps of the tile noise satisfy               *)
(* beal_cal_sweep_data_noise_bound by the sweep entropy bound of the sector  *)
(* taps, the rate arithmetic of the error budget, and the eventual noise     *)
(* estimate.                                                                 *)
(*                                                                           *)
(* The theorems (prefix BEAL_CAL_SWEEP_DATA; the file has no constant).      *)
(*   _RESIDUAL        the pair (rank,lo) of a valid datum is a residual      *)
(*                    length certificate                                     *)
(*   _BASAL_SUPPLY    a tap at base depth of an integer on the context is    *)
(*                    below the joint basal tap                              *)
(*   _TEST_PRICE      the noisy taps of the tile noise satisfy the noise     *)
(*                    bound, from the sweep entropy bound at slack d         *)
(*   _HUNDRED, _TWICE, _SLACK, _TINY   rate arithmetic                       *)
(*   _BUDGET          the error of the budget is at most                     *)
(*                    beal_rate_r g (&7500)                                  *)
(*   _NOISE_ESTIMATE  the eventual noise estimate                            *)
(*   _FSUP_CONGR, _NOISY_ROW, _BOUND_ROWS   three lemmas of the proof of     *)
(*                    _TEST_PRICE (_BOUND_ROWS: rows bounded one by one are  *)
(*                    bounded together, over variables)                      *)
(* (The predicate beal_cal_sweep_data_noise_estimate is a constant of        *)
(* Beal/beal_calibration_sweep_instantiate.ml, its unfolding                 *)
(* BEAL_CAL_SWEEP_DATA_NOISE_ESTIMATE_APPLY.)                                *)
(*                                                                           *)
(* Encoding (that of Beal/beal_calibration_sweep_protocol.ml,                *)
(* Beal/beal_calibration_sweep_instantiate.ml and                            *)
(* Beal/beal_sector_tap_sweep_definitions.ml).                               *)
(* - Generic in the field (k:K ring) and in the series L:beal_series.        *)
(* - A residual length certificate is a pair (rank,lo) with the predicate    *)
(*   beal_stap_residual k A B h w len (rank,lo):                             *)
(*   BEAL_CAL_SWEEP_DATA_RESIDUAL is the statement that                      *)
(*   (beal_cal_sweep_data_rank sd,beal_cal_sweep_data_lo sd) is a            *)
(*   certificate for B = beal_cal_sweep_data_mat_b sd,                       *)
(*   h = beal_cal_sweep_data_depth sd, w = \a. &2 * width of the leaf a,     *)
(*   len = beal_cal_sweep_data_len sd. It needs beal_cal_sweep_data_valid    *)
(*   only.                                                                   *)
(* - The sweep entropy bound with slack d is beal_stap_sweep_entropy (:A)    *)
(*   (:I) k d, the types A, I being those of the series L of the statement   *)
(*   (BEAL_CAL_SWEEP_DATA_TEST_PRICE) and the phantom types of               *)
(*   beal_cal_sweep_data_noise_estimate (:A) (:I) k g                        *)
(*   (BEAL_CAL_SWEEP_DATA_NOISE_ESTIMATE); for all large real d is           *)
(*   eventually .. at_posinfinity, the form of BEAL_STAP_SWEEP_ENTROPY       *)
(*   (Beal/beal_sector_tap_sweep.ml); for all large rates g is               *)
(*   ?g0. !g. beal_rate_le g0 g ==> ..                                       *)
(* - The power k of the rate g is beal_rate_r g (&k) (integer k); the        *)
(*   product d * beal_rate_r g (&12000) * R * exp (--d / &4) is written as   *)
(*   in the conclusion of beal_stap_sweep_entropy (d * H * R * exp ..). The  *)
(*   degree of the field is extension_degree (subfield_generated k {},k) I.  *)
(* - A function on the assignments with integer values is f:idx->K, an       *)
(*   integer on beal_cal_sweep_data_assign q A sd n.                         *)
(* - BEAL_CAL_SWEEP_DATA_TEST_PRICE has FINITE J and the typing of the       *)
(*   datum as hypotheses.                                                    *)
(* Inputs: Beal/beal_calibration_sweep_instantiate.ml                        *)
(* (beal_cal_sweep_data_tile, BEAL_CAL_SWEEP_DATA_VALID_MIX_NORM,            *)
(* beal_cal_sweep_data_error, beal_cal_sweep_data_noise_estimate; through    *)
(* it the protocol), Beal/beal_sector_tap_sweep_definitions.ml               *)
(* (beal_stap_residual, beal_stap_sweep_entropy; through it                  *)
(* Beal/beal_sector_tap.ml and the files below it:                           *)
(* BEAL_PC_READ_TAP_MOD_LE_TAP, BEAL_PC_WORLD_SEES_TAP,                      *)
(* BEAL_PC_WORLD_SEES_TAP_MOD), Beal/beal_rate_tactic.ml (the tactic         *)
(* BEAL_RATES_TAC, which proves BEAL_CAL_SWEEP_DATA_TINY and _BUDGET).       *)
(* Arithmetic priority: real. Natural-number binders annotated or fixed by   *)
(* a constant (q).                                                           *)
(* ========================================================================= *)
(* Pruned for this repository: 12 of the 13 theorems of this file are kept.  *)

type_invention_error := false;;
needs "Beal/pbeal_prelude.ml";;
needs "Beal/beal_prelude.ml";;
needs "Beal/beal_calibration_sweep_instantiate.ml";;
needs "Beal/beal_sector_tap_sweep_definitions.ml";;
needs "Beal/beal_rate_tactic.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* The residual length certificate of a valid sweep datum.                   *)
(* ------------------------------------------------------------------------- *)

(* The pair (rank,lo) of a valid datum is a residual length certificate *)
let BEAL_CAL_SWEEP_DATA_RESIDUAL = prove
 (`!(k:K ring) q A J sd g.
        beal_cal_sweep_data_valid k q A J sd g
        ==> beal_stap_residual k A
              (beal_cal_sweep_data_mat_b sd)
              (beal_cal_sweep_data_depth sd)
              (\a. &2 * beal_packet_leaf_width k q
                          (beal_packet_leaf (beal_cal_sweep_data_p sd) a))
              (beal_cal_sweep_data_len sd)
              (beal_cal_sweep_data_rank sd,beal_cal_sweep_data_lo sd)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  REWRITE_TAC[beal_stap_residual; BEAL_STAP_RESIDUAL_MK] THEN
  ASM_SMT_TAC[BEAL_CAL_SWEEP_DATA_VALID_DIAG; BEAL_CAL_SWEEP_DATA_VALID_TRI;
    beal_cal_sweep_data_depth; BEAL_CAL_SWEEP_DATA_VALID_LEN;
    BEAL_CAL_SWEEP_DATA_VALID_NORM_SQ]);;

(* ------------------------------------------------------------------------- *)
(* The basal supply and the noisy test price.                                *)
(* ------------------------------------------------------------------------- *)

let BEAL_CAL_SWEEP_DATA_BASAL_SUPPLY = prove
 (`!(L:beal_series) (k:K ring) q A J sd n f.
        beal_pc_series L /\ number_field k /\ FINITE A /\
        beal_cal_sweep_data k q A J sd /\
        beal_cal_sweep_data_is_noise k n /\
        (!y. y IN beal_cal_sweep_data_assign q A sd n
             ==> f y IN ring_carrier (ring_of_integers k))
        ==> beal_pc_read_le
              (beal_pc_read_tap_mod L k
                 (beal_cal_sweep_data_context q A sd n)
                 (beal_angle_cut
                    (beal_packet_angle (beal_cal_sweep_data_p sd)))
                 (beal_cal_sweep_data_base sd) 0 f)
              (beal_cal_sweep_data_joint_basal L q A sd n)`,
  REPEAT STRIP_TAC THEN
  TRANS_TAC BEAL_PC_READ_LE_TRANS `beal_pc_read_tap (L:beal_series) (\i:I.
    beal_cal_sweep_data_context q A (sd:beal_cal_sweep_data) n) (beal_cone_up
    (beal_cal_sweep_data_base sd)) (\i:I. (f:idx->K))` THEN
  ASM_SMT_TAC[BEAL_PC_READ_TAP_MOD_LE_TAP; BEAL_CAL_SWEEP_DATA_CONTEXT_CARRIER;
    BEAL_ANGLE_CUT_I; BEAL_CAL_SWEEP_DATA_CONTEXT_TYPED; BEAL_PC_READ_LE_IFF;
    BEAL_CAL_SWEEP_DATA_JOINT_BASAL; BEAL_PC_READ_NORMAL; beal_pc_world_sees;
    beal_pc_envs; beal_cal_sweep_data_joint_basal; BEAL_PC_WORLD_SEES_TAP;
    BEAL_PC_WORLD_AT_MAP; BEAL_CAL_SWEEP_DATA_CONTEXT_FINITE]);;

(* The finite sup depends on the family through its members only (the lemma  *)
(* BEAL_PACKET_READ_FSUP_CONGR of Beal/beal_packet_sees.ml, which is not     *)
(* below this file)                                                          *)
let BEAL_CAL_SWEEP_DATA_FSUP_CONGR = prove
 (`!(L:beal_series) A (d:M->bool) R R'.
        (!j. j IN d ==> R j = R' j)
        ==> beal_pc_read_fsup L A d R = beal_pc_read_fsup L A d R'`,
  ASM_SIMP_TAC[beal_pc_read_fsup]);;

(* A row of noisy taps with the matrix product written as a sum in the      *)
(* field (the form of the conclusion of beal_stap_sweep_entropy)             *)
let BEAL_CAL_SWEEP_DATA_NOISY_ROW = prove
 (`!(L:beal_series) (k:K ring) q A J sd n (i:num).
        FINITE A /\ beal_cal_sweep_data k q A J sd /\
        beal_cal_sweep_data_is_noise k n /\ i < q
        ==> beal_pc_read_fsup L
              (\z:I. beal_cal_sweep_data_context q A sd n) A
              (\a. beal_pc_read_tap_mod L k
                     (beal_cal_sweep_data_context q A sd n)
                     (beal_angle_cut
                        (beal_packet_angle (beal_cal_sweep_data_p sd)))
                     (beal_cal_sweep_data_depth sd a) 0
                     (\y. rmatrix_apply (ring_of_integers k) A A
                            (beal_cal_sweep_data_mat_b sd)
                            (beal_cal_sweep_data_mix k q A sd n i y) a)) =
            beal_pc_read_fsup L
              (\z:I. beal_cal_sweep_data_context q A sd n) A
              (\a. beal_pc_read_tap_mod L k
                     (beal_cal_sweep_data_context q A sd n)
                     (beal_angle_cut
                        (beal_packet_angle (beal_cal_sweep_data_p sd)))
                     (beal_cal_sweep_data_depth sd a) 0
                     (\y. ring_sum k A
                            (\b. ring_mul k
                                   (beal_cal_sweep_data_mat_b sd a b)
                                   (beal_cal_sweep_data_mix k q A sd n
                                      i y b))))`,
  REPEAT STRIP_TAC THEN
  MATCH_MP_TAC BEAL_CAL_SWEEP_DATA_FSUP_CONGR THEN
  X_GEN_TAC `a:idx` THEN DISCH_TAC THEN REWRITE_TAC[] THEN
  MATCH_MP_TAC BEAL_PC_READ_TAP_MOD_AGREE THEN
  ASM_SIMP_TAC[BEAL_CAL_SWEEP_DATA_CONTEXT_CARRIER;
               RMATRIX_APPLY_COMPONENT] THEN
  X_GEN_TAC `y:idx` THEN DISCH_TAC THEN
  REWRITE_TAC[RING_OF_INTEGERS] THEN
  ASM_SMT_TAC[RING_SUM_RING_OF_INTEGERS; RING_MUL; RING_OF_INTEGERS;
    BEAL_CAL_SWEEP_DATA_MAT_B_INTEGER; BEAL_CAL_SWEEP_DATA_MIX]);;

(* Rows that are bounded one by one, each over a reading below U, are        *)
(* bounded together over U by the sum of the bounds                          *)
let BEAL_CAL_SWEEP_DATA_BOUND_ROWS = prove
 (`!(L:beal_series) A (d:M->bool) R S U e c.
        beal_pc_series L /\ beal_pc_envs A /\ FINITE d /\ beal_pc_read L A U /\
        (!j. j IN d ==> beal_pc_read L A (R j) /\ beal_pc_read L A (S j)) /\
        (!j. j IN d
             ==> beal_pc_read_le (S j) U /\
                 beal_pc_read_bound L A (R j) (S j) (\i. e)) /\
        &(CARD d) * e = c
        ==> beal_pc_read_bound L A (beal_pc_read_fsup L A d R) U (\i. c)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`L:beal_series`; `A:I->beal_env`; `d:M->bool`; `R:M->beal_probe`;
    `S:M->beal_probe`; `(\j i. e):M->I->real`]
   BEAL_PC_READ_BOUND_FINSET_SUP) THEN
  ASM_SIMP_TAC[SUM_CONST] THEN
  ASM_SMT_TAC[BEAL_PC_READ_BOUND_MONO; BEAL_PC_READ_LE_REFL;
    BEAL_PC_READ_FSUP; BEAL_PC_READ_FSUP_LE]);;

(* The noisy taps of the tile noise satisfy beal_cal_sweep_data_noise_bound, *)
(* from the sweep entropy bound at slack d                                   *)
let BEAL_CAL_SWEEP_DATA_TEST_PRICE = prove
 (`!(L:beal_series) (k:K ring) q A J sd g v d R.
        beal_pc_series L /\ ~beal_countable_inter_filter (FST L) /\
        number_field k /\ FINITE A /\ FINITE J /\
        beal_cal_sweep_data k q A J sd /\
        beal_cal_sweep_data_valid k q A J sd g /\
        v IN tr_arith_fin_place k /\ beal_cal_sweep_prime_ok k g v /\
        beal_rate_r g (&10) + &1 <= d /\ d <= R /\
        &2 * beal_rate_r g (&510000) <= R /\
        beal_stap_sweep_entropy (:A) (:I) k d
        ==> beal_cal_sweep_data_noise_bound L k q A sd
              (beal_cal_sweep_data_tile k v) (d pow 2)
              (d * beal_rate_r g (&12000) * R * exp (--d / &4))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPEC_ALL BEAL_CAL_SWEEP_DATA_TILE) THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC
   `n:beal_cal_sweep_data_noise = beal_cal_sweep_data_tile (k:K ring) v` THEN
  DISCH_TAC THEN
  MP_TAC(SPEC_ALL BEAL_CAL_SWEEP_DATA_CONTEXT_FINITE) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(SPEC_ALL BEAL_CAL_SWEEP_DATA_NOISY) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  REWRITE_TAC[beal_cal_sweep_data_noise_bound] THEN CONJ_TAC THENL
   [(* the first conjunct: the taps *)
    ASM_SMT_TAC[BEAL_PC_READ_NORMAL; beal_pc_world_sees;
      beal_cal_sweep_data_noisy; BEAL_PC_WORLD_SEES_FINSET_SUP;
      BEAL_PC_WORLD_SEES_TAP_MOD; BEAL_ANGLE_CUT_I;
      BEAL_CAL_SWEEP_DATA_CONTEXT_TYPED; RMATRIX_APPLY_COMPONENT; RING_SUM];
    ALL_TAC] THEN
  (* the second conjunct: the entropy bound row by row, each row over its   *)
  (* basal taps, at the entropy of one row                                   *)
  MP_TAC(SPEC_ALL BEAL_CAL_SWEEP_DATA_JOINT_BASAL) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  REWRITE_TAC[beal_cal_sweep_data_noisy] THEN
  MATCH_MP_TAC BEAL_CAL_SWEEP_DATA_BOUND_ROWS THEN
  MAP_EVERY EXISTS_TAC
   [`\i:num. beal_pc_read_fsup (L:beal_series)
               (\z:I. beal_cal_sweep_data_context q A sd n) A
               (\a. beal_pc_read_tap_mod L (k:K ring)
                      (beal_cal_sweep_data_context q A sd n)
                      (beal_angle_cut
                         (beal_packet_angle (beal_cal_sweep_data_p sd)))
                      (beal_cal_sweep_data_base sd) 0
                      (\y. beal_cal_sweep_data_mix k q A sd n i y a))`;
    `beal_cal_sweep_data_entropy (k:K ring) 1 A sd (d pow 2)
       (d * beal_rate_r g (&12000) * R * exp(--d / &4))`] THEN
  ASM_SIMP_TAC[beal_pc_envs; FINITE_NUMSEG_LT; CARD_NUMSEG_LT;
               IN_ELIM_THM] THEN
  REPEAT CONJ_TAC THENL
   [ASM_SMT_TAC[BEAL_PC_READ_FSUP; BEAL_PC_READ_TAP_MOD; beal_pc_envs;
     RMATRIX_APPLY_COMPONENT; RING_SUM; BEAL_CAL_SWEEP_DATA_CONTEXT_CARRIER;
     BEAL_CAL_SWEEP_DATA_MIX];
    ALL_TAC;
    REWRITE_TAC[beal_cal_sweep_data_entropy] THEN CONV_TAC REAL_RING] THEN
  X_GEN_TAC `i:num` THEN DISCH_TAC THEN CONJ_TAC THENL
   [ASM_SIMP_TAC[BEAL_PC_READ_FSUP_LE; BEAL_CAL_SWEEP_DATA_BASAL_SUPPLY;
      BEAL_CAL_SWEEP_DATA_MIX];
    ALL_TAC] THEN
  ASM_SIMP_TAC[BEAL_CAL_SWEEP_DATA_NOISY_ROW] THEN
  REWRITE_TAC[beal_cal_sweep_data_entropy; beal_cal_sweep_data_vol;
              REAL_MUL_LID; GSYM BEAL_ANGLE_MASS_MID;
              GSYM BEAL_ANGLE_CUT_J] THEN
  FIRST_X_ASSUM(MATCH_MP_TAC o BETA_RULE o
    INST [`\(a:idx) (y:idx).
              beal_cal_sweep_data_mix (k:K ring) q A sd n i y a`,
          `f:idx->idx->K`;
          `\a. &2 * beal_packet_leaf_width (k:K ring) q
                      (beal_packet_leaf (beal_cal_sweep_data_p sd) a)`,
          `w:idx->real`;
          `(beal_cal_sweep_data_rank (sd:beal_cal_sweep_data),
            beal_cal_sweep_data_lo sd)`,
          `r:(idx->num)#((K->complex)->idx->idx->complex)`] o
    SPEC_ALL o GEN_REWRITE_RULE I [beal_stap_sweep_entropy]) THEN
  ASM_SIMP_TAC[ETA_AX; BEAL_CAL_SWEEP_DATA_CONTEXT_CARRIER; BEAL_ANGLE_CUT_I;
    BEAL_CAL_SWEEP_DATA_CONTEXT_TYPED; BEAL_CAL_SWEEP_DATA_BASE_LE_DEPTH] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o
    MATCH_MP BEAL_CAL_SWEEP_DATA_VALID_BASE) THEN
  ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [FIRST_ASSUM(ACCEPT_TAC o MATCH_MP BEAL_CAL_SWEEP_DATA_MAT_B_INTEGER);
    FIRST_ASSUM(ACCEPT_TAC o MATCH_MP BEAL_CAL_SWEEP_DATA_RESIDUAL);
    ASM_SMT_TAC[BEAL_ANGLE_ALL_HI; BEAL_ANGLE_ALL_LO];
    ASM_SIMP_TAC[BEAL_CAL_SWEEP_DATA_VALID_DEPTH_LE];
    ASM_SMT_TAC[BEAL_CAL_SWEEP_DATA_VALID_WIDTH; BEAL_RATE_R_POS];
    ASM_SMT_TAC[BEAL_CAL_SWEEP_DATA_MIX];
    REPEAT GEN_TAC THEN
    STRIP_TAC THEN
    MP_TAC(SPEC_ALL BEAL_CAL_SWEEP_DATA_VALID_MIX_NORM) THEN
    ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC(REAL_ARITH `a <= b ==> x <= a ==> x <= b`) THEN
    REWRITE_TAC[REAL_EXP_MONO_LE] THEN ASM_REAL_ARITH_TAC]);;

(* ------------------------------------------------------------------------- *)
(* Rate arithmetic.                                                          *)
(* ------------------------------------------------------------------------- *)

let BEAL_CAL_SWEEP_DATA_HUNDRED = prove
 (`!g. &100 <= beal_rate_r g (&1)`,
  ASM_SMT_TAC[BEAL_RATE_BIG]);;

let BEAL_CAL_SWEEP_DATA_TWICE = prove
 (`!g (j:int). &2 * beal_rate_r g j <= beal_rate_r g (&1 + j)`,
  ASM_SMT_TAC[BEAL_RATE_R_ADD; REAL_LE_RMUL; BEAL_RATE_R_POS;
    BEAL_CAL_SWEEP_DATA_HUNDRED]);;

let BEAL_CAL_SWEEP_DATA_SLACK = prove
 (`!g. beal_rate_r g (&10) + &1 <= beal_rate_r g (&11)`,
  ASM_SMT_TAC[BEAL_CAL_SWEEP_DATA_TWICE; BEAL_RATE_R_MONOTONE;
    BEAL_RATE_R_ZERO]);;

(* The exponential slack fee is minute *)
let BEAL_CAL_SWEEP_DATA_TINY = prove
 (`!g. exp (--(beal_rate_r g (&11)) / &4) <=
       beal_rate_r g (-- &3000000000)`,
  GEN_TAC THEN BEAL_RATES_TAC[]);;

let BEAL_CAL_SWEEP_DATA_BUDGET = prove
 (`!(k:K ring) q A J sd g.
        beal_cal_sweep_data_valid k q A J sd g /\
        &(extension_degree (subfield_generated k {},k) I) <=
        beal_rate_r g (&1)
        ==> beal_cal_sweep_data_error k J sd g
              (beal_rate_r g (&11) pow 2)
              (beal_rate_r g (&11) * beal_rate_r g (&12000) *
               beal_rate_r g (&510001) *
               exp (--(beal_rate_r g (&11)) / &4)) <=
            beal_rate_r g (&7500)`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[beal_cal_sweep_data_error; BEAL_ANGLE_OMEGA_EQ] THEN
  FIRST_ASSUM(SUBST1_TAC o MATCH_MP BEAL_CAL_SWEEP_DATA_VALID_ANGLE) THEN
  FIRST_ASSUM(SUBST1_TAC o MATCH_MP BEAL_CAL_SWEEP_DATA_VALID_TOP) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP BEAL_CAL_SWEEP_DATA_VALID_BASE) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_CAL_SWEEP_DATA_VALID_COUNT) THEN
  BEAL_RATES_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The noise estimate.                                                       *)
(* ------------------------------------------------------------------------- *)

(* The eventual noise estimate from the sweep entropy inequality (the        *)
(* hypothesis in the form of BEAL_STAP_SWEEP_ENTROPY)                        *)
let BEAL_CAL_SWEEP_DATA_NOISE_ESTIMATE = prove
 (`!k:K ring.
        number_field k /\
        eventually (\d. beal_stap_sweep_entropy (:A) (:I) k d) at_posinfinity
        ==> ?g0. !g. beal_rate_le g0 g
                     ==> beal_cal_sweep_data_noise_estimate (:A) (:I) k g`,
  GEN_TAC THEN REWRITE_TAC[EVENTUALLY_AT_POSINFINITY; real_ge] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (X_CHOOSE_TAC `b:real`)) THEN
  MP_TAC(SPEC `b:real` BEAL_RATE_BIG_R) THEN
  MP_TAC(SPEC `&(extension_degree (subfield_generated (k:K ring) {},k) I)`
    BEAL_RATE_BIG_R) THEN
  REWRITE_TAC[IMP_IMP] THEN
  DISCH_THEN(MP_TAC o MATCH_MP BEAL_RATE_EVENTUALLY_AND) THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `g0:beal_rate` THEN
  MATCH_MP_TAC MONO_FORALL THEN X_GEN_TAC `g:beal_rate` THEN
  MATCH_MP_TAC MONO_IMP THEN REWRITE_TAC[] THEN STRIP_TAC THEN
  REWRITE_TAC[beal_cal_sweep_data_noise_estimate] THEN
  REPEAT GEN_TAC THEN
  STRIP_TAC THEN
  EXISTS_TAC `beal_rate_r g (&11) pow 2` THEN
  EXISTS_TAC
   `beal_rate_r g (&11) * beal_rate_r g (&12000) *
    beal_rate_r g (&510001) * exp (--(beal_rate_r g (&11)) / &4)` THEN
  REWRITE_TAC[REAL_LE_POW_2] THEN CONJ_TAC THENL
   [ASM_SIMP_TAC[BEAL_CAL_SWEEP_DATA_BUDGET];
    ALL_TAC] THEN
  MATCH_MP_TAC BEAL_CAL_SWEEP_DATA_TEST_PRICE THEN
  ASM_SMT_TAC[BEAL_CAL_SWEEP_DATA_SLACK; BEAL_RATE_R_MONOTONE;
    BEAL_CAL_SWEEP_DATA_TWICE]);;

type_invention_error := false;;
