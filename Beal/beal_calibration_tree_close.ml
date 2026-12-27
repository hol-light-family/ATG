(* ========================================================================= *)
(* From the selection to the calibration: the proposition                    *)
(* beal_cal_tree_selection k s C (for every width step and accuracy,         *)
(* eventually in the rate, a sharp snapshot exists); the algebra that turns  *)
(* a sharp snapshot, the polar bound, the taper inequality and the volume    *)
(* certificates of the moves into the five comparisons of                    *)
(* beal_cal_state_good; and the theorem that beal_cal_tree_selection,        *)
(* beal_cal_moves_api, beal_cal_polar and beal_cal_taper give                *)
(* beal_cal_calibrated.                                                      *)
(*                                                                           *)
(*   beal_cal_tree_selection k s C       the sharp selection target          *)
(*   beal_cal_tree_gap k s t v           the gap of a place                  *)
(*   beal_cal_tree_markers k s A st t    rebate-adjusted cost of new markers *)
(*   beal_cal_tree_target k s q A st U t predicted increment for the pure    *)
(*                                       move                                *)
(*   BEAL_CAL_TREE_LOWER, _MINUS, _PURE_BARE, _IDLE, _MIXED                  *)
(*                                       the comparisons at a sharp snapshot *)
(*   BEAL_CAL_TREE_ABSORB, _MULTIPLE     the two eventual statements         *)
(*   BEAL_CAL_TREE_CALIBRATION_OF_SELECTION                                  *)
(*                                       from the selection to the           *)
(*                                       calibration                         *)
(* The gap of a node is beal_cal_tree_run_gap                                *)
(* (Beal/beal_calibration_tree_definitions.ml).                              *)
(* The test and the charge of the four moves at a state:                     *)
(* BEAL_CAL_TREE_MOVE_TEST_IDLE, _TEST_NEG, _TEST_PURE, _TEST_MIX,           *)
(* BEAL_CAL_TREE_MOVE_CHARGE_IDLE, _CHARGE_NEG, _CHARGE_MIX; the charge of   *)
(* the pure move is BEAL_CAL_TREE_PURE_CHARGE.                               *)
(*                                                                           *)
(* Encoding (see Beal/beal_calibration_tree_definitions.ml, _calibrated.ml,  *)
(* _polar.ml, _taper_definitions.ml, _move_bounds.ml).                       *)
(* - Everything is at the type complex. beal_cal_tree_selection k s C is a   *)
(*   PREDICATE on the input and the price (as beal_cal_calibrated,           *)
(*   beal_cal_polar, beal_cal_taper, beal_cal_moves_api): it is proved in    *)
(*   Beal/beal_calibration_tree_select.ml (BEAL_CAL_TREE_SELECTION) and is a *)
(*   hypothesis of BEAL_CAL_TREE_CALIBRATION_OF_SELECTION. Its states are on *)
(*   finite nonempty sets A of idx (FINITE A, ~(A = {}),                     *)
(*   beal_cal_state k s q A st), eventually in g is                          *)
(*   ?g0. !g. beal_rate_le g0 g ==> .., and 1 <= log D is                    *)
(*   &1 <= lib_rlog (&D) (the form of beal_cal_tree_run:                     *)
(*   BEAL_CAL_TREE_RUN_LOG_ONE).                                             *)
(* - A certificate of the action a at the log-scale w is a triple V with     *)
(*   beal_cal_act_vol k m a w V, with the value                              *)
(*   beal_cal_act_vol_pred k m a V; the log-scale -2 * log D is              *)
(*   -- &2 * lib_rlog (&D) (as for the certificate of a move:                *)
(*   Beal/beal_calibration_tree_move.ml); the logarithm of                   *)
(*   beal_cal_trans_n tt is log (&(beal_cal_trans_n tt)) (the form of        *)
(*   beal_cal_polar and of BEAL_CAL_MOVES_API_NEG; 0 < beal_cal_trans_n tt   *)
(*   by beal_cal_trans k s tt).                                              *)
(* - The negative, the pure, the mixed and the idle move are the tuples      *)
(*   beal_cal_tree_move_neg k U t tt V, _move_pure k s U t V,                *)
(*   _move_mix k s U t v V, _move_idle k D; the inequalities between t and   *)
(*   U that they need are hypotheses of the statements.                      *)
(* - The eventual statement of BEAL_CAL_TREE_MULTIPLE is                     *)
(*   ?d0. !d. d0 <= d ==> P d; its conclusion has &1 <= lib_rlog (&D) (as    *)
(*   beal_cal_tree_selection).                                               *)
(* - BEAL_CAL_TREE_PURE_CHARGE is proved from the equation for               *)
(*   beal_cal_act_vol_pred alone (no t <= U, no beal_cal_act_vol, no D).     *)
(* - The statements begin with the hypotheses beal_spectral_field k /\       *)
(*   beal_spectral_input k emb s, FINITE A (and ~(A = {}) in                 *)
(*   BEAL_CAL_TREE_LOWER), beal_cal_state k s q A st.                        *)
(* Inputs: Beal/beal_calibration_tree_definitions.ml,                        *)
(* Beal/beal_calibration_taper_definitions.ml.                               *)
(* Lemmas of the proof of BEAL_CAL_TREE_CALIBRATION_OF_SELECTION (prefix     *)
(* BEAL_CAL_TREE_CLOSE_): _EV (modus ponens under eventually in the rate),   *)
(* _EV_FINITE (eventually for all elements of a finite set, in the rate),    *)
(* _DIVIDES, _MODULUS, _MIX_CERTS (the                                       *)
(* certificates of the mixed moves at all places of a finite set for one     *)
(* width step).                                                              *)
(* Arithmetic priority: real.                                                *)
(* ========================================================================= *)

type_invention_error := false;;
needs "Beal/pbeal_prelude.ml";;
needs "Beal/beal_prelude.ml";;
needs "Beal/beal_calibration_tree_definitions.ml";;
needs "Beal/beal_calibration_taper_definitions.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* The sharp selection target.                                               *)
(* ------------------------------------------------------------------------- *)

let beal_cal_tree_selection = new_definition
 `beal_cal_tree_selection
     (k:complex ring) (s:beal_input)
     (C:beal_env->((complex)beal_wp_cmd#real->num)->real) <=>
    !D:num. 1 < D /\ &1 <= lib_rlog (&D)
            ==> !e. &0 < e
                    ==> ?g0. !g. beal_rate_le g0 g
                          ==> ?(q:num) A st base.
                                FINITE A /\ ~(A = {}) /\
                                beal_cal_state k s q A st /\
                                beal_cal_tree_sharp k s q A st C D g e base`;;

(* The gap of a place *)
let beal_cal_tree_gap = new_definition
 `beal_cal_tree_gap (k:complex ring) (s:beal_input) (t:real)
                    (v:complex->bool) =
    &(extension_degree (subfield_generated k {},k) I) *
    (&2 * beal_band_len (beal_spectral_input_band s) * t +
     beal_spectral_flag_w (beal_spectral_input_flag s v) *
     beal_spectral_input_s k s v)`;;

(* ------------------------------------------------------------------------- *)
(* The comparisons at a sharp snapshot.                                      *)
(* ------------------------------------------------------------------------- *)

(* Rebate-adjusted cost of new markers *)
let beal_cal_tree_markers = new_definition
 `beal_cal_tree_markers (k:complex ring) (s:beal_input) (A:idx->bool)
                        (st:beal_cal_state) (t:real) =
    &2 * &(extension_degree (subfield_generated k {},k) I) *
    beal_band_len (beal_spectral_input_band s) *
    (beal_cal_state_top st - sum A (\x. beal_cal_state_d st x) / &(CARD A) -
     t)`;;

(* Predicted increment for the pure move *)
let beal_cal_tree_target = new_definition
 `beal_cal_tree_target (k:complex ring) (s:beal_input) (q:num)
                       (A:idx->bool) (st:beal_cal_state) (U:real) (t:real) =
    beal_cal_state_b k s q A st *
    (&(CARD (beal_cal_x_coord (beal_spectral_input_m s))) * U + &2 * t) +
    (U - t) * &(extension_degree (subfield_generated k {},k) I) *
    beal_spectral_input_j k s +
    beal_cal_tree_markers k s A st t`;;

(* The test of the idle move at a state *)
let BEAL_CAL_TREE_MOVE_TEST_IDLE = prove
 (`!k s (q:num) A st (D:num).
        beal_cal_tree_move_test k s q A st (beal_cal_tree_move_idle k D) =
        beal_wp_test_add (beal_cal_state_old_marks k s q A st)
          (beal_cal_state_taps k s q A st (beal_cal_act_idle k))`,
  REWRITE_TAC[beal_cal_tree_move_test; BEAL_CAL_TREE_MOVE_IDLE_CLAUSES]);;

(* The test of the negative move at a state *)
let BEAL_CAL_TREE_MOVE_TEST_NEG = prove
 (`!k s (q:num) A st U t tt V.
        beal_cal_tree_move_test k s q A st
          (beal_cal_tree_move_neg k U t tt V) =
        beal_wp_test_add (beal_cal_state_old_marks k s q A st)
          (beal_cal_state_taps k s q A st (beal_cal_act_neg k U t tt))`,
  REWRITE_TAC[beal_cal_tree_move_test; BEAL_CAL_TREE_MOVE_NEG_CLAUSES]);;

(* The test of the pure move at a state is beal_cal_state_pure_test *)
let BEAL_CAL_TREE_MOVE_TEST_PURE = prove
 (`!k s (q:num) A st U t V.
        beal_cal_tree_move_test k s q A st
          (beal_cal_tree_move_pure k s U t V) =
        beal_cal_state_pure_test k s q A st U t`,
  REWRITE_TAC[beal_cal_tree_move_test; BEAL_CAL_TREE_MOVE_PURE_CLAUSES;
              beal_cal_state_pure_test]);;

(* The test of the mixed move at a state is beal_cal_state_mix_test *)
let BEAL_CAL_TREE_MOVE_TEST_MIX = prove
 (`!k s (q:num) A st U t v V.
        beal_cal_tree_move_test k s q A st
          (beal_cal_tree_move_mix k s U t v V) =
        beal_cal_state_mix_test k s q A st U t v`,
  REWRITE_TAC[beal_cal_tree_move_test; BEAL_CAL_TREE_MOVE_MIX_CLAUSES;
              beal_cal_state_mix_test]);;

(* The charge of the idle move vanishes *)
let BEAL_CAL_TREE_MOVE_CHARGE_IDLE = prove
 (`!k s (q:num) A st (D:num).
        beal_cal_tree_move_charge k s q A st (beal_cal_tree_move_idle k D) =
        &0`,
  REWRITE_TAC[beal_cal_tree_move_charge; BEAL_CAL_TREE_MOVE_IDLE_CLAUSES;
              BEAL_CAL_ACT_IDLE_CLAUSES; BEAL_CAL_ACT_IDLE_PRED; SUM_0;
              REAL_MUL_RZERO; REAL_ADD_LID]);;

(* The charge of the negative move *)
let BEAL_CAL_TREE_MOVE_CHARGE_NEG = prove
 (`!k s (q:num) A st U t tt V.
        beal_cal_tree_move_charge k s q A st
          (beal_cal_tree_move_neg k U t tt V) =
        --(beal_cal_state_b k s q A st *
           (&(CARD (beal_cal_x_coord (beal_spectral_input_m s))) * U +
            &2 * t)) +
        beal_cal_act_vol_pred k (beal_spectral_input_m s)
          (beal_cal_act_neg k U t tt) V`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[beal_cal_tree_move_charge; BEAL_CAL_TREE_MOVE_NEG_CLAUSES;
    SPECL [`k:complex ring`; `s:beal_input`] BEAL_CAL_ACT_NEG_H; SUM_NEG;
    BEAL_CAL_ACT_PURE_H_SUM] THEN REAL_ARITH_TAC);;

(* The charge of the mixed move *)
let BEAL_CAL_TREE_MOVE_CHARGE_MIX = prove
 (`!k s (q:num) A st U t v V.
        beal_cal_tree_move_charge k s q A st
          (beal_cal_tree_move_mix k s U t v V) =
        beal_cal_state_b k s q A st *
        (&(CARD (beal_cal_x_coord (beal_spectral_input_m s))) * U + &2 * t) +
        beal_cal_act_vol_pred k (beal_spectral_input_m s)
          (beal_cal_act_mix k s U t v) V +
        &2 * &(extension_degree (subfield_generated k {},k) I) *
        beal_band_len (beal_spectral_input_band s) *
        (beal_cal_state_top st - sum A (\x. beal_cal_state_d st x) / &(CARD A))`,
  REWRITE_TAC[beal_cal_tree_move_charge; BEAL_CAL_TREE_MOVE_MIX_CLAUSES;
              BEAL_CAL_ACT_MIX_H_SUM; REAL_SUB_RZERO]);;

let BEAL_CAL_TREE_LOWER = prove
 (`!k emb s (q:num) A st C (D:num) g e base U t tt (m:num) V.
        beal_spectral_field k /\ beal_spectral_input k emb s /\
        FINITE A /\ ~(A = {}) /\ beal_cal_state k s q A st /\
        beal_cal_tree_sharp k s q A st C D g e base /\
        beal_cal_polar k s C /\ beal_cal_trans k s tt /\
        ~(D EXP 2 = 0) /\ (m * beal_cal_trans_n tt) divides (D EXP 2) /\
        &0 <= t /\ t <= U /\
        beal_rate_r g (&12000) + U <= beal_rate_r g (&500000) /\
        beal_cal_state_res_net k s q A st C (beal_cal_act_pure k s U t) m
          (beal_rate_r g (&500000)) +
        beal_cal_tree_markers k s A st t - beal_rate_r g (-- &10000) <=
        beal_cal_state_cost s q A st C
          (beal_cal_state_pure_test k s q A st U t) /\
        beal_cal_act_vol k (beal_spectral_input_m s)
          (beal_cal_act_neg k U t tt) (-- &2 * lib_rlog (&D)) V /\
        beal_cal_act_vol_pred k (beal_spectral_input_m s)
          (beal_cal_act_neg k U t tt) V <=
        (U - t) * &(extension_degree (subfield_generated k {},k) I) *
        (&2 * log (&(beal_cal_trans_n tt)) - beal_spectral_input_j k s) +
        e / &7 /\
        beal_cal_tree_move_small k s D (beal_cal_tree_move_neg k U t tt V) g /\
        beal_rate_r g (-- &1500) <= e / &7
        ==> base + beal_cal_tree_target k s q A st U t <=
            beal_cal_state_cost s q A st C
              (beal_cal_state_pure_test k s q A st U t) +
            &5 * (e / &7)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_CAL_TREE_SHARP_REGULAR) THEN
  FIRST_ASSUM(MP_TAC o SPECL
   [`q:num`; `A:idx->bool`; `st:beal_cal_state`; `U:real`; `t:real`;
    `tt:beal_cal_trans`; `m:num`; `D EXP 2`; `beal_rate_r g (&500000)`] o
   GEN_REWRITE_RULE I [beal_cal_polar]) THEN
  ANTS_TAC THENL
   [ASM_SMT_TAC[BEAL_CAL_STATE_REGULAR_Q_LO; BEAL_RATE_N_POS;
     BEAL_CAL_STATE_REGULAR_D_BOUNDS];
    ALL_TAC] THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP BEAL_CAL_TREE_SHARP_LOWER) THEN
  FIRST_ASSUM(MP_TAC o SPEC `beal_cal_tree_move_neg k U t tt V` o
    MATCH_MP BEAL_CAL_TREE_SHARP_UPPER) THEN
  ANTS_TAC THENL
   [ASM_SMT_TAC[BEAL_CAL_TREE_MOVE_NEG];
    ALL_TAC] THEN
  REWRITE_TAC[BEAL_CAL_TREE_MOVE_TEST_NEG; BEAL_CAL_TREE_MOVE_CHARGE_NEG] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[beal_cal_tree_target; beal_cal_tree_markers]) THEN
  REWRITE_TAC[beal_cal_tree_target; beal_cal_tree_markers] THEN
  ASM_SMT_TAC[BEAL_RATE_R_MONOTONE]);;

let BEAL_CAL_TREE_PURE_CHARGE = prove
 (`!k s (q:num) A st U t V.
        beal_cal_act_vol_pred k (beal_spectral_input_m s)
          (beal_cal_act_pure k s U t) V =
        (U - t) * &(extension_degree (subfield_generated k {},k) I) *
        beal_spectral_input_j k s
        ==> beal_cal_tree_move_charge k s q A st
              (beal_cal_tree_move_pure k s U t V) =
            beal_cal_tree_target k s q A st U t`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  ASM_REWRITE_TAC[beal_cal_tree_move_charge; beal_cal_tree_target;
                  beal_cal_tree_markers; BEAL_CAL_TREE_MOVE_PURE_CLAUSES;
                  BEAL_CAL_ACT_PURE_H_SUM]);;

let BEAL_CAL_TREE_MINUS = prove
 (`!k emb s (q:num) A st C (D:num) g e base U t w V.
        beal_spectral_field k /\ beal_spectral_input k emb s /\
        FINITE A /\ beal_cal_state k s q A st /\
        beal_cal_tree_sharp k s q A st C D g e base /\
        base + beal_cal_tree_target k s q A st U t <=
        beal_cal_state_cost s q A st C
          (beal_cal_state_pure_test k s q A st U t) + &5 * (e / &7) /\
        beal_rate_r g (-- &1500) <= e / &7 /\
        t - w <= U /\
        beal_cal_act_vol k (beal_spectral_input_m s)
          (beal_cal_act_pure k s U (t - w)) (-- &2 * lib_rlog (&D)) V /\
        beal_cal_act_vol_pred k (beal_spectral_input_m s)
          (beal_cal_act_pure k s U (t - w)) V =
        (U - (t - w)) * &(extension_degree (subfield_generated k {},k) I) *
        beal_spectral_input_j k s /\
        beal_cal_tree_move_small k s D
          (beal_cal_tree_move_pure k s U (t - w) V) g
        ==> beal_cal_state_cost s q A st C
              (beal_cal_state_pure_test k s q A st U (t - w)) <=
            beal_cal_state_cost s q A st C
              (beal_cal_state_pure_test k s q A st U t) -
            w * (&2 * beal_cal_state_b k s q A st -
                 &(extension_degree (subfield_generated k {},k) I) *
                 (beal_spectral_input_j k s +
                  &2 * beal_band_len (beal_spectral_input_band s))) +
            e`,
  ASM_SMT_TAC[BEAL_CAL_TREE_SHARP_UPPER; BEAL_CAL_TREE_MOVE_PURE;
    BEAL_CAL_TREE_PURE_CHARGE; BEAL_CAL_TREE_MOVE_TEST_PURE; beal_cal_tree_target;
    beal_cal_tree_markers; BEAL_RATE_R_POS]);;

let BEAL_CAL_TREE_PURE_BARE = prove
 (`!k emb s (q:num) A st C (D:num) g e base U t V.
        beal_spectral_field k /\ beal_spectral_input k emb s /\
        FINITE A /\ beal_cal_state k s q A st /\
        beal_cal_tree_sharp k s q A st C D g e base /\
        base + beal_cal_tree_target k s q A st U t <=
        beal_cal_state_cost s q A st C
          (beal_cal_state_pure_test k s q A st U t) + &5 * (e / &7) /\
        t <= U /\
        beal_cal_act_vol k (beal_spectral_input_m s)
          (beal_cal_act_pure k s U t) (-- &2 * lib_rlog (&D)) V /\
        beal_cal_act_vol_pred k (beal_spectral_input_m s)
          (beal_cal_act_pure k s U t) V =
        (U - t) * &(extension_degree (subfield_generated k {},k) I) *
        beal_spectral_input_j k s /\
        beal_cal_tree_move_small k s D (beal_cal_tree_move_pure k s U t V) g /\
        beal_rate_r g (&30000) + &5 * (e / &7) <= beal_rate_r g (&40000)
        ==> beal_cal_state_cost s q A st C
              (beal_cal_state_taps k s q A st (beal_cal_act_pure k s U t)) <=
            beal_cal_state_cost s q A st C
              (beal_cal_state_pure_test k s q A st U t) -
            beal_cal_state_budget k s A st + beal_rate_r g (&40000)`,
  ASM_SMT_TAC[BEAL_CAL_TREE_SHARP_BARE; BEAL_CAL_TREE_MOVE_PURE_CLAUSES;
    BEAL_CAL_TREE_MOVE_PURE; BEAL_CAL_TREE_PURE_CHARGE]);;

let BEAL_CAL_TREE_IDLE = prove
 (`!k emb s (q:num) A st C (D:num) g e base.
        beal_spectral_field k /\ beal_spectral_input k emb s /\
        FINITE A /\ beal_cal_state k s q A st /\
        beal_cal_tree_sharp k s q A st C D g e base /\
        beal_rate_r g (-- &1500) <= e / &7 /\
        beal_cal_tree_move_small k s D (beal_cal_tree_move_idle k D) g
        ==> beal_cal_state_cost s q A st C
              (beal_wp_test_add (beal_cal_state_old_marks k s q A st)
                 (beal_cal_state_taps k s q A st (beal_cal_act_idle k))) +
            beal_cal_state_res_cost k s A st (beal_cal_act_idle k) (D EXP 2)
              (beal_rate_r g (&500000)) <=
            beal_cal_state_cost s q A st C
              (beal_wp_test_add
                 (beal_wp_test_add (beal_cal_state_old_marks k s q A st)
                    (beal_cal_state_taps k s q A st (beal_cal_act_idle k)))
                 (beal_cal_state_reserve k s q A st (beal_cal_act_idle k)
                    (D EXP 2) (beal_rate_r g (&500000)))) +
            e`,
  ASM_SMT_TAC[BEAL_SPECTRAL_FIELD_NUMBER_FIELD; BEAL_CAL_TREE_SHARP_LOWER;
    BEAL_CAL_TREE_SHARP_UPPER; BEAL_CAL_TREE_MOVE_IDLE;
    BEAL_CAL_TREE_MOVE_TEST_IDLE; BEAL_CAL_TREE_MOVE_CHARGE_IDLE;
    beal_cal_state_res_net; BEAL_RATE_R_POS]);;

let BEAL_CAL_TREE_MIXED = prove
 (`!k emb s (q:num) A st C (D:num) g e base U t v V.
        beal_spectral_field k /\ beal_spectral_input k emb s /\
        FINITE A /\ beal_cal_state k s q A st /\
        beal_cal_tree_sharp k s q A st C D g e base /\
        base + beal_cal_tree_target k s q A st U t <=
        beal_cal_state_cost s q A st C
          (beal_cal_state_pure_test k s q A st U t) + &5 * (e / &7) /\
        beal_rate_r g (-- &1500) <= e / &7 /\
        v IN tr_arith_fin_place k /\
        &0 <= t - beal_spectral_flag_w (beal_spectral_input_flag s v) / &2 /\
        t + beal_spectral_flag_w (beal_spectral_input_flag s v) / &2 <= U /\
        beal_cal_act_vol k (beal_spectral_input_m s)
          (beal_cal_act_mix k s U t v) (-- &2 * lib_rlog (&D)) V /\
        beal_cal_act_vol_pred k (beal_spectral_input_m s)
          (beal_cal_act_mix k s U t v) V <=
        (U - t) * &(extension_degree (subfield_generated k {},k) I) *
        beal_spectral_input_j k s +
        &(extension_degree (subfield_generated k {},k) I) *
        beal_spectral_flag_w (beal_spectral_input_flag s v) *
        beal_spectral_input_s k s v +
        e / &7 /\
        beal_cal_tree_move_small k s D
          (beal_cal_tree_move_mix k s U t v V) g /\
        beal_rate_r g (&30000) +
        (beal_cal_tree_gap k s t v + &6 * (e / &7)) <=
        beal_rate_r g (&40000)
        ==> beal_cal_state_cost s q A st C
              (beal_cal_state_mix_test k s q A st U t v) <=
            beal_cal_state_cost s q A st C
              (beal_cal_state_pure_test k s q A st U t) +
            beal_cal_tree_gap k s t v + e /\
            beal_cal_state_cost s q A st C
              (beal_cal_state_taps k s q A st
                 (beal_cal_act_mix k s U t v)) <=
            beal_cal_state_cost s q A st C
              (beal_cal_state_pure_test k s q A st U t) -
            beal_cal_state_budget k s A st + beal_rate_r g (&40000)`,
  ASM_SMT_TAC[BEAL_CAL_TREE_MOVE_MIX; BEAL_CAL_TREE_SHARP_UPPER;
    BEAL_CAL_TREE_SHARP_BARE; BEAL_CAL_TREE_MOVE_MIX_CLAUSES;
    BEAL_CAL_TREE_MOVE_TEST_MIX; BEAL_CAL_TREE_MOVE_CHARGE_MIX;
    beal_cal_tree_target; beal_cal_tree_markers; beal_cal_tree_gap]);;

(* ------------------------------------------------------------------------- *)
(* The two eventual statements.                                              *)
(* ------------------------------------------------------------------------- *)

let BEAL_CAL_TREE_ABSORB = prove
 (`!(i:int) (j:int) x.
        &1 <= i /\ i < j
        ==> ?g0. !g. beal_rate_le g0 g
                     ==> beal_rate_r g i + x <= beal_rate_r g j`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPEC `x:real` BEAL_RATE_BIG_R) THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `g0:beal_rate` THEN
  MATCH_MP_TAC MONO_FORALL THEN X_GEN_TAC `g:beal_rate` THEN
  MATCH_MP_TAC MONO_IMP THEN REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(SPECL [`g:beal_rate`; `i:int`; `&1:int`] BEAL_RATE_R_ADD) THEN
  MP_TAC(SPECL [`beal_rate_r g i`; `&2`; `beal_rate_r g (&1)`]
    REAL_LT_LMUL) THEN
  ASM_SMT_TAC[BEAL_RATE_BIG; BEAL_RATE_R_MONOTONE]);;

let BEAL_CAL_TREE_MULTIPLE = prove
 (`!(P:num->bool) (m:num).
        0 < m /\ (?d0. !d. d0 <= d ==> P d)
        ==> ?D. m divides D /\ 1 < D /\ &1 <= lib_rlog (&D) /\ P D`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (X_CHOOSE_TAC `d0:num`)) THEN
  EXISTS_TAC `m * (d0 + 3)` THEN
  SUBGOAL_THEN `d0 + 3 <= m * (d0 + 3)` ASSUME_TAC THENL
   [GEN_REWRITE_TAC LAND_CONV [ARITH_RULE `n = 1 * n`] THEN
    REWRITE_TAC[LE_MULT_RCANCEL] THEN ASM_ARITH_TAC;
    ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [CONV_TAC NUMBER_RULE;
    ASM_ARITH_TAC;
    SUBGOAL_THEN `&3 <= &(m * (d0 + 3))` ASSUME_TAC THENL
     [REWRITE_TAC[REAL_OF_NUM_LE] THEN ASM_ARITH_TAC; ALL_TAC] THEN
    ASM_SMT_TAC[LIB_RLOG_POS; LOG_EXP; LOG_MONO_LE_IMP; E_APPROX_32];
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_ARITH_TAC]);;

(* ------------------------------------------------------------------------- *)
(* Lemmas for BEAL_CAL_TREE_CALIBRATION_OF_SELECTION.                        *)
(* ------------------------------------------------------------------------- *)

(* Eventual facts in the rate: modus ponens under "eventually" *)
let BEAL_CAL_TREE_CLOSE_EV = prove
 (`!P Q. (?g0. !g. beal_rate_le g0 g ==> P g ==> Q g)
         ==> (?g0. !g. beal_rate_le g0 g ==> P g)
             ==> (?g0. !g. beal_rate_le g0 g ==> Q g)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`P:beal_rate->bool`; `\g:beal_rate. (P g:bool) ==> Q g`]
    BEAL_RATE_EVENTUALLY_AND) THEN
  ASM_SMT_TAC[]);;

(* Eventually in the rate, for all elements of a finite set *)
let BEAL_CAL_TREE_CLOSE_EV_FINITE = prove
 (`!(P:X->beal_rate->bool) s.
        FINITE s /\
        (!x. x IN s ==> ?g0. !g. beal_rate_le g0 g ==> P x g)
        ==> ?g0. !g. beal_rate_le g0 g ==> !x. x IN s ==> P x g`,
  GEN_TAC THEN REWRITE_TAC[IMP_CONJ] THEN
  MATCH_MP_TAC FINITE_INDUCT_STRONG THEN
  ASM_SIMP_TAC[NOT_IN_EMPTY; FORALL_IN_INSERT; BEAL_RATE_EVENTUALLY_AND]);;

(* A divisor of D divides in a ring what D divides *)
let BEAL_CAL_TREE_CLOSE_DIVIDES = prove
 (`!(r:A ring) (p:num) (D:num) x.
        p divides D /\ ring_divides r (ring_of_num r D) x
        ==> ring_divides r (ring_of_num r p) x`,
  ASM_SMT_TAC[divides; RING_OF_NUM_MUL; RING_DIVIDES_TRANS; RING_DIVIDES_RMUL;
    RING_DIVIDES_REFL; RING_OF_NUM]);;

(* The arithmetic of the modulus *)
let BEAL_CAL_TREE_CLOSE_MODULUS = prove
 (`!(M:num) (p:num) (N:num) (D:num).
        (M * (p EXP 2 * N)) divides D
        ==> p divides D /\ M divides (D EXP 2) /\
            (p EXP 2 * N) divides (D EXP 2)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[EXP_2] THEN CONV_TAC NUMBER_RULE);;

(* The mixed certificates for a multiple D of m, all places of small at once *)
let BEAL_CAL_TREE_CLOSE_MIX_CERTS = prove
 (`!k s U t small e (m:num).
        beal_cal_moves_api k s /\ FINITE small /\
        small SUBSET tr_arith_fin_place k /\
        (!v. v IN small
             ==> &0 <= t - beal_spectral_flag_w (beal_spectral_input_flag s v) /
                         &2 /\
                 t + beal_spectral_flag_w (beal_spectral_input_flag s v) / &2 <=
                 U) /\
        &0 < e /\ 0 < m
        ==> ?D:num.
              m divides D /\ 1 < D /\ &1 <= lib_rlog (&D) /\
              ?Vm. !v. v IN small
                       ==> beal_cal_act_vol k (beal_spectral_input_m s)
                             (beal_cal_act_mix k s U t v)
                             (-- &2 * lib_rlog (&D)) (Vm v) /\
                           beal_cal_act_vol_pred k (beal_spectral_input_m s)
                             (beal_cal_act_mix k s U t v) (Vm v) <=
                           (U - t) *
                           &(extension_degree (subfield_generated k {},k) I) *
                           beal_spectral_input_j k s +
                           &(extension_degree (subfield_generated k {},k) I) *
                           beal_spectral_flag_w (beal_spectral_input_flag s v) *
                           beal_spectral_input_s k s v + e`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`\(v:complex->bool) (d:num).
        ?V. beal_cal_act_vol k (beal_spectral_input_m s)
              (beal_cal_act_mix k s U t v) (-- &2 * log (&d)) V /\
            beal_cal_act_vol_pred k (beal_spectral_input_m s)
              (beal_cal_act_mix k s U t v) V <=
            (U - t) *
            &(extension_degree (subfield_generated k {},k) I) *
            beal_spectral_input_j k s +
            &(extension_degree (subfield_generated k {},k) I) *
            beal_spectral_flag_w (beal_spectral_input_flag s v) *
            beal_spectral_input_s k s v + e`;
    `small:(complex->bool)->bool`] FINITE_EVENTUALLY_FORALL) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [ASM_SMT_TAC[BEAL_CAL_MOVES_API_MIX];
    ALL_TAC] THEN
  DISCH_THEN(fun th ->
    MP_TAC(MATCH_MP BEAL_CAL_TREE_MULTIPLE (CONJ (ASSUME `0 < m`) th))) THEN
  ASM_SMT_TAC[LIB_RLOG_NUM]);;

(* ------------------------------------------------------------------------- *)
(* From the selection to the calibration.                                    *)
(* ------------------------------------------------------------------------- *)

let BEAL_CAL_TREE_CALIBRATION_OF_SELECTION = prove
 (`!k emb s C.
        beal_spectral_field k /\ beal_spectral_input k emb s /\
        beal_cal_tree_selection k s C /\ beal_cal_moves_api k s /\
        beal_cal_polar k s C /\ beal_cal_taper k s C
        ==> beal_cal_calibrated k s C`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[beal_cal_calibrated] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REPEAT GEN_TAC THEN
  STRIP_TAC THEN
  MATCH_MP_TAC(MESON[]
   `(!r:beal_rate. R r) ==> ?r0. !r. beal_rate_le r0 r ==> R r`) THEN
  X_GEN_TAC `r:beal_rate` THEN
  ABBREV_TAC `e = beal_rate_r r (-- &500)` THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_SPECTRAL_FIELD_NUMBER_FIELD) THEN
  SUBGOAL_THEN `&0 < e /\ e <= &1` STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[BEAL_RATE_R_POS; BEAL_RATE_R_MONOTONE; BEAL_RATE_R_ZERO];
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 < e / &7` ASSUME_TAC THENL
   [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  MP_TAC(SPEC `beal_spectral_input_band s` BEAL_BAND_WIDTH_POS) THEN
  ABBREV_TAC `wd = beal_band_width (beal_spectral_input_band s)` THEN
  DISCH_TAC THEN
  SUBGOAL_THEN `&0 <= t /\ t <= U /\ &0 <= t - wd /\ t - wd <= U`
  STRIP_ASSUME_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  (* the negative move and the taper modulus *)
  FIRST_ASSUM(MP_TAC o SPECL [`U:real`; `t:real`; `e / &7`] o
    MATCH_MP BEAL_CAL_MOVES_API_NEG) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `tt:beal_cal_trans` STRIP_ASSUME_TAC) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_CAL_TRANS_POS) THEN
  UNDISCH_TAC `beal_cal_taper k s C` THEN
  GEN_REWRITE_TAC LAND_CONV [beal_cal_taper] THEN
  DISCH_THEN(X_CHOOSE_THEN `p:num` (CONJUNCTS_THEN2 ASSUME_TAC
    (LABEL_TAC "tap"))) THEN
  (* the width step D and the certificates of the mixed moves *)
  MP_TAC(SPECL
   [`k:complex ring`; `s:beal_input`; `U:real`; `t:real`;
    `small:(complex->bool)->bool`; `e / &7`;
    `M * (p EXP 2 * beal_cal_trans_n tt)`] BEAL_CAL_TREE_CLOSE_MIX_CERTS) THEN
  ANTS_TAC THENL
   [ASM_SMT_TAC[LT_MULT; EXP_LT_0];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `D:num` (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (X_CHOOSE_THEN
       `Vm:(complex->bool)->
           ((complex->complex)->idx->real)#
           ((complex->complex)->idx->idx->complex)#(idx->num)`
       (LABEL_TAC "mix")))))) THEN
  (* the certificates of the negative move and of the two pure moves *)
  FIRST_X_ASSUM(X_CHOOSE_THEN
     `Vn:((complex->complex)->idx->real)#
         ((complex->complex)->idx->idx->complex)#(idx->num)`
     STRIP_ASSUME_TAC o SPEC `-- &2 * lib_rlog (&D)`) THEN
  FIRST_ASSUM(MP_TAC o SPECL [`U:real`; `t:real`] o
    MATCH_MP BEAL_CAL_MOVES_API_PURE) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN
     `Vp:((complex->complex)->idx->real)#
         ((complex->complex)->idx->idx->complex)#(idx->num)`
     STRIP_ASSUME_TAC o SPEC `-- &2 * lib_rlog (&D)`) THEN
  FIRST_ASSUM(MP_TAC o SPECL [`U:real`; `t - wd:real`] o
    MATCH_MP BEAL_CAL_MOVES_API_PURE) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN
     `Vb:((complex->complex)->idx->real)#
         ((complex->complex)->idx->idx->complex)#(idx->num)`
     STRIP_ASSUME_TAC o SPEC `-- &2 * lib_rlog (&D)`) THEN
  (* all required moves are fixed before g: their types *)
  SUBGOAL_THEN
   `beal_cal_tree_move k s D (beal_cal_tree_move_idle k D) /\
    beal_cal_tree_move k s D (beal_cal_tree_move_neg k U t tt Vn) /\
    beal_cal_tree_move k s D (beal_cal_tree_move_pure k s U t Vp) /\
    beal_cal_tree_move k s D (beal_cal_tree_move_pure k s U (t - wd) Vb)`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[BEAL_CAL_TREE_MOVE_IDLE; BEAL_CAL_TREE_MOVE_NEG;
     BEAL_CAL_TREE_MOVE_PURE];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!v. v IN small
        ==> v IN tr_arith_fin_place k /\
            &0 <= t - beal_spectral_flag_w (beal_spectral_input_flag s v) / &2 /\
            t + beal_spectral_flag_w (beal_spectral_input_flag s v) / &2 <= U /\
            beal_cal_tree_move k s D (beal_cal_tree_move_mix k s U t v (Vm v))`
  (LABEL_TAC "mixty") THENL
   [ASM_SMT_TAC[BEAL_CAL_TREE_MOVE_MIX];
    ALL_TAC] THEN
  (* the eventual facts in g *)
  FIRST_ASSUM(MP_TAC o SPEC `D:num` o
    GEN_REWRITE_RULE I [beal_cal_tree_selection]) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o SPEC `e:real`) THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC BEAL_CAL_TREE_CLOSE_EV THEN
  USE_THEN "tap" MP_TAC THEN MATCH_MP_TAC BEAL_CAL_TREE_CLOSE_EV THEN
  MP_TAC(SPEC `e / &7` BEAL_RATE_SMALL) THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC BEAL_CAL_TREE_CLOSE_EV THEN
  MP_TAC(SPEC `U:real` BEAL_RATE_BIG_R) THEN
  MATCH_MP_TAC BEAL_CAL_TREE_CLOSE_EV THEN
  MP_TAC(SPECL [`&12000:int`; `&500000:int`; `U:real`]
    BEAL_CAL_TREE_ABSORB) THEN
  ANTS_TAC THENL [CONV_TAC INT_REDUCE_CONV; ALL_TAC] THEN
  MATCH_MP_TAC BEAL_CAL_TREE_CLOSE_EV THEN
  MAP_EVERY (fun mv ->
    MP_TAC(SPECL
     [`k:complex ring`; `emb:(complex->bool)->complex->real`; `s:beal_input`;
      `D:num`; mv] BEAL_CAL_TREE_MOVE_SMALL_EVENTUALLY) THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC BEAL_CAL_TREE_CLOSE_EV)
   [`beal_cal_tree_move_idle k D`; `beal_cal_tree_move_neg k U t tt Vn`;
    `beal_cal_tree_move_pure k s U t Vp`;
    `beal_cal_tree_move_pure k s U (t - wd) Vb`] THEN
  MP_TAC(SPECL [`&30000:int`; `&40000:int`; `&5 * (e / &7)`]
    BEAL_CAL_TREE_ABSORB) THEN
  ANTS_TAC THENL [CONV_TAC INT_REDUCE_CONV; ALL_TAC] THEN
  MATCH_MP_TAC BEAL_CAL_TREE_CLOSE_EV THEN
  MP_TAC(ISPECL
   [`\(v:complex->bool) (g:beal_rate).
        beal_cal_tree_move_small k s D
          (beal_cal_tree_move_mix k s U t v (Vm v)) g /\
        beal_rate_r g (&30000) +
        (beal_cal_tree_gap k s t v + &6 * (e / &7)) <=
        beal_rate_r g (&40000)`;
    `small:(complex->bool)->bool`] BEAL_CAL_TREE_CLOSE_EV_FINITE) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [X_GEN_TAC `v:complex->bool` THEN DISCH_TAC THEN
    MATCH_MP_TAC BEAL_RATE_EVENTUALLY_AND THEN CONJ_TAC THENL
     [ASM_SIMP_TAC[BEAL_CAL_TREE_MOVE_SMALL_EVENTUALLY];
      MATCH_MP_TAC BEAL_CAL_TREE_ABSORB THEN CONV_TAC INT_REDUCE_CONV];
    ALL_TAC] THEN
  MATCH_MP_TAC BEAL_CAL_TREE_CLOSE_EV THEN
  MATCH_MP_TAC(MESON[]
   `(!g:beal_rate. R g) ==> ?g0. !g. beal_rate_le g0 g ==> R g`) THEN
  X_GEN_TAC `g:beal_rate` THEN
  DISCH_THEN(LABEL_TAC "mixg") THEN
  REPLICATE_TAC 8 DISCH_TAC THEN
  DISCH_THEN(LABEL_TAC "tapg") THEN
  DISCH_THEN(X_CHOOSE_THEN `q:num` (X_CHOOSE_THEN `A:idx->bool`
   (X_CHOOSE_THEN `st:beal_cal_state` (X_CHOOSE_THEN `base:real`
     STRIP_ASSUME_TAC)))) THEN
  (* the pointwise argument at g *)
  MAP_EVERY EXISTS_TAC
   [`q:num`; `A:idx->bool`; `st:beal_cal_state`; `D EXP 2`] THEN
  MP_TAC(SPECL [`M:num`; `p:num`; `beal_cal_trans_n tt`; `D:num`]
    BEAL_CAL_TREE_CLOSE_MODULUS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[EXP_LT_0] THEN
  CONJ_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN
   `beal_rate_r g (-- &1500) <= e / &7 /\ U <= beal_rate_r g (&12000)`
  STRIP_ASSUME_TAC THENL
   [MP_TAC(SPECL [`g:beal_rate`; `-- &1500:int`; `-- &1:int`]
      BEAL_RATE_R_MONOTONE) THEN
    MP_TAC(SPECL [`g:beal_rate`; `&1:int`; `&12000:int`]
      BEAL_RATE_R_MONOTONE) THEN
    CONV_TAC INT_REDUCE_CONV THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_CAL_TREE_SHARP_REGULAR) THEN
  (* the taper inequality at the modulus p *)
  SUBGOAL_THEN
   `beal_cal_state_res_net k s q A st C (beal_cal_act_pure k s U t) (p EXP 2)
      (beal_rate_r g (&500000)) +
    beal_cal_tree_markers k s A st t - beal_rate_r g (-- &10000) <=
    beal_cal_state_cost s q A st C (beal_cal_state_pure_test k s q A st U t)`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[beal_cal_state_res_net; beal_cal_state_cost;
     beal_cal_tree_markers; beal_cal_state_pure_test; DIVIDES_REFL;
     BEAL_CAL_TREE_SHARP_DVD_POW; BEAL_CAL_TREE_CLOSE_DIVIDES];
    ALL_TAC] THEN
  (* the polar lower bound matched with the markers *)
  SUBGOAL_THEN
   `base + beal_cal_tree_target k s q A st U t <=
    beal_cal_state_cost s q A st C (beal_cal_state_pure_test k s q A st U t) +
    &5 * (e / &7)`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[BEAL_CAL_TREE_LOWER; EXP_EQ_0];
    ALL_TAC] THEN
  (* the six conjuncts of beal_cal_state_good *)
  ASM_REWRITE_TAC[beal_cal_state_good] THEN REPEAT CONJ_TAC THENL
   [ASM_SIMP_TAC[BEAL_CAL_TREE_MINUS];
    ASM_SMT_TAC[BEAL_CAL_TREE_MIXED; beal_cal_tree_gap];
    ASM_SIMP_TAC[BEAL_CAL_TREE_PURE_BARE];
    X_GEN_TAC `v:complex->bool` THEN STRIP_TAC THEN
    REMOVE_THEN "mixty" (MP_TAC o SPEC `v:complex->bool`) THEN
    REMOVE_THEN "mixg" (MP_TAC o SPEC `v:complex->bool`) THEN
    REMOVE_THEN "mix" (MP_TAC o SPEC `v:complex->bool`) THEN
    ASM_SIMP_TAC[BEAL_CAL_TREE_MIXED];
    ASM_SIMP_TAC[BEAL_CAL_TREE_IDLE]]);;

type_invention_error := false;;
