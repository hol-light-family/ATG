(* ========================================================================= *)
(* The taper readings of a calibration state: in every Galois slot ta the    *)
(* transformed leaf signals at the gate input (the stage matrix applied to   *)
(* the leaf at the packet position of the slot) are read through marker      *)
(* windows on the leaf band of the state, at the heights of the ramp; the    *)
(* reading beal_cal_taper_tint is the sup of these window readings. What a   *)
(* world sees in it (BEAL_CAL_TAPER_TINT_SEES: the world, the typing of the  *)
(* value and the assignment; BEAL_CAL_TAPER_REALIZES_PROFILE_SIGNAL), and    *)
(* the charge it costs above the new markers of the state                    *)
(* (BEAL_CAL_TAPER_TINT_UB).                                                 *)
(*                                                                           *)
(*   beal_cal_taper_packet s x ta                                            *)
(*                     the packet position carrying slot ta at index x       *)
(*   beal_cal_taper_signal k s q A st j n ta b z                             *)
(*                     the signal after transformation at the gate input     *)
(*   beal_cal_taper_tint_win k s q A st j n ta b                             *)
(*                     the marker window of the transformed signal           *)
(*   beal_cal_taper_tint k s q A st Z H                                      *)
(*                     all transformed leaves read through the ramp          *)
(*                                                                           *)
(* Encoding (that of Beal/beal_calibration_state.ml, _primed.ml,             *)
(* _primed_eval.ml, _taper_crop.ml and Beal/beal_packet_sees.ml).            *)
(* - Everything is at the type complex (a state depends on an input s):      *)
(*   k:complex ring, s:beal_input with beal_spectral_field k /\              *)
(*   beal_spectral_input k emb s, st:beal_cal_state on the index set A with  *)
(*   beal_cal_state k s q A st. The scaled model is                          *)
(*   Z:(complex->B)#(I)net#(I->beal_lm)#(I->real)#(I->real) (the             *)
(*   abbreviation beal_sm has the type variable K) with                      *)
(*   beal_sm_scaled_model k v kappa Z; W is a world of beal_sm_series Z.     *)
(* - THE ROW INDEX is the pair of arguments (j:idx) (n:num) with j IN A and  *)
(*   n < q; a sup or a sum over the rows is the iterated one over A and      *)
(*   {n | n < q} (the form of BEAL_CAL_STATE_SUM_J_DENOM, _TAPS_EQ,          *)
(*   _RESERVE_EQ, so that BEAL_CAL_TAPER_COLLECT_P applies twice).           *)
(* - A Galois slot is ta IN group_carrier (galois_group (subfield_generated  *)
(*   k {},k) I) (the Galois group itself, as in beal_sm_taper_pack and in    *)
(*   beal_cal_taper_piece, beal_cal_taper_crop); the sup over the slots is   *)
(*   beal_pc_read_fsup over that carrier. The side b is a bool (as in        *)
(*   Beal/beal_packet.ml); the sup over the two sides is beal_pc_read_fsup   *)
(*   over (:bool).                                                           *)
(* - beal_cal_taper_packet s x ta is the code                                *)
(*   ixpair x (ixinl (ixinl (beal_spectral_input_slot_ix s ta))) of the      *)
(*   index set beal_cal_state_ix s A = ixprod A (letters).                   *)
(* - beal_cal_taper_signal: the stage matrix applied to a vector v, at the   *)
(*   row n, is rmatrix_apply (ring_of_integers k) {i | i < q} {i | i < q}    *)
(*   (beal_packet_stage_m ..) v n, THE VERY TERM inside                      *)
(*   beal_packet_stage_gate, with v = beal_packet_leaf_sig (leaf)            *)
(*   (beal_packet_letter ix z (packet) b): so BEAL_CAL_TAPER_OUT_SIGNAL is   *)
(*   proved by unfolding. The value is an integer of k for n < q (outside    *)
(*   it is the junk of RESTRICTION).                                         *)
(* - beal_cal_taper_tint_win is the marker window beal_wp_win_marker k (env) *)
(*   (side b) of the map \z. inverse ta (signal .. z) (restricted to the     *)
(*   carrier: BEAL_CAL_TAPER_TINT_WIN_CLAUSES). That it is a window is       *)
(*   BEAL_CAL_TAPER_TINT_WIN.                                                *)
(* - beal_cal_taper_tint does not need v, kappa (a window reading does       *)
(*   not); its arguments are those of the state, then the model, then H.     *)
(* - Readings are on the constant family \z. beal_packet_env                 *)
(*   (beal_cal_state_ix s A) (beal_cal_state_p st); the reading of a test t  *)
(*   is beal_wp_test_read k v kappa Z (env) t; a bound by a constant c is    *)
(*   beal_pc_read_ub (beal_sm_series Z) (\z. env) R S (\z. c); the order of  *)
(*   readings is beal_pc_read_le.                                            *)
(* - BEAL_CAL_TAPER_LOW_LE and BEAL_CAL_TAPER_TINT_UB have the hypothesis    *)
(*   beal_sm_window_laws k v kappa Z (Beal/beal_profile_rules.ml); that the  *)
(*   field is a Galois extension of the rationals is galois_extension        *)
(*   (subfield_generated k {},k) I; its degree is                            *)
(*   &(extension_degree (subfield_generated k {},k) I).                      *)
(* - BEAL_CAL_TAPER_REALIZES_PROFILE_SIGNAL: z has no typing hypothesis (the *)
(*   hypothesis beal_pc_world_sees W (beal_cal_taper_tint ..) z is about a   *)
(*   finite sup of readings: normalized). It needs j IN A, n < q and ta in   *)
(*   the Galois group.                                                       *)
(* - BEAL_CAL_TAPER_SIGNAL has the hypothesis n < q only; _OUT_SIGNAL and    *)
(*   _TINT_WIN_CLAUSES have none.                                            *)
(* - BEAL_CAL_TAPER_TINT_UB is proved from BEAL_CAL_TAPER_LOW_LE:            *)
(*   BEAL_CAL_TAPER_COLLECT_P over A and over {n | n < q},                   *)
(*   BEAL_CAL_TAPER_COLLECT_CONST over the Galois group (its cardinal is the *)
(*   degree: GALOIS_EXTENSION_EQ_CARD) and over (:bool), then                *)
(*   BEAL_WP_WIN_READ_UB_TOP and BEAL_CAL_TAPER_LOW_LE through               *)
(*   BEAL_PC_READ_UB_MONO.                                                   *)
(* Inputs: Beal/beal_calibration_taper_ramp.ml (beal_cal_taper_ramp,         *)
(* _charge), Beal/beal_calibration_primed.ml (the state and its tests;       *)
(* through it Beal/beal_calibration_state.ml: beal_cal_state_band,           *)
(* _new_marks, and BEAL_CAL_STATE_NEW_MARKS_EQ_SUM of                        *)
(* Beal/beal_calibration_state_identities.ml),                               *)
(* Beal/beal_window_price_read.ml (beal_wp_win_read, beal_wp_test_read),     *)
(* Beal/beal_profile_rules.ml (beal_sm_window_laws;                          *)
(* BEAL_SM_REALIZES_PROFILE_SUM, _SMUL, _CONGR of                            *)
(* Beal/beal_scaled_model_profile_closure.ml come through                    *)
(* Beal/beal_packet_sees.ml), Beal/beal_packet_sees.ml                       *)
(* (BEAL_PACKET_SEES_MARKER; through it BEAL_WP_WIN_SEES_READ),              *)
(* Beal/beal_window_price_local.ml (BEAL_WP_WIN_READ_UB_TOP),                *)
(* Beal/beal_calibration_taper_collect.ml (BEAL_CAL_TAPER_COLLECT_P,         *)
(* BEAL_CAL_TAPER_COLLECT_CONST).                                            *)
(* Lemma of the proofs: BEAL_CAL_TAPER_INVERSE_SIGNAL. One OCaml tactic      *)
(* (beal_cal_taper_fsup_read_tac).                                           *)
(* Tactics of the reading calculus used in the proofs: BEAL_PC_NORMAL_TAC    *)
(* (Beal/beal_probe_calculus_reading_laws.ml).                               *)
(* Arithmetic priority: real. Natural-number binders (q, n) annotated.       *)
(* ========================================================================= *)

type_invention_error := false;;
needs "Beal/pbeal_prelude.ml";;
needs "Beal/beal_prelude.ml";;
needs "Beal/beal_calibration_taper_ramp.ml";;
needs "Beal/beal_calibration_primed.ml";;
needs "Beal/beal_window_price_read.ml";;
needs "Beal/beal_profile_rules.ml";;
needs "Beal/beal_packet_sees.ml";;
needs "Beal/beal_window_price_local.ml";;
needs "Beal/beal_calibration_taper_collect.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* The four definitions.                                                     *)
(* ------------------------------------------------------------------------- *)

(* The packet position carrying slot ta at index x *)
let beal_cal_taper_packet = new_definition
 `beal_cal_taper_packet (s:beal_input) (x:idx) (ta:complex->complex) =
    ixpair x (ixinl (ixinl (beal_spectral_input_slot_ix s ta)))`;;

(* The signal after transformation at the gate input ((j,n) is the row       *)
(* index)                                                                    *)
let beal_cal_taper_signal = new_definition
 `beal_cal_taper_signal (k:complex ring) (s:beal_input) (q:num)
                        (A:idx->bool) (st:beal_cal_state) (j:idx) (n:num)
                        (ta:complex->complex) (b:bool) (z:idx) =
    rmatrix_apply (ring_of_integers k) {i:num | i < q} {i:num | i < q}
      (beal_packet_stage_m (beal_packet_stage (beal_cal_state_p st)))
      (beal_packet_leaf_sig
         (beal_packet_leaf (beal_cal_state_p st)
                           (beal_cal_taper_packet s j ta))
         (beal_packet_letter (beal_cal_state_ix s A) z
                             (beal_cal_taper_packet s j ta) b))
      n`;;

(* The marker window of the transformed signal *)
let beal_cal_taper_tint_win = new_definition
 `beal_cal_taper_tint_win (k:complex ring) (s:beal_input) (q:num)
                          (A:idx->bool) (st:beal_cal_state) (j:idx) (n:num)
                          (ta:complex->complex) (b:bool) =
    beal_wp_win_marker k
      (beal_packet_env (beal_cal_state_ix s A) (beal_cal_state_p st))
      (beal_angle_side (beal_packet_angle (beal_cal_state_p st)) b)
      (\z. inverse ta (beal_cal_taper_signal k s q A st j n ta b z))`;;

(* The reading tint: read all transformed leaves through the ramp *)
let beal_cal_taper_tint = new_definition
 `beal_cal_taper_tint (k:complex ring) (s:beal_input) (q:num)
                      (A:idx->bool) (st:beal_cal_state)
                      (Z:beal_sm_cx)
                      (H:real) =
    beal_pc_read_fsup (beal_sm_series Z)
      (\z. beal_packet_env (beal_cal_state_ix s A) (beal_cal_state_p st))
      A
      (\j. beal_pc_read_fsup (beal_sm_series Z)
             (\z. beal_packet_env (beal_cal_state_ix s A)
                                  (beal_cal_state_p st))
             {n:num | n < q}
             (\n. beal_pc_read_fsup (beal_sm_series Z)
                    (\z. beal_packet_env (beal_cal_state_ix s A)
                                         (beal_cal_state_p st))
                    (group_carrier
                       (galois_group (subfield_generated k {},k) I))
                    (\ta. beal_pc_read_fsup (beal_sm_series Z)
                            (\z. beal_packet_env (beal_cal_state_ix s A)
                                                 (beal_cal_state_p st))
                            (:bool)
                            (\b. beal_wp_win_read Z
                                   (beal_packet_env (beal_cal_state_ix s A)
                                                    (beal_cal_state_p st))
                                   (beal_cal_taper_tint_win k s q A st j n
                                                            ta b)
                                   (beal_angle_leaf
                                      (beal_packet_angle (beal_cal_state_p st))
                                      (beal_cal_state_band s st))
                                   (beal_cal_taper_ramp q H n) (&0)))))`;;

(* ------------------------------------------------------------------------- *)
(* The typing of the four definitions and the unfolding of the output.       *)
(* ------------------------------------------------------------------------- *)

(* The packet position lies in the index set beal_cal_state_ix s A *)
let BEAL_CAL_TAPER_PACKET = prove
 (`!k emb s A x ta.
        beal_spectral_input k emb s /\ x IN A /\
        ta IN group_carrier (galois_group (subfield_generated k {},k) I)
        ==> beal_cal_taper_packet s x ta IN beal_cal_state_ix s A`,
  ASM_SMT_TAC[beal_cal_taper_packet; BEAL_CAL_IN_STATE_IX; beal_cal_letter; beal_cal_coord;
    TR_BASIC_IXINL_IN_IXSUM; BEAL_CAL_X_COORD_ROWS; BEAL_SPECTRAL_INPUT_SLOT_IX]);;

(* The signal is an integer of k (for n < q) *)
let BEAL_CAL_TAPER_SIGNAL = prove
 (`!k s (q:num) A st j (n:num) ta b z.
        n < q
        ==> beal_cal_taper_signal k s q A st j n ta b z IN
            ring_carrier (ring_of_integers k)`,
  ASM_SMT_TAC[beal_cal_taper_signal; RMATRIX_APPLY_COMPONENT; RING_SUM]);;

(* The output of the packet at the position of a slot is the stage product   *)
(* of the two transformed signals (by unfolding beal_packet_out and          *)
(* beal_packet_stage_gate)                                                   *)
let BEAL_CAL_TAPER_OUT_SIGNAL = prove
 (`!k s (q:num) A st x (n:num) ta z.
        beal_packet_out k q (beal_cal_state_ix s A) (beal_cal_state_p st)
          (beal_cal_taper_packet s x ta) n z =
        beal_packet_stage_mul k q (beal_packet_stage (beal_cal_state_p st))
          (\i. beal_cal_taper_signal k s q A st x i ta F z)
          (\i. beal_cal_taper_signal k s q A st x i ta T z) n`,
  REWRITE_TAC[beal_packet_out; beal_packet_stage_gate;
              beal_cal_taper_signal; ETA_AX]);;

(* The components of the window beal_cal_taper_tint_win *)
let BEAL_CAL_TAPER_TINT_WIN_CLAUSES = prove
 (`!k s (q:num) A st j (n:num) ta b.
        beal_wp_win_cut (beal_cal_taper_tint_win k s q A st j n ta b) =
        beal_cut_full
          (beal_angle_side (beal_packet_angle (beal_cal_state_p st)) b) /\
        beal_wp_win_x (beal_cal_taper_tint_win k s q A st j n ta b) =
        RESTRICTION
          (beal_cone_env_carrier
             (beal_packet_env (beal_cal_state_ix s A) (beal_cal_state_p st)))
          (\z. inverse ta (beal_cal_taper_signal k s q A st j n ta b z)) /\
        beal_wp_win_d (beal_cal_taper_tint_win k s q A st j n ta b) =
        ring_1 k /\
        beal_wp_win_tau (beal_cal_taper_tint_win k s q A st j n ta b) = &0`,
  REWRITE_TAC[beal_cal_taper_tint_win; BEAL_WP_WIN_MARKER_CLAUSES]);;

(* beal_cal_taper_tint_win is a window on the packet environment *)
let BEAL_CAL_TAPER_TINT_WIN = prove
 (`!k emb s (q:num) A st j (n:num) ta b.
        beal_spectral_field k /\ beal_spectral_input k emb s /\
        FINITE A /\ beal_cal_state k s q A st /\
        j IN A /\ n < q /\
        ta IN group_carrier (galois_group (subfield_generated k {},k) I)
        ==> beal_wp_win k
              (beal_packet_env (beal_cal_state_ix s A) (beal_cal_state_p st))
              (beal_cal_taper_tint_win k s q A st j n ta b)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[beal_cal_taper_tint_win] THEN
  MATCH_MP_TAC BEAL_WP_WIN_MARKER THEN
  ASM_SIMP_TAC[BEAL_SPECTRAL_FIELD_NUMBER_FIELD] THEN CONJ_TAC THENL
   [X_GEN_TAC `z:idx` THEN DISCH_TAC THEN
    MP_TAC(ISPECL
     [`k:complex ring`; `(ta:complex->complex,(ARB:beal_band))`;
      `beal_cal_taper_signal k s q A st j n ta b z`]
     BEAL_PACKET_SLOT_INVERSE) THEN
    ASM_SIMP_TAC[beal_packet_slot; BEAL_PACKET_SLOT_CLAUSES;
                 BEAL_CAL_TAPER_SIGNAL];
    MP_TAC(ISPECL
     [`beal_packet_env (beal_cal_state_ix s A) (beal_cal_state_p st)`;
      `beal_angle_side (beal_packet_angle (beal_cal_state_p st)) b`;
      `\x. beal_packet_letter (beal_cal_state_ix s A) x
             (beal_cal_taper_packet s j ta) b`;
      `\l. inverse (ta:complex->complex)
             (rmatrix_apply (ring_of_integers k) {i:num | i < q}
                {i:num | i < q}
                (beal_packet_stage_m
                   (beal_packet_stage (beal_cal_state_p st)))
                (beal_packet_leaf_sig
                   (beal_packet_leaf (beal_cal_state_p st)
                                     (beal_cal_taper_packet s j ta)) l)
                n)`]
     BEAL_CONE_ENV_TYPED_POST) THEN
    REWRITE_TAC[beal_cal_taper_signal] THEN DISCH_THEN MATCH_MP_TAC THEN
    ASM_SIMP_TAC[BEAL_PACKET_TYPED_PROJ; BEAL_CAL_STATE_IX_FINITE; BEAL_CAL_TAPER_PACKET]]);;

(* beal_cal_taper_tint is a reading on the packet environment *)
let BEAL_CAL_TAPER_TINT = prove
 (`!k emb v kappa
    (Z:beal_sm_cx)
    s (q:num) A st H.
        beal_sm_scaled_model k v kappa Z /\
        beal_spectral_field k /\ beal_spectral_input k emb s /\
        FINITE A /\ beal_cal_state k s q A st
        ==> beal_pc_read (beal_sm_series Z)
              (\z. beal_packet_env (beal_cal_state_ix s A)
                                   (beal_cal_state_p st))
              (beal_cal_taper_tint k s q A st Z H)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_SM_SERIES) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_SM_NUMBER_FIELD) THEN
  REWRITE_TAC[beal_cal_taper_tint] THEN
  MATCH_MP_TAC BEAL_PC_READ_FSUP THEN ASM_SIMP_TAC[beal_pc_envs; BEAL_CAL_STATE_ENV_FINITE] THEN
  X_GEN_TAC `j:idx` THEN DISCH_TAC THEN
  MATCH_MP_TAC BEAL_PC_READ_FSUP THEN
  ASM_SIMP_TAC[FINITE_NUMSEG_LT; IN_ELIM_THM; beal_pc_envs; BEAL_CAL_STATE_ENV_FINITE] THEN
  ASM_SMT_TAC[BEAL_PC_READ_FSUP; FINITE_GALOIS_GROUP; number_field; FINITE_BOOL; BEAL_WP_WIN_READ;
    BEAL_CAL_TAPER_TINT_WIN; beal_pc_envs; BEAL_CAL_STATE_ENV_FINITE]);;

(* ------------------------------------------------------------------------- *)
(* What a world sees in the reading, and the charge of the reading.          *)
(* ------------------------------------------------------------------------- *)

(* What a world has that sees the reading beal_cal_taper_tint                *)
let BEAL_CAL_TAPER_TINT_SEES = prove
 (`!k emb v kappa
    (Z:beal_sm_cx)
    W s (q:num) A st H z.
        beal_sm_scaled_model k v kappa Z /\
        beal_spectral_field k /\ beal_spectral_input k emb s /\
        FINITE A /\ beal_cal_state k s q A st /\
        beal_pc_world_sees W (beal_cal_taper_tint k s q A st Z H) z
        ==> beal_pc_world (beal_sm_series Z) W /\
            beal_pc_val (\i. beal_packet_assign (beal_cal_state_ix s A)
                                                (beal_cal_state_p st)) z /\
            beal_pc_val
              (\i. beal_cone_env_carrier
                     (beal_packet_env (beal_cal_state_ix s A)
                                      (beal_cal_state_p st))) z /\
            beal_pc_world_assigns (beal_sm_series Z) W
              (\z. beal_packet_env (beal_cal_state_ix s A)
                                   (beal_cal_state_p st)) z`,
  ASM_SMT_TAC[BEAL_CAL_TAPER_TINT; BEAL_PC_READ_NORMAL; beal_pc_world_sees;
    beal_pc_val; BEAL_PACKET_ENV_CARRIER; BEAL_CAL_STATE_IX_FINITE]);;

let BEAL_CAL_TAPER_REALIZES_PROFILE_SIGNAL = prove
 (`!k emb v kappa
    (Z:beal_sm_cx)
    W s (q:num) A st z H j (n:num) ta b.
        beal_sm_scaled_model k v kappa Z /\
        beal_spectral_field k /\ beal_spectral_input k emb s /\
        FINITE A /\ beal_cal_state k s q A st /\
        beal_pc_world_sees W (beal_cal_taper_tint k s q A st Z H) z /\
        j IN A /\ n < q /\
        ta IN group_carrier (galois_group (subfield_generated k {},k) I)
        ==> beal_sm_realizes_profile k Z W
              (beal_cut_full
                 (beal_angle_side (beal_packet_angle (beal_cal_state_p st)) b))
              (beal_band_up
                 (beal_angle_leaf (beal_packet_angle (beal_cal_state_p st))
                                  (beal_cal_state_band s st))
                 (&0) (beal_cal_taper_ramp q H n))
              (\i w. inverse ta
                       (beal_cal_taper_signal k s q A st j n ta b (z i w)))`,
  REPEAT GEN_TAC THEN INTRO_TAC "sm fld inp fin st sees j n ta" THEN
  MP_TAC(SPEC_ALL BEAL_CAL_TAPER_TINT_SEES) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  REMOVE_THEN "sees" MP_TAC THEN
  REWRITE_TAC[beal_cal_taper_tint; beal_pc_world_sees; beal_pc_read_fsup] THEN
  DISCH_THEN(MP_TAC o SPEC `j:idx` o CONJUNCT2) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SPEC `n:num` o CONJUNCT2) THEN
  ASM_REWRITE_TAC[IN_ELIM_THM] THEN
  DISCH_THEN(MP_TAC o SPEC `ta:complex->complex` o CONJUNCT2) THEN
  ASM_REWRITE_TAC[IN_UNIV] THEN
  DISCH_THEN(MP_TAC o SPEC `b:bool` o CONJUNCT2) THEN
  REWRITE_TAC[GSYM beal_pc_world_sees] THEN
  ASM_SIMP_TAC[BEAL_WP_WIN_SEES_READ; BEAL_CAL_STATE_ENV_FINITE; BEAL_CAL_TAPER_TINT_WIN] THEN
  REWRITE_TAC[BEAL_CAL_TAPER_TINT_WIN_CLAUSES; BEAL_BAND_LID_ZERO] THEN
  MATCH_MP_TAC EQ_IMP THEN AP_TERM_TAC THEN
  ASM_SMT_TAC[beal_pc_val; RESTRICTION]);;

(* The transformed signal is the combination of the transformed leaf         *)
(* signals with the transformed coefficients of the stage matrix             *)
let BEAL_CAL_TAPER_INVERSE_SIGNAL = prove
 (`!k emb s (q:num) A st j (n:num) ta b z.
        beal_spectral_field k /\ beal_spectral_input k emb s /\
        FINITE A /\ beal_cal_state k s q A st /\
        j IN A /\ n < q /\
        ta IN group_carrier (galois_group (subfield_generated k {},k) I) /\
        z IN beal_packet_assign (beal_cal_state_ix s A) (beal_cal_state_p st)
        ==> inverse ta (beal_cal_taper_signal k s q A st j n ta b z) =
            ring_sum k {i:num | i < q}
              (\i. ring_mul k
                     (inverse ta
                        (beal_packet_stage_m
                           (beal_packet_stage (beal_cal_state_p st)) n i))
                     (inverse ta
                        (beal_packet_sig (beal_cal_state_ix s A)
                           (beal_cal_state_p st)
                           (beal_cal_taper_packet s j ta) b i z)))`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_SPECTRAL_FIELD_NUMBER_FIELD) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_CAL_STATE_PACKET) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_PACKET_STAGE) THEN
  SUBGOAL_THEN
   `ring_homomorphism (ring_of_integers k,ring_of_integers k) (inverse (ta:complex->complex))`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[RING_ISOMORPHISM_IMP_HOMOMORPHISM; GALOIS_GROUP_RING_OF_INTEGERS_AUTOMORPHISM;
     GALOIS_GROUP_INVERSE];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!i:num. i < q
      ==> beal_packet_stage_m (beal_packet_stage (beal_cal_state_p st)) n i IN
          ring_carrier (ring_of_integers k) /\
          beal_packet_sig (beal_cal_state_ix s A) (beal_cal_state_p st)
            (beal_cal_taper_packet s j ta) b i z IN ring_carrier (ring_of_integers k)`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[BEAL_PACKET_STAGE_M_INTEGER; BEAL_PACKET_SIG; BEAL_CAL_STATE_IX_FINITE;
      BEAL_CAL_TAPER_PACKET];
    ALL_TAC] THEN
  ASM_SIMP_TAC[beal_cal_taper_signal; RMATRIX_APPLY_COMPONENT; IN_ELIM_THM] THEN
  REWRITE_TAC[GSYM beal_packet_sig] THEN
  FIRST_ASSUM(MP_TAC o ISPECL
   [`\i:num. ring_mul (ring_of_integers k)
        (beal_packet_stage_m (beal_packet_stage (beal_cal_state_p st)) n i)
        (beal_packet_sig (beal_cal_state_ix s A) (beal_cal_state_p st)
            (beal_cal_taper_packet s j ta) b i z)`;
    `{i:num | i < q}`] o MATCH_MP RING_HOMOMORPHISM_SUM) THEN
  REWRITE_TAC[FINITE_NUMSEG_LT; IN_ELIM_THM] THEN ANTS_TAC THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC RING_MUL THEN ASM_SIMP_TAC[];
    DISCH_THEN SUBST1_TAC] THEN
  REWRITE_TAC[o_DEF] THEN
  MP_TAC(ISPECL [`k:complex ring`; `{i:num | i < q}`;
    `\i:num. ring_mul k
        (inverse (ta:complex->complex) (beal_packet_stage_m (beal_packet_stage (beal_cal_state_p st)) n i))
        (inverse ta (beal_packet_sig (beal_cal_state_ix s A) (beal_cal_state_p st)
            (beal_cal_taper_packet s j ta) b i z))`] RING_SUM_RING_OF_INTEGERS) THEN
  REWRITE_TAC[IN_ELIM_THM] THEN ANTS_TAC THENL
   [X_GEN_TAC `i:num` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`ring_of_integers (k:complex ring)`;
      `inverse (ta:complex->complex) (beal_packet_stage_m (beal_packet_stage (beal_cal_state_p st)) n i)`;
      `inverse (ta:complex->complex) (beal_packet_sig (beal_cal_state_ix s A) (beal_cal_state_p st)
            (beal_cal_taper_packet s j ta) b i z)`] RING_MUL) THEN
    REWRITE_TAC[RING_OF_INTEGERS] THEN DISCH_THEN MATCH_MP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `i:num`) THEN ASM_SIMP_TAC[] THEN
    FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [ring_homomorphism]) THEN
    REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN SMT_TAC[];
    DISCH_THEN(SUBST1_TAC o SYM)] THEN
  ASM_SMT_TAC[RING_SUM_EQ; RING_OF_INTEGERS; RING_HOMOMORPHISM_MUL]);;

(* The transformed readings at the original height cost nothing extra        *)
let BEAL_CAL_TAPER_LOW_LE = prove
 (`!k emb v kappa
    (Z:beal_sm_cx)
    s (q:num) A st j (n:num) ta b.
        beal_sm_scaled_model k v kappa Z /\
        beal_sm_window_laws k v kappa Z /\
        beal_spectral_field k /\ beal_spectral_input k emb s /\
        FINITE A /\ beal_cal_state k s q A st /\
        j IN A /\ n < q /\
        ta IN group_carrier (galois_group (subfield_generated k {},k) I)
        ==> beal_pc_read_le
              (beal_wp_win_read Z
                 (beal_packet_env (beal_cal_state_ix s A)
                                  (beal_cal_state_p st))
                 (beal_cal_taper_tint_win k s q A st j n ta b)
                 (beal_angle_leaf (beal_packet_angle (beal_cal_state_p st))
                                  (beal_cal_state_band s st))
                 (beal_cal_state_top st) (&0))
              (beal_wp_test_read k v kappa Z
                 (beal_packet_env (beal_cal_state_ix s A)
                                  (beal_cal_state_p st))
                 (beal_cal_state_new_marks k s q A st))`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_SM_SERIES) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_SM_NUMBER_FIELD) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_CAL_STATE_PACKET) THEN
  MP_TAC(SPEC_ALL BEAL_CAL_STATE_ENV_FINITE) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(SPEC_ALL BEAL_CAL_TAPER_TINT_WIN) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`k:complex ring`; `emb:(complex->bool)->complex->real`; `s:beal_input`;
                 `A:idx->bool`; `j:idx`; `ta:complex->complex`] BEAL_CAL_TAPER_PACKET) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  REWRITE_TAC[BEAL_PC_READ_LE_IFF] THEN
  MAP_EVERY X_GEN_TAC [`W:beal_sm_world`; `z:beal_sm_value`] THEN
  DISCH_THEN(LABEL_TAC "sees") THEN
  BEAL_PC_NORMAL_TAC[BEAL_WP_TEST_READ; BEAL_CAL_STATE_NEW_MARKS] THEN
  ASM_SIMP_TAC[BEAL_WP_WIN_SEES_READ; BEAL_CAL_TAPER_TINT_WIN_CLAUSES; BEAL_BAND_LID_ZERO] THEN
  FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [beal_pc_val]) THEN
  ASM_SIMP_TAC[BEAL_PACKET_ENV_CARRIER; BEAL_CAL_STATE_IX_FINITE] THEN
  DISCH_TAC THEN
  ASM_SIMP_TAC[RESTRICTION; BEAL_CAL_TAPER_INVERSE_SIGNAL] THEN
  MATCH_MP_TAC BEAL_SM_REALIZES_PROFILE_SUM THEN
  MAP_EVERY EXISTS_TAC [`v:complex->bool`; `kappa:real`] THEN
  ASM_REWRITE_TAC[FINITE_NUMSEG_LT; IN_ELIM_THM] THEN
  X_GEN_TAC `i:num` THEN DISCH_TAC THEN
  MATCH_MP_TAC BEAL_SM_REALIZES_PROFILE_SMUL THEN
  MAP_EVERY EXISTS_TAC [`v:complex->bool`; `kappa:real`] THEN
  ASM_SIMP_TAC[BEAL_BAND_WINDOW_UP; BEAL_PROF_WINDOW_TO_RADIAL] THEN
  ONCE_REWRITE_TAC[CONJ_SYM] THEN CONJ_TAC THENL
   [ASM_SMT_TAC[BEAL_PACKET_SLOT_INVERSE; beal_packet_slot; BEAL_PACKET_SLOT_CLAUSES;
      BEAL_PACKET_STAGE_M_INTEGER; BEAL_PACKET_STAGE];
    ALL_TAC] THEN
  REMOVE_THEN "sees" MP_TAC THEN
  ASM_SIMP_TAC[BEAL_CAL_STATE_NEW_MARKS_EQ_SUM; BEAL_WP_TEST_READ_SUM; BEAL_WP_TEST_SUM;
    BEAL_PC_WORLD_SEES_FINSET_SUP] THEN
  DISCH_THEN(MP_TAC o SPEC `j:idx`) THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `FINITE(group_carrier
            (galois_group (subfield_generated (k:complex ring) {},k) I))`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[FINITE_GALOIS_GROUP; number_field];
    ALL_TAC] THEN
  ASM_SIMP_TAC[BEAL_WP_TEST_READ_SUM; BEAL_PACKET_MARKER; BEAL_PC_WORLD_SEES_FINSET_SUP] THEN
  DISCH_THEN(MP_TAC o SPEC `ta:complex->complex`) THEN ASM_SIMP_TAC[GSYM beal_cal_taper_packet;
    BEAL_PACKET_SEES_MARKER; BEAL_CAL_STATE_IX_FINITE; beal_packet_slot; BEAL_PACKET_SLOT_CLAUSES;
    beal_pc_val] THEN
  DISCH_THEN(MP_TAC o SPECL [`b:bool`; `i:num`] o last o CONJUNCTS) THEN
  ASM_REWRITE_TAC[]);;

(* The typing of a nested finite sup of window readings (used for the side   *)
(* goals of BEAL_CAL_TAPER_COLLECT_P in the proof of BEAL_CAL_TAPER_TINT_UB) *)
let beal_cal_taper_fsup_read_tac =
  REPEAT(MATCH_MP_TAC BEAL_PC_READ_FSUP THEN
         ASM_REWRITE_TAC[FINITE_NUMSEG_LT; FINITE_BOOL; IN_ELIM_THM;
                         IN_UNIV] THEN
         GEN_TAC THEN TRY DISCH_TAC THEN REWRITE_TAC[]) THEN
  ASM_SIMP_TAC[];;

(* The leaf charge to upgrade from today's markers *)
let BEAL_CAL_TAPER_TINT_UB = prove
 (`!k emb v kappa
    (Z:beal_sm_cx)
    s (q:num) A st H.
        beal_sm_scaled_model k v kappa Z /\
        beal_sm_window_laws k v kappa Z /\
        beal_spectral_field k /\ beal_spectral_input k emb s /\
        galois_extension (subfield_generated k {},k) I /\
        FINITE A /\ beal_cal_state k s q A st
        ==> beal_pc_read_ub (beal_sm_series Z)
              (\z. beal_packet_env (beal_cal_state_ix s A)
                                   (beal_cal_state_p st))
              (beal_cal_taper_tint k s q A st Z H)
              (beal_wp_test_read k v kappa Z
                 (beal_packet_env (beal_cal_state_ix s A)
                                  (beal_cal_state_p st))
                 (beal_cal_state_new_marks k s q A st))
              (\z. sum A
                     (\j. sum {n:num | n < q}
                            (\n. beal_angle_omega
                                   (beal_packet_angle (beal_cal_state_p st)) *
                                 beal_cal_taper_charge q
                                   (beal_packet_angle (beal_cal_state_p st))
                                   (beal_cal_state_band s st)
                                   (&(extension_degree
                                        (subfield_generated k {},k) I))
                                   H (beal_cal_state_top st) n)))`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_SM_SERIES) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_SM_NUMBER_FIELD) THEN
  MP_TAC(SPEC_ALL BEAL_CAL_STATE_ENV_FINITE) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `FINITE (group_carrier (galois_group (subfield_generated k {},k)
                             (I:complex->complex))) /\
    CARD (group_carrier (galois_group (subfield_generated k {},k)
                           (I:complex->complex))) =
    extension_degree (subfield_generated k {},k) (I:complex->complex)`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[FINITE_GALOIS_GROUP; number_field; GALOIS_EXTENSION_EQ_CARD];
    ALL_TAC] THEN
  ABBREV_TAC
   `E = beal_packet_env (beal_cal_state_ix s A) (beal_cal_state_p st)` THEN
  ABBREV_TAC `a = beal_packet_angle (beal_cal_state_p st)` THEN
  ABBREV_TAC `D = beal_angle_leaf a (beal_cal_state_band s st)` THEN
  ABBREV_TAC `M = beal_cal_state_top st` THEN
  SUBGOAL_THEN
   `beal_pc_envs (\z:I#(B)beal_lm_iota. (E:beal_env))`
  ASSUME_TAC THENL [ASM_REWRITE_TAC[beal_pc_envs]; ALL_TAC] THEN
  SUBGOAL_THEN
   `beal_pc_read (beal_sm_series
      (Z:beal_sm_cx)) (\z. E)
      (beal_wp_test_read k v kappa Z E (beal_cal_state_new_marks k s q A st))`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[BEAL_WP_TEST_READ; BEAL_CAL_STATE_NEW_MARKS];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!j (n:num) ta b h.
        j IN A /\ n < q /\
        ta IN group_carrier (galois_group (subfield_generated k {},k) I)
        ==> beal_wp_win k E (beal_cal_taper_tint_win k s q A st j n ta b) /\
            beal_pc_read (beal_sm_series
              (Z:beal_sm_cx))
              (\z. E)
              (beal_wp_win_read Z E
                 (beal_cal_taper_tint_win k s q A st j n ta b) D h (&0))`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[BEAL_CAL_TAPER_TINT_WIN; BEAL_WP_WIN_READ];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[beal_cal_taper_tint] THEN
  MATCH_MP_TAC BEAL_CAL_TAPER_COLLECT_P THEN ASM_REWRITE_TAC[] THEN
  CONJ_TAC THENL
   [X_GEN_TAC `j:idx` THEN DISCH_TAC THEN beal_cal_taper_fsup_read_tac; ALL_TAC] THEN
  X_GEN_TAC `j:idx` THEN DISCH_TAC THEN
  MATCH_MP_TAC BEAL_CAL_TAPER_COLLECT_P THEN
  ASM_REWRITE_TAC[FINITE_NUMSEG_LT; IN_ELIM_THM] THEN
  CONJ_TAC THENL
   [X_GEN_TAC `n:num` THEN DISCH_TAC THEN beal_cal_taper_fsup_read_tac; ALL_TAC] THEN
  X_GEN_TAC `n:num` THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `beal_angle_omega a *
    beal_cal_taper_charge q a (beal_cal_state_band s st)
      (&(extension_degree (subfield_generated k {},k) (I:complex->complex)))
      H M n =
    &(CARD (group_carrier (galois_group (subfield_generated k {},k)
                             (I:complex->complex)))) *
    (&(CARD (:bool)) *
     (beal_angle_omega a * beal_band_len D *
      max (beal_cal_taper_ramp q H n - M) (&0)))`
  SUBST1_TAC THENL
   [ASM_REWRITE_TAC[beal_cal_taper_charge; CARD_BOOL] THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  MATCH_MP_TAC BEAL_CAL_TAPER_COLLECT_CONST THEN ASM_REWRITE_TAC[] THEN
  CONJ_TAC THENL
   [X_GEN_TAC `ta:complex->complex` THEN DISCH_TAC THEN
    beal_cal_taper_fsup_read_tac;
    ALL_TAC] THEN
  X_GEN_TAC `ta:complex->complex` THEN DISCH_TAC THEN
  MATCH_MP_TAC BEAL_CAL_TAPER_COLLECT_CONST THEN
  ASM_REWRITE_TAC[FINITE_BOOL; IN_UNIV] THEN
  CONJ_TAC THENL [GEN_TAC THEN ASM_SIMP_TAC[]; ALL_TAC] THEN
  X_GEN_TAC `b:bool` THEN
  MATCH_MP_TAC BEAL_PC_READ_UB_MONO THEN
  MAP_EVERY EXISTS_TAC
   [`beal_wp_win_read
       (Z:beal_sm_cx) E
       (beal_cal_taper_tint_win k s q A st j n ta b) D
       (beal_cal_taper_ramp q H n) (&0)`;
    `beal_wp_win_read
       (Z:beal_sm_cx) E
       (beal_cal_taper_tint_win k s q A st j n ta b) D M (&0)`] THEN
  ASM_SIMP_TAC[BEAL_PC_READ_LE_REFL] THEN CONJ_TAC THENL
   [MP_TAC(ISPECL
     [`k:complex ring`; `v:complex->bool`; `kappa:real`; `Z:beal_sm_cx`;
      `E:beal_env`; `beal_cal_taper_tint_win k s q A st j n ta b`;
      `D:beal_band`; `beal_cal_taper_ramp q H n`; `&0`; `M:real`; `&0`;
      `max (beal_cal_taper_ramp q H n - M) (&0)`]
     BEAL_WP_WIN_READ_UB_TOP) THEN
    ASM_SIMP_TAC[BEAL_CAL_TAPER_TINT_WIN_CLAUSES; BEAL_CUT_FULL_J;
                 BEAL_ANGLE_MASS_SIDE] THEN
    ASM_SMT_TAC[];
    MP_TAC(SPEC_ALL BEAL_CAL_TAPER_LOW_LE) THEN
    ASM_REWRITE_TAC[]]);;

type_invention_error := false;;
