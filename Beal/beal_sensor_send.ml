(* ========================================================================= *)
(* The identification of the full transcript with the sensor rig: sending    *)
(* the full profile of a sensor in its pieces is reading the mix through one *)
(* window on the whole sector; this reading realizes the power leg of the    *)
(* sensed polynomial at the common height; hence the cost of the full        *)
(* transcript is the raw cost of the rig.                                    *)
(*                                                                           *)
(* The definition and the theorems (prefix BEAL_WP_MUX_RUN_; arguments as in *)
(* Beal/beal_sensor_readings.ml).                                            *)
(*   _SEND_FULL          sending the full profile of a sensor is reading the *)
(*                       mix through one window                              *)
(*   beal_wp_mux_run_signal_body k A J D N P S tt Z R i z : beal_body        *)
(*                       the power leg of the sensed polynomial at the       *)
(*                       common height                                       *)
(*   _SIGNAL_BODY        it is a body of the laboratory on the carrier of    *)
(*                       the environment of the run                          *)
(*   _SIGNAL_BODY_DATA   the same body on the set of the assignments         *)
(*   _REALIZES_SEND      the reading through the window realizes it          *)
(*   _COST_FULL          the cost of the full transcript is the raw cost of  *)
(*                       the rig                                             *)
(*                                                                           *)
(* Encoding (Beal/beal_sensor_readings.ml, Beal/beal_sensor_base_reading.ml, *)
(* Beal/beal_sensor_lift.ml, Beal/beal_profile_hinge.ml).                    *)
(* - A run R is given by the ONE hypothesis                                  *)
(*   beal_wp_mux_run k v kappa A J D N P S tt Z R; the finiteness conditions *)
(*   are FINITE J, FINITE D, FINITE (beal_cone_env_carrier A) and its        *)
(*   nonemptiness, in BEAL_WP_MUX_RUN_SEND_FULL, _REALIZES_SEND and          *)
(*   _COST_FULL; a sensor i is i IN D.                                       *)
(* - An equation of readings is HOL equality (both sides are normalized      *)
(*   readings on the family beal_wp_mux_run_env A J D N P R). The window     *)
(*   with the profile f is beal_sm_win Z si Beal_shape_id (&0) f, a probe on *)
(*   the family \z. ring_additive_group (beal_sm_r Z z); the reading of a    *)
(*   probe is beal_pc_probe_read; the full profile of the sensor i is the    *)
(*   partial application beal_wp_mux_run_full k v kappa N P S tt i (a        *)
(*   function of the piece), and the window of BEAL_WP_MUX_RUN_SEND_FULL has *)
(*   its value at beal_wp_mux_core P i.                                      *)
(* - The signal body: the laboratory of the series at z is                   *)
(*   beal_lm_pm (beal_sm_lab Z (FST z)) (BEAL_SM_SERIES_LAB) and the carrier *)
(*   is written beal_cone_env_carrier (beal_wp_mux_run_env A J D N P R z),   *)
(*   the form of the public laws of beal_pc_read_realizes and of             *)
(*   BEAL_WP_MUX_RUN_REALIZES_BASE; it is the set                            *)
(*   beal_wp_mux_run_data A J D N P R z of the assignments for finite J, D   *)
(*   (BEAL_WP_MUX_RUN_ENV_CARRIER; BEAL_WP_MUX_RUN_SIGNAL_BODY_DATA gives    *)
(*   the body in that form, the one of BEAL_PP_RIG_COST_EQ_POWER). The power *)
(*   leg is beal_cone_leg_power, placed by beal_cone_leg_at_site at the      *)
(*   common height beal_cone_up (beal_wp_mux_height (beal_wp_mux_sched_h S)  *)
(*   tt).                                                                    *)
(* - That a reading realizes a family of bodies is beal_pc_read_realizes of  *)
(*   the series on the family of the run, with the family of bodies          *)
(*   \z. beal_wp_mux_run_signal_body .. i z written as the partial           *)
(*   application.                                                            *)
(* - The equation of BEAL_WP_MUX_RUN_COST_FULL is beal_asym_eq (beal_sm_uu   *)
(*   Z) with beal_asym_outer (beal_wp_mux_run_raw k A J D N P S tt Z R):     *)
(*   LITERALLY the hypothesis of BEAL_WP_MUX_RUN_BRACKET_OF_COST             *)
(*   (Beal/beal_sensor_account.ml).                                          *)
(* The laws.                                                                 *)
(* - The profile laws: the statements have the typing only; the window laws  *)
(*   of the scaled model of the run are MATCH_MP BEAL_PROFILES_LAWS of       *)
(*   Beal/beal_profile_existence.ml (in the proofs of                        *)
(*   BEAL_WP_MUX_RUN_SEND_FULL and _REALIZES_SEND).                          *)
(* - The Bose laws enter through BEAL_SM_REALIZES_HINGE                      *)
(*   (Beal/beal_profile_hinge.ml) only.                                      *)
(* Proofs. BEAL_WP_MUX_RUN_SEND_FULL: BEAL_PC_READ_EXT; unfold               *)
(* beal_wp_mux_run_send, BEAL_PC_WORLD_SEES_FINSET_SUP, _SEES_READ with      *)
(* BEAL_WP_MUX_RUN_MIX_TYPED on both sides; then BEAL_SENS_HAS_FULL_IFF at   *)
(* the parts of the cut of the window (BEAL_CUT_PARTITION_PARTS, nonempty by *)
(* BEAL_CUT_MEM_PARTS; the pieces are the codes of the parts:                *)
(* BEAL_WP_MUX_MEM_PIECE, BEAL_WP_MUX_PIECE_VAL_MK; the cut of a part is the *)
(* focus: beal_wp_mux_run_focus) and                                         *)
(* beal_wp_mux_run_full k v kappa N P S tt i a does not depend on a          *)
(* (BEAL_WP_MUX_SCHED_CURVE_CLAUSES: beal_sens_curve_full uses h and q       *)
(* only). BEAL_WP_MUX_RUN_REALIZES_SEND: BEAL_WP_MUX_RUN_SEND_FULL,          *)
(* BEAL_PC_PROBE_READ_CONGR with BEAL_WP_MUX_RUN_LIFT (the mix is eventually *)
(* the reduction of the lifted polynomial), BEAL_SM_REALIZES_HINGE at t =    *)
(* the height, s = the floor score (positive: BEAL_WP_MUX_FLOOR_SCORE_POS),  *)
(* u = the gauge (BEAL_WP_MUX_RUN_AV_GAUGE, BEAL_WP_MUX_RUN_GAUGE), x = the  *)
(* lifted polynomial (BEAL_WP_MUX_RUN_TYPED_LIFTED, _LIFT); the full profile *)
(* is the hinge max 0 (H - Q / r) (beal_sens_curve_full); then the bodies    *)
(* agree by BEAL_CONE_LEG_POWER_CONGR with BEAL_WP_MUX_RUN_SCALED.           *)
(* BEAL_WP_MUX_RUN_COST_FULL: BEAL_WP_MUX_RUN_REALIZES_BASE,                 *)
(* BEAL_PC_READ_REALIZES_FINSET_SUP over D,                                  *)
(* BEAL_BOSE_SHEARS_SUP_OF_REALIZES (Beal/beal_bose_shears.ml) at the two    *)
(* realizations, BEAL_PC_READ_REALIZES_COST; beal_asym_outer unfolded; at    *)
(* every index BEAL_PP_RIG_ABSORB_TAP and BEAL_PP_RIG_COST_EQ_POWER with     *)
(* BEAL_WP_MUX_RUN_SENSED_INTEGRAL (BEAL_WP_MUX_RIG,                         *)
(* BEAL_WP_MUX_RIG_CLAUSES, BEAL_WP_MUX_RUN_ENV_RIG, BEAL_SM_LAB_RING).      *)
(* Inputs: Beal/beal_sensor_lift.ml (beal_wp_mux_run_sensed,                 *)
(* beal_wp_mux_run_lifted, BEAL_WP_MUX_RUN_LIFT, _SCALED, _TYPED_LIFTED,     *)
(* _SENSED_INTEGRAL; through it BEAL_WP_MUX_RUN_REALIZES_BASE),              *)
(* Beal/beal_sensor_listening.ml (BEAL_SENS_HAS_FULL_IFF),                   *)
(* Beal/beal_profile_hinge.ml (BEAL_SM_REALIZES_HINGE),                      *)
(* Beal/beal_profile_existence.ml (the profile laws; no load cycle: its      *)
(* needs closure does not contain this file).                                *)
(* Arithmetic priority: real.                                                *)
(* ========================================================================= *)
(* Pruned for this repository: 17 of the 18 phrases of this file are kept.   *)

type_invention_error := false;;
needs "Beal/pbeal_prelude.ml";;
needs "Beal/beal_prelude.ml";;
needs "Beal/beal_sensor_lift.ml";;
needs "Beal/beal_sensor_listening.ml";;
needs "Beal/beal_profile_hinge.ml";;
needs "Beal/beal_profile_existence.ml";;      (* the profile laws *)
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* Sending the full profile is reading the mix through one window *)
let BEAL_WP_MUX_RUN_SEND_FULL = prove
 (`!(k:K ring) v kappa A J D (N:num) P S tt (Z:beal_sm) (R:beal_wp_mux_run)
    i.
        beal_wp_mux_run k v kappa A J D N P S tt Z R /\
        FINITE (beal_cone_env_carrier A) /\ ~(beal_cone_env_carrier A = {}) /\
        FINITE J /\ FINITE D /\ i IN D
        ==> beal_wp_mux_run_send A J D N P S tt Z R i
              (beal_wp_mux_run_full k v kappa N P S tt i) =
            beal_pc_probe_read (beal_sm_series Z)
              (beal_cut_i (beal_wp_win_cut (beal_wp_mux_win P i)))
              (\z. ring_additive_group (beal_sm_r Z z))
              (beal_wp_mux_run_env A J D N P R)
              (beal_sm_win Z
                 (beal_cut_i (beal_wp_win_cut (beal_wp_mux_win P i)))
                 Beal_shape_id (&0)
                 (beal_wp_mux_run_full k v kappa N P S tt i
                                       (beal_wp_mux_core P i)))
              (beal_wp_mux_run_mix J D N P S tt Z R i)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_WP_MUX_RUN_SM) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_WP_MUX_RUN_MUX) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_WP_MUX_RUN_OK) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_SM_SERIES) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_PROFILES_LAWS) THEN
  MATCH_MP_TAC BEAL_PC_READ_EXT THEN
  MAP_EVERY EXISTS_TAC
   [`beal_sm_series (Z:beal_sm)`;
    `beal_wp_mux_run_env A J D N P (R:beal_wp_mux_run):
     beal_sm_iota->beal_env`] THEN
  REPEAT CONJ_TAC THENL
   [ASM_SIMP_TAC[BEAL_WP_MUX_RUN_SEND];
    ASM_SMT_TAC[BEAL_PC_PROBE_READ; RING_ADDITIVE_GROUP; BEAL_WP_MUX_RUN_MIX;
      BEAL_SM_WIN_ID; BEAL_WP_MUX_RUN_ENV_ENVS];
    ALL_TAC] THEN
  REPEAT GEN_TAC THEN
  STRIP_TAC THEN
  ASM_SIMP_TAC[beal_wp_mux_run_send; BEAL_PC_WORLD_SEES_FINSET_SUP] THEN
  SUBGOAL_THEN
   `eventually
      (\z. beal_cone_env_typed
             (beal_wp_mux_run_env A J D N P (R:beal_wp_mux_run) z)
             (beal_cut_i (beal_wp_win_cut (beal_wp_mux_win P i)))
             (beal_wp_mux_run_mix J D N P S tt (Z:beal_sm) R i z))
      (beal_sm_uu Z)`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[BEAL_WP_MUX_RUN_MIX_TYPED];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`beal_sm_series (Z:beal_sm)`; `W:beal_sm_world`;
    `beal_wp_mux_run_env A J D N (P:beal_wp_mux) (R:beal_wp_mux_run)`;
    `beal_cut_i (beal_wp_win_cut (beal_wp_mux_win (P:beal_wp_mux) i))`;
    `\z:beal_sm_iota. ring_additive_group (beal_sm_r (Z:beal_sm) z)`;
    `beal_sm_win (Z:beal_sm)
       (beal_cut_i (beal_wp_win_cut (beal_wp_mux_win (P:beal_wp_mux) i)))
       Beal_shape_id (&0)
       (beal_wp_mux_run_full (k:K ring) v kappa N P S tt i
                             (beal_wp_mux_core P i))`;
    `beal_wp_mux_run_mix J D N (P:beal_wp_mux) S tt (Z:beal_sm)
                         (R:beal_wp_mux_run) i`; `x:beal_sm_value`]
   BEAL_PC_WORLD_SEES_READ) THEN
  ASM_SIMP_TAC[RING_ADDITIVE_GROUP; BEAL_WP_MUX_RUN_MIX;
                  BEAL_SM_SERIES_U; BEAL_WP_MUX_RUN_ENV_ENVS] THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[BEAL_SM_WIN_ID];
    DISCH_THEN SUBST1_TAC] THEN
  SUBGOAL_THEN
   `!a. a IN beal_wp_mux_piece P i
        ==> (beal_pc_world_sees W
               (beal_pc_probe_read (beal_sm_series (Z:beal_sm))
                  (beal_cut_i (beal_wp_mux_run_focus P i a))
                  (\z. ring_additive_group (beal_sm_r Z z))
                  (beal_wp_mux_run_env A J D N P (R:beal_wp_mux_run))
                  (beal_sm_view Z (beal_wp_mux_run_focus P i a) Beal_shape_id
                     (&0)
                     (beal_wp_mux_run_full (k:K ring) v kappa N P S tt i a))
                  (beal_wp_mux_run_mix J D N P S tt Z R i))
               (x:beal_sm_value) <=>
             beal_pc_world_has W
               (beal_sm_view Z (beal_wp_mux_run_focus P i a) Beal_shape_id
                  (&0) (beal_wp_mux_run_full k v kappa N P S tt i a))
               (\z w. beal_wp_mux_run_mix J D N P S tt Z R i z (x z w)))`
  (fun th -> SIMP_TAC[th]) THENL
   [ASM_SMT_TAC[BEAL_PC_WORLD_SEES_READ; RING_ADDITIVE_GROUP;
     BEAL_WP_MUX_RUN_MIX; BEAL_SM_SERIES_U; BEAL_SM_VIEW_ID;
     BEAL_WP_MUX_RUN_FOCUS; beal_wp_mux_sector; BEAL_WP_MUX_RUN_ENV_ENVS];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!a b. beal_wp_mux_run_full (k:K ring) v kappa N P S tt i a =
          beal_wp_mux_run_full k v kappa N P S tt i b`
  (fun th -> ONCE_REWRITE_TAC
     [SPECL [`a:idx`; `beal_wp_mux_core (P:beal_wp_mux) i`] th])
  THENL
   [REWRITE_TAC[FUN_EQ_THM; beal_wp_mux_run_full; beal_sens_curve_full;
                BEAL_WP_MUX_SCHED_CURVE_CLAUSES];
    ALL_TAC] THEN
  ASM_SMT_TAC[BEAL_SENS_HAS_FULL_IFF; BEAL_CUT_PARTITION_PARTS;
    BEAL_WP_MUX_RUN_RADIAL_FULL; BEAL_WP_MUX_CORE; BEAL_WP_MUX_MEM_PIECE;
    beal_wp_mux_run_focus; BEAL_WP_MUX_PIECE_VAL_MK]);;

(* The signal body: the power leg of the sensed polynomial at the common     *)
(* height                                                                    *)
let beal_wp_mux_run_signal_body = new_definition
 `beal_wp_mux_run_signal_body (k:K ring) (A:beal_env) (J:idx->bool)
                              (D:idx->bool) (N:num) (P:beal_wp_mux)
                              (S:beal_wp_mux_sched) (tt:real) (Z:beal_sm)
                              (R:beal_wp_mux_run) (i:idx) (z:beal_sm_iota) =
    beal_cone_leg_at_site (beal_lm_pm (beal_sm_lab Z (FST z)))
      (beal_cone_env_carrier (beal_wp_mux_run_env A J D N P R z))
      (beal_cone_leg_power (beal_lm_pm (beal_sm_lab Z (FST z)))
         (beal_cone_env_carrier (beal_wp_mux_run_env A J D N P R z))
         (beal_wp_mux_run_sensed k A J D N P S tt Z R i (FST z)))
      (beal_cone_up (beal_wp_mux_height (beal_wp_mux_sched_h S) tt))`;;

(* The signal body is a body of the laboratory on the carrier of the         *)
(* environment of the run                                                    *)
let BEAL_WP_MUX_RUN_SIGNAL_BODY = prove
 (`!(k:K ring) v kappa A J D (N:num) P S tt (Z:beal_sm) (R:beal_wp_mux_run)
    i z.
        beal_sm_scaled_model k v kappa Z /\
        FINITE (beal_cone_env_carrier A) /\ FINITE J /\ FINITE D
        ==> beal_cone_body (beal_lm_pm (beal_sm_lab Z (FST z)))
              (beal_cone_env_carrier (beal_wp_mux_run_env A J D N P R z))
              (beal_wp_mux_run_signal_body k A J D N P S tt Z R i z)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[beal_wp_mux_run_signal_body] THEN
  ASM_SMT_TAC[BEAL_SM_LAB; BEAL_LM_PM; BEAL_CONE_LEG_AT_SITE;
    BEAL_CONE_LEG_POWER; BEAL_WP_MUX_RUN_ENV_CARRIER; beal_wp_mux_run_data;
    BEAL_WP_MUX_ASSIGN_FINITE]);;

(* The signal body on the set of the assignments (the form of                *)
(* BEAL_PP_RIG_COST_EQ_POWER)                                                *)
let BEAL_WP_MUX_RUN_SIGNAL_BODY_DATA = prove
 (`!(k:K ring) A J D (N:num) P S tt (Z:beal_sm) (R:beal_wp_mux_run) i z.
        FINITE J /\ FINITE D
        ==> beal_wp_mux_run_signal_body k A J D N P S tt Z R i z =
            beal_cone_leg_at_site (beal_lm_pm (beal_sm_lab Z (FST z)))
              (beal_wp_mux_run_data A J D N P R z)
              (beal_cone_leg_power (beal_lm_pm (beal_sm_lab Z (FST z)))
                 (beal_wp_mux_run_data A J D N P R z)
                 (beal_wp_mux_run_sensed k A J D N P S tt Z R i (FST z)))
              (beal_cone_up (beal_wp_mux_height (beal_wp_mux_sched_h S) tt))`,
  SIMP_TAC[beal_wp_mux_run_signal_body; BEAL_WP_MUX_RUN_ENV_CARRIER]);;

(* The reading through the window realizes the signal body *)
let BEAL_WP_MUX_RUN_REALIZES_SEND = prove
 (`!(k:K ring) v kappa A J D (N:num) P S tt (Z:beal_sm) (R:beal_wp_mux_run)
    i.
        beal_wp_mux_run k v kappa A J D N P S tt Z R /\
        FINITE (beal_cone_env_carrier A) /\ ~(beal_cone_env_carrier A = {}) /\
        FINITE J /\ FINITE D /\ i IN D
        ==> beal_pc_read_realizes (beal_sm_series Z)
              (beal_wp_mux_run_env A J D N P R)
              (beal_wp_mux_run_send A J D N P S tt Z R i
                 (beal_wp_mux_run_full k v kappa N P S tt i))
              (beal_wp_mux_run_signal_body k A J D N P S tt Z R i)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_WP_MUX_RUN_SM) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_WP_MUX_RUN_MUX) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_WP_MUX_RUN_OK) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_WP_MUX_RUN_SCHED) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_SM_SERIES) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_PROFILES_LAWS) THEN
  ASM_SIMP_TAC[BEAL_WP_MUX_RUN_SEND_FULL] THEN
  MP_TAC(SPEC_ALL BEAL_WP_MUX_RUN_LIFT) THEN
  ASM_SIMP_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL
   [`beal_sm_series (Z:beal_sm)`;
    `beal_cut_i (beal_wp_win_cut (beal_wp_mux_win (P:beal_wp_mux) i))`;
    `\z:beal_sm_iota. ring_additive_group (beal_sm_r (Z:beal_sm) z)`;
    `beal_wp_mux_run_env A J D N (P:beal_wp_mux) (R:beal_wp_mux_run)`;
    `beal_sm_win (Z:beal_sm)
       (beal_cut_i (beal_wp_win_cut (beal_wp_mux_win (P:beal_wp_mux) i)))
       Beal_shape_id (&0)
       (beal_wp_mux_run_full (k:K ring) v kappa N P S tt i
                             (beal_wp_mux_core P i))`;
    `beal_wp_mux_run_mix J D N (P:beal_wp_mux) S tt (Z:beal_sm)
                         (R:beal_wp_mux_run) i`;
    `\(z:beal_sm_iota) (y:idx).
        beal_sm_red (Z:beal_sm) z
          (beal_wp_mux_run_lifted (k:K ring) A J D N P S tt Z
                                  (R:beal_wp_mux_run) i z y)`]
   BEAL_PC_PROBE_READ_CONGR) THEN
  ASM_SIMP_TAC[RING_ADDITIVE_GROUP; BEAL_WP_MUX_RUN_MIX;
                  BEAL_SM_SERIES_U; BEAL_WP_MUX_RUN_ENV_ENVS] THEN
  ANTS_TAC THENL
   [ASM_SMT_TAC[BEAL_SM_WIN_ID; BEAL_SM_RED; BEAL_WP_MUX_RUN_MIX_TYPED;
     EVENTUALLY_MONO; BEAL_WP_MUX_RUN_ENV_CARRIER];
    DISCH_THEN SUBST1_TAC] THEN
  SUBGOAL_THEN
   `beal_wp_mux_run_full (k:K ring) v kappa N P S tt i (beal_wp_mux_core P i) =
    (\r. max (&0) (beal_wp_mux_height (beal_wp_mux_sched_h S) tt -
                   beal_wp_mux_floor_score P (beal_wp_mux_sched_h S) tt i /
                   r))`
  SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM; beal_wp_mux_run_full; beal_sens_curve_full;
                BEAL_WP_MUX_SCHED_CURVE_CLAUSES];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:K ring`; `v:K->bool`; `kappa:real`; `Z:beal_sm`;
    `beal_cut_i (beal_wp_win_cut (beal_wp_mux_win (P:beal_wp_mux) i))`;
    `beal_wp_mux_height (beal_wp_mux_sched_h (S:beal_wp_mux_sched)) tt`;
    `beal_wp_mux_floor_score (P:beal_wp_mux)
       (beal_wp_mux_sched_h (S:beal_wp_mux_sched)) tt i`;
    `\y:I. beal_wp_mux_run_gauge (P:beal_wp_mux) (S:beal_wp_mux_sched) tt
                                 (Z:beal_sm) i y`;
    `beal_wp_mux_run_env A J D N (P:beal_wp_mux) (R:beal_wp_mux_run)`;
    `\z:beal_sm_iota.
        beal_wp_mux_run_lifted (k:K ring) A J D N P S tt (Z:beal_sm)
                               (R:beal_wp_mux_run) i z`]
   BEAL_SM_REALIZES_HINGE) THEN
  ASM_SIMP_TAC[BEAL_WP_MUX_RUN_ENV_ENVS] THEN ANTS_TAC THENL
   [ASM_SMT_TAC[BEAL_WP_MUX_FLOOR_SCORE_POS; BEAL_WP_MUX_SCHED_POS;
     BEAL_WP_MUX_SCHED_OK_T_POS; BEAL_WP_MUX_RUN_GAUGE; ALWAYS_EVENTUALLY;
     BEAL_WP_MUX_RUN_AV_GAUGE; EVENTUALLY_MONO;
     BEAL_WP_MUX_RUN_TYPED_LIFTED; BEAL_WP_MUX_RUN_ENV_CARRIER];
    ALL_TAC] THEN
  MATCH_MP_TAC EQ_IMP THEN AP_TERM_TAC THEN
  GEN_REWRITE_TAC I [FUN_EQ_THM] THEN
  X_GEN_TAC `z:beal_sm_iota` THEN
  REWRITE_TAC[beal_wp_mux_run_signal_body] THEN
  AP_THM_TAC THEN AP_TERM_TAC THEN
  ASM_SMT_TAC[BEAL_CONE_LEG_POWER_CONGR; BEAL_WP_MUX_RUN_ENV_CARRIER;
    BEAL_WP_MUX_RUN_SCALED]);;

(* The cost of the full transcript is the raw cost of the rig *)
let BEAL_WP_MUX_RUN_COST_FULL = prove
 (`!(k:K ring) v kappa A J D (N:num) P S tt (Z:beal_sm) (R:beal_wp_mux_run).
        beal_wp_mux_run k v kappa A J D N P S tt Z R /\
        FINITE (beal_cone_env_carrier A) /\ ~(beal_cone_env_carrier A = {}) /\
        FINITE J /\ FINITE D
        ==> beal_asym_eq (beal_sm_uu Z)
              (beal_pc_read_cost (beal_sm_series Z)
                 (beal_wp_mux_run_env A J D N P R)
                 (beal_wp_mux_run_transcript A J D N P S tt Z R
                    (beal_wp_mux_run_full k v kappa N P S tt)))
              (beal_asym_outer (beal_wp_mux_run_raw k A J D N P S tt Z R))`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_WP_MUX_RUN_SM) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_WP_MUX_RUN_MUX) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_SM_SERIES) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP BEAL_WP_MUX_RUN_FIELD) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_WP_MUX_RUN_E) THEN
  SUBGOAL_THEN
   `beal_pc_envs (beal_wp_mux_run_env A J D N P (R:beal_wp_mux_run):
                  beal_sm_iota->beal_env)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC BEAL_WP_MUX_RUN_ENV_ENVS THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!z:beal_sm_iota.
        beal_cone_price_model (beal_lm_pm (beal_sm_lab (Z:beal_sm) (FST z))) /\
        FINITE (beal_wp_mux_run_data A J D N P (R:beal_wp_mux_run) z) /\
        beal_pp_rig (beal_wp_mux_run_f R)
          (beal_wp_mux_run_data A J D N P R z) D (beal_wp_mux_term N P)
          (beal_wp_mux_run_hardware (k:K ring) A J D N P S tt R (FST z))`
  ASSUME_TAC THENL
   [GEN_TAC THEN REPEAT CONJ_TAC THENL
     [ASM_SMT_TAC[BEAL_SM_LAB; BEAL_LM_PM];
      ASM_SIMP_TAC[beal_wp_mux_run_data; BEAL_WP_MUX_ASSIGN_FINITE];
      REWRITE_TAC[beal_wp_mux_run_data; beal_wp_mux_run_hardware] THEN
      MATCH_MP_TAC BEAL_WP_MUX_RIG THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(!i. i IN D
         ==> beal_pc_read (beal_sm_series (Z:beal_sm))
               (beal_wp_mux_run_env A J D N P (R:beal_wp_mux_run))
               (beal_wp_mux_run_send A J D N P S tt Z R i
                  (beal_wp_mux_run_full (k:K ring) v kappa N P S tt i))) /\
    beal_pc_read (beal_sm_series Z) (beal_wp_mux_run_env A J D N P R)
      (beal_wp_mux_run_base A J D N P S tt Z R) /\
    (!i z. beal_cone_body (beal_lm_pm (beal_sm_lab Z (FST z)))
             (beal_cone_env_carrier (beal_wp_mux_run_env A J D N P R z))
             (beal_wp_mux_run_signal_body k A J D N P S tt Z R i z)) /\
    (!z. beal_cone_body (beal_lm_pm (beal_sm_lab Z (FST z)))
           (beal_cone_env_carrier (beal_wp_mux_run_env A J D N P R z))
           (beal_cone_body_view (beal_lm_pm (beal_sm_lab Z (FST z)))
              (beal_cone_env_carrier (beal_wp_mux_run_env A J D N P R z))
              (beal_pp_rig_tap
                 (beal_wp_mux_run_hardware k A J D N P S tt R (FST z)))))`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[BEAL_WP_MUX_RUN_SEND; BEAL_WP_MUX_RUN_BASE;
     BEAL_WP_MUX_RUN_SIGNAL_BODY; BEAL_CONE_BODY_VIEW;
     BEAL_WP_MUX_RUN_ENV_CARRIER; beal_pp_rig];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`beal_sm_series (Z:beal_sm)`;
    `beal_wp_mux_run_env A J D N (P:beal_wp_mux) (R:beal_wp_mux_run)`;
    `D:idx->bool`;
    `\i. beal_wp_mux_run_send A J D N P S tt (Z:beal_sm) (R:beal_wp_mux_run) i
           (beal_wp_mux_run_full (k:K ring) v kappa N P S tt i)`;
    `\i. beal_wp_mux_run_signal_body (k:K ring) A J D N P S tt (Z:beal_sm)
                                     (R:beal_wp_mux_run) i`]
   BEAL_PC_READ_REALIZES_FINSET_SUP) THEN
  ASM_SIMP_TAC[BEAL_SM_SERIES_LAB] THEN ANTS_TAC THENL
   [ASM_SMT_TAC[BEAL_WP_MUX_RUN_REALIZES_SEND];
    DISCH_TAC] THEN
  MP_TAC(SPEC_ALL BEAL_WP_MUX_RUN_REALIZES_BASE) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(fun th -> FIRST_ASSUM(MP_TAC o
    MATCH_MP BEAL_BOSE_SHEARS_SUP_OF_REALIZES o CONJ th)) THEN
  ASM_REWRITE_TAC[GSYM beal_wp_mux_run_transcript; BEAL_SM_SERIES_LAB] THEN
  ANTS_TAC THENL
   [ASM_SMT_TAC[BEAL_PC_READ_FSUP; BEAL_CONE_BODY_SUM];
    DISCH_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o MATCH_MP (REWRITE_RULE[IMP_CONJ; RIGHT_IMP_FORALL_THM]
    (ONCE_REWRITE_RULE[TAUT `a /\ b /\ c /\ d <=> d /\ a /\ b /\ c`]
       BEAL_PC_READ_REALIZES_COST))) THEN
  ASM_REWRITE_TAC[BEAL_SM_SERIES_U; BEAL_SM_SERIES_LAB; ETA_AX] THEN
  MATCH_MP_TAC(TAUT `a /\ b /\ (c ==> d) ==> (a ==> b ==> c) ==> d`) THEN
  REPEAT CONJ_TAC THENL
   [ASM_SMT_TAC[BEAL_WP_MUX_RUN_TRANSCRIPT];
    ASM_SMT_TAC[BEAL_CONE_BODY_ADD; BEAL_CONE_BODY_SUM];
    ALL_TAC] THEN
  MATCH_MP_TAC EQ_IMP THEN AP_TERM_TAC THEN
  REWRITE_TAC[beal_asym_outer] THEN GEN_REWRITE_TAC I [FUN_EQ_THM] THEN
  X_GEN_TAC `z:beal_sm_iota` THEN REWRITE_TAC[] THEN
  FIRST_X_ASSUM(STRIP_ASSUME_TAC o SPEC `z:beal_sm_iota` o check
    (fun th -> is_forall(concl th) && is_conj(snd(dest_forall(concl th))))) THEN
  REWRITE_TAC[BEAL_WP_MUX_RUN_RAW_APPLY; GSYM beal_wp_mux_run_hardware] THEN
  MP_TAC(ISPECL
   [`beal_wp_mux_run_f (R:beal_wp_mux_run)`;
    `beal_wp_mux_run_data A J D N P (R:beal_wp_mux_run) (z:beal_sm_iota)`;
    `D:idx->bool`; `beal_wp_mux_term N (P:beal_wp_mux)`;
    `beal_wp_mux_run_hardware (k:K ring) A J D N P S tt (R:beal_wp_mux_run)
                              (FST(z:beal_sm_iota))`;
    `beal_lm_pm (beal_sm_lab (Z:beal_sm) (FST(z:beal_sm_iota)))`;
    `beal_wp_mux_run_sigma (R:beal_wp_mux_run)`;
    `beal_wp_mux_run_z (R:beal_wp_mux_run) (FST(z:beal_sm_iota))`]
   BEAL_PP_RIG_COST_EQ_POWER) THEN
  ASM_SIMP_TAC[BEAL_SM_LAB_RING] THEN ANTS_TAC THENL
   [MAP_EVERY X_GEN_TAC [`i:idx`; `x:idx`] THEN STRIP_TAC THEN
    REWRITE_TAC[GSYM beal_wp_mux_run_sensed] THEN
    MATCH_MP_TAC BEAL_WP_MUX_RUN_SENSED_INTEGRAL THEN
    MAP_EVERY EXISTS_TAC [`v:K->bool`; `kappa:real`] THEN
    ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC
     `x IN beal_wp_mux_run_data A J D N P (R:beal_wp_mux_run)
                                (z:beal_sm_iota)` THEN
    REWRITE_TAC[beal_wp_mux_run_data];
    DISCH_THEN SUBST1_TAC] THEN
  SUBGOAL_THEN
   `(!y s. beal_pp_rig_top
             (beal_wp_mux_run_hardware (k:K ring) A J D N P S tt
                                       (R:beal_wp_mux_run) (y:I)) s =
           beal_wp_mux_height (beal_wp_mux_sched_h S) tt) /\
    (!y. beal_pp_rig_env
           (beal_wp_mux_run_hardware (k:K ring) A J D N P S tt
                                     (R:beal_wp_mux_run) (y:I)) =
         beal_wp_mux_rig_env A J D N P (beal_wp_mux_run_b R y))`
  (fun th -> REWRITE_TAC[th]) THENL
   [REWRITE_TAC[beal_wp_mux_run_hardware; BEAL_WP_MUX_RIG_CLAUSES];
    ALL_TAC] THEN
  ASM_SIMP_TAC[BEAL_WP_MUX_RUN_SIGNAL_BODY_DATA; BEAL_WP_MUX_RUN_ENV_CARRIER;
               GSYM beal_wp_mux_run_sensed; GSYM BEAL_WP_MUX_RUN_ENV_RIG] THEN
  AP_THM_TAC THEN AP_TERM_TAC THEN
  ABBREV_TAC
   `M = beal_lm_pm (beal_sm_lab (Z:beal_sm) (FST(z:beal_sm_iota)))` THEN
  ABBREV_TAC
   `X = beal_wp_mux_run_data A J D N P (R:beal_wp_mux_run)
                             (z:beal_sm_iota)` THEN
  ABBREV_TAC
   `Rg = beal_wp_mux_run_hardware (k:K ring) A J D N P S tt
           (R:beal_wp_mux_run) (FST(z:beal_sm_iota))` THEN
  ABBREV_TAC
   `sb = beal_cone_body_sum (M:beal_pmb) X D
          (\i. beal_cone_leg_at_site M X
                 (beal_cone_leg_power M X
                    (beal_wp_mux_run_sensed (k:K ring) A J D N P S tt
                       (Z:beal_sm) (R:beal_wp_mux_run) i
                       (FST(z:beal_sm_iota))))
                 (beal_cone_up
                    (beal_wp_mux_height (beal_wp_mux_sched_h S) tt)))` THEN
  ASM_SMT_TAC[BEAL_CONE_BODY_TAP; BEAL_CONE_BODY_VIEW; beal_pp_rig;
    BEAL_CONE_BODY_SUM; BEAL_CONE_LEG_AT_SITE; BEAL_CONE_LEG_POWER;
    BEAL_CONE_BODY_ADD_ASSOC; BEAL_CONE_BODY_ADD_SYM; BEAL_PP_RIG_ABSORB_TAP;
    algebraically_closed_field]);;

type_invention_error := false;;
