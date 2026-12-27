(* ========================================================================= *)
(* The combined transmission and its recovery bounds: what a world sees of   *)
(* a transcript, that sending through the cap costs at most the upper pages  *)
(* plus the noise base, that the lower pages and the full noise readings     *)
(* are recovered from the full transcript padded with the complementary      *)
(* readings, and the resulting lower bound for the cost of the padded        *)
(* transcript.                                                               *)
(*                                                                           *)
(* Theorems (prefix BEAL_WP_MUX_RUN_; no definition):                        *)
(*   _SEES_TRANSCRIPT      what a world sees of a transcript                 *)
(*   _CAP_UPPER            sending through the cap costs at most the upper   *)
(*                         pages plus the noise base                         *)
(*   _PAGES_LOWER          the lower pages are recovered from the full       *)
(*                         transcript                                        *)
(*   _RECOVER              the full noise readings are recovered from the    *)
(*                         padded transcript                                 *)
(*   _PADDED_LOWER         the lower bound for the cost of the padded        *)
(*                         transcript                                        *)
(*   _MIX_EQ               the mix of a sensor along a value is the sum of   *)
(*                         the signal mix and the noise mix                  *)
(* and BEAL_SENS_COMBINE_VAL_FACTS (the typing of a value of the run and of  *)
(* its first component, in the forms of the product laws).                   *)
(*                                                                           *)
(* Encoding (Beal/beal_sensor_readings.ml, Beal/beal_sensor_signals.ml,      *)
(* Beal/beal_sensor_noises.ml).                                              *)
(* - A run R is the ONE hypothesis                                           *)
(*   beal_wp_mux_run k v kappa A J D N P S tt Z R; every statement has       *)
(*   FINITE J, FINITE D, FINITE (beal_cone_env_carrier A) and its            *)
(*   nonemptiness.                                                           *)
(* - A value of the run is x (z is the total index) with                     *)
(*   beal_pc_val (beal_wp_mux_run_data A J D N P R) x; its components are    *)
(*   \z w. ixfst (x z w), \z w. ixsnd (x z w) (the form of                   *)
(*   BEAL_PC_WORLD_SEES_PROD).                                               *)
(* - The profiles of a transcript are f:idx->idx->real->real; the cap, the   *)
(*   full profile and the modes are the partial applications                 *)
(*   beal_wp_mux_run_cap k v kappa N P S tt, .._full .., .._win_mode ..      *)
(* - The sum of the two mixes is beal_pc_val_add of the family               *)
(*   \z. ring_additive_group (beal_sm_r Z z).                                *)
(* - The order and the sup of readings are beal_pc_read_le,                  *)
(*   beal_pc_read_sup; the product of two readings and its two parts are     *)
(*   beal_pc_read_prod, _left, _right of the series on the families          *)
(*   beal_wp_mux_run_page_env A J and beal_wp_mux_run_seed_env D N P R       *)
(*   (whose product is beal_wp_mux_run_env A J D N P R:                      *)
(*   BEAL_WP_MUX_RUN_ENV_APPLY).                                             *)
(* - The cost is beal_pc_read_cost of the series on the family of the        *)
(*   reading, a sequence on beal_sm_iota; the sum of two costs is pointwise  *)
(*   and their order is beal_asym_le (beal_sm_uu Z).                         *)
(* The profile laws: the statements have the typing only; the proofs of      *)
(* BEAL_WP_MUX_RUN_PAGES_LOWER and BEAL_WP_MUX_RUN_RECOVER cite              *)
(* BEAL_PROFILES_LAWS of Beal/beal_profile_existence.ml.                     *)
(* Side hypotheses. BEAL_WP_MUX_RUN_SEES_TRANSCRIPT: the typing of x in the  *)
(* product is a hypothesis (the right side types the two components only,    *)
(* as BEAL_PC_WORLD_SEES_PROD); the world is not (both sides contain a       *)
(* normalized reading at W).                                                 *)
(* Proofs. BEAL_WP_MUX_RUN_SEES_TRANSCRIPT: unfold                           *)
(* beal_wp_mux_run_transcript and the base (BEAL_WP_MUX_RUN_BASE);           *)
(* BEAL_PC_WORLD_SEES_SUP, _SEES_PROD, _SEES_FINSET_SUP, _SEES_READ with     *)
(* BEAL_WP_MUX_RUN_MIX_TYPED, and BEAL_WP_MUX_RUN_MIX_EQ.                    *)
(* BEAL_WP_MUX_RUN_CAP_UPPER: BEAL_WP_MUX_RUN_SEES_TRANSCRIPT,               *)
(* BEAL_WP_MUX_RUN_SEES_PAGES, BEAL_WP_MUX_RUN_SIGNAL_UPPER,                 *)
(* BEAL_WP_MUX_RUN_AUTO_CAP, BEAL_PC_WORLD_HAS_ADD.                          *)
(* BEAL_WP_MUX_RUN_PAGES_LOWER: BEAL_PC_WORLD_SEES_LEFT,                     *)
(* BEAL_WP_MUX_RUN_SEES_TRANSCRIPT, BEAL_WP_MUX_RUN_SIGNAL_LOWER,            *)
(* BEAL_WP_MUX_RUN_HAS_ADD_RIGHT with BEAL_WP_MUX_RUN_AUTO_CAP,              *)
(* BEAL_SM_VIEW_MONO (BEAL_SENS_CURVE_CAP_LE_FULL).                          *)
(* BEAL_WP_MUX_RUN_RECOVER: BEAL_PC_WORLD_SEES_RIGHT, _SEES_LEFT,            *)
(* BEAL_WP_MUX_RUN_SEES_TRANSCRIPT, the reading side by                      *)
(* BEAL_PC_WORLD_SEES_FINSET_SUP and _SEES_READ                              *)
(* (BEAL_WP_MUX_RUN_SIG_MIX_TYPED), BEAL_WP_MUX_RUN_NOISE_RECOVER with       *)
(* BEAL_WP_MUX_RUN_HAS_ADD_LEFT. BEAL_WP_MUX_RUN_PADDED_LOWER:               *)
(* BEAL_PC_READ_COST_DECOUPLE_P with BEAL_WP_MUX_RUN_PAGES_LOWER, the        *)
(* reading side and BEAL_WP_MUX_RUN_RECOVER.                                 *)
(* Inputs: Beal/beal_sensor_noises.ml (through it                            *)
(* Beal/beal_sensor_signals.ml and the readings of a run),                   *)
(* Beal/beal_profile_existence.ml (the profile laws).                        *)
(* Arithmetic priority: real.                                                *)
(* ========================================================================= *)

type_invention_error := false;;
needs "Beal/pbeal_prelude.ml";;
needs "Beal/beal_prelude.ml";;
needs "Beal/beal_sensor_noises.ml";;
needs "Beal/beal_profile_existence.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* The mix of a sensor along a value of the run is the sum of the signal mix *)
(* of its first component and the noise mix of its second                    *)
let BEAL_WP_MUX_RUN_MIX_EQ = prove
 (`!J D (N:num) (P:beal_wp_mux) S tt (Z:beal_sm) (R:beal_wp_mux_run)
    (x:beal_sm_value) i.
        (\z w. beal_wp_mux_run_mix J D N P S tt Z R i z (x z w)) =
        beal_pc_val_add (\z. ring_additive_group (beal_sm_r Z z))
          (beal_wp_mux_run_s_mix J N P S tt Z R (\z w. ixfst (x z w)) i)
          (beal_wp_mux_run_n_mix D N P S tt Z R (\z w. ixsnd (x z w)) i)`,
  REWRITE_TAC[beal_pc_val_add; RING_ADDITIVE_GROUP;
              BEAL_WP_MUX_RUN_N_MIX_APPLY; beal_wp_mux_run_s_mix;
              beal_wp_mux_run_mix]);;

let BEAL_WP_MUX_RUN_SEES_TRANSCRIPT = prove
 (`!(k:K ring) v kappa A J D (N:num) P S tt (Z:beal_sm) (R:beal_wp_mux_run)
    W x f.
        beal_wp_mux_run k v kappa A J D N P S tt Z R /\
        FINITE (beal_cone_env_carrier A) /\ ~(beal_cone_env_carrier A = {}) /\
        FINITE J /\ FINITE D /\
        beal_pc_val (beal_wp_mux_run_data A J D N P R) x
        ==> (beal_pc_world_sees W
               (beal_wp_mux_run_transcript A J D N P S tt Z R f) x <=>
             beal_pc_world_sees W
               (beal_wp_mux_run_page_base A J P S tt Z R)
               (\z w. ixfst (x z w)) /\
             beal_pc_world_sees W
               (beal_wp_mux_run_noise_base D N P S tt Z R)
               (\z w. ixsnd (x z w)) /\
             !i a. i IN D /\ a IN beal_wp_mux_piece P i
                   ==> beal_pc_world_has W
                         (beal_sm_view Z (beal_wp_mux_run_focus P i a)
                                       Beal_shape_id (&0) (f i a))
                         (beal_pc_val_add
                            (\z. ring_additive_group (beal_sm_r Z z))
                            (beal_wp_mux_run_s_mix J N P S tt Z R
                               (\z w. ixfst (x z w)) i)
                            (beal_wp_mux_run_n_mix D N P S tt Z R
                               (\z w. ixsnd (x z w)) i)))`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_WP_MUX_RUN_SM) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_WP_MUX_RUN_MUX) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_SM_SERIES) THEN
  SUBGOAL_THEN
   `beal_pc_read (beal_sm_series (Z:beal_sm)) (beal_wp_mux_run_page_env A J)
      (beal_wp_mux_run_page_base A J P S tt Z (R:beal_wp_mux_run)) /\
    beal_pc_read (beal_sm_series Z) (beal_wp_mux_run_seed_env D N P R)
      (beal_wp_mux_run_noise_base D N P S tt Z R) /\
    beal_pc_read (beal_sm_series Z) (beal_wp_mux_run_env A J D N P R)
      (beal_wp_mux_run_base A J D N P S tt Z R) /\
    beal_pc_envs (beal_wp_mux_run_env A J D N P R:beal_sm_iota->beal_env)`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[BEAL_WP_MUX_RUN_PAGE_BASE; BEAL_WP_MUX_RUN_NOISE_BASE;
     BEAL_WP_MUX_RUN_BASE; BEAL_WP_MUX_RUN_ENV_ENVS];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `beal_pc_val
      (\z:beal_sm_iota. ixprod
         (beal_cone_env_carrier (beal_wp_mux_run_page_env A J z))
         (beal_cone_env_carrier
            (beal_wp_mux_run_seed_env D N P (R:beal_wp_mux_run) z)))
      (x:beal_sm_value) /\
    beal_pc_val
      (\z. beal_cone_env_carrier (beal_wp_mux_run_env A J D N P R z)) x`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[BEAL_WP_MUX_RUN_ENV_CARRIER; BEAL_WP_MUX_RUN_PAGE_ENV_CARRIER;
     BEAL_WP_MUX_RUN_SEED_ENV_CARRIER; beal_pc_val; beal_wp_mux_run_data;
     beal_wp_mux_assign; beal_wp_mux_run_random];
    ALL_TAC] THEN
  REWRITE_TAC[beal_wp_mux_run_transcript; BEAL_PC_WORLD_SEES_SUP;
              beal_wp_mux_run_base] THEN
  MP_TAC(ISPECL [`beal_sm_series (Z:beal_sm)`; `W:beal_sm_world`;
    `beal_wp_mux_run_page_env A J:beal_sm_iota->beal_env`;
    `beal_wp_mux_run_seed_env D N P (R:beal_wp_mux_run)`;
    `beal_wp_mux_run_page_base A J P S tt (Z:beal_sm) (R:beal_wp_mux_run)`;
    `beal_wp_mux_run_noise_base D N P S tt (Z:beal_sm) (R:beal_wp_mux_run)`;
    `x:beal_sm_value`] BEAL_PC_WORLD_SEES_PROD) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  ASM_REWRITE_TAC[GSYM CONJ_ASSOC] THEN
  MATCH_MP_TAC(TAUT
   `(a /\ b ==> (c <=> d)) ==> (a /\ b /\ c <=> a /\ b /\ d)`) THEN
  STRIP_TAC THEN
  SUBGOAL_THEN
   `beal_pc_world (beal_sm_series (Z:beal_sm)) W /\
    beal_pc_world_assigns (beal_sm_series Z) W
      (beal_wp_mux_run_env A J D N P (R:beal_wp_mux_run))
      (x:beal_sm_value)` STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[BEAL_PC_READ_NORMAL; beal_pc_world_sees; beal_wp_mux_run_base];
    ALL_TAC] THEN
  ASM_SIMP_TAC[BEAL_PC_WORLD_SEES_FINSET_SUP; IMP_CONJ;
    RIGHT_FORALL_IMP_THM] THEN
  AP_TERM_TAC THEN GEN_REWRITE_TAC I [FUN_EQ_THM] THEN
  X_GEN_TAC `i:idx` THEN REWRITE_TAC[] THEN
  ASM_CASES_TAC `(i:idx) IN D` THEN ASM_SIMP_TAC[beal_wp_mux_run_send;
    BEAL_PC_WORLD_SEES_FINSET_SUP] THEN
  ASM_SIMP_TAC[BEAL_WP_MUX_RUN_MIX_EQ; BEAL_PC_WORLD_SEES_READ;
    RING_ADDITIVE_GROUP; BEAL_WP_MUX_RUN_MIX; BEAL_SM_SERIES_U; BEAL_SM_VIEW_ID;
    BEAL_WP_MUX_RUN_FOCUS; beal_wp_mux_sector; BEAL_WP_MUX_RUN_MIX_TYPED]);;

(* The typing of a value on the family of the environments of a run, in    *)
(* the forms that the laws of the product readings ask for: a tuple of     *)
(* assignments, a pair at every index, and its first component a tuple of  *)
(* sheets                                                                  *)
let BEAL_SENS_COMBINE_VAL_FACTS = prove
 (`!A J D (N:num) (P:beal_wp_mux) (R:beal_wp_mux_run)
    (x:beal_sm_value).
        FINITE J /\ FINITE D /\
        beal_pc_val
          (\z. beal_cone_env_carrier (beal_wp_mux_run_env A J D N P R z)) x
        ==> beal_pc_val (beal_wp_mux_run_data A J D N P R) x /\
            beal_pc_val
              (\z:beal_sm_iota. ixprod
                 (beal_cone_env_carrier (beal_wp_mux_run_page_env A J z))
                 (beal_cone_env_carrier
                    (beal_wp_mux_run_seed_env D N P R z))) x /\
            beal_pc_val
              (\z:beal_sm_iota.
                 beal_cone_env_carrier (beal_wp_mux_run_page_env A J z))
              (\z w. ixfst (x z w))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `beal_pc_val (beal_wp_mux_run_data A J D N P (R:beal_wp_mux_run))
      (x:beal_sm_value)` ASSUME_TAC THENL
   [UNDISCH_TAC
     `beal_pc_val
        (\z. beal_cone_env_carrier
               (beal_wp_mux_run_env A J D N P (R:beal_wp_mux_run) z))
        (x:beal_sm_value)` THEN
    ASM_SIMP_TAC[BEAL_WP_MUX_RUN_ENV_CARRIER; ETA_AX];
    ALL_TAC] THEN
  ASM_SIMP_TAC[BEAL_WP_MUX_RUN_PAGE_ENV_CARRIER;
               BEAL_WP_MUX_RUN_SEED_ENV_CARRIER] THEN
  UNDISCH_TAC
   `beal_pc_val (beal_wp_mux_run_data A J D N P (R:beal_wp_mux_run))
      (x:beal_sm_value)` THEN
  REWRITE_TAC[beal_pc_val; beal_wp_mux_run_data; beal_wp_mux_run_random] THEN
  ASM_SMT_TAC[beal_wp_mux_assign; BEAL_WP_MUX_ASSIGN_PROJ]);;

(* Sending through the cap costs at most the upper pages plus the noise      *)
(* base                                                                      *)
let BEAL_WP_MUX_RUN_CAP_UPPER = prove
 (`!(k:K ring) v kappa A J D (N:num) P S tt (Z:beal_sm) (R:beal_wp_mux_run).
        beal_wp_mux_run k v kappa A J D N P S tt Z R /\
        FINITE (beal_cone_env_carrier A) /\ ~(beal_cone_env_carrier A = {}) /\
        FINITE J /\ FINITE D
        ==> beal_pc_read_le
              (beal_wp_mux_run_transcript A J D N P S tt Z R
                 (beal_wp_mux_run_cap k v kappa N P S tt))
              (beal_pc_read_prod (beal_sm_series Z)
                 (beal_wp_mux_run_page_env A J)
                 (beal_wp_mux_run_seed_env D N P R)
                 (beal_wp_mux_run_pages k v kappa A J D N P S tt Z R F)
                 (beal_wp_mux_run_noise_base D N P S tt Z R))`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_WP_MUX_RUN_MUX) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_WP_MUX_RUN_SM) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_SM_SERIES) THEN
  REWRITE_TAC[BEAL_PC_READ_LE_IFF] THEN
  REPEAT GEN_TAC THEN
  DISCH_TAC THEN
  BEAL_PC_NORMAL_TAC[BEAL_PC_READ_PROD; BEAL_WP_MUX_RUN_PAGES;
    BEAL_WP_MUX_RUN_NOISE_BASE; GSYM BEAL_WP_MUX_RUN_ENV_APPLY] THEN
  ASM_SMT_TAC[BEAL_SENS_COMBINE_VAL_FACTS; BEAL_PC_WORLD_SEES_PROD;
    BEAL_WP_MUX_RUN_PAGES; BEAL_WP_MUX_RUN_NOISE_BASE;
    BEAL_WP_MUX_RUN_SEES_TRANSCRIPT; BEAL_WP_MUX_RUN_SEES_PAGES;
    BEAL_PC_WORLD_HAS_ADD; BEAL_SM_VIEW_ID; BEAL_WP_MUX_RUN_SIGNAL_UPPER;
    BEAL_WP_MUX_RUN_AUTO_CAP]);;

(* the lower pages are recovered from the full transcript *)
let BEAL_WP_MUX_RUN_PAGES_LOWER = prove
 (`!(k:K ring) v kappa A J D (N:num) P S tt (Z:beal_sm) (R:beal_wp_mux_run).
        beal_wp_mux_run k v kappa A J D N P S tt Z R /\
        FINITE (beal_cone_env_carrier A) /\ ~(beal_cone_env_carrier A = {}) /\
        FINITE J /\ FINITE D
        ==> beal_pc_read_le
              (beal_pc_read_left (beal_sm_series Z)
                 (beal_wp_mux_run_page_env A J)
                 (beal_wp_mux_run_seed_env D N P R)
                 (beal_wp_mux_run_pages k v kappa A J D N P S tt Z R T))
              (beal_wp_mux_run_transcript A J D N P S tt Z R
                 (beal_wp_mux_run_full k v kappa N P S tt))`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_WP_MUX_RUN_MUX) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_WP_MUX_RUN_SM) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_WP_MUX_RUN_OK) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_PROFILES_LAWS) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_SM_SERIES) THEN
  SUBGOAL_THEN
   `beal_pc_read (beal_sm_series (Z:beal_sm)) (beal_wp_mux_run_page_env A J)
      (beal_wp_mux_run_pages (k:K ring) v kappa A J D N P S tt Z
                             (R:beal_wp_mux_run) T) /\
    beal_pc_envs (beal_wp_mux_run_seed_env D N P R)`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[BEAL_WP_MUX_RUN_PAGES; BEAL_WP_MUX_RUN_SEED_ENV_ENVS];
    ALL_TAC] THEN
  REWRITE_TAC[BEAL_PC_READ_LE_IFF] THEN
  REPEAT GEN_TAC THEN
  DISCH_TAC THEN
  SUBGOAL_THEN
   `beal_pc_read (beal_sm_series (Z:beal_sm))
      (beal_wp_mux_run_env A J D N P (R:beal_wp_mux_run))
      (beal_wp_mux_run_transcript A J D N P S tt Z R
         (beal_wp_mux_run_full (k:K ring) v kappa N P S tt))`
   (fun th -> FIRST_ASSUM(STRIP_ASSUME_TAC o
      MATCH_MP BEAL_PC_READ_NORMAL_SEES o CONJ th))
  THENL [ASM_SIMP_TAC[BEAL_WP_MUX_RUN_TRANSCRIPT]; ALL_TAC] THEN
  MP_TAC(SPEC_ALL BEAL_SENS_COMBINE_VAL_FACTS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o check (fun th ->
     can (find_term (fun t -> is_const t &&
                              fst(dest_const t) = "beal_wp_mux_run_transcript"))
         (concl th))) THEN
  ASM_SIMP_TAC[BEAL_WP_MUX_RUN_SEES_TRANSCRIPT] THEN STRIP_TAC THEN
  ASM_SIMP_TAC[BEAL_PC_WORLD_SEES_LEFT; GSYM BEAL_WP_MUX_RUN_ENV_APPLY] THEN
  CONJ_TAC THENL
   [ASM_SMT_TAC[ETA_AX];
    ALL_TAC] THEN
  MATCH_MP_TAC BEAL_WP_MUX_RUN_SIGNAL_LOWER THEN ASM_REWRITE_TAC[] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`k:K ring`; `v:K->bool`; `kappa:real`; `Z:beal_sm`; `W:beal_sm_world`;
    `beal_cut_i (beal_wp_mux_run_focus (P:beal_wp_mux) i a)`;
    `beal_sm_view (Z:beal_sm) (beal_wp_mux_run_focus (P:beal_wp_mux) i a)
       Beal_shape_id (&0)
       (beal_wp_mux_run_cap (k:K ring) v kappa N P S tt i a)`;
    `beal_wp_mux_run_s_mix J N (P:beal_wp_mux) S tt (Z:beal_sm)
       (R:beal_wp_mux_run)
       (\(z:beal_sm_iota) (w:beal_sm_samples).
           ixfst ((x:beal_sm_value) z w))
       i`;
    `beal_wp_mux_run_n_mix D N (P:beal_wp_mux) S tt (Z:beal_sm)
       (R:beal_wp_mux_run)
       (\(z:beal_sm_iota) (w:beal_sm_samples).
           ixsnd ((x:beal_sm_value) z w))
       i`] BEAL_WP_MUX_RUN_HAS_ADD_RIGHT) THEN
  ASM_SIMP_TAC[BEAL_WP_MUX_RUN_S_MIX; BEAL_SM_VIEW_ID] THEN ANTS_TAC THENL
   [ASM_SIMP_TAC[BEAL_WP_MUX_RUN_AUTO_CAP];
    DISCH_THEN(SUBST1_TAC o SYM)] THEN
  MATCH_MP_TAC BEAL_PC_WORLD_HAS_MONO THEN
  EXISTS_TAC
   `beal_sm_view (Z:beal_sm) (beal_wp_mux_run_focus (P:beal_wp_mux) i a)
      Beal_shape_id (&0)
      (beal_wp_mux_run_full (k:K ring) v kappa N P S tt i a)` THEN
  ASM_SIMP_TAC[BEAL_SM_VIEW_MONO; BEAL_WP_MUX_RUN_RADIAL_CAP;
    BEAL_WP_MUX_RUN_RADIAL_FULL; beal_wp_mux_run_cap; beal_wp_mux_run_full;
    BEAL_SENS_CURVE_CAP_LE_FULL]);;

(* noise recovery *)
let BEAL_WP_MUX_RUN_RECOVER = prove
 (`!(k:K ring) v kappa A J D (N:num) P S tt (Z:beal_sm) (R:beal_wp_mux_run).
        beal_wp_mux_run k v kappa A J D N P S tt Z R /\
        FINITE (beal_cone_env_carrier A) /\ ~(beal_cone_env_carrier A = {}) /\
        FINITE J /\ FINITE D
        ==> beal_pc_read_le
              (beal_pc_read_right (beal_sm_series Z)
                 (beal_wp_mux_run_page_env A J)
                 (beal_wp_mux_run_seed_env D N P R)
                 (beal_wp_mux_run_noises k v kappa D N P S tt Z R
                    (beal_wp_mux_run_win_mode k v kappa N P S tt)))
              (beal_pc_read_sup
                 (beal_wp_mux_run_padded k v kappa A J D N P S tt Z R)
                 (beal_pc_read_left (beal_sm_series Z)
                    (beal_wp_mux_run_page_env A J)
                    (beal_wp_mux_run_seed_env D N P R)
                    (beal_wp_mux_run_side k v kappa A J D N P S tt Z R)))`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_WP_MUX_RUN_MUX) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_WP_MUX_RUN_SM) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_WP_MUX_RUN_OK) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_PROFILES_LAWS) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_SM_SERIES) THEN
  SUBGOAL_THEN
   `beal_pc_envs (beal_wp_mux_run_page_env A J:beal_sm_iota->beal_env) /\
    beal_pc_envs (beal_wp_mux_run_seed_env D N P (R:beal_wp_mux_run)) /\
    (!f. beal_pc_read (beal_sm_series (Z:beal_sm))
           (beal_wp_mux_run_seed_env D N P R)
           (beal_wp_mux_run_noises (k:K ring) v kappa D N P S tt Z R f)) /\
    beal_pc_read (beal_sm_series Z) (beal_wp_mux_run_page_env A J)
      (beal_wp_mux_run_side k v kappa A J D N P S tt Z R)`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[BEAL_WP_MUX_RUN_PAGE_ENV_ENVS; BEAL_WP_MUX_RUN_SEED_ENV_ENVS;
     BEAL_WP_MUX_RUN_NOISES; BEAL_WP_MUX_RUN_SIDE];
    ALL_TAC] THEN
  REWRITE_TAC[BEAL_PC_READ_LE_IFF] THEN
  REPEAT GEN_TAC THEN
  REWRITE_TAC[beal_wp_mux_run_padded; BEAL_PC_WORLD_SEES_SUP] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN
   `beal_pc_read (beal_sm_series (Z:beal_sm))
      (beal_wp_mux_run_env A J D N P (R:beal_wp_mux_run))
      (beal_wp_mux_run_transcript A J D N P S tt Z R
         (beal_wp_mux_run_full (k:K ring) v kappa N P S tt))`
   (fun th -> FIRST_ASSUM(STRIP_ASSUME_TAC o
      MATCH_MP BEAL_PC_READ_NORMAL_SEES o CONJ th))
  THENL [ASM_SIMP_TAC[BEAL_WP_MUX_RUN_TRANSCRIPT]; ALL_TAC] THEN
  MP_TAC(SPEC_ALL BEAL_SENS_COMBINE_VAL_FACTS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`k:K ring`; `v:K->bool`; `kappa:real`; `A:beal_env`; `J:idx->bool`;
    `D:idx->bool`; `N:num`; `P:beal_wp_mux`; `S:beal_wp_mux_sched`; `tt:real`;
    `Z:beal_sm`; `R:beal_wp_mux_run`; `W:beal_sm_world`; `x:beal_sm_value`;
    `beal_wp_mux_run_full (k:K ring) v kappa N (P:beal_wp_mux) S tt`]
   BEAL_WP_MUX_RUN_SEES_TRANSCRIPT) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`beal_sm_series (Z:beal_sm)`; `W:beal_sm_world`;
    `beal_wp_mux_run_page_env A J:beal_sm_iota->beal_env`;
    `beal_wp_mux_run_seed_env D N P (R:beal_wp_mux_run)`;
    `beal_wp_mux_run_noises (k:K ring) v kappa D N P S tt (Z:beal_sm)
       (R:beal_wp_mux_run) (beal_wp_mux_run_extra_mode k v kappa N P S tt)`;
    `x:beal_sm_value`] BEAL_PC_WORLD_SEES_RIGHT) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`beal_sm_series (Z:beal_sm)`; `W:beal_sm_world`;
    `beal_wp_mux_run_page_env A J:beal_sm_iota->beal_env`;
    `beal_wp_mux_run_seed_env D N P (R:beal_wp_mux_run)`;
    `beal_wp_mux_run_side (k:K ring) v kappa A J D N P S tt (Z:beal_sm)
       (R:beal_wp_mux_run)`; `x:beal_sm_value`] BEAL_PC_WORLD_SEES_LEFT) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  ASM_SIMP_TAC[BEAL_PC_WORLD_SEES_RIGHT] THEN
  MATCH_MP_TAC BEAL_WP_MUX_RUN_NOISE_RECOVER THEN
  MAP_EVERY EXISTS_TAC [`A:beal_env`; `J:idx->bool`] THEN
  ASM_REWRITE_TAC[] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `beal_pc_world_has W
      (beal_sm_view (Z:beal_sm) (beal_wp_mux_run_focus (P:beal_wp_mux) i a)
         Beal_shape_id (&0)
         (beal_wp_mux_run_full (k:K ring) v kappa N P S tt i a))
      (beal_wp_mux_run_s_mix J N P S tt Z (R:beal_wp_mux_run)
         (\(z:beal_sm_iota) (w:beal_sm_samples).
             ixfst ((x:beal_sm_value)
                    z w)) i)`
  ASSUME_TAC THENL
   [UNDISCH_TAC
     `beal_pc_world_sees W
        (beal_wp_mux_run_side (k:K ring) v kappa A J D N P S tt (Z:beal_sm)
                              (R:beal_wp_mux_run))
        (\(i:beal_sm_iota) (w:beal_sm_samples).
            ixfst ((x:beal_sm_value)
                   i w))` THEN
    ASM_SIMP_TAC[beal_wp_mux_run_side; BEAL_PC_WORLD_SEES_FINSET_SUP] THEN
    ASM_SIMP_TAC[BEAL_SM_VIEW_ID; BEAL_PC_WORLD_SEES_READ; RING_ADDITIVE_GROUP;
      BEAL_SM_SERIES_U; BEAL_WP_MUX_RUN_SIG_MIX; BEAL_WP_MUX_RUN_FOCUS;
      beal_wp_mux_sector; BEAL_WP_MUX_RUN_SIG_MIX_TYPED; beal_wp_mux_run_s_mix];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:K ring`; `v:K->bool`; `kappa:real`; `Z:beal_sm`; `W:beal_sm_world`;
    `beal_cut_i (beal_wp_mux_run_focus (P:beal_wp_mux) i a)`;
    `beal_sm_view (Z:beal_sm) (beal_wp_mux_run_focus (P:beal_wp_mux) i a)
       Beal_shape_id (&0)
       (beal_wp_mux_run_full (k:K ring) v kappa N P S tt i a)`;
    `beal_wp_mux_run_s_mix J N (P:beal_wp_mux) S tt (Z:beal_sm)
       (R:beal_wp_mux_run)
       (\(z:beal_sm_iota) (w:beal_sm_samples).
           ixfst ((x:beal_sm_value) z w))
       i`;
    `beal_wp_mux_run_n_mix D N (P:beal_wp_mux) S tt (Z:beal_sm)
       (R:beal_wp_mux_run)
       (\(z:beal_sm_iota) (w:beal_sm_samples).
           ixsnd ((x:beal_sm_value) z w))
       i`] BEAL_WP_MUX_RUN_HAS_ADD_LEFT) THEN
  ASM_SIMP_TAC[BEAL_WP_MUX_RUN_N_MIX; BEAL_SM_VIEW_ID] THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN ASM_SIMP_TAC[BEAL_SM_VIEW_ID]);;

(* the lower bound for the cost of the padded transcript *)
let BEAL_WP_MUX_RUN_PADDED_LOWER = prove
 (`!(k:K ring) v kappa A J D (N:num) P S tt (Z:beal_sm) (R:beal_wp_mux_run).
        beal_wp_mux_run k v kappa A J D N P S tt Z R /\
        FINITE (beal_cone_env_carrier A) /\ ~(beal_cone_env_carrier A = {}) /\
        FINITE J /\ FINITE D
        ==> beal_asym_le (beal_sm_uu Z)
              (\z. beal_pc_read_cost (beal_sm_series Z)
                     (beal_wp_mux_run_page_env A J)
                     (beal_wp_mux_run_pages k v kappa A J D N P S tt Z R T)
                     z +
                   beal_pc_read_cost (beal_sm_series Z)
                     (beal_wp_mux_run_seed_env D N P R)
                     (beal_wp_mux_run_noises k v kappa D N P S tt Z R
                        (beal_wp_mux_run_win_mode k v kappa N P S tt)) z)
              (beal_pc_read_cost (beal_sm_series Z)
                 (beal_wp_mux_run_env A J D N P R)
                 (beal_wp_mux_run_padded k v kappa A J D N P S tt Z R))`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_WP_MUX_RUN_MUX) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_WP_MUX_RUN_SM) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_SM_SERIES) THEN
  MP_TAC(ISPECL
   [`beal_sm_series (Z:beal_sm)`;
    `beal_wp_mux_run_page_env A J:beal_sm_iota->beal_env`;
    `beal_wp_mux_run_seed_env D N P (R:beal_wp_mux_run)`;
    `beal_wp_mux_run_pages (k:K ring) v kappa A J D N P S tt (Z:beal_sm)
                           (R:beal_wp_mux_run) T`;
    `beal_wp_mux_run_noises (k:K ring) v kappa D N P S tt (Z:beal_sm)
       (R:beal_wp_mux_run) (beal_wp_mux_run_win_mode k v kappa N P S tt)`;
    `beal_wp_mux_run_padded (k:K ring) v kappa A J D N P S tt (Z:beal_sm)
                            (R:beal_wp_mux_run)`;
    `beal_wp_mux_run_side (k:K ring) v kappa A J D N P S tt (Z:beal_sm)
                          (R:beal_wp_mux_run)`]
   BEAL_PC_READ_COST_DECOUPLE_P) THEN
  REWRITE_TAC[BEAL_SM_SERIES_U; GSYM beal_wp_mux_run_env] THEN
  DISCH_THEN MATCH_MP_TAC THEN ASM_SMT_TAC[BEAL_WP_MUX_RUN_PAGES;
    BEAL_WP_MUX_RUN_NOISES; BEAL_WP_MUX_RUN_PADDED; BEAL_WP_MUX_RUN_SIDE;
    BEAL_PC_READ_LE_TRANS; BEAL_WP_MUX_RUN_PAGES_LOWER; beal_wp_mux_run_padded;
    BEAL_PC_READ_LE_SUP_LEFT; BEAL_WP_MUX_RUN_RECOVER]);;

type_invention_error := false;;
