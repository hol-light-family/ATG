(* ========================================================================= *)
(* THE SOURCE OF THE COMPARISON RECORDS: for a pricing system P and an input *)
(* s with the neutral substitution rule, every ready snapshot of a prepared  *)
(* scene has the exact comparison record against the cold price              *)
(* beal_wp_system_c P and the warm prices beal_wp_system_w P v kappa, so     *)
(* that beal_sb_source k s (beal_wp_system_c P) holds; with                  *)
(* beal_cal_calibrated k s (beal_wp_system_c P) this gives the spectral      *)
(* bound of the input (BEAL_SB_BOUND of                                      *)
(* Beal/beal_spectral_bound_global_estimate.ml).                             *)
(*                                                                           *)
(*   BEAL_SB_SLOT_REQUEST          a world that sees the scaled neutral test *)
(*                                 feeds a slot value that differs from the  *)
(*                                 slot row of a signal by an exactly tapped *)
(*                                 value                                     *)
(*   BEAL_SB_SUPPLY                the supply of the neutral substitution    *)
(*                                 rule, at every place                      *)
(*   BEAL_SB_RECORD_OF_LAWS        the comparison record of a ready snapshot *)
(*   BEAL_SB_SOURCE_OF_LAWS        beal_sb_source k s (beal_wp_system_c P)   *)
(* Lemmas: BEAL_SB_WARM_SEES_SCALE_ADD, BEAL_SB_WARM_FEEDS_OF_TAP_SUB.       *)
(*                                                                           *)
(* Encoding (that of Beal/beal_spectral_bound_comparison.ml,                 *)
(* Beal/beal_neutral_substitution_rule.ml and                                *)
(* Beal/beal_window_price_system.ml).                                        *)
(* - At the type complex. The pricing system is P with                       *)
(*   beal_wp_system (:B) (:I) k P (its type is inferred; B, I are the types  *)
(*   of the scaled models of the system); its cold price and its warm prices *)
(*   are beal_wp_system_c P, beal_wp_system_w P v kappa; the family of warm  *)
(*   prices of the record is \v. beal_wp_system_w P v (beal_cal_state_kappa  *)
(*   st). The neutral substitution rule is beal_ns_rule (:B) (:I) k P s; the *)
(*   supply is beal_ns_supply (:B) (:I) k s (env) (ixprod A (ixnums q))      *)
(*   (signals) (test) (kappa) (delta) v; a prepared scene is                 *)
(*   beal_sb_prepared (:B) (:I) k s z: all at the same pair of types.        *)
(* - BEAL_SB_SLOT_REQUEST: the row index is the pair j, n; the signal of the *)
(*   pair is beal_ns_signals_y (beal_cal_state_signals k s q A st t)         *)
(*   (ixpair j (Ixn n)); the sum over the two columns of the row             *)
(*   beal_spectral_input_l s (beal_spectral_input_slot s ta) is written out  *)
(*   in the ring operations of k, as in beal_ns_supply; the slot is          *)
(*   (ta,beal_cal_state_band s st); the world value slot is existential.     *)
(* - THE LAWS. The profile laws: the file needs                              *)
(*   Beal/beal_profile_existence.ml; BEAL_PROFILES_LAWS gives the window     *)
(*   laws of every scaled model. The jet laws                                *)
(*   (Beal/beal_jet_bounds_jet_laws.ml): BEAL_SB_RECORD_OF_LAWS and          *)
(*   BEAL_SB_SOURCE_OF_LAWS have the laws as explicit hypotheses (for the    *)
(*   record: the five jet laws for every scaled model of the types B, I; for *)
(*   beal_sb_source also the sixth jet law, beal_jb_jet_api_flag_overlap, at *)
(*   these types). The file needs Beal/beal_jet_bounds_local_jets.ml, whose  *)
(*   theorems BEAL_JETS_JETS and BEAL_JETS_JETS_FLAG_OVERLAP are these laws. *)
(*   That k is Galois over the rationals is                                  *)
(*   galois_extension (subfield_generated k {},k) I.                         *)
(* - The typing is explicit: field, input, scaled model, FINITE A,           *)
(*   ~(A = {}), the state, the validity of the scene.                        *)
(* Inputs: Beal/beal_spectral_bound_comparison.ml (beal_sb_record,           *)
(* beal_sb_source), Beal/beal_profile_rules.ml,                              *)
(* Beal/beal_neutral_substitution_rule.ml (beal_ns_rule, beal_ns_supply),    *)
(* Beal/beal_jet_bounds_marker_readings.ml (BEAL_SM_FEEDS_SUB),              *)
(* Beal/beal_window_price_recession.ml (BEAL_WP_SYSTEM_RECESSION_ADD),       *)
(* Beal/beal_calibration_primed_eval.ml, Beal/beal_spectral_bound_markers.ml *)
(* (BEAL_SB_NEAR_LAB, BEAL_SB_FAR_LAB_OF_LAWS),                              *)
(* Beal/beal_spectral_bound_exchange.ml (BEAL_SB_EXCHANGE_LAB),              *)
(* Beal/beal_spectral_bound_evaluation.ml (BEAL_SB_EVAL_FEEDS_SCALED,        *)
(* BEAL_SB_EVAL_SEES_ASK_SUM, BEAL_SB_EVAL_READ_NORMAL); the profile laws of *)
(* Beal/beal_profile_existence.ml and the jet laws of                        *)
(* Beal/beal_jet_bounds_local_jets.ml.                                       *)
(* THE PROOFS. BEAL_SB_RECORD_OF_LAWS: the seven conditions of               *)
(* beal_sb_record (Beal/beal_spectral_bound_comparison.ml) follow from       *)
(*   neutral      beal_ns_rule at the signals and the neutral test of the    *)
(*                state (beal_ns_signals_large from BEAL_SB_READY_BASAL and  *)
(*                the scene; pure by BEAL_CAL_STATE_NEUTRAL_TEST_PURE; the   *)
(*                supply at every place by BEAL_SB_SUPPLY; the flags vanish  *)
(*                off the small set by BEAL_SB_COVERS_FLAG), rewritten by    *)
(*                BEAL_CAL_STATE_NEUTRAL_TEST_ADD, the definition of the     *)
(*                flag test and BEAL_CAL_STATE_FEE_NEUTRAL_TEST;             *)
(*   archive      BEAL_WP_SYSTEM_DOM, BEAL_CAL_STATE_ARCHIVE_PURE;           *)
(*   archive plus BEAL_WP_SYSTEM_PF_PURE at the set {v},                     *)
(*                BEAL_CAL_STATE_ARCHIVE_PLUS_PURE, _FEE_ARCHIVE_PLUS;       *)
(*   recession    BEAL_WP_SYSTEM_RECESSION_ADD at s = l / top,               *)
(*                BEAL_WP_TEST_TAPS_PURE;                                    *)
(*   near, far,   BEAL_WP_TRANSFER_PRICE_TAC with BEAL_WP_SYSTEM_W_TRANSFER, *)
(*   exchange     then BEAL_SB_NEAR_LAB, BEAL_SB_FAR_LAB_OF_LAWS,            *)
(*                BEAL_SB_EXCHANGE_LAB with BEAL_PROFILES_LAWS;              *)
(* each as stated in its file, and the division by beal_cal_state_denom q A  *)
(* st by BEAL_SB_READY_DENOM_POS. No condition of the record is stated       *)
(* stronger than its producer delivers. BEAL_SB_SOURCE_OF_LAWS is proved     *)
(* from it and BEAL_SB_EXISTS_PREPARED_OF_LAWS                               *)
(* (Beal/beal_spectral_bound_setup.ml).                                      *)
(* BEAL_SB_SLOT_REQUEST: the reading of the scaled neutral test splits into  *)
(* the readings of its four scaled parts (BEAL_SB_WARM_SEES_SCALE_ADD:       *)
(* BEAL_WP_TEST_SCALE_ADD, BEAL_WP_TEST_READ_ADD); BEAL_SB_EVAL_FEEDS_SCALED *)
(* with BEAL_SB_READY_TOP for the feed of the slot value (the X coordinate   *)
(* at the row beal_spectral_input_slot_ix s ta of the primed output);        *)
(* BEAL_WP_TEST_SCALE_SUM, BEAL_CAL_STATE_SCALE_ASK and                      *)
(* BEAL_SB_EVAL_SEES_ASK_SUM for the cipher taps of the scaled lock test,    *)
(* whose value at that row is the cipher value, written in the operations of *)
(* the field by BEAL_SB_LOCAL_CIPHER_VAL (BEAL_SPECTRAL_INPUT_L_IX for the   *)
(* row of the matrix of the input); world, typing and assignment of the      *)
(* value come from the reading (BEAL_SB_EVAL_READ_NORMAL). BEAL_SB_SUPPLY:   *)
(* unfold beal_ns_supply; a signal of ixprod A (ixnums q) is                 *)
(* ixpair j (Ixn n); BEAL_SB_SLOT_REQUEST at the scale of the supply, then   *)
(* BEAL_SB_WARM_FEEDS_OF_TAP_SUB (from BEAL_SM_FEEDS_SUB,                    *)
(* BEAL_SM_FEEDS_EXACT); the depth by BEAL_CAL_STATE_SIGNALS_CLAUSES.        *)
(* Values outside the domain: BEAL_SB_SLOT_REQUEST and BEAL_SB_SUPPLY hold   *)
(* as they stand; q = 0 and A empty are vacuous (no signal), the supply at a *)
(* v that is not a finite place is vacuous (no scaled model), and the values *)
(* are integral for all arguments (BEAL_CAL_STATE_X), so no typing of the    *)
(* world value is needed beyond what the reading gives.                      *)
(* Arithmetic priority: real. Natural-number binders (q, n, m) annotated.    *)
(* ========================================================================= *)
(* Pruned for this repository: 6 of the 8 theorems of this file are kept.    *)

type_invention_error := false;;
needs "Beal/pbeal_prelude.ml";;
needs "Beal/beal_prelude.ml";;
needs "Beal/beal_spectral_bound_comparison.ml";;
needs "Beal/beal_profile_rules.ml";;
needs "Beal/beal_neutral_substitution_rule.ml";;
needs "Beal/beal_jet_bounds_marker_readings.ml";;
needs "Beal/beal_window_price_recession.ml";;
needs "Beal/beal_calibration_primed_eval.ml";;
needs "Beal/beal_spectral_bound_markers.ml";;
needs "Beal/beal_spectral_bound_exchange.ml";;
needs "Beal/beal_spectral_bound_evaluation.ml";;
needs "Beal/beal_profile_existence.ml";;         (* the profile laws *)
needs "Beal/beal_jet_bounds_local_jets.ml";;     (* the jet laws *)
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* The supply of the neutral substitution rule from the current markers and  *)
(* the lock taps of the neutral test.                                        *)
(* ------------------------------------------------------------------------- *)

(* Two lemmas of the proofs of BEAL_SB_SLOT_REQUEST and BEAL_SB_SUPPLY.      *)
(* The reading of a scaled sum of two tests is seen iff both scaled parts    *)
(* are                                                                       *)
let BEAL_SB_WARM_SEES_SCALE_ADD = prove
 (`!(k:K ring) v kappa (Z:beal_sm) E g t t' W x.
        beal_wp_test k E t /\ beal_wp_test k E t'
        ==> (beal_pc_world_sees W
               (beal_wp_test_read k v kappa Z E
                  (beal_wp_test_scale g (beal_wp_test_add t t'))) x <=>
             beal_pc_world_sees W
               (beal_wp_test_read k v kappa Z E (beal_wp_test_scale g t)) x /\
             beal_pc_world_sees W
               (beal_wp_test_read k v kappa Z E (beal_wp_test_scale g t')) x)`,
  ASM_SMT_TAC[BEAL_WP_TEST_SCALE_ADD; BEAL_WP_TEST_MULTISET; BEAL_WP_TEST_READ_ADD;
    beal_pc_world_sees; beal_pc_read_sup]);;

(* A value that differs from a fed value by an exactly tapped value is fed   *)
(* (BEAL_SM_FEEDS_SUB, BEAL_SM_FEEDS_EXACT)                                  *)
let BEAL_SB_WARM_FEEDS_OF_TAP_SUB = prove
 (`!(k:K ring) (Z:beal_sm) W c s t x y.
        beal_sm_feeds k Z W c s t x /\
        (!z w. y z w IN ring_carrier (ring_of_integers k)) /\
        beal_pc_world_has_tap_mod (beal_sm_series Z) k W c t 0
          (\z w. ring_sub k (x z w) (y z w))
        ==> beal_sm_feeds k Z W c s t y`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_SM_FEEDS_SLOT) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_SM_FEEDS_VAL) THEN
  SUBGOAL_THEN
   `(y:beal_sm_iota->beal_sm_samples->K) =
    (\z w. ring_sub k (x z w)
             ((\z w. ring_sub k (x z w) (y z w)) z w))`
  SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM] THEN REPEAT GEN_TAC THEN
    MP_TAC(ISPEC `k:K ring` RING_OF_INTEGERS_SUBSET) THEN
    REWRITE_TAC[SUBSET] THEN DISCH_TAC THEN
    MATCH_MP_TAC(RING_RULE
     `!r (a:K) b. a IN ring_carrier r /\ b IN ring_carrier r
                  ==> b = ring_sub r a (ring_sub r a b)`) THEN
    ASM_SIMP_TAC[];
    ASM_SMT_TAC[BEAL_SM_FEEDS_SUB; BEAL_SM_FEEDS_EXACT]]);;

let BEAL_SB_SLOT_REQUEST = prove
 (`!k emb v (Z:beal_sm_cx) s (q:num) A z st (m:num) H W x
       r j (n:num) ta.
        beal_spectral_field k /\ beal_spectral_input k emb s /\
        beal_sm_scaled_model k v (beal_cal_state_kappa st) Z /\
        FINITE A /\ beal_cal_state k s q A st /\
        beal_sb_scene k s z /\
        beal_sb_ready s q A z st m H /\
        &0 < r /\
        beal_pc_world_sees W
          (beal_wp_test_read k v (beal_cal_state_kappa st) Z (beal_packet_env (beal_cal_state_ix s
                A) (beal_cal_state_p st))
             (beal_wp_test_scale r (beal_cal_state_neutral_test k s q A st (beal_sb_scene_u z)))) x
                   /\
        j IN A /\ n < q /\
        ta IN group_carrier (galois_group (subfield_generated k {},k) I)
        ==> ?slot. beal_sm_feeds k Z W (beal_angle_cut (beal_packet_angle (beal_cal_state_p st)))
              (ta,beal_cal_state_band s st)
                     (r * (beal_cal_state_d st j + (beal_sb_scene_u z))) slot /\
                   beal_pc_world_has_tap_mod (beal_sm_series Z) k W (beal_angle_cut
                         (beal_packet_angle (beal_cal_state_p st)))
                     (r * (beal_cal_state_d st j + (beal_sb_scene_u z))) 0
                     (\z' w. ring_sub k (slot z' w)
                        (ring_add k
                           (ring_mul k
                              (FST(beal_spectral_input_l s (beal_spectral_input_slot s ta)))
                              (FST(beal_ns_signals_y
                                     (beal_cal_state_signals k s q A st (beal_sb_scene_t z))
                                     (ixpair j (Ixn n)) (x z' w))))
                           (ring_mul k
                              (SND(beal_spectral_input_l s (beal_spectral_input_slot s ta)))
                              (SND(beal_ns_signals_y
                                     (beal_cal_state_signals k s q A st (beal_sb_scene_t z))
                                     (ixpair j (Ixn n)) (x z' w))))))`,
  REPEAT GEN_TAC THEN
  INTRO_TAC "fld inp sm fin st sc rdy rpos hx jA nq taG" THEN
  USE_THEN "hx" (MP_TAC o PART_MATCH (rand o rand o rand o rand o lhand)
    BEAL_SB_EVAL_READ_NORMAL o concl) THEN
  ASM_SIMP_TAC[BEAL_WP_TEST_SCALE; BEAL_CAL_STATE_NEUTRAL_TEST] THEN
  STRIP_TAC THEN
  USE_THEN "hx" MP_TAC THEN
  SIMP_TAC[beal_cal_state_neutral_test; BEAL_SB_WARM_SEES_SCALE_ADD; BEAL_CAL_STATE_MARKS;
    BEAL_CAL_STATE_LOCK_TEST] THEN
  REWRITE_TAC[beal_cal_state_marks; beal_cal_state_lock_test] THEN
  SIMP_TAC[BEAL_SB_WARM_SEES_SCALE_ADD; BEAL_CAL_STATE_OLD_MARKS;
           BEAL_CAL_STATE_NEW_MARKS; BEAL_WP_TEST_SUM] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "hn" o CONJUNCT2)
    (MP_TAC o CONJUNCT1)) THEN
  ASM_SIMP_TAC[BEAL_WP_TEST_SCALE_SUM; BEAL_WP_TEST_SUM; FINITE_NUMSEG_LT; BEAL_CAL_X_COORD_FINITE;
    BEAL_CAL_STATE_SCALE_ASK; BEAL_CAL_STATE_ASK; BEAL_CAL_CIPHER_VAL; BEAL_CAL_STATE_X;
    BEAL_SB_EVAL_SEES_ASK_SUM] THEN
  DISCH_THEN(MP_TAC o SPECL
   [`j:idx`; `n:num`; `beal_spectral_input_slot_ix s ta`]) THEN
  SUBGOAL_THEN
   `beal_spectral_input_slot_ix s ta IN beal_spectral_input_rows s`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[BEAL_SPECTRAL_INPUT_SLOT_IX]; ALL_TAC] THEN
  ASM_SIMP_TAC[BEAL_CAL_X_COORD_ROWS; BEAL_SB_LOCAL_CIPHER_VAL;
               BEAL_CAL_STATE_X] THEN
  DISCH_TAC THEN
  EXISTS_TAC
   `\(z':I#(B)beal_lm_iota) (w:beal_sm_samples).
       beal_cal_state_x k s q A st j n
         ((x:beal_sm_value)
            z' w)
         (ixinl (beal_spectral_input_slot_ix s ta))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC BEAL_SB_EVAL_FEEDS_SCALED THEN
    MAP_EVERY EXISTS_TAC
     [`emb:(complex->bool)->complex->real`; `v:complex->bool`; `r:real`] THEN
    ASM_SIMP_TAC[] THEN
    USE_THEN "rdy" (MP_TAC o SPEC `j:idx` o MATCH_MP BEAL_SB_READY_TOP) THEN
    ASM_SIMP_TAC[REAL_ARITH `&4 * r * a = r * &4 * a`; REAL_LE_LMUL_EQ];
    POP_ASSUM MP_TAC THEN
    REWRITE_TAC[BEAL_CAL_STATE_SIGNALS_CLAUSES; beal_spectral_input_slot_ix;
                BEAL_SPECTRAL_INPUT_L_IX]]);;

(* The supply, at every place (for a v that is not a finite place there is   *)
(* no scaled model and the statement is vacuous)                             *)
let BEAL_SB_SUPPLY = prove
 (`!k emb v s (q:num) A z st (m:num) H.
        beal_spectral_field k /\ beal_spectral_input k emb s /\
        FINITE A /\ beal_cal_state k s q A st /\
        beal_sb_scene k s z /\
        beal_sb_ready s q A z st m H
        ==> beal_ns_supply (:B) (:I) k s (beal_packet_env (beal_cal_state_ix s A) (beal_cal_state_p
              st)) (ixprod A (ixnums q))
              (beal_cal_state_signals k s q A st (beal_sb_scene_t z))
              (beal_cal_state_neutral_test k s q A st (beal_sb_scene_u z))
              (beal_cal_state_kappa st) ((beal_sb_scene_u z) - (beal_sb_scene_t z)) v`,
  REPEAT GEN_TAC THEN INTRO_TAC "fld inp fin st sc rdy" THEN
  REWRITE_TAC[beal_ns_supply] THEN
  X_GEN_TAC `a:real` THEN STRIP_TAC THEN
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN
  SIMP_TAC[BEAL_SB_WARM_SEES_SCALE_ADD; BEAL_CAL_STATE_NEUTRAL_TEST;
           BEAL_NS_SIGNALS_TAPS] THEN
  DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  MAP_EVERY X_GEN_TAC [`c:idx`; `ta:complex->complex`] THEN
  REWRITE_TAC[TR_BASIC_IN_IXPROD; TR_BASIC_IN_IXNUMS] THEN
  DISCH_THEN(CONJUNCTS_THEN2 MP_TAC ASSUME_TAC) THEN
  DISCH_THEN(X_CHOOSE_THEN `j:idx` (X_CHOOSE_THEN `y:idx`
    (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 MP_TAC SUBST1_TAC)))) THEN
  DISCH_THEN(X_CHOOSE_THEN `n:num` (CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC)) THEN
  MP_TAC(INST [`a:real`,`r:real`] (SPEC_ALL BEAL_SB_SLOT_REQUEST)) THEN
  ASM_REWRITE_TAC[BEAL_CAL_STATE_SIGNALS_CLAUSES] THEN
  ASM_SMT_TAC[beal_cal_state_band; BEAL_SB_WARM_FEEDS_OF_TAP_SUB; RING_OF_INTEGERS;
    BEAL_SPECTRAL_INPUT_L_INT; BEAL_SPECTRAL_INPUT_SLOT_LT; RING_ADD; RING_MUL;
    BEAL_CAL_STATE_X]);;

(* ------------------------------------------------------------------------- *)
(* The comparison record of a ready snapshot against the warm prices of a    *)
(* pricing system, and the source.                                           *)
(* ------------------------------------------------------------------------- *)

(* The comparison record, from the five jet laws for the scaled models       *)
(* (types B, I) as an explicit hypothesis                                    *)
let BEAL_SB_RECORD_OF_LAWS = prove
 (`!k emb s (q:num) A z st (m:num) H P.
        beal_spectral_field k /\ beal_spectral_input k emb s /\
        galois_extension (subfield_generated k {},k) I /\
        beal_wp_system (:B) (:I) k P /\
        (!v kappa (Z:beal_sm_cx).
            beal_sm_scaled_model k v kappa Z ==> beal_jb_jet_api k v kappa Z) /\
        FINITE A /\ ~(A = {}) /\ beal_cal_state k s q A st /\
        beal_sb_scene k s z /\
        beal_sb_prepared (:B) (:I) k s z /\
        beal_sb_ready s q A z st m H /\
        beal_ns_rule (:B) (:I) k P s
        ==> beal_sb_record k s q A z st m H (beal_wp_system_c P)
              (\v. beal_wp_system_w P v (beal_cal_state_kappa st))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_WP_SYSTEM_NUMBER_FIELD) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_CAL_STATE_KAPPA_POS) THEN
  MAP_EVERY (fun th -> MP_TAC(SPEC_ALL th) THEN ASM_REWRITE_TAC[] THEN STRIP_TAC)
   [BEAL_CAL_STATE_ENV_FINITE; BEAL_SB_READY_DENOM_POS; BEAL_SB_READY_TOP_POS] THEN
  REWRITE_TAC[beal_sb_record] THEN REPEAT CONJ_TAC THENL
   [(* neutral: the rule at the signals and the neutral test of the state *)
    X_GEN_TAC `ff:(complex->bool)->bool` THEN STRIP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPECL
     [`beal_packet_env (beal_cal_state_ix s A) (beal_cal_state_p st)`;
      `ixprod A (ixnums q)`;
      `beal_cal_state_signals k s q A st (beal_sb_scene_t z)`;
      `beal_cal_state_neutral_test k s q A st (beal_sb_scene_u z)`;
      `beal_cal_state_kappa st`;
      `beal_sb_scene_u z - beal_sb_scene_t z`;
      `beal_sb_scene_small z`; `ff:(complex->bool)->bool`] o
     GEN_REWRITE_RULE I [beal_ns_rule]) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[TR_BASIC_FINITE_IXPROD; TR_BASIC_FINITE_IXNUMS;
                   BEAL_CAL_STATE_SIGNALS; BEAL_CAL_STATE_NEUTRAL_TEST] THEN
      REPEAT CONJ_TAC THENL
       [REWRITE_TAC[beal_ns_signals_large; beal_cal_state_signals;
                    beal_ns_signals_t] THEN
        ASM_SMT_TAC[TR_BASIC_IXPROD_FST_SND; BEAL_SB_READY_BASAL; BEAL_SB_SCENE_WIDTH_LT;
          BEAL_SB_SCENE_FLAG_LT];
        ASM_SIMP_TAC[BEAL_CAL_STATE_NEUTRAL_TEST_PURE];
        FIRST_ASSUM(MP_TAC o MATCH_MP BEAL_SB_SCENE_T_LT) THEN REAL_ARITH_TAC;
        MATCH_MP_TAC(MESON[FINITE_EMPTY] `(s:X->bool) = {} ==> FINITE s`) THEN
        ASM_SMT_TAC[BEAL_SB_SUPPLY];
        ASM_SMT_TAC[BEAL_SB_SCENE_SMALL_FINITE];
        ASM_SMT_TAC[BEAL_SB_SCENE_SMALL_SUBSET];
        ASM_SMT_TAC[BEAL_SB_SCENE_COVERS; BEAL_SB_COVERS_FLAG; beal_spectral_flag_null]];
      ALL_TAC] THEN
    MP_TAC(GEN `c:real` (SPECL
     [`k:complex ring`; `emb:(complex->bool)->complex->real`; `s:beal_input`;
      `q:num`; `A:idx->bool`; `st:beal_cal_state`; `beal_sb_scene_u z`;
      `beal_sb_scene_t z`; `c:real`] BEAL_CAL_STATE_NEUTRAL_TEST_ADD)) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(fun th -> REWRITE_TAC[th; REAL_SUB_RZERO]) THEN
    REWRITE_TAC[GSYM beal_cal_state_flag_test;
                BEAL_CAL_STATE_FEE_NEUTRAL_TEST] THEN
    DISCH_TAC THEN
    ASM_SIMP_TAC[beal_cal_state_cost; real_div; GSYM REAL_SUB_RDISTRIB; REAL_MUL_ASSOC; SUM_RMUL;
      GSYM REAL_ADD_RDISTRIB; REAL_LE_RMUL; REAL_LE_INV_EQ; REAL_LT_IMP_LE];
    (* archive: the cold price dominates the warm prices on pure tests *)
    ASM_SMT_TAC[beal_cal_state_cost; REAL_LE_DIV2_EQ; BEAL_WP_SYSTEM_DOM; BEAL_CAL_STATE_ARCHIVE;
      BEAL_CAL_STATE_ARCHIVE_PURE];
    (* archive plus: the product formula at one place on a pure test *)
    X_GEN_TAC `v:complex->bool` THEN DISCH_TAC THEN
    REWRITE_TAC[beal_cal_state_cost] THEN
    FIRST_ASSUM(MP_TAC o SPECL
     [`beal_packet_env (beal_cal_state_ix s A) (beal_cal_state_p st)`;
      `beal_cal_state_kappa st`; `{v:complex->bool}`;
      `beal_cal_state_archive_plus k s q A st m H`] o
     MATCH_MP (ONCE_REWRITE_RULE[IMP_CONJ] BEAL_WP_SYSTEM_PF_PURE)) THEN
    ASM_REWRITE_TAC[SUM_SING; FINITE_SING; SING_SUBSET;
                    BEAL_CAL_STATE_ARCHIVE_PLUS] THEN
    ASM_SMT_TAC[BEAL_CAL_STATE_ARCHIVE_PLUS_PURE; BEAL_CAL_STATE_FEE_ARCHIVE_PLUS; real_div;
      REAL_SUB_RDISTRIB; REAL_MUL_ASSOC; REAL_LE_RMUL; REAL_LE_INV_EQ];
    (* recession: the recession inequality of the system at s = l / top *)
    REPEAT GEN_TAC THEN
    STRIP_TAC THEN X_GEN_TAC `l:real` THEN STRIP_TAC THEN
    REWRITE_TAC[beal_cal_state_cost; beal_sb_shallow] THEN
    FIRST_ASSUM(MP_TAC o SPECL
     [`beal_packet_env (beal_cal_state_ix s A) (beal_cal_state_p st)`;
      `v:complex->bool`; `beal_cal_state_kappa st`;
      `l / beal_cal_state_top st`; `tt:(complex)beal_wp_cmd#real->num`;
      `beal_cal_state_marks k s q A st`] o
     MATCH_MP (ONCE_REWRITE_RULE[IMP_CONJ] BEAL_WP_SYSTEM_RECESSION_ADD)) THEN
    ASM_SIMP_TAC[BEAL_CAL_STATE_MARKS; BEAL_WP_TEST_TAPS_PURE; REAL_LE_DIV; REAL_LT_IMP_LE;
      REAL_LE_LDIV_EQ; REAL_MUL_LID] THEN
    SUBGOAL_THEN
     `beal_wp_test_add tt (beal_cal_state_marks k s q A st) =
      beal_wp_test_add (beal_cal_state_marks k s q A st) tt`
    SUBST1_TAC THENL
     [REWRITE_TAC[beal_wp_test_add; ADD_SYM]; ALL_TAC] THEN
    ASM_SMT_TAC[real_div; REAL_MUL_ASSOC; REAL_ADD_RDISTRIB; REAL_LE_RMUL; REAL_LE_INV_EQ;
      REAL_LE_LDIV_EQ];
    ALL_TAC; ALL_TAC; ALL_TAC] THEN
  (* near, far, exchange: transfer to the scaled models, then               *)
  (* BEAL_SB_NEAR_LAB, BEAL_SB_FAR_LAB_OF_LAWS, BEAL_SB_EXCHANGE_LAB         *)
  X_GEN_TAC `v:complex->bool` THEN STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o SPECL [`v:complex->bool`; `beal_cal_state_kappa st`] o
    MATCH_MP (ONCE_REWRITE_RULE[IMP_CONJ] BEAL_WP_SYSTEM_W_TRANSFER)) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(fun th -> BEAL_WP_TRANSFER_PRICE_TAC
    [beal_wp_test_price_at; beal_cal_state_cost] th) THEN
  ASM_SIMP_TAC[BEAL_SB_SHALLOW; BEAL_CAL_STATE_FLAG_TEST; BEAL_CAL_STATE_ARCHIVE_PLUS;
    BEAL_CAL_STATE_ARCHIVE; BEAL_CAL_STATE_MIX_TEST; BEAL_PROFILES_LAWS; BEAL_SB_NEAR_LAB;
    BEAL_SB_FAR_LAB_OF_LAWS; BEAL_SB_EXCHANGE_LAB]);;

(* beal_sb_source, from the jet laws (the sixth law at the types B, I of the *)
(* scaled models of the system, and the five laws for every scaled model of  *)
(* these types) as explicit hypotheses                                       *)
let BEAL_SB_SOURCE_OF_LAWS = prove
 (`!k emb s P.
        beal_spectral_field k /\ beal_spectral_input k emb s /\
        galois_extension (subfield_generated k {},k) I /\
        beal_wp_system (:B) (:I) k P /\
        beal_jb_jet_api_flag_overlap (:B) (:I) k emb /\
        (!v kappa (Z:beal_sm_cx).
            beal_sm_scaled_model k v kappa Z ==> beal_jb_jet_api k v kappa Z) /\
        beal_ns_rule (:B) (:I) k P s
        ==> beal_sb_source k s (beal_wp_system_c P)`,
  ASM_SMT_TAC[beal_sb_source; BEAL_SB_EXISTS_PREPARED_OF_LAWS; BEAL_SB_RECORD_OF_LAWS]);;

type_invention_error := false;;
