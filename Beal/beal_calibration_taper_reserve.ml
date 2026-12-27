(* ========================================================================= *)
(* The price of the reserve: after the move taps and the taper readings      *)
(* (beal_cal_taper_tint), buying the reserve taps of the pure action at      *)
(* depth H and modulus N costs at most the nominal capacity minus the rebate *)
(* of the taper jets (BEAL_CAL_TAPER_RESERVE_UB).                            *)
(*                                                                           *)
(* Encoding (that of Beal/beal_calibration_taper_readings.ml,                *)
(* _taper_harvest.ml and Beal/beal_calibration_primed_eval.ml; nothing new). *)
(* - At the type complex: k:complex ring, s:beal_input, st:beal_cal_state on *)
(*   A, Z:(complex->B)#(I)net#(I->beal_lm)#(I->real)#(I->real) with          *)
(*   beal_sm_scaled_model k v kappa Z; J the jet function of a taper pack    *)
(*   with beal_sm_taper_pack k v Z (angle) (beal_cal_state_band s st) H N J  *)
(*   (it contains ~(N = 0)).                                                 *)
(* - The pure action is beal_cal_act_pure k s U t. The hypothesis that       *)
(*   beal_cal_state_d st x + beal_cal_act_h (beal_cal_act_pure k s U t) i    *)
(*   lies between 0 and H is the two inequalities for x IN A and             *)
(*   i IN beal_cal_letter (beal_spectral_input_m s).                         *)
(* - The sum over the rows is the iterated sum over A and {n | n < q}; the   *)
(*   nominal capacity is beal_cal_state_denom q A st *                       *)
(*   beal_cal_state_res_cost k s A st a N H (the proof rewrites it by        *)
(*   BEAL_CAL_STATE_DENOM_MUL_RES_COST into the iterated sum over A,         *)
(*   {n | n < q} and the letters with lib_rlog (&N)).                        *)
(* - The bound for a test t after a reading R, by a constant c, is           *)
(*   beal_pc_read_ub (beal_sm_series Z) (\z. env)                            *)
(*   (beal_wp_test_read k v kappa Z env t) R (\z. c); the sup of readings is *)
(*   beal_pc_read_sup.                                                       *)
(* - BEAL_CAL_TAPER_RESERVE_UB has y IN ixnums 2; the place v is that of the *)
(*   scaled model (beal_sm_scaled_model contains v IN tr_arith_fin_place k). *)
(*   No ~(A = {}) (for A empty both sides are void).                         *)
(* Inputs: Beal/beal_calibration_taper_harvest.ml (BEAL_CAL_TAPER_HARVEST,   *)
(* beal_cal_taper_endpoint; through it beal_cal_taper_tint,                  *)
(* beal_cal_taper_crop, BEAL_CAL_TAPER_REBATE_LE, _CROP_GE, _CROP_LE),       *)
(* Beal/beal_calibration_taper_collect.ml (BEAL_CAL_TAPER_COLLECT_P,         *)
(* BEAL_CAL_TAPER_LAST_REBATE), Beal/beal_probe_calculus_residue_bound.ml    *)
(* (BEAL_PC_READ_TAP_MOD_GROW, _TAP_MOD_UPGRADE_PROBE),                      *)
(* Beal/beal_calibration_primed_eval.ml (BEAL_CAL_STATE_SEES_TAPS,           *)
(* BEAL_CAL_STATE_READ_ASK).                                                 *)
(* Lemmas of the proofs: BEAL_CAL_TAPER_RESERVE_SEES,                        *)
(* BEAL_CAL_TAPER_RESERVE_WEAKEN, BEAL_CAL_TAPER_RESERVE_ROW (one row of     *)
(* requests, over variables: a general series, environment, cut and family). *)
(* Arithmetic priority: real. Natural-number binders (q, N, m, n) annotated. *)
(* ========================================================================= *)

type_invention_error := false;;
needs "Beal/pbeal_prelude.ml";;
needs "Beal/beal_prelude.ml";;
needs "Beal/beal_calibration_taper_harvest.ml";;
needs "Beal/beal_calibration_taper_collect.ml";;
needs "Beal/beal_probe_calculus_residue_bound.ml";;
needs "Beal/beal_calibration_primed_eval.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* The reading of a single tap, and the price of the reserve.                *)
(* ------------------------------------------------------------------------- *)

(* What a world has that sees the move taps and the taper readings (used in  *)
(* the proof of BEAL_CAL_TAPER_RESERVE_UB)                                   *)
let BEAL_CAL_TAPER_RESERVE_SEES = prove
 (`!k emb v kappa
    (Z:beal_sm_cx)
    W s (q:num) A st H a z.
        beal_sm_scaled_model k v kappa Z /\
        beal_spectral_field k /\ beal_spectral_input k emb s /\
        FINITE A /\ beal_cal_state k s q A st /\
        beal_cal_act k (beal_spectral_input_m s) a /\
        beal_pc_world_sees W
          (beal_pc_read_sup
             (beal_wp_test_read k v kappa Z
                (beal_packet_env (beal_cal_state_ix s A) (beal_cal_state_p st))
                (beal_cal_state_taps k s q A st a))
             (beal_cal_taper_tint k s q A st Z H)) z
        ==> beal_pc_world (beal_sm_series Z) W /\
            beal_pc_val (\i. beal_packet_assign (beal_cal_state_ix s A)
                                                (beal_cal_state_p st)) z /\
            beal_pc_val
              (\i. beal_cone_env_carrier
                     (beal_packet_env (beal_cal_state_ix s A)
                                      (beal_cal_state_p st))) z /\
            beal_pc_world_assigns (beal_sm_series Z) W
              (\z. beal_packet_env (beal_cal_state_ix s A)
                                   (beal_cal_state_p st)) z /\
            beal_pc_world_sees W (beal_cal_taper_tint k s q A st Z H) z /\
            (!j (n:num) i.
                j IN A /\ n < q /\
                i IN beal_cal_letter (beal_spectral_input_m s)
                ==> beal_pc_world_has_tap_mod (beal_sm_series Z) k W
                      (beal_angle_cut
                         (beal_packet_angle (beal_cal_state_p st)))
                      (beal_cal_state_d st j + beal_cal_act_h a i) 0
                      (\z' om. beal_cal_state_resp k s q A st a j n
                                 (z z' om) i))`,
  ASM_SMT_TAC[BEAL_PC_WORLD_SEES_SUP; BEAL_CAL_STATE_ENV_FINITE; BEAL_PC_READ_NORMAL;
    beal_pc_world_sees; BEAL_WP_TEST_READ; BEAL_CAL_STATE_TAPS; beal_pc_val;
    BEAL_PACKET_ENV_CARRIER; BEAL_CAL_STATE_IX_FINITE; BEAL_CAL_STATE_SEES_TAPS]);;

(* Subtracting a capacity that is at least a constant (used with             *)
(* BEAL_PC_READ_UB_WEAKEN)                                                   *)
let BEAL_CAL_TAPER_RESERVE_WEAKEN = prove
 (`!(u:(I)net) m b c.
        beal_asym_le u (\i. b) c
        ==> beal_asym_le u (\i. m - c i) (\i. m - b)`,
  REPEAT GEN_TAC THEN DISCH_THEN(fun th -> BEAL_ASYM_ARITH_TAC[th]));;

(* One row of requests over a reading tt, over variables: the taps at the    *)
(* depths d are free in the worlds that see tt, each request is the tap at   *)
(* depth H, and the worlds that see tt and the other requests have the       *)
(* residue of the request j in a probe Q between the taps at d j and at H.   *)
(* Then the requests cost the nominal capacity minus a constant b below the  *)
(* capacity of Q (BEAL_CAL_TAPER_LAST_REBATE with the request j last,        *)
(* BEAL_PC_READ_TAP_MOD_GROW, BEAL_PC_READ_TAP_MOD_UPGRADE_PROBE).           *)
let BEAL_CAL_TAPER_RESERVE_ROW = prove
 (`!(L:beal_series) (k:K ring) E c (s:J->bool) R g d H (N:num) tt Q om b j.
        beal_pc_series L /\ ~beal_countable_inter_filter (FST L) /\
        number_field k /\ ~(N = 0) /\
        FINITE (beal_cone_env_carrier E) /\ ~(beal_cone_env_carrier E = {}) /\
        FINITE s /\ j IN s /\ beal_pc_read L (\z. E) tt /\
        beal_cone_sector_mass (beal_cut_j c) = om /\
        (!i. i IN s
             ==> (!x. g i x IN ring_carrier (ring_of_integers k)) /\
                 beal_cone_env_typed E (beal_cut_i c) (g i) /\ d i <= H /\
                 R i = beal_pc_read_tap_mod L k E c H N (g i)) /\
        beal_pc_probe L (beal_cut_j c)
          (\z. ring_additive_group (beal_stap_mod_ring k N)) Q /\
        beal_pc_probe_le
          (beal_pc_probe_tap L (beal_cut_j c)
             (\z. ring_additive_group (beal_stap_mod_ring k N))
             (beal_cone_up (d j))) Q /\
        beal_pc_probe_le Q
          (beal_pc_probe_tap L (beal_cut_j c)
             (\z. ring_additive_group (beal_stap_mod_ring k N))
             (beal_cone_up H)) /\
        beal_asym_le (FST L) (\z. b)
          (beal_pc_probe_cap L (beal_cut_j c)
             (\z. ring_additive_group (beal_stap_mod_ring k N))
             Q (beal_cone_up (d j))) /\
        (!W z. beal_pc_world_sees W tt z
               ==> (!i. i IN s
                        ==> beal_pc_world_has_tap_mod L k W c (d i) 0
                              (\ix w. g i (z ix w))) /\
                   ((!i. i IN s /\ ~(i = j)
                         ==> beal_pc_world_has_tap_mod L k W c H N
                               (\ix w. g i (z ix w)))
                    ==> beal_pc_world_has_residue k N W
                          (beal_pc_probe_focus L (beal_cut_j c)
                             (\z. ring_additive_group (beal_stap_mod_ring k N))
                             Q (beal_cut_i c) (vec 0))
                          (\ix w. g j (z ix w))))
        ==> beal_pc_read_ub L (\z. E) (beal_pc_read_fsup L (\z. E) s R) tt
              (\w. sum s
                     (\i. om * (H - d i) *
                          &(extension_degree (subfield_generated k {},k) I) *
                          lib_rlog (&N)) - b)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `beal_pc_envs (\z:I. E:beal_env)` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[beal_pc_envs]; ALL_TAC] THEN
  SUBGOAL_THEN
   `beal_pc_read_fsup (L:beal_series) (\z. E) (s:J->bool) R =
    beal_pc_read_fsup L (\z. E) s
      (\i. beal_pc_read_tap_mod L (k:K ring) E c H N (g i))`
  SUBST1_TAC THENL
   [MATCH_MP_TAC BEAL_PACKET_READ_FSUP_CONGR THEN ASM_SIMP_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!W z. beal_pc_world_sees W (tt:beal_probe) z
          ==> beal_pc_val (\i:I. beal_cone_env_carrier E) z /\
              beal_pc_world_assigns (L:beal_series) W (\i. E) z`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[BEAL_PC_READ_NORMAL; beal_pc_world_sees];
    ALL_TAC] THEN
  (* the taps at the depths d are free *)
  SUBGOAL_THEN
   `!i. i IN s
        ==> beal_pc_read_le
              (beal_pc_read_tap_mod (L:beal_series) (k:K ring) E c (d i) N
                 ((g:J->idx->K) i)) tt`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[BEAL_PC_READ_LE_IFF; BEAL_PC_WORLD_SEES_TAP_MOD_OF; BEAL_PC_WORLD_HAS_TAP_MOD_DVD;
      NUMBER_FIELD_IMP_FIELD; DIVIDES_0];
    ALL_TAC] THEN
  (* buy the requests, the one at j last *)
  MATCH_MP_TAC BEAL_CAL_TAPER_LAST_REBATE THEN EXISTS_TAC `j:J` THEN
  ASM_SIMP_TAC[BEAL_PC_READ_TAP_MOD] THEN CONJ_TAC THENL
   [X_GEN_TAC `i:J` THEN DISCH_TAC THEN
    MATCH_MP_TAC BEAL_PC_READ_UB_MONO THEN
    MAP_EVERY EXISTS_TAC
     [`beal_pc_read_tap_mod (L:beal_series) (k:K ring) E c H N ((g:J->idx->K) i)`;
      `beal_pc_read_tap_mod (L:beal_series) (k:K ring) E c (d i) N
         ((g:J->idx->K) i)`] THEN
    ASM_SIMP_TAC[BEAL_PC_READ_LE_REFL; BEAL_PC_READ_TAP_MOD] THEN
    MP_TAC(ISPECL
     [`L:beal_series`; `k:K ring`; `E:beal_env`; `c:beal_cut`;
      `(g:J->idx->K) i`; `(d:J->real) i`; `H:real`; `N:num`]
     BEAL_PC_READ_TAP_MOD_GROW) THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  X_GEN_TAC `S:beal_probe` THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `(!x. (g:J->idx->K) j x IN ring_carrier (ring_of_integers k)) /\
    beal_cone_env_typed E (beal_cut_i c) (\x. beal_stap_mod_map k N (g j x))`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[beal_cone_env_typed];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`L:beal_series`; `k:K ring`; `E:beal_env`; `c:beal_cut`;
    `(g:J->idx->K) j`; `(d:J->real) j`; `H:real`; `N:num`; `N:num`;
    `Q:beal_probe`] BEAL_PC_READ_TAP_MOD_UPGRADE_PROBE) THEN
  ASM_SIMP_TAC[DIVIDES_REFL] THEN DISCH_THEN(LABEL_TAC "up") THEN
  MATCH_MP_TAC BEAL_PC_READ_UB_WEAKEN THEN
  USE_THEN "up" (EXISTS_TAC o rand o concl) THEN CONJ_TAC THENL
   [ALL_TAC;
    MATCH_MP_TAC BEAL_CAL_TAPER_RESERVE_WEAKEN THEN ASM_REWRITE_TAC[ETA_AX]] THEN
  REMOVE_THEN "up" (MATCH_MP_TAC o MATCH_MP (ONCE_REWRITE_RULE[IMP_CONJ_ALT]
    (ONCE_REWRITE_RULE
      [TAUT `a /\ b /\ c /\ d /\ e /\ f /\ g /\ h <=>
             (a /\ b /\ c /\ d /\ e /\ g /\ h) /\ f`]
      BEAL_PC_READ_UB_MONO))) THEN
  ASM_SIMP_TAC[BEAL_PC_READ_LE_REFL; BEAL_PC_READ_TAP_MOD; BEAL_PC_READ_SUP;
               BEAL_PC_PROBE_READ; BEAL_PC_PROBE_FOCUS; RING_ADDITIVE_GROUP;
               BEAL_STAP_MOD_MAP_IN] THEN
  MATCH_MP_TAC BEAL_PC_READ_SUP_LE THEN CONJ_TAC THENL
   [ASM_MESON_TAC[BEAL_PC_READ_LE_TRANS]; ALL_TAC] THEN
  (* the probe is supplied by the worlds that see S *)
  REWRITE_TAC[BEAL_PC_READ_LE_IFF] THEN
  MAP_EVERY X_GEN_TAC [`W:beal_pc_world`; `z:beal_val`] THEN DISCH_TAC THEN
  SUBGOAL_THEN `beal_pc_world_sees (W:beal_pc_world) tt (z:beal_val)`
  ASSUME_TAC THENL [ASM_MESON_TAC[BEAL_PC_WORLD_SEES_MONO]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!i. i IN s /\ ~(i = j)
        ==> beal_pc_world_has_tap_mod (L:beal_series) (k:K ring) W c H N
              (\ix w. (g:J->idx->K) i (z ix w))`
  ASSUME_TAC THENL
   [X_GEN_TAC `i:J` THEN STRIP_TAC THEN
    MP_TAC(ISPECL
     [`W:beal_pc_world`;
      `beal_pc_read_tap_mod (L:beal_series) (k:K ring) E c H N ((g:J->idx->K) i)`;
      `S:beal_probe`; `z:beal_val`] BEAL_PC_WORLD_SEES_MONO) THEN
    ASM_SIMP_TAC[BEAL_PC_WORLD_SEES_TAP_MOD];
    ALL_TAC] THEN
  ASM_SIMP_TAC[BEAL_PC_WORLD_SEES_READ; BEAL_PC_PROBE_FOCUS; RING_ADDITIVE_GROUP;
    BEAL_STAP_MOD_MAP_IN; EVENTUALLY_TRUE; GSYM beal_pc_world_has_residue]);;

(* After the move taps and taper requests, buying the reserve costs at most  *)
(* nominal capacity minus the rebate                                         *)
let BEAL_CAL_TAPER_RESERVE_UB = prove
 (`!k emb v kappa
    (Z:beal_sm_cx)
    s (q:num) A st H (N:num) J y U t.
        beal_sm_scaled_model k v kappa Z /\
        beal_spectral_field k /\ beal_spectral_input k emb s /\
        galois_extension (subfield_generated k {},k) I /\
        FINITE A /\ beal_cal_state k s q A st /\
        beal_sm_taper_pack k v Z (beal_packet_angle (beal_cal_state_p st))
          (beal_cal_state_band s st) H N J /\
        &0 < H /\ y IN ixnums 2 /\ beal_cal_taper_aux k s v y /\
        ring_divides (ring_of_integers k)
          (ring_of_num (ring_of_integers k)
             (tr_arith_fin_place_res_prime k v))
          (beal_packet_stage_delta
             (beal_packet_stage (beal_cal_state_p st))) /\
        (!x i. x IN A /\ i IN beal_cal_letter (beal_spectral_input_m s)
               ==> &0 <= beal_cal_state_d st x +
                         beal_cal_act_h (beal_cal_act_pure k s U t) i /\
                   beal_cal_state_d st x +
                   beal_cal_act_h (beal_cal_act_pure k s U t) i <= H)
        ==> beal_pc_read_ub (beal_sm_series Z)
              (\z. beal_packet_env (beal_cal_state_ix s A)
                                   (beal_cal_state_p st))
              (beal_wp_test_read k v kappa Z
                 (beal_packet_env (beal_cal_state_ix s A)
                                  (beal_cal_state_p st))
                 (beal_cal_state_reserve k s q A st
                    (beal_cal_act_pure k s U t) N H))
              (beal_pc_read_sup
                 (beal_wp_test_read k v kappa Z
                    (beal_packet_env (beal_cal_state_ix s A)
                                     (beal_cal_state_p st))
                    (beal_cal_state_taps k s q A st
                       (beal_cal_act_pure k s U t)))
                 (beal_cal_taper_tint k s q A st Z H))
              (\z. beal_cal_state_denom q A st *
                   beal_cal_state_res_cost k s A st
                     (beal_cal_act_pure k s U t) N H -
                   sum A
                     (\j. sum {n:num | n < q}
                            (\n. beal_angle_omega
                                   (beal_packet_angle (beal_cal_state_p st)) *
                                 beal_cal_taper_rebate q
                                   (beal_packet_angle (beal_cal_state_p st))
                                   (beal_cal_state_band s st)
                                   (&(extension_degree
                                        (subfield_generated k {},k) I))
                                   H (beal_cal_state_d st j + t) n)))`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_SM_SERIES) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_SM_NUMBER_FIELD) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_SM_TAPER_PACK_NE_ZERO) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_SM_COUNTABLY_INCOMPLETE) THEN
  MP_TAC(SPEC_ALL BEAL_CAL_STATE_ENV_FINITE) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(SPEC_ALL BEAL_CAL_ACT_PURE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  (* the reserve as a sum of single taps; collect over the rows *)
  ASM_SIMP_TAC[BEAL_CAL_STATE_RESERVE_EQ; BEAL_CAL_STATE_DENOM_MUL_RES_COST; GSYM SUM_SUB;
    FINITE_NUMSEG_LT; BEAL_WP_TEST_READ_SUM; BEAL_WP_TEST_SUM] THEN
  MATCH_MP_TAC BEAL_CAL_TAPER_COLLECT_P THEN
  ASM_SIMP_TAC[beal_pc_envs; BEAL_PC_READ_FSUP; FINITE_NUMSEG_LT;
               BEAL_WP_TEST_READ; BEAL_WP_TEST_SUM; BEAL_PC_READ_SUP;
               BEAL_CAL_STATE_TAPS; BEAL_CAL_TAPER_TINT] THEN
  X_GEN_TAC `j:idx` THEN DISCH_TAC THEN
  MATCH_MP_TAC BEAL_CAL_TAPER_COLLECT_P THEN
  ASM_SIMP_TAC[beal_pc_envs; FINITE_NUMSEG_LT; IN_ELIM_THM;
               BEAL_WP_TEST_READ; BEAL_WP_TEST_SUM; BEAL_PC_READ_SUP;
               BEAL_CAL_STATE_TAPS; BEAL_CAL_TAPER_TINT] THEN
  X_GEN_TAC `n:num` THEN DISCH_TAC THEN
  ASM_SIMP_TAC[BEAL_WP_TEST_READ_SUM; BEAL_CAL_LETTER_FINITE;
               BEAL_CAL_STATE_ASK; BEAL_CAL_STATE_RESP] THEN
  (* the heights of the endpoint *)
  SUBGOAL_THEN
   `beal_cal_act_h (beal_cal_act_pure k s U t) (beal_cal_taper_endpoint y) = t`
  ASSUME_TAC THENL
   [REWRITE_TAC[BEAL_CAL_ACT_PURE_CLAUSES; beal_cal_taper_endpoint;
                TR_BASIC_IXCASE; BEAL_CAL_PURE_H];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `&0 <= beal_cal_state_d st j + t /\ beal_cal_state_d st j + t <= H`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[BEAL_CAL_TAPER_ENDPOINT];
    ALL_TAC] THEN
  (* the row, the endpoint last, with the cropped probe *)
  MATCH_MP_TAC BEAL_CAL_TAPER_RESERVE_ROW THEN
  MAP_EVERY EXISTS_TAC
   [`beal_angle_cut (beal_packet_angle (beal_cal_state_p st))`;
    `\i x. beal_cal_state_resp k s q A st (beal_cal_act_pure k s U t) j n x i`;
    `beal_cal_taper_crop k
       (Z:beal_sm_cx) q
       (beal_packet_angle (beal_cal_state_p st)) H N J n
       (beal_cal_state_d st j + t)`;
    `beal_cal_taper_endpoint y`] THEN
  ASM_SIMP_TAC[BEAL_SM_SERIES_U; BEAL_CAL_LETTER_FINITE; BEAL_CAL_TAPER_ENDPOINT;
               BEAL_PC_READ_SUP; BEAL_WP_TEST_READ; BEAL_CAL_STATE_TAPS;
               BEAL_CAL_TAPER_TINT; BEAL_ANGLE_CUT_I; BEAL_ANGLE_CUT_J;
               BEAL_ANGLE_MASS_MID; BEAL_CAL_STATE_RESP; BEAL_PACKET_TYPED;
               BEAL_CAL_STATE_IX_FINITE; BEAL_CAL_STATE_READ_ASK;
               BEAL_CAL_TAPER_CROP; BEAL_CAL_TAPER_CROP_GE;
               BEAL_CAL_TAPER_CROP_LE; BEAL_CAL_TAPER_REBATE_LE] THEN
  (* the worlds: the taps of the move, and the harvest of the cropped probe *)
  REPEAT GEN_TAC THEN
  DISCH_THEN(MP_TAC o MATCH_MP (REWRITE_RULE[IMP_CONJ]
   (ONCE_REWRITE_RULE
     [TAUT `a /\ b /\ c /\ d /\ e /\ f /\ g <=>
            g /\ a /\ b /\ c /\ d /\ e /\ f`]
     BEAL_CAL_TAPER_RESERVE_SEES))) THEN
  DISCH_THEN(MP_TAC o SPEC `emb:(complex->bool)->complex->real`) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_SIMP_TAC[] THEN DISCH_TAC THEN
  MATCH_MP_TAC BEAL_CAL_TAPER_HARVEST THEN
  ASM_SMT_TAC[BEAL_CAL_TAPER_ENDPOINT]);;

type_invention_error := false;;
