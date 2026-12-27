(* ========================================================================= *)
(* The proof of the marker-attachment inequality beal_cal_taper k s C for    *)
(* the cold price C of a pricing system: the thermal estimate of the scaled  *)
(* models at an auxiliary unramified place is transferred to the warm price  *)
(* of the system, the product formula at that one place and the domination   *)
(* of the warm price by the cold one carry it to the cold price              *)
(* (BEAL_CAL_TAPER_COLD), and the rates of a regular state make the error    *)
(* terms small (BEAL_CAL_TAPER).                                             *)
(*                                                                           *)
(* The file has no definition: beal_cal_taper is the constant of             *)
(* Beal/beal_calibration_taper_definitions.ml; BEAL_CAL_TAPER says that it   *)
(* holds for the cold price of a system.                                     *)
(*                                                                           *)
(* Encoding (that of Beal/beal_calibration_taper_thermal.ml,                 *)
(* Beal/beal_window_price_system.ml and                                      *)
(* Beal/beal_calibration_polar_proof.ml; nothing new).                       *)
(* - At the type complex: k:complex ring, s:beal_input with                  *)
(*   beal_spectral_field k /\ beal_spectral_input k emb s. The system is P   *)
(*   with beal_wp_system (:B) (:I) k P (not annotated: the abbreviation has  *)
(*   the type variable K); its cold price of a test t is beal_wp_system_c P  *)
(*   (env) t; the weight of the place v is tr_arith_place_weight k (INR v);  *)
(*   the fee of the old markers is beal_wp_test_fee k (env)                  *)
(*   (beal_cal_state_old_marks k s q A st).                                  *)
(* - The pure action beal_cal_act_pure k s U t is written out at each        *)
(*   occurrence; the hypotheses on N are ~(N = 0) and                        *)
(*   (tr_arith_fin_place_res_prime k v EXP 2) divides N; that k is Galois    *)
(*   over the rationals is galois_extension (subfield_generated k {},k) I.   *)
(* - The window laws and the jet laws of the scaled models are theorems, not *)
(*   hypotheses: the window laws are the profile laws BEAL_PROFILES_LAWS of  *)
(*   Beal/beal_profile_existence.ml; the jet laws enter only through         *)
(*   BEAL_CAL_TAPER_THERMAL of Beal/beal_calibration_taper_thermal.ml, which *)
(*   has them from BEAL_JETS_JETS of Beal/beal_jet_bounds_local_jets.ml.     *)
(* - BEAL_CAL_TAPER_COLD has v IN tr_arith_fin_place k and y IN ixnums 2.    *)
(*   Its proof: BEAL_WP_SYSTEM_W_TRANSFER with BEAL_WP_TRANSFER_PRICE_TAC at *)
(*   the place v and the temperature H * kappa, BEAL_CAL_TAPER_THERMAL at    *)
(*   each scaled model with BEAL_PROFILES_LAWS, then                         *)
(*   BEAL_WP_SYSTEM_PF_SINGLE (the fee of the test is that of the old        *)
(*   markers), BEAL_WP_SYSTEM_DOM and field arithmetic (these three in the   *)
(*   lemmas BEAL_CAL_TAPER_COLD_OF_WARM and BEAL_CAL_TAPER_COLD_ARITH, which *)
(*   are stated over variables).                                             *)
(* - BEAL_CAL_TAPER has the standing hypotheses of every statement with an   *)
(*   input. Its proof from BEAL_CAL_TAPER_COLD: the place and the letter y   *)
(*   from BEAL_CAL_TAPER_EXISTS_AUX, the modulus m = the residue prime, the  *)
(*   four eventual facts (BEAL_CAL_STATE_EVENTUALLY_OLD_FEE, BEAL_RATE_SMALL *)
(*   at the weight of the place, BEAL_RATE_BIG_N at the degree,              *)
(*   BEAL_RATE_BIG_R at the length of the band), BEAL_CAL_TAPER_AUX_RADICAL  *)
(*   for the divisibility of the stage delta, the three uses of rates        *)
(*   (BEAL_RATES_USE_TAPER_81_A, _81_B, _86 of Beal/beal_rate_tactic.ml)     *)
(*   and linear arithmetic.                                                  *)
(* Inputs: Beal/beal_calibration_taper_definitions.ml (beal_cal_taper),      *)
(* Beal/beal_window_price_system.ml (systems, BEAL_WP_SYSTEM_W_TRANSFER,     *)
(* _PF_SINGLE, _DOM), Beal/beal_profile_rules.ml,                            *)
(* Beal/beal_jet_bounds_jet_laws.ml, Beal/beal_calibration_taper_thermal.ml  *)
(* (BEAL_CAL_TAPER_THERMAL, beal_cal_taper_gain; through it                  *)
(* beal_cal_taper_aux, BEAL_CAL_TAPER_EXISTS_AUX,                            *)
(* BEAL_CAL_TAPER_AUX_RADICAL, beal_cal_taper_waste),                        *)
(* Beal/beal_calibration_fee.ml (BEAL_CAL_STATE_EVENTUALLY_OLD_FEE),         *)
(* Beal/beal_rate_tactic.ml (the three uses of rates in this file are its    *)
(* theorems BEAL_RATES_USE_TAPER_81_A, _81_B, _86),                          *)
(* Beal/beal_profile_existence.ml (BEAL_PROFILES_LAWS),                      *)
(* Beal/beal_jet_bounds_local_jets.ml (the jet laws).                        *)
(* Arithmetic priority: real. Natural-number binders (q, N) annotated.       *)
(* ========================================================================= *)

type_invention_error := false;;
needs "Beal/pbeal_prelude.ml";;
needs "Beal/beal_prelude.ml";;
needs "Beal/beal_calibration_taper_definitions.ml";;
needs "Beal/beal_window_price_system.ml";;
needs "Beal/beal_profile_rules.ml";;
needs "Beal/beal_jet_bounds_jet_laws.ml";;
needs "Beal/beal_calibration_taper_thermal.ml";;
needs "Beal/beal_calibration_fee.ml";;
needs "Beal/beal_rate_tactic.ml";;
needs "Beal/beal_profile_existence.ml";;
needs "Beal/beal_jet_bounds_local_jets.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* The cold estimate and the taper inequality for the cold price of a        *)
(* system.                                                                   *)
(* ------------------------------------------------------------------------- *)

(* The arithmetic of the cold estimate: prices c, warm prices w, the common  *)
(* denominator d, the weight wt of the place and the fee f                   *)
let BEAL_CAL_TAPER_COLD_ARITH = prove
 (`!c1 c2 w1 w2 g f d wt H kp.
        &0 < d /\ &0 < wt
        ==> w1 <= w2 + d * g
            ==> c1 - w1 <= (H * kp) * f / wt
                ==> w2 <= c2
                    ==> c1 / d <= c2 / d + g + H / wt * (kp * f / d)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `c1 / d <= (c2 + d * g + (H * kp) * (f / wt)) / d` MP_TAC THENL
   [ASM_SIMP_TAC[REAL_LE_DIV2_EQ] THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN
   `(c2 + d * g + (H * kp) * (f / wt)) / d =
    c2 / d + g + H / wt * (kp * f / d)`
  SUBST1_TAC THENL
   [UNDISCH_TAC `&0 < d` THEN UNDISCH_TAC `&0 < wt` THEN
    CONV_TAC REAL_FIELD;
    REAL_ARITH_TAC]);;

(* The cold bound of a system from the warm one, over variables: two pure    *)
(* tests whose warm prices at kappa = H * kp differ by at most d * g have    *)
(* cold prices that differ, after division by d, by at most g and the fee    *)
(* term (BEAL_WP_SYSTEM_PF_SINGLE, BEAL_WP_SYSTEM_DOM)                       *)
let BEAL_CAL_TAPER_COLD_OF_WARM = prove
 (`!(k:K ring) P E v H kp t t' d g f.
        beal_wp_system (:B) (:I) k P /\
        FINITE (beal_cone_env_carrier E) /\ ~(beal_cone_env_carrier E = {}) /\
        v IN tr_arith_fin_place k /\ &0 < H * kp /\ &0 < d /\
        beal_wp_test k E t /\ beal_wp_test_pure k t /\
        beal_wp_test k E t' /\ beal_wp_test_pure k t' /\
        beal_wp_test_fee k E t = f /\
        beal_wp_system_w P v (H * kp) E t <=
        beal_wp_system_w P v (H * kp) E t' + d * g
        ==> beal_wp_system_c P E t / d <=
            beal_wp_system_c P E t' / d + g +
            H / tr_arith_place_weight k (INR v) * (kp * f / d)`,
  ASM_SMT_TAC[BEAL_WP_SYSTEM_DOM; BEAL_WP_SYSTEM_PF_SINGLE;
    BEAL_CAL_TAPER_COLD_ARITH; TR_ARITH_PLACE_WEIGHT_POS;
    TR_ARITH_FIN_PLACE_PLACE_EQ; BEAL_WP_SYSTEM_NUMBER_FIELD]);;

(* The cold estimate                                                         *)
let BEAL_CAL_TAPER_COLD = prove
 (`!k emb P v s (q:num) A st H (N:num) y U t.
        beal_spectral_field k /\ beal_spectral_input k emb s /\
        galois_extension (subfield_generated k {},k) I /\
        beal_wp_system (:B) (:I) k P /\
        FINITE A /\ ~(A = {}) /\ beal_cal_state k s q A st /\
        &0 < H /\ 0 < q /\ &0 <= beal_cal_state_top st /\
        v IN tr_arith_fin_place k /\ y IN ixnums 2 /\
        beal_cal_taper_aux k s v y /\
        ring_divides (ring_of_integers k)
          (ring_of_num (ring_of_integers k)
             (tr_arith_fin_place_res_prime k v))
          (beal_packet_stage_delta
             (beal_packet_stage (beal_cal_state_p st))) /\
        ~(N = 0) /\ (tr_arith_fin_place_res_prime k v EXP 2) divides N /\
        (!x i. x IN A /\ i IN beal_cal_letter (beal_spectral_input_m s)
               ==> &0 <= beal_cal_state_d st x +
                         beal_cal_act_h (beal_cal_act_pure k s U t) i /\
                   beal_cal_state_d st x +
                   beal_cal_act_h (beal_cal_act_pure k s U t) i <= H)
        ==> beal_wp_system_c P
              (beal_packet_env (beal_cal_state_ix s A) (beal_cal_state_p st))
              (beal_wp_test_add
                 (beal_wp_test_add
                    (beal_cal_state_old_marks k s q A st)
                    (beal_cal_state_taps k s q A st
                       (beal_cal_act_pure k s U t)))
                 (beal_cal_state_reserve k s q A st
                    (beal_cal_act_pure k s U t) N H)) /
            beal_cal_state_denom q A st <=
            beal_wp_system_c P
              (beal_packet_env (beal_cal_state_ix s A) (beal_cal_state_p st))
              (beal_wp_test_add
                 (beal_cal_state_marks k s q A st)
                 (beal_cal_state_taps k s q A st
                    (beal_cal_act_pure k s U t))) /
            beal_cal_state_denom q A st +
            (beal_cal_state_res_cost k s A st
               (beal_cal_act_pure k s U t) N H -
             beal_cal_taper_gain k s q A st H t) +
            H / tr_arith_place_weight k (INR v) *
            (beal_cal_state_kappa st *
             beal_wp_test_fee k
               (beal_packet_env (beal_cal_state_ix s A)
                                (beal_cal_state_p st))
               (beal_cal_state_old_marks k s q A st) /
             beal_cal_state_denom q A st)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_CAL_STATE_KAPPA_POS) THEN
  SUBGOAL_THEN `&0 < H * beal_cal_state_kappa st` ASSUME_TAC THENL
   [ASM_SIMP_TAC[REAL_LT_MUL]; ALL_TAC] THEN
  MP_TAC(SPEC_ALL BEAL_CAL_STATE_ENV_FINITE) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MATCH_MP_TAC BEAL_CAL_TAPER_COLD_OF_WARM THEN
  MP_TAC(ISPECL
   [`k:complex ring`;
    `beal_packet_env (beal_cal_state_ix s A) (beal_cal_state_p st)`]
   BEAL_WP_TEST_MULTISET) THEN
  DISCH_THEN(fun th ->
    ASM_SIMP_TAC[BEAL_CAL_STATE_DENOM_POS; BEAL_WP_TEST_ADD;
                 BEAL_CAL_STATE_OLD_MARKS; BEAL_CAL_STATE_MARKS;
                 BEAL_CAL_STATE_TAPS; BEAL_CAL_STATE_RESERVE;
                 BEAL_WP_TEST_FEE_ADD; th; BEAL_WP_TEST_TAPS_FEE;
                 BEAL_CAL_STATE_TAPS_TAPS; BEAL_CAL_STATE_RESERVE_TAPS;
                 REAL_ADD_RID]) THEN
  REWRITE_TAC[beal_wp_test_pure; BEAL_WP_TEST_ALL_ADD] THEN
  ASM_SIMP_TAC[GSYM beal_wp_test_pure; BEAL_WP_TEST_TAPS_PURE;
               BEAL_CAL_STATE_TAPS_TAPS; BEAL_CAL_STATE_RESERVE_TAPS;
               BEAL_CAL_STATE_OLD_MARKS_PURE; BEAL_CAL_STATE_MARKS_PURE] THEN
  (* the warm prices, by transfer from the thermal estimate *)
  FIRST_ASSUM(MP_TAC o
    MATCH_MP (REWRITE_RULE[IMP_CONJ] BEAL_WP_SYSTEM_W_TRANSFER)) THEN
  DISCH_THEN(MP_TAC o SPECL
   [`v:complex->bool`; `H * beal_cal_state_kappa st`]) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(fun th ->
    BEAL_WP_TRANSFER_PRICE_TAC [beal_wp_test_price_at] th) THEN
  ASM_SMT_TAC[BEAL_WP_TEST_ADD; BEAL_CAL_STATE_OLD_MARKS; BEAL_CAL_STATE_MARKS;
    BEAL_CAL_STATE_TAPS; BEAL_CAL_STATE_RESERVE; BEAL_CAL_TAPER_THERMAL;
    BEAL_PROFILES_LAWS]);;

(* The taper inequality for the cold price of a system                       *)
let BEAL_CAL_TAPER = prove
 (`!k emb s P.
        beal_spectral_field k /\ beal_spectral_input k emb s /\
        galois_extension (subfield_generated k {},k) I /\
        beal_wp_system (:B) (:I) k P
        ==> beal_cal_taper k s (beal_wp_system_c P)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_SPECTRAL_FIELD_NUMBER_FIELD) THEN
  MP_TAC(SPEC_ALL BEAL_CAL_TAPER_EXISTS_AUX) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `v:complex->bool` (X_CHOOSE_THEN `y:idx`
    STRIP_ASSUME_TAC)) THEN
  REWRITE_TAC[beal_cal_taper] THEN
  EXISTS_TAC `tr_arith_fin_place_res_prime k (v:complex->bool)` THEN
  CONJ_TAC THENL
   [ASM_SMT_TAC[TR_ARITH_FIN_PLACE_RES_PRIME; PRIME_0];
    ALL_TAC] THEN
  (* The four eventual facts: the old fee, the weight of the place, the     *)
  (* degree, the length of the band                                         *)
  MP_TAC(SPEC_ALL BEAL_CAL_STATE_EVENTUALLY_OLD_FEE) THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(SPEC `tr_arith_place_weight k (INR(v:complex->bool))`
    BEAL_RATE_SMALL) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[TR_ARITH_PLACE_WEIGHT_POS; TR_ARITH_FIN_PLACE_PLACE_EQ];
    ALL_TAC] THEN
  REWRITE_TAC[IMP_IMP] THEN
  DISCH_THEN(MP_TAC o MATCH_MP BEAL_RATE_EVENTUALLY_AND) THEN
  MP_TAC(SPEC `extension_degree (subfield_generated (k:complex ring) {},k) I`
    BEAL_RATE_BIG_N) THEN
  REWRITE_TAC[IMP_IMP] THEN
  DISCH_THEN(MP_TAC o MATCH_MP BEAL_RATE_EVENTUALLY_AND) THEN
  MP_TAC(SPEC `beal_band_len (beal_spectral_input_band s)` BEAL_RATE_BIG_R) THEN
  REWRITE_TAC[IMP_IMP] THEN
  DISCH_THEN(MP_TAC o MATCH_MP BEAL_RATE_EVENTUALLY_AND) THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `g0:beal_rate` THEN
  MATCH_MP_TAC MONO_FORALL THEN X_GEN_TAC `g:beal_rate` THEN
  MATCH_MP_TAC MONO_IMP THEN REWRITE_TAC[] THEN STRIP_TAC THEN
  X_GEN_TAC `D:num` THEN STRIP_TAC THEN
  REPEAT GEN_TAC THEN
  STRIP_TAC THEN
  (* The residue prime divides the stage delta (BEAL_CAL_TAPER_AUX_RADICAL) *)
  SUBGOAL_THEN
   `ring_divides (ring_of_integers k)
      (ring_of_num (ring_of_integers k) (tr_arith_fin_place_res_prime k v))
      (beal_packet_stage_delta (beal_packet_stage (beal_cal_state_p st)))`
  ASSUME_TAC THENL
   [MP_TAC(SPEC_ALL BEAL_CAL_TAPER_AUX_RADICAL) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
    EXISTS_TAC `n:num` THEN CONJ_TAC THENL
     [ASM_SMT_TAC[BEAL_PACKET_STAGE_DELTA_INTEGER; BEAL_PACKET_STAGE;
        BEAL_CAL_STATE_PACKET];
      FIRST_X_ASSUM(MATCH_MP_TAC o MATCH_MP (REWRITE_RULE[IMP_CONJ_ALT]
        RING_DIVIDES_TRANS)) THEN
      ASM_SMT_TAC[divides; RING_OF_NUM_MUL; RING_DIVIDES_RMUL; RING_OF_NUM;
        RING_DIVIDES_REFL]];
    ALL_TAC] THEN
  (* The depths of the pure action stay in [0,H] (rates)                    *)
  SUBGOAL_THEN
   `!x i. x IN A /\ i IN beal_cal_letter (beal_spectral_input_m s)
          ==> &0 <= beal_cal_state_d st x +
                    beal_cal_act_h (beal_cal_act_pure k s U t) i /\
              beal_cal_state_d st x +
              beal_cal_act_h (beal_cal_act_pure k s U t) i <=
              beal_rate_r g (&500000)`
  ASSUME_TAC THENL
   [REPEAT GEN_TAC THEN STRIP_TAC THEN
    FIRST_ASSUM(MP_TAC o SPEC `x:idx` o
      MATCH_MP BEAL_CAL_STATE_REGULAR_D_BOUNDS) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `&0 <= beal_cal_act_h (beal_cal_act_pure k s U t) i /\
      beal_cal_act_h (beal_cal_act_pure k s U t) i <= beal_rate_r g (&12000)`
    STRIP_ASSUME_TAC THENL
     [UNDISCH_TAC `i IN beal_cal_letter (beal_spectral_input_m s)` THEN
      REWRITE_TAC[beal_cal_letter; beal_cal_coord; TR_BASIC_IN_IXSUM] THEN
      MP_TAC(SPECL [`g:beal_rate`; `&12000:int`] BEAL_RATE_R_POS) THEN
      STRIP_TAC THEN STRIP_TAC THEN
      ASM_REWRITE_TAC[BEAL_CAL_ACT_PURE_CLAUSES; TR_BASIC_IXCASE;
                      BEAL_CAL_PURE_H] THEN
      ASM_REAL_ARITH_TAC;
      ASM_SMT_TAC[BEAL_RATES_USE_TAPER_81_B]];
    ALL_TAC] THEN
  (* The cold estimate at H = beal_rate_r g (&500000) and N = D EXP 2       *)
  MP_TAC(INST [`beal_rate_r g (&500000)`,`H:real`; `D EXP 2`,`N:num`]
    (SPEC_ALL BEAL_CAL_TAPER_COLD)) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_CAL_STATE_REGULAR_TOP) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_CAL_STATE_REGULAR_Q_LO) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_CAL_STATE_REGULAR_ETA) THEN
  ASM_REWRITE_TAC[BEAL_RATE_R_POS; EXP_EQ_0] THEN ANTS_TAC THENL
   [ASM_SMT_TAC[BEAL_RATE_N_POS; BEAL_RATE_R_POS; DIVIDES_EXP];
    ALL_TAC] THEN
  (* The waste and the fee term are small (rates)                           *)
  MP_TAC(ISPECL
   [`g:beal_rate`; `beal_band_len (beal_spectral_input_band s)`;
    `beal_rate_r g (&200000)`;
    `beal_angle_eta (beal_packet_angle (beal_cal_state_p st))`;
    `tr_arith_place_weight k (INR(v:complex->bool))`;
    `beal_cal_state_kappa st *
     beal_wp_test_fee k
       (beal_packet_env (beal_cal_state_ix s A) (beal_cal_state_p st))
       (beal_cal_state_old_marks k s q A st) /
     beal_cal_state_denom q A st`;
    `extension_degree (subfield_generated (k:complex ring) {},k) I`;
    `q:num`] BEAL_RATES_USE_TAPER_86) THEN
  ASM_SMT_TAC[beal_cal_taper_gain; beal_cal_taper_waste]);;

type_invention_error := false;;
