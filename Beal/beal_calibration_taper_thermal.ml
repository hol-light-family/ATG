(* ========================================================================= *)
(* The thermal estimate of the taper: in a scaled model at the temperature   *)
(* H * kappa of the state, the test price of the old markers with the move   *)
(* taps and the reserve is at most the price of all markers with the move    *)
(* taps, plus the nominal reserve cost, minus the gain (the rebate of the    *)
(* taper jets minus the charge of the taper readings, conservatively).       *)
(*                                                                           *)
(*   beal_cal_taper_gain k s q A st H t   the gain                           *)
(*   BEAL_CAL_TAPER_TOTAL                 the account of charge against      *)
(*                                        rebate                             *)
(*   BEAL_CAL_TAPER_PACK_OF_LAWS          the taper pack of a state          *)
(*   BEAL_CAL_TAPER_THERMAL               the thermal estimate               *)
(*                                                                           *)
(* Encoding (that of Beal/beal_calibration_taper_reserve.ml and of           *)
(* beal_cal_taper).                                                          *)
(* - At the type complex. The scaled model is                                *)
(*   Z:(complex->B)#(I)net#(I->beal_lm)#(I->real)#(I->real) with             *)
(*   beal_sm_scaled_model k v (H * beal_cal_state_kappa st) Z; its test      *)
(*   price of a test T in the environment env is                             *)
(*   beal_sm_test_price k v (H * beal_cal_state_kappa st) Z env T.           *)
(* - beal_cal_taper_gain: the expectation over A is sum A f / &(CARD A); the *)
(*   degree of the field over Q is                                           *)
(*   &(extension_degree (subfield_generated k {},k) I). NOTE that the waste  *)
(*   of the gain is taken at the band of the INPUT                           *)
(*   (beal_spectral_input_band s); the proof of BEAL_CAL_TAPER_TOTAL uses    *)
(*   that the waste depends on the band only through its length and that the *)
(*   band of the state has the same length (BEAL_BAND_LEN_SCALE). The first  *)
(*   term of the gain is literally the term of beal_cal_taper.               *)
(* - The sums over the pairs of an element of A and an n < q are iterated    *)
(*   sums over A and {n | n < q}.                                            *)
(* - The jet laws of the model are not a hypothesis of                       *)
(*   BEAL_CAL_TAPER_THERMAL: every scaled model of a Galois field has        *)
(*   beal_jb_jet_api (BEAL_JETS_JETS of Beal/beal_jet_bounds_local_jets.ml,  *)
(*   which has a needs line below; no load cycle: no Calibration file is in  *)
(*   its closure). BEAL_CAL_TAPER_PACK_OF_LAWS is the pack with the explicit *)
(*   hypothesis beal_jb_jet_api k v (H * kappa) Z. Likewise                  *)
(*   BEAL_CAL_TAPER_THERMAL_OF_LAWS is the thermal estimate with that        *)
(*   hypothesis, proved from BEAL_CAL_TAPER_PACK_OF_LAWS,                    *)
(*   BEAL_CAL_TAPER_RESERVE_UB, BEAL_CAL_TAPER_TINT_UB, BEAL_CAL_TAPER_TOTAL *)
(*   and BEAL_SM_TEST_PRICE_LE_OF_UB; the reading laws of the estimate       *)
(*   (BEAL_PC_READ_UB_TRANS, _SUP_LEFT, _MONO, _WEAKEN) are the lemma        *)
(*   BEAL_CAL_TAPER_THERMAL_READ, over variables. The window laws of the     *)
(*   model are the hypothesis beal_sm_window_laws k v (H * kappa) Z.         *)
(* - BEAL_CAL_TAPER_TOTAL is proved from BEAL_CAL_TAPER_RAMP_ACCOUNT and     *)
(*   BEAL_CAL_STATE_SUM_J_DENOM; it needs FINITE A, ~(A = {}) and the state  *)
(*   only (kappa positive), not the input.                                   *)
(* - BEAL_CAL_TAPER_THERMAL has y IN ixnums 2; the place v is that of the    *)
(*   scaled model.                                                           *)
(* Inputs: Beal/beal_calibration_taper_reserve.ml                            *)
(* (BEAL_CAL_TAPER_RESERVE_UB; through it BEAL_CAL_TAPER_TINT_UB,            *)
(* BEAL_CAL_TAPER_RAMP_ACCOUNT, beal_sm_taper_pack, BEAL_JB_JET_API_TAPER,   *)
(* beal_cal_taper_aux), Beal/beal_window_price_standard.ml                   *)
(* (BEAL_SM_TEST_PRICE_LE_OF_UB), Beal/beal_jet_bounds_local_jets.ml         *)
(* (BEAL_JETS_JETS).                                                         *)
(* Arithmetic priority: real. Natural-number binders (q, N, n) annotated.    *)
(* ========================================================================= *)
(* Pruned for this repository: 6 of the 7 theorems of this file are kept.    *)

type_invention_error := false;;
needs "Beal/pbeal_prelude.ml";;
needs "Beal/beal_prelude.ml";;
needs "Beal/beal_calibration_taper_reserve.ml";;
needs "Beal/beal_window_price_standard.ml";;
needs "Beal/beal_jet_bounds_local_jets.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* The gain and the account of charge against rebate.                        *)
(* ------------------------------------------------------------------------- *)

(* The gain: total normalized rebate minus charge, conservatively            *)
let beal_cal_taper_gain = new_definition
 `beal_cal_taper_gain (k:complex ring) (s:beal_input) (q:num)
                      (A:idx->bool) (st:beal_cal_state) (H:real) (t:real) =
    &2 * &(extension_degree (subfield_generated k {},k) I) *
    beal_band_len (beal_spectral_input_band s) *
    (beal_cal_state_top st -
     sum A (\x. beal_cal_state_d st x) / &(CARD A) - t) -
    beal_cal_taper_waste (beal_packet_angle (beal_cal_state_p st))
      (beal_spectral_input_band s)
      (&(extension_degree (subfield_generated k {},k) I))
      H (beal_cal_state_top st) q`;;

let BEAL_CAL_TAPER_TOTAL = prove
 (`!k s (q:num) A st H t.
        FINITE A /\ ~(A = {}) /\ beal_cal_state k s q A st /\
        &0 < H /\ 0 < q /\ &0 <= beal_cal_state_top st
        ==> sum A
              (\j. sum {n:num | n < q}
                     (\n. beal_angle_omega
                            (beal_packet_angle (beal_cal_state_p st)) *
                          beal_cal_taper_charge q
                            (beal_packet_angle (beal_cal_state_p st))
                            (beal_cal_state_band s st)
                            (&(extension_degree
                                 (subfield_generated k {},k) I))
                            H (beal_cal_state_top st) n)) -
            sum A
              (\j. sum {n:num | n < q}
                     (\n. beal_angle_omega
                            (beal_packet_angle (beal_cal_state_p st)) *
                          beal_cal_taper_rebate q
                            (beal_packet_angle (beal_cal_state_p st))
                            (beal_cal_state_band s st)
                            (&(extension_degree
                                 (subfield_generated k {},k) I))
                            H (beal_cal_state_d st j + t) n)) <=
            beal_cal_state_denom q A st *
            --(beal_cal_taper_gain k s q A st H t)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_CAL_STATE_KAPPA_POS) THEN
  ABBREV_TAC
   `e = &(extension_degree (subfield_generated (k:complex ring) {},k) I)` THEN
  ABBREV_TAC `a = beal_packet_angle (beal_cal_state_p st)` THEN
  ABBREV_TAC `M = beal_cal_state_top st` THEN
  SUBGOAL_THEN
   `--(beal_cal_taper_gain k s q A st H t) =
    sum A (\x. beal_cal_taper_waste a (beal_cal_state_band s st) e H M q -
               &2 * e * beal_band_len (beal_cal_state_band s st) *
               (M - (beal_cal_state_d st x + t))) / &(CARD A)`
  SUBST1_TAC THENL
   [ASM_SIMP_TAC[beal_cal_taper_gain; beal_cal_state_band;
                 BEAL_BAND_LEN_SCALE; beal_cal_taper_waste; SUM_SUB;
                 SUM_LMUL; SUM_CONST; SUM_ADD] THEN
    SUBGOAL_THEN `~(&(CARD(A:idx->bool)) = &0)` MP_TAC THENL
     [ASM_SIMP_TAC[REAL_OF_NUM_EQ; CARD_EQ_0]; CONV_TAC REAL_FIELD];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`q:num`; `A:idx->bool`; `st:beal_cal_state`;
    `\x. beal_cal_taper_waste a (beal_cal_state_band s st) e H M q -
         &2 * e * beal_band_len (beal_cal_state_band s st) *
         (M - (beal_cal_state_d st x + t))`]
   BEAL_CAL_STATE_SUM_J_DENOM) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  ASM_SIMP_TAC[GSYM SUM_SUB; FINITE_NUMSEG_LT] THEN
  MATCH_MP_TAC SUM_LE THEN ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `j:idx` THEN DISCH_TAC THEN
  REWRITE_TAC[GSYM REAL_SUB_LDISTRIB; SUM_LMUL] THEN
  MATCH_MP_TAC REAL_LE_LMUL THEN
  SIMP_TAC[BEAL_ANGLE_OMEGA_POS; REAL_LT_IMP_LE; SUM_CONST; FINITE_NUMSEG_LT;
    CARD_NUMSEG_LT] THEN
  MATCH_MP_TAC BEAL_CAL_TAPER_RAMP_ACCOUNT THEN ASM_SMT_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The taper pack of a state and the thermal estimate.                       *)
(* ------------------------------------------------------------------------- *)

(* The taper pack with the jet laws of the model (beal_jb_jet_api) as a      *)
(* hypothesis (the form that does not need                                   *)
(* Beal/beal_jet_bounds_local_jets.ml)                                       *)
let BEAL_CAL_TAPER_PACK_OF_LAWS = prove
 (`!k v (Z:beal_sm_cx)
    s (q:num) A st H (N:num) y.
        beal_jb_jet_api k v (H * beal_cal_state_kappa st) Z /\
        beal_cal_state k s q A st /\
        &0 < H /\ beal_cal_taper_aux k s v y /\ ~(N = 0) /\
        (tr_arith_fin_place_res_prime k v EXP 2) divides N
        ==> ?J. beal_sm_taper_pack k v Z
                  (beal_packet_angle (beal_cal_state_p st))
                  (beal_cal_state_band s st) H N J`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_CAL_STATE_KAPPA_POS) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP BEAL_CAL_STATE_BAND) THEN
  FIRST_ASSUM(MATCH_MP_TAC o MATCH_MP BEAL_JB_JET_API_TAPER) THEN
  ASM_SIMP_TAC[REAL_LT_MUL] THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_CAL_TAPER_AUX_UNRAM) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_CAL_TAPER_AUX_SIMPLE) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_CAL_TAPER_AUX_LARGE) THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [ONCE_REWRITE_TAC[REAL_ARITH `p * k * l:real = k * p * l`] THEN
    ASM_SIMP_TAC[REAL_LE_LMUL_EQ];
    ASM_SMT_TAC[REAL_MUL_ASSOC; REAL_LE_LMUL]]);;

(* The readings of the thermal estimate, over variables: from the bound of   *)
(* the reserve Rr over the taps Rt and a reading Tn, and the bound of Tn     *)
(* over the new marks Rn, the bound of old marks, taps and reserve over old  *)
(* marks, new marks and taps (BEAL_PC_READ_UB_TRANS, _UB_SUP_LEFT, _UB_MONO, *)
(* _UB_WEAKEN)                                                               *)
let BEAL_CAL_TAPER_THERMAL_READ = prove
 (`!(L:beal_series) A Ro Rn Rt Rr Tn c1 c2 c.
        beal_pc_read_ub L A Rr (beal_pc_read_sup Rt Tn) (\z. c1) /\
        beal_pc_read_ub L A Tn Rn (\z. c2)
        ==> beal_pc_series L /\ lib_ultrafilter (FST L) /\
            beal_pc_read L A Ro /\ beal_pc_read L A Rn /\
            beal_pc_read L A Rt /\ beal_pc_read L A Rr /\
            beal_pc_read L A Tn /\ c1 + c2 <= c
            ==> beal_pc_read_ub L A
                  (beal_pc_read_sup (beal_pc_read_sup Ro Rt) Rr)
                  (beal_pc_read_sup (beal_pc_read_sup Ro Rn) Rt)
                  (\z. c)`,
  REPEAT STRIP_TAC THEN
  MATCH_MP_TAC BEAL_PC_READ_UB_WEAKEN THEN EXISTS_TAC `\z:I. c1 + c2:real` THEN
  ASM_SIMP_TAC[BEAL_ASYM_CONST_LE] THEN
  MATCH_MP_TAC BEAL_PC_READ_UB_MONO THEN
  MAP_EVERY EXISTS_TAC
   [`beal_pc_read_sup (beal_pc_read_sup Ro Rt) (Rr:beal_probe)`;
    `beal_pc_read_sup (beal_pc_read_sup Ro Rt)
       (beal_pc_read_sup Rt (Rn:beal_probe))`] THEN
  ASM_SIMP_TAC[BEAL_PC_READ_LE_REFL; BEAL_PC_READ_SUP] THEN CONJ_TAC THENL
   [ALL_TAC;
    REWRITE_TAC[beal_pc_read_le; beal_pc_read_sup] THEN MESON_TAC[]] THEN
  MATCH_MP_TAC BEAL_PC_READ_UB_SUP_LEFT THEN
  ASM_SIMP_TAC[BEAL_PC_READ_SUP] THEN
  MATCH_MP_TAC(REWRITE_RULE[] (ISPECL
   [`L:beal_series`; `A:I->beal_env`; `Rr:beal_probe`;
    `beal_pc_read_sup Rt (Tn:beal_probe)`;
    `beal_pc_read_sup Rt (Rn:beal_probe)`; `\z:I. c1:real`; `\z:I. c2:real`]
   BEAL_PC_READ_UB_TRANS)) THEN
  ASM_SMT_TAC[BEAL_PC_READ_UB_SUP_LEFT]);;

(* The thermal estimate with the jet laws of the model (beal_jb_jet_api) as  *)
(* a hypothesis                                                              *)
let BEAL_CAL_TAPER_THERMAL_OF_LAWS = prove
 (`!k emb v (Z:beal_sm_cx)
    s (q:num) A st H (N:num) y U t.
        beal_spectral_field k /\ beal_spectral_input k emb s /\
        galois_extension (subfield_generated k {},k) I /\
        FINITE A /\ ~(A = {}) /\ beal_cal_state k s q A st /\
        beal_sm_scaled_model k v (H * beal_cal_state_kappa st) Z /\
        beal_sm_window_laws k v (H * beal_cal_state_kappa st) Z /\
        beal_jb_jet_api k v (H * beal_cal_state_kappa st) Z /\
        &0 < H /\ 0 < q /\ &0 <= beal_cal_state_top st /\
        y IN ixnums 2 /\ beal_cal_taper_aux k s v y /\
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
        ==> beal_sm_test_price k v (H * beal_cal_state_kappa st) Z
              (beal_packet_env (beal_cal_state_ix s A) (beal_cal_state_p st))
              (beal_wp_test_add
                 (beal_wp_test_add
                    (beal_cal_state_old_marks k s q A st)
                    (beal_cal_state_taps k s q A st
                       (beal_cal_act_pure k s U t)))
                 (beal_cal_state_reserve k s q A st
                    (beal_cal_act_pure k s U t) N H)) <=
            beal_sm_test_price k v (H * beal_cal_state_kappa st) Z
              (beal_packet_env (beal_cal_state_ix s A) (beal_cal_state_p st))
              (beal_wp_test_add
                 (beal_cal_state_marks k s q A st)
                 (beal_cal_state_taps k s q A st
                    (beal_cal_act_pure k s U t))) +
            beal_cal_state_denom q A st *
            (beal_cal_state_res_cost k s A st
               (beal_cal_act_pure k s U t) N H -
             beal_cal_taper_gain k s q A st H t)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPEC_ALL BEAL_CAL_STATE_ENV_FINITE) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_SM_SERIES) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_SM_UU) THEN
  MATCH_MP_TAC BEAL_SM_TEST_PRICE_LE_OF_UB THEN
  ASM_SIMP_TAC[BEAL_WP_TEST_ADD; beal_cal_state_marks; BEAL_CAL_STATE_OLD_MARKS;
    BEAL_CAL_STATE_NEW_MARKS; BEAL_CAL_STATE_TAPS; BEAL_CAL_STATE_RESERVE;
    BEAL_WP_TEST_READ_ADD] THEN
  (* the account of charge against rebate, the taper pack, the bound of the  *)
  (* tint over the new marks and of the reserve over the taps and the tint   *)
  MP_TAC(SPEC_ALL BEAL_CAL_TAPER_PACK_OF_LAWS) THEN
  ASM_SIMP_TAC[] THEN
  DISCH_THEN(X_CHOOSE_TAC
   `J:(complex->complex)->real->real->
      beal_sm_world->
      beal_sm_value->bool`) THEN
  MP_TAC(INST [`H * beal_cal_state_kappa st`,`kappa:real`]
    (SPEC_ALL BEAL_CAL_TAPER_TINT_UB)) THEN
  MP_TAC(INST [`H * beal_cal_state_kappa st`,`kappa:real`]
    (SPEC_ALL BEAL_CAL_TAPER_RESERVE_UB)) THEN
  ASM_SIMP_TAC[IMP_IMP] THEN
  DISCH_THEN(MATCH_MP_TAC o MATCH_MP BEAL_CAL_TAPER_THERMAL_READ) THEN
  ASM_SMT_TAC[BEAL_SM_SERIES_U; BEAL_WP_TEST_READ; BEAL_CAL_TAPER_TINT;
    BEAL_CAL_STATE_OLD_MARKS; BEAL_CAL_STATE_NEW_MARKS; BEAL_CAL_STATE_TAPS;
    BEAL_CAL_STATE_RESERVE; BEAL_CAL_TAPER_TOTAL]);;

(* The thermal estimate (the window laws of the model are a hypothesis; from *)
(* BEAL_CAL_TAPER_THERMAL_OF_LAWS and the law BEAL_JETS_JETS)                *)
let BEAL_CAL_TAPER_THERMAL = prove
 (`!k emb v (Z:beal_sm_cx)
    s (q:num) A st H (N:num) y U t.
        beal_spectral_field k /\ beal_spectral_input k emb s /\
        galois_extension (subfield_generated k {},k) I /\
        FINITE A /\ ~(A = {}) /\ beal_cal_state k s q A st /\
        beal_sm_scaled_model k v (H * beal_cal_state_kappa st) Z /\
        beal_sm_window_laws k v (H * beal_cal_state_kappa st) Z /\
        &0 < H /\ 0 < q /\ &0 <= beal_cal_state_top st /\
        y IN ixnums 2 /\ beal_cal_taper_aux k s v y /\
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
        ==> beal_sm_test_price k v (H * beal_cal_state_kappa st) Z
              (beal_packet_env (beal_cal_state_ix s A) (beal_cal_state_p st))
              (beal_wp_test_add
                 (beal_wp_test_add
                    (beal_cal_state_old_marks k s q A st)
                    (beal_cal_state_taps k s q A st
                       (beal_cal_act_pure k s U t)))
                 (beal_cal_state_reserve k s q A st
                    (beal_cal_act_pure k s U t) N H)) <=
            beal_sm_test_price k v (H * beal_cal_state_kappa st) Z
              (beal_packet_env (beal_cal_state_ix s A) (beal_cal_state_p st))
              (beal_wp_test_add
                 (beal_cal_state_marks k s q A st)
                 (beal_cal_state_taps k s q A st
                    (beal_cal_act_pure k s U t))) +
            beal_cal_state_denom q A st *
            (beal_cal_state_res_cost k s A st
               (beal_cal_act_pure k s U t) N H -
             beal_cal_taper_gain k s q A st H t)`,
  ASM_SMT_TAC[BEAL_CAL_TAPER_THERMAL_OF_LAWS; BEAL_JETS_JETS]);;

type_invention_error := false;;
