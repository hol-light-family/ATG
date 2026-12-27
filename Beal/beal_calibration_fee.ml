(* ========================================================================= *)
(* For all large rates: the normalized fee of the old markers of a regular   *)
(* state is negligible (BEAL_CAL_STATE_EVENTUALLY_OLD_FEE), and the          *)
(* normalized fee of all markers is at most the nominal fee of the new       *)
(* markers plus a negligible error (BEAL_CAL_STATE_EVENTUALLY_FEE).          *)
(*                                                                           *)
(* Encoding (see Beal/beal_calibration_state.ml,                             *)
(* Beal/beal_calibration_marker_bounds.ml).                                  *)
(* - At the type complex: k:complex ring with beal_spectral_field k and      *)
(*   s:beal_input with beal_spectral_input k emb s. For all large rates g    *)
(*   is ?g0. !g. beal_rate_le g0 g ==> ..; under it the quantifier over all  *)
(*   finite nonempty index sets A and all states is !q A st e with FINITE A, *)
(*   ~(A = {}) and beal_cal_state k s q A st.                                *)
(* - The fee of a test tt on the environment of the state is                 *)
(*   beal_wp_test_fee k (beal_packet_env (beal_cal_state_ix s A)             *)
(*   (beal_cal_state_p st)) tt; the left sides kappa * fee / denom are       *)
(*   written as in BEAL_CAL_STATE_REGULAR_FEE_OLD_LE, _REGULAR_FEE_NEW_LE of *)
(*   Beal/beal_calibration_marker_bounds.ml, so that the proofs go by        *)
(*   transitivity with these. The log root discriminant of the field is      *)
(*   beal_log_root_disc k; theta is beal_spectral_theta; the degree of the   *)
(*   field is extension_degree (subfield_generated k {},k) I; that it is     *)
(*   Galois is galois_extension (subfield_generated k {},k) I.               *)
(* - The two proofs end with a goal about rates: these goals are the         *)
(*   theorems BEAL_RATES_USE_FEE_25 and BEAL_RATES_USE_FEE_44 of             *)
(*   Beal/beal_rate_tactic.ml, proved there by BEAL_RATES_TAC.               *)
(* Inputs: Beal/beal_calibration_marker_bounds.ml                            *)
(* (BEAL_CAL_STATE_REGULAR_FEE_OLD_LE, _REGULAR_FEE_NEW_LE,                  *)
(* BEAL_ANGLE_LEAF_WIDTH_SUB; with it the state bounds                       *)
(* BEAL_CAL_STATE_H_NONNEG, _REGULAR_H_LE, _REGULAR_ETA,                     *)
(* _REGULAR_AVG_WIDTH_LE), Beal/beal_rate_tactic.ml.                         *)
(* Arithmetic priority: real.                                                *)
(* ========================================================================= *)

type_invention_error := false;;
needs "Beal/pbeal_prelude.ml";;
needs "Beal/beal_prelude.ml";;
needs "Beal/beal_calibration_marker_bounds.ml";;
needs "Beal/beal_rate_tactic.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

let BEAL_CAL_STATE_EVENTUALLY_OLD_FEE = prove
 (`!k emb s.
        beal_spectral_field k /\ beal_spectral_input k emb s
        ==> ?g0. !g. beal_rate_le g0 g
              ==> !(q:num) A st e.
                    FINITE A /\ ~(A = {}) /\ beal_cal_state k s q A st /\
                    beal_cal_state_regular k s q A st g e /\ e <= &1
                    ==> beal_cal_state_kappa st *
                        beal_wp_test_fee k
                          (beal_packet_env (beal_cal_state_ix s A)
                                           (beal_cal_state_p st))
                          (beal_cal_state_old_marks k s q A st) /
                        beal_cal_state_denom q A st <=
                        beal_rate_r g (-- &10000000)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`\g. CARD (beal_cal_letter (beal_spectral_input_m s)) <= beal_rate_n g 1`;
    `\g. beal_log_root_disc (k:complex ring) <= beal_rate_r g (&1) /\
         beal_spectral_theta (beal_spectral_input_band s) <=
         beal_rate_r g (&1)`] BEAL_RATE_EVENTUALLY_AND) THEN
  REWRITE_TAC[] THEN ANTS_TAC THENL
   [ASM_SMT_TAC[BEAL_RATE_BIG_N; BEAL_RATE_BIG_R];
    ALL_TAC] THEN
  ASM_SMT_TAC[BEAL_CAL_STATE_REGULAR_FEE_OLD_LE;
    BEAL_RATES_USE_FEE_25; BEAL_CAL_STATE_H_NONNEG;
    BEAL_CAL_STATE_REGULAR_H_LE]);;

let BEAL_CAL_STATE_EVENTUALLY_FEE = prove
 (`!k emb s.
        beal_spectral_field k /\ beal_spectral_input k emb s /\
        galois_extension (subfield_generated k {},k) I
        ==> ?g0. !g. beal_rate_le g0 g
              ==> !(q:num) A st e.
                    FINITE A /\ ~(A = {}) /\ beal_cal_state k s q A st /\
                    beal_cal_state_regular k s q A st g e /\ e <= &1
                    ==> beal_cal_state_kappa st *
                        beal_wp_test_fee k
                          (beal_packet_env (beal_cal_state_ix s A)
                                           (beal_cal_state_p st))
                          (beal_cal_state_marks k s q A st) /
                        beal_cal_state_denom q A st <=
                        &4 * &(extension_degree (subfield_generated k {},k) I) *
                        beal_band_width (beal_spectral_input_band s) *
                        (beal_cal_state_width k q A st +
                         (beal_log_root_disc k / &2 +
                          beal_spectral_theta (beal_spectral_input_band s) +
                          e)) +
                        beal_rate_r g (-- &9000000)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPEC_ALL BEAL_CAL_STATE_EVENTUALLY_OLD_FEE) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SPEC
   `\g. (extension_degree (subfield_generated (k:complex ring) {},k) I <=
          beal_rate_n g 1 /\
          beal_rate_r g (-- &1) <=
          beal_band_lo (beal_spectral_input_band s)) /\
         beal_log_root_disc k <= beal_rate_r g (&1) /\
         beal_spectral_theta (beal_spectral_input_band s) <=
         beal_rate_r g (&1)` o
    MATCH_MP (ONCE_REWRITE_RULE[IMP_CONJ] BEAL_RATE_EVENTUALLY_AND)) THEN
  REWRITE_TAC[] THEN ANTS_TAC THENL
   [ASM_SIMP_TAC[BEAL_RATE_EVENTUALLY_AND; BEAL_RATE_BIG_N; BEAL_RATE_BIG_R;
      BEAL_RATE_SMALL; BEAL_BAND_POS];
    ALL_TAC] THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `g0:beal_rate` THEN
  MATCH_MP_TAC MONO_FORALL THEN X_GEN_TAC `g:beal_rate` THEN
  DISCH_THEN(fun th -> DISCH_TAC THEN MP_TAC th) THEN ASM_REWRITE_TAC[] THEN
  STRIP_TAC THEN REPEAT STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPECL
   [`q:num`; `A:idx->bool`; `st:beal_cal_state`; `e:real`]) THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(SPEC_ALL BEAL_CAL_STATE_REGULAR_FEE_NEW_LE) THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL
   [`g:beal_rate`;
    `beal_band_width
       (beal_angle_leaf (beal_packet_angle (beal_cal_state_p st))
                        (beal_spectral_input_band s))`;
    `beal_band_width (beal_spectral_input_band s)`;
    `beal_angle_eta (beal_packet_angle (beal_cal_state_p st))`;
    `beal_band_lo (beal_spectral_input_band s)`;
    `beal_cal_state_width k q A st`;
    `beal_log_root_disc (k:complex ring)`;
    `beal_spectral_theta (beal_spectral_input_band s)`; `e:real`;
    `extension_degree (subfield_generated (k:complex ring) {},k) I`]
   BEAL_RATES_USE_FEE_44) THEN
  ASM_SMT_TAC[BEAL_ANGLE_LEAF_WIDTH_SUB; BEAL_CAL_STATE_REGULAR_ETA;
    BEAL_CAL_STATE_REGULAR_AVG_WIDTH_LE; beal_cal_state_marks;
    BEAL_WP_TEST_FEE_ADD; BEAL_WP_TEST_MULTISET; BEAL_CAL_STATE_OLD_MARKS;
    BEAL_CAL_STATE_NEW_MARKS]);;

type_invention_error := false;;
