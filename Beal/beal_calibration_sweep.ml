(* ========================================================================= *)
(* The cold sweep bound (BEAL_CAL_SWEEP_UPPER): for the cold price of a      *)
(* pricing system the inequality beal_cal_sweep_upper of                     *)
(* Beal/beal_calibration_sweep_definitions.ml holds for all large rates. It  *)
(* is the reduction of Beal/beal_calibration_sweep_reduction.ml applied to   *)
(* the noise estimate (from the sweep entropy of the sector taps) and to the *)
(* tag estimate.                                                             *)
(*                                                                           *)
(* Encoding (that of Beal/beal_calibration_sweep_reduction.ml).              *)
(* - Generic in the field: k:K ring. The system is P with                    *)
(*   beal_wp_system (:B) (:I) k P (it contains number_field k); its cold     *)
(*   price is beal_wp_system_c P; for all large rates is ?g0. !g.            *)
(*   beal_rate_le g0 g ==> ..; that the field is Galois over the rationals   *)
(*   is galois_extension (subfield_generated k {},k) I.                      *)
(* - The phantom types: the statement is polymorphic in the types B, I of    *)
(*   the scaled models of the system. The reduction takes the noise estimate *)
(*   at the series of the scaled models, (:B) (:beal_sm_iota), and the tag   *)
(*   estimate at (:B) (:I); BEAL_CAL_SWEEP_DATA_NOISE_ESTIMATE and           *)
(*   BEAL_STAP_SWEEP_ENTROPY are polymorphic in their two phantom types, so  *)
(*   MATCH_MP_TAC instantiates them.                                         *)
(* - The laws of the profiles and of the jets are not hypotheses of the      *)
(*   statement. They enter only through the tag estimate                     *)
(*   BEAL_CAL_SWEEP_DATA_TAG_ESTIMATE of Beal/beal_calibration_sweep_tag.ml  *)
(*   (closed there by the laws): the proof below cites no law. The law files *)
(*   Beal/beal_profile_existence.ml and Beal/beal_jet_bounds_local_jets.ml   *)
(*   have needs lines here (both are already in the closure of               *)
(*   Beal/beal_calibration_sweep_tag.ml).                                    *)
(* Inputs: Beal/beal_calibration_sweep_definitions.ml                        *)
(* (beal_cal_sweep_upper), Beal/beal_window_price_system.ml (systems),       *)
(* Beal/beal_profile_rules.ml, Beal/beal_jet_bounds_jet_laws.ml,             *)
(* Beal/beal_calibration_sweep_tag.ml (BEAL_CAL_SWEEP_DATA_TAG_ESTIMATE;     *)
(* through it BEAL_CAL_SWEEP_DATA_SWEEP_UPPER_OF_ESTIMATES of                *)
(* Beal/beal_calibration_sweep_reduction.ml),                                *)
(* Beal/beal_calibration_sweep_noise.ml                                      *)
(* (BEAL_CAL_SWEEP_DATA_NOISE_ESTIMATE), Beal/beal_sector_tap_sweep.ml       *)
(* (BEAL_STAP_SWEEP_ENTROPY).                                                *)
(* Arithmetic priority: real.                                                *)
(* ========================================================================= *)

type_invention_error := false;;
needs "Beal/pbeal_prelude.ml";;
needs "Beal/beal_prelude.ml";;
needs "Beal/beal_calibration_sweep_definitions.ml";;
needs "Beal/beal_window_price_system.ml";;
needs "Beal/beal_profile_rules.ml";;
needs "Beal/beal_jet_bounds_jet_laws.ml";;
needs "Beal/beal_calibration_sweep_tag.ml";;
needs "Beal/beal_calibration_sweep_noise.ml";;
needs "Beal/beal_sector_tap_sweep.ml";;
needs "Beal/beal_profile_existence.ml";;
needs "Beal/beal_jet_bounds_local_jets.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* The cold sweep bound of a pricing system.                                 *)
(* ------------------------------------------------------------------------- *)

let BEAL_CAL_SWEEP_UPPER = prove
 (`!(k:K ring) P.
        galois_extension (subfield_generated k {},k) I /\
        beal_wp_system (:B) (:I) k P
        ==> ?g0. !g. beal_rate_le g0 g
                     ==> beal_cal_sweep_upper k g (beal_wp_system_c P)`,
  ASM_SMT_TAC[BEAL_WP_SYSTEM_NUMBER_FIELD;
    BEAL_CAL_SWEEP_DATA_SWEEP_UPPER_OF_ESTIMATES;
    BEAL_CAL_SWEEP_DATA_NOISE_ESTIMATE; BEAL_STAP_SWEEP_ENTROPY;
    BEAL_CAL_SWEEP_DATA_TAG_ESTIMATE]);;

type_invention_error := false;;
