(* ========================================================================= *)
(* The end theorem of the calibration (the files Beal/beal_calibration_..,   *)
(* prefix beal_cal_): for every input s of the spectral inequality over a    *)
(* Galois number field and every pricing system P, the cold price of the     *)
(* system is calibrated (BEAL_CAL_CALIBRATE). It is what                     *)
(* Beal/beal_spectral_bound_inequality.ml takes from the calibration.        *)
(*                                                                           *)
(* The file has no definition; beal_cal_calibrated is the constant of        *)
(* Beal/beal_calibration_calibrated.ml.                                      *)
(*                                                                           *)
(* Encoding.                                                                 *)
(* - At the type complex: k:complex ring, s:beal_input with                  *)
(*   beal_spectral_field k /\ beal_spectral_input k emb s (the standing      *)
(*   hypotheses of every statement with an input); that the field is Galois  *)
(*   is galois_extension (subfield_generated k {},k) I; the pricing system   *)
(*   is P with beal_wp_system (:B) (:I) k P (not annotated: the abbreviation *)
(*   has the type variable K; its type is fixed by k); its cold price is     *)
(*   beal_wp_system_c P. The statement is polymorphic in the phantom types   *)
(*   B, I of the scaled models of the system: it applies to the system of    *)
(*   BEAL_WP_FROM_INPUTS by MATCH_MP.                                        *)
(* - The proof cites no theorem of Beal/beal_cone.ml,                        *)
(*   Beal/beal_bose_existence.ml, Beal/beal_profile_existence.ml,            *)
(*   Beal/beal_jet_bounds_local_jets.ml, Beal/beal_degree_segre.ml: their    *)
(*   laws enter through the cited statements only. The needs lines for       *)
(*   these files are there all the same (the first four are already in the   *)
(*   load closure of Beal/beal_calibration_taper.ml).                        *)
(* The proof: BEAL_CAL_TREE_CALIBRATE (Beal/beal_calibration_tree_select.ml) *)
(* applied to                                                                *)
(*   BEAL_WIDTH_OF_SATURATED with BEAL_SEGRE_SATURATED (at v = the base      *)
(*       place of the system and kappa = &0),                                *)
(*   BEAL_CAL_SWEEP_UPPER, BEAL_CAL_MOVES_API, BEAL_CAL_POLAR,               *)
(*   BEAL_CAL_TAPER.                                                         *)
(* Every one of the five end statements has the form that                    *)
(* BEAL_CAL_TREE_CALIBRATE needs (no reshaping step in the proof).           *)
(* Inputs: Beal/beal_window_price_system.ml,                                 *)
(* Beal/beal_calibration_calibrated.ml, Beal/beal_cone_costs.ml,             *)
(* Beal/beal_bose.ml, Beal/beal_profile_rules.ml,                            *)
(* Beal/beal_jet_bounds_jet_laws.ml, Beal/beal_calibration_tree_select.ml,   *)
(* Beal/beal_calibration_move_costs_b.ml (and through it                     *)
(* Beal/beal_calibration_move_costs.ml),                                     *)
(* Beal/beal_calibration_polar_proof.ml, Beal/beal_calibration_sweep.ml,     *)
(* Beal/beal_calibration_taper.ml, Beal/beal_width_result.ml,                *)
(* Beal/beal_segre.ml, Beal/beal_degree_segre.ml.                            *)
(* Arithmetic priority: real.                                                *)
(* ========================================================================= *)

type_invention_error := false;;
needs "Beal/pbeal_prelude.ml";;
needs "Beal/beal_prelude.ml";;
needs "Beal/beal_window_price_system.ml";;
needs "Beal/beal_calibration_calibrated.ml";;
needs "Beal/beal_cone_costs.ml";;
needs "Beal/beal_bose.ml";;
needs "Beal/beal_profile_rules.ml";;
needs "Beal/beal_jet_bounds_jet_laws.ml";;
needs "Beal/beal_calibration_tree_select.ml";;
needs "Beal/beal_calibration_move_costs_b.ml";;
needs "Beal/beal_calibration_polar_proof.ml";;
needs "Beal/beal_calibration_sweep.ml";;
needs "Beal/beal_calibration_taper.ml";;
needs "Beal/beal_width_result.ml";;
needs "Beal/beal_segre.ml";;
needs "Beal/beal_degree_segre.ml";;
needs "Beal/beal_cone.ml";;
needs "Beal/beal_bose_existence.ml";;
needs "Beal/beal_profile_existence.ml";;
needs "Beal/beal_jet_bounds_local_jets.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* The end theorem of the calibration.                                       *)
(* ------------------------------------------------------------------------- *)

let BEAL_CAL_CALIBRATE = prove
 (`!k emb s P.
        beal_spectral_field k /\ beal_spectral_input k emb s /\
        galois_extension (subfield_generated k {},k) I /\
        beal_wp_system (:B) (:I) k P
        ==> beal_cal_calibrated k s (beal_wp_system_c P)`,
  ASM_SIMP_TAC[BEAL_CAL_TREE_CALIBRATE; BEAL_WIDTH_OF_SATURATED;
    BEAL_SEGRE_SATURATED; BEAL_CAL_SWEEP_UPPER; BEAL_CAL_MOVES_API;
    BEAL_CAL_POLAR; BEAL_CAL_TAPER]);;

type_invention_error := false;;
