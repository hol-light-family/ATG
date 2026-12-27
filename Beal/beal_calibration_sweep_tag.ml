(* ========================================================================= *)
(* The tag estimate of the sweep: in a scaled model at an unramified sweep   *)
(* prime the jets of a sweep pack in the slots of the rebates, with the      *)
(* reading of the markers of the sweep datum, are a valid tagging scheme on  *)
(* the tile noise: the markers cost little over the basal tap                *)
(* (BEAL_CAL_SWEEP_DATA_MARKER_BOUND), they supply the tags                  *)
(* (BEAL_PACKET_FEEDS_OUT and the supply of the pack), and the tags of the   *)
(* labels at a letter are jointly saturated on a fresh tile                  *)
(* (BEAL_CAL_SWEEP_DATA_JOINT).                                              *)
(*                                                                           *)
(*   beal_cal_sweep_data_pack_tags k v kappa Z q A sd r                      *)
(*                                     the tags of a sweep pack r            *)
(*   BEAL_CAL_SWEEP_DATA_TAGS_VALID    the tags of a pack are a valid        *)
(*                                     tagging scheme                        *)
(*   BEAL_CAL_SWEEP_DATA_TAG_ESTIMATE  the tag estimate holds                *)
(* (beal_cal_sweep_data_tags is the validity predicate of a tagging scheme,  *)
(* of Beal/beal_calibration_sweep_protocol.ml; the constant of this file is  *)
(* beal_cal_sweep_data_pack_tags, the tags of a sweep pack. The estimate     *)
(* beal_cal_sweep_data_tag_estimate (:B) (:I) k g is defined in              *)
(* Beal/beal_calibration_sweep_reduction.ml.)                                *)
(*                                                                           *)
(* Encoding (that of Beal/beal_calibration_sweep_protocol.ml,                *)
(* Beal/beal_calibration_sweep_instantiate.ml,                               *)
(* Beal/beal_calibration_sweep_reduction.ml and                              *)
(* Beal/beal_jet_bounds_jet_laws.ml).                                        *)
(* - Generic in the field: k:K ring, sd:beal_cal_sweep_data on A, J; the     *)
(*   scaled model is Z:beal_sm with beal_sm_scaled_model k v kappa Z;        *)
(*   readings and probes are those of beal_sm_series Z, asymptotic equations *)
(*   are beal_asym_eq (beal_sm_uu Z) (= FST (beal_sm_series Z):              *)
(*   BEAL_SM_SERIES_U).                                                      *)
(* - A sweep pack is a pair r = (N,jet) with beal_sm_sweep_pack k v Z        *)
(*   (beal_angle_cut (angle)) (beal_cal_sweep_data_span g) (beal_rate_r g    *)
(*   (&12000)) r (Beal/beal_jet_bounds_jet_laws.ml).                         *)
(* - The tags of a pack r are the triple (markers,N,probe) of a tagging      *)
(*   scheme: markers = the reading of the markers of the datum, N =          *)
(*   beal_sm_sweep_pack_n r, probe j d = beal_sm_sweep_pack_jet r (slot of   *)
(*   the rebate j) d (BEAL_CAL_SWEEP_DATA_PACK_TAGS_CLAUSES). Their type is  *)
(*   not annotated (the abbreviation beal_cal_sweep_data_tags is over the    *)
(*   type variables A, I of a general series; here the series is that of     *)
(*   the scaled model).                                                      *)
(* - The proof of BEAL_CAL_SWEEP_DATA_JOINT applies                          *)
(*   BEAL_SM_SWEEP_PACK_JOINT at ss = IMAGE (\j. slot of the rebate j)       *)
(*   (labels J sd a) and y = the play of the tile (BEAL_STAP_MOD_REP_CLASS   *)
(*   for the lift).                                                          *)
(* - The noise is beal_cal_sweep_data_tile k v, whose alphabet is            *)
(*   ring_carrier (beal_sm_sweep_tile k v)                                   *)
(*   (BEAL_CAL_SWEEP_DATA_TILE_CLAUSES); the validity of a tagging scheme is *)
(*   beal_cal_sweep_data_tags_valid (series) k q A J sd (tile) t H; the      *)
(*   bound of the markers is stated with beal_pc_read_bound.                 *)
(* - The window laws and the jet laws are theorems, not hypotheses of        *)
(*   BEAL_CAL_SWEEP_DATA_TAG_ESTIMATE: BEAL_PROFILES_LAWS of                 *)
(*   Beal/beal_profile_existence.ml gives beal_sm_window_laws k v kappa Z,   *)
(*   the hypothesis of BEAL_CAL_SWEEP_DATA_MARKER_BOUND, at each scaled      *)
(*   model; BEAL_JETS_JETS of Beal/beal_jet_bounds_local_jets.ml gives       *)
(*   beal_jb_jet_api k v kappa Z (k Galois).                                 *)
(*   BEAL_CAL_SWEEP_DATA_TAG_ESTIMATE_OF_LAWS is the estimate with the       *)
(*   explicit hypothesis that every scaled model at k has beal_jb_jet_api,   *)
(*   proved from BEAL_CAL_SWEEP_DATA_TAGS_VALID, _MARKER_BOUND,              *)
(*   BEAL_PROFILES_LAWS and BEAL_JB_JET_API_SWEEP;                           *)
(*   BEAL_CAL_SWEEP_DATA_TAG_ESTIMATE follows from it and BEAL_JETS_JETS.    *)
(* - BEAL_CAL_SWEEP_DATA_JOINT has a IN A; it, _TAGS_VALID and _MARKER_BOUND *)
(*   have the typing of the datum (FINITE A, FINITE J, beal_cal_sweep_data   *)
(*   k q A J sd) and the scaled model.                                       *)
(* - BEAL_CAL_SWEEP_DATA_JOINT is proved from the joint condition of the     *)
(*   pack at the image of the labels under \j. slot of the rebate j          *)
(*   and the play of the tile (the lift property is BEAL_STAP_MOD_REP,       *)
(*   BEAL_STAP_MOD_MAP_REP with the basis of BEAL_CAL_SWEEP_BASIS; the sum   *)
(*   and the sup over the image by SUM_IMAGE and FORALL_IN_IMAGE;            *)
(*   BEAL_CAL_SWEEP_DATA_VALID_SLOT_INJECTIVE, _SLOT_LE, _SLOT_DISJOINT,     *)
(*   _BASE).                                                                 *)
(* - BEAL_CAL_SWEEP_DATA_TAGS_VALID is proved condition by condition:        *)
(*   markers from the hypothesis; supply from BEAL_PACKET_SEES_MARKERS,      *)
(*   BEAL_CAL_SWEEP_DATA_VALID_SLOTS_EQ, BEAL_PACKET_FEEDS_OUT (4 * d <= top *)
(*   by BEAL_CAL_SWEEP_DATA_VALID_SPACIOUS) and the supply of the pack;      *)
(*   joint from BEAL_CAL_SWEEP_DATA_JOINT; defect, ceil, stable from the     *)
(*   conditions of the pack (BEAL_ANGLE_CUT_J, BEAL_ANGLE_MASS_MID).         *)
(* - BEAL_CAL_SWEEP_DATA_MARKER_BOUND is proved by BEAL_PC_READ_UB_BOUND of  *)
(*   BEAL_PC_READ_UB_MONO with BEAL_PACKET_READ_MARKERS_LE_TAP at the base   *)
(*   depth; the relation beal_pc_read_ub between the readings of the markers *)
(*   at top and at base from BEAL_CAL_SWEEP_DATA_VALID_MARKERS_EQ,           *)
(*   BEAL_WP_TEST_READ_SUM, BEAL_PC_READ_UB_FINSET_SUP twice and             *)
(*   BEAL_PACKET_READ_MARKER_UB (BEAL_CAL_SWEEP_DATA_VALID_BASE_LE_TOP).     *)
(* - BEAL_CAL_SWEEP_DATA_TAG_ESTIMATE keeps number_field k although the      *)
(*   scaled models of the definition contain it.                             *)
(* Inputs: Beal/beal_calibration_sweep_reduction.ml (the tag estimate;       *)
(* through it the protocol, the tile, the span,                              *)
(* BEAL_CAL_SWEEP_DATA_VALID_SLOT_LE, _SLOT_DISJOINT, _SLOT_INJECTIVE,       *)
(* _SPACIOUS, _BASE_LE_TOP, _MARKERS_EQ), Beal/beal_jet_bounds_jet_laws.ml   *)
(* (sweep packs, beal_sm_feeds, BEAL_JB_JET_API_SWEEP),                      *)
(* Beal/beal_jet_bounds_marker_readings.ml (BEAL_PACKET_FEEDS_OUT;           *)
(* BEAL_PACKET_SEES_MARKERS is of Beal/beal_packet_sees.ml),                 *)
(* Beal/beal_profile_rules.ml (beal_sm_window_laws),                         *)
(* Beal/beal_packet_bounds.ml (BEAL_PACKET_READ_MARKERS_LE_TAP,              *)
(* BEAL_PACKET_READ_MARKER_UB), Beal/beal_profile_existence.ml               *)
(* (BEAL_PROFILES_LAWS), Beal/beal_jet_bounds_local_jets.ml                  *)
(* (BEAL_JETS_JETS).                                                         *)
(* Tactics of the reading calculus used in the proofs: BEAL_PC_NORMAL_TAC    *)
(* (Beal/beal_probe_calculus_reading_laws.ml).                               *)
(* Arithmetic priority: real. Natural-number binders (q) annotated.          *)
(* ========================================================================= *)
(* Pruned for this repository: 8 of the 10 theorems of this file are kept.   *)

type_invention_error := false;;
needs "Beal/pbeal_prelude.ml";;
needs "Beal/beal_prelude.ml";;
needs "Beal/beal_calibration_sweep_reduction.ml";;
needs "Beal/beal_jet_bounds_jet_laws.ml";;
needs "Beal/beal_jet_bounds_marker_readings.ml";;
needs "Beal/beal_profile_rules.ml";;
needs "Beal/beal_packet_bounds.ml";;
needs "Beal/beal_profile_existence.ml";;
needs "Beal/beal_jet_bounds_local_jets.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* The tags of a sweep pack.                                                 *)
(* ------------------------------------------------------------------------- *)

(* The tagging scheme of a sweep pack r = (N,jet): the reading of the        *)
(* markers, the modulus N, the jets in the slots of the rebates              *)
let beal_cal_sweep_data_pack_tags = new_definition
 `beal_cal_sweep_data_pack_tags (k:K ring) (v:K->bool) (kappa:real)
                                (Z:beal_sm) (q:num) (A:idx->bool)
                                (sd:beal_cal_sweep_data)
                                (r:num#(beal_packet_slot->real->
                                        beal_sm_world->
                                        beal_sm_value->
                                        bool)) =
    (beal_wp_test_read k v kappa Z
       (beal_packet_env A (beal_cal_sweep_data_p sd))
       (beal_packet_markers k q A (beal_cal_sweep_data_p sd)
          (beal_cal_sweep_data_slots sd) (beal_cal_sweep_data_top sd)),
     beal_sm_sweep_pack_n r,
     (\(j:idx) (d:real).
          beal_sm_sweep_pack_jet r
            (beal_cal_rebate_slot (beal_cal_sweep_data_reb sd j)) d))`;;

(* The components of the tags of a pack                                      *)
let BEAL_CAL_SWEEP_DATA_PACK_TAGS_CLAUSES = prove
 (`!(k:K ring) v kappa (Z:beal_sm) (q:num) A sd r.
        beal_cal_sweep_data_tags_markers
          (beal_cal_sweep_data_pack_tags k v kappa Z q A sd r) =
        beal_wp_test_read k v kappa Z
          (beal_packet_env A (beal_cal_sweep_data_p sd))
          (beal_packet_markers k q A (beal_cal_sweep_data_p sd)
             (beal_cal_sweep_data_slots sd) (beal_cal_sweep_data_top sd)) /\
        beal_cal_sweep_data_tags_n
          (beal_cal_sweep_data_pack_tags k v kappa Z q A sd r) =
        beal_sm_sweep_pack_n r /\
        (!j d. beal_cal_sweep_data_tags_probe
                 (beal_cal_sweep_data_pack_tags k v kappa Z q A sd r) j d =
               beal_sm_sweep_pack_jet r
                 (beal_cal_rebate_slot (beal_cal_sweep_data_reb sd j)) d)`,
  REWRITE_TAC[beal_cal_sweep_data_pack_tags;
              BEAL_CAL_SWEEP_DATA_TAGS_CLAUSES]);;

(* The tags of a pack are a tagging scheme on the series of the scaled model *)
let BEAL_CAL_SWEEP_DATA_PACK_TAGS = prove
 (`!(k:K ring) v kappa (Z:beal_sm) (q:num) A J sd D H r.
        beal_sm_scaled_model k v kappa Z /\ FINITE A /\
        beal_cal_sweep_data k q A J sd /\
        beal_sm_sweep_pack k v Z
          (beal_angle_cut (beal_packet_angle (beal_cal_sweep_data_p sd)))
          D H r
        ==> beal_cal_sweep_data_tags (beal_sm_series Z) k A J sd
              (beal_cal_sweep_data_pack_tags k v kappa Z q A sd r)`,
  ASM_SMT_TAC[beal_cal_sweep_data_pack_tags; BEAL_CAL_SWEEP_DATA_TAGS_TUPLE;
    BEAL_WP_TEST_READ; BEAL_PACKET_MARKERS; BEAL_PACKET_ENV_FINITE;
    BEAL_SM_SWEEP_PACK_NE; BEAL_SM_SWEEP_PACK_JET;
    BEAL_ANGLE_CUT_J; beal_cal_sweep_data; beal_cal_rebate]);;

(* ------------------------------------------------------------------------- *)
(* The tags of a pack are valid; the tag estimate.                           *)
(* ------------------------------------------------------------------------- *)

let BEAL_CAL_SWEEP_DATA_JOINT = prove
 (`!(k:K ring) v kappa (Z:beal_sm) (q:num) A J sd g r a.
        beal_sm_scaled_model k v kappa Z /\ FINITE A /\ FINITE J /\
        beal_cal_sweep_data k q A J sd /\
        beal_cal_sweep_data_valid k q A J sd g /\
        beal_sm_sweep_pack k v Z
          (beal_angle_cut (beal_packet_angle (beal_cal_sweep_data_p sd)))
          (beal_cal_sweep_data_span g) (beal_rate_r g (&12000)) r /\
        a IN A
        ==> beal_asym_eq (beal_sm_uu Z)
              (beal_pc_read_cost (beal_sm_series Z)
                 (\z. beal_cone_env_atom
                        (beal_angle_mid
                           (beal_packet_angle (beal_cal_sweep_data_p sd)))
                        (beal_cal_sweep_data_noise_alpha
                           (beal_cal_sweep_data_tile k v)))
                 (beal_pc_read_sup
                    (beal_cal_sweep_data_atom_tap (beal_sm_series Z) sd
                       (beal_cal_sweep_data_tile k v))
                    (beal_cal_sweep_data_tags_single (beal_sm_series Z) k J sd
                       (beal_cal_sweep_data_tile k v)
                       (beal_cal_sweep_data_pack_tags k v kappa Z q A sd r)
                       (beal_rate_r g (&12000)) a)))
              (\ix. beal_pc_read_cost (beal_sm_series Z)
                      (\z. beal_cone_env_atom
                             (beal_angle_mid
                                (beal_packet_angle
                                   (beal_cal_sweep_data_p sd)))
                             (beal_cal_sweep_data_noise_alpha
                                (beal_cal_sweep_data_tile k v)))
                      (beal_cal_sweep_data_atom_tap (beal_sm_series Z) sd
                         (beal_cal_sweep_data_tile k v)) ix +
                    beal_angle_omega
                      (beal_packet_angle (beal_cal_sweep_data_p sd)) *
                    sum (beal_cal_sweep_data_labels J sd a)
                        (\j. &2 *
                             beal_band_len (beal_cal_sweep_data_band sd j) *
                             (beal_rate_r g (&12000) -
                              beal_cal_sweep_data_base sd)))`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_SM_NUMBER_FIELD) THEN
  SUBGOAL_THEN `~(tr_arith_fin_place_res_prime (k:K ring) v EXP 2 = 0)`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[EXP_EQ_0; TR_ARITH_FIN_PLACE_RES_PRIME; PRIME_0;
      beal_sm_scaled_model];
    ALL_TAC] THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_CAL_SWEEP_BASIS) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP BEAL_CAL_SWEEP_DATA_VALID_BASE) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_CAL_SWEEP_DATA_REB) THEN
  FIRST_ASSUM(MP_TAC o SPECL
   [`IMAGE (\j. beal_cal_rebate_slot
                  ((beal_cal_sweep_data_reb:
                     beal_cal_sweep_data->idx->beal_cal_rebate) sd j))
           (beal_cal_sweep_data_labels J sd a)`;
    `beal_cal_sweep_data_base (sd:beal_cal_sweep_data)`;
    `beal_stap_mod_rep (k:K ring)
       (extension_degree (subfield_generated k {},k) I)
       (@w. free_basis (integer_ring,ring_of_integers k) (ring_of_int k)
              (extension_degree (subfield_generated k {},k) I) w)
       (tr_arith_fin_place_res_prime k v EXP 2)`] o
   MATCH_MP BEAL_SM_SWEEP_PACK_JOINT) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[FINITE_IMAGE; FORALL_IN_IMAGE; beal_sm_sweep_tile;
      BEAL_STAP_MOD_REP; BEAL_STAP_MOD_MAP_REP; IMP_CONJ;
      RIGHT_FORALL_IMP_THM; BEAL_CAL_SWEEP_DATA_LABELS_FINITE] THEN
    ASM_SMT_TAC[BEAL_CAL_SWEEP_DATA_MEM_LABELS; beal_cal_rebate;
      BEAL_CAL_SWEEP_DATA_VALID_SLOT_LE;
      BEAL_CAL_SWEEP_DATA_VALID_SLOT_DISJOINT];
    ALL_TAC] THEN
  REWRITE_TAC[BEAL_ANGLE_CUT_J; beal_sm_sweep_tile; BEAL_ANGLE_MASS_MID;
              beal_cal_sweep_data_atom_tap; beal_cal_sweep_data_tags_single;
              BEAL_CAL_SWEEP_DATA_PACK_TAGS_CLAUSES;
              BEAL_CAL_SWEEP_DATA_TILE_CLAUSES; beal_pc_read_fsup;
              FORALL_IN_IMAGE; beal_cal_sweep_data_band] THEN
  SUBGOAL_THEN
   `sum (IMAGE (\j. beal_cal_rebate_slot
                      ((beal_cal_sweep_data_reb:
                         beal_cal_sweep_data->idx->beal_cal_rebate) sd j))
               (beal_cal_sweep_data_labels J sd a))
        (\i:beal_packet_slot. beal_band_len (beal_packet_slot_band i)) =
    sum (beal_cal_sweep_data_labels J sd a)
        (\j. beal_band_len
               (beal_packet_slot_band
                  (beal_cal_rebate_slot (beal_cal_sweep_data_reb sd j))))`
  SUBST1_TAC THENL
   [ASM_SMT_TAC[SUM_IMAGE; o_DEF; BEAL_CAL_SWEEP_DATA_MEM_LABELS;
      BEAL_CAL_SWEEP_DATA_VALID_SLOT_INJECTIVE];
    ALL_TAC] THEN
  MATCH_MP_TAC EQ_IMP THEN AP_TERM_TAC THEN ASM_SMT_TAC[SUM_LMUL; SUM_RMUL]);;

let BEAL_CAL_SWEEP_DATA_TAGS_VALID = prove
 (`!(k:K ring) v kappa (Z:beal_sm) (q:num) A J sd g r.
        beal_sm_scaled_model k v kappa Z /\ FINITE A /\ FINITE J /\
        beal_cal_sweep_data k q A J sd /\
        beal_cal_sweep_data_valid k q A J sd g /\
        beal_sm_sweep_pack k v Z
          (beal_angle_cut (beal_packet_angle (beal_cal_sweep_data_p sd)))
          (beal_cal_sweep_data_span g) (beal_rate_r g (&12000)) r /\
        beal_pc_read_bound (beal_sm_series Z)
          (\z. beal_packet_env A (beal_cal_sweep_data_p sd))
          (beal_wp_test_read k v kappa Z
             (beal_packet_env A (beal_cal_sweep_data_p sd))
             (beal_packet_markers k q A (beal_cal_sweep_data_p sd)
                (beal_cal_sweep_data_slots sd) (beal_cal_sweep_data_top sd)))
          (beal_cal_sweep_data_basal (beal_sm_series Z) A sd)
          (\z. beal_cal_sweep_data_marker_cost q A J sd)
        ==> beal_cal_sweep_data_tags_valid (beal_sm_series Z) k q A J sd
              (beal_cal_sweep_data_tile k v)
              (beal_cal_sweep_data_pack_tags k v kappa Z q A sd r)
              (beal_rate_r g (&12000))`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_SM_SERIES) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_SM_NUMBER_FIELD) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_CAL_SWEEP_DATA_PACKET) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_CAL_SWEEP_DATA_SLOTS) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_CAL_SWEEP_DATA_REB) THEN
  SUBGOAL_THEN
   `!j. j IN J
        ==> beal_packet_slot (k:K ring)
              (beal_cal_rebate_slot
                 ((beal_cal_sweep_data_reb:
                    beal_cal_sweep_data->idx->beal_cal_rebate) sd j)) /\
            beal_band_le
              (beal_packet_slot_band
                 (beal_cal_rebate_slot (beal_cal_sweep_data_reb sd j)))
              (beal_cal_sweep_data_span g)`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[beal_cal_rebate; BEAL_CAL_SWEEP_DATA_VALID_SLOT_LE];
    ALL_TAC] THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_CAL_SWEEP_DATA_VALID_BASE_NONNEG) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_CAL_SWEEP_DATA_VALID_SPACIOUS) THEN
  ASM_REWRITE_TAC[beal_cal_sweep_data_tags_valid;
    BEAL_CAL_SWEEP_DATA_PACK_TAGS_CLAUSES; BEAL_SM_SERIES_U] THEN CONJ_TAC THENL
   [ALL_TAC;
    ASM_SIMP_TAC[BEAL_CAL_SWEEP_DATA_JOINT]] THENL
   [REPEAT GEN_TAC THEN
  REWRITE_TAC[BEAL_CAL_SWEEP_DATA_MEM_LABELS] THEN STRIP_TAC THEN
  BEAL_PC_NORMAL_TAC
   [BEAL_WP_TEST_READ; BEAL_PACKET_MARKERS; BEAL_PACKET_ENV_FINITE] THEN
  MP_TAC(INST
   [`beal_cal_sweep_data_p (sd:beal_cal_sweep_data)`,`P:beal_packet`;
    `(beal_cal_sweep_data_slots:
       beal_cal_sweep_data->idx->beal_packet_slot->num) sd`,
    `ss:idx->beal_packet_slot->num`;
    `beal_cal_sweep_data_top (sd:beal_cal_sweep_data)`,`h:real`]
   (SPEC_ALL BEAL_PACKET_SEES_MARKERS)) THEN
  ASM_SIMP_TAC[GSYM BEAL_PACKET_ENV_CARRIER] THEN
  DISCH_THEN(MP_TAC o SPECL
   [`a:idx`;
    `beal_cal_rebate_slot
      ((beal_cal_sweep_data_reb:beal_cal_sweep_data->idx->beal_cal_rebate)
       sd j)`]) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[BEAL_CAL_SWEEP_DATA_VALID_SLOTS_EQ; NSUM_EQ_0_IFF;
      BEAL_CAL_SWEEP_DATA_LABELS_FINITE; NOT_FORALL_THM; NOT_IMP;
      BEAL_CAL_SWEEP_DATA_MEM_LABELS] THEN
    EXISTS_TAC `j:idx` THEN ASM_REWRITE_TAC[] THEN ARITH_TAC;
    DISCH_TAC] THEN
  MP_TAC(INST
   [`beal_cal_rebate_slot
      ((beal_cal_sweep_data_reb:beal_cal_sweep_data->idx->beal_cal_rebate)
       sd j)`,`s:beal_packet_slot`;
    `d:real`,`t:real`;
    `beal_cal_sweep_data_p (sd:beal_cal_sweep_data)`,`P:beal_packet`;
    `beal_cal_sweep_data_top (sd:beal_cal_sweep_data)`,`h:real`;
    `i:num`,`n:num`] (SPEC_ALL BEAL_PACKET_FEEDS_OUT)) THEN
  ASM_SIMP_TAC[GSYM BEAL_PACKET_ENV_CARRIER] THEN
  ANTS_TAC THENL [ASM_REAL_ARITH_TAC; DISCH_TAC] THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP BEAL_SM_SWEEP_PACK_SUPPLY) THEN
  DISCH_THEN(MP_TAC o SPECL [`W:beal_sm_world`;
    `beal_cal_rebate_slot
      ((beal_cal_sweep_data_reb:beal_cal_sweep_data->idx->beal_cal_rebate)
       sd j)`;
    `d:real`;
    `\(z:beal_sm_iota) (w:beal_sm_samples).
        beal_packet_out (k:K ring) q A (beal_cal_sweep_data_p sd) a i
          (x z w)`]) THEN
  ASM_SIMP_TAC[BEAL_ANGLE_CUT_I; BEAL_ANGLE_CUT_J] THEN
  ANTS_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  REWRITE_TAC[beal_pc_world_has_residue; beal_cal_sweep_data_output];
    REPEAT CONJ_TAC THEN REPEAT GEN_TAC THEN
  STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `j:idx`) THEN ASM_REWRITE_TAC[] THEN
  STRIP_TAC THEN
  (SUBGOAL_THEN `&0 <= d` ASSUME_TAC THENL
    [ASM_REAL_ARITH_TAC; ALL_TAC]) THENL
   [FIRST_ASSUM(MP_TAC o SPECL
     [`beal_cal_rebate_slot
        ((beal_cal_sweep_data_reb:beal_cal_sweep_data->idx->beal_cal_rebate)
         sd j)`; `beal_rate_r g (&12000)`; `d:real`] o
      MATCH_MP BEAL_SM_SWEEP_PACK_DEFECT) THEN
    ASM_SIMP_TAC[REAL_LE_REFL; BEAL_ANGLE_CUT_J; BEAL_ANGLE_MASS_MID;
      beal_asym_eq; beal_cal_sweep_data_band];
    ASM_SMT_TAC[BEAL_SM_SWEEP_PACK_CEIL; BEAL_ANGLE_CUT_J];
    REWRITE_TAC[beal_pc_probe_scalar_stable] THEN
    X_GEN_TAC `c:idx` THEN DISCH_TAC THEN
    FIRST_ASSUM(MP_TAC o SPECL
     [`beal_cal_rebate_slot
        ((beal_cal_sweep_data_reb:beal_cal_sweep_data->idx->beal_cal_rebate)
         sd j)`; `d:real`; `c:idx`] o MATCH_MP BEAL_SM_SWEEP_PACK_STABLE) THEN
    ASM_REWRITE_TAC[BEAL_ANGLE_CUT_J; ETA_AX]]]);;

(* The markers cost little over the basal tap (the window laws are a         *)
(* hypothesis)                                                               *)
let BEAL_CAL_SWEEP_DATA_MARKER_BOUND = prove
 (`!(k:K ring) v kappa (Z:beal_sm) (q:num) A J sd g.
        beal_sm_scaled_model k v kappa Z /\
        beal_sm_window_laws k v kappa Z /\
        FINITE A /\ FINITE J /\
        beal_cal_sweep_data k q A J sd /\
        beal_cal_sweep_data_valid k q A J sd g
        ==> beal_pc_read_bound (beal_sm_series Z)
              (\z. beal_packet_env A (beal_cal_sweep_data_p sd))
              (beal_wp_test_read k v kappa Z
                 (beal_packet_env A (beal_cal_sweep_data_p sd))
                 (beal_packet_markers k q A (beal_cal_sweep_data_p sd)
                    (beal_cal_sweep_data_slots sd)
                    (beal_cal_sweep_data_top sd)))
              (beal_cal_sweep_data_basal (beal_sm_series Z) A sd)
              (\z. beal_cal_sweep_data_marker_cost q A J sd)`,
  let typ =
   [BEAL_WP_TEST_READ; BEAL_PACKET_MARKERS; BEAL_PACKET_MARKER;
    beal_cal_sweep_data_basal; BEAL_PC_READ_TAP; beal_pc_envs] in
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_SM_SERIES) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_SM_NUMBER_FIELD) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_SM_UU) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_CAL_SWEEP_DATA_PACKET) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_CAL_SWEEP_DATA_SLOTS) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_CAL_SWEEP_DATA_REB) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_CAL_SWEEP_DATA_VALID_BASE_LE_TOP) THEN
  MP_TAC(INST [`beal_cal_sweep_data_p (sd:beal_cal_sweep_data)`,`P:beal_packet`]
    (SPEC_ALL BEAL_PACKET_ENV_FINITE)) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MATCH_MP_TAC BEAL_PC_READ_UB_BOUND THEN ASM_SIMP_TAC typ THEN
  MATCH_MP_TAC BEAL_PC_READ_UB_MONO THEN
  MAP_EVERY EXISTS_TAC
   [`beal_wp_test_read (k:K ring) v kappa (Z:beal_sm)
       (beal_packet_env A (beal_cal_sweep_data_p sd))
       (beal_packet_markers k q A (beal_cal_sweep_data_p sd)
          (beal_cal_sweep_data_slots sd) (beal_cal_sweep_data_top sd))`;
    `beal_wp_test_read (k:K ring) v kappa (Z:beal_sm)
       (beal_packet_env A (beal_cal_sweep_data_p sd))
       (beal_packet_markers k q A (beal_cal_sweep_data_p sd)
          (beal_cal_sweep_data_slots sd) (beal_cal_sweep_data_base sd))`] THEN
  ASM_SIMP_TAC(BEAL_PC_READ_LE_REFL::typ) THEN CONJ_TAC THENL
   [ALL_TAC;
    ASM_SMT_TAC[BEAL_PACKET_READ_MARKERS_LE_TAP]] THEN
  MP_TAC(INST [`beal_cal_sweep_data_top (sd:beal_cal_sweep_data)`,`t:real`]
    (SPEC_ALL BEAL_CAL_SWEEP_DATA_VALID_MARKERS_EQ)) THEN
  MP_TAC(INST [`beal_cal_sweep_data_base (sd:beal_cal_sweep_data)`,`t:real`]
    (SPEC_ALL BEAL_CAL_SWEEP_DATA_VALID_MARKERS_EQ)) THEN
  ASM_REWRITE_TAC[] THEN REPEAT(DISCH_THEN SUBST1_TAC) THEN
  ASM_SIMP_TAC[BEAL_WP_TEST_READ_SUM; BEAL_WP_TEST_SUM; BEAL_PACKET_MARKER;
               BEAL_CAL_SWEEP_DATA_LABELS_FINITE] THEN
  SUBGOAL_THEN
   `beal_cal_sweep_data_marker_cost q A J (sd:beal_cal_sweep_data) =
    sum A (\a. sum (beal_cal_sweep_data_labels J sd a)
                 (\j. &2 * &q *
                      beal_angle_omega
                        (beal_packet_angle (beal_cal_sweep_data_p sd)) *
                      beal_band_len
                        (beal_angle_leaf
                           (beal_packet_angle (beal_cal_sweep_data_p sd))
                           (beal_packet_slot_band
                              (beal_cal_rebate_slot
                                 (beal_cal_sweep_data_reb sd j)))) *
                      (beal_cal_sweep_data_top sd -
                       beal_cal_sweep_data_base sd)))`
  SUBST1_TAC THENL
   [ASM_SIMP_TAC[beal_cal_sweep_data_marker_cost; beal_cal_sweep_data_band;
      SUM_LMUL];
    ALL_TAC] THEN
  MATCH_MP_TAC BEAL_PC_READ_UB_FINSET_SUP THEN
  ASM_SIMP_TAC(BEAL_PC_READ_FSUP::BEAL_CAL_SWEEP_DATA_LABELS_FINITE::typ) THEN
  X_GEN_TAC `a:idx` THEN DISCH_TAC THEN
  MATCH_MP_TAC BEAL_PC_READ_UB_FINSET_SUP THEN
  ASM_SIMP_TAC(BEAL_CAL_SWEEP_DATA_LABELS_FINITE::typ) THEN
  X_GEN_TAC `j:idx` THEN REWRITE_TAC[BEAL_CAL_SWEEP_DATA_MEM_LABELS] THEN
  STRIP_TAC THEN
  MP_TAC(INST
   [`beal_cal_sweep_data_p (sd:beal_cal_sweep_data)`,`P:beal_packet`;
    `beal_cal_rebate_slot
      ((beal_cal_sweep_data_reb:beal_cal_sweep_data->idx->beal_cal_rebate)
       sd j)`,`s:beal_packet_slot`;
    `beal_cal_sweep_data_base (sd:beal_cal_sweep_data)`,`g:real`;
    `beal_cal_sweep_data_top (sd:beal_cal_sweep_data)`,`h:real`]
   (SPEC_ALL BEAL_PACKET_READ_MARKER_UB)) THEN
  ASM_SMT_TAC[beal_cal_rebate]);;

(* The tag estimate with the jet laws as a hypothesis (the form that does    *)
(* not need Beal/beal_jet_bounds_local_jets.ml)                              *)
let BEAL_CAL_SWEEP_DATA_TAG_ESTIMATE_OF_LAWS = prove
 (`!(k:K ring) g.
        (!v kappa (Z:beal_sm).
            beal_sm_scaled_model k v kappa Z ==> beal_jb_jet_api k v kappa Z)
        ==> beal_cal_sweep_data_tag_estimate (:B) (:I) k g`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  REWRITE_TAC[beal_cal_sweep_data_tag_estimate] THEN REPEAT STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`v:K->bool`; `kappa:real`; `Z:beal_sm`]) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_PROFILES_LAWS) THEN
  FIRST_ASSUM(MP_TAC o SPECL
   [`beal_angle_cut (beal_packet_angle (beal_cal_sweep_data_p
        (sd:beal_cal_sweep_data)))`;
    `beal_cal_sweep_data_span g`; `beal_rate_r g (&12000)`] o
    MATCH_MP BEAL_JB_JET_API_SWEEP) THEN
  ASM_REWRITE_TAC[BEAL_RATE_R_POS] THEN ANTS_TAC THENL
   [ASM_SMT_TAC[BEAL_CAL_SWEEP_DATA_SPAN_SIMPLE]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_TAC
   `r:num#(beal_packet_slot->real->beal_sm_world-> beal_sm_value->bool)`) THEN
  EXISTS_TAC `beal_cal_sweep_data_pack_tags (k:K ring) v kappa (Z:beal_sm)
                q A sd r` THEN
  ASM_SIMP_TAC[BEAL_CAL_SWEEP_DATA_PACK_TAGS_CLAUSES;
    BEAL_CAL_SWEEP_DATA_PACK_TAGS; BEAL_CAL_SWEEP_DATA_TAGS_VALID;
    BEAL_CAL_SWEEP_DATA_MARKER_BOUND]);;

(* The tag estimate (from BEAL_CAL_SWEEP_DATA_TAG_ESTIMATE_OF_LAWS and       *)
(* BEAL_JETS_JETS)                                                           *)
let BEAL_CAL_SWEEP_DATA_TAG_ESTIMATE = prove
 (`!(k:K ring) g.
        number_field k /\ galois_extension (subfield_generated k {},k) I
        ==> beal_cal_sweep_data_tag_estimate (:B) (:I) k g`,
  ASM_SMT_TAC[BEAL_CAL_SWEEP_DATA_TAG_ESTIMATE_OF_LAWS; BEAL_JETS_JETS]);;

type_invention_error := false;;
