(* ========================================================================= *)
(* The cropped taper probe: at a batch coordinate i the taper jets of a      *)
(* taper pack in all Galois slots, at the two depths of the ramp, joined     *)
(* with the floor tap at depth d; its order bounds, the rebate it pays as a  *)
(* capacity, and its supply from residues and an exact sector tap.           *)
(*                                                                           *)
(*   beal_cal_taper_piece q a H J i ta                                       *)
(*                     the taper jet in slot ta at the batch coordinate i    *)
(*   beal_cal_taper_crop k Z q a H N J i d                                   *)
(*                     all slots combined, with the floor d added            *)
(*                                                                           *)
(* Encoding (that of Beal/beal_jet_bounds_jet_laws.ml and                    *)
(* Beal/beal_calibration_taper_ramp.ml).                                     *)
(* - Generic in the field: k:K ring; the scaled model is Z:beal_sm with      *)
(*   beal_sm_scaled_model k v kappa Z, W a world of beal_sm_series Z. A      *)
(*   taper pack is its jet function J:(K->K)->real->real->probe (the jets    *)
(*   are J ta t u) with beal_sm_taper_pack k v Z a D H N J (which contains   *)
(*   ~(N = 0)).                                                              *)
(* - A Galois slot is ta IN group_carrier (galois_group (subfield_generated  *)
(*   k {},k) I) (the form of the pack; not the coded set beal_cal_tree_gal   *)
(*   of Beal/beal_calibration_tree_move.ml); the sup over all slots is       *)
(*   beal_pc_probe_fsup over that carrier; a batch coordinate is (i:num)     *)
(*   with i < q; the two depths of the ramp are beal_cal_taper_top1 q a H i, *)
(*   beal_cal_taper_top2 q a H i.                                            *)
(* - The probes are residue probes on the middle sector: beal_pc_probe       *)
(*   (beal_sm_series Z) (beal_angle_mid a) (\z. ring_additive_group          *)
(*   (beal_stap_mod_ring k N)) (BEAL_CAL_TAPER_PIECE, BEAL_CAL_TAPER_CROP).  *)
(*   The tap at depth d is beal_pc_probe_tap .. (beal_cone_up d); the order  *)
(*   of probes is beal_pc_probe_le P Q, their sup beal_pc_probe_sup; scalar  *)
(*   stability is beal_pc_probe_scalar_stable .. mid k N P; the focus is     *)
(*   beal_pc_probe_focus .. mid .. P (beal_angle_all a) (vec 0); the         *)
(*   capacity is the sequence beal_pc_probe_cap .. P (beal_cone_up d), and   *)
(*   a constant e below it is beal_asym_le (beal_sm_uu Z) (\z. e) ..         *)
(* - A world value is x:beal_sm_iota->samples->K; its multiple by c is       *)
(*   \z om. ring_mul k c (x z om); the exact sector tap is                   *)
(*   beal_pc_world_has_tap_mod (beal_sm_series Z) k W (beal_angle_cut a) d 0 *)
(*   x (normalized: it gives the world and the integrality of x); the value  *)
(*   of the inverse of ta at c is inverse ta c (the term of                  *)
(*   BEAL_SM_TAPER_PACK_UNIT).                                               *)
(* - The rebate is taken at the degree of the field: beal_cal_taper_rebate q *)
(*   a D (&(extension_degree (subfield_generated k {},k) I)) H d i; that the *)
(*   field is a Galois extension of the rationals is                         *)
(*   galois_extension (subfield_generated k {},k) I.                         *)
(* - BEAL_CAL_TAPER_PIECE_STABLE is proved from the pack alone and           *)
(*   BEAL_CAL_TAPER_CROP_GE without any hypothesis (the order of             *)
(*   predicates); so they do not have the scaled model among their           *)
(*   hypotheses.                                                             *)
(* - BEAL_CAL_TAPER_HAS_PIECE_OF_UNIT: c IN ring_carrier (ring_of_integers   *)
(*   k) is an explicit hypothesis.                                           *)
(* Inputs: Beal/beal_jet_bounds_jet_laws.ml (beal_sm_taper_pack),            *)
(* Beal/beal_calibration_taper_ramp.ml (beal_cal_taper_top1, _top2, _rebate, *)
(* BEAL_CAL_TAPER_TOPS), Beal/beal_probe_calculus_residue.ml                 *)
(* (beal_pc_world_has_residue, beal_pc_probe_scalar_stable,                  *)
(* BEAL_PC_WORLD_HAS_TAP_MOD_HAS_RESIDUE_EXACT; through it the public laws   *)
(* of the probe calculus).                                                   *)
(* Lemma of the proofs: BEAL_CAL_TAPER_FOCUS_FSUP (the focus of a finite sup *)
(* of probes).                                                               *)
(* Arithmetic priority: real. Natural-number binders (q, N, i) annotated.    *)
(* ========================================================================= *)

type_invention_error := false;;
needs "Beal/pbeal_prelude.ml";;
needs "Beal/beal_prelude.ml";;
needs "Beal/beal_jet_bounds_jet_laws.ml";;
needs "Beal/beal_calibration_taper_ramp.ml";;
needs "Beal/beal_probe_calculus_residue.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* The two definitions.                                                      *)
(* ------------------------------------------------------------------------- *)

(* The piece: the taper jet in slot ta at batch coordinate i *)
let beal_cal_taper_piece = new_definition
 `beal_cal_taper_piece (q:num) (a:beal_angle) (H:real)
                       (J:(K->K)->real->real->
                          beal_sm_world->
                          beal_sm_value->
                          bool)
                       (i:num) (ta:K->K) =
    J ta (beal_cal_taper_top1 q a H i) (beal_cal_taper_top2 q a H i)`;;

(* The crop: combine all slots and add floor d *)
let beal_cal_taper_crop = new_definition
 `beal_cal_taper_crop (k:K ring) (Z:beal_sm) (q:num) (a:beal_angle)
                      (H:real) (N:num)
                      (J:(K->K)->real->real->
                         beal_sm_world->
                         beal_sm_value->
                         bool)
                      (i:num) (d:real) =
    beal_pc_probe_sup
      (beal_pc_probe_fsup
         (group_carrier (galois_group (subfield_generated k {},k) I))
         (\ta. beal_cal_taper_piece q a H J i ta))
      (beal_pc_probe_tap (beal_sm_series Z) (beal_angle_mid a)
         (\z. ring_additive_group (beal_stap_mod_ring k N))
         (beal_cone_up d))`;;

(* ------------------------------------------------------------------------- *)
(* The piece and the crop are residue probes on the middle sector of the     *)
(* angle.                                                                    *)
(* ------------------------------------------------------------------------- *)

let BEAL_CAL_TAPER_PIECE = prove
 (`!(k:K ring) v (Z:beal_sm) (q:num) a D H (N:num) J (i:num) ta.
        beal_sm_taper_pack k v Z a D H N J /\
        ta IN group_carrier (galois_group (subfield_generated k {},k) I)
        ==> beal_pc_probe (beal_sm_series Z) (beal_angle_mid a)
              (\z. ring_additive_group (beal_stap_mod_ring k N))
              (beal_cal_taper_piece q a H J i ta)`,
  ASM_SMT_TAC[beal_cal_taper_piece; BEAL_SM_TAPER_PACK_JET]);;

let BEAL_CAL_TAPER_CROP = prove
 (`!(k:K ring) v kappa (Z:beal_sm) (q:num) a D H (N:num) J (i:num) d.
        beal_sm_scaled_model k v kappa Z /\
        beal_sm_taper_pack k v Z a D H N J
        ==> beal_pc_probe (beal_sm_series Z) (beal_angle_mid a)
              (\z. ring_additive_group (beal_stap_mod_ring k N))
              (beal_cal_taper_crop k Z q a H N J i d)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_SM_SERIES) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_SM_NUMBER_FIELD) THEN
  REWRITE_TAC[beal_cal_taper_crop] THEN
  MATCH_MP_TAC BEAL_PC_PROBE_SUP THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [MATCH_MP_TAC BEAL_PC_PROBE_FSUP THEN
    ASM_REWRITE_TAC[GROUP_CARRIER_NONEMPTY] THEN CONJ_TAC THENL
     [MATCH_MP_TAC FINITE_GALOIS_GROUP THEN ASM_MESON_TAC[number_field];
      ASM_SIMP_TAC[BEAL_CAL_TAPER_PIECE]];
    ASM_SIMP_TAC[BEAL_PC_PROBE_TAP; BEAL_STAP_MOD_RING_GROUPS;
      BEAL_SM_TAPER_PACK_NE_ZERO]]);;

(* ------------------------------------------------------------------------- *)
(* Scalar stability, the order bounds, the rebate and the supply.            *)
(* ------------------------------------------------------------------------- *)

let BEAL_CAL_TAPER_PIECE_STABLE = prove
 (`!(k:K ring) v (Z:beal_sm) (q:num) a D H (N:num) J (i:num) ta.
        beal_sm_taper_pack k v Z a D H N J /\
        &0 < H /\ i < q /\
        ta IN group_carrier (galois_group (subfield_generated k {},k) I)
        ==> beal_pc_probe_scalar_stable (beal_sm_series Z) (beal_angle_mid a)
              k N (beal_cal_taper_piece q a H J i ta)`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[beal_pc_probe_scalar_stable; beal_cal_taper_piece] THEN
  X_GEN_TAC `c:idx` THEN DISCH_TAC THEN
  FIRST_ASSUM(MP_TAC o SPECL
   [`ta:K->K`; `beal_cal_taper_top1 q a H i`; `beal_cal_taper_top2 q a H i`;
    `c:idx`] o MATCH_MP BEAL_SM_TAPER_PACK_STABLE) THEN
  ASM_SIMP_TAC[ETA_AX; BEAL_CAL_TAPER_TOPS]);;

let BEAL_CAL_TAPER_PIECE_LE = prove
 (`!(k:K ring) v kappa (Z:beal_sm) (q:num) a D H (N:num) J (i:num) ta.
        beal_sm_scaled_model k v kappa Z /\
        beal_sm_taper_pack k v Z a D H N J /\
        &0 < H /\ i < q /\
        ta IN group_carrier (galois_group (subfield_generated k {},k) I)
        ==> beal_pc_probe_le
              (beal_cal_taper_piece q a H J i ta)
              (beal_pc_probe_tap (beal_sm_series Z) (beal_angle_mid a)
                 (\z. ring_additive_group (beal_stap_mod_ring k N))
                 (beal_cone_up H))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPEC_ALL BEAL_CAL_TAPER_TOPS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  REWRITE_TAC[beal_cal_taper_piece] THEN
  TRANS_TAC BEAL_PC_PROBE_LE_TRANS `beal_pc_probe_tap (beal_sm_series
    (Z:beal_sm)) (beal_angle_mid a) (\z. ring_additive_group (beal_stap_mod_ring
    (k:K ring) N)) (beal_cone_up (beal_cal_taper_top1 q a H i))` THEN
  ASM_SIMP_TAC[BEAL_SM_TAPER_PACK_CEIL; BEAL_PC_PROBE_TAP_MONO;
    BEAL_CONE_TEMP_UP; BEAL_SM_SERIES; BEAL_STAP_MOD_RING_GROUPS;
    BEAL_SM_NUMBER_FIELD; BEAL_SM_TAPER_PACK_NE_ZERO]);;

(* By the order of predicates: no hypothesis *)
let BEAL_CAL_TAPER_CROP_GE = prove
 (`!(k:K ring) (Z:beal_sm) (q:num) a H (N:num) J (i:num) d.
        beal_pc_probe_le
          (beal_pc_probe_tap (beal_sm_series Z) (beal_angle_mid a)
             (\z. ring_additive_group (beal_stap_mod_ring k N))
             (beal_cone_up d))
          (beal_cal_taper_crop k Z q a H N J i d)`,
  ASM_SIMP_TAC[beal_pc_probe_le; beal_cal_taper_crop; beal_pc_probe_sup]);;

let BEAL_CAL_TAPER_CROP_LE = prove
 (`!(k:K ring) v kappa (Z:beal_sm) (q:num) a D H (N:num) J (i:num) d.
        beal_sm_scaled_model k v kappa Z /\
        beal_sm_taper_pack k v Z a D H N J /\
        &0 < H /\ i < q /\ d <= H
        ==> beal_pc_probe_le
              (beal_cal_taper_crop k Z q a H N J i d)
              (beal_pc_probe_tap (beal_sm_series Z) (beal_angle_mid a)
                 (\z. ring_additive_group (beal_stap_mod_ring k N))
                 (beal_cone_up H))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[beal_cal_taper_crop] THEN
  MATCH_MP_TAC BEAL_PC_PROBE_SUP_LE THEN CONJ_TAC THENL
   [REWRITE_TAC[beal_pc_probe_le; beal_pc_probe_fsup] THEN
    REPEAT STRIP_TAC THEN
    MP_TAC(INST [`j:K->K`,`ta:K->K`] (SPEC_ALL BEAL_CAL_TAPER_PIECE_LE)) THEN
    ASM_SMT_TAC[beal_pc_probe_le];
    ASM_SIMP_TAC[BEAL_PC_PROBE_TAP_MONO; BEAL_CONE_TEMP_UP; BEAL_SM_SERIES;
      BEAL_STAP_MOD_RING_GROUPS; BEAL_SM_NUMBER_FIELD;
      BEAL_SM_TAPER_PACK_NE_ZERO]]);;

let BEAL_CAL_TAPER_REBATE_LE = prove
 (`!(k:K ring) v kappa (Z:beal_sm) (q:num) a D H (N:num) J (i:num) d.
        beal_sm_scaled_model k v kappa Z /\
        galois_extension (subfield_generated k {},k) I /\
        beal_sm_taper_pack k v Z a D H N J /\
        &0 < H /\ i < q /\ &0 <= d
        ==> beal_asym_le (beal_sm_uu Z)
              (\z. beal_angle_omega a *
                   beal_cal_taper_rebate q a D
                     (&(extension_degree (subfield_generated k {},k) I))
                     H d i)
              (beal_pc_probe_cap (beal_sm_series Z) (beal_angle_mid a)
                 (\z. ring_additive_group (beal_stap_mod_ring k N))
                 (beal_cal_taper_crop k Z q a H N J i d)
                 (beal_cone_up d))`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_SM_NUMBER_FIELD) THEN
  MP_TAC(SPEC_ALL BEAL_CAL_TAPER_TOPS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `finite_extension (subfield_generated (k:K ring) {},k) I`
  ASSUME_TAC THENL [ASM_SMT_TAC[number_field]; ALL_TAC] THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP FINITE_GALOIS_GROUP) THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP GALOIS_EXTENSION_EQ_CARD) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  REWRITE_TAC[beal_pc_probe_cap; beal_cal_taper_crop; GSYM beal_pc_probe_defect;
    beal_cal_taper_piece] THEN
  FIRST_ASSUM(MP_TAC o SPECL
   [`group_carrier (galois_group (subfield_generated (k:K ring) {},k) I)`;
    `\ta:K->K. beal_cal_taper_top1 q a H i`;
    `\ta:K->K. beal_cal_taper_top2 q a H i`; `d:real`] o
   MATCH_MP BEAL_SM_TAPER_PACK_JOINT) THEN
  ASM_SIMP_TAC[GROUP_CARRIER_NONEMPTY; SUBSET_REFL; SUM_CONST] THEN
  DISCH_THEN(MP_TAC o MATCH_MP BEAL_ASYM_PRE_EQ o
    ONCE_REWRITE_RULE[BEAL_ASYM_EQ_SYM]) THEN
  MATCH_MP_TAC(REWRITE_RULE[IMP_CONJ] BEAL_ASYM_LE_TRANS) THEN
  MATCH_MP_TAC BEAL_ASYM_MONOTONE_MK THEN GEN_TAC THEN
  REWRITE_TAC[beal_cal_taper_rebate; REAL_ARITH `om * e * l * x <= om * l * e *
    y <=> (om * l * e) * x <= (om * l * e) * y`] THEN
  ASM_SMT_TAC[REAL_LE_LMUL; REAL_LE_MUL; BEAL_ANGLE_OMEGA_POS;
    BEAL_BAND_LEN_POS]);;

let BEAL_CAL_TAPER_HAS_PIECE_OF_UNIT = prove
 (`!(k:K ring) v kappa (Z:beal_sm) W (q:num) a D H (N:num) J d x (i:num)
    ta c.
        beal_sm_scaled_model k v kappa Z /\
        beal_sm_taper_pack k v Z a D H N J /\
        &0 < H /\ i < q /\
        ta IN group_carrier (galois_group (subfield_generated k {},k) I) /\
        c IN ring_carrier (ring_of_integers k) /\
        tr_arith_fin_place_abv k v (inverse ta c) = &1 /\
        beal_pc_world_has_tap_mod (beal_sm_series Z) k W (beal_angle_cut a)
          d 0 x /\
        beal_pc_world_has_residue k N W
          (beal_pc_probe_focus (beal_sm_series Z) (beal_angle_mid a)
             (\z. ring_additive_group (beal_stap_mod_ring k N))
             (beal_cal_taper_piece q a H J i ta) (beal_angle_all a) (vec 0))
          (\z om. ring_mul k c (x z om))
        ==> beal_pc_world_has_residue k N W
              (beal_pc_probe_focus (beal_sm_series Z) (beal_angle_mid a)
                 (\z. ring_additive_group (beal_stap_mod_ring k N))
                 (beal_cal_taper_piece q a H J i ta) (beal_angle_all a)
                 (vec 0))
              x`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_SM_SERIES) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_SM_NUMBER_FIELD) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_SM_TAPER_PACK_NE_ZERO) THEN
  SUBGOAL_THEN
   `beal_pc_groups
      (\z:beal_sm_iota. ring_additive_group (beal_stap_mod_ring (k:K ring) N))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC BEAL_STAP_MOD_RING_GROUPS THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(SPEC_ALL BEAL_CAL_TAPER_TOPS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(SPEC_ALL BEAL_CAL_TAPER_PIECE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `beal_stap_mod_map (k:K ring) N c IN
    ring_carrier (beal_stap_mod_ring k N)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC BEAL_STAP_MOD_MAP_IN THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!z:beal_sm_iota.
        group_homomorphism
          (ring_additive_group (beal_stap_mod_ring (k:K ring) N),
           ring_additive_group (beal_stap_mod_ring k N))
          (\x. ring_mul (beal_stap_mod_ring k N) (beal_stap_mod_map k N c) x)`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_MUL; RING_MUL_RZERO; RING_MUL_RNEG; RING_ADD_LDISTRIB;
      group_homomorphism; RING_ADDITIVE_GROUP; SUBSET; FORALL_IN_IMAGE];
    ALL_TAC] THEN
  (* the unit law of the pack, from right to left, at the piece of the goal *)
  FIRST_ASSUM(MP_TAC o SPECL
   [`ta:K->K`; `beal_cal_taper_top1 q a H i`; `beal_cal_taper_top2 q a H i`;
    `c:K`] o MATCH_MP BEAL_SM_TAPER_PACK_UNIT) THEN
  ASM_REWRITE_TAC[GSYM beal_cal_taper_piece] THEN
  DISCH_THEN(fun th ->
    GEN_REWRITE_TAC
     (RATOR_CONV o RAND_CONV o RATOR_CONV o RATOR_CONV o RAND_CONV)
     [SYM th]) THEN
  ASM_SIMP_TAC[GSYM BEAL_PC_PROBE_PULL_FOCUS; BEAL_ANGLE_MID_LE;
    beal_pc_world_has_residue] THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_PC_WORLD_HAS_TAP_MOD_WORLD) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_PC_WORLD_HAS_TAP_MOD_VAL) THEN
  FIRST_ASSUM(ASSUME_TAC o REWRITE_RULE[BEAL_ANGLE_CUT_I] o
    MATCH_MP BEAL_PC_WORLD_HAS_TAP_MOD_TYPED) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_PC_WORLD_HAS_TAP_MOD_FLOOR) THEN
  ASM_SIMP_TAC[BEAL_PC_WORLD_HAS_PULL; BEAL_PC_PROBE_FOCUS;
               BEAL_PC_WORLD_HAS_TAP; beal_pc_val; RING_ADDITIVE_GROUP;
               BEAL_STAP_MOD_MAP_IN; BEAL_PC_WORLD_TYPED_MAP;
               BEAL_PC_WORLD_AT_MAP] THEN
  FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [beal_pc_world_has_residue]) THEN
  MATCH_MP_TAC EQ_IMP THEN AP_TERM_TAC THEN
  ASM_SMT_TAC[BEAL_STAP_MOD_MAP; RING_HOMOMORPHISM_MUL; RING_OF_INTEGERS]);;

(* The focus of a finite sup of probes is the finite sup of the foci (with   *)
(* BEAL_PC_PROBE_FOCUS_SUP)                                                  *)
let BEAL_CAL_TAPER_FOCUS_FSUP = prove
 (`!(L:beal_series) si sj X (P:B->beal_probe) a s.
        beal_pc_series L /\ beal_cone_sector_le sj si /\
        FINITE s /\ ~(s = {}) /\
        (!j. j IN s ==> beal_pc_probe L sj X (P j))
        ==> beal_pc_probe_focus L sj X (beal_pc_probe_fsup s P) si a =
            beal_pc_probe_fsup s (\j. beal_pc_probe_focus L sj X (P j) si a)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC)) THEN
  REWRITE_TAC[IMP_CONJ] THEN SPEC_TAC(`s:B->bool`,`s:B->bool`) THEN
  MATCH_MP_TAC FINITE_INDUCT_STRONG THEN REWRITE_TAC[NOT_INSERT_EMPTY] THEN
  MAP_EVERY X_GEN_TAC [`j:B`; `s:B->bool`] THEN
  REWRITE_TAC[FORALL_IN_INSERT] THEN ASM_SMT_TAC[BEAL_PC_PROBE_FSUP_SING;
    BEAL_PC_PROBE_FSUP_INSERT; BEAL_PC_PROBE_FOCUS_SUP; BEAL_PC_PROBE_FSUP]);;

let BEAL_CAL_TAPER_HAS_CROP = prove
 (`!(k:K ring) v kappa (Z:beal_sm) W (q:num) a D H (N:num) J d x (i:num).
        beal_sm_scaled_model k v kappa Z /\
        beal_sm_taper_pack k v Z a D H N J /\
        i < q /\
        beal_pc_world_has_tap_mod (beal_sm_series Z) k W (beal_angle_cut a)
          d 0 x /\
        (!ta. ta IN group_carrier (galois_group (subfield_generated k {},k) I)
              ==> beal_pc_world_has_residue k N W
                    (beal_pc_probe_focus (beal_sm_series Z) (beal_angle_mid a)
                       (\z. ring_additive_group (beal_stap_mod_ring k N))
                       (beal_cal_taper_piece q a H J i ta)
                       (beal_angle_all a) (vec 0))
                    x)
        ==> beal_pc_world_has_residue k N W
              (beal_pc_probe_focus (beal_sm_series Z) (beal_angle_mid a)
                 (\z. ring_additive_group (beal_stap_mod_ring k N))
                 (beal_cal_taper_crop k Z q a H N J i d) (beal_angle_all a)
                 (vec 0))
              x`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_SM_SERIES) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_SM_NUMBER_FIELD) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_SM_TAPER_PACK_NE_ZERO) THEN
  SUBGOAL_THEN
   `beal_pc_groups
      (\z:beal_sm_iota. ring_additive_group (beal_stap_mod_ring (k:K ring) N))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC BEAL_STAP_MOD_RING_GROUPS THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `FINITE(group_carrier
            (galois_group (subfield_generated (k:K ring) {},k) I))`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[FINITE_GALOIS_GROUP; number_field];
    ALL_TAC] THEN
  ASM_SIMP_TAC[beal_cal_taper_crop; BEAL_PC_PROBE_FOCUS_SUP; BEAL_ANGLE_MID_LE;
    BEAL_PC_PROBE_TAP; BEAL_PC_PROBE_FSUP; GROUP_CARRIER_NONEMPTY;
    BEAL_CAL_TAPER_FOCUS_FSUP; BEAL_CAL_TAPER_PIECE] THEN
  ASM_SMT_TAC[beal_pc_world_has_residue; BEAL_PC_WORLD_HAS_SUP;
    BEAL_PC_WORLD_HAS_SUP_P; BEAL_PC_WORLD_HAS_TAP_MOD_HAS_RESIDUE_EXACT;
    BEAL_ANGLE_CUT_J; BEAL_ANGLE_CUT_I; BEAL_PC_PROBE_LE_REFL;
    BEAL_PC_PROBE_TAP]);;

type_invention_error := false;;
