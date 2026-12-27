(* ========================================================================= *)
(* Tuples of world values with integer coordinates in a scaled model:        *)
(* tapped tuples (every coordinate has an exact tap modulo m at a depth),    *)
(* flagged tuples (the coordinates of the cipher-flag transform have taps    *)
(* at the flag depths of a scene), the coordinatewise reduction, and the     *)
(* portal probe of a flag overlap.                                           *)
(*                                                                           *)
(*   beal_sb_tapped k Z J W c d m x     the tuple x is tapped                *)
(*   beal_sb_flagged k v Z s W z c d x  the tuple x is flagged               *)
(*   beal_sb_residue k J m x            the coordinatewise reduction of x    *)
(*   BEAL_SB_SCENE_FLAG_H_MEM           the flag depths of a scene lie       *)
(*                                      between 0 and U                      *)
(*   BEAL_SB_OVERLAP_COORDS             the overlap coordinates are the      *)
(*                                      coordinates of the calibration       *)
(*   BEAL_SB_TAPPED_LEFT, BEAL_SB_FLAGGED_LEFT                               *)
(*                                      with x + y and y, x is tapped        *)
(*                                      (flagged)                            *)
(*   BEAL_SB_FLAGGED_BASAL              a flagged tuple is tapped modulo 0   *)
(*   BEAL_SB_FLAGGED_IFF                flagged, by the cipher values and    *)
(*                                      the two flag values                  *)
(*   BEAL_SB_FLAGGED_OF_AT              flagged, from beal_pc_world_at       *)
(*   BEAL_SB_RESIDUE, BEAL_SB_RESIDUE_SUB                                    *)
(*                                      the reduction lies in the carrier of *)
(*                                      the product group, and is additive   *)
(*   BEAL_SB_TAPPED_DVD                 tapped modulo 0 is tapped modulo m   *)
(*   BEAL_SB_TAPPED_IFF                 tapped tuples as mask readings       *)
(*   BEAL_SB_FLAGGED_FLAG_OVERLAP       the portal probe of a flag overlap   *)
(*                                                                           *)
(* Encoding (that of Beal/beal_calibration_primed_eval.ml and of             *)
(* Beal/beal_jet_bounds_jet_laws.ml).                                        *)
(* - A scaled model is Z with beal_sm_scaled_model k v kappa Z; a world of   *)
(*   its series is W with beal_pc_world (beal_sm_series Z) W;                *)
(*   beal_sb_tapped and beal_sb_residue are generic in the field (k:K ring,  *)
(*   Z:beal_sm); beal_sb_flagged and the statements with an input are at     *)
(*   the type complex, with the scaled model annotated                       *)
(*   (Z:(complex->B)#(I)net#(I->beal_lm)#(I->real)#(I->real)).               *)
(* - A tuple x is a world value with values in the functions idx->K,         *)
(*   x:beal_sm_iota->samples->idx->K (beal_pc_world_typed and                *)
(*   beal_pc_world_at are polymorphic in the value type), J a set of idx,    *)
(*   with the HYPOTHESIS that the coordinates in J are integers (!z w i.     *)
(*   i IN J ==> x z w i IN ring_carrier (ring_of_integers k)) wherever the   *)
(*   statement needs it (beal_pc_world_has_tap_mod is normalized, so a       *)
(*   conclusion beal_sb_tapped or beal_sb_flagged of x needs the typing of   *)
(*   x). The coordinates of an input s are                                   *)
(*   beal_cal_coord (beal_spectral_input_m s); x + y is the pointwise sum    *)
(*   in the ring operations of k, \z w i. ring_add k (x z w i) (y z w i).    *)
(* - An exact tap modulo m at the depth d is beal_pc_world_has_tap_mod       *)
(*   (beal_sm_series Z) k W c d m; the cipher-flag transform of x is         *)
(*   rmatrix_apply (ring_of_integers k) on the coordinates, with the matrix  *)
(*   beal_cal_cipher_flag k s v (the form of BEAL_CAL_CIPHER_FLAG_MUL_VEC);  *)
(*   the flag depths of the scene z are                                      *)
(*   beal_cal_flag_h s (beal_sb_scene_u z) (beal_sb_scene_t z) v.            *)
(* - beal_sb_residue k J m x is the code                                     *)
(*   ixfun J (\j. beal_stap_mod_map k m (x j)), an element of the carrier of *)
(*   beal_ix_pi_group J (\j. ring_additive_group (beal_stap_mod_ring k m))   *)
(*   (the value form of the packs of Beal/beal_jet_bounds_jet_laws.ml), for  *)
(*   ~(m = 0) (BEAL_SB_RESIDUE).                                             *)
(* - BEAL_SB_FLAGGED_FLAG_OVERLAP: the flag overlap is P with                *)
(*   beal_sm_flag_overlap k v Z kappa s c d (beal_sb_scene_t z)              *)
(*   (beal_sb_scene_u z) (beal_sb_scene_loss z v) m P; the slot that is fed  *)
(*   is (ta,beal_band_scale (beal_spectral_input_band s) kappa), with the    *)
(*   coordinate ixinl (beal_spectral_input_slot_ix s ta) of x. The probe     *)
(*   and the reduction are written over beal_sm_overlap_coords s, the index  *)
(*   set of the pack, which is beal_cal_coord (beal_spectral_input_m s)      *)
(*   (BEAL_SB_OVERLAP_COORDS). The theorem has the hypothesis ~(m = 0) (it   *)
(*   also follows from the overlap).                                         *)
(* - BEAL_SB_SCENE_FLAG_H_MEM holds for every code i, not only for           *)
(*   i IN beal_cal_coord (beal_spectral_input_m s); its hypotheses are the   *)
(*   validity of the scene and v IN tr_arith_fin_place k.                    *)
(* - The integrality hypotheses: BEAL_SB_TAPPED_LEFT asks it of x only       *)
(*   (that of y follows from beal_sb_tapped .. y, which is normalized);      *)
(*   BEAL_SB_FLAGGED_LEFT asks it of x and of y (beal_sb_flagged .. y does   *)
(*   not give it: the matrix product in the ring of integers ignores         *)
(*   coordinates that are not integers, so without it the statement would    *)
(*   be false at junk y).                                                    *)
(* - BEAL_SB_FLAGGED_LEFT, _FLAGGED_IFF, _FLAGGED_BASAL, _FLAGGED_OF_AT,     *)
(*   _FLAGGED_FLAG_OVERLAP have the typing hypotheses (field, input, scaled  *)
(*   model; the last three also the scene).                                  *)
(* Inputs: Beal/beal_spectral_bound_setup.ml (through it the scenes and the  *)
(* packs of Beal/beal_jet_bounds_jet_laws.ml),                               *)
(* Beal/beal_calibration_primed_eval.ml (through it beal_cal_cipher_val,     *)
(* beal_cal_flag_val), Beal/beal_calibration_move_bounds.ml                  *)
(* (BEAL_CAL_ACT_MIX_H_MEM, BEAL_CAL_CIPHER_FLAG_UNIT; through it            *)
(* beal_cal_cipher_flag), Beal/beal_jet_bounds_marker_readings.ml,           *)
(* Beal/beal_probe_calculus_tap_matrix.ml                                    *)
(* (BEAL_PC_WORLD_HAS_TAP_MOD_MUL_VEC_IFF).                                  *)
(* Proofs. BEAL_SB_TAPPED_LEFT, BEAL_SB_FLAGGED_LEFT: the lemma              *)
(* BEAL_SB_LOCAL_TAP_LEFT (BEAL_PC_WORLD_HAS_TAP_MOD_SUB: (x + y) - y = x on *)
(* the carrier; y is integral by BEAL_PC_WORLD_HAS_TAP_MOD_VAL); in the      *)
(* second, the matrix product is additive: BEAL_SB_LOCAL_APPLY_ADD.          *)
(* BEAL_SB_FLAGGED_BASAL: BEAL_PC_WORLD_HAS_TAP_MOD_MUL_VEC_IFF with         *)
(* BEAL_CAL_CIPHER_FLAG_UNIT, BEAL_PC_WORLD_HAS_TAP_MOD_MONO with            *)
(* BEAL_SB_SCENE_FLAG_H_MEM (ring_sum k against rmatrix_apply                *)
(* (ring_of_integers k): BEAL_SB_LOCAL_APPLY_SUM). BEAL_SB_FLAGGED_IFF:      *)
(* BEAL_CAL_CIPHER_FLAG_MUL_VEC, BEAL_CAL_FLAG_H, the two cases of ixsum.    *)
(* BEAL_SB_FLAGGED_OF_AT: BEAL_PC_WORLD_HAS_TAP_MOD_OF_AT with the map laws  *)
(* BEAL_PC_WORLD_TYPED_MAP, _AT_MAP and BEAL_SB_SCENE_FLAG_H_MEM.            *)
(* BEAL_SB_TAPPED_IFF: BEAL_PC_WORLD_HAS_MASK_PI and                         *)
(* BEAL_PC_WORLD_HAS_TAP_MOD_IFF_MOD per coordinate                          *)
(* (TR_BASIC_IXAPP_IXFUN). BEAL_SB_FLAGGED_FLAG_OVERLAP: the conditions      *)
(* BEAL_SM_FLAG_OVERLAP_BY_MARKER, _BY_TAPS of the overlap;                  *)
(* BEAL_PC_WORLD_HAS_SUB with BEAL_SB_RESIDUE_SUB.                           *)
(* Lemmas of the proofs: BEAL_SB_LOCAL_TAP_LEFT (a value is tapped if its    *)
(* sum with a tapped value is), BEAL_SB_LOCAL_APPLY_SUM (the matrix product  *)
(* in the ring of integers on integral data is the sum in the field),        *)
(* _APPLY_ADD (it is additive in the vector),                                *)
(* _CIPHER_VAL, _FLAG_VAL (the cipher and flag values of an integral tuple   *)
(* in the operations of the field: the form of                               *)
(* BEAL_SM_FLAG_OVERLAP_BY_TAPS).                                            *)
(* Arithmetic priority: real. Natural-number binders (m) annotated.          *)
(* ========================================================================= *)

type_invention_error := false;;
needs "Beal/pbeal_prelude.ml";;
needs "Beal/beal_prelude.ml";;
needs "Beal/beal_spectral_bound_setup.ml";;
needs "Beal/beal_calibration_primed_eval.ml";;
needs "Beal/beal_calibration_move_bounds.ml";;
needs "Beal/beal_jet_bounds_marker_readings.ml";;
needs "Beal/beal_probe_calculus_tap_matrix.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* The flag depths of a scene lie between 0 and U.                           *)
(* ------------------------------------------------------------------------- *)

let BEAL_SB_SCENE_FLAG_H_MEM = prove
 (`!k s z v i.
        beal_sb_scene k s z /\ v IN tr_arith_fin_place k
        ==> &0 <= beal_cal_flag_h s (beal_sb_scene_u z) (beal_sb_scene_t z) v i /\
            beal_cal_flag_h s (beal_sb_scene_u z) (beal_sb_scene_t z) v i <=
            beal_sb_scene_u z`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`k:complex ring`; `s:beal_input`; `beal_sb_scene_u z`;
                `beal_sb_scene_t z`; `v:complex->bool`; `ixinl (i:idx)`]
    BEAL_CAL_ACT_MIX_H_MEM) THEN
  REWRITE_TAC[beal_cal_act_mix; beal_cal_act_h; TR_BASIC_IXCASE] THEN
  ASM_SMT_TAC[BEAL_SB_SCENE_FLAG_LT; BEAL_SB_SCENE_FLAG_ADD_LT]);;

(* The coordinates of the overlap packs of the jet interface are the         *)
(* coordinates of the calibration (two names of one index set)               *)
let BEAL_SB_OVERLAP_COORDS = prove
 (`!s. beal_sm_overlap_coords s = beal_cal_coord (beal_spectral_input_m s)`,
  REWRITE_TAC[beal_sm_overlap_coords; beal_cal_coord; beal_cal_x_coord;
              beal_spectral_input_rows]);;

(* ------------------------------------------------------------------------- *)
(* Tapped and flagged tuples of world values.                                *)
(* ------------------------------------------------------------------------- *)

(* Tapped tuples (x a tuple of integers over the index set J) *)
let beal_sb_tapped = new_definition
 `beal_sb_tapped (k:K ring) (Z:beal_sm) (J:idx->bool)
                 (W:beal_sm_world) (c:beal_cut) (d:real)
                 (m:num)
                 (x:beal_sm_iota->beal_sm_samples->idx->K) <=>
    !i. i IN J
        ==> beal_pc_world_has_tap_mod (beal_sm_series Z) k W c d m
                                      (\z w. x z w i)`;;

(* Flagged tuples (v is the place of the scaled model) *)
let beal_sb_flagged = new_definition
 `beal_sb_flagged (k:complex ring) (v:complex->bool)
                  (Z:beal_sm_cx)
                  (s:beal_input)
                  (W:beal_sm_world)
                  (z:beal_sb_scene) (c:beal_cut) (d:real)
                  (x:I#(B)beal_lm_iota->
                     beal_sm_samples->idx->complex) <=>
    !i. i IN beal_cal_coord (beal_spectral_input_m s)
        ==> beal_pc_world_has_tap_mod (beal_sm_series Z) k W c
              (d + beal_cal_flag_h s (beal_sb_scene_u z) (beal_sb_scene_t z)
                                   v i) 0
              (\z' w. rmatrix_apply (ring_of_integers k)
                        (beal_cal_coord (beal_spectral_input_m s))
                        (beal_cal_coord (beal_spectral_input_m s))
                        (beal_cal_cipher_flag k s v) (x z' w) i)`;;

(* A value is tapped if its sum with a tapped value is (lemma of the proofs; *)
(* BEAL_PC_WORLD_HAS_TAP_MOD_SUB)                                            *)
let BEAL_SB_LOCAL_TAP_LEFT = prove
 (`!(L:beal_series) (k:K ring) W c d (m:num) x y.
        beal_pc_series L /\ field k /\
        (!z w. x z w IN ring_carrier k) /\
        beal_pc_world_has_tap_mod L k W c d m
          (\z w. ring_add k (x z w) (y z w)) /\
        beal_pc_world_has_tap_mod L k W c d m y
        ==> beal_pc_world_has_tap_mod L k W c d m x`,
  REPEAT GEN_TAC THEN INTRO_TAC "ser fld hx hxy hy" THEN
  USE_THEN "hy" (ASSUME_TAC o MATCH_MP BEAL_PC_WORLD_HAS_TAP_MOD_VAL) THEN
  USE_THEN "hxy" (MP_TAC o PART_MATCH (lhand o rand o rand o lhand)
    BEAL_PC_WORLD_HAS_TAP_MOD_SUB o concl) THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC EQ_IMP THEN AP_TERM_TAC THEN
  REWRITE_TAC[FUN_EQ_THM] THEN REPEAT GEN_TAC THEN
  MATCH_MP_TAC(RING_RULE `ring_sub r (ring_add r a b) b = a:K`) THEN
  ASM_SMT_TAC[RING_OF_INTEGERS_SUBSET]);;

let BEAL_SB_TAPPED_LEFT = prove
 (`!(k:K ring) v kappa (Z:beal_sm) J W c d (m:num) x y.
        beal_sm_scaled_model k v kappa Z /\
        (!z w i. i IN J ==> x z w i IN ring_carrier (ring_of_integers k)) /\
        beal_sb_tapped k Z J W c d m (\z w i. ring_add k (x z w i) (y z w i)) /\
        beal_sb_tapped k Z J W c d m y
        ==> beal_sb_tapped k Z J W c d m x`,
  REPEAT GEN_TAC THEN REWRITE_TAC[beal_sb_tapped] THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_SM_SERIES) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP NUMBER_FIELD_IMP_FIELD o
    MATCH_MP BEAL_SM_NUMBER_FIELD) THEN
  X_GEN_TAC `i:idx` THEN DISCH_TAC THEN
  MATCH_MP_TAC BEAL_SB_LOCAL_TAP_LEFT THEN
  ASM_SMT_TAC[RING_OF_INTEGERS_SUBSET]);;

(* The matrix product in the ring of integers, on integral data, is the sum  *)
(* in the field (lemma of the proofs)                                        *)
let BEAL_SB_LOCAL_APPLY_SUM = prove
 (`!(k:K ring) J (M:idx->idx->K) x i.
        (!j. j IN J ==> M i j IN ring_carrier (ring_of_integers k)) /\
        (!j. j IN J ==> x j IN ring_carrier (ring_of_integers k)) /\
        i IN J
        ==> rmatrix_apply (ring_of_integers k) J J M x i =
            ring_sum k J (\j. ring_mul k (M i j) (x j))`,
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[RMATRIX_APPLY_COMPONENT;
    RING_OF_INTEGERS] THEN
  ASM_SMT_TAC[RING_SUM_RING_OF_INTEGERS; RING_OF_INTEGERS; RING_MUL]);;

(* The matrix product in the ring of integers is additive in the vector      *)
(* (lemma of the proofs)                                                     *)
let BEAL_SB_LOCAL_APPLY_ADD = prove
 (`!(k:K ring) J (M:idx->idx->K) x y i.
        FINITE J /\
        (!j. j IN J ==> M i j IN ring_carrier (ring_of_integers k)) /\
        (!j. j IN J ==> x j IN ring_carrier (ring_of_integers k)) /\
        (!j. j IN J ==> y j IN ring_carrier (ring_of_integers k)) /\
        i IN J
        ==> rmatrix_apply (ring_of_integers k) J J M
              (\j. ring_add k (x j) (y j)) i =
            ring_add k (rmatrix_apply (ring_of_integers k) J J M x i)
                       (rmatrix_apply (ring_of_integers k) J J M y i)`,
  ASM_SMT_TAC[RMATRIX_APPLY_COMPONENT; RING_OF_INTEGERS; RING_SUM_ADD; RING_MUL;
    RING_SUM_EQ; RING_ADD_LDISTRIB]);;

let BEAL_SB_FLAGGED_LEFT = prove
 (`!k emb v kappa
    (Z:beal_sm_cx) s W z c d x y.
        beal_spectral_field k /\ beal_spectral_input k emb s /\
        beal_sm_scaled_model k v kappa Z /\
        (!z' w i. i IN beal_cal_coord (beal_spectral_input_m s)
                  ==> x z' w i IN ring_carrier (ring_of_integers k)) /\
        (!z' w i. i IN beal_cal_coord (beal_spectral_input_m s)
                  ==> y z' w i IN ring_carrier (ring_of_integers k)) /\
        beal_sb_flagged k v Z s W z c d
          (\z' w i. ring_add k (x z' w i) (y z' w i)) /\
        beal_sb_flagged k v Z s W z c d y
        ==> beal_sb_flagged k v Z s W z c d x`,
  REPEAT GEN_TAC THEN REWRITE_TAC[beal_sb_flagged] THEN
  INTRO_TAC "fld inp sm hx hy hxy hyy" THEN
  USE_THEN "sm" (ASSUME_TAC o MATCH_MP BEAL_SM_SERIES) THEN
  USE_THEN "sm" (ASSUME_TAC o MATCH_MP NUMBER_FIELD_IMP_FIELD o
    MATCH_MP BEAL_SM_NUMBER_FIELD) THEN
  X_GEN_TAC `i:idx` THEN DISCH_TAC THEN
  REMOVE_THEN "hxy" (MP_TAC o SPEC `i:idx`) THEN
  ASM_SIMP_TAC[BEAL_SB_LOCAL_APPLY_ADD; BEAL_CAL_COORD_FINITE;
    BEAL_CAL_CIPHER_FLAG; ETA_AX] THEN
  DISCH_TAC THEN MATCH_MP_TAC BEAL_SB_LOCAL_TAP_LEFT THEN
  EXISTS_TAC
   `\(z':I#(B)beal_lm_iota) (w:beal_sm_samples).
        rmatrix_apply (ring_of_integers k)
          (beal_cal_coord (beal_spectral_input_m s))
          (beal_cal_coord (beal_spectral_input_m s))
          (beal_cal_cipher_flag k s v) (y z' w) (i:idx)` THEN
  ASM_SMT_TAC[RING_OF_INTEGERS_SUBSET; RMATRIX_APPLY_COMPONENT; RING_SUM]);;

let BEAL_SB_FLAGGED_BASAL = prove
 (`!k emb v kappa
    (Z:beal_sm_cx) s W z c d x.
        beal_spectral_field k /\ beal_spectral_input k emb s /\
        beal_sm_scaled_model k v kappa Z /\
        beal_sb_scene k s z /\
        (!z' w i. i IN beal_cal_coord (beal_spectral_input_m s)
                  ==> x z' w i IN ring_carrier (ring_of_integers k)) /\
        beal_sb_flagged k v Z s W z c d x
        ==> beal_sb_tapped k Z (beal_cal_coord (beal_spectral_input_m s))
                           W c d 0 x`,
  REPEAT GEN_TAC THEN REWRITE_TAC[beal_sb_flagged; beal_sb_tapped] THEN
  STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_SM_SERIES) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP NUMBER_FIELD_IMP_FIELD o
    MATCH_MP BEAL_SM_NUMBER_FIELD) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_SM_FIN_PLACE) THEN
  SUBGOAL_THEN
   `beal_pc_world (beal_sm_series (Z:beal_sm_cx)) (W:beal_sm_world)`
  ASSUME_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o SPEC `ixinr (Ixn 0):idx`) THEN
    ASM_SMT_TAC[BEAL_CAL_IN_COORD; TR_BASIC_IN_IXNUMS;
      BEAL_PC_WORLD_HAS_TAP_MOD_WORLD];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!a j. a IN beal_cal_coord (beal_spectral_input_m s) /\
          j IN beal_cal_coord (beal_spectral_input_m s)
          ==> beal_cal_cipher_flag k s v a j IN
              ring_carrier (ring_of_integers k)`
  (LABEL_TAC "mint") THENL
   [REPEAT STRIP_TAC THEN ASM_SIMP_TAC[BEAL_CAL_CIPHER_FLAG];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`beal_sm_series (Z:beal_sm_cx)`;
    `k:complex ring`; `W:beal_sm_world`; `c:beal_cut`;
    `d:real`; `0`; `beal_cal_coord (beal_spectral_input_m s)`;
    `beal_cal_cipher_flag k s v`;
    `x:I#(B)beal_lm_iota->beal_sm_samples->idx->complex`]
   BEAL_PC_WORLD_HAS_TAP_MOD_MUL_VEC_IFF) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[BEAL_CAL_COORD_FINITE; BEAL_CAL_CIPHER_FLAG_UNIT];
    DISCH_THEN(SUBST1_TAC o SYM)] THEN
  X_GEN_TAC `a:idx` THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `a:idx` o
    check (is_imp o snd o dest_forall o concl)) THEN
  ASM_SIMP_TAC[BEAL_SB_LOCAL_APPLY_SUM] THEN
  DISCH_TAC THEN MATCH_MP_TAC BEAL_PC_WORLD_HAS_TAP_MOD_MONO THEN
  ASM_SMT_TAC[BEAL_SB_SCENE_FLAG_H_MEM]);;

let BEAL_SB_FLAGGED_IFF = prove
 (`!k emb v kappa
    (Z:beal_sm_cx) s W z c d x.
        beal_spectral_field k /\ beal_spectral_input k emb s /\
        beal_sm_scaled_model k v kappa Z /\
        (!z' w i. i IN beal_cal_coord (beal_spectral_input_m s)
                  ==> x z' w i IN ring_carrier (ring_of_integers k))
        ==> (beal_sb_flagged k v Z s W z c d x <=>
             (!i. i IN beal_cal_x_coord (beal_spectral_input_m s)
                  ==> beal_pc_world_has_tap_mod (beal_sm_series Z) k W c
                        (d + beal_sb_scene_u z) 0
                        (\z' w. beal_cal_cipher_val k s (x z' w) i)) /\
             (!i. i IN ixnums 2
                  ==> beal_pc_world_has_tap_mod (beal_sm_series Z) k W c
                        (d + beal_cal_flag_h s (beal_sb_scene_u z)
                                             (beal_sb_scene_t z) v (ixinr i))
                        0
                        (\z' w. beal_cal_flag_val k s v (x z' w) i)))`,
  ASM_SIMP_TAC[beal_sb_flagged; BEAL_SM_FIN_PLACE; BEAL_CAL_FORALL_IN_COORD;
    BEAL_CAL_IN_COORD; TR_BASIC_IXCASE; BEAL_CAL_FLAG_H;
    BEAL_CAL_CIPHER_FLAG_MUL_VEC]);;

let BEAL_SB_FLAGGED_OF_AT = prove
 (`!k emb v kappa
    (Z:beal_sm_cx) s W z c d x H.
        beal_spectral_field k /\ beal_spectral_input k emb s /\
        beal_sm_scaled_model k v kappa Z /\
        beal_sb_scene k s z /\
        beal_pc_world (beal_sm_series Z) W /\
        (!z' w i. i IN beal_cal_coord (beal_spectral_input_m s)
                  ==> x z' w i IN ring_carrier (ring_of_integers k)) /\
        beal_pc_world_typed (beal_sm_series Z) W (beal_cut_i c) x /\
        beal_pc_world_at (beal_sm_series Z) W (vec 0) x /\
        beal_pc_world_at (beal_sm_series Z) W (beal_cone_up H) x /\
        d + beal_sb_scene_u z <= H
        ==> beal_sb_flagged k v Z s W z c d x`,
  REPEAT GEN_TAC THEN REWRITE_TAC[beal_sb_flagged] THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_SM_SERIES) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP NUMBER_FIELD_IMP_FIELD o
    MATCH_MP BEAL_SM_NUMBER_FIELD) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_SM_FIN_PLACE) THEN
  X_GEN_TAC `i:idx` THEN DISCH_TAC THEN
  MAP_EVERY (fun (th,a) -> MP_TAC(ISPECL [`beal_sm_series (Z:beal_sm_cx)`;
    `W:beal_sm_world`; a;
    `x:I#(B)beal_lm_iota->beal_sm_samples-> idx->complex`;
    `\(z':I#(B)beal_lm_iota) (p:idx->complex).
        rmatrix_apply (ring_of_integers k)
          (beal_cal_coord (beal_spectral_input_m s))
          (beal_cal_coord (beal_spectral_input_m s))
          (beal_cal_cipher_flag k s v) p (i:idx)`] th))
   [BEAL_PC_WORLD_TYPED_MAP,`beal_cut_i c`;
    BEAL_PC_WORLD_AT_MAP,`vec 0:real^2`;
    BEAL_PC_WORLD_AT_MAP,`beal_cone_up H`] THEN
  ASM_SMT_TAC[BEAL_PC_WORLD_HAS_TAP_MOD_OF_AT; BEAL_CONE_TEMP_UP;
    RMATRIX_APPLY_COMPONENT; RING_SUM; BEAL_SB_SCENE_FLAG_H_MEM]);;

(* ------------------------------------------------------------------------- *)
(* Coordinatewise reduction, and tapped tuples as mask readings.             *)
(* ------------------------------------------------------------------------- *)

(* Coordinatewise reduction modulo m of a tuple of integers over J, with     *)
(* values in the carrier of                                                  *)
(* beal_ix_pi_group J (\j. ring_additive_group (beal_stap_mod_ring k m))     *)
let beal_sb_residue = new_definition
 `beal_sb_residue (k:K ring) (J:idx->bool) (m:num) (x:idx->K) =
    ixfun J (\j. beal_stap_mod_map k m (x j))`;;

(* The reduction lies in that carrier *)
let BEAL_SB_RESIDUE = prove
 (`!(k:K ring) J (m:num) x.
        number_field k /\ ~(m = 0) /\ FINITE J /\
        (!j. j IN J ==> x j IN ring_carrier (ring_of_integers k))
        ==> beal_sb_residue k J m x IN
            group_carrier
              (beal_ix_pi_group J
                 (\j. ring_additive_group (beal_stap_mod_ring k m)))`,
  ASM_SMT_TAC[BEAL_IX_PI_GROUP; beal_sb_residue; TR_BASIC_IXFUN_IN_IXPI;
    RING_ADDITIVE_GROUP; BEAL_STAP_MOD_MAP_IN]);;

(* The reduction is additive (differences; used in                           *)
(* BEAL_SB_FLAGGED_FLAG_OVERLAP)                                             *)
let BEAL_SB_RESIDUE_SUB = prove
 (`!(k:K ring) J (m:num) x y.
        number_field k /\ ~(m = 0) /\ FINITE J /\
        (!j. j IN J ==> x j IN ring_carrier (ring_of_integers k)) /\
        (!j. j IN J ==> y j IN ring_carrier (ring_of_integers k))
        ==> beal_sb_residue k J m (\j. ring_sub k (x j) (y j)) =
            group_div
              (beal_ix_pi_group J
                 (\j. ring_additive_group (beal_stap_mod_ring k m)))
              (beal_sb_residue k J m x) (beal_sb_residue k J m y)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPEC_ALL BEAL_SB_RESIDUE) THEN
  MP_TAC(ISPECL [`k:K ring`; `J:idx->bool`; `m:num`; `y:idx->K`]
    BEAL_SB_RESIDUE) THEN
  MP_TAC(ISPECL [`k:K ring`; `J:idx->bool`; `m:num`;
                 `\j:idx. ring_sub k (x j) (y j):K`] BEAL_SB_RESIDUE) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [ASM_SMT_TAC[RING_OF_INTEGERS; RING_SUB];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`J:idx->bool`;
    `\j:idx. ring_additive_group (beal_stap_mod_ring (k:K ring) m)`]
   BEAL_IX_PI_GROUP) THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC
   `G = beal_ix_pi_group J
          (\j:idx. ring_additive_group (beal_stap_mod_ring (k:K ring) m))` THEN
  REWRITE_TAC[RING_ADDITIVE_GROUP] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "car") (CONJUNCTS_THEN2 (K ALL_TAC)
   (CONJUNCTS_THEN2 (LABEL_TAC "inv") (CONJUNCTS_THEN2 (LABEL_TAC "mul")
     (K ALL_TAC))))) THEN
  REPEAT DISCH_TAC THEN
  MATCH_MP_TAC(ISPECL
   [`J:idx->bool`;
    `\j:idx. ring_carrier (beal_stap_mod_ring (k:K ring) m)`;
    `\j:idx. ring_carrier (beal_stap_mod_ring (k:K ring) m)`]
   TR_BASIC_IXPI_EXT) THEN
  ASM_SMT_TAC[group_div; beal_sb_residue; TR_BASIC_IXAPP_IXFUN; ring_sub;
    BEAL_STAP_MOD_MAP; RING_HOMOMORPHISM_SUB; RING_OF_INTEGERS; GROUP_INV;
    GROUP_DIV]);;

let BEAL_SB_TAPPED_DVD = prove
 (`!(k:K ring) v kappa (Z:beal_sm) J W c d (m:num) x.
        beal_sm_scaled_model k v kappa Z /\
        beal_sb_tapped k Z J W c d 0 x
        ==> beal_sb_tapped k Z J W c d m x`,
  REPEAT GEN_TAC THEN REWRITE_TAC[beal_sb_tapped] THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_SM_SERIES) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP NUMBER_FIELD_IMP_FIELD o
    MATCH_MP BEAL_SM_NUMBER_FIELD) THEN
  X_GEN_TAC `i:idx` THEN DISCH_TAC THEN
  MATCH_MP_TAC BEAL_PC_WORLD_HAS_TAP_MOD_DVD THEN EXISTS_TAC `0` THEN
  ASM_SIMP_TAC[] THEN CONV_TAC NUMBER_RULE);;

(* Tapped tuples as mask readings of the reduction *)
let BEAL_SB_TAPPED_IFF = prove
 (`!(k:K ring) v kappa (Z:beal_sm) J W c d (m:num) x.
        beal_sm_scaled_model k v kappa Z /\
        beal_pc_world (beal_sm_series Z) W /\
        FINITE J /\ ~(m = 0) /\
        (!z w i. i IN J ==> x z w i IN ring_carrier (ring_of_integers k)) /\
        beal_pc_world_typed (beal_sm_series Z) W (beal_cut_i c) x /\
        beal_pc_world_at (beal_sm_series Z) W (vec 0) x
        ==> (beal_sb_tapped k Z J W c d m x <=>
             beal_pc_world_has W
               (beal_pc_probe_mask (beal_sm_series Z) (beal_cut_i c)
                  (\z. beal_ix_pi_group J
                         (\j. ring_additive_group (beal_stap_mod_ring k m)))
                  (beal_cut_j c) (vec 0) (beal_cone_up d))
               (\z w. beal_sb_residue k J m (x z w)))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[beal_sb_tapped] THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_SM_SERIES) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_SM_NUMBER_FIELD) THEN
  MP_TAC(ISPECL [`beal_sm_series (Z:beal_sm)`; `W:beal_sm_world`;
    `beal_cut_i c`; `beal_cut_j c`; `J:idx->bool`;
    `\(j:idx) (z:beal_sm_iota).
        ring_additive_group (beal_stap_mod_ring (k:K ring) m)`;
    `vec 0:real^2`; `beal_cone_up d`;
    `\(z:beal_sm_iota) (w:beal_sm_samples).
        beal_sb_residue (k:K ring) J m (x z w)`]
   BEAL_PC_WORLD_HAS_MASK_PI) THEN
  ASM_REWRITE_TAC[BEAL_CUT_LE; beal_pc_val] THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[BEAL_STAP_MOD_RING_GROUPS; beal_sb_residue;
      TR_BASIC_IXFUN_IN_IXPI; RING_ADDITIVE_GROUP; BEAL_STAP_MOD_MAP_IN];
    DISCH_THEN SUBST1_TAC] THEN
  MATCH_MP_TAC(MESON[]
   `(!i:idx. P i ==> (Q i <=> R i))
    ==> ((!i. P i ==> Q i) <=> (!i. P i ==> R i))`) THEN
  X_GEN_TAC `j:idx` THEN DISCH_TAC THEN
  MP_TAC(ISPECL
   [`beal_sm_series (Z:beal_sm)`; `k:K ring`;
    `W:beal_sm_world`; `c:beal_cut`; `d:real`; `m:num`;
    `\(z:beal_sm_iota) (w:beal_sm_samples). (x z w (j:idx)):K`]
   BEAL_PC_WORLD_HAS_TAP_MOD_IFF_MOD) THEN
  ASM_SIMP_TAC[] THEN ANTS_TAC THENL
   [MAP_EVERY (fun (th,a) -> MP_TAC(ISPECL
      [`beal_sm_series (Z:beal_sm)`; `W:beal_sm_world`; a;
       `x:beal_sm_iota->beal_sm_samples->idx->K`;
       `\(z:beal_sm_iota) (p:idx->K). p (j:idx)`] th))
     [BEAL_PC_WORLD_TYPED_MAP,`beal_cut_i c`;
      BEAL_PC_WORLD_AT_MAP,`vec 0:real^2`] THEN
    ASM_SIMP_TAC[];
    DISCH_THEN SUBST1_TAC] THEN
  ASM_SIMP_TAC[beal_sb_residue; TR_BASIC_IXAPP_IXFUN]);;

(* ------------------------------------------------------------------------- *)
(* The portal probe of a flag overlap.                                       *)
(* ------------------------------------------------------------------------- *)

(* The cipher values of an integral tuple, in the operations of the field    *)
(* (the form of BEAL_SM_FLAG_OVERLAP_BY_TAPS; lemma of the proofs)           *)
let BEAL_SB_LOCAL_CIPHER_VAL = prove
 (`!k emb s x i.
        beal_spectral_field k /\ beal_spectral_input k emb s /\
        (!l. l IN beal_cal_coord (beal_spectral_input_m s)
             ==> x l IN ring_carrier (ring_of_integers k)) /\
        i IN beal_spectral_input_rows s
        ==> beal_cal_cipher_val k s x i =
            ring_sub k (x (ixinl i))
              (ring_add k
                 (ring_mul k (FST (beal_spectral_input_l_ix s i))
                             (x (ixinr (Ixn 0))))
                 (ring_mul k (SND (beal_spectral_input_l_ix s i))
                             (x (ixinr (Ixn 1)))))`,
  ASM_SMT_TAC[beal_cal_cipher_val; BEAL_SPECTRAL_INPUT_L_IX_INT;
    BEAL_SB_TEST_RING_SUM_2; RING_MUL; beal_cal_mat_vec2; RING_OF_INTEGERS;
    BEAL_CAL_IN_COORD; TR_BASIC_IN_IXNUMS]);;

(* The two flag values of an integral tuple, in the operations of the field  *)
(* (lemma of the proofs)                                                     *)
let BEAL_SB_LOCAL_FLAG_VAL = prove
 (`!k s v x.
        (!l. l IN beal_cal_coord (beal_spectral_input_m s)
             ==> x l IN ring_carrier (ring_of_integers k))
        ==> beal_cal_flag_val k s v x (Ixn 0) =
            ring_add k
              (ring_mul k
                 (ring_of_int k
                    (FST (beal_spectral_flag_alpha
                            (beal_spectral_input_flag s v))))
                 (x (ixinr (Ixn 0))))
              (ring_mul k
                 (ring_of_int k
                    (SND (beal_spectral_flag_alpha
                            (beal_spectral_input_flag s v))))
                 (x (ixinr (Ixn 1)))) /\
            beal_cal_flag_val k s v x (Ixn 1) =
            ring_add k
              (ring_mul k
                 (ring_of_int k
                    (FST (beal_spectral_flag_beta
                            (beal_spectral_input_flag s v))))
                 (x (ixinr (Ixn 0))))
              (ring_mul k
                 (ring_of_int k
                    (SND (beal_spectral_flag_beta
                            (beal_spectral_input_flag s v))))
                 (x (ixinr (Ixn 1))))`,
  ASM_SMT_TAC[beal_cal_flag_val; BEAL_SB_TEST_RING_SUM_2; RING_MUL; RING_OF_INT;
    beal_cal_mat_vec2; RING_OF_INTEGERS; BEAL_CAL_IN_COORD; TR_BASIC_IN_IXNUMS]);;

(* Portal probe on y, from flagging x + y, feeding x, tapping y basally *)
let BEAL_SB_FLAGGED_FLAG_OVERLAP = prove
 (`!k emb v kappa
    (Z:beal_sm_cx) s W z c d
    (m:num) x y P.
        beal_spectral_field k /\ beal_spectral_input k emb s /\
        beal_sm_scaled_model k v kappa Z /\
        beal_sb_scene k s z /\
        ~(m = 0) /\
        beal_sm_flag_overlap k v Z kappa s c d (beal_sb_scene_t z)
          (beal_sb_scene_u z) (beal_sb_scene_loss z v) m P /\
        (!z' w i. i IN beal_cal_coord (beal_spectral_input_m s)
                  ==> x z' w i IN ring_carrier (ring_of_integers k)) /\
        beal_sb_flagged k v Z s W z c d
          (\z' w i. ring_add k (x z' w i) (y z' w i)) /\
        beal_sb_tapped k Z (beal_cal_coord (beal_spectral_input_m s))
                       W c d 0 y /\
        (!ta. ta IN group_carrier (galois_group (subfield_generated k {},k) I)
              ==> beal_sm_feeds k Z W c
                    (ta,beal_band_scale (beal_spectral_input_band s) kappa)
                    (d + beal_sb_scene_u z)
                    (\z' w. x z' w
                              (ixinl (beal_spectral_input_slot_ix s ta))))
        ==> beal_pc_world_has W
              (beal_pc_probe_focus (beal_sm_series Z) (beal_cut_j c)
                 (\z'. beal_ix_pi_group (beal_sm_overlap_coords s)
                         (\j. ring_additive_group (beal_stap_mod_ring k m)))
                 P (beal_cut_i c) (vec 0))
              (\z' w. beal_sb_residue k (beal_sm_overlap_coords s) m
                                      (y z' w))`,
  REPEAT GEN_TAC THEN
  INTRO_TAC "field input sm scene mne ov hx h hy feed" THEN
  USE_THEN "sm" (ASSUME_TAC o MATCH_MP BEAL_SM_SERIES) THEN
  USE_THEN "sm" (ASSUME_TAC o MATCH_MP BEAL_SM_NUMBER_FIELD) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP NUMBER_FIELD_IMP_FIELD) THEN
  USE_THEN "sm" (ASSUME_TAC o MATCH_MP BEAL_SM_FIN_PLACE) THEN
  (* y is integral (it is tapped), hence so is x + y *)
  SUBGOAL_THEN
   `!z' w i. i IN beal_cal_coord (beal_spectral_input_m s)
             ==> (y:I#(B)beal_lm_iota->beal_sm_samples->
                    idx->complex) z' w i IN
                 ring_carrier (ring_of_integers k)`
  (LABEL_TAC "hyi") THENL
   [ASM_SMT_TAC[beal_sb_tapped; BEAL_PC_WORLD_HAS_TAP_MOD_VAL];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!z' w i. i IN beal_cal_coord (beal_spectral_input_m s)
             ==> ring_add k
                  ((x:I#(B)beal_lm_iota->beal_sm_samples->
                      idx->complex) z' w i)
                  (y z' w i) IN
                 ring_carrier (ring_of_integers k)`
  (LABEL_TAC "hxyi") THENL
   [ASM_SMT_TAC[RING_OF_INTEGERS; RING_ADD];
    ALL_TAC] THEN
  (* x + y is tapped basally, hence so is x *)
  SUBGOAL_THEN
   `beal_sb_tapped k
      (Z:beal_sm_cx)
      (beal_cal_coord (beal_spectral_input_m s)) W c d 0
      (\z' w i. ring_add k (x z' w i) (y z' w i))`
  (LABEL_TAC "hb") THENL
   [ASM_SIMP_TAC[BEAL_SB_FLAGGED_BASAL];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `beal_sb_tapped k
      (Z:beal_sm_cx)
      (beal_cal_coord (beal_spectral_input_m s)) W c d 0 x`
  (LABEL_TAC "hxt") THENL
   [ASM_SIMP_TAC[BEAL_SB_TAPPED_LEFT];
    ALL_TAC] THEN
  (* BEAL_SM_FLAG_OVERLAP_BY_MARKER at x *)
  USE_THEN "ov" (MP_TAC o SPECL [`W:beal_sm_world`;
    `\(i:idx) (z':I#(B)beal_lm_iota)
      (w:beal_sm_samples). (x z' w i):complex`] o
   MATCH_MP BEAL_SM_FLAG_OVERLAP_BY_MARKER) THEN
  REWRITE_TAC[BEAL_SB_OVERLAP_COORDS] THEN ANTS_TAC THENL
   [ASM_SMT_TAC[beal_sb_tapped];
    DISCH_THEN(LABEL_TAC "hxm")] THEN
  (* BEAL_SM_FLAG_OVERLAP_BY_TAPS at x + y, from BEAL_SB_FLAGGED_IFF *)
  USE_THEN "ov" (MP_TAC o SPECL [`W:beal_sm_world`;
    `\(i:idx) (z':I#(B)beal_lm_iota)
      (w:beal_sm_samples).
        ring_add k (x z' w i) (y z' w i):complex`] o
   MATCH_MP BEAL_SM_FLAG_OVERLAP_BY_TAPS) THEN
  REWRITE_TAC[BEAL_SB_OVERLAP_COORDS] THEN
  USE_THEN "h" (MP_TAC o PART_MATCH (lhand o rand) BEAL_SB_FLAGGED_IFF o
    concl) THEN
  ASM_REWRITE_TAC[BEAL_CAL_X_COORD_ROWS] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "hc") (LABEL_TAC "hf")) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [USE_THEN "hb" (ACCEPT_TAC o REWRITE_RULE[beal_sb_tapped]);
      X_GEN_TAC `i:idx` THEN
      DISCH_THEN(fun ith -> ASSUME_TAC ith THEN
        USE_THEN "hc" (fun th -> MP_TAC(MATCH_MP th ith))) THEN
      MATCH_MP_TAC EQ_IMP THEN AP_TERM_TAC THEN
      ASM_SMT_TAC[BEAL_SB_LOCAL_CIPHER_VAL];
      USE_THEN "hf" (MP_TAC o SPEC `Ixn 0`) THEN
      REWRITE_TAC[TR_BASIC_IN_IXNUMS; BEAL_CAL_FLAG_H] THEN ANTS_TAC THENL
       [EXISTS_TAC `0` THEN REWRITE_TAC[] THEN ARITH_TAC; ALL_TAC] THEN
      ASM_SIMP_TAC[BEAL_SB_LOCAL_FLAG_VAL];
      USE_THEN "hf" (MP_TAC o SPEC `Ixn 1`) THEN
      REWRITE_TAC[TR_BASIC_IN_IXNUMS; BEAL_CAL_FLAG_H] THEN ANTS_TAC THENL
       [EXISTS_TAC `1` THEN REWRITE_TAC[] THEN ARITH_TAC; ALL_TAC] THEN
      ASM_SIMP_TAC[BEAL_SB_LOCAL_FLAG_VAL]];
    DISCH_THEN(LABEL_TAC "hp")] THEN
  (* y = (x + y) - x: BEAL_PC_WORLD_HAS_SUB with BEAL_SB_RESIDUE_SUB *)
  W(fun (_,w) -> MP_TAC(ISPECL [`beal_sm_series (Z:beal_sm_cx)`;
    `W:beal_sm_world`; `beal_cut_i c`;
    `\z':I#(B)beal_lm_iota.
        beal_ix_pi_group (beal_cal_coord (beal_spectral_input_m s))
          (\j:idx. ring_additive_group
                     (beal_stap_mod_ring (k:complex ring) m))`;
    rand(rator w);
    `\(z':I#(B)beal_lm_iota) (w:beal_sm_samples).
        ixfun (beal_cal_coord (beal_spectral_input_m s))
          (\j. beal_stap_mod_map k m
                 (ring_add k (x z' w j) (y z' w j):complex))`;
    `\(z':I#(B)beal_lm_iota) (w:beal_sm_samples).
        ixfun (beal_cal_coord (beal_spectral_input_m s))
          (\j. beal_stap_mod_map k m ((x z' w j):complex))`]
   BEAL_PC_WORLD_HAS_SUB)) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [MATCH_MP_TAC BEAL_PC_PROBE_FOCUS THEN ASM_REWRITE_TAC[] THEN
    USE_THEN "ov" (MP_TAC o MATCH_MP BEAL_SM_FLAG_OVERLAP_PROBE) THEN
    REWRITE_TAC[BEAL_SB_OVERLAP_COORDS];
    ALL_TAC] THEN
  MATCH_MP_TAC EQ_IMP THEN AP_TERM_TAC THEN
  REWRITE_TAC[beal_pc_val_sub; FUN_EQ_THM; GSYM group_div;
              GSYM beal_sb_residue] THEN
  MAP_EVERY X_GEN_TAC [`z':I#(B)beal_lm_iota`; `w:beal_sm_samples`] THEN
  ASM_SIMP_TAC[GSYM BEAL_SB_RESIDUE_SUB; BEAL_CAL_COORD_FINITE; beal_sb_residue;
    TR_BASIC_IXFUN_EQ] THEN
  X_GEN_TAC `j:idx` THEN DISCH_TAC THEN AP_TERM_TAC THEN
  MATCH_MP_TAC(RING_RULE `ring_sub r (ring_add r a b) a = b:complex`) THEN
  ASM_SMT_TAC[RING_OF_INTEGERS_SUBSET]);;

type_invention_error := false;;
