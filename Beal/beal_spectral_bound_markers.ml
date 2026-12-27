(* ========================================================================= *)
(* The two bounds of the cost of the shallow markers in a scaled model that  *)
(* the comparison record needs: at a place outside the small set of the      *)
(* scene (far: the echo profile and the Frobenius law of the jet interface   *)
(* give a coupon on every old slot, hence the rebate), and at a small place  *)
(* (near: the leaf pack of a prepared scene pays for the live windows,       *)
(* hence the loss term).                                                     *)
(*                                                                           *)
(*   BEAL_SB_FAR_PLAN_OF_LAWS        the far plan: a plan at the echo depth  *)
(*                                   with d = 0, coupon the echo amount      *)
(*   BEAL_SB_FAR_LAB_OF_LAWS         the bound at a place outside the small  *)
(*                                   set                                     *)
(*   BEAL_SB_LIVE_NEAR               the price of the live windows of a cell *)
(*                                   at a small place                        *)
(*   BEAL_SB_NEAR_LAB                the bound at a small place              *)
(*   BEAL_SB_MARKERS_FROB_INVERSE    a group law in the Galois group (lemma) *)
(*   BEAL_SB_MARKERS_SNAPSHOT        the facts about a snapshot that the two *)
(*                                   plans use (lemma)                       *)
(*                                                                           *)
(* Encoding: that of Beal/beal_spectral_bound_shallow_markers.ml (the state, *)
(* the scaled model Z at the temperature beal_cal_state_kappa st, the pair   *)
(* j, n with j IN A and n < q, the constant family of the environment        *)
(* beal_packet_env (beal_cal_state_ix s A) (beal_cal_state_p st)).           *)
(* - That the discriminant has absolute value 1 at v is                      *)
(*   tr_arith_fin_place_abv k v (ring_of_int k (number_field_discriminant    *)
(*   k)) = &1; the residue prime of v is tr_arith_fin_place_res_prime k v;   *)
(*   the echo depth and the echo amount are beal_sb_echo_depth,              *)
(*   beal_sb_echo_amount of Beal/beal_spectral_bound_marker_error.ml; the    *)
(*   rebate is beal_cal_state_rebate                                         *)
(*   (Beal/beal_spectral_bound_prime_errors.ml); the coupon of the far plan  *)
(*   is \sl. beal_sb_echo_amount (band of s) (kappa of st)                   *)
(*   (beal_packet_slot_band sl) (residue prime of v).                        *)
(* - That k is Galois over Q is galois_extension (subfield_generated k       *)
(*   {},k) I; the window laws are the hypothesis beal_sm_window_laws k v     *)
(*   (beal_cal_state_kappa st) Z; that the scene is prepared is              *)
(*   beal_sb_prepared (:B) (:I) k s z at the types B, I of the scaled model  *)
(*   of the statement; a small place is v IN beal_sb_scene_small z (that v   *)
(*   is a finite place follows from the scaled model: BEAL_SM_FIN_PLACE).    *)
(* - The jet laws (used through BEAL_JB_JET_API_REALIZES_PROFILE_FROB in     *)
(*   BEAL_SB_FAR_PLAN_OF_LAWS). The forms _OF_LAWS have the laws for the     *)
(*   scaled model of the statement as the explicit hypothesis                *)
(*   beal_jb_jet_api k v (beal_cal_state_kappa st) Z (it holds for every     *)
(*   scaled model of a Galois field: BEAL_JETS_JETS of                       *)
(*   Beal/beal_jet_bounds_local_jets.ml); BEAL_SB_FAR_LAB_OF_LAWS is proved  *)
(*   from BEAL_SB_FAR_PLAN_OF_LAWS and BEAL_SB_CELL_PLAN_BOUND.              *)
(* Inputs: Beal/beal_spectral_bound_shallow_markers.ml (beal_sb_cell_plan,   *)
(* BEAL_SB_CELL_WIN_SAVE, BEAL_SB_CELL_WIN_FULL, BEAL_SB_CELL_PLAN_BOUND;    *)
(* through it Beal/beal_spectral_bound_setup.ml,                             *)
(* Beal/beal_spectral_bound_comparison.ml,                                   *)
(* Beal/beal_spectral_bound_marker_error.ml); the jet laws                   *)
(* (Beal/beal_jet_bounds_local_jets.ml).                                     *)
(* Proofs. BEAL_SB_FAR_LAB_OF_LAWS and BEAL_SB_NEAR_LAB:                     *)
(* BEAL_SB_CELL_PLAN_BOUND at the far plan (d = 0, coupon the echo amount;   *)
(* the scene covers the discriminant off the small set:                      *)
(* BEAL_SB_COVERS_DISC) and at the near plan (d = 2 loss, coupon 0, the      *)
(* letter ixinl (ixinr (Ixn 0)) for every slot, by BEAL_SB_CELL_WIN_FULL).   *)
(* Their conclusions are literally the conditions far and near of            *)
(* beal_sb_record (BEAL_SB_RECORD_FAR, _NEAR) at the test price of the       *)
(* scaled model; they are used in                                            *)
(* Beal/beal_spectral_bound_warm_comparisons.ml.                             *)
(* BEAL_SB_FAR_PLAN_OF_LAWS: the first condition of the plan by              *)
(* BEAL_SB_AFFORD_MANY over the Galois group with BEAL_SB_CELL_WIN_FULL      *)
(* (the band of the new slots has the length of the band of s:               *)
(* BEAL_BAND_LEN_SCALE; the cardinality of the Galois group is the degree:   *)
(* GALOIS_EXTENSION_EQ_CARD); the second at the letter ixinl (ixinl          *)
(* (beal_spectral_input_slot_ix s ta)) with ta = beal_packet_slot_sigma sl   *)
(* o beal_frob k v, by BEAL_SB_CELL_WIN_SAVE with BEAL_SB_ECHO_WINDOW,       *)
(* _LE_OLD, then BEAL_WP_WIN_SEES_READ, BEAL_BAND_LID_ZERO,                  *)
(* BEAL_JB_JET_API_REALIZES_PROFILE_FROB with BEAL_SB_ECHO_LOW, and          *)
(* BEAL_SM_REALIZES_PROFILE_MONO with BEAL_SB_ECHO_LE_NEW. The group law     *)
(* (the inverse of beal_packet_slot_sigma sl is beal_frob k v composed with  *)
(* the inverse of ta) is the lemma BEAL_SB_MARKERS_FROB_INVERSE: GROUP_RULE  *)
(* in the Galois group, whose product is composition and whose inverse is    *)
(* the inverse function (GALOIS_GROUP).                                      *)
(* BEAL_SB_LIVE_NEAR: the leaf pack of BEAL_SB_PREPARED_LEAF,                *)
(* BEAL_SB_LEAF_READY at the side sector; BEAL_SB_AFFORD_BASE for the        *)
(* reading of the pack probe at the reductions of the row signals            *)
(* (BEAL_SM_LEAF_PACK_FLOOR, _CAP, BEAL_ANGLE_MASS_SIDE,                     *)
(* BEAL_PACKET_TYPED_SIG, BEAL_STAP_MOD_MAP_IN); BEAL_BAND_INTEGRAL_UP and   *)
(* BEAL_ANGLE_MEM_LEAF_OF_DOUBLE for the band scaled by kappa / 2;           *)
(* BEAL_SB_AFFORD_MANY over the Galois group with BEAL_SB_CELL_WIN_SAVE and  *)
(* BEAL_SM_LEAF_PACK_SUPPLY (a world that sees the pack reading:             *)
(* BEAL_PC_READ_NORMAL, BEAL_PC_WORLD_SEES_READ; the typing and the height   *)
(* of the row signals: BEAL_PC_WORLD_ASSIGNS_TYPED,                          *)
(* BEAL_PC_WORLD_ASSIGNS_ZERO, BEAL_PC_WORLD_AT_MAP); BEAL_SB_AFFORD_TRANS   *)
(* and a ring identity.                                                      *)
(* Junk values: both statements hold as they stand for q = 0 (no cell) and   *)
(* for every sign of the loss; the place v is a finite place and its         *)
(* residue characteristic a prime by the scaled model (BEAL_SM_FIN_PLACE,    *)
(* BEAL_SM_RES_PRIME).                                                       *)
(* Arithmetic priority: real. Natural-number binders (q, n, m) annotated.    *)
(* ========================================================================= *)
(* Pruned for this repository: 6 of the 8 theorems of this file are kept.    *)

type_invention_error := false;;
needs "Beal/pbeal_prelude.ml";;
needs "Beal/beal_prelude.ml";;
needs "Beal/beal_spectral_bound_shallow_markers.ml";;
needs "Beal/beal_jet_bounds_local_jets.ml";;     (* the jet laws *)
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* Far places: the echo profile saves a coupon on one window of every old    *)
(* slot (the window of the Frobenius conjugate of the slot).                 *)
(* ------------------------------------------------------------------------- *)

(* The group law in the proof of BEAL_SB_FAR_PLAN_OF_LAWS: for               *)
(* tau = sigma * frob, sigma^-1 = frob * tau^-1 in the Galois group (the     *)
(* product is composition, the inverse is the inverse function)              *)
let BEAL_SB_MARKERS_FROB_INVERSE = prove
 (`!(k:K ring) sg ph.
        sg IN group_carrier (galois_group (subfield_generated k {},k) I) /\
        ph IN group_carrier (galois_group (subfield_generated k {},k) I)
        ==> (sg o ph) IN
            group_carrier (galois_group (subfield_generated k {},k) I) /\
            inverse sg = ph o inverse (sg o ph)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN CONJ_TAC THENL
   [ASM_SMT_TAC[GROUP_MUL; GALOIS_GROUP];
    MP_TAC(ISPECL
     [`galois_group (subfield_generated (k:K ring) {},k) I`;
      `sg:K->K`; `ph:K->K`]
     (GROUP_RULE
       `!G (x:A) y. x IN group_carrier G /\ y IN group_carrier G
                    ==> group_inv G x =
                        group_mul G y (group_inv G (group_mul G x y))`)) THEN
    ASM_REWRITE_TAC[GALOIS_GROUP]]);;

(* The facts about a snapshot in a scaled model over a Galois extension that *)
(* the plans use: the Galois group is finite, of the cardinality of the      *)
(* degree; the band of the state has the length of the band of s; the        *)
(* packet environments form a family of environments; the slot of an element *)
(* of the Galois group sits on a letter of the state                         *)
let BEAL_SB_MARKERS_SNAPSHOT = prove
 (`!k emb v (Z:beal_sm_cx) s (q:num) A st.
        beal_spectral_field k /\ beal_spectral_input k emb s /\
        galois_extension (subfield_generated k {},k) I /\
        beal_sm_scaled_model k v (beal_cal_state_kappa st) Z /\
        FINITE A /\ beal_cal_state k s q A st
        ==> FINITE (group_carrier (galois_group (subfield_generated k {},k) I)) /\
            CARD (group_carrier (galois_group (subfield_generated k {},k) I)) =
            extension_degree (subfield_generated k {},k) I /\
            beal_band_len (beal_cal_state_band s st) =
            beal_band_len (beal_spectral_input_band s) /\
            beal_pc_envs (\z':I#(B)beal_lm_iota.
              beal_packet_env (beal_cal_state_ix s A) (beal_cal_state_p st)) /\
            (!ta. ta IN group_carrier
                          (galois_group (subfield_generated k {},k) I)
                  ==> ixinl (ixinl (beal_spectral_input_slot_ix s ta)) IN
                      beal_cal_letter (beal_spectral_input_m s) /\
                      beal_packet_slot k (ta,beal_cal_state_band s st))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_SPECTRAL_FIELD_NUMBER_FIELD) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_CAL_STATE_KAPPA_POS) THEN
  REPEAT CONJ_TAC THENL
   [ASM_SMT_TAC[number_field; FINITE_GALOIS_GROUP];
    ASM_SMT_TAC[number_field; GALOIS_EXTENSION_EQ_CARD];
    ASM_SMT_TAC[beal_cal_state_band; BEAL_BAND_LEN_SCALE];
    ASM_SMT_TAC[beal_pc_envs; BEAL_CAL_STATE_ENV_FINITE];
    ASM_SMT_TAC[BEAL_CAL_IN_LETTER; BEAL_CAL_IN_COORD; BEAL_CAL_X_COORD_ROWS; beal_packet_slot;
      BEAL_PACKET_SLOT_CLAUSES; BEAL_SPECTRAL_INPUT_SLOT_IX]]);;

(* The far plan, with the jet laws for the scaled model as an explicit       *)
(* hypothesis                                                                *)
let BEAL_SB_FAR_PLAN_OF_LAWS = prove
 (`!k emb v (Z:beal_sm_cx) s (q:num) A st.
        beal_spectral_field k /\ beal_spectral_input k emb s /\
        galois_extension (subfield_generated k {},k) I /\
        beal_sm_scaled_model k v (beal_cal_state_kappa st) Z /\
        beal_sm_window_laws k v (beal_cal_state_kappa st) Z /\
        beal_jb_jet_api k v (beal_cal_state_kappa st) Z /\
        FINITE A /\ ~(A = {}) /\ beal_cal_state k s q A st /\
        tr_arith_fin_place_abv k v
          (ring_of_int k (number_field_discriminant k)) = &1
        ==> beal_sb_cell_plan k s q A st Z
              (beal_sb_echo_depth (beal_spectral_input_band s) (tr_arith_fin_place_res_prime k v))
              (&0)
              (\sl. beal_sb_echo_amount (beal_spectral_input_band s) (beal_cal_state_kappa st)
                    (beal_packet_slot_band sl)
                      (tr_arith_fin_place_res_prime k v))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_SM_RES_PRIME) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_SM_SERIES) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_SPECTRAL_FIELD_NUMBER_FIELD) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_CAL_STATE_KAPPA_POS) THEN
  MP_TAC(SPEC_ALL BEAL_SB_MARKERS_SNAPSHOT) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `&0 <= beal_sb_echo_depth (beal_spectral_input_band s)
            (tr_arith_fin_place_res_prime (k:complex ring) v)`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[BEAL_SB_ECHO_DEPTH_POS; REAL_LT_IMP_LE]; ALL_TAC] THEN
  REWRITE_TAC[beal_sb_cell_plan] THEN CONJ_TAC THENL
   [REPEAT STRIP_TAC THEN REWRITE_TAC[beal_sb_cell_live] THEN
    GEN_REWRITE_TAC RAND_CONV
     [REAL_ARITH `w * (n * l - &0) = n * w * l`] THEN
    ASM_SMT_TAC[BEAL_SB_AFFORD_MANY; BEAL_PC_READ_BOT; BEAL_SB_CELL_WIN; BEAL_SB_CELL_WIN_FULL;
      BEAL_PACKET_SLOT_CLAUSES];
    ALL_TAC] THEN
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`k:complex ring`;
    `beal_packet_slot_sigma (sl:(complex->complex)#beal_band)`;
    `beal_frob (k:complex ring) v`] BEAL_SB_MARKERS_FROB_INVERSE) THEN
  ANTS_TAC THENL
   [ASM_SMT_TAC[BEAL_FROB; BEAL_PACKET_SLOT_SIGMA];
    ALL_TAC] THEN
  ABBREV_TAC
   `ta = beal_packet_slot_sigma (sl:(complex->complex)#beal_band) o
         beal_frob (k:complex ring) v` THEN
  STRIP_TAC THEN
  EXISTS_TAC `ixinl (ixinl (beal_spectral_input_slot_ix s ta)):idx` THEN
  ASM_SIMP_TAC[beal_sb_echo_amount] THEN
  MATCH_MP_TAC BEAL_SB_CELL_WIN_SAVE THEN
  MAP_EVERY EXISTS_TAC
   [`emb:(complex->bool)->complex->real`; `v:complex->bool`; `q:num`] THEN
  ASM_SIMP_TAC[BEAL_SB_ECHO_WINDOW; BEAL_SB_ECHO_LE_OLD] THEN CONJ_TAC THENL
   [ASM_SIMP_TAC[BEAL_SB_CELL_LIVE];
    ALL_TAC] THEN
  REPEAT GEN_TAC THEN
  REWRITE_TAC[beal_pc_world_sees; beal_sb_cell_live; BEAL_SB_CELL_FSUP_APPLY;
              BEAL_SB_CELL_BOT_APPLY; o_THM] THEN
  DISCH_THEN(CONJUNCTS_THEN2 STRIP_ASSUME_TAC
    (MP_TAC o SPEC `ta:complex->complex`)) THEN
  ASM_REWRITE_TAC[beal_sb_cell_win; BEAL_PACKET_SLOT_CLAUSES] THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_CAL_STATE_PACKET) THEN
  ASM_SIMP_TAC[REWRITE_RULE[beal_pc_world_sees] BEAL_WP_WIN_SEES_READ; BEAL_CAL_STATE_ENV_FINITE;
    BEAL_PACKET_MARKER_WIN; BEAL_CAL_STATE_IX_FINITE; BEAL_CAL_IN_STATE_IX;
    BEAL_PACKET_MARKER_WIN_CLAUSES; BEAL_BAND_LID_ZERO; BEAL_PACKET_SLOT_CLAUSES] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[beal_pc_val]) THEN
  ASM_REWRITE_TAC[RESTRICTION] THEN DISCH_TAC THEN
  FIRST_ASSUM(MATCH_MP_TAC o MATCH_MP BEAL_JB_JET_API_REALIZES_PROFILE_FROB) THEN
  ASM_SIMP_TAC[BEAL_SB_ECHO_WINDOW; BEAL_SB_ECHO_LOW] THEN
  MATCH_MP_TAC BEAL_SM_REALIZES_PROFILE_MONO THEN
  MAP_EVERY EXISTS_TAC
   [`v:complex->bool`; `beal_cal_state_kappa st`;
    `beal_band_up
       (beal_angle_leaf (beal_packet_angle (beal_cal_state_p st))
          (beal_cal_state_band s st))
       (&0)
       (beal_sb_echo_depth (beal_spectral_input_band s)
          (tr_arith_fin_place_res_prime (k:complex ring) v))`] THEN
  ASM_SIMP_TAC[BEAL_PROF_WINDOW_TO_RADIAL; BEAL_BAND_WINDOW_UP; BEAL_PROF_WINDOW_DILATE;
    BEAL_SB_ECHO_WINDOW; BEAL_SB_ECHO_P_POS; beal_cal_state_band; BEAL_SB_ECHO_LE_NEW]);;

(* The bound at a far place, with the jet laws for the scaled model as an    *)
(* explicit hypothesis                                                       *)
let BEAL_SB_FAR_LAB_OF_LAWS = prove
 (`!k emb v (Z:beal_sm_cx) s (q:num) A z st (m:num) H.
        beal_spectral_field k /\ beal_spectral_input k emb s /\
        galois_extension (subfield_generated k {},k) I /\
        beal_sm_scaled_model k v (beal_cal_state_kappa st) Z /\
        beal_sm_window_laws k v (beal_cal_state_kappa st) Z /\
        beal_jb_jet_api k v (beal_cal_state_kappa st) Z /\
        FINITE A /\ ~(A = {}) /\ beal_cal_state k s q A st /\
        beal_sb_scene k s z /\
        ~(v IN beal_sb_scene_small z) /\
        beal_sb_ready s q A z st m H
        ==> beal_cal_state_cost s q A st (beal_sm_test_price k v (beal_cal_state_kappa st) Z)
              (beal_sb_shallow k s q A st
                 (beal_sb_echo_depth (beal_spectral_input_band s) (tr_arith_fin_place_res_prime k
                       v))) <=
            beal_sb_cap_at k s A st
              (beal_sb_echo_depth (beal_spectral_input_band s) (tr_arith_fin_place_res_prime k v)) -
            beal_cal_state_rebate s A st (tr_arith_fin_place_res_prime k v)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_SM_FIN_PLACE) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_SM_RES_PRIME) THEN
  MP_TAC(INST
   [`beal_sb_echo_depth (beal_spectral_input_band s)
       (tr_arith_fin_place_res_prime (k:complex ring) v)`,`l:real`;
    `&0`,`d:real`;
    `\sl:((complex->complex)#beal_band). beal_sb_echo_amount (beal_spectral_input_band s)
          (beal_cal_state_kappa st) (beal_packet_slot_band sl)
                  (tr_arith_fin_place_res_prime (k:complex ring) v)`,
    `coupon:(complex->complex)#beal_band->real`]
   (SPEC_ALL BEAL_SB_CELL_PLAN_BOUND)) THEN
  ASM_SMT_TAC[BEAL_SB_ECHO_DEPTH_POS; BEAL_SB_FAR_PLAN_OF_LAWS;
    BEAL_SB_SCENE_COVERS; BEAL_SB_COVERS_DISC; beal_cal_state_rebate]);;

(* ------------------------------------------------------------------------- *)
(* Near places: the leaf pack of a prepared scene pays for the live windows. *)
(* ------------------------------------------------------------------------- *)

let BEAL_SB_LIVE_NEAR = prove
 (`!k emb v (Z:beal_sm_cx) s (q:num) A z st j (n:num) b.
        beal_spectral_field k /\ beal_spectral_input k emb s /\
        galois_extension (subfield_generated k {},k) I /\
        beal_sm_scaled_model k v (beal_cal_state_kappa st) Z /\
        beal_sm_window_laws k v (beal_cal_state_kappa st) Z /\
        FINITE A /\ ~(A = {}) /\ beal_cal_state k s q A st /\
        beal_sb_scene k s z /\
        beal_sb_prepared (:B) (:I) k s z /\
        v IN beal_sb_scene_small z /\
        j IN A /\ n < q
        ==> beal_sb_afford (beal_sm_series Z) (\z'. (beal_packet_env (beal_cal_state_ix s A)
              (beal_cal_state_p st)))
              (beal_sb_cell_live k s A st Z (beal_sb_scene_low z) j n b)
              (beal_pc_read_bot (beal_sm_series Z) (\z'. (beal_packet_env (beal_cal_state_ix s A)
                    (beal_cal_state_p st))))
              (beal_angle_omega (beal_packet_angle (beal_cal_state_p st)) *
               (&(extension_degree (subfield_generated k {},k) I) * beal_sb_cell_limit s st
                     (beal_sb_scene_low z) -
                &2 * beal_sb_scene_loss z v))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MAP_EVERY (fun th -> FIRST_ASSUM(ASSUME_TAC o MATCH_MP th))
   [BEAL_SM_FIN_PLACE; BEAL_SM_SERIES; BEAL_SPECTRAL_FIELD_NUMBER_FIELD;
    BEAL_CAL_STATE_KAPPA_POS; BEAL_SB_SCENE_LOW_POS; BEAL_CAL_STATE_PACKET] THEN
  MP_TAC(SPEC_ALL BEAL_SB_MARKERS_SNAPSHOT) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!i. i IN beal_spectral_input_rows s
        ==> ixpair j (ixinl (ixinl i)) IN beal_cal_state_ix s A`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[BEAL_CAL_IN_STATE_IX; BEAL_CAL_IN_LETTER; BEAL_CAL_IN_COORD;
                 BEAL_CAL_X_COORD_ROWS];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:complex ring`; `s:beal_input`; `v:complex->bool`;
    `beal_sb_scene_low z`; `beal_sb_scene_loss z (v:complex->bool)`;
    `beal_cal_state_kappa st`; `Z:beal_sm_cx`;
    `beal_angle_side (beal_packet_angle (beal_cal_state_p st)) b`]
   BEAL_SB_LEAF_READY) THEN
  ANTS_TAC THENL
   [ASM_SMT_TAC[BEAL_SB_PREPARED_LEAF];
    DISCH_THEN(CHOOSE_THEN ASSUME_TAC)] THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_SM_LEAF_PACK_NE) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_SM_LEAF_PACK_PROBE) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_SM_LEAF_PACK_FLOOR) THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP BEAL_SM_LEAF_PACK_CAP) THEN
  REWRITE_TAC[BEAL_ANGLE_MASS_SIDE; GSYM BEAL_SM_SERIES_U] THEN DISCH_TAC THEN
  ABBREV_TAC `N = beal_sm_leaf_pack_n (lp:num#(beal_sm_world-> beal_sm_value-> bool))` THEN
  ABBREV_TAC
   `P = beal_sm_leaf_pack_probe (lp:num#(beal_sm_world-> beal_sm_value-> bool))` THEN
  SUBGOAL_THEN
   `!i c. i IN beal_spectral_input_rows s /\
          c IN beal_cone_env_carrier
                 (beal_packet_env (beal_cal_state_ix s A) (beal_cal_state_p st))
          ==> beal_packet_sig (beal_cal_state_ix s A) (beal_cal_state_p st)
                (ixpair j (ixinl (ixinl i))) b n c IN
              ring_carrier (ring_of_integers k)`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[BEAL_PACKET_SIG; BEAL_CAL_STATE_IX_FINITE; BEAL_PACKET_ENV_CARRIER];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `beal_cone_env_typed
      (beal_packet_env (beal_cal_state_ix s A) (beal_cal_state_p st))
      (beal_angle_side (beal_packet_angle (beal_cal_state_p st)) b)
      (\x. ixfun (beal_spectral_input_rows s)
             (\i. beal_stap_mod_map k N
                    (beal_packet_sig (beal_cal_state_ix s A)
                       (beal_cal_state_p st)
                       (ixpair j (ixinl (ixinl i))) b n x)))`
  ASSUME_TAC THENL
   [REWRITE_TAC[beal_cone_env_typed] THEN
    MAP_EVERY X_GEN_TAC [`x:idx`; `x':idx`] THEN DISCH_TAC THEN
    SIMP_TAC[TR_BASIC_IXFUN_EQ; BEAL_SPECTRAL_INPUT_ROWS_FINITE] THEN
    X_GEN_TAC `i:idx` THEN DISCH_TAC THEN AP_TERM_TAC THEN
    MP_TAC(ISPECL
     [`beal_cal_state_ix s A`; `beal_cal_state_p st`;
      `ixpair j (ixinl (ixinl i)):idx`; `b:bool`; `n:num`]
     BEAL_PACKET_TYPED_SIG) THEN
    ASM_SMT_TAC[BEAL_CAL_STATE_IX_FINITE; beal_cone_env_typed];
    ALL_TAC] THEN
  ABBREV_TAC
   `R = beal_pc_probe_read
          (beal_sm_series
             (Z:beal_sm_cx))
          (beal_angle_side (beal_packet_angle (beal_cal_state_p st)) b)
          (\z':I#(B)beal_lm_iota.
              beal_ix_pi_group (beal_spectral_input_rows s)
                (\j:idx. ring_additive_group (beal_stap_mod_ring k N)))
          (\z':I#(B)beal_lm_iota.
              beal_packet_env (beal_cal_state_ix s A) (beal_cal_state_p st))
          P
          (\(z':I#(B)beal_lm_iota) x.
              ixfun (beal_spectral_input_rows s)
                (\i. beal_stap_mod_map k N
                       (beal_packet_sig (beal_cal_state_ix s A)
                          (beal_cal_state_p st)
                          (ixpair j (ixinl (ixinl i))) b n x)))` THEN
  SUBGOAL_THEN
   `beal_pc_read
      (beal_sm_series (Z:beal_sm_cx))
      (\z':I#(B)beal_lm_iota.
          beal_packet_env (beal_cal_state_ix s A) (beal_cal_state_p st)) R`
  (LABEL_TAC "rd") THENL
   [ASM_SMT_TAC[BEAL_PC_PROBE_READ; BEAL_IX_PI_GROUP; BEAL_SPECTRAL_INPUT_ROWS_FINITE;
     TR_BASIC_IXFUN_IN_IXPI; RING_ADDITIVE_GROUP; BEAL_STAP_MOD_MAP_IN];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `beal_angle_omega (beal_packet_angle (beal_cal_state_p st)) *
    (&(extension_degree (subfield_generated (k:complex ring) {},k) I) *
     beal_sb_cell_limit s st (beal_sb_scene_low z) -
     &2 * beal_sb_scene_loss z (v:complex->bool)) =
    &(CARD (group_carrier
              (galois_group (subfield_generated (k:complex ring) {},k) I))) *
    (beal_angle_omega (beal_packet_angle (beal_cal_state_p st)) *
     (beal_sb_cell_limit s st (beal_sb_scene_low z) -
      beal_meas_integral_on beal_prof_log_haar (:real)
        (beal_band_up
           (beal_band_scale (beal_spectral_input_band s)
                            (beal_cal_state_kappa st / &2))
           (&0) (beal_sb_scene_low z)))) +
    beal_angle_omega (beal_packet_angle (beal_cal_state_p st)) *
    (&(extension_degree (subfield_generated (k:complex ring) {},k) I) *
     beal_band_len (beal_spectral_input_band s) * beal_sb_scene_low z -
     &2 * beal_sb_scene_loss z (v:complex->bool))`
  SUBST1_TAC THENL
   [MP_TAC(ISPECL
     [`beal_band_scale (beal_spectral_input_band s)
                       (beal_cal_state_kappa st / &2)`;
      `&0`; `beal_sb_scene_low z`] BEAL_BAND_INTEGRAL_UP) THEN
    REWRITE_TAC[REAL_SUB_RZERO; ETA_AX] THEN DISCH_THEN SUBST1_TAC THEN
    ASM_SIMP_TAC[BEAL_BAND_LEN_SCALE; REAL_HALF;
                 REAL_ARITH `&0 < l ==> max (&0) l = l`] THEN
    CONV_TAC REAL_RING;
    ALL_TAC] THEN
  (* the live windows over R (BEAL_SB_AFFORD_MANY), R over the bottom        *)
  (* reading (BEAL_SB_AFFORD_BASE)                                           *)
  MATCH_MP_TAC BEAL_SB_AFFORD_TRANS THEN
  EXISTS_TAC `R:beal_sm_world-> beal_sm_value->bool` THEN
  CONJ_TAC THENL
   [ALL_TAC;
    EXPAND_TAC "R" THEN
    ASM_SIMP_TAC[BEAL_SB_AFFORD_BASE; EVENTUALLY_TRUE; BEAL_IX_PI_GROUP;
      BEAL_SPECTRAL_INPUT_ROWS_FINITE; TR_BASIC_IXFUN_IN_IXPI;
      RING_ADDITIVE_GROUP; BEAL_STAP_MOD_MAP_IN]] THEN
  REWRITE_TAC[beal_sb_cell_live] THEN MATCH_MP_TAC BEAL_SB_AFFORD_MANY THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THEN
  X_GEN_TAC `ta:complex->complex` THEN DISCH_TAC THENL
   [ASM_SIMP_TAC[BEAL_SB_CELL_WIN];
    ALL_TAC] THEN
  MATCH_MP_TAC BEAL_SB_CELL_WIN_SAVE THEN
  MAP_EVERY EXISTS_TAC
   [`emb:(complex->bool)->complex->real`; `v:complex->bool`; `q:num`] THEN
  ASM_SIMP_TAC[BEAL_PACKET_SLOT_CLAUSES; REAL_LT_IMP_LE;
               BEAL_BAND_WINDOW_UP] THEN
  CONJ_TAC THENL
   [X_GEN_TAC `r:real` THEN DISCH_TAC THEN REWRITE_TAC[BEAL_BAND_UP] THEN
    COND_CASES_TAC THENL [ALL_TAC; COND_CASES_TAC THEN REAL_ARITH_TAC] THEN
    SUBGOAL_THEN
     `r IN beal_band_set
             (beal_angle_leaf (beal_packet_angle (beal_cal_state_p st))
                              (beal_cal_state_band s st))`
     (fun th -> REWRITE_TAC[th; REAL_LE_REFL]) THEN
    MATCH_MP_TAC BEAL_ANGLE_MEM_LEAF_OF_DOUBLE THEN POP_ASSUM MP_TAC THEN
    ASM_SIMP_TAC[beal_cal_state_band; BEAL_BAND_MEM_SCALE; REAL_HALF;
      REAL_FIELD `&0 < k ==> (&2 * r) / k = r / (k / &2)`];
    ALL_TAC] THEN
  (* a world that sees R: BEAL_PC_READ_NORMAL, BEAL_PC_WORLD_SEES_READ *)
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th ->
    ASSUME_TAC(REWRITE_RULE[beal_pc_world_sees] th) THEN MP_TAC th) THEN
  USE_THEN "rd" (fun rd -> FIRST_ASSUM(fun h ->
    MP_TAC(MATCH_MP BEAL_PC_READ_NORMAL (CONJ rd h)))) THEN
  REWRITE_TAC[beal_pc_val] THEN STRIP_TAC THEN EXPAND_TAC "R" THEN
  ASM_SIMP_TAC[BEAL_PC_WORLD_SEES_READ; beal_pc_val; EVENTUALLY_TRUE;
    BEAL_IX_PI_GROUP; BEAL_SPECTRAL_INPUT_ROWS_FINITE;
    TR_BASIC_IXFUN_IN_IXPI; RING_ADDITIVE_GROUP; BEAL_STAP_MOD_MAP_IN] THEN
  DISCH_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP BEAL_SM_LEAF_PACK_SUPPLY) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SPECL [`W:beal_sm_world`;
    `\(i:idx) (z':I#(B)beal_lm_iota) (w:beal_sm_samples).
        beal_packet_sig (beal_cal_state_ix s A) (beal_cal_state_p st)
          (ixpair j (ixinl (ixinl i))) b n
          ((x:beal_sm_value)
             z' w)`;
    `ta:complex->complex`]) THEN
  REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
  REPEAT CONJ_TAC THENL
   [ASM_SIMP_TAC[];
    X_GEN_TAC `i:idx` THEN DISCH_TAC THEN
    MATCH_MP_TAC BEAL_PC_WORLD_ASSIGNS_TYPED THEN
    EXISTS_TAC
     `\z':I#(B)beal_lm_iota.
         beal_packet_env (beal_cal_state_ix s A) (beal_cal_state_p st)` THEN
    ASM_SMT_TAC[ALWAYS_EVENTUALLY; BEAL_PACKET_TYPED_SIG; BEAL_CAL_STATE_IX_FINITE];
    ASM_SIMP_TAC[BEAL_PC_WORLD_AT_MAP; BEAL_PC_WORLD_ASSIGNS_ZERO]]);;

let BEAL_SB_NEAR_LAB = prove
 (`!k emb v (Z:beal_sm_cx) s (q:num) A z st (m:num) H.
        beal_spectral_field k /\ beal_spectral_input k emb s /\
        galois_extension (subfield_generated k {},k) I /\
        beal_sm_scaled_model k v (beal_cal_state_kappa st) Z /\
        beal_sm_window_laws k v (beal_cal_state_kappa st) Z /\
        FINITE A /\ ~(A = {}) /\ beal_cal_state k s q A st /\
        beal_sb_scene k s z /\
        beal_sb_prepared (:B) (:I) k s z /\
        v IN beal_sb_scene_small z /\
        beal_sb_ready s q A z st m H
        ==> beal_cal_state_cost s q A st (beal_sm_test_price k v (beal_cal_state_kappa st) Z)
              (beal_sb_shallow k s q A st (beal_sb_scene_low z)) <=
            beal_sb_cap_at k s A st (beal_sb_scene_low z) -
            &4 * beal_sb_scene_loss z v`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_SB_SCENE_LOW_POS) THEN
  MP_TAC(INST
   [`beal_sb_scene_low z`,`l:real`; `&2 * beal_sb_scene_loss z v`,`d:real`;
    `\sl:((complex->complex)#beal_band). &0`,
    `coupon:(complex->complex)#beal_band->real`]
   (SPEC_ALL BEAL_SB_CELL_PLAN_BOUND)) THEN
  ASM_SIMP_TAC[REAL_LT_IMP_LE] THEN ANTS_TAC THENL
   [REWRITE_TAC[beal_sb_cell_plan; REAL_SUB_RZERO] THEN CONJ_TAC THENL
     [REPEAT STRIP_TAC THEN ASM_SIMP_TAC[BEAL_SB_LIVE_NEAR];
      REPEAT GEN_TAC THEN
      STRIP_TAC THEN EXISTS_TAC `ixinl (ixinr (Ixn 0)):idx` THEN
      SUBGOAL_THEN `ixinl (ixinr (Ixn 0)) IN (beal_cal_letter (beal_spectral_input_m s))`
            ASSUME_TAC THENL
       [REWRITE_TAC[BEAL_CAL_IN_LETTER; BEAL_CAL_IN_COORD; ixnums;
                    IN_IMAGE; IN_ELIM_THM] THEN
        EXISTS_TAC `0` THEN REWRITE_TAC[] THEN ARITH_TAC;
        ALL_TAC] THEN
      ASM_SMT_TAC[BEAL_SM_SERIES; beal_pc_envs; BEAL_CAL_STATE_ENV_FINITE; BEAL_SB_AFFORD_OVER;
        BEAL_SB_CELL_WIN_FULL; BEAL_PC_READ_BOT; BEAL_PC_READ_BOT_LE;
        BEAL_SB_CELL_WIN; BEAL_SB_CELL_LIVE]];
    REWRITE_TAC[beal_wp_multiset_sum; REAL_MUL_RZERO; SUM_0; real_div; REAL_MUL_LZERO] THEN
    REAL_ARITH_TAC]);;

type_invention_error := false;;
