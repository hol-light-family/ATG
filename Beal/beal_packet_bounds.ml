(* ========================================================================= *)
(* Bounds for the readings of the markers of a packet in a scaled model with *)
(* the window laws.                                                          *)
(* The reading of a marker is below the full reading at its depth            *)
(* (BEAL_PACKET_READ_MARKER_LE_TAP; for the markers of a family of multisets *)
(* of slots: BEAL_PACKET_READ_MARKERS_LE_TAP), and the price of raising the  *)
(* depth from g to h is at most 2 q omega len (h - g)                        *)
(* (BEAL_PACKET_READ_MARKER_UB; omega is beal_angle_omega of the angle of    *)
(* the packet, len is beal_band_len of the leaf band of the slot).           *)
(*                                                                           *)
(* Encoding (that of Beal/beal_packet_sees.ml and                            *)
(* Beal/beal_window_price_local.ml).                                         *)
(* - Z:beal_sm is the scaled model, with beal_sm_scaled_model k v kappa Z;   *)
(*   the window laws are the HYPOTHESIS beal_sm_window_laws k v kappa Z of   *)
(*   all three theorems (Beal/beal_profile_rules.ml); the proofs cite no     *)
(*   law.                                                                    *)
(* - The readings are beal_wp_test_read k v kappa Z (beal_packet_env A P) t; *)
(*   the order of readings is beal_pc_read_le R S; the bottom reading is     *)
(*   beal_pc_read_bot (beal_sm_series Z) (\z. beal_packet_env A P); the full *)
(*   reading at depth h is the tap of the identity,                          *)
(*   beal_pc_read_tap (beal_sm_series Z) (\z. beal_packet_env A P)           *)
(*   (beal_cone_up h) (\(z:beal_sm_iota) (x:idx). x), the form of            *)
(*   Beal/beal_packet_full.ml; that the price of raising S to R is at most   *)
(*   the constant c is                                                       *)
(*   beal_pc_read_ub (beal_sm_series Z) (\z. beal_packet_env A P) R S        *)
(*   (\z. c).                                                                *)
(* - The typing is explicit: FINITE A, beal_packet k q A P, a IN A,          *)
(*   beal_packet_slot k s, !a. a IN A ==> beal_packet_slots k (ss a). q:num  *)
(*   is the batch length, &q its cast.                                       *)
(* Inputs: Beal/beal_packet_sees.ml (BEAL_PACKET_READ_MARKER,                *)
(* BEAL_PACKET_SEES_MARKERS_IFF), Beal/beal_window_price_local.ml            *)
(* (BEAL_WP_WIN_READ_LE_TAP, BEAL_WP_WIN_READ_UB).                           *)
(* Proofs. BEAL_PACKET_READ_MARKER_LE_TAP: BEAL_PACKET_READ_MARKER; a finite *)
(* sup is below R when each member is (the definitions of beal_pc_read_le,   *)
(* beal_pc_read_fsup and beal_pc_read_bot; the world and the typing of x     *)
(* come from BEAL_PC_READ_NORMAL of the tap, by BEAL_PC_NORMAL_TAC);         *)
(* BEAL_WP_WIN_READ_LE_TAP at slope 0 with BEAL_PACKET_MARKER_WIN; then from *)
(* the tap of the signal to the identity tap by BEAL_PC_WORLD_SEES_TAP on    *)
(* both sides and BEAL_PC_WORLD_AT_MAP. BEAL_PACKET_READ_MARKER_UB:          *)
(* BEAL_PACKET_READ_MARKER twice, BEAL_PC_READ_UB_FINSET_SUP over (:bool)    *)
(* and over {i | i < q} with BEAL_WP_WIN_READ_UB (the cut of a marker window *)
(* is beal_cut_full (side b), of mass omega: BEAL_PACKET_MARKER_WIN_CLAUSES, *)
(* BEAL_CUT_FULL_J, BEAL_ANGLE_MASS_SIDE) and the sums of constants          *)
(* (CARD (:bool) = 2, CARD {i | i < q} = q).                                 *)
(* BEAL_PACKET_READ_MARKERS_LE_TAP: the definition of beal_pc_read_le,       *)
(* BEAL_PACKET_SEES_MARKERS_IFF (the world and the typing of x come from     *)
(* BEAL_PC_READ_NORMAL of the tap, by BEAL_PC_NORMAL_TAC; the carrier of the *)
(* environment by BEAL_PACKET_ENV_CARRIER), BEAL_PACKET_READ_MARKER_LE_TAP   *)
(* with BEAL_PACKET_SLOTS_MEM.                                               *)
(* Arithmetic priority: real. Natural-number binder (q) annotated.           *)
(* ========================================================================= *)
(* Pruned for this repository: 3 of the 5 theorems of this file are kept.    *)

type_invention_error := false;;
needs "Beal/pbeal_prelude.ml";;
needs "Beal/beal_prelude.ml";;
needs "Beal/beal_packet_sees.ml";;
needs "Beal/beal_window_price_local.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

let BEAL_PACKET_READ_MARKER_LE_TAP = prove
 (`!(k:K ring) v kappa (Z:beal_sm) (q:num) A P a s h.
        beal_sm_scaled_model k v kappa Z /\
        beal_sm_window_laws k v kappa Z /\
        FINITE A /\
        beal_packet k q A P /\
        a IN A /\
        beal_packet_slot k s
        ==> beal_pc_read_le
              (beal_wp_test_read k v kappa Z (beal_packet_env A P)
                 (beal_packet_marker k q A P a s h))
              (beal_pc_read_tap (beal_sm_series Z) (\z. beal_packet_env A P)
                 (beal_cone_up h) (\(z:beal_sm_iota) (x:idx). x))`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_SM_SERIES) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_SM_NUMBER_FIELD) THEN
  MP_TAC(SPEC_ALL BEAL_PACKET_ENV_FINITE) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  ASM_SIMP_TAC[BEAL_PACKET_READ_MARKER; beal_pc_read_le] THEN
  REPEAT GEN_TAC THEN
  DISCH_TAC THEN
  BEAL_PC_NORMAL_TAC[] THEN
  ASM_SIMP_TAC[beal_pc_read_fsup; beal_pc_read_bot; IN_UNIV;
    IN_ELIM_THM] THEN
  MAP_EVERY X_GEN_TAC [`b:bool`; `i:num`] THEN DISCH_TAC THEN
  MP_TAC(ISPECL
   [`k:K ring`; `v:K->bool`; `kappa:real`; `Z:beal_sm`;
    `beal_packet_env A (P:beal_packet)`;
    `beal_packet_marker_win (k:K ring) A P a s b i`;
    `beal_angle_leaf (beal_packet_angle (P:beal_packet))
                     (beal_packet_slot_band (s:beal_packet_slot))`;
    `h:real`; `&0`] BEAL_WP_WIN_READ_LE_TAP) THEN
  ASM_SMT_TAC[beal_pc_read_le; BEAL_PC_WORLD_SEES_TAP;
    beal_pc_world_sees; BEAL_PC_WORLD_AT_MAP; BEAL_PACKET_MARKER_WIN;
      beal_pc_envs]);;

let BEAL_PACKET_READ_MARKER_UB = prove
 (`!(k:K ring) v kappa (Z:beal_sm) (q:num) A P a s g h.
        beal_sm_scaled_model k v kappa Z /\
        beal_sm_window_laws k v kappa Z /\
        FINITE A /\
        beal_packet k q A P /\
        a IN A /\
        beal_packet_slot k s /\
        g <= h
        ==> beal_pc_read_ub (beal_sm_series Z) (\z. beal_packet_env A P)
              (beal_wp_test_read k v kappa Z (beal_packet_env A P)
                 (beal_packet_marker k q A P a s h))
              (beal_wp_test_read k v kappa Z (beal_packet_env A P)
                 (beal_packet_marker k q A P a s g))
              (\z. &2 * &q * beal_angle_omega (beal_packet_angle P) *
                   beal_band_len (beal_angle_leaf (beal_packet_angle P)
                                                  (beal_packet_slot_band s)) *
                   (h - g))`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_SM_SERIES) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_SM_NUMBER_FIELD) THEN
  MP_TAC(SPEC_ALL BEAL_PACKET_ENV_FINITE) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  ASM_SIMP_TAC[BEAL_PACKET_READ_MARKER] THEN
  SUBGOAL_THEN
   `(\z:beal_sm_iota.
        &2 * &q * beal_angle_omega (beal_packet_angle (P:beal_packet)) *
        beal_band_len (beal_angle_leaf (beal_packet_angle P)
                                       (beal_packet_slot_band
                                          (s:beal_packet_slot))) *
        (h - g)) =
    (\z. sum (:bool)
            (\b. (\b z. sum {i:num | i < q}
                           (\i. (\i (z:beal_sm_iota).
                                    beal_cone_sector_mass
                                      (beal_cut_j (beal_wp_win_cut
                                         (beal_packet_marker_win (k:K ring)
                                            A P a s b i))) *
                                    beal_band_len
                                      (beal_angle_leaf (beal_packet_angle P)
                                         (beal_packet_slot_band s)) *
                                    (h - g)) i z)) b z))`
  SUBST1_TAC THENL
   [ASM_SIMP_TAC[BEAL_PACKET_MARKER_WIN_CLAUSES; BEAL_CUT_FULL_J;
      BEAL_ANGLE_MASS_SIDE; SUM_CONST; FINITE_BOOL; CARD_BOOL;
      FINITE_NUMSEG_LT; CARD_NUMSEG_LT];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!b (i:num) t.
        i < q
        ==> beal_pc_read (beal_sm_series (Z:beal_sm))
              (\z. beal_packet_env A (P:beal_packet))
              (beal_wp_win_read Z (beal_packet_env A P)
                 (beal_packet_marker_win (k:K ring) A P a s b i)
                 (beal_angle_leaf (beal_packet_angle P)
                                  (beal_packet_slot_band s)) t (&0))`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[BEAL_WP_WIN_READ; BEAL_PACKET_MARKER_WIN];
    ALL_TAC] THEN
  MATCH_MP_TAC BEAL_PC_READ_UB_FINSET_SUP THEN
  ASM_SIMP_TAC[FINITE_BOOL; IN_UNIV; beal_pc_envs; BEAL_PC_READ_FSUP;
    FINITE_NUMSEG_LT; IN_ELIM_THM] THEN
  X_GEN_TAC `b:bool` THEN
  MATCH_MP_TAC BEAL_PC_READ_UB_FINSET_SUP THEN
  ASM_SIMP_TAC[FINITE_NUMSEG_LT; IN_ELIM_THM; beal_pc_envs] THEN
  X_GEN_TAC `i:num` THEN DISCH_TAC THEN
  MATCH_MP_TAC BEAL_WP_WIN_READ_UB THEN
  MAP_EVERY EXISTS_TAC [`k:K ring`; `v:K->bool`; `kappa:real`] THEN
  ASM_SIMP_TAC[BEAL_PACKET_MARKER_WIN]);;

let BEAL_PACKET_READ_MARKERS_LE_TAP = prove
 (`!(k:K ring) v kappa (Z:beal_sm) (q:num) A P ss h.
        beal_sm_scaled_model k v kappa Z /\
        beal_sm_window_laws k v kappa Z /\
        FINITE A /\
        beal_packet k q A P /\
        (!a. a IN A ==> beal_packet_slots k (ss a))
        ==> beal_pc_read_le
              (beal_wp_test_read k v kappa Z (beal_packet_env A P)
                 (beal_packet_markers k q A P ss h))
              (beal_pc_read_tap (beal_sm_series Z) (\z. beal_packet_env A P)
                 (beal_cone_up h) (\(z:beal_sm_iota) (x:idx). x))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[beal_pc_read_le] THEN
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  BEAL_PC_NORMAL_TAC[BEAL_PACKET_ENV_FINITE; BEAL_SM_SERIES] THEN
  MP_TAC(SPEC_ALL BEAL_PACKET_SEES_MARKERS_IFF) THEN
  ASM_SIMP_TAC[beal_pc_world_sees; GSYM BEAL_PACKET_ENV_CARRIER] THEN
  DISCH_THEN SUBST1_TAC THEN
  ASM_SMT_TAC[BEAL_PACKET_READ_MARKER_LE_TAP; beal_pc_read_le;
    BEAL_PACKET_SLOTS_MEM]);;

type_invention_error := false;;
