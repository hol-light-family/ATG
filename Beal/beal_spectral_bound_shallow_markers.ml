(* ========================================================================= *)
(* The cost of the shallow markers of a snapshot in a scaled model: the      *)
(* reading of the shallow markers is below the sup of the cells; a plan (a   *)
(* price of the live windows of each cell and a coupon on one window of each *)
(* old slot) bounds the cost of the shallow markers by the marker budget at  *)
(* the depth minus the savings.                                              *)
(*                                                                           *)
(*   beal_sb_cell_win k s A st Z l j n b i sl   one leaf window              *)
(*   beal_sb_cell_live k s A st Z l j n b       the live windows of a cell   *)
(*   beal_sb_cell_full k s A st Z l j n b       the cell: the windows of its *)
(*                                              old slots and the live ones  *)
(*   beal_sb_cell_limit s st l                  the allowed capacity of each *)
(*                                              window after dividing by     *)
(*                                              side mass                    *)
(*   beal_sb_cell_plan k s q A st Z l d coupon  a plan                       *)
(*   BEAL_SB_CELL_WIN, _LIVE, _FULL             the three are readings       *)
(*   BEAL_SB_CELL_SHALLOW_LE                    the reading of the shallow   *)
(*                                              markers is below the sup of  *)
(*                                              the cells                    *)
(*   BEAL_SB_CELL_PLAN_LIVE_COST, _USE_COUPON   the two conditions of a plan *)
(*   BEAL_SB_CELL_LENGTH_LIMIT                  the length of a leaf band    *)
(*                                              times l is below the limit   *)
(*   BEAL_SB_CELL_WIN_SAVE, _WIN_FULL           the price of a window, with  *)
(*                                              and without a saving         *)
(*   BEAL_SB_CELL_PLAN_OLD_COST, _FULL_COST     under a plan: the price of   *)
(*                                              the windows of an old slot,  *)
(*                                              and of a cell                *)
(*   BEAL_SB_CELL_PLAN_BOUND                    under a plan: the bound of   *)
(*                                              the cost of the shallow      *)
(*                                              markers                      *)
(*                                                                           *)
(* Encoding (that of Beal/beal_spectral_bound_comparison.ml,                 *)
(* Beal/beal_calibration_primed_eval.ml and Beal/beal_packet_sees.ml).       *)
(* - At the type complex. The state is st with beal_cal_state k s q A st, A  *)
(*   a finite set of idx; the scaled model is Z (annotated with its types B, *)
(*   I) with beal_sm_scaled_model k v (beal_cal_state_kappa st) Z; the       *)
(*   readings are on the constant family \z. beal_packet_env                 *)
(*   (beal_cal_state_ix s A) (beal_cal_state_p st).                          *)
(* - A cell is a row j (j IN A), a repetition n:num (n < q), as in           *)
(*   Beal/beal_calibration_primed_eval.ml, and a side b:bool; a letter is i  *)
(*   with i IN beal_cal_letter (beal_spectral_input_m s); a slot is          *)
(*   sl:(complex->complex)#beal_band with beal_packet_slot k sl. The index   *)
(*   of a leaf is ixpair j i.                                                *)
(* - The sup of readings over the Galois group is beal_pc_read_fsup over the *)
(*   carrier of the Galois group; over the letters, over the rows A, the     *)
(*   repetitions {n | n < q} and (:bool) likewise (nested).                  *)
(* - The multiset beal_cal_state_old st j of the old slots of a row, as an   *)
(*   index set with multiplicities. A sup over it is the sup over the        *)
(*   support {sl | ~(beal_cal_state_old st j sl = 0)} (sups are idempotent); *)
(*   the number of its members is the nsum of beal_cal_state_old st j over   *)
(*   the type of the slots (the form of beal_cal_state_h); a sum over it is  *)
(*   the sum with multiplicities beal_wp_multiset_sum f (beal_cal_state_old  *)
(*   st j) (the form of beal_cal_state_rebate). The rule for such a sup is   *)
(*   BEAL_SB_CELL_AFFORD_MULTISET (from BEAL_SB_AFFORD_SUM over the support  *)
(*   and BEAL_SB_AFFORD_MANY for the multiplicities).                        *)
(* - beal_sb_cell_plan is the conjunction of two conditions, with one        *)
(*   projection for each. In the second the letter i is existential with     *)
(*   i IN the letters.                                                       *)
(* - The window laws are the hypothesis beal_sm_window_laws k v              *)
(*   (beal_cal_state_kappa st) Z of BEAL_SB_CELL_WIN_SAVE, _WIN_FULL,        *)
(*   _PLAN_OLD_COST, _PLAN_FULL_COST, _PLAN_BOUND.                           *)
(* - The test price is beal_sm_test_price k v (beal_cal_state_kappa st) Z;   *)
(*   the mean over A is sum A (..) / &(CARD A); the degree of the field is   *)
(*   extension_degree (subfield_generated k {},k) I; the number of letters   *)
(*   is CARD (beal_cal_letter (beal_spectral_input_m s)).                    *)
(* - In BEAL_SB_CELL_WIN_SAVE the profile g is realized by \z w. inverse     *)
(*   (beal_packet_slot_sigma sl) (beal_packet_sig .. (ixpair j i) b n        *)
(*   (x z w)), the form of BEAL_PACKET_SEES_MARKER.                          *)
(* - The typing hypotheses are explicit: field, input, scaled model,         *)
(*   FINITE A, the state, j IN A, n < q, i a letter, sl a slot, B a reading. *)
(* - ~(A = {}) is a hypothesis of the five statements with the window laws   *)
(*   (a snapshot on the empty set has no cells).                             *)
(* - BEAL_SB_CELL_PLAN_OLD_COST is stated for sl with                        *)
(*   ~(beal_cal_state_old st j sl = 0).                                      *)
(* Lemmas: BEAL_SB_CELL_FSUP_APPLY, _SUP_APPLY, _BOT_APPLY (the public sups  *)
(* of readings at a world and a value), BEAL_SB_CELL_SHALLOW_EQ (the shallow *)
(* markers are the markers of the old and of the new slots at the depth l),  *)
(* BEAL_SB_CELL_AFFORD_MULTISET, BEAL_SB_CELL_MULTISET_SUM_AFFINE (sups and  *)
(* sums over a multiset).                                                    *)
(* Inputs: Beal/beal_spectral_bound_setup.ml (through it beal_sb_ready,      *)
(* beal_sb_shallow, beal_sb_cap_at of                                        *)
(* Beal/beal_spectral_bound_comparison.ml),                                  *)
(* Beal/beal_spectral_bound_cost_bounds.ml (beal_sb_afford),                 *)
(* Beal/beal_calibration_primed.ml (BEAL_CAL_STATE_SUM_J_DENOM),             *)
(* Beal/beal_packet_sees.ml (BEAL_PACKET_READ_MARKER,                        *)
(* BEAL_PACKET_SEES_MARKERS_IFF).                                            *)
(* Proofs. BEAL_SB_CELL_SHALLOW_LE: BEAL_SB_CELL_SHALLOW_EQ (from            *)
(* BEAL_PACKET_SCALE_MARKERS), BEAL_WP_TEST_READ_ADD, then                   *)
(* BEAL_PACKET_SEES_MARKERS_IFF and BEAL_PACKET_READ_MARKER.                 *)
(* BEAL_SB_CELL_WIN_SAVE: BEAL_SB_AFFORD_WIN and _WEAKEN with                *)
(* BEAL_SB_CELL_LENGTH_LIMIT, BEAL_ANGLE_MASS_SIDE, BEAL_ANGLE_OMEGA_POS     *)
(* (beal_packet_marker_win is unfolded by BEAL_PACKET_MARKER_WIN_CLAUSES).   *)
(* BEAL_SB_CELL_WIN_FULL: BEAL_WP_WIN_READ_UB_BOT (with &0 for its s).       *)
(* BEAL_SB_CELL_PLAN_OLD_COST: BEAL_SB_AFFORD_ONE over the letters with      *)
(* BEAL_SB_READY_LEN, BEAL_SB_AFFORD_OVER. BEAL_SB_CELL_PLAN_FULL_COST:      *)
(* BEAL_SB_AFFORD_TRANS, _ATTACH, BEAL_SB_CELL_AFFORD_MULTISET.              *)
(* BEAL_SB_CELL_PLAN_BOUND: BEAL_SB_AFFORD_ROWS (the sup over the rows and   *)
(* the repetitions, of the sup over the two sides by BEAL_SB_AFFORD_MANY)    *)
(* with BEAL_SB_CELL_SHALLOW_LE, BEAL_SM_CONST_TEST_PRICE,                   *)
(* BEAL_PC_READ_UB_COST, BEAL_PC_READ_COST_BOT, BEAL_CAL_STATE_SUM_J_DENOM,  *)
(* BEAL_SB_READY_DENOM_POS; it takes &0 < beal_cal_state_top st from         *)
(* BEAL_SB_READY_FAR_LE and BEAL_BAND_POS (the statement has no hypothesis   *)
(* beal_sb_scene k s z, which BEAL_SB_READY_TOP_POS needs).                  *)
(* Arithmetic priority: real. Natural-number binders (q, n, m) annotated.    *)
(* ========================================================================= *)

type_invention_error := false;;
needs "Beal/pbeal_prelude.ml";;
needs "Beal/beal_prelude.ml";;
needs "Beal/beal_spectral_bound_setup.ml";;
needs "Beal/beal_spectral_bound_cost_bounds.ml";;
needs "Beal/beal_calibration_primed.ml";;
needs "Beal/beal_packet_sees.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* The leaf windows of a cell (a row j, a repetition n < q, a side b) of a   *)
(* snapshot in a scaled model.                                               *)
(* ------------------------------------------------------------------------- *)

(* One leaf window of the cell (j,n,b): at the letter i and the slot sl *)
let beal_sb_cell_win = new_definition
 `beal_sb_cell_win (k:complex ring) (s:beal_input) (A:idx->bool)
                   (st:beal_cal_state)
                   (Z:beal_sm_cx)
                   (l:real) (j:idx) (n:num) (b:bool) (i:idx)
                   (sl:(complex->complex)#beal_band) =
    beal_wp_win_read Z (beal_packet_env (beal_cal_state_ix s A) (beal_cal_state_p st))
      (beal_packet_marker_win k (beal_cal_state_ix s A) (beal_cal_state_p st) (ixpair j i) sl b n)
      (beal_angle_leaf (beal_packet_angle (beal_cal_state_p st)) (beal_packet_slot_band sl)) l
            (&0)`;;

(* The live windows of a cell: the sup over the Galois group *)
let beal_sb_cell_live = new_definition
 `beal_sb_cell_live (k:complex ring) (s:beal_input) (A:idx->bool)
                    (st:beal_cal_state)
                    (Z:beal_sm_cx)
                    (l:real) (j:idx) (n:num) (b:bool) =
    beal_pc_read_fsup (beal_sm_series Z) (\z. (beal_packet_env (beal_cal_state_ix s A)
          (beal_cal_state_p st)))
      (group_carrier (galois_group (subfield_generated k {},k) I))
      (\ta. beal_sb_cell_win k s A st Z l j n b
              (ixinl (ixinl (beal_spectral_input_slot_ix s ta)))
              (ta,beal_cal_state_band s st))`;;

(* The whole cell: the sup of the windows of its old slots (the sup over the *)
(* multiset beal_cal_state_old st j is the sup over its support) and of the  *)
(* live windows                                                              *)
let beal_sb_cell_full = new_definition
 `beal_sb_cell_full (k:complex ring) (s:beal_input) (A:idx->bool)
                    (st:beal_cal_state)
                    (Z:beal_sm_cx)
                    (l:real) (j:idx) (n:num) (b:bool) =
    beal_pc_read_sup
      (beal_pc_read_fsup (beal_sm_series Z) (\z. (beal_packet_env (beal_cal_state_ix s A)
            (beal_cal_state_p st)))
         {sl | ~(beal_cal_state_old st j sl = 0)}
         (\sl. beal_pc_read_fsup (beal_sm_series Z) (\z. (beal_packet_env (beal_cal_state_ix s A)
               (beal_cal_state_p st))) (beal_cal_letter (beal_spectral_input_m s))
                (\i. beal_sb_cell_win k s A st Z l j n b i sl)))
      (beal_sb_cell_live k s A st Z l j n b)`;;

(* One window, the live windows and the whole cell are readings *)
let BEAL_SB_CELL_WIN = prove
 (`!k v (Z:beal_sm_cx) s (q:num) A st l j (n:num) b i sl.
        beal_sm_scaled_model k v (beal_cal_state_kappa st) Z /\
        FINITE A /\ beal_cal_state k s q A st /\
        j IN A /\ n < q /\ i IN (beal_cal_letter (beal_spectral_input_m s)) /\ beal_packet_slot k sl
        ==> beal_pc_read (beal_sm_series Z) (\z. (beal_packet_env (beal_cal_state_ix s A)
              (beal_cal_state_p st))) (beal_sb_cell_win k s A st Z l j n b i sl)`,
  REPEAT STRIP_TAC THEN ASM_SMT_TAC[beal_sb_cell_win; BEAL_WP_WIN_READ; BEAL_CAL_STATE_ENV_FINITE;
    BEAL_PACKET_MARKER_WIN; BEAL_CAL_STATE_IX_FINITE; BEAL_CAL_IN_STATE_IX; BEAL_SM_NUMBER_FIELD;
    BEAL_CAL_STATE_PACKET]);;

let BEAL_SB_CELL_LIVE = prove
 (`!k emb v (Z:beal_sm_cx) s (q:num) A st l j (n:num) b.
        beal_spectral_field k /\ beal_spectral_input k emb s /\
        beal_sm_scaled_model k v (beal_cal_state_kappa st) Z /\
        FINITE A /\ beal_cal_state k s q A st /\ j IN A /\ n < q
        ==> beal_pc_read (beal_sm_series Z) (\z. (beal_packet_env (beal_cal_state_ix s A)
              (beal_cal_state_p st))) (beal_sb_cell_live k s A st Z l j n b)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[beal_sb_cell_live] THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_SM_SERIES) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_SM_NUMBER_FIELD) THEN
  ASM_SMT_TAC[beal_pc_envs; BEAL_CAL_STATE_ENV_FINITE; BEAL_PC_READ_FSUP; FINITE_GALOIS_GROUP;
    number_field; BEAL_SB_CELL_WIN; BEAL_CAL_IN_LETTER; BEAL_CAL_IN_COORD; BEAL_CAL_X_COORD_ROWS;
    beal_packet_slot; beal_packet_slot_sigma; BEAL_SPECTRAL_INPUT_SLOT_IX]);;

let BEAL_SB_CELL_FULL = prove
 (`!k emb v (Z:beal_sm_cx) s (q:num) A st l j (n:num) b.
        beal_spectral_field k /\ beal_spectral_input k emb s /\
        beal_sm_scaled_model k v (beal_cal_state_kappa st) Z /\
        FINITE A /\ beal_cal_state k s q A st /\ j IN A /\ n < q
        ==> beal_pc_read (beal_sm_series Z) (\z. (beal_packet_env (beal_cal_state_ix s A)
              (beal_cal_state_p st))) (beal_sb_cell_full k s A st Z l j n b)`,
  ASM_SMT_TAC[beal_sb_cell_full; BEAL_SM_SERIES; BEAL_PC_READ_SUP; BEAL_SB_CELL_LIVE;
    BEAL_CAL_STATE_OLD; beal_packet_slots; beal_wp_multiset; beal_pc_envs;
    BEAL_CAL_STATE_ENV_FINITE; BEAL_PC_READ_FSUP; BEAL_CAL_LETTER_FINITE; BEAL_SB_CELL_WIN]);;

(* ------------------------------------------------------------------------- *)
(* Lemmas of the proofs: the public sups of readings applied to a world and  *)
(* a value, and the shallow markers as the markers of the old and the new    *)
(* slots at the depth l.                                                     *)
(* ------------------------------------------------------------------------- *)

let BEAL_SB_CELL_FSUP_APPLY = prove
 (`!(L:beal_series) A (d:Y->bool) R W x.
        beal_pc_read_fsup L A d R W x <=>
        beal_pc_read_bot L A W x /\ (!j. j IN d ==> R j W x)`,
  REWRITE_TAC[beal_pc_read_fsup]);;

let BEAL_SB_CELL_SUP_APPLY = prove
 (`!(R:beal_probe) S W x. beal_pc_read_sup R S W x <=> R W x /\ S W x`,
  REWRITE_TAC[beal_pc_read_sup]);;

let BEAL_SB_CELL_BOT_APPLY = prove
 (`!(L:beal_series) A W x.
        beal_pc_read_bot L A W x <=>
        beal_pc_world L W /\
        beal_pc_val (\i. beal_cone_env_carrier (A i)) x /\
        beal_pc_world_assigns L W A x`,
  REWRITE_TAC[beal_pc_read_bot]);;

(* The shallow markers are the markers of the old and of the new slots *)
let BEAL_SB_CELL_SHALLOW_EQ = prove
 (`!k s (q:num) A st l.
        beal_spectral_field k /\
        FINITE A /\ beal_cal_state k s q A st /\
        &0 < beal_cal_state_top st
        ==> beal_sb_shallow k s q A st l =
            beal_wp_test_add
              (beal_packet_markers k q (beal_cal_state_ix s A)
                 (beal_cal_state_p st) (beal_cal_state_old_slots st) l)
              (beal_packet_markers k q (beal_cal_state_ix s A)
                 (beal_cal_state_p st) (beal_cal_state_new_slots k s st) l)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_SPECTRAL_FIELD_NUMBER_FIELD) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_CAL_STATE_PACKET) THEN
  ASM_SMT_TAC[BEAL_CAL_STATE_IX_FINITE; beal_sb_shallow; beal_cal_state_marks;
    beal_cal_state_old_marks; beal_cal_state_new_marks; BEAL_WP_TEST_SCALE_ADD; BEAL_PACKET_MARKERS;
    BEAL_WP_TEST_MULTISET; REAL_DIV_RMUL; BEAL_PACKET_SCALE_MARKERS; BEAL_CAL_STATE_NEW_SLOTS;
    BEAL_CAL_STATE_OLD_SLOTS]);;

let BEAL_SB_CELL_SHALLOW_LE = prove
 (`!k emb v (Z:beal_sm_cx) s (q:num) A st l.
        beal_spectral_field k /\ beal_spectral_input k emb s /\
        beal_sm_scaled_model k v (beal_cal_state_kappa st) Z /\
        FINITE A /\ beal_cal_state k s q A st /\
        &0 < beal_cal_state_top st
        ==> beal_pc_read_le
              (beal_wp_test_read k v (beal_cal_state_kappa st) Z (beal_packet_env
                    (beal_cal_state_ix s A) (beal_cal_state_p st)) (beal_sb_shallow k s q A st l))
              (beal_pc_read_fsup (beal_sm_series Z) (\z. (beal_packet_env (beal_cal_state_ix s A)
                    (beal_cal_state_p st))) A
                 (\j. beal_pc_read_fsup (beal_sm_series Z) (\z. (beal_packet_env (beal_cal_state_ix
                       s A) (beal_cal_state_p st))) {n:num | n < q}
                        (\n. beal_pc_read_fsup (beal_sm_series Z) (\z. (beal_packet_env
                              (beal_cal_state_ix s A) (beal_cal_state_p st))) (:bool)
                               (\b. beal_sb_cell_full k s A st Z l j n b))))`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_SM_NUMBER_FIELD) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_CAL_STATE_PACKET) THEN
  MP_TAC(SPEC_ALL BEAL_CAL_STATE_IX_FINITE) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  ASM_SIMP_TAC[BEAL_SB_CELL_SHALLOW_EQ; beal_pc_read_le; BEAL_WP_TEST_READ_ADD] THEN
  REPEAT GEN_TAC THEN
  REWRITE_TAC[BEAL_SB_CELL_FSUP_APPLY; BEAL_SB_CELL_SUP_APPLY;
              beal_sb_cell_full; beal_sb_cell_live; IN_ELIM_THM; IN_UNIV] THEN
  GEN_REWRITE_TAC (LAND_CONV o LAND_CONV) [BEAL_SB_CELL_BOT_APPLY] THEN
  ASM_SIMP_TAC[BEAL_PACKET_ENV_CARRIER] THEN
  DISCH_THEN(CONJUNCTS_THEN2 STRIP_ASSUME_TAC (LABEL_TAC "cells")) THEN
  (* the reading of the markers of a family of slots, from its leaf windows *)
  SUBGOAL_THEN
   `!ss. (!a. a IN beal_cal_state_ix s A ==> beal_packet_slots k (ss a)) /\
         (!a z. a IN beal_cal_state_ix s A /\ ~(ss a z = 0)
                ==> !b (n:num).
                       n < q
                       ==> beal_sb_cell_win k s A st
                             (Z:beal_sm_cx)
                             l (ixfst a) n b (ixsnd a) z W x)
         ==> beal_wp_test_read k v (beal_cal_state_kappa st) Z
               (beal_packet_env (beal_cal_state_ix s A) (beal_cal_state_p st))
               (beal_packet_markers k q (beal_cal_state_ix s A)
                  (beal_cal_state_p st) ss l)
               W x`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    ASM_SIMP_TAC[REWRITE_RULE[beal_pc_world_sees]
      BEAL_PACKET_SEES_MARKERS_IFF] THEN
    MAP_EVERY X_GEN_TAC [`a:idx`; `sl:(complex->complex)#beal_band`] THEN
    STRIP_TAC THEN
    MP_TAC(ISPECL
     [`k:complex ring`; `v:complex->bool`; `beal_cal_state_kappa st`; `Z:beal_sm_cx`; `q:num`;
      `beal_cal_state_ix s A`; `beal_cal_state_p st`; `a:idx`;
      `sl:(complex->complex)#beal_band`; `l:real`]
     BEAL_PACKET_READ_MARKER) THEN
    ANTS_TAC THENL
     [ASM_SMT_TAC[beal_packet_slots];
      DISCH_THEN SUBST1_TAC] THEN
    ASM_SIMP_TAC[BEAL_SB_CELL_FSUP_APPLY; BEAL_SB_CELL_BOT_APPLY; IN_UNIV; IN_ELIM_THM;
      BEAL_PACKET_ENV_CARRIER] THEN
    MAP_EVERY X_GEN_TAC [`b:bool`; `n:num`] THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPECL
     [`a:idx`; `sl:(complex->complex)#beal_band`]) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o SPECL [`b:bool`; `n:num`]) THEN
    ASM_REWRITE_TAC[beal_sb_cell_win] THEN
    ASM_SMT_TAC[beal_cal_state_ix; TR_BASIC_IXPROD_FST_SND];
    ALL_TAC] THEN
  CONJ_TAC THEN FIRST_ASSUM MATCH_MP_TAC THEN CONJ_TAC THENL
   [ASM_SMT_TAC[BEAL_CAL_STATE_OLD_SLOTS];
    REWRITE_TAC[beal_cal_state_ix; TR_BASIC_IN_IXPROD;
                beal_cal_state_old_slots] THEN
    ASM_SMT_TAC[TR_BASIC_IXPAIR];
    ASM_SIMP_TAC[BEAL_CAL_STATE_NEW_SLOTS];
    REWRITE_TAC[beal_cal_state_ix; TR_BASIC_IN_IXPROD;
                beal_cal_state_new_slots; beal_cal_current_slots] THEN
    ASM_SMT_TAC[TR_BASIC_IXPAIR; beal_packet_slot_sigma; beal_packet_slot_band]]);;

(* The allowed capacity of each window after dividing by side mass *)
let beal_sb_cell_limit = new_definition
 `beal_sb_cell_limit (s:beal_input) (st:beal_cal_state) (l:real) =
    (beal_band_len (beal_spectral_input_band s) + &3 * beal_angle_eta (beal_packet_angle
          (beal_cal_state_p st))) * l`;;

(* A plan: the price of the live windows of each cell, and a coupon on one   *)
(* window of each slot                                                       *)
let beal_sb_cell_plan = new_definition
 `beal_sb_cell_plan (k:complex ring) (s:beal_input) (q:num) (A:idx->bool)
                    (st:beal_cal_state)
                    (Z:beal_sm_cx)
                    (l:real) (d:real) (coupon:((complex->complex)#beal_band)->real) <=>
    (!j (n:num) b.
        j IN A /\ n < q
        ==> beal_sb_afford (beal_sm_series Z) (\z. (beal_packet_env (beal_cal_state_ix s A)
              (beal_cal_state_p st)))
              (beal_sb_cell_live k s A st Z l j n b)
              (beal_pc_read_bot (beal_sm_series Z) (\z. (beal_packet_env (beal_cal_state_ix s A)
                    (beal_cal_state_p st))))
              (beal_angle_omega (beal_packet_angle (beal_cal_state_p st)) * (&(extension_degree
                    (subfield_generated k {},k) I) * beal_sb_cell_limit s st l - d))) /\
    (!j (n:num) b sl.
        j IN A /\ n < q /\ beal_packet_slot k sl /\
        beal_band_len (beal_packet_slot_band sl) = beal_band_len (beal_spectral_input_band s)
        ==> ?i. i IN (beal_cal_letter (beal_spectral_input_m s)) /\
                beal_sb_afford (beal_sm_series Z) (\z. (beal_packet_env (beal_cal_state_ix s A)
                      (beal_cal_state_p st)))
                  (beal_sb_cell_win k s A st Z l j n b i sl)
                  (beal_sb_cell_live k s A st Z l j n b)
                  (beal_angle_omega (beal_packet_angle (beal_cal_state_p st)) * (beal_sb_cell_limit
                        s st l - coupon sl)))`;;

let BEAL_SB_CELL_PLAN_LIVE_COST = prove
 (`!k s (q:num) A st (Z:beal_sm_cx) l d coupon.
        beal_sb_cell_plan k s q A st Z l d coupon
        ==> (!j (n:num) b.
                j IN A /\ n < q
                ==> beal_sb_afford (beal_sm_series Z) (\z. (beal_packet_env (beal_cal_state_ix s A)
                      (beal_cal_state_p st)))
                      (beal_sb_cell_live k s A st Z l j n b)
                      (beal_pc_read_bot (beal_sm_series Z) (\z. (beal_packet_env (beal_cal_state_ix
                            s A) (beal_cal_state_p st))))
                      (beal_angle_omega (beal_packet_angle (beal_cal_state_p st)) *
                            (&(extension_degree (subfield_generated k {},k) I) * beal_sb_cell_limit
                            s st l - d)))`,
  ASM_SMT_TAC[beal_sb_cell_plan]);;

let BEAL_SB_CELL_PLAN_USE_COUPON = prove
 (`!k s (q:num) A st (Z:beal_sm_cx) l d coupon.
        beal_sb_cell_plan k s q A st Z l d coupon
        ==> (!j (n:num) b sl.
                j IN A /\ n < q /\ beal_packet_slot k sl /\
                beal_band_len (beal_packet_slot_band sl) = beal_band_len (beal_spectral_input_band
                      s)
                ==> ?i. i IN (beal_cal_letter (beal_spectral_input_m s)) /\
                        beal_sb_afford (beal_sm_series Z) (\z. (beal_packet_env (beal_cal_state_ix
                              s A) (beal_cal_state_p st)))
                          (beal_sb_cell_win k s A st Z l j n b i sl)
                          (beal_sb_cell_live k s A st Z l j n b)
                          (beal_angle_omega (beal_packet_angle (beal_cal_state_p st)) *
                                (beal_sb_cell_limit s st l - coupon sl)))`,
  ASM_SMT_TAC[beal_sb_cell_plan]);;

let BEAL_SB_CELL_LENGTH_LIMIT = prove
 (`!s st l (sl:((complex->complex)#beal_band)).
        &0 <= l /\
        beal_band_len (beal_packet_slot_band sl) = beal_band_len (beal_spectral_input_band s)
        ==> beal_band_len (beal_angle_leaf (beal_packet_angle (beal_cal_state_p st))
              (beal_packet_slot_band sl)) * l <=
            beal_sb_cell_limit s st l`,
  ASM_SMT_TAC[beal_sb_cell_limit; REAL_LE_RMUL; BEAL_ANGLE_LEAF_LEN_LE]);;

let BEAL_SB_CELL_WIN_SAVE = prove
 (`!k emb v (Z:beal_sm_cx) s (q:num) A st l j (n:num) b i
       sl B g.
        beal_spectral_field k /\ beal_spectral_input k emb s /\
        beal_sm_scaled_model k v (beal_cal_state_kappa st) Z /\
        beal_sm_window_laws k v (beal_cal_state_kappa st) Z /\
        FINITE A /\ ~(A = {}) /\ beal_cal_state k s q A st /\
        j IN A /\ n < q /\ i IN (beal_cal_letter (beal_spectral_input_m s)) /\ beal_packet_slot k
              sl /\
        &0 <= l /\
        beal_band_len (beal_packet_slot_band sl) = beal_band_len (beal_spectral_input_band s) /\
        beal_pc_read (beal_sm_series Z) (\z. (beal_packet_env (beal_cal_state_ix s A)
              (beal_cal_state_p st))) B /\
        beal_prof_window (&0) g /\
        (!r. &0 < r
             ==> g r <= beal_band_up (beal_angle_leaf (beal_packet_angle (beal_cal_state_p st))
                   (beal_packet_slot_band sl))
                                     (&0) l r) /\
        (!W x. beal_pc_world_sees W B x
               ==> beal_sm_realizes_profile k Z W
                     (beal_cut_full (beal_angle_side (beal_packet_angle (beal_cal_state_p st)) b)) g
                     (\z w. inverse (beal_packet_slot_sigma sl)
                              (beal_packet_sig (beal_cal_state_ix s A) (beal_cal_state_p st)
                                    (ixpair j i) b n (x z w))))
        ==> beal_sb_afford (beal_sm_series Z) (\z. (beal_packet_env (beal_cal_state_ix s A)
              (beal_cal_state_p st)))
              (beal_sb_cell_win k s A st Z l j n b i sl) B
              (beal_angle_omega (beal_packet_angle (beal_cal_state_p st)) *
               (beal_sb_cell_limit s st l -
                beal_meas_integral_on beal_prof_log_haar (:real) g))`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_SM_NUMBER_FIELD) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_CAL_STATE_PACKET) THEN
  REWRITE_TAC[beal_sb_cell_win] THEN
  W(MP_TAC o PART_MATCH (rator o rand)
     (ISPECL [`k:complex ring`; `v:complex->bool`; `beal_cal_state_kappa st`]
        BEAL_SB_AFFORD_WIN) o rator o snd) THEN
  ASM_SIMP_TAC[BEAL_PACKET_MARKER_WIN; BEAL_CAL_IN_STATE_IX;
               BEAL_PACKET_MARKER_WIN_CLAUSES; BEAL_CAL_STATE_ENV_FINITE;
                 BEAL_CAL_STATE_IX_FINITE] THEN
  ANTS_TAC THENL
   [REPEAT GEN_TAC THEN DISCH_THEN(fun th ->
      ASSUME_TAC th THEN FIRST_X_ASSUM(MP_TAC o C MATCH_MP th)) THEN
    MATCH_MP_TAC EQ_IMP THEN AP_TERM_TAC THEN
    FIRST_ASSUM(fun rd -> FIRST_ASSUM(fun th -> MP_TAC(MATCH_MP
      BEAL_PC_READ_NORMAL (CONJ rd (REWRITE_RULE[beal_pc_world_sees] th))))) THEN
    ASM_SMT_TAC[beal_pc_val; RESTRICTION];
    ASM_SMT_TAC[BEAL_SB_AFFORD_WEAKEN; BEAL_CUT_FULL_J;
      BEAL_ANGLE_MASS_SIDE; REAL_LE_LMUL; BEAL_ANGLE_OMEGA_POS; BEAL_SB_CELL_LENGTH_LIMIT]]);;

let BEAL_SB_CELL_WIN_FULL = prove
 (`!k emb v (Z:beal_sm_cx) s (q:num) A st l j (n:num) b i
       sl.
        beal_spectral_field k /\ beal_spectral_input k emb s /\
        beal_sm_scaled_model k v (beal_cal_state_kappa st) Z /\
        beal_sm_window_laws k v (beal_cal_state_kappa st) Z /\
        FINITE A /\ ~(A = {}) /\ beal_cal_state k s q A st /\
        j IN A /\ n < q /\ i IN (beal_cal_letter (beal_spectral_input_m s)) /\ beal_packet_slot k
              sl /\
        &0 <= l /\
        beal_band_len (beal_packet_slot_band sl) = beal_band_len (beal_spectral_input_band s)
        ==> beal_sb_afford (beal_sm_series Z) (\z. (beal_packet_env (beal_cal_state_ix s A)
              (beal_cal_state_p st)))
              (beal_sb_cell_win k s A st Z l j n b i sl)
              (beal_pc_read_bot (beal_sm_series Z) (\z. (beal_packet_env (beal_cal_state_ix s A)
                    (beal_cal_state_p st))))
              (beal_angle_omega (beal_packet_angle (beal_cal_state_p st)) * beal_sb_cell_limit s st
                    l)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_SM_NUMBER_FIELD) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_CAL_STATE_PACKET) THEN
  REWRITE_TAC[beal_sb_cell_win] THEN
  W(MP_TAC o PART_MATCH (rator o rand)
     (ISPECL [`k:complex ring`; `v:complex->bool`; `beal_cal_state_kappa st`]
        (REWRITE_RULE[GSYM beal_sb_afford] BEAL_WP_WIN_READ_UB_BOT)) o
     rator o snd) THEN
  ASM_SMT_TAC[BEAL_PACKET_MARKER_WIN; BEAL_CAL_IN_STATE_IX; BEAL_SB_AFFORD_WEAKEN;
    BEAL_PACKET_MARKER_WIN_CLAUSES; BEAL_CUT_FULL_J; BEAL_ANGLE_MASS_SIDE;
    REAL_LE_LMUL; BEAL_ANGLE_OMEGA_POS; BEAL_SB_CELL_LENGTH_LIMIT; BEAL_CAL_STATE_IX_FINITE;
      BEAL_CAL_STATE_ENV_FINITE]);;

let BEAL_SB_CELL_PLAN_OLD_COST = prove
 (`!k emb v (Z:beal_sm_cx) s (q:num) A z st (m:num) H l d
       coupon j (n:num) b sl.
        beal_spectral_field k /\ beal_spectral_input k emb s /\
        beal_sm_scaled_model k v (beal_cal_state_kappa st) Z /\
        beal_sm_window_laws k v (beal_cal_state_kappa st) Z /\
        FINITE A /\ ~(A = {}) /\ beal_cal_state k s q A st /\
        beal_sb_cell_plan k s q A st Z l d coupon /\
        &0 <= l /\
        beal_sb_ready s q A z st m H /\
        j IN A /\ n < q /\ ~(beal_cal_state_old st j sl = 0)
        ==> beal_sb_afford (beal_sm_series Z) (\z. (beal_packet_env (beal_cal_state_ix s A)
              (beal_cal_state_p st)))
              (beal_pc_read_fsup (beal_sm_series Z) (\z. (beal_packet_env (beal_cal_state_ix s A)
                    (beal_cal_state_p st))) (beal_cal_letter (beal_spectral_input_m s))
                 (\i. beal_sb_cell_win k s A st Z l j n b i sl))
              (beal_sb_cell_live k s A st Z l j n b)
              (beal_angle_omega (beal_packet_angle (beal_cal_state_p st)) * (&(CARD
                    (beal_cal_letter (beal_spectral_input_m s))) * beal_sb_cell_limit s st l -
                    coupon sl))`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_SM_SERIES) THEN
  GEN_REWRITE_TAC RAND_CONV
   [REAL_ARITH `w * (n * l - c) = n * (w * l) - w * c`] THEN
  ASM_SMT_TAC[BEAL_SB_AFFORD_ONE; BEAL_CAL_LETTER_FINITE; BEAL_SB_CELL_LIVE; BEAL_SB_CELL_WIN;
    BEAL_SB_CELL_WIN_FULL; BEAL_SB_AFFORD_OVER; BEAL_PC_READ_BOT; BEAL_PC_READ_BOT_LE;
    BEAL_SB_CELL_PLAN_USE_COUPON; BEAL_SB_READY_LEN; beal_pc_envs; BEAL_CAL_STATE_ENV_FINITE;
      BEAL_CAL_STATE_OLD; beal_packet_slots]);;

(* BEAL_SB_AFFORD_SUM over the elements of a multiset, counted with          *)
(* multiplicity: the sup is the sup over the support, the price the sum with *)
(* multiplicities.                                                           *)
let BEAL_SB_CELL_AFFORD_MULTISET = prove
 (`!(L:beal_series) A (mm:Y->num) f B c.
        beal_pc_series L /\ beal_wp_multiset mm /\ beal_pc_read L A B /\
        (!z. ~(mm z = 0) ==> beal_pc_read L A (f z)) /\
        (!z. ~(mm z = 0) ==> beal_sb_afford L A (f z) B (c z))
        ==> beal_sb_afford L A
              (beal_pc_read_fsup L A {z | ~(mm z = 0)} f) B
              (beal_wp_multiset_sum c mm)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_PC_READ_ENVS) THEN
  SUBGOAL_THEN
   `beal_pc_read_fsup (L:beal_series) A {z:Y | ~(mm z = 0)} f =
    beal_pc_read_fsup L A {z | ~(mm z = 0)}
      (\z. beal_pc_read_fsup L A {i:num | i < mm z} (\i. f z))`
  SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM; beal_pc_read_fsup; IN_ELIM_THM] THEN
    ASM_SMT_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[BEAL_WP_MULTISET_SUM_SUPPORT] THEN
  MATCH_MP_TAC BEAL_SB_AFFORD_SUM THEN
  ASM_REWRITE_TAC[GSYM beal_wp_multiset; IN_ELIM_THM] THEN
  CONJ_TAC THEN ASM_SMT_TAC[BEAL_PC_READ_FSUP; FINITE_NUMSEG_LT; BEAL_SB_AFFORD_MANY;
    CARD_NUMSEG_LT]);;

(* The sum over a multiset of a * (K - w p) *)
let BEAL_SB_CELL_MULTISET_SUM_AFFINE = prove
 (`!(mm:P->num) a K w.
        beal_wp_multiset mm
        ==> beal_wp_multiset_sum (\p. a * (K - w p)) mm =
            a * (&(nsum (:P) mm) * K - beal_wp_multiset_sum w mm)`,
  REWRITE_TAC[beal_wp_multiset] THEN REPEAT STRIP_TAC THEN
  REWRITE_TAC[BEAL_WP_MULTISET_SUM_SUPPORT] THEN
  SUBGOAL_THEN `nsum (:P) mm = nsum {p | ~(mm p = 0)} mm` SUBST1_TAC THENL
   [MATCH_MP_TAC NSUM_SUPERSET THEN
    REWRITE_TAC[SUBSET_UNIV; IN_UNIV; IN_ELIM_THM];
    ALL_TAC] THEN
  ASM_SMT_TAC[REAL_OF_NUM_SUM; SUM_RMUL; SUM_SUB; SUM_LMUL; SUM_EQ]);;

(* The price of a cell under a plan (the number of the old slots is the nsum *)
(* of the multiplicities, the sum over them is the sum with multiplicities)  *)
let BEAL_SB_CELL_PLAN_FULL_COST = prove
 (`!k emb v (Z:beal_sm_cx) s (q:num) A z st (m:num) H l d
       coupon j (n:num) b.
        beal_spectral_field k /\ beal_spectral_input k emb s /\
        beal_sm_scaled_model k v (beal_cal_state_kappa st) Z /\
        beal_sm_window_laws k v (beal_cal_state_kappa st) Z /\
        FINITE A /\ ~(A = {}) /\ beal_cal_state k s q A st /\
        beal_sb_cell_plan k s q A st Z l d coupon /\
        &0 <= l /\
        beal_sb_ready s q A z st m H /\
        j IN A /\ n < q
        ==> beal_sb_afford (beal_sm_series Z) (\z. (beal_packet_env (beal_cal_state_ix s A)
              (beal_cal_state_p st)))
              (beal_sb_cell_full k s A st Z l j n b)
              (beal_pc_read_bot (beal_sm_series Z) (\z. (beal_packet_env (beal_cal_state_ix s A)
                    (beal_cal_state_p st))))
              (beal_angle_omega (beal_packet_angle (beal_cal_state_p st)) *
               ((&(nsum (:((complex->complex)#beal_band)) (beal_cal_state_old st j)) *
                 (&(CARD (beal_cal_letter (beal_spectral_input_m s))) * beal_sb_cell_limit s st l) -
                 beal_wp_multiset_sum coupon (beal_cal_state_old st j)) +
                (&(extension_degree (subfield_generated k {},k) I) * beal_sb_cell_limit s st l -
                      d)))`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_SM_SERIES) THEN
  MP_TAC(SPECL [`k:complex ring`; `s:beal_input`; `q:num`; `A:idx->bool`;
                `st:beal_cal_state`; `j:idx`] BEAL_CAL_STATE_OLD) THEN
  ASM_SIMP_TAC[beal_packet_slots] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!sl. ~(beal_cal_state_old st j sl = 0)
         ==> beal_pc_read (beal_sm_series Z)
               (\z. beal_packet_env (beal_cal_state_ix s A)
                                    (beal_cal_state_p st))
               (beal_pc_read_fsup (beal_sm_series Z)
                  (\z. beal_packet_env (beal_cal_state_ix s A)
                                       (beal_cal_state_p st))
                  (beal_cal_letter (beal_spectral_input_m s))
                  (\i. beal_sb_cell_win k s A st
                         (Z:beal_sm_cx) l j n b i sl))` ASSUME_TAC THENL
   [ASM_SMT_TAC[BEAL_PC_READ_FSUP; BEAL_CAL_LETTER_FINITE; BEAL_SB_CELL_WIN; beal_pc_envs;
      BEAL_CAL_STATE_ENV_FINITE];
    ALL_TAC] THEN
  REWRITE_TAC[beal_sb_cell_full; REAL_ADD_LDISTRIB] THEN
  MP_TAC(SPEC_ALL BEAL_SB_CELL_PLAN_LIVE_COST) THEN ASM_SIMP_TAC[] THEN
  DISCH_THEN(MP_TAC o SPEC_ALL) THEN ASM_SIMP_TAC[] THEN
  DISCH_THEN(MATCH_MP_TAC o MATCH_MP
    (REWRITE_RULE[IMP_CONJ_ALT] BEAL_SB_AFFORD_TRANS)) THEN
  MATCH_MP_TAC BEAL_SB_AFFORD_ATTACH THEN ASM_SIMP_TAC[BEAL_SB_CELL_LIVE] THEN
  CONJ_TAC THENL
   [ASM_SMT_TAC[BEAL_PC_READ_FSUP; beal_wp_multiset; beal_pc_envs; BEAL_CAL_STATE_ENV_FINITE];
    ALL_TAC] THEN
  ASM_SIMP_TAC[GSYM BEAL_SB_CELL_MULTISET_SUM_AFFINE; BEAL_SB_CELL_AFFORD_MULTISET;
    BEAL_SB_CELL_LIVE; BEAL_SB_CELL_PLAN_OLD_COST]);;

let BEAL_SB_CELL_PLAN_BOUND = prove
 (`!k emb v (Z:beal_sm_cx) s (q:num) A z st (m:num) H l d
       coupon.
        beal_spectral_field k /\ beal_spectral_input k emb s /\
        beal_sm_scaled_model k v (beal_cal_state_kappa st) Z /\
        beal_sm_window_laws k v (beal_cal_state_kappa st) Z /\
        FINITE A /\ ~(A = {}) /\ beal_cal_state k s q A st /\
        beal_sb_cell_plan k s q A st Z l d coupon /\
        &0 <= l /\
        beal_sb_ready s q A z st m H
        ==> beal_cal_state_cost s q A st (beal_sm_test_price k v (beal_cal_state_kappa st) Z)
              (beal_sb_shallow k s q A st l) <=
            beal_sb_cap_at k s A st l - &2 * d -
            &2 * (sum A (\x. beal_wp_multiset_sum coupon (beal_cal_state_old st x)) /
                  &(CARD A))`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_SM_SERIES) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_SM_UU) THEN
  MP_TAC(SPEC_ALL BEAL_CAL_STATE_ENV_FINITE) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `beal_pc_envs (\z:I#(B)beal_lm_iota.
        beal_packet_env (beal_cal_state_ix s A) (beal_cal_state_p st))`
  ASSUME_TAC THENL [ASM_REWRITE_TAC[beal_pc_envs]; ALL_TAC] THEN
  MP_TAC(SPEC_ALL BEAL_SB_READY_DENOM_POS) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN `&0 < beal_cal_state_top st` ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o MATCH_MP BEAL_SB_READY_FAR_LE) THEN
    MATCH_MP_TAC(REAL_ARITH `&0 < x ==> x <= y ==> &0 < y`) THEN
    SIMP_TAC[REAL_LT_DIV; BEAL_BAND_POS; REAL_OF_NUM_LT; ARITH];
    ALL_TAC] THEN
  (* the shallow test is affordable over the bottom reading at the price of  *)
  (* all cells                                                               *)
  SUBGOAL_THEN
   `beal_sb_afford (beal_sm_series Z)
      (\z. beal_packet_env (beal_cal_state_ix s A) (beal_cal_state_p st))
      (beal_wp_test_read k v (beal_cal_state_kappa st)
         (Z:beal_sm_cx)
         (beal_packet_env (beal_cal_state_ix s A) (beal_cal_state_p st))
         (beal_sb_shallow k s q A st l))
      (beal_pc_read_bot (beal_sm_series Z)
         (\z. beal_packet_env (beal_cal_state_ix s A) (beal_cal_state_p st)))
      ((beal_sb_cap_at k s A st l - &2 * d -
        &2 * sum A (\x. beal_wp_multiset_sum coupon (beal_cal_state_old st x)) /
             &(CARD A)) *
       beal_cal_state_denom q A st)`
  MP_TAC THENL
   [SUBGOAL_THEN
     `(beal_sb_cap_at k s A st l - &2 * d -
       &2 * sum A (\x. beal_wp_multiset_sum coupon (beal_cal_state_old st x)) /
            &(CARD A)) *
      beal_cal_state_denom q A st =
      sum A
       (\j. sum {n:num | n < q}
              (\n. beal_angle_omega (beal_packet_angle (beal_cal_state_p st)) *
                   (&2 *
                    ((&(nsum (:(complex->complex)#beal_band)
                            (beal_cal_state_old st j)) *
                      (&(CARD (beal_cal_letter (beal_spectral_input_m s))) *
                       beal_sb_cell_limit s st l) -
                      beal_wp_multiset_sum coupon (beal_cal_state_old st j)) +
                     (&(extension_degree
                          (subfield_generated (k:complex ring) {},k) I) *
                      beal_sb_cell_limit s st l - d)))))`
    SUBST1_TAC THENL
     [ASM_SIMP_TAC[BEAL_CAL_STATE_SUM_J_DENOM; SUM_LMUL; SUM_ADD; SUM_SUB; SUM_RMUL; SUM_CONST;
        beal_sb_cap_at; beal_cal_state_h; beal_sb_cell_limit] THEN
      SUBGOAL_THEN `~(&(CARD(A:idx->bool)) = &0)` MP_TAC THENL
         [ASM_SIMP_TAC[REAL_OF_NUM_EQ; CARD_EQ_0]; ALL_TAC] THEN
      SPEC_TAC(`&(CARD(A:idx->bool))`,`cA:real`) THEN
        SPEC_TAC(`sum A (\x. &(nsum (:(complex->complex)#beal_band)
                                 (beal_cal_state_old st x)))`,`s1:real`) THEN
        SPEC_TAC(`sum A (\x. beal_wp_multiset_sum coupon (beal_cal_state_old st x))`,
                 `s2:real`) THEN
      CONV_TAC REAL_FIELD;
      ALL_TAC] THEN
    MATCH_MP_TAC BEAL_SB_AFFORD_ROWS THEN
    EXISTS_TAC
     `\(j:idx) (n:num).
         beal_pc_read_fsup (beal_sm_series Z)
           (\z. beal_packet_env (beal_cal_state_ix s A) (beal_cal_state_p st))
           (:bool)
           (\b. beal_sb_cell_full k s A st
                  (Z:beal_sm_cx)
                  l j n b)` THEN
    ASM_SIMP_TAC[FINITE_NUMSEG_LT; IN_ELIM_THM; BEAL_PC_READ_BOT;
                 BEAL_WP_TEST_READ; BEAL_SB_SHALLOW; BEAL_PC_READ_FSUP;
                 FINITE_BOOL; BEAL_SB_CELL_FULL] THEN
    CONJ_TAC THENL
     [ASM_MESON_TAC[BEAL_PC_READ_LE_TRANS; BEAL_PC_READ_LE_SUP_LEFT;
                    BEAL_SB_CELL_SHALLOW_LE];
      REPEAT STRIP_TAC THEN
      GEN_REWRITE_TAC RAND_CONV [REAL_ARITH `a * &2 * x = &2 * a * x`] THEN
      MATCH_MP_TAC(REWRITE_RULE[FINITE_BOOL; CARD_BOOL]
       (ISPECL [`L:beal_series`; `A:I->beal_env`; `(:bool)`]
          BEAL_SB_AFFORD_MANY)) THEN
      ASM_SIMP_TAC[BEAL_PC_READ_BOT; BEAL_SB_CELL_FULL;
                   BEAL_SB_CELL_PLAN_FULL_COST]];
    ALL_TAC] THEN
  REWRITE_TAC[beal_sb_afford] THEN
  DISCH_THEN(MP_TAC o MATCH_MP (REWRITE_RULE[IMP_CONJ_ALT]
   (ONCE_REWRITE_RULE[CONJ_ASSOC] (ONCE_REWRITE_RULE[CONJ_ASSOC]
      BEAL_PC_READ_UB_COST)))) THEN
  ASM_SIMP_TAC[BEAL_PC_READ_BOT; BEAL_WP_TEST_READ; BEAL_SB_SHALLOW;
               BEAL_SM_SERIES_U] THEN
  DISCH_TAC THEN
  MP_TAC(ISPECL [`beal_sm_series (Z:beal_sm_cx)`;
    `\z:I#(B)beal_lm_iota.
        beal_packet_env (beal_cal_state_ix s A) (beal_cal_state_p st)`]
   BEAL_PC_READ_COST_BOT) THEN
  ASM_REWRITE_TAC[BEAL_SM_SERIES_U] THEN DISCH_TAC THEN
  MP_TAC(ISPECL
     [`k:complex ring`; `v:complex->bool`; `beal_cal_state_kappa st`; `Z:beal_sm_cx`;
      `beal_packet_env (beal_cal_state_ix s A) (beal_cal_state_p st)`;
      `beal_sb_shallow k s q A st l`]
     BEAL_SM_CONST_TEST_PRICE) THEN
  ASM_REWRITE_TAC[BEAL_SB_SHALLOW] THEN DISCH_TAC THEN
  ASM_SIMP_TAC[beal_cal_state_cost; REAL_LE_LDIV_EQ] THEN
  FIRST_ASSUM(fun th ->
    GEN_REWRITE_TAC I [GSYM(MATCH_MP BEAL_ASYM_CONST_LE th)]) THEN
  BEAL_ASYM_ASM_ARITH_TAC[]);;

type_invention_error := false;;
