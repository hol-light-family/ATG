(* ========================================================================= *)
(* What a world of a scaled model sees in the readings of the tests of a     *)
(* packet. The reading of the taps is seen at an assignment exactly when     *)
(* every row has the sector tap; the reading of the markers exactly when     *)
(* every signal of a marked slot realizes the lid profile of its leaf band   *)
(* on both sides.                                                            *)
(*                                                                           *)
(* The theorems (the file has no definition):                                *)
(*   BEAL_PACKET_SEES_TAP, _SEES_TAPS                                        *)
(*                                  when the reading of a tap, of the taps,  *)
(*                                  is seen                                  *)
(*   BEAL_PACKET_SEES_MARKERS_IFF   the markers are seen exactly when the    *)
(*                                  marker of every marked slot is           *)
(*   BEAL_PACKET_READ_MARKER        the reading of a marker is a finite sup  *)
(*                                  of window readings with zero lid slope   *)
(*   BEAL_PACKET_SEES_MARKER, _SEES_MARKERS                                  *)
(*                                  when the reading of a marker, of the     *)
(*                                  markers, is seen                         *)
(* Lemmas: BEAL_PACKET_READ_FSUP_CONGR (the finite sup of readings depends   *)
(* on the family through its members only), BEAL_PACKET_VAL_ENV (the typing  *)
(* of a value in the carrier of beal_packet_env A P and in                   *)
(* beal_packet_assign A P is the same for FINITE A).                         *)
(*                                                                           *)
(* Encoding (that of Beal/beal_packet.ml, Beal/beal_window_price_read.ml     *)
(* and Beal/beal_window_price_sees.ml).                                      *)
(* - k:K ring is the number field, Z:beal_sm the scaled model with           *)
(*   beal_sm_scaled_model k v kappa Z, W a world of beal_sm_series Z; the    *)
(*   packet is P with beal_packet k q A P over the index set A:idx->bool,    *)
(*   FINITE A.                                                               *)
(* - The reading of a test t on the environment of P is                      *)
(*   beal_wp_test_read k v kappa Z (beal_packet_env A P) t, a reading on the *)
(*   constant family \z. beal_packet_env A P.                                *)
(* - A value of the world in the assignments is                              *)
(*   x:beal_sm_iota->(B,beal_sm_iota)beal_pc_samples->idx with               *)
(*   beal_pc_val (\z. beal_packet_assign A P) x (the form of                 *)
(*   Beal/beal_jet_bounds_marker_readings.ml; the carrier of the environment *)
(*   is beal_packet_assign A P by BEAL_PACKET_ENV_CARRIER). A function of    *)
(*   the value is \z om. f (x z om) (z the total index, om the sample).      *)
(* - A batch coordinate is i:num with i < q; a slot s is marked at a when    *)
(*   ~(ss a s = 0), for ss:idx->beal_packet_slot->num with                   *)
(*   !a. a IN A ==> beal_packet_slots k (ss a) (Beal/beal_packet.ml).        *)
(* - That a row has the sector tap is beal_pc_world_has_tap_mod              *)
(*   (beal_sm_series Z) k W (beal_angle_cut (beal_packet_angle P)) h m ..;   *)
(*   that a signal realizes the lid profile of the leaf band on the side b   *)
(*   is beal_sm_realizes_profile k Z W                                       *)
(*   (beal_cut_full (beal_angle_side (beal_packet_angle P) b))               *)
(*   (beal_band_up (beal_angle_leaf (beal_packet_angle P)                    *)
(*   (beal_packet_slot_band s)) (&0) h) .., at the signal conjugated by      *)
(*   inverse (beal_packet_slot_sigma s): exactly the hypothesis of           *)
(*   BEAL_PACKET_FEEDS_OUT (Beal/beal_jet_bounds_marker_readings.ml).        *)
(* - The finite sups of readings over the truth values and over the batch    *)
(*   coordinates are beal_pc_read_fsup (beal_sm_series Z)                    *)
(*   (\z. beal_packet_env A P) over (:bool) and {i | i < q}.                 *)
(* - The five equivalences have the hypotheses                               *)
(*   beal_pc_world (beal_sm_series Z) W and the typing of x: the left sides  *)
(*   are normalized, the right sides are not (beal_pc_world_assigns is not   *)
(*   normalized, and for q = 0, A = {} or no slot the rest of the right side *)
(*   is void). The statement about readings (BEAL_PACKET_READ_MARKER) has    *)
(*   neither.                                                                *)
(* - BEAL_PACKET_SEES_TAP and _SEES_TAPS have no typing hypothesis for the   *)
(*   coefficients u:idx->K and B:idx->idx->K: beal_packet_row is an integer  *)
(*   of K for ALL arguments (BEAL_PACKET_ROW) and the row taps are taps for  *)
(*   FINITE A alone (BEAL_PACKET_ROW_TAP), so the statements hold for every  *)
(*   u and B (as BEAL_PACKET_TAP_TAPS, _TAPS_TAPS of                         *)
(*   Beal/beal_packet_laws.ml).                                              *)
(* Inputs: Beal/beal_packet.ml (the tests of a packet),                      *)
(* Beal/beal_window_price_read.ml (the reading of a test:                    *)
(* BEAL_WP_TEST_READ_SUM, _READ_TAP, _READ_WIN, the reading of a multiset    *)
(* sum BEAL_WP_TEST_READ_BIND, BEAL_WP_WIN_SLOPE_ONE),                       *)
(* Beal/beal_window_price_sees.ml (BEAL_WP_TAP_SEES_READ,                    *)
(* BEAL_WP_WIN_SEES_READ; through them the law of the probe calculus         *)
(* BEAL_PC_WORLD_SEES_FINSET_SUP).                                           *)
(* Proofs. BEAL_PACKET_SEES_TAP: unfold beal_packet_tap;                     *)
(* BEAL_WP_TEST_READ_SUM (FINITE {i | i < q}, the summands are tests:        *)
(* BEAL_WP_TEST_TAP with BEAL_PACKET_ROW_TAP);                               *)
(* BEAL_PC_WORLD_SEES_FINSET_SUP; BEAL_WP_TEST_READ_TAP;                     *)
(* BEAL_WP_TAP_SEES_READ; BEAL_PACKET_ROW_TAP_CLAUSES and the typing of x    *)
(* remove the RESTRICTION. BEAL_PACKET_SEES_TAPS: the same over A with       *)
(* BEAL_PACKET_SEES_TAP. BEAL_PACKET_SEES_MARKERS_IFF: BEAL_WP_TEST_READ_SUM *)
(* over A, then BEAL_WP_TEST_READ_BIND (BEAL_PACKET_SLOTS_MULTISET).         *)
(* BEAL_PACKET_READ_MARKER: BEAL_WP_TEST_READ_SUM twice,                     *)
(* BEAL_WP_TEST_READ_WIN with BEAL_PACKET_MARKER_WIN, BEAL_WP_WIN_SLOPE_ONE  *)
(* with BEAL_PACKET_MARKER_WIN_CLAUSES (the place and number_field k come    *)
(* from the scaled model). BEAL_PACKET_SEES_MARKER: BEAL_PACKET_READ_MARKER, *)
(* the two finite sups by the definition of beal_pc_read_fsup,               *)
(* BEAL_WP_WIN_SEES_READ, the lid at slope 0 is the rise (BEAL_BAND_LID_ZERO *)
(* of Beal/beal_profile_band.ml).                                            *)
(* Arithmetic priority: real. Natural-number binders (q, m, i) annotated.    *)
(* ========================================================================= *)
(* Pruned for this repository: 8 of the 9 theorems of this file are kept.    *)

type_invention_error := false;;
needs "Beal/pbeal_prelude.ml";;
needs "Beal/beal_prelude.ml";;
needs "Beal/beal_packet.ml";;
needs "Beal/beal_window_price_read.ml";;
needs "Beal/beal_window_price_sees.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* Two lemmas: the finite sup of readings and the typing of a value.         *)
(* ------------------------------------------------------------------------- *)

(* The finite sup depends on the family through its members only *)
let BEAL_PACKET_READ_FSUP_CONGR = prove
 (`!(L:beal_series) A (d:J->bool) R R'.
        (!j. j IN d ==> R j = R' j)
        ==> beal_pc_read_fsup L A d R = beal_pc_read_fsup L A d R'`,
  ASM_SIMP_TAC[beal_pc_read_fsup]);;

(* The typing of the value in the two forms used below *)
let BEAL_PACKET_VAL_ENV = prove
 (`!A (P:beal_packet) (x:I->S->idx).
        FINITE A
        ==> (beal_pc_val (\z. beal_cone_env_carrier (beal_packet_env A P)) x <=>
             beal_pc_val (\z. beal_packet_assign A P) x)`,
  SIMP_TAC[BEAL_PACKET_ENV_CARRIER]);;

(* ------------------------------------------------------------------------- *)
(* Taps.                                                                     *)
(* ------------------------------------------------------------------------- *)

let BEAL_PACKET_SEES_TAP = prove
 (`!(k:K ring) v kappa (Z:beal_sm) W (q:num) A P x u h (m:num).
        beal_sm_scaled_model k v kappa Z /\
        FINITE A /\
        beal_packet k q A P /\
        beal_pc_world (beal_sm_series Z) W /\
        beal_pc_val (\z. beal_packet_assign A P) x
        ==> (beal_pc_world_sees W
               (beal_wp_test_read k v kappa Z (beal_packet_env A P)
                  (beal_packet_tap k q A P u h m)) x <=>
             beal_pc_world_assigns (beal_sm_series Z) W
               (\z. beal_packet_env A P) x /\
             !i:num. i < q
                     ==> beal_pc_world_has_tap_mod (beal_sm_series Z) k W
                           (beal_angle_cut (beal_packet_angle P)) h m
                           (\z om. beal_packet_row k q A P u i (x z om)))`,
  REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[beal_packet_tap;
    BEAL_WP_TEST_READ_SUM; FINITE_NUMSEG_LT; BEAL_WP_TEST_TAP;
    BEAL_PACKET_ROW_TAP; BEAL_PC_WORLD_SEES_FINSET_SUP; BEAL_PACKET_VAL_ENV;
    IN_ELIM_THM; BEAL_WP_TEST_READ_TAP; BEAL_WP_TAP_SEES_READ;
    BEAL_PACKET_ROW_TAP_CLAUSES; BEAL_PACKET_ENV_FINITE] THEN
  MATCH_MP_TAC(TAUT `(a ==> (b <=> c)) ==> (a /\ b <=> a /\ c)`) THEN
  DISCH_TAC THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC(MESON[]
   `(!i:num. R i ==> (X i <=> Y i))
    ==> ((!i. R i ==> X i) <=> (!i. R i ==> Y i))`) THEN
  X_GEN_TAC `i:num` THEN DISCH_TAC THEN
  AP_TERM_TAC THEN
  ASM_SMT_TAC[RESTRICTION; beal_pc_val; BEAL_PACKET_ENV_CARRIER]);;

let BEAL_PACKET_SEES_TAPS = prove
 (`!(k:K ring) v kappa (Z:beal_sm) W (q:num) A P x B h (m:num).
        beal_sm_scaled_model k v kappa Z /\
        FINITE A /\
        beal_packet k q A P /\
        beal_pc_world (beal_sm_series Z) W /\
        beal_pc_val (\z. beal_packet_assign A P) x
        ==> (beal_pc_world_sees W
               (beal_wp_test_read k v kappa Z (beal_packet_env A P)
                  (beal_packet_taps k q A P B h m)) x <=>
             beal_pc_world_assigns (beal_sm_series Z) W
               (\z. beal_packet_env A P) x /\
             !a (i:num).
                a IN A /\ i < q
                ==> beal_pc_world_has_tap_mod (beal_sm_series Z) k W
                      (beal_angle_cut (beal_packet_angle P)) (h a) m
                      (\z om. beal_packet_row k q A P (B a) i (x z om)))`,
  ASM_SMT_TAC[beal_packet_taps; BEAL_WP_TEST_READ_SUM; BEAL_PACKET_TAP;
    BEAL_PC_WORLD_SEES_FINSET_SUP; BEAL_PACKET_SEES_TAP; BEAL_PACKET_VAL_ENV]);;

(* ------------------------------------------------------------------------- *)
(* Markers.                                                                  *)
(* ------------------------------------------------------------------------- *)

let BEAL_PACKET_SEES_MARKERS_IFF = prove
 (`!(k:K ring) v kappa (Z:beal_sm) W (q:num) A P x ss h.
        beal_sm_scaled_model k v kappa Z /\
        FINITE A /\
        beal_packet k q A P /\
        (!a. a IN A ==> beal_packet_slots k (ss a)) /\
        beal_pc_world (beal_sm_series Z) W /\
        beal_pc_val (\z. beal_packet_assign A P) x
        ==> (beal_pc_world_sees W
               (beal_wp_test_read k v kappa Z (beal_packet_env A P)
                  (beal_packet_markers k q A P ss h)) x <=>
             beal_pc_world_assigns (beal_sm_series Z) W
               (\z. beal_packet_env A P) x /\
             !a s. a IN A /\ ~(ss a s = 0)
                   ==> beal_pc_world_sees W
                         (beal_wp_test_read k v kappa Z (beal_packet_env A P)
                            (beal_packet_marker k q A P a s h)) x)`,
  ASM_SMT_TAC[beal_packet_markers; BEAL_WP_TEST_READ_SUM; BEAL_WP_TEST_BIND;
    BEAL_PACKET_MARKER; BEAL_PACKET_SLOTS_MULTISET; BEAL_PACKET_VAL_ENV;
    BEAL_PC_WORLD_SEES_FINSET_SUP; BEAL_WP_TEST_READ_BIND]);;

(* Recognizing the marker reading with zero lid slope *)
let BEAL_PACKET_READ_MARKER = prove
 (`!(k:K ring) v kappa (Z:beal_sm) (q:num) A P a s h.
        beal_sm_scaled_model k v kappa Z /\
        FINITE A /\
        beal_packet k q A P /\
        a IN A /\
        beal_packet_slot k s
        ==> beal_wp_test_read k v kappa Z (beal_packet_env A P)
              (beal_packet_marker k q A P a s h) =
            beal_pc_read_fsup (beal_sm_series Z) (\z. beal_packet_env A P)
              (:bool)
              (\b. beal_pc_read_fsup (beal_sm_series Z)
                     (\z. beal_packet_env A P) {i:num | i < q}
                     (\i. beal_wp_win_read Z (beal_packet_env A P)
                            (beal_packet_marker_win k A P a s b i)
                            (beal_angle_leaf (beal_packet_angle P)
                                             (beal_packet_slot_band s))
                            h (&0)))`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_SM_NUMBER_FIELD) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_SM_FIN_PLACE) THEN
  MP_TAC(SPEC_ALL BEAL_PACKET_ENV_FINITE) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_SIMP_TAC[beal_packet_marker;
    BEAL_WP_TEST_READ_SUM; FINITE_BOOL; BEAL_WP_TEST_SUM; FINITE_NUMSEG_LT;
    IN_ELIM_THM; BEAL_WP_TEST_WIN; BEAL_PACKET_MARKER_WIN] THEN
  ASM_SMT_TAC[BEAL_PACKET_READ_FSUP_CONGR; BEAL_WP_TEST_READ_WIN;
    BEAL_PACKET_MARKER_WIN; BEAL_WP_WIN_SLOPE_ONE;
    BEAL_PACKET_MARKER_WIN_CLAUSES]);;

let BEAL_PACKET_SEES_MARKER = prove
 (`!(k:K ring) v kappa (Z:beal_sm) W (q:num) A P x a s h.
        beal_sm_scaled_model k v kappa Z /\
        FINITE A /\
        beal_packet k q A P /\
        a IN A /\
        beal_packet_slot k s /\
        beal_pc_world (beal_sm_series Z) W /\
        beal_pc_val (\z. beal_packet_assign A P) x
        ==> (beal_pc_world_sees W
               (beal_wp_test_read k v kappa Z (beal_packet_env A P)
                  (beal_packet_marker k q A P a s h)) x <=>
             beal_pc_world_assigns (beal_sm_series Z) W
               (\z. beal_packet_env A P) x /\
             !b (i:num).
                i < q
                ==> beal_sm_realizes_profile k Z W
                      (beal_cut_full (beal_angle_side (beal_packet_angle P) b))
                      (beal_band_up
                         (beal_angle_leaf (beal_packet_angle P)
                                          (beal_packet_slot_band s))
                         (&0) h)
                      (\z om. inverse (beal_packet_slot_sigma s)
                                      (beal_packet_sig A P a b i (x z om))))`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_SM_NUMBER_FIELD) THEN
  ASM_SIMP_TAC[BEAL_PACKET_READ_MARKER; BEAL_PC_WORLD_SEES_FINSET_SUP;
               BEAL_PACKET_VAL_ENV; IN_UNIV; IN_ELIM_THM;
               BEAL_WP_WIN_SEES_READ; BEAL_PACKET_MARKER_WIN;
               BEAL_PACKET_MARKER_WIN_CLAUSES; BEAL_BAND_LID_ZERO;
                 BEAL_PACKET_ENV_FINITE] THEN
  MATCH_MP_TAC(TAUT `(a ==> (b <=> c)) ==> (a /\ b <=> a /\ c)`) THEN
  DISCH_TAC THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC(MESON[]
   `(!(b:bool) (i:num). R i ==> (X b i <=> Y b i))
    ==> ((!b i. R i ==> X b i) <=> (!b i. R i ==> Y b i))`) THEN
  MAP_EVERY X_GEN_TAC [`b:bool`; `i:num`] THEN DISCH_TAC THEN
  AP_TERM_TAC THEN
  ASM_SMT_TAC[RESTRICTION; beal_pc_val; BEAL_PACKET_ENV_CARRIER]);;

let BEAL_PACKET_SEES_MARKERS = prove
 (`!(k:K ring) v kappa (Z:beal_sm) W (q:num) A P x ss h.
        beal_sm_scaled_model k v kappa Z /\
        FINITE A /\
        beal_packet k q A P /\
        (!a. a IN A ==> beal_packet_slots k (ss a)) /\
        beal_pc_world (beal_sm_series Z) W /\
        beal_pc_val (\z. beal_packet_assign A P) x
        ==> (beal_pc_world_sees W
               (beal_wp_test_read k v kappa Z (beal_packet_env A P)
                  (beal_packet_markers k q A P ss h)) x <=>
             beal_pc_world_assigns (beal_sm_series Z) W
               (\z. beal_packet_env A P) x /\
             !a s. a IN A /\ ~(ss a s = 0)
                   ==> !b (i:num).
                          i < q
                          ==> beal_sm_realizes_profile k Z W
                                (beal_cut_full
                                   (beal_angle_side (beal_packet_angle P) b))
                                (beal_band_up
                                   (beal_angle_leaf (beal_packet_angle P)
                                      (beal_packet_slot_band s))
                                   (&0) h)
                                (\z om. inverse (beal_packet_slot_sigma s)
                                          (beal_packet_sig A P a b i
                                             (x z om))))`,
  ASM_SMT_TAC[BEAL_PACKET_SEES_MARKERS_IFF; BEAL_PACKET_SEES_MARKER;
    BEAL_PACKET_SLOTS_MEM]);;

type_invention_error := false;;
