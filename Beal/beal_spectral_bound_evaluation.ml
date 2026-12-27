(* ========================================================================= *)
(* What a world of a scaled model sees of the tests of a snapshot (archive,  *)
(* idle reserve, mix test, flag test) in terms of tapped and flagged primed  *)
(* coordinate tuples; the splicing lemmas (the X half of one assignment      *)
(* with the Z half of another) and the feeds of the current markers on the   *)
(* primed X packets.                                                         *)
(*                                                                           *)
(*   beal_sb_eval_x k s q A st j n x, beal_sb_eval_z k s q A st j n x        *)
(*                                 the primed coordinate tuples X and Z of   *)
(*                                 the world value x                         *)
(*   BEAL_SB_EVAL_SEES_ARCHIVE, _SEES_IDLE_RESERVE, _SEES_MIX, _SEES_FLAG    *)
(*                                 what a world sees of the four tests       *)
(*   BEAL_SB_EVAL_ARCHIVE_UNSWAP, _NEW_UNSWAP, _FLAG_UNSWAP                  *)
(*                                 the splicing lemmas                       *)
(*   BEAL_SB_EVAL_ARCHIVE_OF_MIX   a world that sees the mix test sees the   *)
(*                                 archive                                   *)
(*   BEAL_SB_EVAL_FEEDS_SCALED     the feeds of the current markers          *)
(*                                                                           *)
(* Encoding (that of Beal/beal_spectral_bound_local.ml and                   *)
(* Beal/beal_calibration_primed_eval.ml).                                    *)
(* - At the type complex; the scaled model is Z with                         *)
(*   beal_sm_scaled_model k v (beal_cal_state_kappa st) Z; the environment   *)
(*   is beal_packet_env (beal_cal_state_ix s A) (beal_cal_state_p st); a     *)
(*   world value of assignments is x with                                    *)
(*   beal_pc_val (\z. beal_packet_assign ..) x; that the world W sees the    *)
(*   reading of a test T at x is                                             *)
(*   beal_pc_world_sees W (beal_wp_test_read k v (kappa) Z (env) T) x.       *)
(* - The tuples are indexed by a row j (j IN A) and a repetition n (n < q):  *)
(*   the quantifier over them is !j n. j IN A /\ n < q ==> ..                *)
(* - beal_sb_eval_x k s q A st j n x and beal_sb_eval_z k s q A st j n x     *)
(*   are the world values \z w i. beal_cal_state_x k s q A st j n (x z w) i  *)
(*   (resp. beal_cal_state_z), with values in idx->complex (the form of the  *)
(*   tuples of Beal/beal_spectral_bound_local.ml); the world W is not an     *)
(*   argument (the definitions do not use it) and they are polymorphic in    *)
(*   the types of the index and of the samples. The coordinates are          *)
(*   integers for all arguments (BEAL_CAL_STATE_X, _Z), so the integrality   *)
(*   hypotheses of Beal/beal_spectral_bound_local.ml are always met. The     *)
(*   sum of the two tuples is \z' w i. ring_add k (..) (..).                 *)
(* - beal_sb_tapped and beal_sb_flagged are taken at the cut                 *)
(*   beal_angle_cut (beal_packet_angle (beal_cal_state_p st)), over the      *)
(*   coordinates beal_cal_coord (beal_spectral_input_m s).                   *)
(* - The splice of two world values x, y is                                  *)
(*   \z w. beal_cal_state_splice s A (x z w) (y z w)                         *)
(*   (Beal/beal_spectral_bound_test.ml).                                     *)
(* - BEAL_SB_EVAL_FEEDS_SCALED: the slot is (ta,beal_cal_state_band s st);   *)
(*   the coordinate of the slot of ta is                                     *)
(*   ixinl (beal_spectral_input_slot_ix s ta); the feeds are                 *)
(*   beal_sm_feeds k Z W.                                                    *)
(* Hypotheses.                                                               *)
(* - BEAL_SB_EVAL_SEES_ARCHIVE, _SEES_MIX, _SEES_FLAG have no hypothesis on  *)
(*   W and x: both sides contain a reading (of the archive, the mix test,    *)
(*   the flag test; of the old marks) and are false unless W is a world and  *)
(*   x is typed.                                                             *)
(* - BEAL_SB_EVAL_SEES_IDLE_RESERVE: the right side is vacuous for q = 0,    *)
(*   so the world and the typing of x are hypotheses, next to                *)
(*   beal_pc_world_assigns.                                                  *)
(* - BEAL_SB_EVAL_ARCHIVE_UNSWAP, _NEW_UNSWAP, _FLAG_UNSWAP: the typing of   *)
(*   x and y is a hypothesis (the conclusion is a reading at x; the splices  *)
(*   need both in the assignments).                                          *)
(* - BEAL_SB_EVAL_ARCHIVE_OF_MIX, _FLAG_UNSWAP: the validity                 *)
(*   beal_sb_scene k s z of the scene is a hypothesis.                       *)
(* Inputs: Beal/beal_spectral_bound_local.ml (beal_sb_tapped,                *)
(* beal_sb_flagged and their laws; through it                                *)
(* Beal/beal_spectral_bound_setup.ml, Beal/beal_spectral_bound_comparison.ml *)
(* and Beal/beal_spectral_bound_test.ml), Beal/beal_window_price_read.ml     *)
(* (beal_wp_test_read), Beal/beal_calibration_primed_eval.ml                 *)
(* (BEAL_CAL_STATE_SEES_TAPS, _SEES_RESERVE, _SEES_ASK),                     *)
(* Beal/beal_packet_sees.ml (BEAL_PACKET_SEES_MARKERS),                      *)
(* Beal/beal_jet_bounds_marker_readings.ml (BEAL_PACKET_FEEDS_OUT,           *)
(* BEAL_SM_FEEDS_SUM).                                                       *)
(* Proofs. BEAL_SB_EVAL_SEES_ARCHIVE, _SEES_IDLE_RESERVE:                    *)
(* BEAL_WP_TEST_READ_ADD, BEAL_CAL_STATE_SEES_TAPS, _SEES_RESERVE at the     *)
(* idle action (BEAL_CAL_ACT_IDLE), BEAL_CAL_STATE_RESP_IDLE, the two halves *)
(* of the letters (BEAL_CAL_FORALL_IN_LETTER). BEAL_SB_EVAL_SEES_MIX: the    *)
(* same with BEAL_CAL_STATE_RESP_MIX, BEAL_CAL_ACT_MIX_CLAUSES and           *)
(* BEAL_CAL_CIPHER_FLAG_MUL_VEC (RING_OF_INTEGERS for ring_add).             *)
(* BEAL_SB_EVAL_SEES_FLAG: BEAL_CAL_STATE_FLAG_TAPS_EQ                       *)
(* (Beal/beal_spectral_bound_test.ml), BEAL_WP_TEST_READ_SUM,                *)
(* BEAL_CAL_STATE_SEES_ASK, BEAL_SB_FLAGGED_IFF.                             *)
(* BEAL_SB_EVAL_ARCHIVE_UNSWAP, _NEW_UNSWAP: BEAL_PACKET_SEES_MARKERS with   *)
(* BEAL_CAL_STATE_SPLICE_LETTER (a marker reads one letter); for the         *)
(* archive also BEAL_CAL_STATE_X_SPLICE, _Z_SPLICE.                          *)
(* BEAL_SB_EVAL_FEEDS_SCALED: BEAL_PACKET_SCALE_MARKERS,                     *)
(* BEAL_PACKET_SEES_MARKERS, BEAL_PACKET_FEEDS_OUT, BEAL_SM_FEEDS_SUM,       *)
(* _SMUL; the primed coordinate, a ring_sum in the ring of integers, is      *)
(* first written as the ring_sum of the field (RING_SUM_RING_OF_INTEGERS).   *)
(* BEAL_SB_EVAL_NEW_UNSWAP and _FEEDS_SCALED go through                      *)
(* BEAL_PACKET_SEES_MARKERS (the current slots sit on X letters only:        *)
(* beal_cal_current_slots), not through the sum form of the new marks, so    *)
(* the finiteness of the Galois group is not needed.                         *)
(* BEAL_SB_EVAL_ARCHIVE_OF_MIX: BEAL_SB_EVAL_SEES_MIX,                       *)
(* BEAL_SB_FLAGGED_BASAL, BEAL_SB_TAPPED_LEFT, BEAL_SB_EVAL_SEES_ARCHIVE.    *)
(* BEAL_SB_EVAL_FLAG_UNSWAP: BEAL_SB_FLAGGED_OF_AT, BEAL_SB_FLAGGED_LEFT,    *)
(* BEAL_PACKET_TYPED, BEAL_SB_READY_CEIL.                                    *)
(* Lemmas of the proofs: BEAL_SB_EVAL_SEES_WORLD, _READ_NORMAL (a reading of  *)
(* a test holds only in a world; for the packet environment, at an assigned  *)
(* value of assignments: both by the definition of the reading as a finite   *)
(* sup), _IDLE_TAPS, _MIX_TAPS (the taps of the idle and of the mix          *)
(* action on all letters, as tapped and flagged tuples), _SEES_ASK_SUM       *)
(* (what a world sees of a triple sum of exact-tap requests), _FORALL_IN_IX  *)
(* (the index set of a state by rows and letters), _VAL_SPLICE (the splice   *)
(* of two values of assignments is one), _FLAGGED_CONGR (beal_sb_flagged     *)
(* depends on the coordinates only).                                         *)
(* Arithmetic priority: real. Natural-number binders (q, n, m) annotated.    *)
(* ========================================================================= *)

type_invention_error := false;;
needs "Beal/pbeal_prelude.ml";;
needs "Beal/beal_prelude.ml";;
needs "Beal/beal_spectral_bound_local.ml";;
needs "Beal/beal_window_price_read.ml";;
needs "Beal/beal_calibration_primed_eval.ml";;
needs "Beal/beal_packet_sees.ml";;
needs "Beal/beal_jet_bounds_marker_readings.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* The primed coordinate tuples of a world value of assignments.             *)
(* ------------------------------------------------------------------------- *)

(* The X tuple of the world value x, for the row j and the repetition n *)
let beal_sb_eval_x = new_definition
 `beal_sb_eval_x (k:complex ring) (s:beal_input) (q:num) (A:idx->bool)
                 (st:beal_cal_state) (j:idx) (n:num) (x:Y->V->idx) =
    \(z:Y) (w:V) (i:idx). beal_cal_state_x k s q A st j n (x z w) i`;;

(* The Z tuple of the world value x, for the row j and the repetition n *)
let beal_sb_eval_z = new_definition
 `beal_sb_eval_z (k:complex ring) (s:beal_input) (q:num) (A:idx->bool)
                 (st:beal_cal_state) (j:idx) (n:num) (x:Y->V->idx) =
    \(z:Y) (w:V) (i:idx). beal_cal_state_z k s q A st j n (x z w) i`;;

(* ------------------------------------------------------------------------- *)
(* What a world sees of the archive, the reserve, the mix test and the flag  *)
(* test of a snapshot.                                                       *)
(* ------------------------------------------------------------------------- *)

(* ------------------------------------------------------------------------- *)
(* Lemmas of the proofs.                                                     *)
(* ------------------------------------------------------------------------- *)

(* A reading of a test holds only in a world (by the definitions: no         *)
(* hypothesis)                                                               *)
let BEAL_SB_EVAL_SEES_WORLD = prove
 (`!(k:K ring) v kappa (Z:beal_sm) E t W x.
        beal_pc_world_sees W (beal_wp_test_read k v kappa Z E t) x
        ==> beal_pc_world (beal_sm_series Z) W`,
  SIMP_TAC[beal_pc_world_sees; beal_wp_test_read; beal_pc_read_fsup;
           beal_pc_read_bot]);;

(* A reading of a test of the packet environment of a state is normalized:   *)
(* it holds only in a world, at a value of assignments that the world        *)
(* assigns                                                                   *)
let BEAL_SB_EVAL_READ_NORMAL = prove
 (`!k v (Z:beal_sm_cx) kappa s
    (q:num) A st T' W x.
        beal_sm_scaled_model k v kappa Z /\
        FINITE A /\ beal_cal_state k s q A st /\
        beal_wp_test k
          (beal_packet_env (beal_cal_state_ix s A) (beal_cal_state_p st)) T' /\
        beal_pc_world_sees W
          (beal_wp_test_read k v kappa Z
             (beal_packet_env (beal_cal_state_ix s A) (beal_cal_state_p st))
             T') x
        ==> beal_pc_world (beal_sm_series Z) W /\
            beal_pc_val
              (\z. beal_packet_assign (beal_cal_state_ix s A)
                                      (beal_cal_state_p st)) x /\
            beal_pc_world_assigns (beal_sm_series Z) W
              (\z. beal_packet_env (beal_cal_state_ix s A)
                                   (beal_cal_state_p st)) x`,
  REWRITE_TAC[beal_pc_world_sees; beal_wp_test_read; beal_pc_read_fsup;
              beal_pc_read_bot] THEN
  REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[GSYM BEAL_PACKET_ENV_CARRIER; BEAL_CAL_STATE_IX_FINITE]);;

(* The taps of the idle action on all letters are the taps of the two primed *)
(* tuples (BEAL_CAL_FORALL_IN_LETTER, BEAL_CAL_STATE_RESP_IDLE; used for     *)
(* BEAL_SB_EVAL_SEES_ARCHIVE and BEAL_SB_EVAL_SEES_IDLE_RESERVE)             *)
let BEAL_SB_EVAL_IDLE_TAPS = prove
 (`!k (Z:beal_sm_cx) s (q:num) A st
    W c D (m:num) x.
        (!j (n:num) i.
            j IN A /\ n < q /\ i IN beal_cal_letter (beal_spectral_input_m s)
            ==> beal_pc_world_has_tap_mod (beal_sm_series Z) k W c (D j) m
                  (\z om. beal_cal_state_resp k s q A st (beal_cal_act_idle k)
                            j n (x z om) i)) <=>
        (!j (n:num). j IN A /\ n < q
             ==> beal_sb_tapped k Z (beal_cal_coord (beal_spectral_input_m s))
                   W c (D j) m (beal_sb_eval_x k s q A st j n x)) /\
        (!j (n:num). j IN A /\ n < q
             ==> beal_sb_tapped k Z (beal_cal_coord (beal_spectral_input_m s))
                   W c (D j) m (beal_sb_eval_z k s q A st j n x))`,
  REPEAT GEN_TAC THEN
  SIMP_TAC[beal_sb_tapped; beal_sb_eval_x; beal_sb_eval_z; beal_cal_state_x; beal_cal_state_z;
    BEAL_CAL_STATE_RESP_IDLE; TAUT `a /\ b /\ c ==> d <=> a /\ b ==> c ==> d`;
    RIGHT_FORALL_IMP_THM; BEAL_CAL_FORALL_IN_LETTER;
    TAUT `(p ==> q /\ r) <=> (p ==> q) /\ (p ==> r)`; FORALL_AND_THM]);;

(* The taps of the mix action on all letters: the X + Z tuple is flagged and *)
(* the Z tuple is tapped (BEAL_CAL_STATE_RESP_MIX,                           *)
(* BEAL_CAL_CIPHER_FLAG_MUL_VEC, BEAL_CAL_ACT_MIX_CLAUSES; used for          *)
(* BEAL_SB_EVAL_SEES_MIX)                                                    *)
let BEAL_SB_EVAL_MIX_TAPS = prove
 (`!k emb v (Z:beal_sm_cx) s (q:num)
    A st W z c D x.
        beal_spectral_field k /\ beal_spectral_input k emb s /\
        v IN tr_arith_fin_place k
        ==> ((!j (n:num) i.
                j IN A /\ n < q /\
                i IN beal_cal_letter (beal_spectral_input_m s)
                ==> beal_pc_world_has_tap_mod (beal_sm_series Z) k W c
                      (D j + beal_cal_act_h
                               (beal_cal_act_mix k s (beal_sb_scene_u z)
                                                 (beal_sb_scene_t z) v) i) 0
                      (\z' om. beal_cal_state_resp k s q A st
                                 (beal_cal_act_mix k s (beal_sb_scene_u z)
                                                   (beal_sb_scene_t z) v)
                                 j n (x z' om) i)) <=>
             (!j (n:num). j IN A /\ n < q
                  ==> beal_sb_flagged k v Z s W z c (D j)
                        (\z' w i. ring_add k
                                    (beal_sb_eval_x k s q A st j n x z' w i)
                                    (beal_sb_eval_z k s q A st j n x z' w i))) /\
             (!j (n:num). j IN A /\ n < q
                  ==> beal_sb_tapped k Z
                        (beal_cal_coord (beal_spectral_input_m s)) W c (D j) 0
                        (beal_sb_eval_z k s q A st j n x)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ASM_SIMP_TAC[beal_sb_flagged; beal_sb_tapped; beal_sb_eval_x; beal_sb_eval_z;
    BEAL_CAL_ACT_MIX_CLAUSES; BEAL_CAL_STATE_RESP_MIX; RING_OF_INTEGERS;
    BEAL_CAL_CIPHER_FLAG_MUL_VEC; BEAL_CAL_STATE_X; BEAL_CAL_STATE_Z;
    REWRITE_RULE[RING_OF_INTEGERS] (ISPEC `ring_of_integers (k:complex ring)` RING_ADD);
    TAUT `a /\ b /\ c ==> d <=> a /\ b ==> c ==> d`; RIGHT_FORALL_IMP_THM;
    BEAL_CAL_FORALL_IN_LETTER; TR_BASIC_IXCASE; REAL_ADD_RID;
    TAUT `(p ==> q /\ r) <=> (p ==> q) /\ (p ==> r)`; FORALL_AND_THM]);;

(* What a world sees of a sum over the rows, the repetitions and a finite    *)
(* set of coordinates of exact-tap requests (BEAL_WP_TEST_READ_SUM,          *)
(* BEAL_PC_WORLD_SEES_FINSET_SUP, BEAL_CAL_STATE_SEES_ASK; used for          *)
(* BEAL_SB_EVAL_SEES_FLAG)                                                   *)
let BEAL_SB_EVAL_SEES_ASK_SUM = prove
 (`!k v (Z:beal_sm_cx) s (q:num) A
    st W x (J:idx->bool) f H (m:num).
        beal_sm_scaled_model k v (beal_cal_state_kappa st) Z /\
        FINITE A /\ beal_cal_state k s q A st /\ FINITE J /\
        beal_pc_world (beal_sm_series Z) W /\
        beal_pc_val
          (\z. beal_packet_assign (beal_cal_state_ix s A)
                                  (beal_cal_state_p st)) x /\
        beal_pc_world_assigns (beal_sm_series Z) W
          (\z. beal_packet_env (beal_cal_state_ix s A)
                               (beal_cal_state_p st)) x /\
        (!j (n:num) i y. f j n i y IN ring_carrier (ring_of_integers k))
        ==> (beal_pc_world_sees W
               (beal_wp_test_read k v (beal_cal_state_kappa st) Z
                  (beal_packet_env (beal_cal_state_ix s A)
                                   (beal_cal_state_p st))
                  (beal_wp_test_sum k
                     (beal_packet_env (beal_cal_state_ix s A)
                                      (beal_cal_state_p st)) A
                     (\j. beal_wp_test_sum k
                            (beal_packet_env (beal_cal_state_ix s A)
                                             (beal_cal_state_p st))
                            {n:num | n < q}
                            (\n. beal_wp_test_sum k
                                   (beal_packet_env (beal_cal_state_ix s A)
                                                    (beal_cal_state_p st)) J
                                   (\i. beal_cal_state_ask s A st (f j n i)
                                          (H j i) m))))) x <=>
             !j (n:num) i.
                 j IN A /\ n < q /\ i IN J
                 ==> beal_pc_world_has_tap_mod (beal_sm_series Z) k W
                       (beal_angle_cut
                          (beal_packet_angle (beal_cal_state_p st)))
                       (H j i) m (\z om. f j n i (x z om)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_CAL_STATE_PACKET) THEN
  ASM_SIMP_TAC[BEAL_WP_TEST_READ_SUM; BEAL_WP_TEST_SUM; FINITE_NUMSEG_LT; BEAL_CAL_STATE_ASK;
    BEAL_PC_WORLD_SEES_FINSET_SUP; IN_ELIM_THM; BEAL_PACKET_ENV_CARRIER;
      BEAL_CAL_STATE_IX_FINITE] THEN
  ASM_SMT_TAC[BEAL_CAL_STATE_SEES_ASK]);;

let BEAL_SB_EVAL_SEES_ARCHIVE = prove
 (`!k emb v (Z:beal_sm_cx) s (q:num) A st W x.
        beal_spectral_field k /\ beal_spectral_input k emb s /\
        beal_sm_scaled_model k v (beal_cal_state_kappa st) Z /\
        FINITE A /\ beal_cal_state k s q A st
        ==> (beal_pc_world_sees W
               (beal_wp_test_read k v (beal_cal_state_kappa st) Z (beal_packet_env
                     (beal_cal_state_ix s A) (beal_cal_state_p st)) (beal_cal_state_archive k s q A
                     st)) x <=>
             beal_pc_world_sees W
               (beal_wp_test_read k v (beal_cal_state_kappa st) Z (beal_packet_env
                     (beal_cal_state_ix s A) (beal_cal_state_p st)) (beal_cal_state_old_marks k s q
                     A st)) x /\
             (!j (n:num). j IN A /\ n < q
                  ==> beal_sb_tapped k Z (beal_cal_coord (beal_spectral_input_m s)) W
                        (beal_angle_cut (beal_packet_angle (beal_cal_state_p st)))
                        (beal_cal_state_d st j) 0
                        (beal_sb_eval_x k s q A st j n x)) /\
             (!j (n:num). j IN A /\ n < q
                  ==> beal_sb_tapped k Z (beal_cal_coord (beal_spectral_input_m s)) W
                        (beal_angle_cut (beal_packet_angle (beal_cal_state_p st)))
                        (beal_cal_state_d st j) 0
                        (beal_sb_eval_z k s q A st j n x)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[beal_cal_state_archive; BEAL_WP_TEST_READ_ADD;
              BEAL_PC_WORLD_SEES_SUP] THEN
  MATCH_MP_TAC(TAUT `(p ==> (q <=> r)) ==> (p /\ q <=> p /\ r)`) THEN
  DISCH_TAC THEN ASSUME_TAC(SPEC_ALL BEAL_CAL_STATE_OLD_MARKS) THEN
  ASM_SIMP_TAC[BEAL_CAL_STATE_SEES_TAPS; BEAL_CAL_ACT_IDLE; BEAL_SB_EVAL_READ_NORMAL;
    BEAL_CAL_ACT_IDLE_CLAUSES; REAL_ADD_RID] THEN
  MATCH_ACCEPT_TAC BEAL_SB_EVAL_IDLE_TAPS);;

(* The right side is vacuous for q = 0: the world and the typing of x are    *)
(* hypotheses                                                                *)
let BEAL_SB_EVAL_SEES_IDLE_RESERVE = prove
 (`!k emb v (Z:beal_sm_cx) s (q:num) A st W x (m:num) H.
        beal_spectral_field k /\ beal_spectral_input k emb s /\
        beal_sm_scaled_model k v (beal_cal_state_kappa st) Z /\
        FINITE A /\ beal_cal_state k s q A st /\
        beal_pc_world (beal_sm_series Z) W /\
        beal_pc_val (\z. (beal_packet_assign (beal_cal_state_ix s A) (beal_cal_state_p st))) x /\
        beal_pc_world_assigns (beal_sm_series Z) W (\z. (beal_packet_env (beal_cal_state_ix s A)
              (beal_cal_state_p st))) x
        ==> (beal_pc_world_sees W
               (beal_wp_test_read k v (beal_cal_state_kappa st) Z (beal_packet_env
                     (beal_cal_state_ix s A) (beal_cal_state_p st))
                  (beal_cal_state_reserve k s q A st (beal_cal_act_idle k) m H)) x <=>
             !j (n:num). j IN A /\ n < q
                 ==> beal_sb_tapped k Z (beal_cal_coord (beal_spectral_input_m s)) W
                       (beal_angle_cut (beal_packet_angle (beal_cal_state_p st))) H m
                       (beal_sb_eval_x k s q A st j n x) /\
                     beal_sb_tapped k Z (beal_cal_coord (beal_spectral_input_m s)) W
                           (beal_angle_cut (beal_packet_angle (beal_cal_state_p st))) H m
                       (beal_sb_eval_z k s q A st j n x))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ASM_SIMP_TAC[BEAL_CAL_STATE_SEES_RESERVE; BEAL_CAL_ACT_IDLE; BEAL_SB_EVAL_IDLE_TAPS] THEN
  MESON_TAC[]);;

let BEAL_SB_EVAL_SEES_MIX = prove
 (`!k emb v (Z:beal_sm_cx) s (q:num) A z st W x.
        beal_spectral_field k /\ beal_spectral_input k emb s /\
        beal_sm_scaled_model k v (beal_cal_state_kappa st) Z /\
        FINITE A /\ beal_cal_state k s q A st
        ==> (beal_pc_world_sees W
               (beal_wp_test_read k v (beal_cal_state_kappa st) Z (beal_packet_env
                     (beal_cal_state_ix s A) (beal_cal_state_p st))
                  (beal_cal_state_mix_test k s q A st (beal_sb_scene_u z) (beal_sb_scene_t z) v)) x
                        <=>
             beal_pc_world_sees W
               (beal_wp_test_read k v (beal_cal_state_kappa st) Z (beal_packet_env
                     (beal_cal_state_ix s A) (beal_cal_state_p st)) (beal_cal_state_old_marks k s q
                     A st)) x /\
             beal_pc_world_sees W
               (beal_wp_test_read k v (beal_cal_state_kappa st) Z (beal_packet_env
                     (beal_cal_state_ix s A) (beal_cal_state_p st)) (beal_cal_state_new_marks k s q
                     A st)) x /\
             (!j (n:num). j IN A /\ n < q
                  ==> beal_sb_flagged k v Z s W z (beal_angle_cut (beal_packet_angle
                        (beal_cal_state_p st))) (beal_cal_state_d st j)
                        (\z' w i. ring_add k
                                    (beal_sb_eval_x k s q A st j n x z' w i)
                                    (beal_sb_eval_z k s q A st j n x z' w i))) /\
             (!j (n:num). j IN A /\ n < q
                  ==> beal_sb_tapped k Z (beal_cal_coord (beal_spectral_input_m s)) W
                        (beal_angle_cut (beal_packet_angle (beal_cal_state_p st)))
                        (beal_cal_state_d st j) 0
                        (beal_sb_eval_z k s q A st j n x)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[beal_cal_state_mix_test; beal_cal_state_marks;
              BEAL_WP_TEST_READ_ADD; BEAL_PC_WORLD_SEES_SUP; GSYM CONJ_ASSOC] THEN
  MATCH_MP_TAC(TAUT `(p ==> (q <=> r)) ==> (p /\ q <=> p /\ r)`) THEN
  DISCH_TAC THEN ASSUME_TAC(SPEC_ALL BEAL_CAL_STATE_OLD_MARKS) THEN
  MATCH_MP_TAC(TAUT `(q <=> r) ==> (p /\ q <=> p /\ r)`) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_SM_FIN_PLACE) THEN
  ASM_SIMP_TAC[BEAL_CAL_STATE_SEES_TAPS; BEAL_CAL_ACT_MIX;
               BEAL_SB_EVAL_READ_NORMAL; BEAL_SB_EVAL_MIX_TAPS]);;

let BEAL_SB_EVAL_SEES_FLAG = prove
 (`!k emb v (Z:beal_sm_cx) s (q:num) A z st W x.
        beal_spectral_field k /\ beal_spectral_input k emb s /\
        beal_sm_scaled_model k v (beal_cal_state_kappa st) Z /\
        FINITE A /\ beal_cal_state k s q A st
        ==> (beal_pc_world_sees W
               (beal_wp_test_read k v (beal_cal_state_kappa st) Z (beal_packet_env
                     (beal_cal_state_ix s A) (beal_cal_state_p st))
                  (beal_cal_state_flag_test k s q A st (beal_sb_scene_u z) (beal_sb_scene_t z) v))
                        x <=>
             beal_pc_world_sees W
               (beal_wp_test_read k v (beal_cal_state_kappa st) Z (beal_packet_env
                     (beal_cal_state_ix s A) (beal_cal_state_p st)) (beal_cal_state_old_marks k s q
                     A st)) x /\
             beal_pc_world_sees W
               (beal_wp_test_read k v (beal_cal_state_kappa st) Z (beal_packet_env
                     (beal_cal_state_ix s A) (beal_cal_state_p st)) (beal_cal_state_new_marks k s q
                     A st)) x /\
             (!j (n:num). j IN A /\ n < q
                  ==> beal_sb_flagged k v Z s W z (beal_angle_cut (beal_packet_angle
                        (beal_cal_state_p st))) (beal_cal_state_d st j)
                        (beal_sb_eval_x k s q A st j n x)) /\
             (!j (n:num). j IN A /\ n < q
                  ==> beal_sb_tapped k Z (beal_cal_coord (beal_spectral_input_m s)) W
                        (beal_angle_cut (beal_packet_angle (beal_cal_state_p st)))
                        (beal_cal_state_d st j) 0
                        (beal_sb_eval_z k s q A st j n x)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_SM_FIN_PLACE) THEN
  REWRITE_TAC[beal_cal_state_flag_test] THEN
  MP_TAC(ISPECL
   [`k:complex ring`; `emb:(complex->bool)->complex->real`; `s:beal_input`;
    `q:num`; `A:idx->bool`; `st:beal_cal_state`; `beal_sb_scene_u z`;
    `beal_sb_scene_t z`; `v:complex->bool`] BEAL_CAL_STATE_FLAG_TAPS_EQ) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[beal_cal_state_neutral_test;
              beal_cal_state_marks; beal_cal_state_lock_test;
              BEAL_WP_TEST_READ_ADD; BEAL_PC_WORLD_SEES_SUP;
              GSYM CONJ_ASSOC] THEN
  MATCH_MP_TAC(TAUT `(p ==> (q <=> r)) ==> (p /\ q <=> p /\ r)`) THEN
  DISCH_TAC THEN ASSUME_TAC(SPEC_ALL BEAL_CAL_STATE_OLD_MARKS) THEN
  MATCH_MP_TAC(TAUT `(q <=> r) ==> (p /\ q <=> p /\ r)`) THEN
  ASM_SIMP_TAC[BEAL_SB_EVAL_SEES_ASK_SUM; BEAL_SB_EVAL_READ_NORMAL; BEAL_CAL_X_COORD_FINITE;
    BEAL_CAL_COORD_FINITE; TR_BASIC_FINITE_IXNUMS; BEAL_CAL_STATE_Z; BEAL_CAL_STATE_X;
    BEAL_CAL_CIPHER_VAL; BEAL_CAL_FLAG_VAL; BEAL_SB_FLAGGED_IFF; beal_sb_eval_x; ETA_AX;
    beal_sb_tapped; beal_sb_eval_z; TAUT `a /\ b /\ c ==> d <=> a /\ b ==> c ==> d`;
    RIGHT_FORALL_IMP_THM] THEN
  ASM_SMT_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Splicing: the X half of one assignment with the Z half of another.        *)
(* ------------------------------------------------------------------------- *)

(* The index set of a state: the pairs of a row and a letter, the letter in  *)
(* the X half or in the Z half (lemma of the proofs)                         *)
let BEAL_SB_EVAL_FORALL_IN_IX = prove
 (`!s A P.
        (!a. a IN beal_cal_state_ix s A ==> P a) <=>
        (!a c. a IN A /\ c IN beal_cal_coord (beal_spectral_input_m s)
               ==> P (ixpair a (ixinl c))) /\
        (!a c. a IN A /\ c IN beal_cal_coord (beal_spectral_input_m s)
               ==> P (ixpair a (ixinr c)))`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[beal_cal_state_ix; TR_BASIC_FORALL_IN_IXPROD; IMP_CONJ; RIGHT_FORALL_IMP_THM;
    BEAL_CAL_FORALL_IN_LETTER; TAUT `(p ==> q /\ r) <=> (p ==> q) /\ (p ==> r)`; FORALL_AND_THM]);;

(* The splice of two values of assignments is a value of assignments (lemma  *)
(* of the proofs)                                                            *)
let BEAL_SB_EVAL_VAL_SPLICE = prove
 (`!s A st (x:Y->V->idx) y.
        FINITE A /\
        beal_pc_val
          (\z. beal_packet_assign (beal_cal_state_ix s A)
                                  (beal_cal_state_p st)) x /\
        beal_pc_val
          (\z. beal_packet_assign (beal_cal_state_ix s A)
                                  (beal_cal_state_p st)) y
        ==> beal_pc_val
              (\z. beal_packet_assign (beal_cal_state_ix s A)
                                      (beal_cal_state_p st))
              (\z w. beal_cal_state_splice s A (x z w) (y z w))`,
  SIMP_TAC[beal_pc_val; BEAL_CAL_STATE_SPLICE]);;

(* Splicing recovers the archive *)
let BEAL_SB_EVAL_ARCHIVE_UNSWAP = prove
 (`!k emb v (Z:beal_sm_cx) s (q:num) A st W x y.
        beal_spectral_field k /\ beal_spectral_input k emb s /\
        beal_sm_scaled_model k v (beal_cal_state_kappa st) Z /\
        FINITE A /\ beal_cal_state k s q A st /\
        beal_pc_val (\z. (beal_packet_assign (beal_cal_state_ix s A) (beal_cal_state_p st))) x /\
              beal_pc_val (\z. (beal_packet_assign (beal_cal_state_ix s A) (beal_cal_state_p st)))
              y /\
        beal_pc_world_assigns (beal_sm_series Z) W (\z. (beal_packet_env (beal_cal_state_ix s A)
              (beal_cal_state_p st))) x /\
        beal_pc_world_sees W
          (beal_wp_test_read k v (beal_cal_state_kappa st) Z (beal_packet_env (beal_cal_state_ix s
                A) (beal_cal_state_p st)) (beal_cal_state_archive k s q A st))
          (\z w. beal_cal_state_splice s A (x z w) (y z w)) /\
        beal_pc_world_sees W
          (beal_wp_test_read k v (beal_cal_state_kappa st) Z (beal_packet_env (beal_cal_state_ix s
                A) (beal_cal_state_p st)) (beal_cal_state_archive k s q A st))
          (\z w. beal_cal_state_splice s A (y z w) (x z w))
        ==> beal_pc_world_sees W
              (beal_wp_test_read k v (beal_cal_state_kappa st) Z (beal_packet_env
                    (beal_cal_state_ix s A) (beal_cal_state_p st)) (beal_cal_state_archive k s q A
                    st)) x`,
  REPEAT GEN_TAC THEN
  INTRO_TAC "field input sm fin state vx vy ax h1 h2" THEN
  USE_THEN "state" (ASSUME_TAC o MATCH_MP BEAL_CAL_STATE_PACKET) THEN
  SUBGOAL_THEN `FINITE (beal_cal_state_ix s A)` ASSUME_TAC THENL
   [ASM_SIMP_TAC[BEAL_CAL_STATE_IX_FINITE]; ALL_TAC] THEN
  USE_THEN "h1" (ASSUME_TAC o MATCH_MP BEAL_SB_EVAL_SEES_WORLD) THEN
  (* what the world sees of the archive (BEAL_SB_EVAL_SEES_ARCHIVE) and of   *)
  (* the old markers (BEAL_PACKET_SEES_MARKERS); the two splices are values  *)
  (* of assignments                                                          *)
  REMOVE_THEN "h2" MP_TAC THEN REMOVE_THEN "h1" MP_TAC THEN
  ASM_SIMP_TAC[BEAL_SB_EVAL_SEES_ARCHIVE; beal_cal_state_old_marks;
               BEAL_PACKET_SEES_MARKERS; BEAL_CAL_STATE_OLD_SLOTS;
               BEAL_SB_EVAL_VAL_SPLICE] THEN
  (* a marker reads one letter, and the splice has the X letters of its      *)
  (* first argument and the Z letters of its second                          *)
  ASM_SIMP_TAC[beal_sb_tapped; beal_sb_eval_x; beal_sb_eval_z;
               BEAL_CAL_STATE_X_SPLICE; BEAL_CAL_STATE_Z_SPLICE] THEN
  REWRITE_TAC[IMP_CONJ; RIGHT_FORALL_IMP_THM] THEN
  ASM_SIMP_TAC[BEAL_SB_EVAL_FORALL_IN_IX; beal_packet_sig;
    BEAL_CAL_STATE_SPLICE_LETTER]);;

let BEAL_SB_EVAL_NEW_UNSWAP = prove
 (`!k emb v (Z:beal_sm_cx) s (q:num) A st W x y.
        beal_spectral_field k /\ beal_spectral_input k emb s /\
        beal_sm_scaled_model k v (beal_cal_state_kappa st) Z /\
        FINITE A /\ beal_cal_state k s q A st /\
        beal_pc_val (\z. (beal_packet_assign (beal_cal_state_ix s A) (beal_cal_state_p st))) x /\
              beal_pc_val (\z. (beal_packet_assign (beal_cal_state_ix s A) (beal_cal_state_p st)))
              y /\
        beal_pc_world_assigns (beal_sm_series Z) W (\z. (beal_packet_env (beal_cal_state_ix s A)
              (beal_cal_state_p st))) x /\
        beal_pc_world_sees W
          (beal_wp_test_read k v (beal_cal_state_kappa st) Z (beal_packet_env (beal_cal_state_ix s
                A) (beal_cal_state_p st)) (beal_cal_state_new_marks k s q A st))
          (\z w. beal_cal_state_splice s A (x z w) (y z w))
        ==> beal_pc_world_sees W
              (beal_wp_test_read k v (beal_cal_state_kappa st) Z (beal_packet_env
                    (beal_cal_state_ix s A) (beal_cal_state_p st)) (beal_cal_state_new_marks k s q
                    A st)) x`,
  REPEAT GEN_TAC THEN
  INTRO_TAC "field input sm fin state vx vy ax h1" THEN
  USE_THEN "state" (ASSUME_TAC o MATCH_MP BEAL_CAL_STATE_PACKET) THEN
  USE_THEN "sm" (ASSUME_TAC o MATCH_MP BEAL_SM_NUMBER_FIELD) THEN
  USE_THEN "h1" (ASSUME_TAC o MATCH_MP BEAL_SB_EVAL_SEES_WORLD) THEN
  REMOVE_THEN "h1" MP_TAC THEN
  ASM_SIMP_TAC[beal_cal_state_new_marks; BEAL_PACKET_SEES_MARKERS; BEAL_CAL_STATE_NEW_SLOTS;
    BEAL_CAL_STATE_IX_FINITE; BEAL_SB_EVAL_VAL_SPLICE] THEN
  DISCH_THEN(MP_TAC o CONJUNCT2) THEN
  (* the current slots sit on X letters only *)
  ASM_SIMP_TAC[beal_cal_state_new_slots; beal_cal_current_slots; IMP_CONJ; RIGHT_FORALL_IMP_THM;
    BEAL_SB_EVAL_FORALL_IN_IX; TR_BASIC_IXPAIR; TR_BASIC_IXSUM_INJ; beal_packet_sig;
    BEAL_CAL_STATE_SPLICE_LETTER]);;

(* Current markers give feeds on primed X packets; works also at any changed *)
(* depth (used in neutral substitution)                                      *)
let BEAL_SB_EVAL_FEEDS_SCALED = prove
 (`!k emb v (Z:beal_sm_cx) s (q:num) A st W x r t j
       (n:num) ta.
        beal_spectral_field k /\ beal_spectral_input k emb s /\
        beal_sm_scaled_model k v (beal_cal_state_kappa st) Z /\
        FINITE A /\ beal_cal_state k s q A st /\
        beal_pc_world_sees W
          (beal_wp_test_read k v (beal_cal_state_kappa st) Z (beal_packet_env (beal_cal_state_ix s
                A) (beal_cal_state_p st))
             (beal_wp_test_scale r (beal_cal_state_new_marks k s q A st))) x /\
        j IN A /\ n < q /\
        &4 * t <= r * beal_cal_state_top st /\
        ta IN group_carrier (galois_group (subfield_generated k {},k) I)
        ==> beal_sm_feeds k Z W (beal_angle_cut (beal_packet_angle (beal_cal_state_p st)))
              (ta,beal_cal_state_band s st) t
              (\z w. beal_cal_state_x k s q A st j n (x z w)
                       (ixinl (beal_spectral_input_slot_ix s ta)))`,
  REPEAT GEN_TAC THEN
  INTRO_TAC "field input sm fin state h jA nq le ta" THEN
  USE_THEN "state" (ASSUME_TAC o MATCH_MP BEAL_CAL_STATE_PACKET) THEN
  USE_THEN "sm" (ASSUME_TAC o MATCH_MP BEAL_SM_NUMBER_FIELD) THEN
  SUBGOAL_THEN `FINITE (beal_cal_state_ix s A)` ASSUME_TAC THENL
   [ASM_SIMP_TAC[BEAL_CAL_STATE_IX_FINITE]; ALL_TAC] THEN
  (* the scaled markers are the markers at the height r * top *)
  USE_THEN "h" MP_TAC THEN REWRITE_TAC[beal_cal_state_new_marks] THEN
  ASM_SIMP_TAC[BEAL_PACKET_SCALE_MARKERS; BEAL_CAL_STATE_NEW_SLOTS] THEN
  DISCH_THEN(LABEL_TAC "hm") THEN
  USE_THEN "hm" (MP_TAC o PART_MATCH (rand o rand o rand o rand o lhand)
    BEAL_SB_EVAL_READ_NORMAL o concl) THEN
  ASM_REWRITE_TAC[BEAL_PACKET_MARKERS] THEN STRIP_TAC THEN
  USE_THEN "hm" (MP_TAC o PART_MATCH (lhand o rand)
    BEAL_PACKET_SEES_MARKERS o concl) THEN
  ASM_SIMP_TAC[BEAL_CAL_STATE_NEW_SLOTS] THEN
  DISCH_THEN(LABEL_TAC "mk") THEN
  (* the letter of the slot of ta in the row a' *)
  SUBGOAL_THEN
   `!a'. a' IN A
         ==> ixpair a' (ixinl (ixinl (beal_spectral_input_slot_ix s ta))) IN
             beal_cal_state_ix s A`
  (LABEL_TAC "aix") THENL
   [ASM_SMT_TAC[beal_cal_state_ix; TR_BASIC_IXPAIR_IN_IXPROD; beal_cal_letter; beal_cal_coord;
     TR_BASIC_IXINL_IN_IXSUM; BEAL_CAL_X_COORD_ROWS; BEAL_SPECTRAL_INPUT_SLOT_IX];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `beal_packet_slot (k:complex ring) (ta,beal_cal_state_band s st)`
  ASSUME_TAC THENL
   [ASM_REWRITE_TAC[beal_packet_slot; BEAL_PACKET_SLOT_CLAUSES]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!a'. a' IN A
         ==> beal_cal_state_mat_b st j a' IN
             ring_carrier (ring_of_integers (k:complex ring))`
  (LABEL_TAC "mb") THENL
   [ASM_SMT_TAC[beal_cal_state];
    ALL_TAC] THEN
  (* the primed coordinate is the sum over the rows, in the field *)
  SUBGOAL_THEN
   `(\(z:I#(B)beal_lm_iota) (w:beal_sm_samples).
       beal_cal_state_x k s q A st j n (x z w)
         (ixinl (beal_spectral_input_slot_ix s ta))) =
    (\z w. ring_sum k A
            (\a'. ring_mul k (beal_cal_state_mat_b st j a')
                    (beal_packet_out k q (beal_cal_state_ix s A)
                       (beal_cal_state_p st)
                       (ixpair a'
                          (ixinl (ixinl (beal_spectral_input_slot_ix s ta))))
                       n (x z w))))`
  SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM; beal_cal_state_x; beal_cal_state_primed] THEN
    REPEAT GEN_TAC THEN REWRITE_TAC[RING_OF_INTEGERS] THEN
    ASM_SMT_TAC[RING_SUM_RING_OF_INTEGERS; RING_OF_INTEGERS; RING_MUL; BEAL_PACKET_OUT];
    ALL_TAC] THEN
  (* BEAL_SM_FEEDS_SUM, BEAL_SM_FEEDS_SMUL, then BEAL_PACKET_FEEDS_OUT at the *)
  (* row a'                                                                  *)
  MATCH_MP_TAC BEAL_SM_FEEDS_SUM THEN
  MAP_EVERY EXISTS_TAC [`v:complex->bool`; `beal_cal_state_kappa st`] THEN
  ASM_REWRITE_TAC[] THEN X_GEN_TAC `a':idx` THEN DISCH_TAC THEN
  MATCH_MP_TAC BEAL_SM_FEEDS_SMUL THEN ASM_SIMP_TAC[] THEN
  MATCH_MP_TAC BEAL_PACKET_FEEDS_OUT THEN
  MAP_EVERY EXISTS_TAC
   [`v:complex->bool`; `beal_cal_state_kappa st`;
    `r * beal_cal_state_top st`] THEN
  ASM_SIMP_TAC[] THEN
  USE_THEN "mk" MATCH_MP_TAC THEN ASM_SIMP_TAC[beal_cal_state_new_slots; beal_cal_current_slots;
    TR_BASIC_IXPAIR; BEAL_PACKET_SLOT_CLAUSES] THEN ARITH_TAC);;

let BEAL_SB_EVAL_ARCHIVE_OF_MIX = prove
 (`!k emb v (Z:beal_sm_cx) s (q:num) A z st W x.
        beal_spectral_field k /\ beal_spectral_input k emb s /\
        beal_sm_scaled_model k v (beal_cal_state_kappa st) Z /\
        FINITE A /\ beal_cal_state k s q A st /\
        beal_sb_scene k s z /\
        beal_pc_world_sees W
          (beal_wp_test_read k v (beal_cal_state_kappa st) Z (beal_packet_env (beal_cal_state_ix s
                A) (beal_cal_state_p st))
             (beal_cal_state_mix_test k s q A st (beal_sb_scene_u z) (beal_sb_scene_t z) v)) x
        ==> beal_pc_world_sees W
              (beal_wp_test_read k v (beal_cal_state_kappa st) Z (beal_packet_env
                    (beal_cal_state_ix s A) (beal_cal_state_p st)) (beal_cal_state_archive k s q A
                    st)) x`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPEC_ALL BEAL_SB_EVAL_SEES_MIX) THEN
  MP_TAC(SPEC_ALL BEAL_SB_EVAL_SEES_ARCHIVE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MATCH_MP_TAC BEAL_SB_TAPPED_LEFT THEN
  MAP_EVERY EXISTS_TAC
   [`v:complex->bool`; `beal_cal_state_kappa st`;
    `beal_sb_eval_z k s q A st j n (x:beal_sm_value)`] THEN
  ASM_SIMP_TAC[] THEN CONJ_TAC THENL
   [REWRITE_TAC[beal_sb_eval_x; BEAL_CAL_STATE_X]; ALL_TAC] THEN
  MATCH_MP_TAC BEAL_SB_FLAGGED_BASAL THEN
  MAP_EVERY EXISTS_TAC
   [`emb:(complex->bool)->complex->real`; `v:complex->bool`;
    `beal_cal_state_kappa st`; `z:beal_sb_scene`] THEN
  ASM_SIMP_TAC[beal_sb_eval_x; beal_sb_eval_z] THEN REPEAT STRIP_TAC THEN
  ONCE_REWRITE_TAC[GSYM(el 3 (CONJUNCTS RING_OF_INTEGERS))] THEN
  ASM_SIMP_TAC[RING_ADD; BEAL_CAL_STATE_X; BEAL_CAL_STATE_Z]);;

(* beal_sb_flagged depends on the tuple through its coordinates only (lemma  *)
(* of the proofs)                                                            *)
let BEAL_SB_EVAL_FLAGGED_CONGR = prove
 (`!k v (Z:beal_sm_cx) s W z c d
    x y.
        (!z' w i. i IN beal_cal_coord (beal_spectral_input_m s)
                  ==> x z' w i = y z' w i)
        ==> (beal_sb_flagged k v Z s W z c d x <=>
             beal_sb_flagged k v Z s W z c d y)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[beal_sb_flagged] THEN
  MATCH_MP_TAC(MESON[]
   `(!i:idx. P i ==> (Q i <=> R i))
    ==> ((!i. P i ==> Q i) <=> (!i. P i ==> R i))`) THEN
  X_GEN_TAC `i:idx` THEN DISCH_TAC THEN AP_TERM_TAC THEN
  ASM_SMT_TAC[RMATRIX_APPLY_COMPONENT; RING_SUM_EQ]);;

let BEAL_SB_EVAL_FLAG_UNSWAP = prove
 (`!k emb v (Z:beal_sm_cx) s (q:num) A z st (m:num) H W x
       y.
        beal_spectral_field k /\ beal_spectral_input k emb s /\
        beal_sm_scaled_model k v (beal_cal_state_kappa st) Z /\
        FINITE A /\ beal_cal_state k s q A st /\
        beal_sb_scene k s z /\
        beal_sb_ready s q A z st m H /\
        beal_pc_val (\z. (beal_packet_assign (beal_cal_state_ix s A) (beal_cal_state_p st))) x /\
              beal_pc_val (\z. (beal_packet_assign (beal_cal_state_ix s A) (beal_cal_state_p st)))
              y /\
        beal_pc_world_assigns (beal_sm_series Z) W (\z. (beal_packet_env (beal_cal_state_ix s A)
              (beal_cal_state_p st))) x /\
        beal_pc_world_assigns (beal_sm_series Z) W (\z. (beal_packet_env (beal_cal_state_ix s A)
              (beal_cal_state_p st))) y /\
        beal_pc_world_sees W
          (beal_wp_test_read k v (beal_cal_state_kappa st) Z (beal_packet_env (beal_cal_state_ix s
                A) (beal_cal_state_p st))
             (beal_cal_state_mix_test k s q A st (beal_sb_scene_u z) (beal_sb_scene_t z) v))
          (\z w. beal_cal_state_splice s A (x z w) (y z w)) /\
        beal_pc_world_sees W
          (beal_wp_test_read k v (beal_cal_state_kappa st) Z (beal_packet_env (beal_cal_state_ix s
                A) (beal_cal_state_p st)) (beal_cal_state_archive k s q A st))
          (\z w. beal_cal_state_splice s A (y z w) (x z w)) /\
        beal_pc_world_at (beal_sm_series Z) W (beal_cone_up H) y
        ==> beal_pc_world_sees W
              (beal_wp_test_read k v (beal_cal_state_kappa st) Z (beal_packet_env
                    (beal_cal_state_ix s A) (beal_cal_state_p st))
                 (beal_cal_state_flag_test k s q A st (beal_sb_scene_u z) (beal_sb_scene_t z) v))
                       x`,
  REPEAT GEN_TAC THEN
  INTRO_TAC "field input sm fin state scene ready vx vy ax ay h1 h2 ha" THEN
  USE_THEN "sm" (ASSUME_TAC o MATCH_MP BEAL_SM_SERIES) THEN
  USE_THEN "state" (ASSUME_TAC o MATCH_MP BEAL_CAL_STATE_PACKET) THEN
  SUBGOAL_THEN `FINITE (beal_cal_state_ix s A)` ASSUME_TAC THENL
   [ASM_SIMP_TAC[BEAL_CAL_STATE_IX_FINITE]; ALL_TAC] THEN
  USE_THEN "h1" (ASSUME_TAC o MATCH_MP BEAL_SB_EVAL_SEES_WORLD) THEN
  (* BEAL_SB_EVAL_ARCHIVE_UNSWAP with BEAL_SB_EVAL_ARCHIVE_OF_MIX, then      *)
  (* BEAL_SB_EVAL_SEES_ARCHIVE                                               *)
  MP_TAC(SPEC_ALL BEAL_SB_EVAL_ARCHIVE_UNSWAP) THEN
  ASM_SIMP_TAC[BEAL_SB_EVAL_ARCHIVE_OF_MIX] THEN
  ASM_SIMP_TAC[BEAL_SB_EVAL_SEES_ARCHIVE] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "ho")
    (LABEL_TAC "hz" o CONJUNCT2)) THEN
  (* BEAL_SB_EVAL_SEES_MIX at the splice (h1 is an assumption: the instance  *)
  (* becomes its right side)                                                 *)
  USE_THEN "h1" (MP_TAC o PART_MATCH (lhand o rand) BEAL_SB_EVAL_SEES_MIX o
    concl) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (K ALL_TAC) (CONJUNCTS_THEN2 (LABEL_TAC "hn")
    (LABEL_TAC "hf" o CONJUNCT1))) THEN
  ASM_SIMP_TAC[BEAL_SB_EVAL_SEES_FLAG] THEN
  CONJ_TAC THENL
   [ASM_SIMP_TAC[BEAL_SB_EVAL_NEW_UNSWAP];
    ALL_TAC] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  (* BEAL_SB_FLAGGED_LEFT with BEAL_SB_FLAGGED_OF_AT *)
  MATCH_MP_TAC BEAL_SB_FLAGGED_LEFT THEN
  MAP_EVERY EXISTS_TAC
   [`emb:(complex->bool)->complex->real`; `beal_cal_state_kappa st`;
    `beal_sb_eval_z (k:complex ring) s q A st j n (y:beal_sm_value)`] THEN
  ASM_REWRITE_TAC[] THEN
  REPEAT CONJ_TAC THENL
   [REWRITE_TAC[beal_sb_eval_x; BEAL_CAL_STATE_X];
    REWRITE_TAC[beal_sb_eval_z; BEAL_CAL_STATE_Z];
    (* the splice has the X half of x and the Z half of y *)
    USE_THEN "hf" (MP_TAC o SPECL [`j:idx`; `n:num`]) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    MATCH_MP_TAC EQ_IMP THEN
    MATCH_MP_TAC BEAL_SB_EVAL_FLAGGED_CONGR THEN
    ASM_SIMP_TAC[beal_sb_eval_x; beal_sb_eval_z; BEAL_CAL_STATE_X_SPLICE;
                 BEAL_CAL_STATE_Z_SPLICE];
    ALL_TAC] THEN
  MATCH_MP_TAC BEAL_SB_FLAGGED_OF_AT THEN
  MAP_EVERY EXISTS_TAC
   [`emb:(complex->bool)->complex->real`; `beal_cal_state_kappa st`;
    `H:real`] THEN
  ASM_REWRITE_TAC[BEAL_ANGLE_CUT_I; beal_sb_eval_z; BEAL_CAL_STATE_Z; ETA_AX] THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC BEAL_PC_WORLD_ASSIGNS_TYPED THEN
    EXISTS_TAC
     `\z':I#(B)beal_lm_iota.
         beal_packet_env (beal_cal_state_ix s A) (beal_cal_state_p st)` THEN
    ASM_SIMP_TAC[BEAL_PACKET_TYPED; EVENTUALLY_TRUE];
    ASM_SIMP_TAC[BEAL_PC_WORLD_AT_MAP; BEAL_PC_WORLD_ASSIGNS_ZERO];
    MATCH_MP_TAC BEAL_PC_WORLD_AT_MAP THEN ASM_REWRITE_TAC[];
    ASM_SIMP_TAC[BEAL_SB_READY_CEIL]]);;

type_invention_error := false;;
