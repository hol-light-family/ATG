(* ========================================================================= *)
(* The reserve: the reading that peeks at a coordinate tuple of the          *)
(* assignment through a probe on the middle sector; the allowance (the       *)
(* capacity of an exact tap of the tuple between two depths); the reserve    *)
(* reading of a family of flag overlaps (archive plus the overlap probes on  *)
(* Z); the upgrade of the archive with its reserve over the reserve          *)
(* reading, at the reserve cost minus the gain of the scene; and that the    *)
(* reserve reading is seen at the other half of a spliced pair.              *)
(*                                                                           *)
(*   beal_sb_eval_peek k s A st Z m Q f       the peek through Q at f        *)
(*   beal_sb_eval_allowance k s st m d H      the allowance                  *)
(*   beal_sb_eval_doors k v s q A st Z z m P  P is a family of doors         *)
(*   beal_sb_eval_reserve_reading k v s q A st Z m P                         *)
(*                                            the reserve reading            *)
(*   BEAL_SB_EVAL_PEEK, BEAL_SB_EVAL_RESERVE_READING                         *)
(*                                 the two are readings                      *)
(*   BEAL_SB_EVAL_SEES_PEEK        a world sees the peek at x: it assigns x  *)
(*                                 and has the probe at the reduction of f x *)
(*   BEAL_SB_EVAL_SEES_PEEK_TAP    through the exact tap at H: the tuple     *)
(*                                 f x is tapped at H modulo m               *)
(*   BEAL_SB_EVAL_CAP_ALLOWANCE    the capacity at d of the exact tap at H   *)
(*                                 is the allowance                          *)
(*   BEAL_SB_EVAL_PEEK_UPGRADE     the peek through the exact tap at H is    *)
(*                                 affordable over the peek through a probe  *)
(*                                 Q below it, at the allowance minus a      *)
(*                                 gain below the capacity of Q at d         *)
(*   BEAL_SB_EVAL_ARCHIVE_LE_RESERVE_READING                                 *)
(*                                 the archive is below the reserve reading  *)
(*   BEAL_SB_EVAL_UP_X, _UP_Z      the peeks through the exact tap at H at   *)
(*                                 the tuples X and Z of the state are       *)
(*                                 affordable over the reserve reading       *)
(*   BEAL_SB_EVAL_AFFORD_SUP       a sup of two readings is affordable at    *)
(*                                 the sum of the prices                     *)
(*   BEAL_SB_EVAL_UPGRADE          the upgrade                               *)
(*   BEAL_SB_EVAL_RESERVE_READING_UNSWAP                                     *)
(*                                 the reserve reading is seen at the other  *)
(*                                 half of a spliced pair                    *)
(*                                                                           *)
(* Encoding (that of Beal/beal_spectral_bound_evaluation.ml).                *)
(* - A probe on the middle sector with values in the reduced coordinate      *)
(*   tuples is Q with beal_pc_probe (series of Z) (beal_angle_mid (angle))   *)
(*   (\z'. beal_ix_pi_group (beal_cal_coord (beal_spectral_input_m s))       *)
(*   (\j'. ring_additive_group (beal_stap_mod_ring k m))) Q; no constant     *)
(*   names the type of these probes. The index set is written                *)
(*   beal_cal_coord (..) here; the packs of                                  *)
(*   Beal/beal_jet_bounds_jet_laws.ml write the same set as                  *)
(*   beal_sm_overlap_coords s (BEAL_SB_OVERLAP_COORDS), and the J sector of  *)
(*   the cut beal_angle_cut (angle) is the middle sector                     *)
(*   (BEAL_ANGLE_CUT_J).                                                     *)
(* - A tuple of integers that depends on the assignment is                   *)
(*   f:idx->idx->complex with the HYPOTHESIS that f y i is an integer for y  *)
(*   an assignment and i a coordinate; the tuples X and Z of the state are   *)
(*   beal_cal_state_x k s q A st j n, beal_cal_state_z k s q A st j n        *)
(*   (integers for all arguments: BEAL_CAL_STATE_X, BEAL_CAL_STATE_Z).       *)
(* - The modulus m has the hypothesis ~(m = 0); its logarithm is             *)
(*   lib_rlog (&m) (the form of beal_cal_state_res_cost).                    *)
(* - The doors, a family of flag overlaps indexed by the rows j IN A and     *)
(*   the repetitions n < q: the family P:idx->num->probe of their probes     *)
(*   with beal_sb_eval_doors (the flag overlaps of                           *)
(*   Beal/beal_jet_bounds_jet_laws.ml are their probes); the door of j, n    *)
(*   is P j n.                                                               *)
(* - The sup over the rows and the repetitions is the beal_pc_read_fsup      *)
(*   over A of the beal_pc_read_fsup over {n | n < q}. A constant            *)
(*   asymptotic quantity c is \z'. c; <= and = of asymptotic quantities are  *)
(*   beal_asym_le, beal_asym_eq (beal_sm_uu Z).                              *)
(* - BEAL_SB_EVAL_SEES_PEEK has the typing of x; BEAL_SB_EVAL_SEES_PEEK_TAP  *)
(*   has the world and the typing of x (beal_sb_tapped over an index set is  *)
(*   not normalized in x); BEAL_SB_EVAL_RESERVE_READING_UNSWAP has the       *)
(*   typing of x and y.                                                      *)
(* - BEAL_SB_EVAL_AFFORD_SUP is generic in the series (L:beal_series).       *)
(* Inputs: Beal/beal_spectral_bound_evaluation.ml                            *)
(* (BEAL_SB_EVAL_SEES_ARCHIVE, _SEES_MIX, _SEES_IDLE_RESERVE,                *)
(* _FEEDS_SCALED, _ARCHIVE_UNSWAP, _ARCHIVE_OF_MIX; through it               *)
(* Beal/beal_spectral_bound_local.ml: beal_sb_tapped, beal_sb_residue,       *)
(* BEAL_SB_TAPPED_IFF, BEAL_SB_FLAGGED_FLAG_OVERLAP),                        *)
(* Beal/beal_spectral_bound_cost_bounds.ml (beal_sb_afford),                 *)
(* Beal/beal_cone_geometry.ml (BEAL_CONE_SECTOR_DOT_UP).                     *)
(* Proofs. BEAL_SB_EVAL_PEEK: BEAL_PC_PROBE_READ with BEAL_PC_PROBE_FOCUS,   *)
(* BEAL_SB_RESIDUE. BEAL_SB_EVAL_SEES_PEEK: BEAL_PC_WORLD_SEES_READ with     *)
(* BEAL_PACKET_TYPED (every function of the assignment is typed on the whole *)
(* sector). BEAL_SB_EVAL_SEES_PEEK_TAP: BEAL_SB_TAPPED_IFF with              *)
(* BEAL_PC_WORLD_ASSIGNS_TYPED, _ASSIGNS_ZERO and BEAL_PC_WORLD_AT_MAP.      *)
(* BEAL_SB_EVAL_CAP_ALLOWANCE: BEAL_PC_PROBE_LEN_TAP twice, the cardinality  *)
(* of the product group (BEAL_SB_RESERVE_CARD: m to the degree),             *)
(* BEAL_CONE_SECTOR_DOT_UP, BEAL_ANGLE_MASS_MID. BEAL_SB_EVAL_PEEK_UPGRADE:  *)
(* BEAL_PC_PROBE_READ_UB, BEAL_PC_PROBE_DEFECT_FOCUS, _DEFECT_OF_GE,         *)
(* BEAL_SB_EVAL_CAP_ALLOWANCE, BEAL_ASYM_ASM_ARITH_TAC. BEAL_SB_EVAL_UP_X,   *)
(* _UP_Z: BEAL_SB_EVAL_PEEK_UPGRADE at Q = the tap at d, resp. the probe of  *)
(* the door (BEAL_SM_FLAG_OVERLAP_CEIL, _LE_CAP), BEAL_SB_AFFORD_OVER,       *)
(* BEAL_SB_EVAL_SEES_PEEK_TAP, BEAL_SB_EVAL_SEES_ARCHIVE,                    *)
(* BEAL_SB_TAPPED_DVD. BEAL_SB_EVAL_UPGRADE: BEAL_SB_AFFORD_ROWS (the sup    *)
(* over the rows and the repetitions: BEAL_SB_AFFORD_SUM, _ATTACH, _MONO),   *)
(* BEAL_SB_EVAL_AFFORD_SUP, BEAL_SB_RESERVE_IDLE_LE (from                    *)
(* BEAL_SB_EVAL_SEES_IDLE_RESERVE), BEAL_CAL_STATE_DENOM_MUL_RES_COST,       *)
(* _SUM_J_CONST; the arithmetic uses that the idle action has all heights 0, *)
(* so that the sum over the letters is constant (no sum over the two halves  *)
(* of the letters is needed). BEAL_SB_EVAL_RESERVE_READING_UNSWAP:           *)
(* BEAL_SB_EVAL_ARCHIVE_UNSWAP, _ARCHIVE_OF_MIX, _SEES_MIX,                  *)
(* BEAL_SB_FLAGGED_FLAG_OVERLAP, BEAL_SB_EVAL_FEEDS_SCALED at r = 1,         *)
(* BEAL_SB_READY_TOP.                                                        *)
(* Lemmas of the proofs: BEAL_SB_RESERVE_GROUPS, BEAL_SB_RESERVE_CARD (the   *)
(* groups of the reduced coordinate tuples are finite abelian, of            *)
(* cardinality (m EXP degree) EXP (number of coordinates)),                  *)
(* BEAL_SB_RESERVE_DOOR_PROBE (a door is a probe on the middle sector),      *)
(* BEAL_SB_RESERVE_TAP_PROBE, BEAL_SB_RESERVE_PEEK_TAP (the exact tap is a   *)
(* probe and the peek through it a reading), BEAL_SB_RESERVE_IDLE_LE (the    *)
(* reading of the idle reserve is below the sup of the peeks through the     *)
(* exact tap at H); the tactic BEAL_SB_RESERVE_CTX_TAC.                      *)
(* Arithmetic priority: real. Natural-number binders (q, n, m) annotated.    *)
(* ========================================================================= *)
(* Pruned for this repository: 33 of the 34 phrases of this file are kept.   *)

type_invention_error := false;;
needs "Beal/pbeal_prelude.ml";;
needs "Beal/beal_prelude.ml";;
needs "Beal/beal_spectral_bound_evaluation.ml";;
needs "Beal/beal_spectral_bound_cost_bounds.ml";;
needs "Beal/beal_cone_geometry.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* Probes on reduced coordinate tuples on the middle sector, and the reading *)
(* that peeks through one of them at a tuple of the assignment.              *)
(* ------------------------------------------------------------------------- *)

(* The peek through Q at f (Q a probe on the middle sector with values in    *)
(* the reduced coordinate tuples; f a tuple of integers depending on the     *)
(* assignment)                                                               *)
let beal_sb_eval_peek = new_definition
 `beal_sb_eval_peek (k:complex ring) (s:beal_input) (A:idx->bool)
                    (st:beal_cal_state)
                    (Z:beal_sm_cx)
                    (m:num)
                    (Q:beal_sm_world-> beal_sm_value->bool)
                    (f:idx->idx->complex) =
    beal_pc_probe_read (beal_sm_series Z) (beal_angle_all (beal_packet_angle (beal_cal_state_p
          st))) (\z':I#(B)beal_lm_iota. beal_ix_pi_group (beal_cal_coord (beal_spectral_input_m s))
          (\j'. ring_additive_group (beal_stap_mod_ring k m))) (\z'. (beal_packet_env
          (beal_cal_state_ix s A) (beal_cal_state_p st)))
      (beal_pc_probe_focus (beal_sm_series Z) (beal_angle_mid (beal_packet_angle (beal_cal_state_p
            st))) (\z':I#(B)beal_lm_iota. beal_ix_pi_group (beal_cal_coord (beal_spectral_input_m
            s)) (\j'. ring_additive_group (beal_stap_mod_ring k m))) Q (beal_angle_all
            (beal_packet_angle (beal_cal_state_p st))) (vec 0))
      (\z' x. beal_sb_residue k (beal_cal_coord (beal_spectral_input_m s)) m (f x))`;;

(* ------------------------------------------------------------------------- *)
(* Lemmas and a tactic of the proofs.                                        *)
(* ------------------------------------------------------------------------- *)

(* the family of the groups of the reduced coordinate tuples is a family of  *)
(* finite abelian groups                                                     *)
let BEAL_SB_RESERVE_GROUPS = prove
 (`!(k:K ring) J (m:num).
        number_field k /\ ~(m = 0) /\ FINITE J
        ==> beal_pc_groups
              (\z:Y. beal_ix_pi_group J
                       (\j. ring_additive_group (beal_stap_mod_ring k m)))`,
  ASM_SMT_TAC[beal_pc_groups; BEAL_IX_PI_GROUP; RING_ADDITIVE_GROUP; ABELIAN_RING_ADDITIVE_GROUP;
    TR_BASIC_FINITE_IXPI; BEAL_STAP_MOD_RING_FINITE]);;

(* the context of a snapshot in a scaled model: from the assumptions         *)
(* beal_sm_scaled_model k v (beal_cal_state_kappa st) Z, FINITE A and        *)
(* beal_cal_state k s q A st                                                 *)
let BEAL_SB_RESERVE_CTX_TAC : tactic =
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_SM_NUMBER_FIELD) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_SM_SERIES) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_SM_UU) THEN
  MP_TAC(SPECL [`s:beal_input`; `A:idx->bool`] BEAL_CAL_STATE_IX_FINITE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  MP_TAC(SPECL [`k:complex ring`; `s:beal_input`; `q:num`; `A:idx->bool`;
                `st:beal_cal_state`] BEAL_CAL_STATE_ENV_FINITE) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `beal_pc_envs (\z':I#(B)beal_lm_iota.
        beal_packet_env (beal_cal_state_ix s A) (beal_cal_state_p st))`
  ASSUME_TAC THENL [ASM_REWRITE_TAC[beal_pc_envs]; ALL_TAC];;

(* The peek is a reading *)
let BEAL_SB_EVAL_PEEK = prove
 (`!k v (Z:beal_sm_cx) s (q:num) A st (m:num) Q f.
        beal_sm_scaled_model k v (beal_cal_state_kappa st) Z /\
        FINITE A /\ beal_cal_state k s q A st /\ ~(m = 0) /\
        beal_pc_probe (beal_sm_series Z) (beal_angle_mid (beal_packet_angle (beal_cal_state_p st)))
              (\z':I#(B)beal_lm_iota. beal_ix_pi_group (beal_cal_coord (beal_spectral_input_m s))
              (\j'. ring_additive_group (beal_stap_mod_ring k m))) Q /\
        (!y i. y IN (beal_packet_assign (beal_cal_state_ix s A) (beal_cal_state_p st)) /\ i IN
              (beal_cal_coord (beal_spectral_input_m s))
               ==> f y i IN ring_carrier (ring_of_integers k))
        ==> beal_pc_read (beal_sm_series Z) (\z'. (beal_packet_env (beal_cal_state_ix s A)
              (beal_cal_state_p st))) (beal_sb_eval_peek k s A st Z m Q f)`,
  REPEAT STRIP_TAC THEN BEAL_SB_RESERVE_CTX_TAC THEN
  ASM_SMT_TAC[beal_sb_eval_peek; BEAL_PC_PROBE_READ; BEAL_PC_PROBE_FOCUS; BEAL_PACKET_ENV_CARRIER;
    BEAL_SB_RESIDUE; BEAL_CAL_COORD_FINITE]);;

let BEAL_SB_EVAL_SEES_PEEK = prove
 (`!k v (Z:beal_sm_cx) s (q:num) A st (m:num) Q f W x.
        beal_sm_scaled_model k v (beal_cal_state_kappa st) Z /\
        FINITE A /\ beal_cal_state k s q A st /\ ~(m = 0) /\
        beal_pc_probe (beal_sm_series Z) (beal_angle_mid (beal_packet_angle (beal_cal_state_p st)))
              (\z':I#(B)beal_lm_iota. beal_ix_pi_group (beal_cal_coord (beal_spectral_input_m s))
              (\j'. ring_additive_group (beal_stap_mod_ring k m))) Q /\
        (!y i. y IN (beal_packet_assign (beal_cal_state_ix s A) (beal_cal_state_p st)) /\ i IN
              (beal_cal_coord (beal_spectral_input_m s))
               ==> f y i IN ring_carrier (ring_of_integers k)) /\
        beal_pc_val (\z'. (beal_packet_assign (beal_cal_state_ix s A) (beal_cal_state_p st))) x
        ==> (beal_pc_world_sees W (beal_sb_eval_peek k s A st Z m Q f) x <=>
             beal_pc_world_assigns (beal_sm_series Z) W (\z'. (beal_packet_env (beal_cal_state_ix s
                   A) (beal_cal_state_p st))) x /\
             beal_pc_world_has W
               (beal_pc_probe_focus (beal_sm_series Z) (beal_angle_mid (beal_packet_angle
                     (beal_cal_state_p st))) (\z':I#(B)beal_lm_iota. beal_ix_pi_group
                     (beal_cal_coord (beal_spectral_input_m s)) (\j'. ring_additive_group
                     (beal_stap_mod_ring k m))) Q (beal_angle_all (beal_packet_angle
                     (beal_cal_state_p st))) (vec 0))
               (\z' w. beal_sb_residue k (beal_cal_coord (beal_spectral_input_m s)) m (f (x z'
                     w))))`,
  REPEAT STRIP_TAC THEN BEAL_SB_RESERVE_CTX_TAC THEN
  ASM_SIMP_TAC[beal_sb_eval_peek; BEAL_PC_WORLD_SEES_READ; BEAL_PACKET_ENV_CARRIER;
    BEAL_PACKET_TYPED; EVENTUALLY_TRUE; BEAL_PC_PROBE_FOCUS; BEAL_SB_RESIDUE;
    BEAL_CAL_COORD_FINITE]);;

let BEAL_SB_EVAL_SEES_PEEK_TAP = prove
 (`!k v (Z:beal_sm_cx) s (q:num) A st (m:num) H f W x.
        beal_sm_scaled_model k v (beal_cal_state_kappa st) Z /\
        FINITE A /\ beal_cal_state k s q A st /\ ~(m = 0) /\
        (!y i. y IN (beal_packet_assign (beal_cal_state_ix s A) (beal_cal_state_p st)) /\ i IN
              (beal_cal_coord (beal_spectral_input_m s))
               ==> f y i IN ring_carrier (ring_of_integers k)) /\
        beal_pc_world (beal_sm_series Z) W /\
        beal_pc_val (\z'. (beal_packet_assign (beal_cal_state_ix s A) (beal_cal_state_p st))) x /\
        beal_pc_world_assigns (beal_sm_series Z) W (\z'. (beal_packet_env (beal_cal_state_ix s A)
              (beal_cal_state_p st))) x
        ==> (beal_pc_world_sees W
               (beal_sb_eval_peek k s A st Z m
                  (beal_pc_probe_tap (beal_sm_series Z) (beal_angle_mid (beal_packet_angle
                        (beal_cal_state_p st))) (\z':I#(B)beal_lm_iota. beal_ix_pi_group
                        (beal_cal_coord (beal_spectral_input_m s)) (\j'. ring_additive_group
                        (beal_stap_mod_ring k m))) (beal_cone_up H)) f) x <=>
             beal_sb_tapped k Z (beal_cal_coord (beal_spectral_input_m s)) W (beal_angle_cut
                   (beal_packet_angle (beal_cal_state_p st))) H m (\z' w. f (x z' w)))`,
  REPEAT STRIP_TAC THEN BEAL_SB_RESERVE_CTX_TAC THEN
  ASM_SIMP_TAC[BEAL_SB_EVAL_SEES_PEEK; BEAL_PC_PROBE_TAP;
               BEAL_SB_RESERVE_GROUPS; BEAL_CAL_COORD_FINITE] THEN
  W(MP_TAC o PART_MATCH (lhand o rand)
     (ISPECL [`k:complex ring`; `v:complex->bool`; `beal_cal_state_kappa st`]
        BEAL_SB_TAPPED_IFF) o rand o snd) THEN
  ASM_REWRITE_TAC[BEAL_CAL_COORD_FINITE; BEAL_ANGLE_CUT_I; BEAL_ANGLE_CUT_J;
                  beal_pc_probe_mask] THEN
  ANTS_TAC THENL [ALL_TAC; DISCH_THEN SUBST1_TAC THEN REFL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [RULE_ASSUM_TAC(REWRITE_RULE[beal_pc_val]) THEN ASM_SIMP_TAC[];
    MATCH_MP_TAC BEAL_PC_WORLD_ASSIGNS_TYPED THEN
    EXISTS_TAC
     `\z':I#(B)beal_lm_iota.
         beal_packet_env (beal_cal_state_ix s A) (beal_cal_state_p st)` THEN
    ASM_SIMP_TAC[BEAL_PACKET_TYPED; EVENTUALLY_TRUE];
    ASM_SIMP_TAC[BEAL_PC_WORLD_AT_MAP; BEAL_PC_WORLD_ASSIGNS_ZERO]]);;

(* The allowance between the depths d and H *)
let beal_sb_eval_allowance = new_definition
 `beal_sb_eval_allowance (k:complex ring) (s:beal_input) (st:beal_cal_state)
                         (m:num) (d:real) (H:real) =
    sum (beal_cal_coord (beal_spectral_input_m s)) (\i. beal_angle_omega (beal_packet_angle
          (beal_cal_state_p st)) * ((H - d) * (&(extension_degree (subfield_generated k {},k) I) *
          lib_rlog (&m))))`;;

(* the cardinality of the group of the reduced coordinate tuples *)
let BEAL_SB_RESERVE_CARD = prove
 (`!(k:K ring) J (m:num).
        number_field k /\ ~(m = 0) /\ FINITE J
        ==> CARD (group_carrier
                   (beal_ix_pi_group J
                      (\j. ring_additive_group (beal_stap_mod_ring k m)))) =
            (m EXP (extension_degree (subfield_generated k {},k) I)) EXP
            (CARD J)`,
  ASM_SIMP_TAC[BEAL_IX_PI_GROUP; RING_ADDITIVE_GROUP; TR_BASIC_CARD_IXPI;
    BEAL_STAP_MOD_RING_FINITE; NPRODUCT_CONST; BEAL_STAP_MOD_RING_CARD; BEAL_RESIDUE_MOD_O_CARD]);;

(* Coordinate-tuple version of the reserve cost computation *)
let BEAL_SB_EVAL_CAP_ALLOWANCE = prove
 (`!k v (Z:beal_sm_cx) s (q:num) A st (m:num) d H.
        beal_sm_scaled_model k v (beal_cal_state_kappa st) Z /\
        FINITE A /\ beal_cal_state k s q A st /\ ~(m = 0)
        ==> beal_asym_eq (beal_sm_uu Z)
              (beal_pc_probe_cap (beal_sm_series Z) (beal_angle_mid (beal_packet_angle
                    (beal_cal_state_p st))) (\z':I#(B)beal_lm_iota. beal_ix_pi_group
                    (beal_cal_coord (beal_spectral_input_m s)) (\j'. ring_additive_group
                    (beal_stap_mod_ring k m)))
                 (beal_pc_probe_tap (beal_sm_series Z) (beal_angle_mid (beal_packet_angle
                       (beal_cal_state_p st))) (\z':I#(B)beal_lm_iota. beal_ix_pi_group
                       (beal_cal_coord (beal_spectral_input_m s)) (\j'. ring_additive_group
                       (beal_stap_mod_ring k m))) (beal_cone_up H))
                 (beal_cone_up d))
              (\z'. beal_sb_eval_allowance k s st m d H)`,
  REPEAT STRIP_TAC THEN BEAL_SB_RESERVE_CTX_TAC THEN
  MAP_EVERY (fun t -> MP_TAC(ISPECL [`beal_sm_series (Z:beal_sm_cx)`;
    `beal_angle_mid (beal_packet_angle (beal_cal_state_p st))`;
    `\z':I#(B)beal_lm_iota.
          beal_ix_pi_group (beal_cal_coord (beal_spectral_input_m s))
            (\j'. ring_additive_group (beal_stap_mod_ring (k:complex ring) m))`;
    t] BEAL_PC_PROBE_LEN_TAP)) [`beal_cone_up d`; `beal_cone_up H`] THEN
  ASM_SIMP_TAC[BEAL_SB_RESERVE_GROUPS; BEAL_SB_RESERVE_CARD;
               BEAL_CAL_COORD_FINITE; BEAL_SM_SERIES_U;
               BEAL_CONE_SECTOR_DOT_UP; BEAL_ANGLE_MASS_MID;
               GSYM REAL_OF_NUM_POW; LIB_RLOG_POW] THEN
  REPEAT DISCH_TAC THEN
  ASM_SIMP_TAC[beal_sb_eval_allowance; SUM_CONST; BEAL_CAL_COORD_FINITE; beal_pc_probe_cap] THEN
  BEAL_ASYM_ASM_ARITH_TAC[]);;

let BEAL_SB_EVAL_PEEK_UPGRADE = prove
 (`!k v (Z:beal_sm_cx) s (q:num) A st (m:num) H Q d gain
       f.
        beal_sm_scaled_model k v (beal_cal_state_kappa st) Z /\
        FINITE A /\ beal_cal_state k s q A st /\ ~(m = 0) /\
        beal_pc_probe (beal_sm_series Z) (beal_angle_mid (beal_packet_angle (beal_cal_state_p st)))
              (\z':I#(B)beal_lm_iota. beal_ix_pi_group (beal_cal_coord (beal_spectral_input_m s))
              (\j'. ring_additive_group (beal_stap_mod_ring k m))) Q /\
        (!y i. y IN (beal_packet_assign (beal_cal_state_ix s A) (beal_cal_state_p st)) /\ i IN
              (beal_cal_coord (beal_spectral_input_m s))
               ==> f y i IN ring_carrier (ring_of_integers k)) /\
        beal_pc_probe_le Q (beal_pc_probe_tap (beal_sm_series Z) (beal_angle_mid (beal_packet_angle
              (beal_cal_state_p st))) (\z':I#(B)beal_lm_iota. beal_ix_pi_group (beal_cal_coord
              (beal_spectral_input_m s)) (\j'. ring_additive_group (beal_stap_mod_ring k m)))
              (beal_cone_up H)) /\
        beal_asym_le (beal_sm_uu Z) (\z'. gain)
          (beal_pc_probe_cap (beal_sm_series Z) (beal_angle_mid (beal_packet_angle
                (beal_cal_state_p st))) (\z':I#(B)beal_lm_iota. beal_ix_pi_group (beal_cal_coord
                (beal_spectral_input_m s)) (\j'. ring_additive_group (beal_stap_mod_ring k m))) Q
                (beal_cone_up d))
        ==> beal_sb_afford (beal_sm_series Z) (\z'. (beal_packet_env (beal_cal_state_ix s A)
              (beal_cal_state_p st)))
              (beal_sb_eval_peek k s A st Z m
                 (beal_pc_probe_tap (beal_sm_series Z) (beal_angle_mid (beal_packet_angle
                       (beal_cal_state_p st))) (\z':I#(B)beal_lm_iota. beal_ix_pi_group
                       (beal_cal_coord (beal_spectral_input_m s)) (\j'. ring_additive_group
                       (beal_stap_mod_ring k m))) (beal_cone_up H)) f)
              (beal_sb_eval_peek k s A st Z m Q f)
              (beal_sb_eval_allowance k s st m d H - gain)`,
  REPEAT STRIP_TAC THEN BEAL_SB_RESERVE_CTX_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_PC_PROBE_GROUPS) THEN
  REWRITE_TAC[beal_sb_afford; beal_sb_eval_peek] THEN
  W(MP_TAC o PART_MATCH (rator o rand) BEAL_PC_PROBE_READ_UB o rator o snd) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[BEAL_PACKET_ENV_CARRIER; BEAL_PACKET_TYPED; EVENTUALLY_TRUE; BEAL_PC_PROBE_FOCUS;
      BEAL_PC_PROBE_TAP; BEAL_SB_RESIDUE; BEAL_CAL_COORD_FINITE];
    DISCH_THEN(MATCH_MP_TAC o MATCH_MP
      (REWRITE_RULE[IMP_CONJ] BEAL_PC_READ_UB_WEAKEN))] THEN
  W(MP_TAC o PART_MATCH (lhand o rand) BEAL_PC_PROBE_DEFECT_FOCUS o
    lhand o snd) THEN
  ASM_SIMP_TAC[BEAL_ANGLE_MID_LE; BEAL_PC_PROBE_TAP] THEN
  W(MP_TAC o PART_MATCH (lhand o rand) BEAL_PC_PROBE_DEFECT_OF_GE o
    rand o lhand o snd) THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(SPEC_ALL BEAL_SB_EVAL_CAP_ALLOWANCE) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[beal_pc_probe_cap]) THEN
  ASM_REWRITE_TAC[beal_pc_probe_cap; BEAL_SM_SERIES_U] THEN
  REPEAT DISCH_TAC THEN
  BEAL_ASYM_ASM_ARITH_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The doors (one flag overlap for every row and repetition) and the reserve *)
(* reading.                                                                  *)
(* ------------------------------------------------------------------------- *)

(* The doors: a family P j n of flag overlaps, for the row j and the         *)
(* repetition n (the overlaps are their probes)                              *)
let beal_sb_eval_doors = new_definition
 `beal_sb_eval_doors (k:complex ring) (v:complex->bool) (s:beal_input)
                     (q:num) (A:idx->bool) (st:beal_cal_state)
                     (Z:beal_sm_cx)
                     (z:beal_sb_scene) (m:num)
                     (P:idx->num->beal_sm_world-> beal_sm_value->bool) <=>
    !j (n:num).
        j IN A /\ n < q
        ==> beal_sm_flag_overlap k v Z (beal_cal_state_kappa st) s (beal_angle_cut
              (beal_packet_angle (beal_cal_state_p st))) (beal_cal_state_d st j)
              (beal_sb_scene_t z) (beal_sb_scene_u z) (beal_sb_scene_loss z v) m (P j n)`;;

(* The reserve reading: archive plus overlap probes on Z *)
let beal_sb_eval_reserve_reading = new_definition
 `beal_sb_eval_reserve_reading (k:complex ring) (v:complex->bool)
                               (s:beal_input) (q:num) (A:idx->bool)
                               (st:beal_cal_state)
                               (Z:beal_sm_cx)
                               (m:num)
                               (P:idx->num->beal_sm_world->
                                     beal_sm_value->bool) =
    beal_pc_read_sup
      (beal_wp_test_read k v (beal_cal_state_kappa st) Z (beal_packet_env (beal_cal_state_ix s A)
            (beal_cal_state_p st)) (beal_cal_state_archive k s q A st))
      (beal_pc_read_fsup (beal_sm_series Z) (\z'. (beal_packet_env (beal_cal_state_ix s A)
            (beal_cal_state_p st))) A
         (\j. beal_pc_read_fsup (beal_sm_series Z) (\z'. (beal_packet_env (beal_cal_state_ix s A)
               (beal_cal_state_p st))) {n:num | n < q}
                (\n. beal_sb_eval_peek k s A st Z m (P j n)
                       (beal_cal_state_z k s q A st j n))))`;;

(* a door is a probe on the middle sector with values in the reduced         *)
(* coordinate tuples (BEAL_SM_FLAG_OVERLAP_PROBE with BEAL_ANGLE_CUT_J)      *)
let BEAL_SB_RESERVE_DOOR_PROBE = prove
 (`!k v s (q:num) A st
    (Z:beal_sm_cx) z (m:num) P j
    (n:num).
        beal_sb_eval_doors k v s q A st Z z m P /\ j IN A /\ n < q
        ==> beal_pc_probe (beal_sm_series Z)
              (beal_angle_mid (beal_packet_angle (beal_cal_state_p st)))
              (\z':I#(B)beal_lm_iota.
                  beal_ix_pi_group (beal_cal_coord (beal_spectral_input_m s))
                    (\j'. ring_additive_group (beal_stap_mod_ring k m)))
              (P j n)`,
  REWRITE_TAC[beal_sb_eval_doors] THEN REPEAT STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`j:idx`; `n:num`]) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o MATCH_MP BEAL_SM_FLAG_OVERLAP_PROBE) THEN
  REWRITE_TAC[BEAL_ANGLE_CUT_J; BEAL_SB_OVERLAP_COORDS]);;

(* The reserve reading is a reading *)
let BEAL_SB_EVAL_RESERVE_READING = prove
 (`!k emb v (Z:beal_sm_cx) s (q:num) A z st (m:num) P.
        beal_spectral_field k /\ beal_spectral_input k emb s /\
        beal_sm_scaled_model k v (beal_cal_state_kappa st) Z /\
        FINITE A /\ beal_cal_state k s q A st /\ ~(m = 0) /\
        beal_sb_eval_doors k v s q A st Z z m P
        ==> beal_pc_read (beal_sm_series Z) (\z'. (beal_packet_env (beal_cal_state_ix s A)
              (beal_cal_state_p st)))
              (beal_sb_eval_reserve_reading k v s q A st Z m P)`,
  REPEAT STRIP_TAC THEN BEAL_SB_RESERVE_CTX_TAC THEN
  REWRITE_TAC[beal_sb_eval_reserve_reading] THEN
  MATCH_MP_TAC BEAL_PC_READ_SUP THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [ASM_SIMP_TAC[BEAL_WP_TEST_READ; BEAL_CAL_STATE_ARCHIVE];
    ALL_TAC] THEN
  MATCH_MP_TAC BEAL_PC_READ_FSUP THEN ASM_SIMP_TAC[BEAL_PC_READ_FSUP; FINITE_NUMSEG_LT;
    IN_ELIM_THM; BEAL_SB_EVAL_PEEK; BEAL_CAL_STATE_Z; BEAL_SB_RESERVE_DOOR_PROBE]);;

let BEAL_SB_EVAL_ARCHIVE_LE_RESERVE_READING = prove
 (`!k v (Z:beal_sm_cx) s (q:num) A st (m:num) P.
        beal_pc_read_le
          (beal_wp_test_read k v (beal_cal_state_kappa st) Z (beal_packet_env (beal_cal_state_ix s
                A) (beal_cal_state_p st)) (beal_cal_state_archive k s q A st))
          (beal_sb_eval_reserve_reading k v s q A st Z m P)`,
  REWRITE_TAC[beal_sb_eval_reserve_reading; BEAL_PC_READ_LE_SUP_LEFT]);;

(* the exact tap of the reduced coordinate tuples on the middle sector is a  *)
(* probe, and the peek through it a reading                                  *)
let BEAL_SB_RESERVE_TAP_PROBE = prove
 (`!k v kappa (Z:beal_sm_cx) s st
    (m:num) H.
        beal_sm_scaled_model k v kappa Z /\ ~(m = 0)
        ==> beal_pc_probe (beal_sm_series Z)
              (beal_angle_mid (beal_packet_angle (beal_cal_state_p st)))
              (\z':I#(B)beal_lm_iota.
                  beal_ix_pi_group (beal_cal_coord (beal_spectral_input_m s))
                    (\j'. ring_additive_group (beal_stap_mod_ring k m)))
              (beal_pc_probe_tap (beal_sm_series Z)
                 (beal_angle_mid (beal_packet_angle (beal_cal_state_p st)))
                 (\z':I#(B)beal_lm_iota.
                    beal_ix_pi_group (beal_cal_coord (beal_spectral_input_m s))
                      (\j'. ring_additive_group (beal_stap_mod_ring k m)))
                 (beal_cone_up H))`,
  ASM_SMT_TAC[BEAL_PC_PROBE_TAP; BEAL_SM_SERIES; BEAL_SB_RESERVE_GROUPS; BEAL_CAL_COORD_FINITE;
    BEAL_SM_NUMBER_FIELD]);;

let BEAL_SB_RESERVE_PEEK_TAP = prove
 (`!k v (Z:beal_sm_cx) s (q:num) A
    st (m:num) H f.
        beal_sm_scaled_model k v (beal_cal_state_kappa st) Z /\
        FINITE A /\ beal_cal_state k s q A st /\ ~(m = 0) /\
        (!y i. y IN beal_packet_assign (beal_cal_state_ix s A)
                                       (beal_cal_state_p st) /\
               i IN beal_cal_coord (beal_spectral_input_m s)
               ==> f y i IN ring_carrier (ring_of_integers k))
        ==> beal_pc_read (beal_sm_series Z)
              (\z'. beal_packet_env (beal_cal_state_ix s A)
                                    (beal_cal_state_p st))
              (beal_sb_eval_peek k s A st Z m
                 (beal_pc_probe_tap (beal_sm_series Z)
                    (beal_angle_mid (beal_packet_angle (beal_cal_state_p st)))
                    (\z':I#(B)beal_lm_iota.
                       beal_ix_pi_group
                         (beal_cal_coord (beal_spectral_input_m s))
                         (\j'. ring_additive_group (beal_stap_mod_ring k m)))
                    (beal_cone_up H)) f)`,
  ASM_SIMP_TAC[BEAL_SB_EVAL_PEEK; BEAL_SB_RESERVE_TAP_PROBE]);;


let BEAL_SB_EVAL_UP_X = prove
 (`!k emb v (Z:beal_sm_cx) s (q:num) A z st (m:num) H P j
       (n:num).
        beal_spectral_field k /\ beal_spectral_input k emb s /\
        beal_sm_scaled_model k v (beal_cal_state_kappa st) Z /\
        FINITE A /\ beal_cal_state k s q A st /\ ~(m = 0) /\
        beal_sb_scene k s z /\
        beal_sb_eval_doors k v s q A st Z z m P /\
        beal_sb_ready s q A z st m H /\
        j IN A /\ n < q
        ==> beal_sb_afford (beal_sm_series Z) (\z'. (beal_packet_env (beal_cal_state_ix s A)
              (beal_cal_state_p st)))
              (beal_sb_eval_peek k s A st Z m
                 (beal_pc_probe_tap (beal_sm_series Z) (beal_angle_mid (beal_packet_angle
                       (beal_cal_state_p st))) (\z':I#(B)beal_lm_iota. beal_ix_pi_group
                       (beal_cal_coord (beal_spectral_input_m s)) (\j'. ring_additive_group
                       (beal_stap_mod_ring k m))) (beal_cone_up H))
                 (beal_cal_state_x k s q A st j n))
              (beal_sb_eval_reserve_reading k v s q A st Z m P)
              (beal_sb_eval_allowance k s st m (beal_cal_state_d st j) H)`,
  REPEAT STRIP_TAC THEN BEAL_SB_RESERVE_CTX_TAC THEN
  SUBGOAL_THEN `beal_cal_state_d st j <= H` ASSUME_TAC THENL
   [ASM_SMT_TAC[BEAL_SB_READY_CEIL; BEAL_SB_SCENE_U_POS];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:complex ring`; `v:complex->bool`; `Z:beal_sm_cx`;
    `s:beal_input`; `q:num`; `A:idx->bool`; `st:beal_cal_state`; `m:num`;
    `H:real`;
    `beal_pc_probe_tap
       (beal_sm_series (Z:beal_sm_cx))
       (beal_angle_mid (beal_packet_angle (beal_cal_state_p st)))
       (\z':I#(B)beal_lm_iota.
          beal_ix_pi_group (beal_cal_coord (beal_spectral_input_m s))
            (\j'. ring_additive_group (beal_stap_mod_ring (k:complex ring) m)))
       (beal_cone_up (beal_cal_state_d st j))`;
    `beal_cal_state_d st j`; `&0`;
    `beal_cal_state_x k s q A st j n`]
   BEAL_SB_EVAL_PEEK_UPGRADE) THEN
  ASM_REWRITE_TAC[BEAL_CAL_STATE_X; REAL_SUB_RZERO] THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [ASM_SIMP_TAC[BEAL_SB_RESERVE_TAP_PROBE];
      ASM_SMT_TAC[BEAL_PC_PROBE_TAP_MONO; BEAL_CONE_TEMP_UP; BEAL_SB_RESERVE_GROUPS;
        BEAL_CAL_COORD_FINITE];
      REWRITE_TAC[beal_pc_probe_cap] THEN BEAL_ASYM_LINARITH_TAC[]];
    ALL_TAC] THEN
  DISCH_THEN(MATCH_MP_TAC o MATCH_MP
    (ONCE_REWRITE_RULE[IMP_CONJ] BEAL_SB_AFFORD_OVER)) THEN
  ASM_SIMP_TAC[BEAL_SB_RESERVE_PEEK_TAP; BEAL_CAL_STATE_X; BEAL_SB_EVAL_RESERVE_READING;
    beal_pc_read_le; beal_sb_eval_reserve_reading; beal_pc_read_sup] THEN
  REPEAT GEN_TAC THEN
  DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  ASSUME_TAC(SPEC_ALL BEAL_CAL_STATE_ARCHIVE) THEN
  ASM_SIMP_TAC(BEAL_CAL_STATE_X::map (REWRITE_RULE[beal_pc_world_sees])
   [BEAL_SB_EVAL_SEES_PEEK_TAP; BEAL_SB_EVAL_READ_NORMAL]) THEN
  MP_TAC(SPEC_ALL
   (REWRITE_RULE[beal_pc_world_sees] BEAL_SB_EVAL_SEES_ARCHIVE)) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SPECL [`j:idx`; `n:num`] o CONJUNCT1 o CONJUNCT2) THEN
  ASM_REWRITE_TAC[beal_sb_eval_x; ETA_AX] THEN ASM_SIMP_TAC[BEAL_SB_TAPPED_DVD]);;

let BEAL_SB_EVAL_UP_Z = prove
 (`!k emb v (Z:beal_sm_cx) s (q:num) A z st (m:num) H P j
       (n:num).
        beal_spectral_field k /\ beal_spectral_input k emb s /\
        beal_sm_scaled_model k v (beal_cal_state_kappa st) Z /\
        FINITE A /\ beal_cal_state k s q A st /\ ~(m = 0) /\
        beal_sb_scene k s z /\
        beal_sb_eval_doors k v s q A st Z z m P /\
        beal_sb_ready s q A z st m H /\
        j IN A /\ n < q
        ==> beal_sb_afford (beal_sm_series Z) (\z'. (beal_packet_env (beal_cal_state_ix s A)
              (beal_cal_state_p st)))
              (beal_sb_eval_peek k s A st Z m
                 (beal_pc_probe_tap (beal_sm_series Z) (beal_angle_mid (beal_packet_angle
                       (beal_cal_state_p st))) (\z':I#(B)beal_lm_iota. beal_ix_pi_group
                       (beal_cal_coord (beal_spectral_input_m s)) (\j'. ring_additive_group
                       (beal_stap_mod_ring k m))) (beal_cone_up H))
                 (beal_cal_state_z k s q A st j n))
              (beal_sb_eval_reserve_reading k v s q A st Z m P)
              (beal_sb_eval_allowance k s st m (beal_cal_state_d st j) H -
               beal_angle_omega (beal_packet_angle (beal_cal_state_p st)) * beal_sb_scene_gain k s
                     z v)`,
  REPEAT STRIP_TAC THEN BEAL_SB_RESERVE_CTX_TAC THEN
  FIRST_ASSUM(MP_TAC o SPECL [`j:idx`; `n:num`] o
    GEN_REWRITE_RULE I [beal_sb_eval_doors]) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o
    REWRITE_RULE[BEAL_ANGLE_CUT_J; BEAL_SB_OVERLAP_COORDS] o
    MATCH_MP BEAL_SM_FLAG_OVERLAP_CEIL) THEN
  FIRST_ASSUM(ASSUME_TAC o
    REWRITE_RULE[BEAL_ANGLE_CUT_J; BEAL_SB_OVERLAP_COORDS;
                 BEAL_ANGLE_MASS_MID; GSYM beal_sb_scene_gain] o
    MATCH_MP BEAL_SM_FLAG_OVERLAP_LE_CAP) THEN
  MP_TAC(ISPECL
   [`k:complex ring`; `v:complex->bool`; `Z:beal_sm_cx`;
    `s:beal_input`; `q:num`; `A:idx->bool`; `st:beal_cal_state`; `m:num`;
    `H:real`; `(P:idx->num->beal_sm_world-> beal_sm_value->bool) j n`; `beal_cal_state_d st j`;
    `beal_angle_omega (beal_packet_angle (beal_cal_state_p st)) *
     beal_sb_scene_gain k s z v`;
    `beal_cal_state_z k s q A st j n`]
   BEAL_SB_EVAL_PEEK_UPGRADE) THEN
  ASM_SIMP_TAC[BEAL_CAL_STATE_Z; BEAL_SB_RESERVE_DOOR_PROBE] THEN
  ANTS_TAC THENL
   [FIRST_ASSUM(MATCH_MP_TAC o MATCH_MP
      (REWRITE_RULE[IMP_CONJ] BEAL_PC_PROBE_LE_TRANS)) THEN
    ASM_SIMP_TAC[BEAL_PC_PROBE_TAP_MONO; BEAL_CONE_TEMP_UP; BEAL_SB_RESERVE_GROUPS;
      BEAL_CAL_COORD_FINITE; BEAL_SB_READY_CEIL];
    ALL_TAC] THEN
  DISCH_THEN(MATCH_MP_TAC o MATCH_MP
    (ONCE_REWRITE_RULE[IMP_CONJ] BEAL_SB_AFFORD_OVER)) THEN
  ASM_SIMP_TAC[BEAL_SB_RESERVE_PEEK_TAP; BEAL_SB_EVAL_PEEK; BEAL_SB_RESERVE_DOOR_PROBE;
    BEAL_CAL_STATE_Z; BEAL_SB_EVAL_RESERVE_READING; beal_pc_read_le; beal_sb_eval_reserve_reading;
    beal_pc_read_sup; beal_pc_read_fsup; IN_ELIM_THM]);;

let BEAL_SB_EVAL_AFFORD_SUP = prove
 (`!(L:beal_series) A R tt B c d.
        beal_pc_series L /\
        beal_pc_read L A R /\ beal_pc_read L A tt /\ beal_pc_read L A B /\
        beal_sb_afford L A R B c /\ beal_sb_afford L A tt B d
        ==> beal_sb_afford L A (beal_pc_read_sup R tt) B (c + d)`,
  REWRITE_TAC[beal_sb_afford] THEN REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`L:beal_series`; `A:I->beal_env`; `R:beal_probe`;
                 `B:beal_probe`; `tt:beal_probe`; `B:beal_probe`;
                 `\i:I. (c:real)`; `\i:I. (d:real)`] BEAL_PC_READ_UB_SUP) THEN
  ASM_REWRITE_TAC[BEAL_PC_READ_SUP_IDEM]);;

(* The reading of the idle reserve is below the sup of the peeks through     *)
(* the exact tap at H (used in BEAL_SB_EVAL_UPGRADE)                         *)
let BEAL_SB_RESERVE_IDLE_LE = prove
 (`!k emb v (Z:beal_sm_cx) s (q:num)
    A st (m:num) H.
        beal_spectral_field k /\ beal_spectral_input k emb s /\
        beal_sm_scaled_model k v (beal_cal_state_kappa st) Z /\
        FINITE A /\ beal_cal_state k s q A st /\ ~(m = 0)
        ==> beal_pc_read_le
              (beal_wp_test_read k v (beal_cal_state_kappa st) Z
                 (beal_packet_env (beal_cal_state_ix s A) (beal_cal_state_p st))
                 (beal_cal_state_reserve k s q A st (beal_cal_act_idle k) m H))
              (beal_pc_read_fsup (beal_sm_series Z)
                 (\z'. beal_packet_env (beal_cal_state_ix s A)
                                       (beal_cal_state_p st))
                 A
                 (\j. beal_pc_read_fsup (beal_sm_series Z)
                        (\z'. beal_packet_env (beal_cal_state_ix s A)
                                              (beal_cal_state_p st))
                        {n:num | n < q}
                        (\n. beal_pc_read_sup
                              (beal_sb_eval_peek k s A st Z m
                                 (beal_pc_probe_tap (beal_sm_series Z)
                                    (beal_angle_mid
                                       (beal_packet_angle (beal_cal_state_p st)))
                                    (\z':I#(B)beal_lm_iota.
                                       beal_ix_pi_group
                                         (beal_cal_coord
                                            (beal_spectral_input_m s))
                                         (\j'. ring_additive_group
                                                 (beal_stap_mod_ring k m)))
                                    (beal_cone_up H))
                                 (beal_cal_state_x k s q A st j n))
                              (beal_sb_eval_peek k s A st Z m
                                 (beal_pc_probe_tap (beal_sm_series Z)
                                    (beal_angle_mid
                                       (beal_packet_angle (beal_cal_state_p st)))
                                    (\z':I#(B)beal_lm_iota.
                                       beal_ix_pi_group
                                         (beal_cal_coord
                                            (beal_spectral_input_m s))
                                         (\j'. ring_additive_group
                                                 (beal_stap_mod_ring k m)))
                                    (beal_cone_up H))
                                 (beal_cal_state_z k s q A st j n)))))`,
  REPEAT STRIP_TAC THEN BEAL_SB_RESERVE_CTX_TAC THEN
  REWRITE_TAC[beal_pc_read_le; beal_pc_read_fsup; beal_pc_read_sup;
              beal_pc_read_bot; IN_ELIM_THM] THEN
  REPEAT GEN_TAC THEN
  ASM_SIMP_TAC[BEAL_PACKET_ENV_CARRIER] THEN
  DISCH_THEN(CONJUNCTS_THEN2 STRIP_ASSUME_TAC ASSUME_TAC) THEN
  ASM_SIMP_TAC[REWRITE_RULE[beal_pc_world_sees]
    BEAL_SB_EVAL_SEES_IDLE_RESERVE] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `j:idx`) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SPEC `n:num`) THEN
  ASM_SIMP_TAC[REWRITE_RULE[beal_pc_world_sees] BEAL_SB_EVAL_SEES_PEEK_TAP; BEAL_CAL_STATE_X;
    BEAL_CAL_STATE_Z; beal_sb_eval_x; beal_sb_eval_z; ETA_AX]);;


let BEAL_SB_EVAL_UPGRADE = prove
 (`!k emb v (Z:beal_sm_cx) s (q:num) A z st (m:num) H P.
        beal_spectral_field k /\ beal_spectral_input k emb s /\
        beal_sm_scaled_model k v (beal_cal_state_kappa st) Z /\
        FINITE A /\ ~(A = {}) /\ beal_cal_state k s q A st /\ ~(m = 0) /\
        beal_sb_scene k s z /\
        beal_sb_eval_doors k v s q A st Z z m P /\
        beal_sb_ready s q A z st m H
        ==> beal_sb_afford (beal_sm_series Z) (\z'. (beal_packet_env (beal_cal_state_ix s A)
              (beal_cal_state_p st)))
              (beal_wp_test_read k v (beal_cal_state_kappa st) Z (beal_packet_env
                    (beal_cal_state_ix s A) (beal_cal_state_p st))
                 (beal_cal_state_archive_plus k s q A st m H))
              (beal_sb_eval_reserve_reading k v s q A st Z m P)
              (beal_cal_state_denom q A st *
               (beal_cal_state_res_cost k s A st (beal_cal_act_idle k) m H -
                beal_sb_scene_gain k s z v))`,
  REPEAT STRIP_TAC THEN BEAL_SB_RESERVE_CTX_TAC THEN
  SUBGOAL_THEN
   `beal_cal_state_denom q A st *
    (beal_cal_state_res_cost k s A st (beal_cal_act_idle k) m H -
     beal_sb_scene_gain k s z v) =
    sum A (\j. sum {n:num | n < q}
       (\n. beal_sb_eval_allowance k s st m (beal_cal_state_d st j) H +
            (beal_sb_eval_allowance k s st m (beal_cal_state_d st j) H -
             beal_angle_omega (beal_packet_angle (beal_cal_state_p st)) *
             beal_sb_scene_gain k s z v)))`
  SUBST1_TAC THENL
   [REWRITE_TAC[REAL_SUB_LDISTRIB] THEN
      ASM_SIMP_TAC[GSYM BEAL_CAL_STATE_SUM_J_CONST; BEAL_CAL_STATE_DENOM_MUL_RES_COST] THEN
    ASM_SIMP_TAC[GSYM SUM_SUB; FINITE_NUMSEG_LT] THEN
    MATCH_MP_TAC SUM_EQ THEN X_GEN_TAC `j:idx` THEN DISCH_TAC THEN
      REWRITE_TAC[] THEN
      MATCH_MP_TAC SUM_EQ THEN X_GEN_TAC `n:num` THEN DISCH_TAC THEN
      SIMP_TAC[beal_sb_eval_allowance; BEAL_CAL_ACT_IDLE_CLAUSES; SUM_CONST; BEAL_CAL_COORD_FINITE;
        BEAL_CAL_LETTER_FINITE; GSYM REAL_OF_NUM_ADD; GSYM REAL_OF_NUM_MUL] THEN
      CONV_TAC REAL_RING;
    ALL_TAC] THEN
  (* the archive with the idle reserve is below the peeks with the reserve   *)
  (* reading: BEAL_SB_RESERVE_IDLE_LE, BEAL_SB_EVAL_ARCHIVE_LE_RESERVE_READING *)
  MP_TAC(SPEC_ALL BEAL_SB_RESERVE_IDLE_LE) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(fun th -> MATCH_MP_TAC(MATCH_MP
   (ONCE_REWRITE_RULE[IMP_CONJ] BEAL_SB_AFFORD_ROWS)
   (REWRITE_RULE[GSYM BEAL_WP_TEST_READ_ADD; GSYM beal_cal_state_archive_plus]
     (GEN_REWRITE_RULE RAND_CONV [BEAL_PC_READ_SUP_SYM]
       (MATCH_MP BEAL_PC_READ_SUP_MONO (CONJ
         (SPEC_ALL BEAL_SB_EVAL_ARCHIVE_LE_RESERVE_READING) th)))))) THEN
  ASM_SIMP_TAC[FINITE_NUMSEG_LT; IN_ELIM_THM; BEAL_SB_EVAL_RESERVE_READING; BEAL_WP_TEST_READ;
    BEAL_CAL_STATE_ARCHIVE_PLUS; BEAL_PC_READ_SUP; BEAL_SB_RESERVE_PEEK_TAP; BEAL_CAL_STATE_X;
    BEAL_CAL_STATE_Z; BEAL_SB_EVAL_AFFORD_SUP; BEAL_SB_EVAL_UP_X; BEAL_SB_EVAL_UP_Z]);;

let BEAL_SB_EVAL_RESERVE_READING_UNSWAP = prove
 (`!k emb v (Z:beal_sm_cx) s (q:num) A z st (m:num) H P W
       x y.
        beal_spectral_field k /\ beal_spectral_input k emb s /\
        beal_sm_scaled_model k v (beal_cal_state_kappa st) Z /\
        FINITE A /\ beal_cal_state k s q A st /\ ~(m = 0) /\
        beal_sb_scene k s z /\
        beal_sb_eval_doors k v s q A st Z z m P /\
        beal_sb_ready s q A z st m H /\
        beal_pc_val (\z'. (beal_packet_assign (beal_cal_state_ix s A) (beal_cal_state_p st))) x /\
              beal_pc_val (\z'. (beal_packet_assign (beal_cal_state_ix s A) (beal_cal_state_p st)))
              y /\
        beal_pc_world_assigns (beal_sm_series Z) W (\z'. (beal_packet_env (beal_cal_state_ix s A)
              (beal_cal_state_p st))) y /\
        beal_pc_world_sees W
          (beal_wp_test_read k v (beal_cal_state_kappa st) Z (beal_packet_env (beal_cal_state_ix s
                A) (beal_cal_state_p st))
             (beal_cal_state_mix_test k s q A st (beal_sb_scene_u z) (beal_sb_scene_t z) v))
          (\z' w. beal_cal_state_splice s A (x z' w) (y z' w)) /\
        beal_pc_world_sees W
          (beal_wp_test_read k v (beal_cal_state_kappa st) Z (beal_packet_env (beal_cal_state_ix s
                A) (beal_cal_state_p st)) (beal_cal_state_archive k s q A st))
          (\z' w. beal_cal_state_splice s A (y z' w) (x z' w))
        ==> beal_pc_world_sees W
              (beal_sb_eval_reserve_reading k v s q A st Z m P) y`,
  REPEAT STRIP_TAC THEN BEAL_SB_RESERVE_CTX_TAC THEN
  FIRST_ASSUM(MP_TAC o PART_MATCH (lhand o rand) BEAL_SB_EVAL_SEES_MIX o
    concl) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  REWRITE_TAC[beal_sb_eval_reserve_reading; BEAL_PC_WORLD_SEES_SUP] THEN
  MATCH_MP_TAC(TAUT `a /\ (a ==> b) ==> a /\ b`) THEN CONJ_TAC THENL
   [MATCH_MP_TAC BEAL_SB_EVAL_ARCHIVE_UNSWAP THEN
    ASM_SMT_TAC[BEAL_SB_EVAL_ARCHIVE_OF_MIX];
    DISCH_TAC] THEN
  ASSUME_TAC(SPEC_ALL BEAL_CAL_STATE_ARCHIVE) THEN
  REWRITE_TAC[beal_pc_world_sees; beal_pc_read_fsup; beal_pc_read_bot;
              IN_ELIM_THM] THEN
  ASM_SIMP_TAC[BEAL_PACKET_ENV_CARRIER; BEAL_SB_EVAL_READ_NORMAL] THEN
  X_GEN_TAC `j:idx` THEN DISCH_TAC THEN X_GEN_TAC `n:num` THEN DISCH_TAC THEN
  FIRST_ASSUM(MP_TAC o SPECL [`j:idx`; `n:num`] o
    GEN_REWRITE_RULE I [beal_sb_eval_doors]) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  ASM_SIMP_TAC[REWRITE_RULE[beal_pc_world_sees] BEAL_SB_EVAL_SEES_PEEK;
               BEAL_CAL_STATE_Z; BEAL_SB_RESERVE_DOOR_PROBE] THEN
  MP_TAC(ISPECL
   [`k:complex ring`; `emb:(complex->bool)->complex->real`; `v:complex->bool`;
    `beal_cal_state_kappa st`; `Z:beal_sm_cx`; `s:beal_input`; `W:beal_sm_world`;
    `z:beal_sb_scene`;
    `beal_angle_cut (beal_packet_angle (beal_cal_state_p st))`;
    `beal_cal_state_d st j`; `m:num`;
    `beal_sb_eval_x k s q A st j n
       (\(z':I#(B)beal_lm_iota) (w:beal_sm_samples).
          beal_cal_state_splice s A (x z' w) (y z' w))`;
    `beal_sb_eval_z k s q A st j n
       (\(z':I#(B)beal_lm_iota) (w:beal_sm_samples).
          beal_cal_state_splice s A (x z' w) (y z' w))`;
    `(P:idx->num->beal_sm_world-> beal_sm_value->bool) j n`] BEAL_SB_FLAGGED_FLAG_OVERLAP) THEN
  ASM_SIMP_TAC[BEAL_ANGLE_CUT_J; BEAL_ANGLE_CUT_I; BEAL_SB_OVERLAP_COORDS] THEN
  SUBGOAL_THEN
   `(\(z':I#(B)beal_lm_iota) (w:beal_sm_samples).
        beal_sb_residue k (beal_cal_coord (beal_spectral_input_m s)) m
          (beal_cal_state_z k s q A st j n (y z' w))) =
    (\z' w.
        beal_sb_residue k (beal_cal_coord (beal_spectral_input_m s)) m
          (beal_sb_eval_z k s q A st j n
             (\z' w. beal_cal_state_splice s A (x z' w) (y z' w)) z' w))`
  SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM; beal_sb_residue; beal_sb_eval_z] THEN
    ASM_SMT_TAC[TR_BASIC_IXFUN_EQ; BEAL_CAL_COORD_FINITE; BEAL_CAL_STATE_Z_SPLICE];
    ALL_TAC] THEN
  DISCH_THEN MATCH_MP_TAC THEN CONJ_TAC THENL
   [REWRITE_TAC[beal_sb_eval_x; BEAL_CAL_STATE_X]; ALL_TAC] THEN
  X_GEN_TAC `ta:complex->complex` THEN DISCH_TAC THEN
  REWRITE_TAC[beal_sb_eval_x; GSYM beal_cal_state_band] THEN
  MATCH_MP_TAC BEAL_SB_EVAL_FEEDS_SCALED THEN
  MAP_EVERY EXISTS_TAC
   [`emb:(complex->bool)->complex->real`; `v:complex->bool`; `&1`] THEN
  ASM_SMT_TAC[BEAL_WP_TEST_SCALE_ONE; BEAL_SB_READY_TOP]);;

type_invention_error := false;;
