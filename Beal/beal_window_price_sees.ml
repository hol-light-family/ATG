(* ========================================================================= *)
(* What a world sees in the reading of a tap and of a window. The reading of *)
(* a tap is seen at an assignment x exactly when the tapped signal has the   *)
(* sector tap (beal_pc_world_has_tap_mod; BEAL_WP_TAP_SEES_READ), the        *)
(* reading of a window exactly when the signal realizes the lid profile of   *)
(* the window (beal_sm_realizes_profile; BEAL_WP_WIN_SEES_READ).             *)
(* BEAL_WP_WIN_GLOB_TYPED is the typing of the reduced signal of a window.   *)
(*                                                                           *)
(* Encoding.                                                                 *)
(* - Z is the scaled model, W a world of beal_sm_series Z, and the           *)
(*   assignment is x:beal_sm_iota->(B,beal_sm_iota)beal_pc_samples->idx with *)
(*   beal_pc_val (\z. beal_cone_env_carrier A) x. This typing is a           *)
(*   HYPOTHESIS of the two equivalences: the left sides (readings) are       *)
(*   normalized, the right sides are not (beal_pc_world_assigns is not       *)
(*   normalized, and the signal is integral only on the carrier). The world  *)
(*   is not a hypothesis: both sides imply it.                               *)
(* - The tapped value is \z om. beal_wp_tap_x t (x z om) (the sample         *)
(*   variable is om; w is the window).                                       *)
(* - The sector tap is beal_pc_world_has_tap_mod (beal_sm_series Z) k W      *)
(*   (beal_wp_tap_cut t) h (beal_wp_tap_m t) ..; the lid profile is          *)
(*   beal_band_lid D (&0) h s.                                               *)
(* - BEAL_WP_WIN_GLOB_TYPED has no scaled model hypothesis: it holds at      *)
(*   every index and for every tuple Z.                                      *)
(* Inputs: Beal/beal_window_price_read.ml (the readings),                    *)
(* Beal/beal_scaled_model_profile_closure.ml (the closure laws of            *)
(* beal_sm_realizes_profile, for the files that load this one; the proofs    *)
(* here do not use them), Beal/beal_sector_tap.ml (through it                *)
(* Beal/beal_sector_tap_exact.ml: BEAL_PC_WORLD_SEES_TAP_MOD).               *)
(* Arithmetic priority: real.                                                *)
(* ========================================================================= *)

type_invention_error := false;;
needs "Beal/pbeal_prelude.ml";;
needs "Beal/beal_prelude.ml";;
needs "Beal/beal_window_price_read.ml";;
needs "Beal/beal_scaled_model_profile_closure.ml";;
needs "Beal/beal_sector_tap.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

let BEAL_WP_TAP_SEES_READ = prove
 (`!(k:K ring) v kappa (Z:beal_sm) A W t h x.
        beal_sm_scaled_model k v kappa Z /\
        FINITE (beal_cone_env_carrier A) /\
        ~(beal_cone_env_carrier A = {}) /\
        beal_wp_tap k A t /\
        beal_pc_val (\z. beal_cone_env_carrier A) x
        ==> (beal_pc_world_sees W (beal_wp_tap_read k Z A t h) x <=>
             beal_pc_world_assigns (beal_sm_series Z) W (\z. A) x /\
             beal_pc_world_has_tap_mod (beal_sm_series Z) k W
               (beal_wp_tap_cut t) h (beal_wp_tap_m t)
               (\z om. beal_wp_tap_x t (x z om)))`,
  ASM_SMT_TAC[beal_wp_tap; beal_wp_tap_read; BEAL_PC_WORLD_SEES_TAP_MOD;
    BEAL_SM_SERIES_U; BEAL_SM_SERIES; BEAL_SM_NUMBER_FIELD;
    BEAL_SM_COUNTABLY_INCOMPLETE]);;

(* The reduced signal of a window is typed (at every index, and for every    *)
(* tuple Z)                                                                  *)
let BEAL_WP_WIN_GLOB_TYPED = prove
 (`!(k:K ring) (Z:beal_sm) A w.
        beal_wp_win k A w
        ==> eventually
              (\z. beal_cone_env_typed A (beal_cut_i (beal_wp_win_cut w))
                     (\y. beal_sm_glob Z z (beal_wp_win_x w y)))
              (beal_sm_uu Z)`,
  REWRITE_TAC[beal_wp_win] THEN REPEAT STRIP_TAC THEN
  MATCH_MP_TAC ALWAYS_EVENTUALLY THEN X_GEN_TAC `z:beal_sm_iota` THEN
  REWRITE_TAC[] THEN
  FIRST_ASSUM(MATCH_ACCEPT_TAC o MATCH_MP BEAL_CONE_ENV_TYPED_POST));;

let BEAL_WP_WIN_SEES_READ = prove
 (`!(k:K ring) v kappa (Z:beal_sm) A W w D h s x.
        beal_sm_scaled_model k v kappa Z /\
        FINITE (beal_cone_env_carrier A) /\
        ~(beal_cone_env_carrier A = {}) /\
        beal_wp_win k A w /\
        beal_pc_val (\z. beal_cone_env_carrier A) x
        ==> (beal_pc_world_sees W (beal_wp_win_read Z A w D h s) x <=>
             beal_pc_world_assigns (beal_sm_series Z) W (\z. A) x /\
             beal_sm_realizes_profile k Z W (beal_wp_win_cut w)
               (beal_band_lid D (&0) h s)
               (\z om. beal_wp_win_x w (x z om)))`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_SM_SERIES) THEN
  FIRST_ASSUM(ASSUME_TAC o SPEC `Z:beal_sm` o
    MATCH_MP BEAL_WP_WIN_GLOB_TYPED) THEN
  FIRST_X_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [beal_wp_win]) THEN
  SUBGOAL_THEN
   `!z y. y IN beal_cone_env_carrier A
          ==> beal_sm_glob (Z:beal_sm) z (beal_wp_win_x (w:beal_wp_win) y) IN
              ring_carrier (beal_sm_r Z z)`
  ASSUME_TAC THENL
   [REPEAT GEN_TAC THEN DISCH_TAC THEN
    FIRST_ASSUM(MP_TAC o SPEC `z:beal_sm_iota` o MATCH_MP BEAL_SM_GLOB) THEN
    ASM_SIMP_TAC[ring_homomorphism; SUBSET; FORALL_IN_IMAGE];
    ALL_TAC] THEN
  ASM_SIMP_TAC[beal_wp_win_read; BEAL_PC_WORLD_SEES_READ; beal_pc_envs;
    RING_ADDITIVE_GROUP; BEAL_SM_SERIES_U; BEAL_SM_VIEW_ID;
    beal_sm_realizes_profile] THEN
  MATCH_MP_TAC(TAUT
   `(e <=> e') /\ (a /\ e ==> b /\ c /\ d /\ f)
    ==> (a /\ e <=> a /\ b /\ c /\ d /\ f /\ e')`) THEN
  CONJ_TAC THENL [REFL_TAC; ALL_TAC] THEN STRIP_TAC THEN
  SUBGOAL_THEN `beal_pc_world (beal_sm_series (Z:beal_sm)) W` ASSUME_TAC THENL
   [ASM_SMT_TAC[BEAL_PC_PROBE_NORMAL; beal_pc_world_has; BEAL_SM_VIEW_ID];
    ALL_TAC] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[beal_pc_val]) THEN
  ASM_SIMP_TAC[] THEN CONJ_TAC THENL
   [MATCH_MP_TAC BEAL_PC_WORLD_ASSIGNS_TYPED THEN
    ASM_SMT_TAC[ALWAYS_EVENTUALLY];
    ASM_SIMP_TAC[BEAL_PC_WORLD_AT_MAP; BEAL_PC_WORLD_ASSIGNS_ZERO]]);;

type_invention_error := false;;
