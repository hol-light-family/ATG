(* ========================================================================= *)
(* The local laws of the readings of windows, taps and commands in a scaled  *)
(* model. Monotonicity in the band, the top and the slope; comparison with   *)
(* exact taps; the capacity bounds with the excess height as the price;      *)
(* interpolation in the top; pullback along a local map.                     *)
(*                                                                           *)
(* The theorems (the file has no definition):                                *)
(*   Windows: BEAL_WP_WIN_READ_MONO_BAND, _READ_MONO_TOP, _READ_MONO,        *)
(*     _READ_LE_EXACT, _READ_LE_TAP_TOP, _READ_LE_TAP, _READ_BOT,            *)
(*     _READ_BOT_OF_NONPOS, _READ_ZERO, _READ_UB_EXCESS, _READ_UB_TOP,       *)
(*     _READ_UB, _READ_UB_BOT, _INTERP_READ_TOP, _INTERP_READ, _READ_PULL    *)
(*   Taps: BEAL_WP_TAP_READ_MONO, _READ_BOT, _READ_ZERO, _READ_LE_TAP,       *)
(*     _READ_PULL, _INTERP_READ                                              *)
(*   Commands: BEAL_WP_CMD_READ_PULL, _INTERP_READ                           *)
(*   Tests: BEAL_WP_TEST_READ_PULL                                           *)
(*                                                                           *)
(* Encoding.                                                                 *)
(* - Z is the scaled model with beal_sm_scaled_model k v kappa Z; its window *)
(*   laws are the HYPOTHESIS beal_sm_window_laws k v kappa Z (as the head of *)
(*   Beal/beal_profile_rules.ml says) in exactly the statements that need    *)
(*   them: the fifteen from BEAL_WP_WIN_READ_MONO_BAND to                    *)
(*   BEAL_WP_WIN_INTERP_READ and BEAL_WP_CMD_INTERP_READ.                    *)
(*   BEAL_WP_TAP_READ_MONO to BEAL_WP_TEST_READ_PULL and                     *)
(*   BEAL_WP_TAP_INTERP_READ have no window law.                             *)
(* - Readings are readings of beal_sm_series Z on \z. A                      *)
(*   (Beal/beal_window_price_read.ml); R <= S is beal_pc_read_le R S, the    *)
(*   least reading is beal_pc_read_bot (beal_sm_series Z) (\z. A); the       *)
(*   capacity bound is                                                       *)
(*   beal_pc_read_ub (beal_sm_series Z) (\z. A) R S d with the bound d a     *)
(*   sequence (a constant c is \z. c); interpolation is                      *)
(*   beal_pc_read_interp (beal_sm_series Z) (\z. A) t R0 R1 Rm; the          *)
(*   pullback of R along f is                                                *)
(*   beal_pc_read_comap (beal_sm_series Z) (\z. A) (\z. E) R (\z. f) (R on   *)
(*   A, f from the carrier of E to the carrier of A); the tap of the signal  *)
(*   of w at beal_cone_up d is                                               *)
(*   beal_pc_read_tap (beal_sm_series Z) (\z. A) (beal_cone_up d)            *)
(*   (\z. beal_wp_win_x w); the sector tap at the cut of w with the top d    *)
(*   and the modulus 0 is                                                    *)
(*   beal_pc_read_tap_mod (beal_sm_series Z) k A (beal_wp_win_cut w) d 0     *)
(*   (beal_wp_win_x w).                                                      *)
(* - Bands: r IN D is r IN beal_band_set D, D <= E is beal_band_le D E, the  *)
(*   logarithmic length and the reciprocal width of D are beal_band_len D,   *)
(*   beal_band_width D; the mass of the sector beal_cut_j of the cut of w    *)
(*   is beal_cone_sector_mass (beal_cut_j (beal_wp_win_cut w)); t in [0,1]   *)
(*   is &0 <= t /\ t <= &1.                                                  *)
(* - Products of three reals are written a * b * c, that is a * (b * c).     *)
(* - The pullbacks of a tap, a window and a command along f are              *)
(*   beal_wp_tap_pull E f t and so on (Beal/beal_window_price_test.ml; they  *)
(*   restrict the signal to the carrier of E) with the hypothesis            *)
(*   beal_cone_env_local E A f; both carriers are finite and nonempty.       *)
(* - In BEAL_WP_TAP_INTERP_READ the tap is t and the real parameter is u.    *)
(* - The statements have the typing hypotheses (the scaled model, the finite *)
(*   nonempty carriers, the validity of the window, tap, command or test).   *)
(* Lemmas, at the head of the file: BEAL_WP_LOCAL_SETUP, _LID_RADIAL,        *)
(* _EXCESS_WINDOW, _EXCESS_INTEGRAL.                                         *)
(* Inputs: Beal/beal_window_price_sees.ml (BEAL_WP_WIN_SEES_READ,            *)
(* BEAL_WP_WIN_GLOB_TYPED; through it the readings of                        *)
(* Beal/beal_window_price_read.ml, the closure laws of                       *)
(* Beal/beal_scaled_model_profile_closure.ml for beal_sm_realizes_profile,   *)
(* the laws of win and view of Beal/beal_profile_laws.ml and the sector taps *)
(* of Beal/beal_sector_tap.ml).                                              *)
(* Proofs. The taps: the laws of Beal/beal_sector_tap_exact.ml and           *)
(* Beal/beal_sector_tap_interpolation.ml for beal_pc_read_tap_mod            *)
(* (BEAL_PC_READ_TAP_MOD_MONO, _TAP_MOD_NONPOS, _TAP_MOD_LE_TAP,             *)
(* BEAL_PC_READ_COMAP_TAP_MOD with BEAL_PC_READ_TAP_MOD_AGREE for the        *)
(* restriction, BEAL_PC_READ_INTERP_TAP_MOD with BEAL_PC_READ_INTERP_MONO),  *)
(* with BEAL_SM_SERIES, BEAL_SM_NUMBER_FIELD, BEAL_SM_COUNTABLY_INCOMPLETE.  *)
(* BEAL_WP_WIN_READ_MONO_BAND: BEAL_PC_PROBE_READ_MONO, BEAL_SM_VIEW_MONO,   *)
(* BEAL_WP_LOCAL_LID_RADIAL (from BEAL_BAND_WINDOW_LID).                     *)
(* BEAL_WP_WIN_READ_LE_EXACT: BEAL_PC_READ_LE_IFF,                           *)
(* BEAL_PC_WORLD_SEES_TAP_MOD, BEAL_WP_WIN_SEES_READ,                        *)
(* BEAL_SM_REALIZES_PROFILE_OF_EXACT. BEAL_WP_WIN_READ_UB_EXCESS:            *)
(* BEAL_PC_PROBE_READ_UB, BEAL_PC_READ_UB_WEAKEN, BEAL_SM_VIEW_DEFECT,       *)
(* BEAL_PROF_SHAPE_CARD_ID, and BEAL_WP_LOCAL_EXCESS_INTEGRAL                *)
(* (BEAL_BAND_INTEGRAL_LID, BEAL_MEAS_INTEGRAL_MONO_AE; the integrability    *)
(* of the excess is taken from its being a window,                           *)
(* BEAL_PROF_IS_BAND_WINDOW). BEAL_WP_WIN_INTERP_READ_TOP:                   *)
(* BEAL_SM_WINDOW_LAWS_INTERP_VIEW. BEAL_WP_WIN_READ_PULL:                   *)
(* BEAL_PC_READ_COMAP_READ with BEAL_PC_PROBE_READ_AGREE.                    *)
(* BEAL_WP_TEST_READ_PULL: BEAL_WP_TEST_INDUCT with BEAL_WP_TEST_READ_ZERO,  *)
(* _READ_RUN, _READ_ADD, BEAL_PC_READ_COMAP_BOT, BEAL_PC_READ_COMAP_SUP.     *)
(* The others are derived inside the file.                                   *)
(* Arithmetic priority: real.                                                *)
(* ========================================================================= *)
(* Pruned for this repository: 29 of the 35 theorems of this file are kept.  *)

type_invention_error := false;;
needs "Beal/pbeal_prelude.ml";;
needs "Beal/beal_prelude.ml";;
needs "Beal/beal_window_price_sees.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* Lemmas (names BEAL_WP_LOCAL_...): the typing facts behind every reading   *)
(* of a window, the lid profiles, and the integral of the excess of one lid  *)
(* over another (for BEAL_WP_WIN_READ_UB_EXCESS).                            *)
(* ------------------------------------------------------------------------- *)

let BEAL_WP_LOCAL_SETUP = prove
 (`!(k:K ring) v kappa (Z:beal_sm) A w.
        beal_sm_scaled_model k v kappa Z /\
        FINITE (beal_cone_env_carrier A) /\
        ~(beal_cone_env_carrier A = {}) /\
        beal_wp_win k A w
        ==> beal_pc_series (beal_sm_series Z) /\
            beal_pc_envs (\z:beal_sm_iota. A) /\
            (!z y. y IN beal_cone_env_carrier A
                   ==> beal_sm_glob Z z (beal_wp_win_x w y) IN
                       ring_carrier (beal_sm_r Z z)) /\
            eventually
              (\z. beal_cone_env_typed A (beal_cut_i (beal_wp_win_cut w))
                     (\y. beal_sm_glob Z z (beal_wp_win_x w y)))
              (beal_sm_uu Z) /\
            (!a f. beal_pc_probe (beal_sm_series Z)
                     (beal_cut_i (beal_wp_win_cut w))
                     (\z. ring_additive_group (beal_sm_r Z z))
                     (beal_sm_view Z (beal_wp_win_cut w) Beal_shape_id a f))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_SM_SERIES) THEN
  FIRST_ASSUM(ASSUME_TAC o SPEC `Z:beal_sm` o
    MATCH_MP BEAL_WP_WIN_GLOB_TYPED) THEN
  ASM_REWRITE_TAC[beal_pc_envs] THEN CONJ_TAC THENL
   [FIRST_X_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [beal_wp_win]) THEN
    REPEAT GEN_TAC THEN DISCH_TAC THEN
    FIRST_ASSUM(MP_TAC o SPEC `z:beal_sm_iota` o MATCH_MP BEAL_SM_GLOB) THEN
    ASM_SIMP_TAC[ring_homomorphism; SUBSET; FORALL_IN_IMAGE];
    REPEAT GEN_TAC THEN ASM_SIMP_TAC[BEAL_SM_VIEW_ID]]);;

let BEAL_WP_LOCAL_LID_RADIAL = prove
 (`!D h s. beal_prof_radial (&0) (beal_band_lid D (&0) h s)`,
  ASM_SMT_TAC[BEAL_PROF_WINDOW_TO_RADIAL; BEAL_BAND_WINDOW_LID]);;

let BEAL_WP_LOCAL_EXCESS_WINDOW = prove
 (`!D h s h' s'.
        beal_prof_window (&0)
          (\r. max (beal_band_lid D (&0) h s r -
                    beal_band_lid D (&0) h' s' r) (&0))`,
  REPEAT GEN_TAC THEN MATCH_MP_TAC BEAL_PROF_IS_BAND_WINDOW THEN
  MAP_EVERY EXISTS_TAC
   [`beal_band_set D`; `max (&0) (h + abs s / beal_band_lo D)`] THEN
  REWRITE_TAC[BEAL_BAND_IS_BAND] THEN REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC REAL_MEASURABLE_ON_MAX THEN
    REWRITE_TAC[REAL_MEASURABLE_ON_CONST] THEN
    ASM_SMT_TAC[REAL_MEASURABLE_ON_SUB; BEAL_PROF_RADIAL_MEASURABLE;
      BEAL_WP_LOCAL_LID_RADIAL];
    SIMP_TAC[beal_band_lid] THEN REAL_ARITH_TAC;
    REPEAT STRIP_TAC THEN REAL_ARITH_TAC;
    ASM_SMT_TAC[BEAL_BAND_LID_LE; beal_band_lid]]);;

let BEAL_WP_LOCAL_EXCESS_INTEGRAL = prove
 (`!D h s h' s' a b.
        (!r. r IN beal_band_set D ==> &0 <= a + b / r) /\
        (!r. r IN beal_band_set D
             ==> h + s / r <= (h' + s' / r) + (a + b / r))
        ==> beal_meas_integrable_on beal_prof_log_haar (:real)
              (\r. max (beal_band_lid D (&0) h s r -
                        beal_band_lid D (&0) h' s' r) (&0)) /\
            beal_meas_integral_on beal_prof_log_haar (:real)
              (\r. max (beal_band_lid D (&0) h s r -
                        beal_band_lid D (&0) h' s' r) (&0)) <=
            beal_band_len D * a + b * beal_band_width D`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPEC_ALL BEAL_WP_LOCAL_EXCESS_WINDOW) THEN
  DISCH_THEN(MP_TAC o MATCH_MP BEAL_PROF_WINDOW_LOG_INTEGRABLE) THEN
  REWRITE_TAC[REAL_SUB_RZERO] THEN DISCH_TAC THEN ASM_REWRITE_TAC[] THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP BEAL_BAND_INTEGRAL_LID) THEN
  ASM_REWRITE_TAC[REAL_SUB_RZERO] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  MATCH_MP_TAC BEAL_MEAS_INTEGRAL_MONO_AE THEN
  ASM_REWRITE_TAC[BEAL_PROF_LOG_HAAR_MEAS] THEN CONJ_TAC THENL
   [MP_TAC(ISPECL [`&0`; `beal_band_lid D (&0) a b`]
      BEAL_PROF_WINDOW_LOG_INTEGRABLE) THEN
    REWRITE_TAC[BEAL_BAND_WINDOW_LID; REAL_SUB_RZERO];
    ASM_SMT_TAC[BEAL_MEAS_AE_OF_FORALL; beal_band_lid]]);;

(* ------------------------------------------------------------------------- *)
(* Windows (with the window laws of the model): the reading of a window as   *)
(* a function of the band, the top and the slope.                            *)
(* ------------------------------------------------------------------------- *)

let BEAL_WP_WIN_READ_MONO_BAND = prove
 (`!(k:K ring) v kappa (Z:beal_sm) A w D E h s h' s'.
        beal_sm_scaled_model k v kappa Z /\
        beal_sm_window_laws k v kappa Z /\
        FINITE (beal_cone_env_carrier A) /\
        ~(beal_cone_env_carrier A = {}) /\
        beal_wp_win k A w /\
        beal_band_le D E /\
        (!r. r IN beal_band_set D ==> h + s / r <= h' + s' / r)
        ==> beal_pc_read_le (beal_wp_win_read Z A w D h s)
                            (beal_wp_win_read Z A w E h' s')`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPEC_ALL BEAL_WP_LOCAL_SETUP) THEN
  ASM_SMT_TAC[beal_wp_win_read; BEAL_PC_PROBE_READ_MONO; BEAL_SM_SERIES_U;
    RING_ADDITIVE_GROUP; BEAL_SM_VIEW_MONO; BEAL_WP_LOCAL_LID_RADIAL; beal_band_lid;
    beal_band_le]);;

let BEAL_WP_WIN_READ_MONO_TOP = prove
 (`!(k:K ring) v kappa (Z:beal_sm) A w D h s h' s'.
        beal_sm_scaled_model k v kappa Z /\
        beal_sm_window_laws k v kappa Z /\
        FINITE (beal_cone_env_carrier A) /\
        ~(beal_cone_env_carrier A = {}) /\
        beal_wp_win k A w /\
        (!r. r IN beal_band_set D ==> h + s / r <= h' + s' / r)
        ==> beal_pc_read_le (beal_wp_win_read Z A w D h s)
                            (beal_wp_win_read Z A w D h' s')`,
  ASM_SIMP_TAC[BEAL_WP_WIN_READ_MONO_BAND; beal_band_le; SUBSET_REFL]);;

let BEAL_WP_WIN_READ_MONO = prove
 (`!(k:K ring) v kappa (Z:beal_sm) A w D h s h' s'.
        beal_sm_scaled_model k v kappa Z /\
        beal_sm_window_laws k v kappa Z /\
        FINITE (beal_cone_env_carrier A) /\
        ~(beal_cone_env_carrier A = {}) /\
        beal_wp_win k A w /\
        h <= h' /\
        s <= s'
        ==> beal_pc_read_le (beal_wp_win_read Z A w D h s)
                            (beal_wp_win_read Z A w D h' s')`,
  ASM_SMT_TAC[BEAL_WP_WIN_READ_MONO_TOP; BEAL_BAND_MEM_POS; REAL_LE_ADD2;
    REAL_LE_DIV2_EQ]);;

let BEAL_WP_WIN_READ_LE_EXACT = prove
 (`!(k:K ring) v kappa (Z:beal_sm) A w D h s d.
        beal_sm_scaled_model k v kappa Z /\
        beal_sm_window_laws k v kappa Z /\
        FINITE (beal_cone_env_carrier A) /\
        ~(beal_cone_env_carrier A = {}) /\
        beal_wp_win k A w /\
        (!r. r IN beal_band_set D ==> h + s / r <= d)
        ==> beal_pc_read_le (beal_wp_win_read Z A w D h s)
              (beal_pc_read_tap_mod (beal_sm_series Z) k A (beal_wp_win_cut w) d 0
                                    (beal_wp_win_x w))`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_SM_NUMBER_FIELD) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_SM_COUNTABLY_INCOMPLETE) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [beal_wp_win]) THEN
  SUBGOAL_THEN
   `beal_pc_read (beal_sm_series (Z:beal_sm)) (\z. A)
      (beal_pc_read_tap_mod (beal_sm_series Z) (k:K ring) A
         (beal_wp_win_cut w) d 0 (beal_wp_win_x w))`
  (LABEL_TAC "rd") THENL
   [MATCH_MP_TAC BEAL_PC_READ_TAP_MOD THEN ASM_SIMP_TAC[BEAL_WP_LOCAL_SETUP];
      ALL_TAC] THEN
  REWRITE_TAC[BEAL_PC_READ_LE_IFF] THEN
  REPEAT GEN_TAC THEN
  USE_THEN "rd" (fun rd -> DISCH_THEN(fun th -> MP_TAC th THEN MP_TAC(MATCH_MP
    (REWRITE_RULE[GSYM beal_pc_world_sees] BEAL_PC_READ_NORMAL)
    (CONJ rd th)))) THEN
  REWRITE_TAC[] THEN STRIP_TAC THEN
  ASM_SIMP_TAC[BEAL_PC_WORLD_SEES_TAP_MOD; BEAL_SM_SERIES_U;
               BEAL_WP_WIN_SEES_READ; BEAL_WP_LOCAL_SETUP] THEN
  STRIP_TAC THEN MATCH_MP_TAC BEAL_SM_REALIZES_PROFILE_OF_EXACT THEN
  MAP_EVERY EXISTS_TAC [`v:K->bool`; `kappa:real`; `d:real`] THEN
  ASM_SMT_TAC[BEAL_WP_LOCAL_LID_RADIAL; beal_band_lid]);;

let BEAL_WP_WIN_READ_LE_TAP_TOP = prove
 (`!(k:K ring) v kappa (Z:beal_sm) A w D h s d.
        beal_sm_scaled_model k v kappa Z /\
        beal_sm_window_laws k v kappa Z /\
        FINITE (beal_cone_env_carrier A) /\
        ~(beal_cone_env_carrier A = {}) /\
        beal_wp_win k A w /\
        (!r. r IN beal_band_set D ==> h + s / r <= d)
        ==> beal_pc_read_le (beal_wp_win_read Z A w D h s)
              (beal_pc_read_tap (beal_sm_series Z) (\z. A) (beal_cone_up d)
                                (\z. beal_wp_win_x w))`,
  REPEAT STRIP_TAC THEN TRANS_TAC BEAL_PC_READ_LE_TRANS `beal_pc_read_tap_mod
    (beal_sm_series (Z:beal_sm)) (k:K ring) A (beal_wp_win_cut w) d 0 (beal_wp_win_x
    w)` THEN
  ASM_SMT_TAC[BEAL_WP_WIN_READ_LE_EXACT; beal_wp_win; BEAL_PC_READ_TAP_MOD_LE_TAP;
    BEAL_SM_SERIES; BEAL_SM_NUMBER_FIELD]);;

let BEAL_WP_WIN_READ_LE_TAP = prove
 (`!(k:K ring) v kappa (Z:beal_sm) A w D h s.
        beal_sm_scaled_model k v kappa Z /\
        beal_sm_window_laws k v kappa Z /\
        FINITE (beal_cone_env_carrier A) /\
        ~(beal_cone_env_carrier A = {}) /\
        beal_wp_win k A w /\
        s <= &0
        ==> beal_pc_read_le (beal_wp_win_read Z A w D h s)
              (beal_pc_read_tap (beal_sm_series Z) (\z. A) (beal_cone_up h)
                                (\z. beal_wp_win_x w))`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC BEAL_WP_WIN_READ_LE_TAP_TOP THEN
  MAP_EVERY EXISTS_TAC [`k:K ring`; `v:K->bool`; `kappa:real`] THEN
  ASM_REWRITE_TAC[] THEN X_GEN_TAC `r:real` THEN
  DISCH_THEN(ASSUME_TAC o MATCH_MP BEAL_BAND_MEM_POS) THEN
  MATCH_MP_TAC(REAL_ARITH `x <= &0 ==> h + x <= h`) THEN
  ASM_SIMP_TAC[REAL_LE_LDIV_EQ; REAL_MUL_LZERO]);;

let BEAL_WP_WIN_READ_BOT = prove
 (`!(k:K ring) v kappa (Z:beal_sm) A w D h s.
        beal_sm_scaled_model k v kappa Z /\
        beal_sm_window_laws k v kappa Z /\
        FINITE (beal_cone_env_carrier A) /\
        ~(beal_cone_env_carrier A = {}) /\
        beal_wp_win k A w /\
        (!r. r IN beal_band_set D ==> h + s / r <= &0)
        ==> beal_wp_win_read Z A w D h s =
            beal_pc_read_bot (beal_sm_series Z) (\z. A)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_SM_SERIES) THEN
  MATCH_MP_TAC BEAL_PC_READ_LE_ANTISYM THEN CONJ_TAC THENL
   [MP_TAC(INST [`&0`,`d:real`] (SPEC_ALL BEAL_WP_WIN_READ_LE_TAP_TOP)) THEN
    ASM_SMT_TAC[BEAL_CONE_UP_ZERO; BEAL_PC_READ_TAP_ZERO; beal_pc_envs];
    MATCH_MP_TAC BEAL_PC_READ_BOT_LE THEN ASM_SIMP_TAC[BEAL_WP_WIN_READ]]);;

let BEAL_WP_WIN_READ_BOT_OF_NONPOS = prove
 (`!(k:K ring) v kappa (Z:beal_sm) A w D h s.
        beal_sm_scaled_model k v kappa Z /\
        beal_sm_window_laws k v kappa Z /\
        FINITE (beal_cone_env_carrier A) /\
        ~(beal_cone_env_carrier A = {}) /\
        beal_wp_win k A w /\
        h <= &0 /\
        s <= &0
        ==> beal_wp_win_read Z A w D h s =
            beal_pc_read_bot (beal_sm_series Z) (\z. A)`,
  ASM_SMT_TAC[BEAL_WP_WIN_READ_BOT; BEAL_BAND_MEM_POS; REAL_LE_LDIV_EQ]);;

let BEAL_WP_WIN_READ_ZERO = prove
 (`!(k:K ring) v kappa (Z:beal_sm) A w D.
        beal_sm_scaled_model k v kappa Z /\
        beal_sm_window_laws k v kappa Z /\
        FINITE (beal_cone_env_carrier A) /\
        ~(beal_cone_env_carrier A = {}) /\
        beal_wp_win k A w
        ==> beal_wp_win_read Z A w D (&0) (&0) =
            beal_pc_read_bot (beal_sm_series Z) (\z. A)`,
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[BEAL_WP_WIN_READ_BOT_OF_NONPOS; REAL_LE_REFL]);;

(* Capacity bound. Excess height is bounded by a + b / r over this band. *)
let BEAL_WP_WIN_READ_UB_EXCESS = prove
 (`!(k:K ring) v kappa (Z:beal_sm) A w D h s h' s' a b.
        beal_sm_scaled_model k v kappa Z /\
        beal_sm_window_laws k v kappa Z /\
        FINITE (beal_cone_env_carrier A) /\
        ~(beal_cone_env_carrier A = {}) /\
        beal_wp_win k A w /\
        (!r. r IN beal_band_set D ==> &0 <= a + b / r) /\
        (!r. r IN beal_band_set D
             ==> h + s / r <= (h' + s' / r) + (a + b / r))
        ==> beal_pc_read_ub (beal_sm_series Z) (\z. A)
              (beal_wp_win_read Z A w D h s)
              (beal_wp_win_read Z A w D h' s')
              (\z. beal_cone_sector_mass (beal_cut_j (beal_wp_win_cut w)) *
                   (beal_band_len D * a + b * beal_band_width D))`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[beal_wp_win_read] THEN
  MATCH_MP_TAC BEAL_PC_READ_UB_WEAKEN THEN
  EXISTS_TAC
   `beal_pc_probe_defect (beal_sm_series (Z:beal_sm))
      (beal_cut_i (beal_wp_win_cut (w:beal_wp_win)))
      (\z. ring_additive_group (beal_sm_r Z z))
      (beal_sm_view Z (beal_wp_win_cut w) Beal_shape_id (&0)
                    (beal_band_lid D (&0) h s))
      (beal_sm_view Z (beal_wp_win_cut w) Beal_shape_id (&0)
                    (beal_band_lid D (&0) h' s'))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC BEAL_PC_PROBE_READ_UB THEN
    ASM_SIMP_TAC[BEAL_SM_SERIES_U; RING_ADDITIVE_GROUP; BEAL_WP_LOCAL_SETUP];
    ALL_TAC] THEN
  REWRITE_TAC[BEAL_SM_SERIES_U] THEN
  MP_TAC(SPEC_ALL BEAL_WP_LOCAL_EXCESS_INTEGRAL) THEN
  ASM_SIMP_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`k:K ring`; `v:K->bool`; `kappa:real`; `Z:beal_sm`;
    `beal_wp_win_cut (w:beal_wp_win)`; `Beal_shape_id`; `&0`;
    `beal_band_lid D (&0) h s`; `beal_band_lid D (&0) h' s'`]
   BEAL_SM_VIEW_DEFECT) THEN
  ASM_SIMP_TAC[BEAL_WP_LOCAL_LID_RADIAL; BEAL_SM_SHAPE_GROUPS_ID;
                  BEAL_PROF_SHAPE_CARD_ID; REAL_MUL_LID] THEN
  DISCH_TAC THEN
  SUBGOAL_THEN
   `beal_cone_sector_mass (beal_cut_j (beal_wp_win_cut (w:beal_wp_win))) *
    beal_meas_integral_on beal_prof_log_haar (:real)
      (\r. max (beal_band_lid D (&0) h s r -
                beal_band_lid D (&0) h' s' r) (&0)) <=
    beal_cone_sector_mass (beal_cut_j (beal_wp_win_cut w)) *
    (beal_band_len D * a + b * beal_band_width D)`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[REAL_LE_LMUL; BEAL_CONE_SECTOR_MASS_POS; REAL_LT_IMP_LE];
    ALL_TAC] THEN
  BEAL_ASYM_ASM_ARITH_TAC[]);;

let BEAL_WP_WIN_READ_UB_TOP = prove
 (`!(k:K ring) v kappa (Z:beal_sm) A w D h s h' s' a.
        beal_sm_scaled_model k v kappa Z /\
        beal_sm_window_laws k v kappa Z /\
        FINITE (beal_cone_env_carrier A) /\
        ~(beal_cone_env_carrier A = {}) /\
        beal_wp_win k A w /\
        &0 <= a /\
        (!r. r IN beal_band_set D ==> h + s / r <= (h' + s' / r) + a)
        ==> beal_pc_read_ub (beal_sm_series Z) (\z. A)
              (beal_wp_win_read Z A w D h s)
              (beal_wp_win_read Z A w D h' s')
              (\z. beal_cone_sector_mass (beal_cut_j (beal_wp_win_cut w)) *
                   beal_band_len D * a)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(INST [`&0`,`b:real`] (SPEC_ALL BEAL_WP_WIN_READ_UB_EXCESS)) THEN
  ASM_REWRITE_TAC[(prove(`!r. &0 / r = &0`, REWRITE_TAC[real_div; REAL_MUL_LZERO]));
                  REAL_ADD_RID; REAL_MUL_LZERO]);;

let BEAL_WP_WIN_READ_UB = prove
 (`!(k:K ring) v kappa (Z:beal_sm) A w D h s h'.
        beal_sm_scaled_model k v kappa Z /\
        beal_sm_window_laws k v kappa Z /\
        FINITE (beal_cone_env_carrier A) /\
        ~(beal_cone_env_carrier A = {}) /\
        beal_wp_win k A w /\
        h' <= h
        ==> beal_pc_read_ub (beal_sm_series Z) (\z. A)
              (beal_wp_win_read Z A w D h s)
              (beal_wp_win_read Z A w D h' s)
              (\z. beal_cone_sector_mass (beal_cut_j (beal_wp_win_cut w)) *
                   beal_band_len D * (h - h'))`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC BEAL_WP_WIN_READ_UB_TOP THEN
  ASM_SMT_TAC[]);;

let BEAL_WP_WIN_READ_UB_BOT = prove
 (`!(k:K ring) v kappa (Z:beal_sm) A w D h s.
        beal_sm_scaled_model k v kappa Z /\
        beal_sm_window_laws k v kappa Z /\
        FINITE (beal_cone_env_carrier A) /\
        ~(beal_cone_env_carrier A = {}) /\
        beal_wp_win k A w /\
        &0 <= h /\
        &0 <= s
        ==> beal_pc_read_ub (beal_sm_series Z) (\z. A)
              (beal_wp_win_read Z A w D h s)
              (beal_pc_read_bot (beal_sm_series Z) (\z. A))
              (\z. beal_cone_sector_mass (beal_cut_j (beal_wp_win_cut w)) *
                   (beal_band_len D * h + s * beal_band_width D))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(INST [`&0`,`h':real`; `&0`,`s':real`; `h:real`,`a:real`; `s:real`,`b:real`]
    (SPEC_ALL BEAL_WP_WIN_READ_UB_EXCESS)) THEN
  ASM_SMT_TAC[BEAL_WP_WIN_READ_ZERO; BEAL_BAND_MEM_POS; REAL_LE_DIV]);;

let BEAL_WP_WIN_INTERP_READ_TOP = prove
 (`!(k:K ring) v kappa (Z:beal_sm) A w D h s h' s' t H S.
        beal_sm_scaled_model k v kappa Z /\
        beal_sm_window_laws k v kappa Z /\
        FINITE (beal_cone_env_carrier A) /\
        ~(beal_cone_env_carrier A = {}) /\
        beal_wp_win k A w /\
        &0 <= t /\
        t <= &1 /\
        (!r. r IN beal_band_set D
             ==> H + S / r <= (&1 - t) * (h + s / r) + t * (h' + s' / r))
        ==> beal_pc_read_interp (beal_sm_series Z) (\z. A) t
              (beal_wp_win_read Z A w D h s)
              (beal_wp_win_read Z A w D h' s')
              (beal_wp_win_read Z A w D H S)`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[beal_wp_win_read] THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP BEAL_SM_WINDOW_LAWS_INTERP_VIEW) THEN
  DISCH_THEN(MP_TAC o SPECL
   [`beal_wp_win_cut (w:beal_wp_win)`; `Beal_shape_id`; `&0`; `&0`; `&0`;
    `beal_band_lid D (&0) h s`; `beal_band_lid D (&0) h' s'`;
    `beal_band_lid D (&0) H S`; `t:real`; `\z:beal_sm_iota. (A:beal_env)`;
    `\(z:beal_sm_iota) y. beal_sm_glob (Z:beal_sm) z
                             (beal_wp_win_x (w:beal_wp_win) y)`]) THEN
  REWRITE_TAC[BEAL_SM_SHAPE_GROUPS_ID] THEN DISCH_THEN MATCH_MP_TAC THEN
  ASM_SIMP_TAC[BEAL_WP_LOCAL_LID_RADIAL; BEAL_WP_LOCAL_SETUP] THEN
  X_GEN_TAC `r:real` THEN DISCH_TAC THEN REWRITE_TAC[beal_band_lid] THEN
  COND_CASES_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o SPEC `r:real`) THEN
    ASM_SIMP_TAC[] THEN
    MP_TAC(ISPECL [`&1 - t`; `h + s / r`; `max (&0) (h + s / r)`]
      REAL_LE_LMUL) THEN
    MP_TAC(ISPECL [`t:real`; `h' + s' / r`; `max (&0) (h' + s' / r)`]
      REAL_LE_LMUL) THEN
    ASM_SMT_TAC[REAL_LE_MUL];
    REAL_ARITH_TAC]);;

let BEAL_WP_WIN_INTERP_READ = prove
 (`!(k:K ring) v kappa (Z:beal_sm) A w D h s h' t H.
        beal_sm_scaled_model k v kappa Z /\
        beal_sm_window_laws k v kappa Z /\
        FINITE (beal_cone_env_carrier A) /\
        ~(beal_cone_env_carrier A = {}) /\
        beal_wp_win k A w /\
        &0 <= t /\
        t <= &1 /\
        H <= (&1 - t) * h + t * h'
        ==> beal_pc_read_interp (beal_sm_series Z) (\z. A) t
              (beal_wp_win_read Z A w D h s)
              (beal_wp_win_read Z A w D h' s)
              (beal_wp_win_read Z A w D H s)`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC BEAL_WP_WIN_INTERP_READ_TOP THEN
  MAP_EVERY EXISTS_TAC [`k:K ring`; `v:K->bool`; `kappa:real`] THEN
  ASM_SMT_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Pulling back and interpolating the readings of taps, windows, commands    *)
(* and tests.                                                                *)
(* ------------------------------------------------------------------------- *)

let BEAL_WP_TAP_READ_MONO = prove
 (`!(k:K ring) v kappa (Z:beal_sm) A t h h'.
        beal_sm_scaled_model k v kappa Z /\
        FINITE (beal_cone_env_carrier A) /\
        ~(beal_cone_env_carrier A = {}) /\
        beal_wp_tap k A t /\
        h <= h'
        ==> beal_pc_read_le (beal_wp_tap_read k Z A t h)
                            (beal_wp_tap_read k Z A t h')`,
  ASM_SMT_TAC[beal_wp_tap; beal_wp_tap_read; BEAL_PC_READ_TAP_MOD_MONO;
    BEAL_SM_SERIES_U; BEAL_SM_SERIES; BEAL_SM_NUMBER_FIELD;
    BEAL_SM_COUNTABLY_INCOMPLETE]);;

let BEAL_WP_TAP_READ_BOT = prove
 (`!(k:K ring) v kappa (Z:beal_sm) A t h.
        beal_sm_scaled_model k v kappa Z /\
        FINITE (beal_cone_env_carrier A) /\
        ~(beal_cone_env_carrier A = {}) /\
        beal_wp_tap k A t /\
        h <= &0
        ==> beal_wp_tap_read k Z A t h =
            beal_pc_read_bot (beal_sm_series Z) (\z. A)`,
  ASM_SMT_TAC[beal_wp_tap; beal_wp_tap_read; BEAL_PC_READ_TAP_MOD_NONPOS;
    BEAL_SM_SERIES; BEAL_SM_NUMBER_FIELD]);;

let BEAL_WP_TAP_READ_ZERO = prove
 (`!(k:K ring) v kappa (Z:beal_sm) A t.
        beal_sm_scaled_model k v kappa Z /\
        FINITE (beal_cone_env_carrier A) /\
        ~(beal_cone_env_carrier A = {}) /\
        beal_wp_tap k A t
        ==> beal_wp_tap_read k Z A t (&0) =
            beal_pc_read_bot (beal_sm_series Z) (\z. A)`,
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[BEAL_WP_TAP_READ_BOT; REAL_LE_REFL]);;

let BEAL_WP_TAP_READ_LE_TAP = prove
 (`!(k:K ring) v kappa (Z:beal_sm) A t h.
        beal_sm_scaled_model k v kappa Z /\
        FINITE (beal_cone_env_carrier A) /\
        ~(beal_cone_env_carrier A = {}) /\
        beal_wp_tap k A t
        ==> beal_pc_read_le (beal_wp_tap_read k Z A t h)
              (beal_pc_read_tap (beal_sm_series Z) (\z. A) (beal_cone_up h)
                                (\z. beal_wp_tap_x t))`,
  ASM_SMT_TAC[beal_wp_tap; beal_wp_tap_read; BEAL_PC_READ_TAP_MOD_LE_TAP;
    BEAL_SM_SERIES; BEAL_SM_NUMBER_FIELD]);;

let BEAL_WP_TAP_READ_PULL = prove
 (`!(k:K ring) v kappa (Z:beal_sm) A E f t h.
        beal_sm_scaled_model k v kappa Z /\
        FINITE (beal_cone_env_carrier A) /\
        ~(beal_cone_env_carrier A = {}) /\
        FINITE (beal_cone_env_carrier E) /\
        ~(beal_cone_env_carrier E = {}) /\
        beal_cone_env_local E A f /\
        beal_wp_tap k A t
        ==> beal_wp_tap_read k Z E (beal_wp_tap_pull E f t) h =
            beal_pc_read_comap (beal_sm_series Z) (\z. A) (\z. E)
              (beal_wp_tap_read k Z A t h) (\z. f)`,
  REWRITE_TAC[beal_wp_tap; beal_wp_tap_read; BEAL_WP_TAP_PULL_CLAUSES] THEN
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`beal_sm_series (Z:beal_sm)`; `k:K ring`; `A:beal_env`; `E:beal_env`;
    `beal_wp_tap_cut (t:beal_wp_tap)`; `h:real`;
    `beal_wp_tap_m (t:beal_wp_tap)`; `beal_wp_tap_x (t:beal_wp_tap)`;
    `f:idx->idx`] BEAL_PC_READ_COMAP_TAP_MOD) THEN
  ASM_SMT_TAC[BEAL_SM_SERIES_U; BEAL_SM_SERIES; BEAL_SM_NUMBER_FIELD;
    BEAL_SM_COUNTABLY_INCOMPLETE; BEAL_WP_ENV_LOCAL_IN; BEAL_PC_READ_TAP_MOD_AGREE;
    RESTRICTION]);;

let BEAL_WP_WIN_READ_PULL = prove
 (`!(k:K ring) v kappa (Z:beal_sm) A E f w D h s.
        beal_sm_scaled_model k v kappa Z /\
        FINITE (beal_cone_env_carrier A) /\
        ~(beal_cone_env_carrier A = {}) /\
        FINITE (beal_cone_env_carrier E) /\
        ~(beal_cone_env_carrier E = {}) /\
        beal_cone_env_local E A f /\
        beal_wp_win k A w
        ==> beal_wp_win_read Z E (beal_wp_win_pull E f w) D h s =
            beal_pc_read_comap (beal_sm_series Z) (\z. A) (\z. E)
              (beal_wp_win_read Z A w D h s) (\z. f)`,
  REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[beal_wp_win_read; BEAL_WP_WIN_PULL_CLAUSES; BEAL_PC_READ_COMAP_READ;
    beal_pc_envs; BEAL_SM_SERIES_U; RING_ADDITIVE_GROUP; EVENTUALLY_TRUE;
    BEAL_WP_ENV_LOCAL_IN; BEAL_WP_LOCAL_SETUP] THEN
  ASM_SMT_TAC[BEAL_PC_PROBE_READ_AGREE; RESTRICTION]);;

let BEAL_WP_CMD_READ_PULL = prove
 (`!(k:K ring) v kappa (Z:beal_sm) A E f c h.
        beal_sm_scaled_model k v kappa Z /\
        FINITE (beal_cone_env_carrier A) /\
        ~(beal_cone_env_carrier A = {}) /\
        FINITE (beal_cone_env_carrier E) /\
        ~(beal_cone_env_carrier E = {}) /\
        beal_cone_env_local E A f /\
        beal_wp_cmd k A c
        ==> beal_wp_cmd_read k v kappa Z E (beal_wp_cmd_pull E f c) h =
            beal_pc_read_comap (beal_sm_series Z) (\z. A) (\z. E)
              (beal_wp_cmd_read k v kappa Z A c h) (\z. f)`,
  REPLICATE_TAC 7 GEN_TAC THEN MATCH_MP_TAC BEAL_WP_CMD_INDUCT THEN
  ASM_SIMP_TAC[beal_wp_cmd; beal_wp_cmd_pull; beal_wp_cmd_read; beal_wp_win_slope;
    BEAL_WP_WIN_PULL_CLAUSES; BEAL_WP_TAP_READ_PULL; BEAL_WP_WIN_READ_PULL]);;

let BEAL_WP_TEST_READ_PULL = prove
 (`!(k:K ring) v kappa (Z:beal_sm) A E f t.
        beal_sm_scaled_model k v kappa Z /\
        FINITE (beal_cone_env_carrier A) /\
        ~(beal_cone_env_carrier A = {}) /\
        FINITE (beal_cone_env_carrier E) /\
        ~(beal_cone_env_carrier E = {}) /\
        beal_cone_env_local E A f /\
        beal_wp_test k A t
        ==> beal_wp_test_read k v kappa Z E (beal_wp_test_pull E f t) =
            beal_pc_read_comap (beal_sm_series Z) (\z. A) (\z. E)
              (beal_wp_test_read k v kappa Z A t) (\z. f)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_SM_SERIES) THEN
  UNDISCH_TAC `beal_wp_test (k:K ring) A t` THEN
  SPEC_TAC(`t:beal_wp_test`,`t:beal_wp_test`) THEN
  MATCH_MP_TAC BEAL_WP_TEST_INDUCT THEN
  REPEAT CONJ_TAC THENL
   [ASM_SIMP_TAC[BEAL_WP_TEST_PULL_ZERO; BEAL_WP_TEST_READ_ZERO;
      BEAL_PC_READ_COMAP_BOT; EVENTUALLY_TRUE; beal_pc_envs; BEAL_WP_ENV_LOCAL_IN];
    ASM_SMT_TAC[BEAL_WP_TEST_PULL_RUN; BEAL_WP_CMD_PULL; BEAL_WP_TEST_READ_RUN;
      BEAL_WP_CMD_READ_PULL];
    ASM_SIMP_TAC[BEAL_WP_TEST_PULL_ADD; BEAL_WP_TEST_MULTISET; BEAL_WP_TEST_READ_ADD;
      beal_pc_envs; BEAL_WP_ENV_LOCAL_IN; BEAL_PC_READ_COMAP_SUP; EVENTUALLY_TRUE;
      BEAL_WP_TEST_READ]]);;

(* Interpolating the readings of a tap (the tap is t, the interpolation      *)
(* parameter is u; no condition on u)                                        *)
let BEAL_WP_TAP_INTERP_READ = prove
 (`!(k:K ring) v kappa (Z:beal_sm) A t u h h' H.
        beal_sm_scaled_model k v kappa Z /\
        FINITE (beal_cone_env_carrier A) /\
        ~(beal_cone_env_carrier A = {}) /\
        beal_wp_tap k A t /\
        H <= (&1 - u) * h + u * h'
        ==> beal_pc_read_interp (beal_sm_series Z) (\z. A) u
              (beal_wp_tap_read k Z A t h)
              (beal_wp_tap_read k Z A t h')
              (beal_wp_tap_read k Z A t H)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_SM_SERIES) THEN
  MATCH_MP_TAC BEAL_PC_READ_INTERP_MONO THEN
  MAP_EVERY EXISTS_TAC
   [`beal_wp_tap_read (k:K ring) (Z:beal_sm) A t h`;
    `beal_wp_tap_read (k:K ring) (Z:beal_sm) A t h'`;
    `beal_wp_tap_read (k:K ring) (Z:beal_sm) A t ((&1 - u) * h + u * h')`] THEN
  ASM_SMT_TAC[BEAL_WP_TAP_READ; beal_wp_tap; beal_wp_tap_read;
    BEAL_PC_READ_INTERP_TAP_MOD; BEAL_SM_NUMBER_FIELD; BEAL_WP_TAP_READ_MONO]);;

(* ------------------------------------------------------------------------- *)
(* Commands, with the window laws of the model.                              *)
(* ------------------------------------------------------------------------- *)

let BEAL_WP_CMD_INTERP_READ = prove
 (`!(k:K ring) v kappa (Z:beal_sm) A c t h h' H.
        beal_sm_scaled_model k v kappa Z /\
        beal_sm_window_laws k v kappa Z /\
        FINITE (beal_cone_env_carrier A) /\
        ~(beal_cone_env_carrier A = {}) /\
        beal_wp_cmd k A c /\
        &0 <= t /\
        t <= &1 /\
        H <= (&1 - t) * h + t * h'
        ==> beal_pc_read_interp (beal_sm_series Z) (\z. A) t
              (beal_wp_cmd_read k v kappa Z A c h)
              (beal_wp_cmd_read k v kappa Z A c h')
              (beal_wp_cmd_read k v kappa Z A c H)`,
  REPLICATE_TAC 5 GEN_TAC THEN MATCH_MP_TAC BEAL_WP_CMD_INDUCT THEN
  ASM_SIMP_TAC[beal_wp_cmd; beal_wp_cmd_read; BEAL_WP_TAP_INTERP_READ;
    BEAL_WP_WIN_INTERP_READ]);;

type_invention_error := false;;
