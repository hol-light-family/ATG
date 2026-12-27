(* ========================================================================= *)
(* The reading of a test in a scaled model. A tap is read as a sector tap, a *)
(* window as the view of its lid profile at the reduced signal, a test as    *)
(* the sup of the readings of its commands; the test price of a scaled model *)
(* is the standard part of the cost of that reading.                         *)
(*                                                                           *)
(* Z is the scaled model, k the number field, A the environment.             *)
(*   beal_wp_win_slope k w v kappa     the slope of a window: the top        *)
(*                                     correction before division by the     *)
(*                                     frequency                             *)
(*     BEAL_WP_WIN_SLOPE_ZERO, _SLOPE_ONE                                    *)
(*   beal_wp_tap_read k Z A t h        the reading of a tap                  *)
(*   beal_wp_win_read Z A w D h s      the reading of a window, with the     *)
(*                                     slope s                               *)
(*   beal_wp_cmd_read k v kappa Z A c h                                      *)
(*                                     the reading of a command              *)
(*   beal_wp_test_read k v kappa Z A t                                       *)
(*                                     the reading of a test                 *)
(*     BEAL_WP_TEST_READ_ZERO, _READ_ADD, _READ_RUN, _READ_TAP, _READ_WIN,   *)
(*     _READ_SUM                                                             *)
(*   beal_sm_test_price k v kappa Z    the test price of the scaled model    *)
(*                                     (:beal_wp_test_price; unfolded by     *)
(*                                     BEAL_SM_TEST_PRICE_COST)              *)
(*                                                                           *)
(* Encoding.                                                                 *)
(* - The readings are readings of the series beal_sm_series Z on the         *)
(*   CONSTANT family of environments \z. A: predicates on                    *)
(*   (B,beal_sm_iota)beal_pc_world and values                                *)
(*   beal_sm_iota->(B,beal_sm_iota)beal_pc_samples->idx, normalized.         *)
(* - Argument order: the number field k and the parameters v, kappa of the   *)
(*   scaled model where the definition needs them, in the order of           *)
(*   beal_sm_scaled_model k v kappa Z; then Z; then the environment A; then  *)
(*   the other arguments. beal_wp_win_read needs neither k nor v, kappa;     *)
(*   beal_wp_tap_read needs k (the residue rings of the sector tap);         *)
(*   beal_wp_cmd_read and beal_wp_test_read need all (the slope of a         *)
(*   window).                                                                *)
(* - beal_wp_tap_read is beal_pc_read_tap_mod of                             *)
(*   Beal/beal_sector_tap_definitions.ml at the cut, top, modulus and signal *)
(*   of the tap.                                                             *)
(* - beal_wp_win_read is beal_pc_probe_read of the view beal_sm_view Z (cut) *)
(*   Beal_shape_id (&0) (beal_band_lid D (&0) h s), a probe on the family    *)
(*   \z. ring_additive_group (beal_sm_r Z z) (BEAL_SM_VIEW_ID), along the    *)
(*   map \z x. beal_sm_glob Z z (beal_wp_win_x w x).                         *)
(* - beal_wp_cmd_read is defined by cases on the constructors (define).      *)
(* - beal_wp_test_read, the sup of the readings of the commands in the       *)
(*   lattice of readings (bot for the empty test), is the finite sup         *)
(*   beal_pc_read_fsup of the probe calculus over the SUPPORT                *)
(*   {p | ~(t p = 0)} of the multiplicity function, of the readings          *)
(*   \p. beal_wp_cmd_read k v kappa Z A (FST p) (SND p). So the laws of the  *)
(*   finite sups (BEAL_PC_WORLD_SEES_FINSET_SUP, BEAL_PC_READ_UB_FINSET_SUP, *)
(*   BEAL_PC_READ_FSUP, ...) apply to the reading of a test after one        *)
(*   unfolding.                                                              *)
(* - The logarithm of beal_wp_win_slope is lib_rlog: the slope is defined    *)
(*   for every window, also with the denominator 0.                          *)
(* - The test price is the function \A t. beal_asym_st (beal_sm_uu Z) (cost  *)
(*   of the reading): any HOL function is a test price; the cost is a        *)
(*   sequence on beal_sm_iota, specified up to beal_asym_eq, and the         *)
(*   standard part does not see the choice of the representative             *)
(*   (BEAL_ASYM_ST_CONG of Beal/beal_asymptotic.ml).                         *)
(* - BEAL_WP_TEST_READ_RUN, _READ_TAP, _READ_WIN have the typing hypotheses  *)
(*   (the scaled model, the finite nonempty carrier, the validity of the     *)
(*   command): the left side is a finite sup, which is below bot, and equals *)
(*   the reading of the command because that is a reading (normalized).      *)
(*   BEAL_WP_TEST_READ_ZERO and _READ_ADD hold for all arguments.            *)
(*   BEAL_WP_TEST_READ_SUM has FINITE s and the validity of the summands;    *)
(*   the index type of the sum is the type variable J.                       *)
(* - BEAL_WP_WIN_SLOPE_ONE has number_field k and the place (the value of    *)
(*   the place at 1 is 1).                                                   *)
(* Typing and unfolding: BEAL_WP_TAP_READ, BEAL_WP_WIN_READ,                 *)
(* BEAL_WP_CMD_READ, BEAL_WP_TEST_READ (each is a reading on \z. A);         *)
(* BEAL_WP_TEST_READ_BIND (the reading of the sum of a multiset of tests,    *)
(* beal_wp_multiset_bind; used in Beal/beal_packet_sees.ml);                 *)
(* BEAL_SM_TEST_PRICE_COST (the unfolding of beal_sm_test_price).            *)
(* Inputs: Beal/beal_scaled_model_profile_realization.ml (through it         *)
(* beal_sm_view, beal_sm_series, beal_band_lid),                             *)
(* Beal/beal_window_price_test_price.ml (tests and test prices),             *)
(* Beal/beal_sector_tap_definitions.ml (beal_pc_read_tap_mod; through it the *)
(* public laws of the probe calculus).                                       *)
(* Arithmetic priority: real.                                                *)
(* ========================================================================= *)

type_invention_error := false;;
needs "Beal/pbeal_prelude.ml";;
needs "Beal/beal_prelude.ml";;
needs "Beal/beal_scaled_model_profile_realization.ml";;
needs "Beal/beal_window_price_test_price.ml";;
needs "Beal/beal_sector_tap_definitions.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* The slope of a window.                                                    *)
(* ------------------------------------------------------------------------- *)

(* The top correction before division by frequency *)
let beal_wp_win_slope = new_definition
 `beal_wp_win_slope (k:K ring) (w:beal_wp_win) (v:K->bool) (kappa:real) =
    kappa * --(lib_rlog (tr_arith_fin_place_abv k v (beal_wp_win_d w)))`;;

let BEAL_WP_WIN_SLOPE_ZERO = prove
 (`!(k:K ring) w v. beal_wp_win_slope k w v (&0) = &0`,
  REWRITE_TAC[beal_wp_win_slope; REAL_MUL_LZERO]);;

let BEAL_WP_WIN_SLOPE_ONE = prove
 (`!(k:K ring) w v kappa.
        number_field k /\ v IN tr_arith_fin_place k /\
        beal_wp_win_d w = ring_1 k
        ==> beal_wp_win_slope k w v kappa = &0`,
  ASM_SMT_TAC[beal_wp_win_slope; ABSOLUTE_VALUE_1; TR_ARITH_FIN_PLACE_ABV;
    FIELD_NONTRIVIAL; NUMBER_FIELD_IMP_FIELD; lib_rlog; LOG_1]);;

(* ------------------------------------------------------------------------- *)
(* The readings of taps, windows, commands and tests.                        *)
(* ------------------------------------------------------------------------- *)

(* The reading of a tap: the sector tap of the signal *)
let beal_wp_tap_read = new_definition
 `beal_wp_tap_read (k:K ring) (Z:beal_sm) (A:beal_env) (t:beal_wp_tap)
                   (h:real) =
    beal_pc_read_tap_mod (beal_sm_series Z) k A (beal_wp_tap_cut t) h
                         (beal_wp_tap_m t) (beal_wp_tap_x t)`;;

(* The reading of a window: ask with slope s, that is, top h + s / r at      *)
(* frequency r, clipped at zero. No other correction; does not use the       *)
(* denominator.                                                              *)
let beal_wp_win_read = new_definition
 `beal_wp_win_read (Z:beal_sm) (A:beal_env) (w:beal_wp_win) (D:beal_band)
                   (h:real) (s:real) =
    beal_pc_probe_read (beal_sm_series Z) (beal_cut_i (beal_wp_win_cut w))
      (\z. ring_additive_group (beal_sm_r Z z)) (\z:beal_sm_iota. A)
      (beal_sm_view Z (beal_wp_win_cut w) Beal_shape_id (&0)
                    (beal_band_lid D (&0) h s))
      (\z x. beal_sm_glob Z z (beal_wp_win_x w x))`;;

let beal_wp_cmd_read = define
 `(!(k:K ring) v kappa (Z:beal_sm) A t h.
        beal_wp_cmd_read k v kappa Z A (Beal_wp_cmd_tap t) h =
        beal_wp_tap_read k Z A t h) /\
  (!(k:K ring) v kappa (Z:beal_sm) A w D h.
        beal_wp_cmd_read k v kappa Z A (Beal_wp_cmd_win w D) h =
        beal_wp_win_read Z A w D h (beal_wp_win_slope k w v kappa))`;;

(* The reading of a test: the sup of the readings of the commands of the     *)
(* test (the finite sup over the support of the multiplicity function)       *)
let beal_wp_test_read = new_definition
 `beal_wp_test_read (k:K ring) (v:K->bool) (kappa:real) (Z:beal_sm)
                    (A:beal_env) (t:beal_wp_test) =
    beal_pc_read_fsup (beal_sm_series Z) (\z:beal_sm_iota. A)
      {p | ~(t p = 0)}
      (\p. beal_wp_cmd_read k v kappa Z A (FST p) (SND p))`;;

(* ------------------------------------------------------------------------- *)
(* The typing of the readings: each is a reading of the series of the scaled *)
(* model on the constant family \z. A.                                       *)
(* ------------------------------------------------------------------------- *)

let BEAL_WP_TAP_READ = prove
 (`!(k:K ring) v kappa (Z:beal_sm) A t h.
        beal_sm_scaled_model k v kappa Z /\
        FINITE (beal_cone_env_carrier A) /\
        ~(beal_cone_env_carrier A = {}) /\
        beal_wp_tap k A t
        ==> beal_pc_read (beal_sm_series Z) (\z. A)
                         (beal_wp_tap_read k Z A t h)`,
  ASM_SMT_TAC[beal_wp_tap; beal_wp_tap_read; BEAL_PC_READ_TAP_MOD;
    BEAL_SM_SERIES; BEAL_SM_NUMBER_FIELD]);;

let BEAL_WP_WIN_READ = prove
 (`!(k:K ring) v kappa (Z:beal_sm) A w D h s.
        beal_sm_scaled_model k v kappa Z /\
        FINITE (beal_cone_env_carrier A) /\
        ~(beal_cone_env_carrier A = {}) /\
        beal_wp_win k A w
        ==> beal_pc_read (beal_sm_series Z) (\z. A)
                         (beal_wp_win_read Z A w D h s)`,
  REWRITE_TAC[beal_wp_win; beal_wp_win_read] THEN REPEAT STRIP_TAC THEN
  MATCH_MP_TAC BEAL_PC_PROBE_READ THEN
  ASM_REWRITE_TAC[beal_pc_envs; RING_ADDITIVE_GROUP] THEN CONJ_TAC THENL
   [ASM_SMT_TAC[BEAL_SM_VIEW_ID]; ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`z:beal_sm_iota`; `y:idx`] THEN DISCH_TAC THEN
  FIRST_ASSUM(MP_TAC o SPEC `z:beal_sm_iota` o MATCH_MP BEAL_SM_GLOB) THEN
  ASM_SIMP_TAC[ring_homomorphism; SUBSET; FORALL_IN_IMAGE]);;

let BEAL_WP_CMD_READ = prove
 (`!(k:K ring) v kappa (Z:beal_sm) A c h.
        beal_sm_scaled_model k v kappa Z /\
        FINITE (beal_cone_env_carrier A) /\
        ~(beal_cone_env_carrier A = {}) /\
        beal_wp_cmd k A c
        ==> beal_pc_read (beal_sm_series Z) (\z. A)
                         (beal_wp_cmd_read k v kappa Z A c h)`,
  ASM_SMT_TAC[BEAL_WP_CMD_INDUCT; beal_wp_cmd; beal_wp_cmd_read;
    BEAL_WP_TAP_READ; BEAL_WP_WIN_READ]);;

let BEAL_WP_TEST_READ = prove
 (`!(k:K ring) v kappa (Z:beal_sm) A t.
        beal_sm_scaled_model k v kappa Z /\
        FINITE (beal_cone_env_carrier A) /\
        ~(beal_cone_env_carrier A = {}) /\
        beal_wp_test k A t
        ==> beal_pc_read (beal_sm_series Z) (\z. A)
                         (beal_wp_test_read k v kappa Z A t)`,
  ASM_SMT_TAC[beal_wp_test; beal_wp_multiset; beal_wp_test_read;
    BEAL_PC_READ_FSUP; beal_pc_envs; BEAL_SM_SERIES; BEAL_WP_CMD_READ]);;

(* ------------------------------------------------------------------------- *)
(* The reading of zero, sums and single commands.                            *)
(* ------------------------------------------------------------------------- *)

let BEAL_WP_TEST_READ_ZERO = prove
 (`!(k:K ring) v kappa (Z:beal_sm) A.
        beal_wp_test_read k v kappa Z A beal_wp_test_zero =
        beal_pc_read_bot (beal_sm_series Z) (\z. A)`,
  REWRITE_TAC[beal_wp_test_read; beal_wp_test_zero; beal_pc_read_fsup;
              IN_ELIM_THM; FUN_EQ_THM]);;

let BEAL_WP_TEST_READ_ADD = prove
 (`!(k:K ring) v kappa (Z:beal_sm) A t t'.
        beal_wp_test_read k v kappa Z A (beal_wp_test_add t t') =
        beal_pc_read_sup (beal_wp_test_read k v kappa Z A t)
                         (beal_wp_test_read k v kappa Z A t')`,
  REWRITE_TAC[beal_wp_test_read; beal_wp_test_add; beal_pc_read_fsup;
              beal_pc_read_sup; IN_ELIM_THM; FUN_EQ_THM; ADD_EQ_0] THEN
  MESON_TAC[]);;

let BEAL_WP_TEST_READ_RUN = prove
 (`!(k:K ring) v kappa (Z:beal_sm) A c h.
        beal_sm_scaled_model k v kappa Z /\
        FINITE (beal_cone_env_carrier A) /\
        ~(beal_cone_env_carrier A = {}) /\
        beal_wp_cmd k A c
        ==> beal_wp_test_read k v kappa Z A (beal_wp_test_run c h) =
            beal_wp_cmd_read k v kappa Z A c h`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[beal_wp_test_read; beal_wp_test_run; beal_pc_read_fsup;
              beal_pc_read_bot; IN_ELIM_THM; FUN_EQ_THM] THEN
  ASM_SMT_TAC[BEAL_PC_READ_NORMAL; BEAL_WP_CMD_READ]);;

let BEAL_WP_TEST_READ_TAP = prove
 (`!(k:K ring) v kappa (Z:beal_sm) A t h.
        beal_sm_scaled_model k v kappa Z /\
        FINITE (beal_cone_env_carrier A) /\
        ~(beal_cone_env_carrier A = {}) /\
        beal_wp_tap k A t
        ==> beal_wp_test_read k v kappa Z A (beal_wp_test_tap t h) =
            beal_wp_tap_read k Z A t h`,
  ASM_SMT_TAC[beal_wp_test_tap; BEAL_WP_TEST_READ_RUN; beal_wp_cmd;
    beal_wp_cmd_read]);;

let BEAL_WP_TEST_READ_WIN = prove
 (`!(k:K ring) v kappa (Z:beal_sm) A w D h.
        beal_sm_scaled_model k v kappa Z /\
        FINITE (beal_cone_env_carrier A) /\
        ~(beal_cone_env_carrier A = {}) /\
        beal_wp_win k A w
        ==> beal_wp_test_read k v kappa Z A (beal_wp_test_win w D h) =
            beal_wp_win_read Z A w D h (beal_wp_win_slope k w v kappa)`,
  ASM_SMT_TAC[beal_wp_test_win; BEAL_WP_TEST_READ_RUN; beal_wp_cmd;
    beal_wp_cmd_read]);;

(* The reading of a finite sum of tests (the index type of the sum is J) *)
let BEAL_WP_TEST_READ_SUM = prove
 (`!(k:K ring) v kappa (Z:beal_sm) A (s:J->bool) t.
        FINITE s /\ (!i. i IN s ==> beal_wp_test k A (t i))
        ==> beal_wp_test_read k v kappa Z A (beal_wp_test_sum k A s t) =
            beal_pc_read_fsup (beal_sm_series Z) (\z. A) s
              (\i. beal_wp_test_read k v kappa Z A (t i))`,
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[BEAL_WP_TEST_SUM_APPLY; beal_wp_test_read;
    beal_pc_read_fsup; IN_ELIM_THM; FUN_EQ_THM] THEN
  ASM_SMT_TAC[NSUM_EQ_0_IFF]);;

(* The reading of the sum of a multiset mm of tests ff m *)
let BEAL_WP_TEST_READ_BIND = prove
 (`!(k:K ring) v kappa (Z:beal_sm) A (mm:M->num) ff.
        beal_wp_multiset mm
        ==> beal_wp_test_read k v kappa Z A (beal_wp_multiset_bind mm ff) =
            beal_pc_read_fsup (beal_sm_series Z) (\z. A) {m | ~(mm m = 0)}
              (\m. beal_wp_test_read k v kappa Z A (ff m))`,
  REWRITE_TAC[beal_wp_multiset] THEN REPEAT STRIP_TAC THEN
  REWRITE_TAC[beal_wp_test_read; beal_wp_multiset_bind; beal_pc_read_fsup;
              IN_ELIM_THM; FUN_EQ_THM] THEN
  SUBGOAL_THEN
   `!p. nsum (:M) (\m. mm m * (ff:M->beal_wp_test) m p) = 0 <=>
        !m. ~(mm m = 0) ==> ff m p = 0`
   (fun th -> REWRITE_TAC[th]) THENL
   [GEN_TAC THEN
    SUBGOAL_THEN
     `nsum (:M) (\m. mm m * (ff:M->beal_wp_test) m p) =
      nsum {m | ~(mm m = 0)} (\m. mm m * ff m p)`
    SUBST1_TAC THENL
     [ASM_SMT_TAC[NSUM_SUPERSET];
      ASM_SIMP_TAC[NSUM_EQ_0_IFF; IN_ELIM_THM; MULT_EQ_0] THEN MESON_TAC[]];
    SMT_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* The test price of a scaled model.                                         *)
(* ------------------------------------------------------------------------- *)

(* Charge for a test according to the cost of the corresponding reading.     *)
(* The standard part is applied here; the costs are shown to be standard in  *)
(* Beal/beal_window_price_standard.ml.                                       *)
let beal_sm_test_price = new_definition
 `beal_sm_test_price (k:K ring) (v:K->bool) (kappa:real) (Z:beal_sm) =
    ((\A t. beal_asym_st (beal_sm_uu Z)
              (beal_pc_read_cost (beal_sm_series Z) (\z:beal_sm_iota. A)
                 (beal_wp_test_read k v kappa Z A t))):beal_wp_test_price)`;;

(* the unfolding of beal_sm_test_price *)
let BEAL_SM_TEST_PRICE_COST = prove
 (`!(k:K ring) v kappa (Z:beal_sm) A t.
        beal_sm_test_price k v kappa Z A t =
        beal_asym_st (beal_sm_uu Z)
          (beal_pc_read_cost (beal_sm_series Z) (\z. A)
             (beal_wp_test_read k v kappa Z A t))`,
  REWRITE_TAC[beal_sm_test_price]);;

type_invention_error := false;;
