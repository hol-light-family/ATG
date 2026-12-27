(* ========================================================================= *)
(* Noise readings and recovery: the noise letters of a run as world values,  *)
(* the reading of the shifted seeds, that the pieces other than the one in   *)
(* focus are invisible, that all noise terms are heard through the cap       *)
(* automatically, and the recovery of the full individual noise readings     *)
(* from the mix and the complementary readings.                              *)
(*                                                                           *)
(* Constants (arguments as in Beal/beal_sensor_readings.ml and               *)
(* Beal/beal_sensor_signals.ml):                                             *)
(*   beal_wp_mux_run_n_in D N P Z R x u                                      *)
(*         the noise letter of the symbol u                                  *)
(*   beal_wp_mux_run_n_out D N P S tt Z R x i a j                            *)
(*         the letter of the symbol of i, j, a times its noise coefficient   *)
(*   beal_wp_mux_run_n_block D N P S tt Z R x i a                            *)
(*         the block of the piece a: the sum of these over the slots         *)
(*         (BEAL_WP_MUX_RUN_N_BLOCK_EQ)                                      *)
(*   beal_wp_mux_run_n_mix D N P S tt Z R x i                                *)
(*         the mix: the sum of the blocks over the pieces of i               *)
(* Theorems (BEAL_WP_MUX_RUN_...):                                           *)
(*   _N_IN, _N_OUT, _N_BLOCK, _N_MIX   the four values are values in the     *)
(*                                  stage rings                              *)
(*   _N_MIX_APPLY                   the mix at an index as a ring sum        *)
(*   _SEES_NOISE_BASE               the reading of the shifted seeds         *)
(*   _SEES_NOISE_BASE_FACTS         a world that sees the noise base is a    *)
(*                                  world of the series, x is a tuple of     *)
(*                                  seeds and every seed is assigned         *)
(*   _TYPED_N_IN, _AT_N_IN                                                   *)
(*   _APART_BLOCK                   other pieces are invisible               *)
(*   _AUTO_CAP                      all noise terms through the cap are      *)
(*                                  automatic                                *)
(*   _EAR_IFF, _SEES_NOISES                                                  *)
(*   _NOISE_RECOVER                 recover full individual noise readings   *)
(*                                  by supplementing the mix with the        *)
(*                                  complementary readings                   *)
(* and the lemma BEAL_SENS_NOISES_SEES_NOISES_UNFOLD (what a world of the    *)
(* series sees of the noise readings, symbol by symbol).                     *)
(*                                                                           *)
(* Encoding (Beal/beal_sensor_readings.ml, Beal/beal_sensor_signals.ml).     *)
(* - A run is the ONE hypothesis beal_wp_mux_run k v kappa A J D N P S tt Z  *)
(*   R; D is finite: FINITE D; the indices are i IN D, the pieces            *)
(*   a IN beal_wp_mux_piece P i, the slots j < N + 1, the noise symbols      *)
(*   u IN beal_wp_mux_noise D N P; the noise symbol of i, j, a is the code   *)
(*   ixpair i (ixpair (Ixn j) a) and the value of the piece of u is          *)
(*   beal_wp_mux_piece_val (ixsnd (ixsnd u)).                                *)
(* - A world value x of the random seeds is x with                           *)
(*   beal_pc_val (beal_wp_mux_run_random D N P R) x (codes of functions on   *)
(*   the noise symbols with values in the seed alphabets: the carrier of     *)
(*   beal_wp_mux_run_seed_env D N P R z, BEAL_WP_MUX_RUN_SEED_ENV_CARRIER);  *)
(*   its value at the symbol u is ixapp (beal_wp_mux_noise D N P) (x z w) u  *)
(*   and its component at u is                                               *)
(*   \z w. ixapp (beal_wp_mux_noise D N P) (x z w) u (the form of            *)
(*   BEAL_PC_WORLD_SEES_PI).                                                 *)
(* - The four values have no argument for the world (as in                   *)
(*   Beal/beal_sensor_signals.ml). The sum over the pieces in                *)
(*   beal_wp_mux_run_n_mix and the sum over the slots in                     *)
(*   BEAL_WP_MUX_RUN_N_BLOCK_EQ are beal_pc_val_sum of the family            *)
(*   \z. ring_additive_group (beal_sm_r Z z), over beal_wp_mux_piece P i and *)
(*   over the slots j < N + 1.                                               *)
(* - The family f on the noise symbols is f:idx->real->real with             *)
(*   !u. u IN beal_wp_mux_noise D N P ==> beal_prof_radial (&0) (f u); the   *)
(*   two modes are the partial applications                                  *)
(*   beal_wp_mux_run_extra_mode k v kappa N P S tt and                       *)
(*   beal_wp_mux_run_win_mode k v kappa N P S tt.                            *)
(* - The window of the piece a is                                            *)
(*   beal_sm_win Z (beal_wp_mux_piece_val a) Beal_shape_id (&0) g;           *)
(*   assignment is beal_pc_world_assigns of the series.                      *)
(* The laws.                                                                 *)
(* - The profile laws: the window laws are MATCH_MP BEAL_PROFILES_LAWS       *)
(*   (Beal/beal_profile_existence.ml), in the proofs of                      *)
(*   BEAL_WP_MUX_RUN_AUTO_CAP, _EAR_IFF and _NOISE_RECOVER.                  *)
(* Side hypotheses.                                                          *)
(* - BEAL_WP_MUX_RUN_SEES_NOISE_BASE: the world and the typing of x in the   *)
(*   tuple are hypotheses (the right side is a conjunction of                *)
(*   beal_pc_world_assigns, which is not normalized, and is void when there  *)
(*   is no noise symbol).                                                    *)
(* - BEAL_WP_MUX_RUN_SEES_NOISES: both sides are normalized readings on the  *)
(*   family of the seeds: no world, no typing. BEAL_WP_MUX_RUN_EAR_IFF,      *)
(*   _TYPED_N_IN, _AT_N_IN, _APART_BLOCK, _AUTO_CAP, _NOISE_RECOVER: the     *)
(*   hypothesis that the world sees the noise base at x gives the world and  *)
(*   the typing of x.                                                        *)
(* Proofs. BEAL_WP_MUX_RUN_APART_BLOCK: BEAL_WP_MUX_RUN_N_BLOCK_EQ,          *)
(* BEAL_PC_WORLD_HAS_SUM, BEAL_SENS_HAS_AUTO_APART with the two pieces apart *)
(* (the partition of the cut: BEAL_CUT_PARTITION_PARTS,                      *)
(* BEAL_WP_MUX_PIECE_VAL), the typing of the summand by                      *)
(* BEAL_PC_WORLD_TYPED_MAP from BEAL_WP_MUX_RUN_TYPED_N_IN and its site by   *)
(* BEAL_PC_WORLD_ASSIGNS_ZERO, BEAL_PC_WORLD_AT_MAP (BEAL_CONE_UP_ZERO).     *)
(* BEAL_WP_MUX_RUN_AUTO_CAP: BEAL_PC_WORLD_HAS_SUM over the pieces; the      *)
(* piece a by BEAL_WP_MUX_RUN_N_BLOCK_EQ and BEAL_SENS_HAS_MUL_AUTO          *)
(* (BEAL_WP_MUX_RUN_VAL_NOISE_COEFF, BEAL_SENS_CURVE_LISTEN_CAP), the others *)
(* by BEAL_WP_MUX_RUN_APART_BLOCK. BEAL_WP_MUX_RUN_EAR_IFF:                  *)
(* BEAL_SENS_HAS_MUL_IFF, then BEAL_SENS_HAS_PIECE_IFF at the focus          *)
(* (BEAL_WP_MUX_RUN_FOCUS, BEAL_PC_WORLD_SHIFT_TYPED).                       *)
(* BEAL_WP_MUX_RUN_SEES_NOISES: BEAL_SENS_NOISES_SEES_NOISES_UNFOLD          *)
(* (BEAL_PC_WORLD_SEES_PI, _SEES_RAISE, _SEES_READ) and                      *)
(* BEAL_WP_MUX_RUN_EAR_IFF. BEAL_WP_MUX_RUN_NOISE_RECOVER:                   *)
(* BEAL_WP_MUX_RUN_SEES_NOISES twice, BEAL_WP_MUX_RUN_HAS_OF_SUM over the    *)
(* pieces (BEAL_WP_MUX_RUN_APART_BLOCK) and over the slots, BEAL_SM_VIEW_SUP *)
(* with BEAL_SENS_CURVE_MAX_PAY_COMP, BEAL_SM_VIEW_MONO with                 *)
(* BEAL_SENS_CURVE_PAY_LE_FULL, _PAY_LE_COMP.                                *)
(* Inputs: Beal/beal_sensor_signals.ml (BEAL_WP_MUX_RUN_HAS_OF_SUM; through  *)
(* it the readings of a run and the listening lemmas), and the profile laws  *)
(* (Beal/beal_profile_existence.ml).                                         *)
(* Arithmetic priority: real. Every index binder is annotated (j:num).       *)
(* ========================================================================= *)

type_invention_error := false;;
needs "Beal/pbeal_prelude.ml";;
needs "Beal/beal_prelude.ml";;
needs "Beal/beal_sensor_signals.ml";;
needs "Beal/beal_profile_existence.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* The noise letters as world values.                                        *)
(* ------------------------------------------------------------------------- *)

let beal_wp_mux_run_n_in = new_definition
 `beal_wp_mux_run_n_in (D:idx->bool) (N:num) (P:beal_wp_mux) (Z:beal_sm)
                       (R:beal_wp_mux_run)
                       (x:beal_sm_value)
                       (u:idx) =
    \(z:beal_sm_iota) (w:beal_sm_samples).
       beal_wp_mux_run_noise Z R z
         (ixapp (beal_wp_mux_noise D N P) (x z w) u)`;;

let beal_wp_mux_run_n_out = new_definition
 `beal_wp_mux_run_n_out (D:idx->bool) (N:num) (P:beal_wp_mux)
                        (S:beal_wp_mux_sched) (tt:real) (Z:beal_sm)
                        (R:beal_wp_mux_run)
                        (x:beal_sm_value)
                        (i:idx) (a:idx) (j:num) =
    \(z:beal_sm_iota) (w:beal_sm_samples).
       ring_mul (beal_sm_r Z z)
         (beal_wp_mux_run_noise_coeff P S tt Z R i j a z)
         (beal_wp_mux_run_n_in D N P Z R x (ixpair i (ixpair (Ixn j) a))
                               z w)`;;

let beal_wp_mux_run_n_block = new_definition
 `beal_wp_mux_run_n_block (D:idx->bool) (N:num) (P:beal_wp_mux)
                          (S:beal_wp_mux_sched) (tt:real) (Z:beal_sm)
                          (R:beal_wp_mux_run)
                          (x:beal_sm_value)
                          (i:idx) (a:idx) =
    \(z:beal_sm_iota) (w:beal_sm_samples).
       beal_wp_mux_run_noise_mix D N P S tt Z R i a z (x z w)`;;

let beal_wp_mux_run_n_mix = new_definition
 `beal_wp_mux_run_n_mix (D:idx->bool) (N:num) (P:beal_wp_mux)
                        (S:beal_wp_mux_sched) (tt:real) (Z:beal_sm)
                        (R:beal_wp_mux_run)
                        (x:beal_sm_value)
                        (i:idx) =
    beal_pc_val_sum (\z. ring_additive_group (beal_sm_r Z z))
                    (beal_wp_mux_piece P i)
                    (\a. beal_wp_mux_run_n_block D N P S tt Z R x i a)`;;

(* The four values are values in the stage rings *)
let BEAL_WP_MUX_RUN_N_IN = prove
 (`!(k:K ring) v kappa D (N:num) (P:beal_wp_mux) (Z:beal_sm)
    (R:beal_wp_mux_run) x u.
        beal_sm_scaled_model k v kappa Z
        ==> beal_pc_val (\z. ring_carrier (beal_sm_r Z z))
                        (beal_wp_mux_run_n_in D N P Z R x u)`,
  ASM_SIMP_TAC[beal_pc_val; beal_wp_mux_run_n_in; BEAL_WP_MUX_RUN_NOISE]);;

let BEAL_WP_MUX_RUN_N_OUT = prove
 (`!(k:K ring) v kappa A J D (N:num) P S tt (Z:beal_sm) (R:beal_wp_mux_run)
    x i a (j:num).
        beal_sm_scaled_model k v kappa Z /\ beal_wp_mux k A J D N P /\ i IN D
        ==> beal_pc_val (\z. ring_carrier (beal_sm_r Z z))
                        (beal_wp_mux_run_n_out D N P S tt Z R x i a j)`,
  ASM_SIMP_TAC[beal_pc_val; beal_wp_mux_run_n_out; beal_wp_mux_run_n_in;
    RING_MUL; BEAL_WP_MUX_RUN_NOISE_COEFF; BEAL_WP_MUX_RUN_NOISE]);;

let BEAL_WP_MUX_RUN_N_BLOCK = prove
 (`!D (N:num) (P:beal_wp_mux) S tt (Z:beal_sm) (R:beal_wp_mux_run) x i a.
        beal_pc_val (\z. ring_carrier (beal_sm_r Z z))
                    (beal_wp_mux_run_n_block D N P S tt Z R x i a)`,
  REWRITE_TAC[beal_pc_val; beal_wp_mux_run_n_block;
              BEAL_WP_MUX_RUN_NOISE_MIX]);;

(* The mix at an index, as the ring sum of Beal/beal_sensor_readings.ml (in  *)
(* the form of the second summand of beal_wp_mux_run_mix)                    *)
let BEAL_WP_MUX_RUN_N_MIX_APPLY = prove
 (`!D (N:num) (P:beal_wp_mux) S tt (Z:beal_sm) (R:beal_wp_mux_run) x i z w.
        beal_wp_mux_run_n_mix D N P S tt Z R x i z w =
        ring_sum (beal_sm_r Z z) (beal_wp_mux_piece P i)
          (\a. beal_wp_mux_run_noise_mix D N P S tt Z R i a z (x z w))`,
  ASM_SIMP_TAC[beal_wp_mux_run_n_mix; beal_pc_val_sum; beal_wp_mux_run_n_block;
    GROUP_SUM_RING_ADDITIVE_GROUP]);;

let BEAL_WP_MUX_RUN_N_MIX = prove
 (`!D (N:num) (P:beal_wp_mux) S tt (Z:beal_sm) (R:beal_wp_mux_run) x i.
        beal_pc_val (\z. ring_carrier (beal_sm_r Z z))
                    (beal_wp_mux_run_n_mix D N P S tt Z R x i)`,
  REWRITE_TAC[beal_pc_val; BEAL_WP_MUX_RUN_N_MIX_APPLY; RING_SUM]);;

let BEAL_WP_MUX_RUN_N_BLOCK_EQ = prove
 (`!D (N:num) (P:beal_wp_mux) S tt (Z:beal_sm) (R:beal_wp_mux_run) x i a.
        beal_wp_mux_run_n_block D N P S tt Z R x i a =
        beal_pc_val_sum (\z. ring_additive_group (beal_sm_r Z z))
                        {j:num | j < N + 1}
                        (\j. beal_wp_mux_run_n_out D N P S tt Z R x i a j)`,
  ASM_SIMP_TAC[beal_wp_mux_run_n_block; beal_pc_val_sum;
    beal_wp_mux_run_n_out; beal_wp_mux_run_n_in; beal_wp_mux_run_noise_mix;
    GROUP_SUM_RING_ADDITIVE_GROUP]);;

(* ------------------------------------------------------------------------- *)
(* The reading of the shifted seeds.                                         *)
(* ------------------------------------------------------------------------- *)

let BEAL_WP_MUX_RUN_SEES_NOISE_BASE = prove
 (`!(k:K ring) v kappa A J D (N:num) P S tt (Z:beal_sm) (R:beal_wp_mux_run)
    W x.
        beal_wp_mux_run k v kappa A J D N P S tt Z R /\ FINITE D /\
        beal_pc_world (beal_sm_series Z) W /\
        beal_pc_val (beal_wp_mux_run_random D N P R) x
        ==> (beal_pc_world_sees W
               (beal_wp_mux_run_noise_base D N P S tt Z R) x <=>
             !u. u IN beal_wp_mux_noise D N P
                 ==> beal_pc_world_assigns (beal_sm_series Z)
                       (beal_pc_world_shift W
                          (--(beal_cone_up
                                (beal_wp_mux_level N P
                                   (beal_wp_mux_sched_h S) tt u))))
                       (beal_wp_mux_run_atom R u)
                       (\z w. ixapp (beal_wp_mux_noise D N P) (x z w) u))`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_WP_MUX_RUN_SM) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_SM_SERIES) THEN
  REWRITE_TAC[beal_wp_mux_run_noise_base] THEN
  MP_TAC(ISPECL [`beal_sm_series (Z:beal_sm)`; `W:beal_sm_world`;
    `beal_wp_mux_noise D N (P:beal_wp_mux)`;
    `\u. beal_wp_mux_run_atom (R:beal_wp_mux_run) u:beal_sm_iota->beal_env`;
    `\u. beal_pc_read_raise (beal_sm_series (Z:beal_sm))
           (beal_wp_mux_run_atom (R:beal_wp_mux_run) u)
           (beal_pc_read_bot (beal_sm_series Z) (beal_wp_mux_run_atom R u))
           (beal_wp_mux_level N (P:beal_wp_mux) (beal_wp_mux_sched_h S) tt u)`;
    `x:beal_sm_value`] BEAL_PC_WORLD_SEES_PI) THEN
  ASM_SIMP_TAC[BEAL_WP_MUX_NOISE_FINITE; BEAL_WP_MUX_RUN_ATOM_APPLY;
    BEAL_CONE_ENV_ATOM] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[beal_wp_mux_run_random]) THEN
  ASM_SIMP_TAC[] THEN ANTS_TAC THENL
   [ASM_SMT_TAC[BEAL_PC_READ_RAISE; BEAL_PC_READ_BOT;
      BEAL_WP_MUX_RUN_ATOM_ENVS];
    DISCH_THEN SUBST1_TAC] THEN
  AP_TERM_TAC THEN GEN_REWRITE_TAC I [FUN_EQ_THM] THEN
  X_GEN_TAC `u:idx` THEN REWRITE_TAC[] THEN
  ASM_CASES_TAC `u IN beal_wp_mux_noise D N (P:beal_wp_mux)` THEN
  ASM_SIMP_TAC[] THEN
  MP_TAC(ISPECL [`beal_sm_series (Z:beal_sm)`; `W:beal_sm_world`;
    `beal_wp_mux_run_atom (R:beal_wp_mux_run) u:beal_sm_iota->beal_env`;
    `beal_pc_read_bot (beal_sm_series (Z:beal_sm))
                      (beal_wp_mux_run_atom (R:beal_wp_mux_run) u)`;
    `beal_wp_mux_level N (P:beal_wp_mux) (beal_wp_mux_sched_h S) tt u`;
    `\(z:beal_sm_iota) (w:beal_sm_samples).
        ixapp (beal_wp_mux_noise D N (P:beal_wp_mux))
              ((x:beal_sm_value) z w) u`] BEAL_PC_WORLD_SEES_RAISE) THEN
  ASM_SIMP_TAC[BEAL_PC_READ_BOT; BEAL_WP_MUX_RUN_ATOM_ENVS] THEN ANTS_TAC THENL
   [ASM_SIMP_TAC[BEAL_WP_MUX_RUN_LEVEL_NONNEG];
    DISCH_THEN SUBST1_TAC] THEN
  ASM_SMT_TAC[BEAL_PC_WORLD_SEES_BOT; BEAL_PC_WORLD_SHIFT;
    BEAL_WP_MUX_RUN_ATOM_APPLY; BEAL_CONE_ENV_ATOM; beal_pc_val;
    TR_BASIC_IXAPP_IN_IXPI; BEAL_WP_MUX_NOISE_FINITE]);;

(* What a world that sees the noise base knows: it is a world of the series, *)
(* x is a tuple of seeds, and every seed is assigned                         *)
let BEAL_WP_MUX_RUN_SEES_NOISE_BASE_FACTS = prove
 (`!(k:K ring) v kappa A J D (N:num) P S tt (Z:beal_sm) (R:beal_wp_mux_run)
    W x.
        beal_wp_mux_run k v kappa A J D N P S tt Z R /\ FINITE D /\
        beal_pc_world_sees W (beal_wp_mux_run_noise_base D N P S tt Z R) x
        ==> beal_pc_series (beal_sm_series Z) /\
            beal_pc_world (beal_sm_series Z) W /\
            beal_pc_val (beal_wp_mux_run_random D N P R) x /\
            (!u. u IN beal_wp_mux_noise D N P
                 ==> beal_pc_world_assigns (beal_sm_series Z) W
                       (beal_wp_mux_run_atom R u)
                       (\z w. ixapp (beal_wp_mux_noise D N P) (x z w) u))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_WP_MUX_RUN_SM) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_SM_SERIES) THEN
  MP_TAC(SPEC_ALL BEAL_WP_MUX_RUN_NOISE_BASE) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(fun th -> ASSUME_TAC th THEN FIRST_ASSUM(MP_TAC o
    MATCH_MP BEAL_PC_READ_NORMAL_SEES o CONJ th)) THEN
  ASM_SIMP_TAC[BEAL_WP_MUX_RUN_SEED_ENV_CARRIER; ETA_AX;
    beal_wp_mux_run_seed_env] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`beal_sm_series (Z:beal_sm)`; `W:beal_sm_world`;
    `beal_wp_mux_noise D N (P:beal_wp_mux)`;
    `\(u:idx) (z:beal_sm_iota). beal_wp_mux_run_atom (R:beal_wp_mux_run) u z`;
    `x:beal_sm_value`] BEAL_PC_WORLD_ASSIGNS_PI) THEN
  ASM_SIMP_TAC[BEAL_WP_MUX_NOISE_FINITE] THEN
  REWRITE_TAC[BEAL_WP_MUX_RUN_ATOM_APPLY; BEAL_CONE_ENV_ATOM] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[beal_wp_mux_run_random;
                              BEAL_WP_MUX_RUN_ATOM_APPLY]) THEN
  ASM_SIMP_TAC[GSYM BEAL_WP_MUX_RUN_ATOM_APPLY; ETA_AX]);;

let BEAL_WP_MUX_RUN_TYPED_N_IN = prove
 (`!(k:K ring) v kappa A J D (N:num) P S tt (Z:beal_sm) (R:beal_wp_mux_run)
    W x u.
        beal_wp_mux_run k v kappa A J D N P S tt Z R /\ FINITE D /\
        beal_pc_world_sees W (beal_wp_mux_run_noise_base D N P S tt Z R) x /\
        u IN beal_wp_mux_noise D N P
        ==> beal_pc_world_typed (beal_sm_series Z) W
              (beal_wp_mux_piece_val (ixsnd (ixsnd u)))
              (beal_wp_mux_run_n_in D N P Z R x u)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPEC_ALL BEAL_WP_MUX_RUN_SEES_NOISE_BASE_FACTS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  REWRITE_TAC[beal_wp_mux_run_n_in] THEN
  MATCH_MP_TAC BEAL_PC_WORLD_ASSIGNS_TYPED THEN
  ASM_SMT_TAC[BEAL_SM_SERIES_U; BEAL_WP_MUX_RUN_NOISE_TYPED]);;

let BEAL_WP_MUX_RUN_AT_N_IN = prove
 (`!(k:K ring) v kappa A J D (N:num) P S tt (Z:beal_sm) (R:beal_wp_mux_run)
    W x u.
        beal_wp_mux_run k v kappa A J D N P S tt Z R /\ FINITE D /\
        beal_pc_world_sees W (beal_wp_mux_run_noise_base D N P S tt Z R) x /\
        u IN beal_wp_mux_noise D N P
        ==> beal_pc_world_at (beal_sm_series Z) W
              (beal_cone_up
                 (beal_wp_mux_level N P (beal_wp_mux_sched_h S) tt u))
              (beal_wp_mux_run_n_in D N P Z R x u)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPEC_ALL BEAL_WP_MUX_RUN_SEES_NOISE_BASE_FACTS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(SPEC_ALL BEAL_WP_MUX_RUN_SEES_NOISE_BASE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o SPEC `u:idx`) THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC
   `t = beal_wp_mux_level N (P:beal_wp_mux) (beal_wp_mux_sched_h S) tt u` THEN
  DISCH_THEN(ASSUME_TAC o MATCH_MP BEAL_PC_WORLD_ASSIGNS_ZERO) THEN
  MP_TAC(ISPECL
   [`beal_sm_series (Z:beal_sm)`;
    `beal_pc_world_shift (W:beal_sm_world) (--(beal_cone_up t))`;
    `vec 0:real^2`;
    `\(z:beal_sm_iota) (w:beal_sm_samples).
        ixapp (beal_wp_mux_noise D N (P:beal_wp_mux))
              ((x:beal_sm_value) z w) u`;
    `beal_wp_mux_run_noise (Z:beal_sm) (R:beal_wp_mux_run)`]
   BEAL_PC_WORLD_AT_MAP) THEN
  ASM_SIMP_TAC[BEAL_PC_WORLD_SHIFT; BEAL_PC_WORLD_SHIFT_AT;
    VECTOR_ARITH `vec 0 - --a:real^2 = a`; beal_wp_mux_run_n_in]);;

(* ------------------------------------------------------------------------- *)
(* Hearing the noise mix.                                                    *)
(* ------------------------------------------------------------------------- *)

(* Other pieces are invisible *)
let BEAL_WP_MUX_RUN_APART_BLOCK = prove
 (`!(k:K ring) v kappa A J D (N:num) P S tt (Z:beal_sm) (R:beal_wp_mux_run)
    W x i a b f.
        beal_wp_mux_run k v kappa A J D N P S tt Z R /\ FINITE D /\
        beal_pc_world_sees W (beal_wp_mux_run_noise_base D N P S tt Z R) x /\
        i IN D /\ a IN beal_wp_mux_piece P i /\ b IN beal_wp_mux_piece P i /\
        ~(b = a)
        ==> beal_pc_world_has W
              (beal_sm_view Z (beal_wp_mux_run_focus P i a) Beal_shape_id
                            (&0) f)
              (beal_wp_mux_run_n_block D N P S tt Z R x i b)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_WP_MUX_RUN_MUX) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_WP_MUX_RUN_SM) THEN
  MP_TAC(SPEC_ALL BEAL_WP_MUX_RUN_SEES_NOISE_BASE_FACTS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  REWRITE_TAC[BEAL_WP_MUX_RUN_N_BLOCK_EQ] THEN
  MATCH_MP_TAC BEAL_PC_WORLD_HAS_SUM THEN
  MAP_EVERY EXISTS_TAC
   [`beal_sm_series (Z:beal_sm)`;
    `beal_cut_i (beal_wp_mux_run_focus (P:beal_wp_mux) i a)`] THEN
  ASM_SIMP_TAC[FINITE_NUMSEG_LT; IN_ELIM_THM; BEAL_SM_VIEW_ID] THEN
  X_GEN_TAC `j:num` THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `ixpair i (ixpair (Ixn j) b) IN beal_wp_mux_noise D N (P:beal_wp_mux)`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[BEAL_WP_MUX_MEM_NOISE]; ALL_TAC] THEN
  MATCH_MP_TAC BEAL_SENS_HAS_AUTO_APART THEN
  MAP_EVERY EXISTS_TAC
   [`k:K ring`; `v:K->bool`; `kappa:real`;
    `beal_wp_mux_piece_val b`] THEN
  ASM_SIMP_TAC[BEAL_CONE_UP_ZERO; BEAL_WP_MUX_RUN_FOCUS] THEN
  REPEAT CONJ_TAC THENL
   [ASM_SIMP_TAC[BEAL_WP_MUX_RUN_N_OUT];
    REWRITE_TAC[beal_wp_mux_run_n_out] THEN
    BEAL_PC_APPLY_TAC[] BEAL_PC_WORLD_TYPED_MAP THEN
    ASM_SMT_TAC[BEAL_WP_MUX_RUN_TYPED_N_IN; TR_BASIC_IXPAIR];
    REWRITE_TAC[beal_wp_mux_run_n_out; beal_wp_mux_run_n_in] THEN
    MP_TAC(ISPECL [`beal_sm_series (Z:beal_sm)`; `W:beal_sm_world`;
      `vec 0:real^2`;
      `\(z:beal_sm_iota) (w:beal_sm_samples).
          ixapp (beal_wp_mux_noise D N (P:beal_wp_mux))
            ((x:beal_sm_value) z w)
            (ixpair i (ixpair (Ixn j) b))`;
      `\(z:beal_sm_iota) (y:idx).
          ring_mul (beal_sm_r (Z:beal_sm) z)
            (beal_wp_mux_run_noise_coeff (P:beal_wp_mux) S tt Z
               (R:beal_wp_mux_run) i j b z)
            (beal_wp_mux_run_noise Z R z y)`]
     BEAL_PC_WORLD_AT_MAP) THEN
    ASM_SMT_TAC[BEAL_PC_WORLD_ASSIGNS_ZERO];
    MATCH_MP_TAC BEAL_WP_MUX_PIECE_LE THEN ASM_REWRITE_TAC[];
    ASM_SMT_TAC[BEAL_CUT_PARTITION_PARTS; beal_cone_sector_partition;
      BEAL_WP_MUX_PIECE_VAL]]);;

(* All noise terms through the cap are automatic *)
let BEAL_WP_MUX_RUN_AUTO_CAP = prove
 (`!(k:K ring) v kappa A J D (N:num) P S tt (Z:beal_sm) (R:beal_wp_mux_run)
    W x i a.
        beal_wp_mux_run k v kappa A J D N P S tt Z R /\ FINITE D /\
        beal_pc_world_sees W (beal_wp_mux_run_noise_base D N P S tt Z R) x /\
        i IN D /\ a IN beal_wp_mux_piece P i
        ==> beal_pc_world_has W
              (beal_sm_view Z (beal_wp_mux_run_focus P i a) Beal_shape_id
                 (&0) (beal_wp_mux_run_cap k v kappa N P S tt i a))
              (beal_wp_mux_run_n_mix D N P S tt Z R x i)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_WP_MUX_RUN_MUX) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_WP_MUX_RUN_SM) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_WP_MUX_RUN_OK) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_PROFILES_LAWS) THEN
  MP_TAC(SPEC_ALL BEAL_WP_MUX_RUN_SEES_NOISE_BASE_FACTS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `beal_pc_probe (beal_sm_series (Z:beal_sm))
      (beal_cut_i (beal_wp_mux_run_focus (P:beal_wp_mux) i a))
      (\z. ring_additive_group (beal_sm_r Z z))
      (beal_sm_view Z (beal_wp_mux_run_focus P i a) Beal_shape_id (&0)
         (beal_wp_mux_run_cap (k:K ring) v kappa N P S tt i a))`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[BEAL_SM_VIEW_ID];
    ALL_TAC] THEN
  REWRITE_TAC[beal_wp_mux_run_n_mix] THEN
  MATCH_MP_TAC BEAL_PC_WORLD_HAS_SUM THEN
  MAP_EVERY EXISTS_TAC
   [`beal_sm_series (Z:beal_sm)`;
    `beal_cut_i (beal_wp_mux_run_focus (P:beal_wp_mux) i a)`] THEN
  ASM_REWRITE_TAC[BEAL_WP_MUX_PIECE_FINITE] THEN
  X_GEN_TAC `b:idx` THEN DISCH_TAC THEN
  ASM_CASES_TAC `b:idx = a` THENL
   [FIRST_X_ASSUM SUBST_ALL_TAC;
    ASM_SIMP_TAC[BEAL_WP_MUX_RUN_APART_BLOCK]] THEN
  REWRITE_TAC[BEAL_WP_MUX_RUN_N_BLOCK_EQ] THEN
  MATCH_MP_TAC BEAL_PC_WORLD_HAS_SUM THEN
  MAP_EVERY EXISTS_TAC
   [`beal_sm_series (Z:beal_sm)`;
    `beal_cut_i (beal_wp_mux_run_focus (P:beal_wp_mux) i a)`] THEN
  ASM_REWRITE_TAC[FINITE_NUMSEG_LT; IN_ELIM_THM] THEN
  X_GEN_TAC `j:num` THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `ixpair i (ixpair (Ixn j) a) IN beal_wp_mux_noise D N (P:beal_wp_mux)`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[BEAL_WP_MUX_MEM_NOISE]; ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:K ring`; `v:K->bool`; `kappa:real`; `Z:beal_sm`; `W:beal_sm_world`;
    `beal_wp_mux_run_focus (P:beal_wp_mux) i a`;
    `beal_wp_mux_run_cap (k:K ring) v kappa N (P:beal_wp_mux) S tt i a`;
    `beal_wp_mux_level N (P:beal_wp_mux) (beal_wp_mux_sched_h S) tt
                       (ixpair i (ixpair (Ixn j) a))`;
    `beal_wp_mux_run_noise_coeff (P:beal_wp_mux) S tt (Z:beal_sm)
                                 (R:beal_wp_mux_run) i j a`;
    `beal_sens_curve_slope
       (beal_wp_mux_sched_curve (k:K ring) v kappa N (P:beal_wp_mux) S tt
                                i a) j`;
    `beal_wp_mux_run_n_in D N (P:beal_wp_mux) (Z:beal_sm) (R:beal_wp_mux_run)
       (x:beal_sm_value)
       (ixpair i (ixpair (Ixn j) a))`]
   BEAL_SENS_HAS_MUL_AUTO) THEN
  ASM_REWRITE_TAC[GSYM beal_wp_mux_run_n_out] THEN
  DISCH_THEN MATCH_MP_TAC THEN REPEAT CONJ_TAC THENL
   [ASM_SIMP_TAC[BEAL_WP_MUX_RUN_RADIAL_CAP];
    ASM_SIMP_TAC[BEAL_WP_MUX_RUN_LEVEL_NONNEG];
    GEN_TAC THEN ASM_SIMP_TAC[BEAL_WP_MUX_RUN_NOISE_COEFF];
    ASM_SIMP_TAC[BEAL_WP_MUX_RUN_VAL_NOISE_COEFF];
    ASM_SIMP_TAC[BEAL_WP_MUX_RUN_N_IN];
    MATCH_MP_TAC BEAL_PC_WORLD_TYPED_MONO THEN
    EXISTS_TAC `beal_wp_mux_piece_val a` THEN
    ASM_SMT_TAC[BEAL_WP_MUX_RUN_TYPED_N_IN; TR_BASIC_IXPAIR;
      BEAL_WP_MUX_RUN_FOCUS; BEAL_WP_MUX_PIECE_LE];
    ASM_SIMP_TAC[BEAL_WP_MUX_RUN_AT_N_IN];
    X_GEN_TAC `r:real` THEN DISCH_TAC THEN
    REWRITE_TAC[beal_wp_mux_run_cap;
                GSYM(CONJUNCT1(CONJUNCT2(CONJUNCT2
                  (SPEC_ALL BEAL_WP_MUX_SCHED_CURVE_CLAUSES))))] THEN
    MATCH_MP_TAC BEAL_SENS_CURVE_LISTEN_CAP THEN ASM_REWRITE_TAC[]]);;

let BEAL_WP_MUX_RUN_EAR_IFF = prove
 (`!(k:K ring) v kappa A J D (N:num) P S tt (Z:beal_sm) (R:beal_wp_mux_run)
    W x i a (j:num) f.
        beal_wp_mux_run k v kappa A J D N P S tt Z R /\ FINITE D /\
        beal_pc_world_sees W (beal_wp_mux_run_noise_base D N P S tt Z R) x /\
        i IN D /\ a IN beal_wp_mux_piece P i /\ j < N + 1 /\
        beal_prof_radial (&0) f
        ==> (beal_pc_world_has W
               (beal_sm_view Z (beal_wp_mux_run_focus P i a) Beal_shape_id
                             (&0) f)
               (beal_wp_mux_run_n_out D N P S tt Z R x i a j) <=>
             beal_pc_world_has
               (beal_pc_world_shift W
                  (--(beal_cone_up
                        (beal_wp_mux_level N P (beal_wp_mux_sched_h S) tt
                           (ixpair i (ixpair (Ixn j) a))))))
               (beal_sm_win Z (beal_wp_mux_piece_val a) Beal_shape_id (&0)
                  (beal_wp_mux_run_ear k v kappa N P S tt
                     (ixpair i (ixpair (Ixn j) a)) f))
               (beal_wp_mux_run_n_in D N P Z R x
                  (ixpair i (ixpair (Ixn j) a))))`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_WP_MUX_RUN_MUX) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_WP_MUX_RUN_SM) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_PROFILES_LAWS) THEN
  REWRITE_TAC[beal_wp_mux_run_ear; TR_BASIC_IXPAIR;
              BEAL_WP_MUX_IXN_SELECT] THEN
  MP_TAC(ISPECL
   [`k:K ring`; `v:K->bool`; `kappa:real`; `Z:beal_sm`; `W:beal_sm_world`;
    `beal_wp_mux_run_focus (P:beal_wp_mux) i a`; `f:real->real`;
    `beal_wp_mux_level N (P:beal_wp_mux) (beal_wp_mux_sched_h S) tt
                       (ixpair i (ixpair (Ixn j) a))`;
    `beal_wp_mux_run_noise_coeff (P:beal_wp_mux) S tt (Z:beal_sm)
                                 (R:beal_wp_mux_run) i j a`;
    `beal_sens_curve_slope
       (beal_wp_mux_sched_curve (k:K ring) v kappa N (P:beal_wp_mux) S tt
                                i a) j`;
    `beal_wp_mux_run_n_in D N (P:beal_wp_mux) (Z:beal_sm) (R:beal_wp_mux_run)
       (x:beal_sm_value)
       (ixpair i (ixpair (Ixn j) a))`]
   BEAL_SENS_HAS_MUL_IFF) THEN
  ASM_SMT_TAC[beal_wp_mux_run_n_out; BEAL_WP_MUX_RUN_LEVEL_NONNEG;
    BEAL_WP_MUX_RUN_NOISE_COEFF; BEAL_WP_MUX_RUN_VAL_NOISE_COEFF;
    BEAL_WP_MUX_RUN_N_IN; BEAL_PC_WORLD_TYPED_MONO; BEAL_WP_MUX_PIECE_LE;
    BEAL_WP_MUX_RUN_AT_N_IN; BEAL_SENS_HAS_PIECE_IFF;
    BEAL_PC_WORLD_SHIFT_TYPED; BEAL_WP_MUX_RUN_TYPED_N_IN; TR_BASIC_IXPAIR;
      BEAL_WP_MUX_MEM_NOISE; BEAL_WP_MUX_RUN_FOCUS]);;

(* What a world of the series sees of the noise readings of a tuple of     *)
(* seeds: symbol by symbol, the shifted seed is assigned and the shifted   *)
(* world hears the letter through the ear (the unfolding of the noise      *)
(* readings by BEAL_PC_WORLD_SEES_PI, _SEES_RAISE, _SEES_READ in the proof *)
(* of BEAL_WP_MUX_RUN_SEES_NOISES)                                         *)
let BEAL_SENS_NOISES_SEES_NOISES_UNFOLD = prove
 (`!(k:K ring) v kappa A J D (N:num) P S tt (Z:beal_sm) (R:beal_wp_mux_run)
    W x f.
        beal_wp_mux_run k v kappa A J D N P S tt Z R /\ FINITE D /\
        beal_pc_world (beal_sm_series Z) W /\
        beal_pc_val (beal_wp_mux_run_random D N P R) x
        ==> (beal_pc_world_sees W
               (beal_wp_mux_run_noises k v kappa D N P S tt Z R f) x <=>
             !u. u IN beal_wp_mux_noise D N P
                 ==> beal_pc_world_assigns (beal_sm_series Z)
                       (beal_pc_world_shift W
                          (--(beal_cone_up
                                (beal_wp_mux_level N P
                                   (beal_wp_mux_sched_h S) tt u))))
                       (beal_wp_mux_run_atom R u)
                       (\z w. ixapp (beal_wp_mux_noise D N P) (x z w) u) /\
                     beal_pc_world_has
                       (beal_pc_world_shift W
                          (--(beal_cone_up
                                (beal_wp_mux_level N P
                                   (beal_wp_mux_sched_h S) tt u))))
                       (beal_sm_win Z
                          (beal_wp_mux_piece_val (ixsnd (ixsnd u)))
                          Beal_shape_id (&0)
                          (beal_wp_mux_run_ear k v kappa N P S tt u (f u)))
                       (beal_wp_mux_run_n_in D N P Z R x u))`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_WP_MUX_RUN_SM) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_SM_SERIES) THEN
  REWRITE_TAC[beal_wp_mux_run_noises] THEN
  MP_TAC(ISPECL [`beal_sm_series (Z:beal_sm)`; `W:beal_sm_world`;
    `beal_wp_mux_noise D N (P:beal_wp_mux)`;
    `\u. beal_wp_mux_run_atom (R:beal_wp_mux_run) u:beal_sm_iota->beal_env`;
    `\u. beal_pc_read_raise (beal_sm_series (Z:beal_sm))
           (beal_wp_mux_run_atom (R:beal_wp_mux_run) u)
           (beal_wp_mux_run_noise_read (k:K ring) v kappa N P S tt Z R u
                                       ((f:idx->real->real) u))
           (beal_wp_mux_level N (P:beal_wp_mux) (beal_wp_mux_sched_h S) tt u)`;
    `x:beal_sm_value`] BEAL_PC_WORLD_SEES_PI) THEN
  ASM_SIMP_TAC[BEAL_WP_MUX_NOISE_FINITE; BEAL_WP_MUX_RUN_ATOM_APPLY;
    BEAL_CONE_ENV_ATOM] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[beal_wp_mux_run_random]) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [ASM_SMT_TAC[BEAL_PC_READ_RAISE; BEAL_WP_MUX_RUN_NOISE_READ];
    DISCH_THEN SUBST1_TAC] THEN
  AP_TERM_TAC THEN GEN_REWRITE_TAC I [FUN_EQ_THM] THEN
  X_GEN_TAC `u:idx` THEN REWRITE_TAC[] THEN
  ASM_CASES_TAC `u IN beal_wp_mux_noise D N (P:beal_wp_mux)` THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`beal_sm_series (Z:beal_sm)`; `W:beal_sm_world`;
    `beal_wp_mux_run_atom (R:beal_wp_mux_run) u:beal_sm_iota->beal_env`;
    `beal_wp_mux_run_noise_read (k:K ring) v kappa N P S tt (Z:beal_sm)
                                (R:beal_wp_mux_run) u ((f:idx->real->real) u)`;
    `beal_wp_mux_level N (P:beal_wp_mux) (beal_wp_mux_sched_h S) tt u`;
    `\(z:beal_sm_iota) (w:beal_sm_samples).
        ixapp (beal_wp_mux_noise D N (P:beal_wp_mux))
              ((x:beal_sm_value) z w) u`] BEAL_PC_WORLD_SEES_RAISE) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [ASM_SIMP_TAC[BEAL_WP_MUX_RUN_LEVEL_NONNEG; BEAL_WP_MUX_RUN_NOISE_READ];
    DISCH_THEN SUBST1_TAC] THEN
  REWRITE_TAC[beal_wp_mux_run_noise_read; beal_wp_mux_run_n_in] THEN
  ASM_SMT_TAC[BEAL_PC_WORLD_SEES_READ; RING_ADDITIVE_GROUP; BEAL_SM_SERIES_U;
    BEAL_WP_MUX_RUN_ATOM_ENVS; BEAL_WP_MUX_RUN_NOISE_TYPED; BEAL_SM_WIN_ID;
    BEAL_WP_MUX_RUN_NOISE; beal_pc_val; BEAL_WP_MUX_RUN_ATOM_APPLY;
    BEAL_CONE_ENV_ATOM; TR_BASIC_IXAPP_IN_IXPI; BEAL_WP_MUX_NOISE_FINITE]);;

let BEAL_WP_MUX_RUN_SEES_NOISES = prove
 (`!(k:K ring) v kappa A J D (N:num) P S tt (Z:beal_sm) (R:beal_wp_mux_run)
    W x f.
        beal_wp_mux_run k v kappa A J D N P S tt Z R /\ FINITE D /\
        (!u. u IN beal_wp_mux_noise D N P ==> beal_prof_radial (&0) (f u))
        ==> (beal_pc_world_sees W
               (beal_wp_mux_run_noises k v kappa D N P S tt Z R f) x <=>
             beal_pc_world_sees W
               (beal_wp_mux_run_noise_base D N P S tt Z R) x /\
             !i a (j:num).
                i IN D /\ a IN beal_wp_mux_piece P i /\ j < N + 1
                ==> beal_pc_world_has W
                      (beal_sm_view Z (beal_wp_mux_run_focus P i a)
                         Beal_shape_id (&0)
                         (f (ixpair i (ixpair (Ixn j) a))))
                      (beal_wp_mux_run_n_out D N P S tt Z R x i a j))`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_WP_MUX_RUN_SM) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_SM_SERIES) THEN
  MATCH_MP_TAC(TAUT
   `!c. (a ==> c) /\ (b ==> c) /\ (c ==> (a <=> b /\ d))
        ==> (a <=> b /\ d)`) THEN
  EXISTS_TAC
   `beal_pc_world (beal_sm_series (Z:beal_sm)) W /\
    beal_pc_val (beal_wp_mux_run_random D N P (R:beal_wp_mux_run))
      (x:beal_sm_value)` THEN
  REPEAT CONJ_TAC THENL
   [DISCH_TAC THEN
    SUBGOAL_THEN
     `beal_pc_read (beal_sm_series (Z:beal_sm))
        (beal_wp_mux_run_seed_env D N P (R:beal_wp_mux_run))
        (beal_wp_mux_run_noises (k:K ring) v kappa D N P S tt Z R f)`
     (fun th -> FIRST_ASSUM(MP_TAC o
        MATCH_MP BEAL_PC_READ_NORMAL_SEES o CONJ th))
    THENL
     [ASM_SMT_TAC[BEAL_WP_MUX_RUN_NOISES];
      ASM_SIMP_TAC[BEAL_WP_MUX_RUN_SEED_ENV_CARRIER; ETA_AX]];
    ASM_SMT_TAC[BEAL_WP_MUX_RUN_SEES_NOISE_BASE_FACTS];
    ALL_TAC] THEN
  ASM_SMT_TAC[BEAL_SENS_NOISES_SEES_NOISES_UNFOLD;
    BEAL_WP_MUX_RUN_SEES_NOISE_BASE; BEAL_WP_MUX_MEM_NOISE;
    BEAL_WP_MUX_RUN_EAR_IFF; TR_BASIC_IXPAIR]);;

(* Recover full individual noise readings by supplementing the mix with the  *)
(* complementary readings                                                    *)
let BEAL_WP_MUX_RUN_NOISE_RECOVER = prove
 (`!(k:K ring) v kappa A J D (N:num) P S tt (Z:beal_sm) (R:beal_wp_mux_run)
    W x.
        beal_wp_mux_run k v kappa A J D N P S tt Z R /\ FINITE D /\
        beal_pc_world_sees W
          (beal_wp_mux_run_noises k v kappa D N P S tt Z R
             (beal_wp_mux_run_extra_mode k v kappa N P S tt)) x /\
        (!i a. i IN D /\ a IN beal_wp_mux_piece P i
               ==> beal_pc_world_has W
                     (beal_sm_view Z (beal_wp_mux_run_focus P i a)
                        Beal_shape_id (&0)
                        (beal_wp_mux_run_full k v kappa N P S tt i a))
                     (beal_wp_mux_run_n_mix D N P S tt Z R x i))
        ==> beal_pc_world_sees W
              (beal_wp_mux_run_noises k v kappa D N P S tt Z R
                 (beal_wp_mux_run_win_mode k v kappa N P S tt)) x`,
  let sees_tac f rad =
    MP_TAC(ISPECL
     [`k:K ring`; `v:K->bool`; `kappa:real`; `A:beal_env`; `J:idx->bool`;
      `D:idx->bool`; `N:num`; `P:beal_wp_mux`; `S:beal_wp_mux_sched`;
      `tt:real`; `Z:beal_sm`; `R:beal_wp_mux_run`; `W:beal_sm_world`;
      `x:beal_sm_value`; f]
     BEAL_WP_MUX_RUN_SEES_NOISES) THEN
    ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
     [REPEAT STRIP_TAC THEN ASM_SIMP_TAC[rad]; ALL_TAC] in
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_WP_MUX_RUN_MUX) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_WP_MUX_RUN_SM) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_WP_MUX_RUN_OK) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_PROFILES_LAWS) THEN
  sees_tac
   `beal_wp_mux_run_extra_mode (k:K ring) v kappa N (P:beal_wp_mux) S tt`
   BEAL_WP_MUX_RUN_RADIAL_EXTRA THEN
  REWRITE_TAC[beal_wp_mux_run_extra_mode; TR_BASIC_IXPAIR;
              BEAL_WP_MUX_IXN_SELECT] THEN
  STRIP_TAC THEN
  sees_tac
   `beal_wp_mux_run_win_mode (k:K ring) v kappa N (P:beal_wp_mux) S tt`
   BEAL_WP_MUX_RUN_RADIAL_WIN THEN
  DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[beal_wp_mux_run_win_mode; TR_BASIC_IXPAIR] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ABBREV_TAC
   `c = beal_wp_mux_sched_curve (k:K ring) v kappa N (P:beal_wp_mux) S tt
                                i a` THEN
  SUBGOAL_THEN `beal_sens_curve_valid N c` ASSUME_TAC THENL
   [EXPAND_TAC "c" THEN ASM_SIMP_TAC[BEAL_WP_MUX_SCHED_OK_CURVE];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `beal_pc_world_has W
      (beal_sm_view (Z:beal_sm) (beal_wp_mux_run_focus (P:beal_wp_mux) i a)
         Beal_shape_id (&0) (beal_sens_curve_full c))
      (beal_wp_mux_run_n_block D N P S tt Z (R:beal_wp_mux_run)
         (x:beal_sm_value) i a)` ASSUME_TAC THENL
   [MP_TAC(ISPECL
     [`k:K ring`; `v:K->bool`; `kappa:real`; `Z:beal_sm`; `W:beal_sm_world`;
      `beal_cut_i (beal_wp_mux_run_focus (P:beal_wp_mux) i a)`;
      `beal_sm_view (Z:beal_sm) (beal_wp_mux_run_focus (P:beal_wp_mux) i a)
         Beal_shape_id (&0) (beal_sens_curve_full c)`;
      `beal_wp_mux_piece (P:beal_wp_mux) i`; `a:idx`;
      `\b:idx. beal_wp_mux_run_n_block D N (P:beal_wp_mux) S tt (Z:beal_sm)
                 (R:beal_wp_mux_run)
                 (x:beal_sm_value) i b`] BEAL_WP_MUX_RUN_HAS_OF_SUM) THEN
    ASM_SMT_TAC[BEAL_WP_MUX_PIECE_FINITE; BEAL_WP_MUX_RUN_N_BLOCK;
      beal_wp_mux_run_full; beal_wp_mux_run_n_mix; BEAL_WP_MUX_RUN_APART_BLOCK;
        BEAL_SM_VIEW_ID];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `beal_sens_curve_full c =
    (\r. max (beal_sens_curve_pay N c j r) (beal_sens_curve_comp N c j r))`
   (fun th -> GEN_REWRITE_TAC (RATOR_CONV o RAND_CONV o RAND_CONV) [th])
  THENL
   [REWRITE_TAC[FUN_EQ_THM; BEAL_SENS_CURVE_MAX_PAY_COMP]; ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:K ring`; `v:K->bool`; `kappa:real`; `Z:beal_sm`;
    `beal_wp_mux_run_focus (P:beal_wp_mux) i a`; `Beal_shape_id`; `&0`;
    `beal_sens_curve_pay N c j`; `beal_sens_curve_comp N c j`]
   BEAL_SM_VIEW_SUP) THEN
  ASM_SIMP_TAC[BEAL_SENS_CURVE_VALID_RADIAL_PAY;
               BEAL_SENS_CURVE_VALID_RADIAL_COMP] THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN REWRITE_TAC[BEAL_PC_WORLD_HAS_SUP] THEN
  CONJ_TAC THENL
   [ALL_TAC;
    ASM_SMT_TAC[]] THEN
  MP_TAC(ISPECL
   [`k:K ring`; `v:K->bool`; `kappa:real`; `Z:beal_sm`; `W:beal_sm_world`;
    `beal_cut_i (beal_wp_mux_run_focus (P:beal_wp_mux) i a)`;
    `beal_sm_view (Z:beal_sm) (beal_wp_mux_run_focus (P:beal_wp_mux) i a)
       Beal_shape_id (&0) (beal_sens_curve_pay N c j)`;
    `{j:num | j < N + 1}`; `j:num`;
    `\j:num. beal_wp_mux_run_n_out D N (P:beal_wp_mux) S tt (Z:beal_sm)
               (R:beal_wp_mux_run)
               (x:beal_sm_value) i a j`] BEAL_WP_MUX_RUN_HAS_OF_SUM) THEN
  REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
  ASM_SIMP_TAC[FINITE_NUMSEG_LT; IN_ELIM_THM;
                  GSYM BEAL_WP_MUX_RUN_N_BLOCK_EQ; BEAL_SM_VIEW_ID] THEN
  ASM_SMT_TAC[BEAL_WP_MUX_RUN_N_OUT; BEAL_PC_WORLD_HAS_MONO; BEAL_SM_VIEW_MONO;
    BEAL_SENS_CURVE_VALID_RADIAL_PAY; BEAL_SENS_CURVE_VALID_RADIAL_FULL;
    BEAL_SENS_CURVE_PAY_LE_FULL; BEAL_SENS_CURVE_VALID_RADIAL_COMP;
    BEAL_SENS_CURVE_PAY_LE_COMP]);;

type_invention_error := false;;
