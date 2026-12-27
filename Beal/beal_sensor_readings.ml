(* ========================================================================= *)
(* The readings for the sensor argument, in a concrete run of the sensor     *)
(* rig at zoom: the base (the rig taps), one reading per sensor through the  *)
(* full profile, written in sector pieces, and readings on individual        *)
(* inputs through other profiles, for comparison.                            *)
(*                                                                           *)
(* The constants. The arguments are, of the list k v kappa A J D N P S tt    *)
(* Z R, those that the definition needs, in this order                       *)
(* (Beal/beal_sensor_bracket.ml), then the arguments of its own.             *)
(* z:beal_sm_iota is the total index, y:I the outer index.                   *)
(*  The sets of assignments and the families of environments:                *)
(*   beal_wp_mux_run_random D N P R z    assignments of all noise variables  *)
(*   beal_wp_mux_run_data A J D N P R z  assignments of all variables        *)
(*   beal_wp_mux_run_atom R u z                                              *)
(*   beal_wp_mux_run_page_env A J z                                          *)
(*   beal_wp_mux_run_seed_env D N P R z                                      *)
(*   beal_wp_mux_run_env A J D N P R z                                       *)
(*   beal_wp_mux_run_focus P i a : beal_cut                                  *)
(*                                       the focus for a piece               *)
(*  The sum to be transmitted:                                               *)
(*   beal_wp_mux_run_gauge P S tt Z i y  the factor divided out of each      *)
(*                                       sensor polynomial                   *)
(*   beal_wp_mux_run_phase P S tt Z R i t y                                  *)
(*   beal_wp_mux_run_sig_coeff P S tt Z R i j z                              *)
(*   beal_wp_mux_run_sig P Z R i z x     the signal on one page              *)
(*   beal_wp_mux_run_noise_coeff P S tt Z R i j a z                          *)
(*   beal_wp_mux_run_noise Z R z x       the noise from one letter           *)
(*   beal_wp_mux_run_sig_mix J N P S tt Z R i z x                            *)
(*   beal_wp_mux_run_noise_mix D N P S tt Z R i a z x                        *)
(*   beal_wp_mux_run_mix J D N P S tt Z R i z x                              *)
(*  Pages:                                                                   *)
(*   beal_wp_mux_run_bare A P Z R s                                          *)
(*   beal_wp_mux_run_page_read A D N P Z R f s                               *)
(*                                       the collection on a page, before    *)
(*                                       raising                             *)
(*   beal_wp_mux_run_page_base A J P S tt Z R                                *)
(*                                       the shifted bare readings           *)
(*   beal_wp_mux_run_pages k v kappa A J D N P S tt Z R lower                *)
(*                                       the pages to bracket                *)
(*  Noise readings:                                                          *)
(*   beal_wp_mux_run_ear k v kappa N P S tt u f                              *)
(*                                       the profile heard on a particular   *)
(*                                       noise input when requesting a given *)
(*                                       output profile                      *)
(*   beal_wp_mux_run_noise_read k v kappa N P S tt Z R u f                   *)
(*   beal_wp_mux_run_noise_base D N P S tt Z R                               *)
(*   beal_wp_mux_run_noises k v kappa D N P S tt Z R f                       *)
(*   beal_wp_mux_run_extra_mode k v kappa N P S tt u                         *)
(*   beal_wp_mux_run_win_mode k v kappa N P S tt u                           *)
(*  Combined readings:                                                       *)
(*   beal_wp_mux_run_base A J D N P S tt Z R                                 *)
(*   beal_wp_mux_run_send A J D N P S tt Z R i f                             *)
(*                                       one sensor, sending the given       *)
(*                                       profiles                            *)
(*   beal_wp_mux_run_transcript A J D N P S tt Z R f                         *)
(*   beal_wp_mux_run_full k v kappa N P S tt i a                             *)
(*   beal_wp_mux_run_cap k v kappa N P S tt i a                              *)
(*   beal_wp_mux_run_padded k v kappa A J D N P S tt Z R                     *)
(*                                       the full transcript plus            *)
(*                                       complementary readings (excluding   *)
(*                                       the paying pieces)                  *)
(*   beal_wp_mux_run_side k v kappa A J D N P S tt Z R                       *)
(*                                       side information on pages: the full *)
(*                                       profile on the signal mix           *)
(* Theorems: the unfoldings of the families (BEAL_WP_MUX_RUN_ATOM_APPLY,     *)
(* _ENV_APPLY, _ENV_RIG, _NOISE_LAMBDA);                                     *)
(* their carriers (_PAGE_ENV_CARRIER, _SEED_ENV_CARRIER, _ENV_CARRIER) and   *)
(* that they are families of finite nonempty environments (_ATOM_ENVS,       *)
(* _PAGE_ENV_ENVS, _SEED_ENV_ENVS, _ENV_ENVS); the cut of a piece (_FOCUS);  *)
(* the typing of the values (_GAUGE, _PHASE, _SIG_COEFF, _SIG,               *)
(* _NOISE_COEFF, _NOISE, _SIG_MIX, _NOISE_MIX, _MIX: elements of the arena,  *)
(* resp. of the stage rings); the typing of the twelve readings (_BARE,      *)
(* _PAGE_READ, _PAGE_BASE, _PAGES, _NOISE_READ, _NOISE_BASE, _NOISES,        *)
(* _BASE, _SEND, _TRANSCRIPT, _PADDED, _SIDE: each is a reading of           *)
(* beal_sm_series Z on its family; proved from the public typing laws of     *)
(* the probe calculus and of Beal/beal_probe_calculus_tuples.ml).            *)
(*                                                                           *)
(* Encoding (that of Beal/beal_sensor_bracket.ml for schedules and runs, of  *)
(* Beal/beal_sensor_power_sensors.ml for the codes of pieces, terms, noise   *)
(* symbols and assignments).                                                 *)
(* - The indices: a sensor i:idx in D, a slot j:num (j < N or j < N + 1), a  *)
(*   sheet s:idx in J, a piece a:idx in beal_wp_mux_piece P i, a noise       *)
(*   symbol u:idx in beal_wp_mux_noise D N P with the sensor ixfst u, the    *)
(*   slot @j. ixfst (ixsnd u) = Ixn j and the piece ixsnd (ixsnd u) (the     *)
(*   decoding of Beal/beal_sensor_power_sensors.ml), a term t:idx; the       *)
(*   terms are the codes ixpair (Ixn j) ixnone and                           *)
(*   ixpair (Ixn j) (ixsome a).                                              *)
(* - beal_wp_mux_run_random and beal_wp_mux_run_data are sets of codes,      *)
(*   ixpi Noise (\u. beal_bose_seed b) and beal_wp_mux_assign A J D N P b    *)
(*   (here and below Noise is beal_wp_mux_noise D N P and b is               *)
(*   beal_wp_mux_run_b R (FST z)); an assignment of the sheets is a code x   *)
(*   with the components ixapp J x s; an element x of beal_wp_mux_run_data   *)
(*   has the parts ixfst x, ixsnd x, and the value of ixsnd x at the noise   *)
(*   symbol of i, j, a is                                                    *)
(*   ixapp Noise (ixsnd x) (ixpair i (ixpair (Ixn j) a)).                    *)
(* - The families of environments are functions of the total index: the      *)
(*   constants are defined as lambda terms \z:beal_sm_iota. .. so that after *)
(*   unfolding they have the forms that the laws of beal_pc_read_pi and      *)
(*   beal_pc_read_prod (Beal/beal_probe_calculus_tuples.ml) produce:         *)
(*     beal_wp_mux_run_page_env A J = \z. beal_cone_env_pi J (\s. A)         *)
(*     beal_wp_mux_run_seed_env D N P R =                                    *)
(*       \z. beal_cone_env_pi Noise (\u. beal_wp_mux_run_atom R u z)         *)
(*     beal_wp_mux_run_env A J D N P R = \z. beal_cone_env_prod of the two   *)
(*       at z, which is beal_wp_mux_rig_env A J D N P b                      *)
(*       (BEAL_WP_MUX_RUN_ENV_RIG: the environment of a run is the           *)
(*       environment of its rig)                                             *)
(*     beal_wp_mux_run_atom R u = \z. beal_cone_env_atom                     *)
(*       (beal_wp_mux_piece_val (ixsnd (ixsnd u))) (beal_bose_seed b), the   *)
(*       family of BEAL_SM_WIN_SEED (Beal/beal_sensor_seed.ml)               *)
(*   The family of the readings on a page has no constant: it is the         *)
(*   constant family \z. A of the readings of                                *)
(*   Beal/beal_window_price_read.ml and Beal/beal_sensor_read.ml.            *)
(* - The arena is the field beal_sm_ring Z (division is ring_div); the       *)
(*   stage ring at z is beal_sm_r Z z (sums are ring_sum over the sets of    *)
(*   slots and of pieces), with the maps beal_sm_red, beal_sm_glob into it;  *)
(*   beal_cone_pm_scl is that of the laboratory                              *)
(*   beal_lm_pm (beal_sm_lab Z y).                                           *)
(* - The readings: tuples and products are beal_pc_read_pi,                  *)
(*   beal_pc_read_prod; raise, right, sup, bottom and finite sups are        *)
(*   beal_pc_read_raise, beal_pc_read_right, beal_pc_read_sup,               *)
(*   beal_pc_read_bot, beal_pc_read_fsup; the reading of a probe is          *)
(*   beal_pc_probe_read; the windows beal_sm_view Z c Beal_shape_id (&0) f   *)
(*   and beal_sm_win Z si Beal_shape_id (&0) f are probes on the family      *)
(*   \z. ring_additive_group (beal_sm_r Z z). The families of profiles are   *)
(*   functions of codes (idx->num->real->real, idx->real->real,              *)
(*   idx->idx->real->real).                                                  *)
(* - beal_wp_mux_run_noise is the map of BEAL_SM_WIN_SEED:                   *)
(*   BEAL_WP_MUX_RUN_NOISE_LAMBDA gives the lambda form.                     *)
(* Inputs: Beal/beal_sensor_bracket.ml, Beal/beal_probe_calculus_tuples.ml   *)
(* (beal_pc_read_pi, beal_pc_read_prod), Beal/beal_profile_rules.ml          *)
(* (through it beal_sm_win and beal_sm_view of                               *)
(* Beal/beal_profile_definitions.ml); beal_cone_pm_scl of                    *)
(* Beal/beal_degree_power_a.ml (through Beal/beal_power_price_cost.ml).      *)
(* Arithmetic priority: real. Every index binder is annotated (j:num).       *)
(* ========================================================================= *)
(* Pruned for this repository: 66 of the 68 theorems of this file are kept.  *)

type_invention_error := false;;
needs "Beal/pbeal_prelude.ml";;
needs "Beal/beal_prelude.ml";;
needs "Beal/beal_sensor_bracket.ml";;
needs "Beal/beal_probe_calculus_tuples.ml";;
needs "Beal/beal_profile_rules.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* The sets of assignments and the families of environments.                 *)
(* ------------------------------------------------------------------------- *)

(* The assignments of all noise variables *)
let beal_wp_mux_run_random = new_definition
 `beal_wp_mux_run_random (D:idx->bool) (N:num) (P:beal_wp_mux)
                         (R:beal_wp_mux_run) =
    \z:beal_sm_iota.
       ixpi (beal_wp_mux_noise D N P)
            (\u:idx. beal_bose_seed (beal_wp_mux_run_b R (FST z)))`;;

(* The assignments of all variables *)
let beal_wp_mux_run_data = new_definition
 `beal_wp_mux_run_data (A:beal_env) (J:idx->bool) (D:idx->bool) (N:num)
                       (P:beal_wp_mux) (R:beal_wp_mux_run) =
    \z:beal_sm_iota.
       beal_wp_mux_assign A J D N P (beal_wp_mux_run_b R (FST z))`;;

let beal_wp_mux_run_atom = new_definition
 `beal_wp_mux_run_atom (R:beal_wp_mux_run) (u:idx) =
    \z:beal_sm_iota.
       beal_cone_env_atom (beal_wp_mux_piece_val (ixsnd (ixsnd u)))
                          (beal_bose_seed (beal_wp_mux_run_b R (FST z)))`;;

let BEAL_WP_MUX_RUN_ATOM_APPLY = prove
 (`!(R:beal_wp_mux_run) u z.
        beal_wp_mux_run_atom R u z =
        beal_cone_env_atom (beal_wp_mux_piece_val (ixsnd (ixsnd u)))
                           (beal_bose_seed (beal_wp_mux_run_b R (FST z)))`,
  REWRITE_TAC[beal_wp_mux_run_atom]);;

let beal_wp_mux_run_page_env = new_definition
 `beal_wp_mux_run_page_env (A:beal_env) (J:idx->bool) =
    \z:beal_sm_iota. beal_cone_env_pi J (\s:idx. A)`;;

let beal_wp_mux_run_seed_env = new_definition
 `beal_wp_mux_run_seed_env (D:idx->bool) (N:num) (P:beal_wp_mux)
                           (R:beal_wp_mux_run) =
    \z:beal_sm_iota.
       beal_cone_env_pi (beal_wp_mux_noise D N P)
                        (\u. beal_wp_mux_run_atom R u z)`;;

let beal_wp_mux_run_env = new_definition
 `beal_wp_mux_run_env (A:beal_env) (J:idx->bool) (D:idx->bool) (N:num)
                      (P:beal_wp_mux) (R:beal_wp_mux_run) =
    \z:beal_sm_iota.
       beal_cone_env_prod (beal_wp_mux_run_page_env A J z)
                          (beal_wp_mux_run_seed_env D N P R z)`;;

let BEAL_WP_MUX_RUN_ENV_APPLY = prove
 (`!A J D (N:num) (P:beal_wp_mux) (R:beal_wp_mux_run) z.
        beal_wp_mux_run_env A J D N P R z =
        beal_cone_env_prod (beal_wp_mux_run_page_env A J z)
                           (beal_wp_mux_run_seed_env D N P R z)`,
  REWRITE_TAC[beal_wp_mux_run_env]);;

(* The environment of a run is the environment of its rig *)
let BEAL_WP_MUX_RUN_ENV_RIG = prove
 (`!A J D (N:num) (P:beal_wp_mux) (R:beal_wp_mux_run) z.
        beal_wp_mux_run_env A J D N P R z =
        beal_wp_mux_rig_env A J D N P (beal_wp_mux_run_b R (FST z))`,
  REWRITE_TAC[beal_wp_mux_run_env; beal_wp_mux_run_page_env;
              beal_wp_mux_run_seed_env; beal_wp_mux_run_atom;
              beal_wp_mux_rig_env]);;

(* Two tactics of the proofs of this file: the series of the scaled model,   *)
(* and the witnesses k, v, kappa of a typing statement                       *)
let beal_wp_mux_run_kvk_tac =
  MAP_EVERY EXISTS_TAC [`k:K ring`; `v:K->bool`; `kappa:real`];;

let beal_wp_mux_run_series_tac =
  MATCH_MP_TAC BEAL_SM_SERIES THEN beal_wp_mux_run_kvk_tac THEN
  ASM_REWRITE_TAC[];;

(* The carriers of the families of pages and of seeds *)
let BEAL_WP_MUX_RUN_PAGE_ENV_CARRIER = prove
 (`!A J (z:beal_sm_iota).
        FINITE J
        ==> beal_cone_env_carrier (beal_wp_mux_run_page_env A J z) =
            ixpi J (\s:idx. beal_cone_env_carrier A)`,
  SIMP_TAC[beal_wp_mux_run_page_env; BEAL_CONE_ENV_PI]);;

let BEAL_WP_MUX_RUN_SEED_ENV_CARRIER = prove
 (`!D (N:num) (P:beal_wp_mux) (R:beal_wp_mux_run) z.
        FINITE D
        ==> beal_cone_env_carrier (beal_wp_mux_run_seed_env D N P R z) =
            beal_wp_mux_run_random D N P R z`,
  SIMP_TAC[beal_wp_mux_run_seed_env; beal_wp_mux_run_random;
           BEAL_CONE_ENV_PI; BEAL_WP_MUX_NOISE_FINITE;
           beal_wp_mux_run_atom; BEAL_CONE_ENV_ATOM]);;

(* The families are families of finite nonempty environments *)
let BEAL_WP_MUX_RUN_ATOM_ENVS = prove
 (`!(R:beal_wp_mux_run) u. beal_pc_envs (beal_wp_mux_run_atom R u)`,
  REWRITE_TAC[beal_pc_envs; beal_wp_mux_run_atom; BEAL_CONE_ENV_ATOM;
              BEAL_BOSE_SEED_FINITE; BEAL_BOSE_SEED_NONEMPTY]);;

let BEAL_WP_MUX_RUN_PAGE_ENV_ENVS = prove
 (`!A J.
        FINITE (beal_cone_env_carrier A) /\ ~(beal_cone_env_carrier A = {}) /\
        FINITE J
        ==> beal_pc_envs
              (beal_wp_mux_run_page_env A J:beal_sm_iota->beal_env)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[beal_pc_envs] THEN
  X_GEN_TAC `z:beal_sm_iota` THEN
  ASM_SIMP_TAC[BEAL_WP_MUX_RUN_PAGE_ENV_CARRIER] THEN CONJ_TAC THENL
   [MATCH_MP_TAC TR_BASIC_FINITE_IXPI THEN ASM_REWRITE_TAC[];
    UNDISCH_TAC `~(beal_cone_env_carrier A = {})` THEN
    REWRITE_TAC[GSYM MEMBER_NOT_EMPTY; ixpi; IN_ELIM_THM] THEN
    DISCH_THEN(X_CHOOSE_TAC `x0:idx`) THEN
    EXISTS_TAC `ixfun (J:idx->bool) (\s:idx. x0:idx)` THEN
    EXISTS_TAC `\s:idx. x0:idx` THEN ASM_REWRITE_TAC[]]);;

let BEAL_WP_MUX_RUN_SEED_ENV_ENVS = prove
 (`!D (N:num) (P:beal_wp_mux) (R:beal_wp_mux_run).
        FINITE D ==> beal_pc_envs (beal_wp_mux_run_seed_env D N P R)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[beal_pc_envs] THEN
  X_GEN_TAC `z:beal_sm_iota` THEN
  ASM_SIMP_TAC[BEAL_WP_MUX_RUN_SEED_ENV_CARRIER; beal_wp_mux_run_random] THEN CONJ_TAC THENL
   [ASM_SIMP_TAC[TR_BASIC_FINITE_IXPI; BEAL_WP_MUX_NOISE_FINITE; BEAL_BOSE_SEED_FINITE];
    MP_TAC(SPEC `beal_wp_mux_run_b (R:beal_wp_mux_run) (FST (z:beal_sm_iota))`
      BEAL_BOSE_SEED_NONEMPTY) THEN
    REWRITE_TAC[GSYM MEMBER_NOT_EMPTY; ixpi; IN_ELIM_THM] THEN
    DISCH_THEN(X_CHOOSE_TAC `y0:idx`) THEN
    EXISTS_TAC `ixfun (beal_wp_mux_noise D N (P:beal_wp_mux))
                      (\u:idx. y0:idx)` THEN
    EXISTS_TAC `\u:idx. y0:idx` THEN ASM_REWRITE_TAC[]]);;

let BEAL_WP_MUX_RUN_ENV_CARRIER = prove
 (`!A J D (N:num) (P:beal_wp_mux) (R:beal_wp_mux_run) z.
        FINITE J /\ FINITE D
        ==> beal_cone_env_carrier (beal_wp_mux_run_env A J D N P R z) =
            beal_wp_mux_run_data A J D N P R z`,
  ASM_SIMP_TAC[BEAL_WP_MUX_RUN_ENV_RIG; BEAL_WP_MUX_RIG_ENV_CARRIER; beal_wp_mux_run_data]);;

let BEAL_WP_MUX_RUN_ENV_ENVS = prove
 (`!A J D (N:num) (P:beal_wp_mux) (R:beal_wp_mux_run).
        FINITE (beal_cone_env_carrier A) /\ ~(beal_cone_env_carrier A = {}) /\
        FINITE J /\ FINITE D
        ==> beal_pc_envs (beal_wp_mux_run_env A J D N P R)`,
  ASM_SIMP_TAC[beal_pc_envs; BEAL_WP_MUX_RUN_ENV_CARRIER; beal_wp_mux_run_data;
    BEAL_WP_MUX_ASSIGN_FINITE; BEAL_WP_MUX_ASSIGN_NONEMPTY]);;

(* The focus for a piece *)
let beal_wp_mux_run_focus = new_definition
 `beal_wp_mux_run_focus (P:beal_wp_mux) (i:idx) (a:idx) =
    beal_cut_mk (beal_cut_i (beal_wp_win_cut (beal_wp_mux_win P i)))
                (beal_wp_mux_piece_val a)`;;

(* The two sectors of the focus of a piece *)
let BEAL_WP_MUX_RUN_FOCUS = prove
 (`!(P:beal_wp_mux) i a.
        a IN beal_wp_mux_piece P i
        ==> beal_cut_i (beal_wp_mux_run_focus P i a) =
            beal_wp_mux_sector P i /\
            beal_cut_j (beal_wp_mux_run_focus P i a) =
            beal_wp_mux_piece_val a`,
  ASM_SMT_TAC[beal_wp_mux_run_focus; beal_wp_mux_sector; BEAL_CUT_MK; BEAL_WP_MUX_PIECE_LE]);;

(* ------------------------------------------------------------------------- *)
(* The sum to be transmitted.                                                *)
(* ------------------------------------------------------------------------- *)

(* The factor divided out of each sensor polynomial *)
let beal_wp_mux_run_gauge = new_definition
 `beal_wp_mux_run_gauge (P:beal_wp_mux) (S:beal_wp_mux_sched) (tt:real)
                        (Z:beal_sm) (i:idx) (y:I) =
    beal_cone_pm_scl (beal_lm_pm (beal_sm_lab Z y))
      (beal_wp_mux_floor_score P (beal_wp_mux_sched_h S) tt i /
       beal_sm_b Z y)`;;

let beal_wp_mux_run_phase = new_definition
 `beal_wp_mux_run_phase (P:beal_wp_mux) (S:beal_wp_mux_sched) (tt:real)
                        (Z:beal_sm) (R:beal_wp_mux_run) (i:idx) (t:idx)
                        (y:I) =
    ring_div (beal_sm_ring Z) (beal_wp_mux_run_z R y i t)
             (beal_wp_mux_run_gauge P S tt Z i y)`;;

let beal_wp_mux_run_sig_coeff = new_definition
 `beal_wp_mux_run_sig_coeff (P:beal_wp_mux) (S:beal_wp_mux_sched) (tt:real)
                            (Z:beal_sm) (R:beal_wp_mux_run) (i:idx) (j:num)
                            (z:beal_sm_iota) =
    beal_sm_red Z z
      (beal_wp_mux_run_phase P S tt Z R i (ixpair (Ixn j) ixnone) (FST z))`;;

(* The signal on one page *)
let beal_wp_mux_run_sig = new_definition
 `beal_wp_mux_run_sig (P:beal_wp_mux) (Z:beal_sm) (R:beal_wp_mux_run)
                      (i:idx) (z:beal_sm_iota) (x:idx) =
    if beal_wp_mux_run_live R
    then beal_sm_glob Z z (beal_wp_win_x (beal_wp_mux_win P i) x)
    else ring_0 (beal_sm_r Z z)`;;

let beal_wp_mux_run_noise_coeff = new_definition
 `beal_wp_mux_run_noise_coeff (P:beal_wp_mux) (S:beal_wp_mux_sched)
                              (tt:real) (Z:beal_sm) (R:beal_wp_mux_run)
                              (i:idx) (j:num) (a:idx) (z:beal_sm_iota) =
    ring_mul (beal_sm_r Z z)
      (beal_sm_red Z z
         (beal_wp_mux_run_phase P S tt Z R i (ixpair (Ixn j) (ixsome a))
                                (FST z)))
      (beal_sm_glob Z z (beal_wp_win_d (beal_wp_mux_win P i)))`;;

(* The noise from one letter *)
let beal_wp_mux_run_noise = new_definition
 `beal_wp_mux_run_noise (Z:beal_sm) (R:beal_wp_mux_run) (z:beal_sm_iota)
                        (x:idx) =
    beal_sm_red Z z
      (beal_wp_mux_run_sigma R
         (beal_bose_seed_value (beal_wp_mux_run_f R)
                               (beal_wp_mux_run_b R (FST z)) x))`;;

(* The map of the noise readings as a lambda term: the map of                *)
(* BEAL_SM_WIN_SEED at sg = beal_wp_mux_run_sigma R,                         *)
(* ka = beal_wp_mux_run_f R, b = beal_wp_mux_run_b R                         *)
let BEAL_WP_MUX_RUN_NOISE_LAMBDA = prove
 (`!(Z:beal_sm) (R:beal_wp_mux_run).
        beal_wp_mux_run_noise Z R =
        (\z x. beal_sm_red Z z
                 (beal_wp_mux_run_sigma R
                    (beal_bose_seed_value (beal_wp_mux_run_f R)
                                          (beal_wp_mux_run_b R (FST z)) x)))`,
  REWRITE_TAC[FUN_EQ_THM; beal_wp_mux_run_noise]);;

let beal_wp_mux_run_sig_mix = new_definition
 `beal_wp_mux_run_sig_mix (J:idx->bool) (N:num) (P:beal_wp_mux)
                          (S:beal_wp_mux_sched) (tt:real) (Z:beal_sm)
                          (R:beal_wp_mux_run) (i:idx) (z:beal_sm_iota)
                          (x:idx) =
    ring_sum (beal_sm_r Z z) {j:num | j < N}
      (\j. ring_mul (beal_sm_r Z z)
             (beal_wp_mux_run_sig_coeff P S tt Z R i j z)
             (beal_wp_mux_run_sig P Z R i z
                (ixapp J x (beal_wp_mux_page P i j))))`;;

let beal_wp_mux_run_noise_mix = new_definition
 `beal_wp_mux_run_noise_mix (D:idx->bool) (N:num) (P:beal_wp_mux)
                            (S:beal_wp_mux_sched) (tt:real) (Z:beal_sm)
                            (R:beal_wp_mux_run) (i:idx) (a:idx)
                            (z:beal_sm_iota) (x:idx) =
    ring_sum (beal_sm_r Z z) {j:num | j < N + 1}
      (\j. ring_mul (beal_sm_r Z z)
             (beal_wp_mux_run_noise_coeff P S tt Z R i j a z)
             (beal_wp_mux_run_noise Z R z
                (ixapp (beal_wp_mux_noise D N P) x
                       (ixpair i (ixpair (Ixn j) a)))))`;;

let beal_wp_mux_run_mix = new_definition
 `beal_wp_mux_run_mix (J:idx->bool) (D:idx->bool) (N:num) (P:beal_wp_mux)
                      (S:beal_wp_mux_sched) (tt:real) (Z:beal_sm)
                      (R:beal_wp_mux_run) (i:idx) (z:beal_sm_iota) (x:idx) =
    ring_add (beal_sm_r Z z)
      (beal_wp_mux_run_sig_mix J N P S tt Z R i z (ixfst x))
      (ring_sum (beal_sm_r Z z) (beal_wp_mux_piece P i)
         (\a. beal_wp_mux_run_noise_mix D N P S tt Z R i a z (ixsnd x)))`;;

(* The typing of the values: elements of the arena, resp. of the stage rings *)
let BEAL_WP_MUX_RUN_GAUGE = prove
 (`!(k:K ring) v kappa (P:beal_wp_mux) S tt (Z:beal_sm) i y.
        beal_sm_scaled_model k v kappa Z
        ==> beal_wp_mux_run_gauge P S tt Z i y IN
            ring_carrier (beal_sm_ring Z)`,
  ASM_SMT_TAC[beal_wp_mux_run_gauge; BEAL_SM_LAB_RING; BEAL_CONE_PM_SCL; BEAL_SM_LAB;
    BEAL_LM_PM]);;

let BEAL_WP_MUX_RUN_PHASE = prove
 (`!(k:K ring) v kappa A J D (N:num) P S tt (Z:beal_sm) (R:beal_wp_mux_run)
    i t y.
        beal_wp_mux_run k v kappa A J D N P S tt Z R /\
        i IN D /\ t IN beal_wp_mux_term N P i
        ==> beal_wp_mux_run_phase P S tt Z R i t y IN
            ring_carrier (beal_sm_ring Z)`,
  ASM_SMT_TAC[beal_wp_mux_run_phase; RING_DIV; BEAL_WP_MUX_RUN_Z; BEAL_WP_MUX_RUN_GAUGE;
    BEAL_WP_MUX_RUN_SM]);;

let BEAL_WP_MUX_RUN_SIG_COEFF = prove
 (`!(k:K ring) v kappa (P:beal_wp_mux) S tt (Z:beal_sm) (R:beal_wp_mux_run)
    i (j:num) z.
        beal_sm_scaled_model k v kappa Z
        ==> beal_wp_mux_run_sig_coeff P S tt Z R i j z IN
            ring_carrier (beal_sm_r Z z)`,
  REWRITE_TAC[beal_wp_mux_run_sig_coeff] THEN MESON_TAC[BEAL_SM_RED]);;

let BEAL_WP_MUX_RUN_SIG = prove
 (`!(k:K ring) v kappa A J D (N:num) P (Z:beal_sm) (R:beal_wp_mux_run) i z x.
        beal_sm_scaled_model k v kappa Z /\ beal_wp_mux k A J D N P /\
        i IN D /\ x IN beal_cone_env_carrier A
        ==> beal_wp_mux_run_sig P Z R i z x IN ring_carrier (beal_sm_r Z z)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[beal_wp_mux_run_sig] THEN
  COND_CASES_TAC THEN REWRITE_TAC[RING_0] THEN
  FIRST_ASSUM(MP_TAC o SPEC `z:beal_sm_iota` o MATCH_MP BEAL_SM_GLOB) THEN
  REWRITE_TAC[ring_homomorphism; SUBSET; FORALL_IN_IMAGE] THEN
  ASM_SMT_TAC[BEAL_WP_MUX_WIN; BEAL_WP_WIN_X_INTEGER]);;

let BEAL_WP_MUX_RUN_NOISE_COEFF = prove
 (`!(k:K ring) v kappa A J D (N:num) P S tt (Z:beal_sm) (R:beal_wp_mux_run)
    i (j:num) a z.
        beal_sm_scaled_model k v kappa Z /\ beal_wp_mux k A J D N P /\ i IN D
        ==> beal_wp_mux_run_noise_coeff P S tt Z R i j a z IN
            ring_carrier (beal_sm_r Z z)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[beal_wp_mux_run_noise_coeff] THEN
  MATCH_MP_TAC RING_MUL THEN CONJ_TAC THENL
   [ASM_SMT_TAC[BEAL_SM_RED]; ALL_TAC] THEN
  FIRST_ASSUM(MP_TAC o SPEC `z:beal_sm_iota` o MATCH_MP BEAL_SM_GLOB) THEN
  REWRITE_TAC[ring_homomorphism; SUBSET; FORALL_IN_IMAGE] THEN
  ASM_SMT_TAC[BEAL_WP_MUX_WIN; BEAL_WP_WIN_D_INTEGER]);;

let BEAL_WP_MUX_RUN_NOISE = prove
 (`!(k:K ring) v kappa (Z:beal_sm) (R:beal_wp_mux_run) z x.
        beal_sm_scaled_model k v kappa Z
        ==> beal_wp_mux_run_noise Z R z x IN ring_carrier (beal_sm_r Z z)`,
  REWRITE_TAC[beal_wp_mux_run_noise] THEN MESON_TAC[BEAL_SM_RED]);;

let BEAL_WP_MUX_RUN_SIG_MIX = prove
 (`!J (N:num) (P:beal_wp_mux) S tt (Z:beal_sm) (R:beal_wp_mux_run) i z x.
        beal_wp_mux_run_sig_mix J N P S tt Z R i z x IN
        ring_carrier (beal_sm_r Z z)`,
  REWRITE_TAC[beal_wp_mux_run_sig_mix; RING_SUM]);;

let BEAL_WP_MUX_RUN_NOISE_MIX = prove
 (`!D (N:num) (P:beal_wp_mux) S tt (Z:beal_sm) (R:beal_wp_mux_run) i a z x.
        beal_wp_mux_run_noise_mix D N P S tt Z R i a z x IN
        ring_carrier (beal_sm_r Z z)`,
  REWRITE_TAC[beal_wp_mux_run_noise_mix; RING_SUM]);;

let BEAL_WP_MUX_RUN_MIX = prove
 (`!J D (N:num) (P:beal_wp_mux) S tt (Z:beal_sm) (R:beal_wp_mux_run) i z x.
        beal_wp_mux_run_mix J D N P S tt Z R i z x IN
        ring_carrier (beal_sm_r Z z)`,
  ASM_SMT_TAC[beal_wp_mux_run_mix; RING_ADD; BEAL_WP_MUX_RUN_SIG_MIX; RING_SUM]);;

(* ------------------------------------------------------------------------- *)
(* Pages.                                                                    *)
(* ------------------------------------------------------------------------- *)

let beal_wp_mux_run_bare = new_definition
 `beal_wp_mux_run_bare (A:beal_env) (P:beal_wp_mux) (Z:beal_sm)
                       (R:beal_wp_mux_run) (s:idx) =
    beal_wp_tap_list_read (beal_sm_series Z) A
      (if beal_wp_mux_run_live R then beal_wp_mux_tap P s
       else beal_wp_tap_list_zero)`;;

(* The collection on a page, before raising *)
let beal_wp_mux_run_page_read = new_definition
 `beal_wp_mux_run_page_read (A:beal_env) (D:idx->bool) (N:num)
                            (P:beal_wp_mux) (Z:beal_sm) (R:beal_wp_mux_run)
                            (f:idx->num->real->real) (s:idx) =
    beal_pc_read_sup (beal_wp_mux_run_bare A P Z R s)
      (beal_pc_read_fsup (beal_sm_series Z) (\z:beal_sm_iota. A) D
         (\i. beal_pc_read_fsup (beal_sm_series Z) (\z:beal_sm_iota. A)
                {j:num | j < N}
                (\j. if beal_wp_mux_page P i j = s
                     then beal_pc_probe_read (beal_sm_series Z)
                            (beal_cut_i (beal_wp_win_cut (beal_wp_mux_win P i)))
                            (\z. ring_additive_group (beal_sm_r Z z))
                            (\z:beal_sm_iota. A)
                            (beal_sm_view Z
                               (beal_wp_win_cut (beal_wp_mux_win P i))
                               Beal_shape_id (&0) (f i j))
                            (beal_wp_mux_run_sig P Z R i)
                     else beal_pc_read_bot (beal_sm_series Z)
                                           (\z:beal_sm_iota. A))))`;;

(* The shifted bare readings *)
let beal_wp_mux_run_page_base = new_definition
 `beal_wp_mux_run_page_base (A:beal_env) (J:idx->bool) (P:beal_wp_mux)
                            (S:beal_wp_mux_sched) (tt:real) (Z:beal_sm)
                            (R:beal_wp_mux_run) =
    beal_pc_read_pi (beal_sm_series Z) J (\s:idx. \z:beal_sm_iota. A)
      (\s. beal_pc_read_raise (beal_sm_series Z) (\z:beal_sm_iota. A)
             (beal_wp_mux_run_bare A P Z R s)
             (beal_wp_mux_sched_raise_by P S tt s))`;;

(* The pages to bracket *)
let beal_wp_mux_run_pages = new_definition
 `beal_wp_mux_run_pages (k:K ring) (v:K->bool) (kappa:real) (A:beal_env)
                        (J:idx->bool) (D:idx->bool) (N:num) (P:beal_wp_mux)
                        (S:beal_wp_mux_sched) (tt:real) (Z:beal_sm)
                        (R:beal_wp_mux_run) (lower:bool) =
    beal_pc_read_pi (beal_sm_series Z) J (\s:idx. \z:beal_sm_iota. A)
      (\s. beal_pc_read_raise (beal_sm_series Z) (\z:beal_sm_iota. A)
             (beal_wp_mux_run_page_read A D N P Z R
                (beal_wp_mux_sched_depth k v kappa N P S tt lower) s)
             (beal_wp_mux_sched_raise_by P S tt s))`;;

(* ------------------------------------------------------------------------- *)
(* Noise readings.                                                           *)
(* ------------------------------------------------------------------------- *)

(* The profile heard on a particular noise input when requesting a given     *)
(* output profile                                                            *)
let beal_wp_mux_run_ear = new_definition
 `beal_wp_mux_run_ear (k:K ring) (v:K->bool) (kappa:real) (N:num)
                      (P:beal_wp_mux) (S:beal_wp_mux_sched) (tt:real)
                      (u:idx) (f:real->real) =
    beal_sens_listen
      (beal_wp_mux_level N P (beal_wp_mux_sched_h S) tt u)
      (beal_sens_curve_slope
         (beal_wp_mux_sched_curve k v kappa N P S tt (ixfst u)
                                  (ixsnd (ixsnd u)))
         (@j. ixfst (ixsnd u) = Ixn j))
      f`;;

let beal_wp_mux_run_noise_read = new_definition
 `beal_wp_mux_run_noise_read (k:K ring) (v:K->bool) (kappa:real) (N:num)
                             (P:beal_wp_mux) (S:beal_wp_mux_sched) (tt:real)
                             (Z:beal_sm) (R:beal_wp_mux_run) (u:idx)
                             (f:real->real) =
    beal_pc_probe_read (beal_sm_series Z)
      (beal_wp_mux_piece_val (ixsnd (ixsnd u)))
      (\z. ring_additive_group (beal_sm_r Z z))
      (beal_wp_mux_run_atom R u)
      (beal_sm_win Z (beal_wp_mux_piece_val (ixsnd (ixsnd u))) Beal_shape_id
                   (&0) (beal_wp_mux_run_ear k v kappa N P S tt u f))
      (beal_wp_mux_run_noise Z R)`;;

let beal_wp_mux_run_noise_base = new_definition
 `beal_wp_mux_run_noise_base (D:idx->bool) (N:num) (P:beal_wp_mux)
                             (S:beal_wp_mux_sched) (tt:real) (Z:beal_sm)
                             (R:beal_wp_mux_run) =
    beal_pc_read_pi (beal_sm_series Z) (beal_wp_mux_noise D N P)
      (\u. beal_wp_mux_run_atom R u)
      (\u. beal_pc_read_raise (beal_sm_series Z) (beal_wp_mux_run_atom R u)
             (beal_pc_read_bot (beal_sm_series Z) (beal_wp_mux_run_atom R u))
             (beal_wp_mux_level N P (beal_wp_mux_sched_h S) tt u))`;;

let beal_wp_mux_run_noises = new_definition
 `beal_wp_mux_run_noises (k:K ring) (v:K->bool) (kappa:real) (D:idx->bool)
                         (N:num) (P:beal_wp_mux) (S:beal_wp_mux_sched)
                         (tt:real) (Z:beal_sm) (R:beal_wp_mux_run)
                         (f:idx->real->real) =
    beal_pc_read_pi (beal_sm_series Z) (beal_wp_mux_noise D N P)
      (\u. beal_wp_mux_run_atom R u)
      (\u. beal_pc_read_raise (beal_sm_series Z) (beal_wp_mux_run_atom R u)
             (beal_wp_mux_run_noise_read k v kappa N P S tt Z R u (f u))
             (beal_wp_mux_level N P (beal_wp_mux_sched_h S) tt u))`;;

let beal_wp_mux_run_extra_mode = new_definition
 `beal_wp_mux_run_extra_mode (k:K ring) (v:K->bool) (kappa:real) (N:num)
                             (P:beal_wp_mux) (S:beal_wp_mux_sched) (tt:real)
                             (u:idx) =
    beal_sens_curve_comp N
      (beal_wp_mux_sched_curve k v kappa N P S tt (ixfst u) (ixsnd (ixsnd u)))
      (@j. ixfst (ixsnd u) = Ixn j)`;;

let beal_wp_mux_run_win_mode = new_definition
 `beal_wp_mux_run_win_mode (k:K ring) (v:K->bool) (kappa:real) (N:num)
                           (P:beal_wp_mux) (S:beal_wp_mux_sched) (tt:real)
                           (u:idx) =
    beal_sens_curve_full
      (beal_wp_mux_sched_curve k v kappa N P S tt (ixfst u)
                               (ixsnd (ixsnd u)))`;;

(* ------------------------------------------------------------------------- *)
(* Combined readings.                                                        *)
(* ------------------------------------------------------------------------- *)

let beal_wp_mux_run_base = new_definition
 `beal_wp_mux_run_base (A:beal_env) (J:idx->bool) (D:idx->bool) (N:num)
                       (P:beal_wp_mux) (S:beal_wp_mux_sched) (tt:real)
                       (Z:beal_sm) (R:beal_wp_mux_run) =
    beal_pc_read_prod (beal_sm_series Z) (beal_wp_mux_run_page_env A J)
      (beal_wp_mux_run_seed_env D N P R)
      (beal_wp_mux_run_page_base A J P S tt Z R)
      (beal_wp_mux_run_noise_base D N P S tt Z R)`;;

(* One sensor, sending the given profiles *)
let beal_wp_mux_run_send = new_definition
 `beal_wp_mux_run_send (A:beal_env) (J:idx->bool) (D:idx->bool) (N:num)
                       (P:beal_wp_mux) (S:beal_wp_mux_sched) (tt:real)
                       (Z:beal_sm) (R:beal_wp_mux_run) (i:idx)
                       (f:idx->real->real) =
    beal_pc_read_fsup (beal_sm_series Z) (beal_wp_mux_run_env A J D N P R)
      (beal_wp_mux_piece P i)
      (\a. beal_pc_probe_read (beal_sm_series Z)
             (beal_cut_i (beal_wp_mux_run_focus P i a))
             (\z. ring_additive_group (beal_sm_r Z z))
             (beal_wp_mux_run_env A J D N P R)
             (beal_sm_view Z (beal_wp_mux_run_focus P i a) Beal_shape_id (&0)
                           (f a))
             (beal_wp_mux_run_mix J D N P S tt Z R i))`;;

let beal_wp_mux_run_transcript = new_definition
 `beal_wp_mux_run_transcript (A:beal_env) (J:idx->bool) (D:idx->bool)
                             (N:num) (P:beal_wp_mux) (S:beal_wp_mux_sched)
                             (tt:real) (Z:beal_sm) (R:beal_wp_mux_run)
                             (f:idx->idx->real->real) =
    beal_pc_read_sup (beal_wp_mux_run_base A J D N P S tt Z R)
      (beal_pc_read_fsup (beal_sm_series Z) (beal_wp_mux_run_env A J D N P R)
         D (\i. beal_wp_mux_run_send A J D N P S tt Z R i (f i)))`;;

let beal_wp_mux_run_full = new_definition
 `beal_wp_mux_run_full (k:K ring) (v:K->bool) (kappa:real) (N:num)
                       (P:beal_wp_mux) (S:beal_wp_mux_sched) (tt:real)
                       (i:idx) (a:idx) =
    beal_sens_curve_full (beal_wp_mux_sched_curve k v kappa N P S tt i a)`;;

let beal_wp_mux_run_cap = new_definition
 `beal_wp_mux_run_cap (k:K ring) (v:K->bool) (kappa:real) (N:num)
                      (P:beal_wp_mux) (S:beal_wp_mux_sched) (tt:real)
                      (i:idx) (a:idx) =
    beal_sens_curve_cap N (beal_wp_mux_sched_curve k v kappa N P S tt i a)`;;

(* The full transcript plus complementary readings (excluding the paying     *)
(* pieces)                                                                   *)
let beal_wp_mux_run_padded = new_definition
 `beal_wp_mux_run_padded (k:K ring) (v:K->bool) (kappa:real) (A:beal_env)
                         (J:idx->bool) (D:idx->bool) (N:num) (P:beal_wp_mux)
                         (S:beal_wp_mux_sched) (tt:real) (Z:beal_sm)
                         (R:beal_wp_mux_run) =
    beal_pc_read_sup
      (beal_wp_mux_run_transcript A J D N P S tt Z R
         (beal_wp_mux_run_full k v kappa N P S tt))
      (beal_pc_read_right (beal_sm_series Z) (beal_wp_mux_run_page_env A J)
         (beal_wp_mux_run_seed_env D N P R)
         (beal_wp_mux_run_noises k v kappa D N P S tt Z R
            (beal_wp_mux_run_extra_mode k v kappa N P S tt)))`;;

(* Side information on pages: the full profile on the signal mix *)
let beal_wp_mux_run_side = new_definition
 `beal_wp_mux_run_side (k:K ring) (v:K->bool) (kappa:real) (A:beal_env)
                       (J:idx->bool) (D:idx->bool) (N:num) (P:beal_wp_mux)
                       (S:beal_wp_mux_sched) (tt:real) (Z:beal_sm)
                       (R:beal_wp_mux_run) =
    beal_pc_read_fsup (beal_sm_series Z) (beal_wp_mux_run_page_env A J) D
      (\i. beal_pc_read_fsup (beal_sm_series Z) (beal_wp_mux_run_page_env A J)
             (beal_wp_mux_piece P i)
             (\a. beal_pc_probe_read (beal_sm_series Z)
                    (beal_cut_i (beal_wp_mux_run_focus P i a))
                    (\z. ring_additive_group (beal_sm_r Z z))
                    (beal_wp_mux_run_page_env A J)
                    (beal_sm_view Z (beal_wp_mux_run_focus P i a)
                                  Beal_shape_id (&0)
                                  (beal_wp_mux_run_full k v kappa N P S tt
                                                        i a))
                    (beal_wp_mux_run_sig_mix J N P S tt Z R i)))`;;

(* ------------------------------------------------------------------------- *)
(* The typing of the readings: each is a reading of the series of the        *)
(* scaled model on its family of environments.                               *)
(* ------------------------------------------------------------------------- *)

let BEAL_WP_MUX_RUN_BARE = prove
 (`!(k:K ring) v kappa A J D (N:num) P (Z:beal_sm) (R:beal_wp_mux_run) s.
        beal_sm_scaled_model k v kappa Z /\ beal_wp_mux k A J D N P /\
        FINITE (beal_cone_env_carrier A) /\ ~(beal_cone_env_carrier A = {}) /\
        s IN J
        ==> beal_pc_read (beal_sm_series Z) (\z. A)
                         (beal_wp_mux_run_bare A P Z R s)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[beal_wp_mux_run_bare] THEN
  MATCH_MP_TAC BEAL_WP_TAP_LIST_READ THEN ASM_REWRITE_TAC[] THEN
  CONJ_TAC THENL [beal_wp_mux_run_series_tac; ALL_TAC] THEN
  ASM_SMT_TAC[BEAL_WP_MUX_TAP; BEAL_WP_TAP_LIST_MULTISET; beal_wp_tap_list_zero;
    BEAL_WP_MULTISET_ZERO]);;

let BEAL_WP_MUX_RUN_PAGE_READ = prove
 (`!(k:K ring) v kappa A J D (N:num) P (Z:beal_sm) (R:beal_wp_mux_run) f s.
        beal_sm_scaled_model k v kappa Z /\ beal_wp_mux k A J D N P /\
        FINITE (beal_cone_env_carrier A) /\ ~(beal_cone_env_carrier A = {}) /\
        FINITE D /\ s IN J
        ==> beal_pc_read (beal_sm_series Z) (\z. A)
                         (beal_wp_mux_run_page_read A D N P Z R f s)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[beal_wp_mux_run_page_read] THEN
  SUBGOAL_THEN
   `beal_pc_series (beal_sm_series (Z:beal_sm)) /\
    beal_pc_envs (\z:beal_sm_iota. (A:beal_env))`
  STRIP_ASSUME_TAC THENL
   [ASM_REWRITE_TAC[beal_pc_envs] THEN beal_wp_mux_run_series_tac; ALL_TAC] THEN
  MATCH_MP_TAC BEAL_PC_READ_SUP THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [ASM_SIMP_TAC[BEAL_WP_MUX_RUN_BARE];
    ALL_TAC] THEN
  MATCH_MP_TAC BEAL_PC_READ_FSUP THEN ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `i:idx` THEN DISCH_TAC THEN
  MATCH_MP_TAC BEAL_PC_READ_FSUP THEN
  ASM_REWRITE_TAC[FINITE_NUMSEG_LT] THEN
  ASM_SMT_TAC[BEAL_PC_READ_BOT; BEAL_PC_PROBE_READ; RING_ADDITIVE_GROUP; BEAL_SM_VIEW_ID;
    BEAL_WP_MUX_RUN_SIG]);;

let BEAL_WP_MUX_RUN_PAGE_BASE = prove
 (`!(k:K ring) v kappa A J D (N:num) P S tt (Z:beal_sm) (R:beal_wp_mux_run).
        beal_sm_scaled_model k v kappa Z /\ beal_wp_mux k A J D N P /\
        FINITE (beal_cone_env_carrier A) /\ ~(beal_cone_env_carrier A = {}) /\
        FINITE J
        ==> beal_pc_read (beal_sm_series Z) (beal_wp_mux_run_page_env A J)
                         (beal_wp_mux_run_page_base A J P S tt Z R)`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[beal_wp_mux_run_page_env; beal_wp_mux_run_page_base] THEN
  MATCH_MP_TAC BEAL_PC_READ_PI THEN ASM_REWRITE_TAC[] THEN
  CONJ_TAC THENL [beal_wp_mux_run_series_tac; ALL_TAC] THEN
  X_GEN_TAC `s:idx` THEN DISCH_TAC THEN MATCH_MP_TAC BEAL_PC_READ_RAISE THEN
  CONJ_TAC THENL [beal_wp_mux_run_series_tac; ALL_TAC] THEN
  ASM_SIMP_TAC[BEAL_WP_MUX_RUN_BARE]);;

let BEAL_WP_MUX_RUN_PAGES = prove
 (`!(k:K ring) v kappa A J D (N:num) P S tt (Z:beal_sm) (R:beal_wp_mux_run)
    lower.
        beal_sm_scaled_model k v kappa Z /\ beal_wp_mux k A J D N P /\
        FINITE (beal_cone_env_carrier A) /\ ~(beal_cone_env_carrier A = {}) /\
        FINITE J /\ FINITE D
        ==> beal_pc_read (beal_sm_series Z) (beal_wp_mux_run_page_env A J)
              (beal_wp_mux_run_pages k v kappa A J D N P S tt Z R lower)`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[beal_wp_mux_run_page_env; beal_wp_mux_run_pages] THEN
  MATCH_MP_TAC BEAL_PC_READ_PI THEN ASM_REWRITE_TAC[] THEN
  CONJ_TAC THENL [beal_wp_mux_run_series_tac; ALL_TAC] THEN
  X_GEN_TAC `s:idx` THEN DISCH_TAC THEN MATCH_MP_TAC BEAL_PC_READ_RAISE THEN
  CONJ_TAC THENL [beal_wp_mux_run_series_tac; ALL_TAC] THEN
  ASM_SIMP_TAC[BEAL_WP_MUX_RUN_PAGE_READ]);;

let BEAL_WP_MUX_RUN_NOISE_READ = prove
 (`!(k:K ring) v kappa (N:num) P S tt (Z:beal_sm) (R:beal_wp_mux_run) u f.
        beal_sm_scaled_model k v kappa Z
        ==> beal_pc_read (beal_sm_series Z) (beal_wp_mux_run_atom R u)
              (beal_wp_mux_run_noise_read k v kappa N P S tt Z R u f)`,
  ASM_SMT_TAC[beal_wp_mux_run_noise_read; BEAL_PC_PROBE_READ; BEAL_WP_MUX_RUN_ATOM_ENVS;
    RING_ADDITIVE_GROUP; BEAL_SM_WIN_ID; BEAL_WP_MUX_RUN_NOISE]);;

let BEAL_WP_MUX_RUN_NOISE_BASE = prove
 (`!(k:K ring) v kappa D (N:num) P S tt (Z:beal_sm) (R:beal_wp_mux_run).
        beal_sm_scaled_model k v kappa Z /\ FINITE D
        ==> beal_pc_read (beal_sm_series Z) (beal_wp_mux_run_seed_env D N P R)
                         (beal_wp_mux_run_noise_base D N P S tt Z R)`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[beal_wp_mux_run_seed_env; beal_wp_mux_run_noise_base] THEN
  MATCH_MP_TAC BEAL_PC_READ_PI THEN
  ASM_SIMP_TAC[BEAL_WP_MUX_NOISE_FINITE] THEN
  CONJ_TAC THENL [beal_wp_mux_run_series_tac; ALL_TAC] THEN
  X_GEN_TAC `u:idx` THEN DISCH_TAC THEN
  MATCH_MP_TAC BEAL_PC_READ_RAISE THEN
  CONJ_TAC THENL [beal_wp_mux_run_series_tac; ALL_TAC] THEN
  MATCH_MP_TAC BEAL_PC_READ_BOT THEN
  REWRITE_TAC[BEAL_WP_MUX_RUN_ATOM_ENVS] THEN beal_wp_mux_run_series_tac);;

let BEAL_WP_MUX_RUN_NOISES = prove
 (`!(k:K ring) v kappa D (N:num) P S tt (Z:beal_sm) (R:beal_wp_mux_run) f.
        beal_sm_scaled_model k v kappa Z /\ FINITE D
        ==> beal_pc_read (beal_sm_series Z) (beal_wp_mux_run_seed_env D N P R)
              (beal_wp_mux_run_noises k v kappa D N P S tt Z R f)`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[beal_wp_mux_run_seed_env; beal_wp_mux_run_noises] THEN
  MATCH_MP_TAC BEAL_PC_READ_PI THEN
  ASM_SIMP_TAC[BEAL_WP_MUX_NOISE_FINITE] THEN
  CONJ_TAC THENL [beal_wp_mux_run_series_tac; ALL_TAC] THEN
  X_GEN_TAC `u:idx` THEN DISCH_TAC THEN
  MATCH_MP_TAC BEAL_PC_READ_RAISE THEN
  CONJ_TAC THENL [beal_wp_mux_run_series_tac; ALL_TAC] THEN
  MATCH_MP_TAC BEAL_WP_MUX_RUN_NOISE_READ THEN ASM_REWRITE_TAC[]);;

let BEAL_WP_MUX_RUN_BASE = prove
 (`!(k:K ring) v kappa A J D (N:num) P S tt (Z:beal_sm) (R:beal_wp_mux_run).
        beal_sm_scaled_model k v kappa Z /\ beal_wp_mux k A J D N P /\
        FINITE (beal_cone_env_carrier A) /\ ~(beal_cone_env_carrier A = {}) /\
        FINITE J /\ FINITE D
        ==> beal_pc_read (beal_sm_series Z) (beal_wp_mux_run_env A J D N P R)
                         (beal_wp_mux_run_base A J D N P S tt Z R)`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[beal_wp_mux_run_env; beal_wp_mux_run_base] THEN
  MATCH_MP_TAC BEAL_PC_READ_PROD THEN REPEAT CONJ_TAC THENL
   [beal_wp_mux_run_series_tac;
    ASM_SIMP_TAC[BEAL_WP_MUX_RUN_PAGE_BASE];
    MATCH_MP_TAC BEAL_WP_MUX_RUN_NOISE_BASE THEN beal_wp_mux_run_kvk_tac THEN ASM_REWRITE_TAC[]]);;

let BEAL_WP_MUX_RUN_SEND = prove
 (`!(k:K ring) v kappa A J D (N:num) P S tt (Z:beal_sm) (R:beal_wp_mux_run)
    i f.
        beal_sm_scaled_model k v kappa Z /\
        FINITE (beal_cone_env_carrier A) /\ ~(beal_cone_env_carrier A = {}) /\
        FINITE J /\ FINITE D
        ==> beal_pc_read (beal_sm_series Z) (beal_wp_mux_run_env A J D N P R)
                         (beal_wp_mux_run_send A J D N P S tt Z R i f)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[beal_wp_mux_run_send] THEN
  MATCH_MP_TAC BEAL_PC_READ_FSUP THEN
  ASM_SIMP_TAC[BEAL_WP_MUX_RUN_ENV_ENVS; BEAL_WP_MUX_PIECE_FINITE] THEN
  CONJ_TAC THENL [beal_wp_mux_run_series_tac; ALL_TAC] THEN
  ASM_SMT_TAC[BEAL_PC_PROBE_READ; BEAL_WP_MUX_RUN_ENV_ENVS; RING_ADDITIVE_GROUP;
    BEAL_WP_MUX_RUN_MIX; BEAL_SM_VIEW_ID]);;

let BEAL_WP_MUX_RUN_TRANSCRIPT = prove
 (`!(k:K ring) v kappa A J D (N:num) P S tt (Z:beal_sm) (R:beal_wp_mux_run)
    f.
        beal_sm_scaled_model k v kappa Z /\ beal_wp_mux k A J D N P /\
        FINITE (beal_cone_env_carrier A) /\ ~(beal_cone_env_carrier A = {}) /\
        FINITE J /\ FINITE D
        ==> beal_pc_read (beal_sm_series Z) (beal_wp_mux_run_env A J D N P R)
                         (beal_wp_mux_run_transcript A J D N P S tt Z R f)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[beal_wp_mux_run_transcript] THEN
  MATCH_MP_TAC BEAL_PC_READ_SUP THEN REPEAT CONJ_TAC THENL
   [beal_wp_mux_run_series_tac;
    MATCH_MP_TAC BEAL_WP_MUX_RUN_BASE THEN beal_wp_mux_run_kvk_tac THEN ASM_REWRITE_TAC[];
    MATCH_MP_TAC BEAL_PC_READ_FSUP THEN
    ASM_SIMP_TAC[BEAL_WP_MUX_RUN_ENV_ENVS] THEN
    CONJ_TAC THENL [beal_wp_mux_run_series_tac; ALL_TAC] THEN
    ASM_SMT_TAC[BEAL_WP_MUX_RUN_SEND]]);;

let BEAL_WP_MUX_RUN_PADDED = prove
 (`!(k:K ring) v kappa A J D (N:num) P S tt (Z:beal_sm) (R:beal_wp_mux_run).
        beal_sm_scaled_model k v kappa Z /\ beal_wp_mux k A J D N P /\
        FINITE (beal_cone_env_carrier A) /\ ~(beal_cone_env_carrier A = {}) /\
        FINITE J /\ FINITE D
        ==> beal_pc_read (beal_sm_series Z) (beal_wp_mux_run_env A J D N P R)
              (beal_wp_mux_run_padded k v kappa A J D N P S tt Z R)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[beal_wp_mux_run_padded] THEN
  MATCH_MP_TAC BEAL_PC_READ_SUP THEN REPEAT CONJ_TAC THENL
   [beal_wp_mux_run_series_tac;
    MATCH_MP_TAC BEAL_WP_MUX_RUN_TRANSCRIPT THEN beal_wp_mux_run_kvk_tac THEN ASM_REWRITE_TAC[];
    ASM_SMT_TAC[beal_wp_mux_run_env; BEAL_PC_READ_RIGHT; BEAL_WP_MUX_RUN_PAGE_ENV_ENVS;
      BEAL_WP_MUX_RUN_NOISES]]);;

let BEAL_WP_MUX_RUN_SIDE = prove
 (`!(k:K ring) v kappa A J D (N:num) P S tt (Z:beal_sm) (R:beal_wp_mux_run).
        beal_sm_scaled_model k v kappa Z /\
        FINITE (beal_cone_env_carrier A) /\ ~(beal_cone_env_carrier A = {}) /\
        FINITE J /\ FINITE D
        ==> beal_pc_read (beal_sm_series Z) (beal_wp_mux_run_page_env A J)
              (beal_wp_mux_run_side k v kappa A J D N P S tt Z R)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[beal_wp_mux_run_side] THEN
  MATCH_MP_TAC BEAL_PC_READ_FSUP THEN ASM_SIMP_TAC[BEAL_WP_MUX_RUN_PAGE_ENV_ENVS] THEN
  CONJ_TAC THENL [beal_wp_mux_run_series_tac; ALL_TAC] THEN
  X_GEN_TAC `i:idx` THEN DISCH_TAC THEN
  MATCH_MP_TAC BEAL_PC_READ_FSUP THEN
  ASM_SIMP_TAC[BEAL_WP_MUX_PIECE_FINITE; BEAL_WP_MUX_RUN_PAGE_ENV_ENVS] THEN
  CONJ_TAC THENL [beal_wp_mux_run_series_tac; ALL_TAC] THEN
  ASM_SMT_TAC[BEAL_PC_PROBE_READ; RING_ADDITIVE_GROUP; BEAL_WP_MUX_RUN_SIG_MIX; BEAL_SM_VIEW_ID;
    BEAL_WP_MUX_RUN_PAGE_ENV_ENVS]);;

type_invention_error := false;;
