(* ========================================================================= *)
(* Accounting for noise and residual costs: the noise capacities (relative   *)
(* to the seed floors), the total residual space, their difference, the      *)
(* upper bound of the noise readings by the capacities, and that the seed    *)
(* noise fills all of the space heard on it through the full profile.        *)
(*                                                                           *)
(* Constants and theorems (arguments as in Beal/beal_sensor_readings.ml):    *)
(*   beal_wp_mux_run_space k v kappa D N P S tt Z f : beal_sm_iota->real     *)
(*                                  the noise capacities                     *)
(*   beal_wp_mux_run_excess k v kappa D N P S tt Z : beal_sm_iota->real      *)
(*                                  the total residual space                 *)
(*   BEAL_WP_MUX_RUN_SPACE_SUB      the net noise capacity, full less extra  *)
(*   BEAL_WP_MUX_RUN_NOISES_UB      the upper bound of the noise readings    *)
(*   BEAL_WP_MUX_RUN_FILL           (for the next)                           *)
(*   BEAL_WP_MUX_RUN_NOISE_FULL     the seed noise fills all of the space    *)
(*                                  heard on it through the full profile     *)
(* and four support lemmas BEAL_SENS_NCOST_... (the sum over the coded noise *)
(* symbols as a triple sum; one noise symbol of BEAL_WP_MUX_RUN_NOISES_UB).  *)
(*                                                                           *)
(* Encoding (Beal/beal_sensor_readings.ml, Beal/beal_sensor_toll.ml).        *)
(* - beal_wp_mux_run_space and beal_wp_mux_run_excess are asymptotic         *)
(*   quantities: sequences on the total index type beal_sm_iota, the         *)
(*   pointwise finite sums of the tolls beal_sens_toll Z si g. The sum over  *)
(*   the noise symbols is sum (beal_wp_mux_noise D N P), the sums over D and *)
(*   over the pieces of i are sum D and sum (beal_wp_mux_piece P i). Neither *)
(*   definition uses the data of the run: there is no argument for the run,  *)
(*   only the scaled model Z.                                                *)
(* - The family f on the noise symbols is f:idx->real->real; the two modes   *)
(*   are beal_wp_mux_run_win_mode k v kappa N P S tt and                     *)
(*   beal_wp_mux_run_extra_mode with the same arguments.                     *)
(* - The upper bound of the noise readings is beal_pc_read_ub of the series  *)
(*   on the family beal_wp_mux_run_seed_env D N P R; the cost is             *)
(*   beal_pc_read_cost; equality and order of asymptotic quantities are      *)
(*   beal_asym_eq, beal_asym_le (beal_sm_uu Z); the sum of two of them is    *)
(*   pointwise.                                                              *)
(* - BEAL_WP_MUX_RUN_SPACE_SUB is stated POINTWISE (at every index z), as    *)
(*   BEAL_SENS_TOLL_SUB and BEAL_SENS_TOLL_SAVINGS of                        *)
(*   Beal/beal_sensor_toll.ml: both sides are explicit sequences, and the    *)
(*   pointwise form implies the equation of asymptotic quantities.           *)
(* The laws.                                                                 *)
(* - The Bose laws enter through BEAL_SENS_TOLL_SAVINGS                      *)
(*   (Beal/beal_sensor_toll.ml) and BEAL_SM_WIN_SEED                         *)
(*   (Beal/beal_sensor_seed.ml); this file cites none of them itself.        *)
(* - The profile laws: the window laws of the scaled model of the run are    *)
(*   MATCH_MP BEAL_PROFILES_LAWS (Beal/beal_profile_existence.ml), in the    *)
(*   proofs of BEAL_SENS_NCOST_NOISE_UB and BEAL_WP_MUX_RUN_FILL.            *)
(* Proofs. BEAL_WP_MUX_RUN_SPACE_SUB: the sum over the noise symbols is the  *)
(* sum over i IN D, the slots j < N + 1 and the pieces a (the coding         *)
(* ixsigma, ixprod, ixnums of Beal/beal_sensor_power_sensors.ml;             *)
(* BEAL_CONE_LIMIT_RSUM_IXSIGMA of Beal/beal_cone_limit.ml and SUM_IMAGE     *)
(* with the injectivity of the codes),                                       *)
(* exchange the two inner sums (SUM_SWAP), then BEAL_SENS_TOLL_SAVINGS at    *)
(* the curve of (i,a) (BEAL_WP_MUX_SCHED_OK_CURVE,                           *)
(* BEAL_WP_MUX_SCHED_CURVE_CLAUSES for the level and the slope of the ear).  *)
(* BEAL_WP_MUX_RUN_NOISES_UB: BEAL_PC_READ_UB_FINSET_SUP over the noise      *)
(* symbols (unfold beal_pc_read_pi), BEAL_PC_READ_UB_COMAP at the            *)
(* projection, BEAL_PC_PROBE_UB_RAISE_READ with the tap at 0 for Q,          *)
(* BEAL_PC_PROBE_READ_TAP, BEAL_PC_READ_TAP_ZERO,                            *)
(* BEAL_PC_PROBE_DEFECT_TAP_RIGHT with BEAL_SM_TAP_LE_WIN_ZERO,              *)
(* BEAL_PC_PROBE_CAP_ZERO, BEAL_SENS_LEN_WIN and                             *)
(* BEAL_WP_MUX_RUN_RADIAL_EAR. BEAL_WP_MUX_RUN_FILL: BEAL_SENS_LEN_WIN,      *)
(* BEAL_SM_WIN_CONGR to the hinge                                            *)
(* max 0 ((H - level j) - (Q + slope j) / r) by                              *)
(* BEAL_SENS_CURVE_VALID_LISTEN_FULL, then BEAL_SM_WIN_SEED at               *)
(* si = the piece, sg = sigma R, ka = F R, b = b R (after                    *)
(* REWRITE_TAC[beal_wp_mux_run_atom; BEAL_WP_MUX_RUN_NOISE_LAMBDA]).         *)
(* BEAL_WP_MUX_RUN_NOISE_FULL: antisymmetry; <= is the cost of               *)
(* BEAL_WP_MUX_RUN_NOISES_UB (BEAL_PC_READ_UB_COST); >= by                   *)
(* BEAL_PC_READ_PI_COST on both sides, BEAL_PC_READ_COST_RAISE,              *)
(* BEAL_PC_READ_COST_BOT and BEAL_WP_MUX_RUN_FILL, summed over the noise     *)
(* symbols.                                                                  *)
(* Inputs: Beal/beal_sensor_phase.ml (BEAL_WP_MUX_RUN_LEVEL_NONNEG,          *)
(* _RADIAL_EAR, _RADIAL_WIN, _NOISE_TYPED; through it the readings),         *)
(* Beal/beal_sensor_toll.ml (beal_sens_toll, BEAL_SENS_LEN_WIN,              *)
(* BEAL_SENS_TOLL_SAVINGS), Beal/beal_sensor_raise.ml                        *)
(* (BEAL_PC_PROBE_UB_RAISE_READ), Beal/beal_sensor_seed.ml                   *)
(* (BEAL_SM_WIN_SEED), and the profile laws                                  *)
(* (Beal/beal_profile_existence.ml).                                         *)
(* Arithmetic priority: real. Every index binder is annotated (j:num).       *)
(* ========================================================================= *)
(* Pruned for this repository: 10 of the 12 theorems of this file are kept.  *)

type_invention_error := false;;
needs "Beal/pbeal_prelude.ml";;
needs "Beal/beal_prelude.ml";;
needs "Beal/beal_sensor_phase.ml";;
needs "Beal/beal_sensor_toll.ml";;
needs "Beal/beal_sensor_raise.ml";;
needs "Beal/beal_sensor_seed.ml";;
needs "Beal/beal_profile_existence.ml";;      (* the profile laws *)
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* Recognizer of the asymptotic relations among the assumptions (for the     *)
(* calls of BEAL_ASYM_LINARITH_TAC below)                                    *)
let beal_sens_ncost_is_asym th =
  let h = fst(strip_comb(concl th)) in
  is_const h &&
  (let n = fst(dest_const h) in n = "beal_asym_le" || n = "beal_asym_eq");;

(* A conversion that renames every bound variable to a name fixed by its     *)
(* depth, so that alpha-equivalent terms become identical (the arithmetic    *)
(* tactic for asymptotic values compares atoms syntactically)                *)
let beal_sens_ncost_alpha_conv : conv =
  let rec conv d tm =
    match tm with
      Abs(v,b) ->
        let v' = mk_var("b_" ^ string_of_int d,type_of v) in
        let th1 = if v' = v then REFL tm else ALPHA_CONV v' tm in
        let b' = snd(dest_abs(rand(concl th1))) in
        TRANS th1 (ABS v' (conv (d + 1) b'))
    | Comb(f,x) -> MK_COMB(conv d f,conv d x)
    | _ -> REFL tm in
  conv 0;;

(* The noise capacities (relative to seed floors) *)
let beal_wp_mux_run_space = new_definition
 `beal_wp_mux_run_space (k:K ring) (v:K->bool) (kappa:real) (D:idx->bool)
                        (N:num) (P:beal_wp_mux) (S:beal_wp_mux_sched)
                        (tt:real) (Z:beal_sm) (f:idx->real->real) =
    \z:beal_sm_iota.
       sum (beal_wp_mux_noise D N P)
           (\u. beal_sens_toll Z (beal_wp_mux_piece_val (ixsnd (ixsnd u)))
                  (beal_wp_mux_run_ear k v kappa N P S tt u (f u)) z)`;;

(* The residual space, total *)
let beal_wp_mux_run_excess = new_definition
 `beal_wp_mux_run_excess (k:K ring) (v:K->bool) (kappa:real) (D:idx->bool)
                         (N:num) (P:beal_wp_mux) (S:beal_wp_mux_sched)
                         (tt:real) (Z:beal_sm) =
    \z:beal_sm_iota.
       sum D (\i. sum (beal_wp_mux_piece P i)
                      (\a. beal_sens_toll Z (beal_wp_mux_piece_val a)
                             (beal_sens_curve_resid N
                                (beal_wp_mux_sched_curve k v kappa N P S tt
                                                         i a)) z))`;;

(* ------------------------------------------------------------------------- *)
(* Sums over the coded noise symbols (support lemmas of the proofs below).   *)
(* ------------------------------------------------------------------------- *)

let BEAL_SENS_NCOST_SUM_IXSIGMA = prove
 (`!J B (f:idx->real).
        FINITE J /\ (!a. a IN J ==> FINITE (B a))
        ==> sum (ixsigma J B) f = sum J (\a. sum (B a) (\b. f (ixpair a b)))`,
  MATCH_ACCEPT_TAC BEAL_CONE_LIMIT_RSUM_IXSIGMA);;

let BEAL_SENS_NCOST_SUM_IXNUMS = prove
 (`!(n:num) (f:idx->real).
        sum (ixnums n) f = sum {j:num | j < n} (\j. f (Ixn j))`,
  ASM_SMT_TAC[ixnums; SUM_IMAGE; o_DEF]);;

let BEAL_SENS_NCOST_SUM_NOISE = prove
 (`!D (N:num) (P:beal_wp_mux) (g:idx->real).
        FINITE D
        ==> sum (beal_wp_mux_noise D N P) g =
            sum D (\i. sum {j:num | j < N + 1}
                     (\j. sum (beal_wp_mux_piece P i)
                            (\a. g (ixpair i (ixpair (Ixn j) a)))))`,
  ASM_SIMP_TAC[beal_wp_mux_noise; BEAL_SENS_NCOST_SUM_IXSIGMA;
    TR_BASIC_FINITE_IXPROD; TR_BASIC_FINITE_IXNUMS; BEAL_WP_MUX_PIECE_FINITE;
    RH_PRICE_ARCH_SUM_IXPROD_LEMMA; BEAL_SENS_NCOST_SUM_IXNUMS]);;

(* The net noise capacity, full less extra; pointwise *)
let BEAL_WP_MUX_RUN_SPACE_SUB = prove
 (`!(k:K ring) v kappa A J D (N:num) P S tt (Z:beal_sm) (R:beal_wp_mux_run).
        beal_wp_mux_run k v kappa A J D N P S tt Z R /\ FINITE D
        ==> !z. beal_wp_mux_run_space k v kappa D N P S tt Z
                  (beal_wp_mux_run_win_mode k v kappa N P S tt) z -
                beal_wp_mux_run_space k v kappa D N P S tt Z
                  (beal_wp_mux_run_extra_mode k v kappa N P S tt) z =
                beal_wp_mux_run_excess k v kappa D N P S tt Z z`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_WP_MUX_RUN_SM) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_WP_MUX_RUN_OK) THEN
  ASM_SIMP_TAC[beal_wp_mux_run_space; beal_wp_mux_run_excess;
    BEAL_SENS_NCOST_SUM_NOISE; beal_wp_mux_run_ear; beal_wp_mux_run_win_mode;
    beal_wp_mux_run_extra_mode; TR_BASIC_IXPAIR; BEAL_WP_MUX_IXN_SELECT;
    GSYM(CONJUNCT1(CONJUNCT2(CONJUNCT2 (SPEC_ALL
    BEAL_WP_MUX_SCHED_CURVE_CLAUSES)))); GSYM SUM_SUB; BEAL_WP_MUX_PIECE_FINITE;
    FINITE_NUMSEG_LT] THEN
  MATCH_MP_TAC SUM_EQ THEN X_GEN_TAC `i:idx` THEN DISCH_TAC THEN
  REWRITE_TAC[] THEN
  W(MP_TAC o PART_MATCH (lhand o rand) SUM_SWAP o lhand o snd) THEN
  ASM_SIMP_TAC[FINITE_NUMSEG_LT; BEAL_WP_MUX_PIECE_FINITE; BEAL_SENS_TOLL_SAVINGS;
    BEAL_WP_MUX_SCHED_OK_CURVE]);;

(* ------------------------------------------------------------------------- *)
(* One noise symbol: the raised noise reading against the raised bottom      *)
(* reading (a step of the proof of BEAL_WP_MUX_RUN_NOISES_UB).               *)
(* ------------------------------------------------------------------------- *)

let BEAL_SENS_NCOST_NOISE_UB = prove
 (`!(k:K ring) v kappa A J D (N:num) P S tt (Z:beal_sm) (R:beal_wp_mux_run)
    u f.
        beal_wp_mux_run k v kappa A J D N P S tt Z R /\
        u IN beal_wp_mux_noise D N P /\ beal_prof_radial (&0) f
        ==> beal_pc_read_ub (beal_sm_series Z) (beal_wp_mux_run_atom R u)
              (beal_pc_read_raise (beal_sm_series Z) (beal_wp_mux_run_atom R u)
                 (beal_wp_mux_run_noise_read k v kappa N P S tt Z R u f)
                 (beal_wp_mux_level N P (beal_wp_mux_sched_h S) tt u))
              (beal_pc_read_raise (beal_sm_series Z) (beal_wp_mux_run_atom R u)
                 (beal_pc_read_bot (beal_sm_series Z)
                                   (beal_wp_mux_run_atom R u))
                 (beal_wp_mux_level N P (beal_wp_mux_sched_h S) tt u))
              (beal_sens_toll Z (beal_wp_mux_piece_val (ixsnd (ixsnd u)))
                 (beal_wp_mux_run_ear k v kappa N P S tt u f))`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_WP_MUX_RUN_SM) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_SM_SERIES) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_PROFILES_LAWS) THEN
  ABBREV_TAC `si = beal_wp_mux_piece_val (ixsnd (ixsnd (u:idx)))` THEN
  SUBGOAL_THEN
   `beal_pc_groups
      (\z:beal_sm_iota. ring_additive_group (beal_sm_r (Z:beal_sm) z))`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`k:K ring`; `v:K->bool`; `kappa:real`; `Z:beal_sm`;
                   `Beal_shape_id`] BEAL_SM_SHAPE_GROUPS) THEN
    ASM_REWRITE_TAC[BEAL_PROF_SHAPE_ID_X];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `beal_prof_radial (&0)
      (beal_wp_mux_run_ear (k:K ring) v kappa N P S tt u f)`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[BEAL_WP_MUX_RUN_RADIAL_EAR];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`beal_sm_series (Z:beal_sm)`; `si:beal_sector`;
    `\z:beal_sm_iota. ring_additive_group (beal_sm_r (Z:beal_sm) z)`;
    `beal_wp_mux_run_atom (R:beal_wp_mux_run) u`;
    `beal_sm_win (Z:beal_sm) si Beal_shape_id (&0)
       (beal_wp_mux_run_ear (k:K ring) v kappa N P S tt u f)`;
    `beal_pc_probe_tap (beal_sm_series (Z:beal_sm)) si
       (\z:beal_sm_iota. ring_additive_group (beal_sm_r Z z)) (vec 0)`;
    `beal_wp_mux_run_noise (Z:beal_sm) (R:beal_wp_mux_run)`;
    `beal_wp_mux_level N (P:beal_wp_mux) (beal_wp_mux_sched_h S) tt u`]
   BEAL_PC_PROBE_UB_RAISE_READ) THEN
  ASM_REWRITE_TAC[BEAL_WP_MUX_RUN_ATOM_ENVS; RING_ADDITIVE_GROUP;
                  BEAL_SM_SERIES_U] THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [ASM_SIMP_TAC[BEAL_SM_WIN_ID];
      MATCH_MP_TAC BEAL_PC_PROBE_TAP THEN ASM_REWRITE_TAC[];
      REPEAT STRIP_TAC THEN ASM_SIMP_TAC[BEAL_WP_MUX_RUN_NOISE];
      EXPAND_TAC "si" THEN REWRITE_TAC[BEAL_WP_MUX_RUN_NOISE_TYPED];
      ASM_SIMP_TAC[BEAL_WP_MUX_RUN_LEVEL_NONNEG]];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`beal_sm_series (Z:beal_sm)`; `si:beal_sector`;
    `\z:beal_sm_iota. ring_additive_group (beal_sm_r (Z:beal_sm) z)`;
    `beal_wp_mux_run_atom (R:beal_wp_mux_run) u`; `(vec 0):real^2`;
    `beal_wp_mux_run_noise (Z:beal_sm) (R:beal_wp_mux_run)`]
   BEAL_PC_PROBE_READ_TAP) THEN
  ASM_REWRITE_TAC[BEAL_WP_MUX_RUN_ATOM_ENVS; RING_ADDITIVE_GROUP;
                  BEAL_SM_SERIES_U] THEN
  ANTS_TAC THENL
   [CONJ_TAC THENL
     [REPEAT STRIP_TAC THEN ASM_SIMP_TAC[BEAL_WP_MUX_RUN_NOISE];
      EXPAND_TAC "si" THEN REWRITE_TAC[BEAL_WP_MUX_RUN_NOISE_TYPED]];
    DISCH_THEN SUBST1_TAC] THEN
  ASM_SIMP_TAC[BEAL_PC_READ_TAP_ZERO; BEAL_WP_MUX_RUN_ATOM_ENVS;
    beal_wp_mux_run_noise_read] THEN
  MATCH_MP_TAC EQ_IMP THEN MATCH_MP_TAC BEAL_PC_READ_UB_CONGR THEN
  REWRITE_TAC[BEAL_SM_SERIES_U] THEN
  TRANS_TAC BEAL_ASYM_EQ_TRANS `beal_pc_probe_cap (beal_sm_series (Z:beal_sm)) si
    (\z:beal_sm_iota. ring_additive_group (beal_sm_r Z z)) (beal_sm_win Z si
    Beal_shape_id (&0) (beal_wp_mux_run_ear (k:K ring) v kappa N P S tt u f)) (vec
    0)` THEN
  CONJ_TAC THENL
   [MP_TAC(ISPECL
     [`beal_sm_series (Z:beal_sm)`; `si:beal_sector`;
      `\z:beal_sm_iota. ring_additive_group (beal_sm_r (Z:beal_sm) z)`;
      `beal_sm_win (Z:beal_sm) si Beal_shape_id (&0)
         (beal_wp_mux_run_ear (k:K ring) v kappa N P S tt u f)`;
      `(vec 0):real^2`] BEAL_PC_PROBE_DEFECT_TAP_RIGHT) THEN
    REWRITE_TAC[BEAL_SM_SERIES_U] THEN DISCH_THEN MATCH_MP_TAC THEN
    MP_TAC(ISPECL
     [`k:K ring`; `v:K->bool`; `kappa:real`; `Z:beal_sm`; `si:beal_sector`;
      `Beal_shape_id`;
      `beal_wp_mux_run_ear (k:K ring) v kappa N P S tt u f`]
     BEAL_SM_TAP_LE_WIN_ZERO) THEN
    ASM_REWRITE_TAC[BEAL_PROF_SHAPE_ID_X];
    ALL_TAC] THEN
  ASM_SMT_TAC[BEAL_ASYM_EQ_TRANS; BEAL_PC_PROBE_CAP_ZERO; BEAL_SM_SERIES_U;
    BEAL_SENS_LEN_WIN]);;

(* The upper bound of the noise readings by the capacities *)
let BEAL_WP_MUX_RUN_NOISES_UB = prove
 (`!(k:K ring) v kappa A J D (N:num) P S tt (Z:beal_sm) (R:beal_wp_mux_run)
    f.
        beal_wp_mux_run k v kappa A J D N P S tt Z R /\ FINITE D /\
        (!u. u IN beal_wp_mux_noise D N P ==> beal_prof_radial (&0) (f u))
        ==> beal_pc_read_ub (beal_sm_series Z)
              (beal_wp_mux_run_seed_env D N P R)
              (beal_wp_mux_run_noises k v kappa D N P S tt Z R f)
              (beal_wp_mux_run_noise_base D N P S tt Z R)
              (beal_wp_mux_run_space k v kappa D N P S tt Z f)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_WP_MUX_RUN_SM) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_SM_SERIES) THEN
  SUBGOAL_THEN `FINITE (beal_wp_mux_noise D N (P:beal_wp_mux))`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[beal_wp_mux_noise; TR_BASIC_FINITE_IXSIGMA;
     TR_BASIC_FINITE_IXPROD; TR_BASIC_FINITE_IXNUMS; BEAL_WP_MUX_PIECE_FINITE];
    ALL_TAC] THEN
  REWRITE_TAC[beal_wp_mux_run_noises; beal_wp_mux_run_noise_base;
              beal_pc_read_pi; beal_wp_mux_run_space;
              GSYM beal_wp_mux_run_seed_env] THEN
  MATCH_MP_TAC BEAL_PC_READ_UB_FINSET_SUP THEN
  ASM_SIMP_TAC[BEAL_WP_MUX_RUN_SEED_ENV_ENVS] THEN
  SUBGOAL_THEN
   `!u. u IN beal_wp_mux_noise D N P
        ==> (!z y. y IN beal_cone_env_carrier
                          (beal_wp_mux_run_seed_env D N P (R:beal_wp_mux_run) z)
                   ==> ixapp (beal_wp_mux_noise D N P) y u IN
                       beal_cone_env_carrier (beal_wp_mux_run_atom R u z)) /\
            eventually
              (\z. beal_cone_env_local (beal_wp_mux_run_seed_env D N P R z)
                     (beal_wp_mux_run_atom R u z)
                     (\x. ixapp (beal_wp_mux_noise D N P) x u))
              (beal_sm_uu (Z:beal_sm))`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[beal_wp_mux_run_seed_env; BEAL_PC_READ_PI_APP;
      BEAL_PC_READ_PI_LOCAL];
    ALL_TAC] THEN
  REWRITE_TAC[AND_FORALL_THM; ETA_AX] THEN ASM_SMT_TAC[BEAL_PC_READ_RAISE;
    BEAL_WP_MUX_RUN_NOISE_READ; BEAL_PC_READ_BOT; BEAL_WP_MUX_RUN_ATOM_ENVS;
    BEAL_PC_READ_COMAP; BEAL_PC_READ_UB_COMAP; BEAL_SM_SERIES_U;
    BEAL_SENS_NCOST_NOISE_UB; BEAL_WP_MUX_RUN_SEED_ENV_ENVS]);;

(* One noise symbol: the toll of its ear is at most the cost of its noise    *)
(* reading (for BEAL_WP_MUX_RUN_NOISE_FULL)                                  *)
let BEAL_WP_MUX_RUN_FILL = prove
 (`!(k:K ring) v kappa A J D (N:num) P S tt (Z:beal_sm) (R:beal_wp_mux_run)
    u.
        beal_wp_mux_run k v kappa A J D N P S tt Z R /\
        u IN beal_wp_mux_noise D N P
        ==> beal_asym_le (beal_sm_uu Z)
              (beal_sens_toll Z (beal_wp_mux_piece_val (ixsnd (ixsnd u)))
                 (beal_wp_mux_run_ear k v kappa N P S tt u
                    (beal_wp_mux_run_win_mode k v kappa N P S tt u)))
              (beal_pc_read_cost (beal_sm_series Z)
                 (beal_wp_mux_run_atom R u)
                 (beal_wp_mux_run_noise_read k v kappa N P S tt Z R u
                    (beal_wp_mux_run_win_mode k v kappa N P S tt u)))`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_WP_MUX_RUN_SM) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_WP_MUX_RUN_OK) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_PROFILES_LAWS) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_WP_MUX_RUN_SCALE) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP BEAL_WP_MUX_RUN_FIELD) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_WP_MUX_RUN_SIGMA) THEN
  SUBGOAL_THEN
   `beal_prof_radial (&0)
      (beal_wp_mux_run_ear (k:K ring) v kappa N P S tt u
         (beal_wp_mux_run_win_mode k v kappa N P S tt u))`
  MP_TAC THENL
   [ASM_SIMP_TAC[BEAL_WP_MUX_RUN_RADIAL_EAR; BEAL_WP_MUX_RUN_RADIAL_WIN];
    ALL_TAC] THEN
  REWRITE_TAC[beal_wp_mux_run_noise_read; beal_wp_mux_run_atom;
              BEAL_WP_MUX_RUN_NOISE_LAMBDA] THEN
  UNDISCH_TAC `u IN beal_wp_mux_noise D N (P:beal_wp_mux)` THEN
  SPEC_TAC(`u:idx`,`u:idx`) THEN
  REWRITE_TAC[BEAL_WP_MUX_FORALL_IN_NOISE] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[beal_wp_mux_run_ear; beal_wp_mux_run_win_mode; TR_BASIC_IXPAIR;
              BEAL_WP_MUX_IXN_SELECT;
              GSYM(CONJUNCT1(CONJUNCT2(CONJUNCT2
                (SPEC_ALL BEAL_WP_MUX_SCHED_CURVE_CLAUSES))))] THEN
  ABBREV_TAC `c = beal_wp_mux_sched_curve (k:K ring) v kappa N P S tt i a` THEN
  ABBREV_TAC `si = beal_wp_mux_piece_val a` THEN
  DISCH_TAC THEN
  SUBGOAL_THEN
   `&0 < beal_sens_curve_q c + beal_sens_curve_slope c j`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[beal_sens_curve_valid; BEAL_WP_MUX_SCHED_OK_CURVE];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:K ring`; `v:K->bool`; `kappa:real`; `Z:beal_sm`; `si:beal_sector`;
    `beal_sens_listen (beal_sens_curve_level c j) (beal_sens_curve_slope c j)
       (beal_sens_curve_full c)`] BEAL_SENS_LEN_WIN) THEN
  ASM_SIMP_TAC[] THEN
  SUBGOAL_THEN
   `beal_sm_win (Z:beal_sm) si Beal_shape_id (&0)
      (beal_sens_listen (beal_sens_curve_level c j) (beal_sens_curve_slope c j)
         (beal_sens_curve_full c)) =
    beal_sm_win Z si Beal_shape_id (&0)
      (\r. max (&0)
               ((beal_sens_curve_h c - beal_sens_curve_level c j) -
                (beal_sens_curve_q c + beal_sens_curve_slope c j) / r))`
  SUBST1_TAC THENL
   [MATCH_MP_TAC BEAL_SM_WIN_CONGR THEN
    MAP_EVERY EXISTS_TAC [`k:K ring`; `v:K->bool`; `kappa:real`] THEN
    ASM_SIMP_TAC[BEAL_PROF_RADIAL_HINGE] THEN
    ASM_SMT_TAC[BEAL_SENS_CURVE_VALID_LISTEN_FULL; BEAL_WP_MUX_SCHED_OK_CURVE];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:K ring`; `v:K->bool`; `kappa:real`; `Z:beal_sm`;
    `beal_wp_mux_run_b (R:beal_wp_mux_run)`; `si:beal_sector`;
    `beal_wp_mux_run_f (R:beal_wp_mux_run)`;
    `beal_wp_mux_run_sigma (R:beal_wp_mux_run)`;
    `beal_sens_curve_h c - beal_sens_curve_level c j`;
    `beal_sens_curve_q c + beal_sens_curve_slope c j`] BEAL_SM_WIN_SEED) THEN
  ASM_SIMP_TAC[] THEN
  REPEAT DISCH_TAC THEN
  POP_ASSUM_LIST(fun ths ->
    BEAL_ASYM_LINARITH_TAC (filter beal_sens_ncost_is_asym ths)));;

(* The seed noise fills all of the space heard on it through the full        *)
(* profile                                                                   *)
let BEAL_WP_MUX_RUN_NOISE_FULL = prove
 (`!(k:K ring) v kappa A J D (N:num) P S tt (Z:beal_sm) (R:beal_wp_mux_run).
        beal_wp_mux_run k v kappa A J D N P S tt Z R /\ FINITE D
        ==> beal_asym_eq (beal_sm_uu Z)
              (beal_pc_read_cost (beal_sm_series Z)
                 (beal_wp_mux_run_seed_env D N P R)
                 (beal_wp_mux_run_noises k v kappa D N P S tt Z R
                    (beal_wp_mux_run_win_mode k v kappa N P S tt)))
              (\z. beal_pc_read_cost (beal_sm_series Z)
                     (beal_wp_mux_run_seed_env D N P R)
                     (beal_wp_mux_run_noise_base D N P S tt Z R) z +
                   beal_wp_mux_run_space k v kappa D N P S tt Z
                     (beal_wp_mux_run_win_mode k v kappa N P S tt) z)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_WP_MUX_RUN_SM) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_WP_MUX_RUN_OK) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_SM_SERIES) THEN
  SUBGOAL_THEN `FINITE (beal_wp_mux_noise D N (P:beal_wp_mux))`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[beal_wp_mux_noise; TR_BASIC_FINITE_IXSIGMA;
     TR_BASIC_FINITE_IXPROD; TR_BASIC_FINITE_IXNUMS; BEAL_WP_MUX_PIECE_FINITE];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `beal_pc_read (beal_sm_series (Z:beal_sm))
      (beal_wp_mux_run_seed_env D N P (R:beal_wp_mux_run))
      (beal_wp_mux_run_noises (k:K ring) v kappa D N P S tt Z R
         (beal_wp_mux_run_win_mode k v kappa N P S tt)) /\
    beal_pc_read (beal_sm_series Z) (beal_wp_mux_run_seed_env D N P R)
      (beal_wp_mux_run_noise_base D N P S tt Z R)`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[BEAL_WP_MUX_RUN_NOISES; BEAL_WP_MUX_RUN_NOISE_BASE];
    ALL_TAC] THEN
  (* the upper bound *)
  MP_TAC(ISPECL
   [`k:K ring`; `v:K->bool`; `kappa:real`; `A:beal_env`; `J:idx->bool`;
    `D:idx->bool`; `N:num`; `P:beal_wp_mux`; `S:beal_wp_mux_sched`; `tt:real`;
    `Z:beal_sm`; `R:beal_wp_mux_run`;
    `beal_wp_mux_run_win_mode (k:K ring) v kappa N P S tt`]
   BEAL_WP_MUX_RUN_NOISES_UB) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [REPEAT STRIP_TAC THEN ASM_SIMP_TAC[BEAL_WP_MUX_RUN_RADIAL_WIN];
    ALL_TAC] THEN
  DISCH_THEN(MP_TAC o MATCH_MP (REWRITE_RULE[IMP_CONJ; RIGHT_IMP_FORALL_THM]
    (ONCE_REWRITE_RULE[TAUT `a /\ b /\ c /\ d <=> d /\ a /\ b /\ c`]
       BEAL_PC_READ_UB_COST))) THEN
  ASM_REWRITE_TAC[BEAL_SM_SERIES_U] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `!j. j IN beal_wp_mux_noise D N P
        ==> beal_pc_read (beal_sm_series (Z:beal_sm))
              (beal_wp_mux_run_atom (R:beal_wp_mux_run) j)
              (beal_wp_mux_run_noise_read (k:K ring) v kappa N P S tt Z R j
                 (beal_wp_mux_run_win_mode k v kappa N P S tt j)) /\
            beal_pc_read (beal_sm_series Z) (beal_wp_mux_run_atom R j)
              (beal_pc_read_bot (beal_sm_series Z)
                                (beal_wp_mux_run_atom R j)) /\
            beal_pc_read (beal_sm_series Z) (beal_wp_mux_run_atom R j)
              (beal_pc_read_raise (beal_sm_series Z) (beal_wp_mux_run_atom R j)
                 (beal_wp_mux_run_noise_read k v kappa N P S tt Z R j
                    (beal_wp_mux_run_win_mode k v kappa N P S tt j))
                 (beal_wp_mux_level N P (beal_wp_mux_sched_h S) tt j)) /\
            beal_pc_read (beal_sm_series Z) (beal_wp_mux_run_atom R j)
              (beal_pc_read_raise (beal_sm_series Z) (beal_wp_mux_run_atom R j)
                 (beal_pc_read_bot (beal_sm_series Z)
                                   (beal_wp_mux_run_atom R j))
                 (beal_wp_mux_level N P (beal_wp_mux_sched_h S) tt j)) /\
            &0 <= beal_wp_mux_level N P (beal_wp_mux_sched_h S) tt j`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[BEAL_WP_MUX_RUN_NOISE_READ; BEAL_PC_READ_BOT;
     BEAL_WP_MUX_RUN_ATOM_ENVS; BEAL_WP_MUX_RUN_LEVEL_NONNEG; BEAL_PC_READ_RAISE];
    ALL_TAC] THEN
  (* the costs of the two tuples *)
  MP_TAC(ISPECL
   [`beal_sm_series (Z:beal_sm)`; `beal_wp_mux_noise D N (P:beal_wp_mux)`;
    `\j. beal_wp_mux_run_atom (R:beal_wp_mux_run) j`;
    `\j. beal_pc_read_raise (beal_sm_series (Z:beal_sm))
           (beal_wp_mux_run_atom (R:beal_wp_mux_run) j)
           (beal_wp_mux_run_noise_read (k:K ring) v kappa N P S tt Z R j
              (beal_wp_mux_run_win_mode k v kappa N P S tt j))
           (beal_wp_mux_level N P (beal_wp_mux_sched_h S) tt j)`]
   BEAL_PC_READ_PI_COST) THEN
  MP_TAC(ISPECL
   [`beal_sm_series (Z:beal_sm)`; `beal_wp_mux_noise D N (P:beal_wp_mux)`;
    `\j. beal_wp_mux_run_atom (R:beal_wp_mux_run) j`;
    `\j. beal_pc_read_raise (beal_sm_series (Z:beal_sm))
           (beal_wp_mux_run_atom (R:beal_wp_mux_run) j)
           (beal_pc_read_bot (beal_sm_series Z) (beal_wp_mux_run_atom R j))
           (beal_wp_mux_level N (P:beal_wp_mux) (beal_wp_mux_sched_h S) tt j)`]
   BEAL_PC_READ_PI_COST) THEN
  ASM_SIMP_TAC[BEAL_SM_SERIES_U; GSYM beal_wp_mux_run_seed_env;
    GSYM beal_wp_mux_run_noise_base; GSYM beal_wp_mux_run_noises] THEN
  DISCH_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `!j. j IN beal_wp_mux_noise D N P
        ==> beal_asym_le (beal_sm_uu (Z:beal_sm))
              (\z. beal_pc_read_cost (beal_sm_series Z)
                     (beal_wp_mux_run_atom (R:beal_wp_mux_run) j)
                     (beal_pc_read_raise (beal_sm_series Z)
                        (beal_wp_mux_run_atom R j)
                        (beal_pc_read_bot (beal_sm_series Z)
                                          (beal_wp_mux_run_atom R j))
                        (beal_wp_mux_level N P (beal_wp_mux_sched_h S) tt j))
                     z +
                   beal_sens_toll Z (beal_wp_mux_piece_val (ixsnd (ixsnd j)))
                     (beal_wp_mux_run_ear (k:K ring) v kappa N P S tt j
                        (beal_wp_mux_run_win_mode k v kappa N P S tt j)) z)
              (beal_pc_read_cost (beal_sm_series Z)
                 (beal_wp_mux_run_atom R j)
                 (beal_pc_read_raise (beal_sm_series Z)
                    (beal_wp_mux_run_atom R j)
                    (beal_wp_mux_run_noise_read k v kappa N P S tt Z R j
                       (beal_wp_mux_run_win_mode k v kappa N P S tt j))
                    (beal_wp_mux_level N P (beal_wp_mux_sched_h S) tt j)))`
  ASSUME_TAC THENL
   [X_GEN_TAC `j:idx` THEN DISCH_TAC THEN
    FIRST_X_ASSUM(STRIP_ASSUME_TAC o C MATCH_MP
      (ASSUME `j IN beal_wp_mux_noise D N (P:beal_wp_mux)`)) THEN
    MP_TAC(ISPECL
     [`k:K ring`; `v:K->bool`; `kappa:real`; `A:beal_env`; `J:idx->bool`;
      `D:idx->bool`; `N:num`; `P:beal_wp_mux`; `S:beal_wp_mux_sched`;
      `tt:real`; `Z:beal_sm`; `R:beal_wp_mux_run`; `j:idx`]
     BEAL_WP_MUX_RUN_FILL) THEN
    MP_TAC(ISPECL
     [`beal_sm_series (Z:beal_sm)`;
      `beal_wp_mux_run_atom (R:beal_wp_mux_run) j`]
     BEAL_PC_READ_COST_BOT) THEN
    MP_TAC(ISPECL
     [`beal_sm_series (Z:beal_sm)`;
      `beal_wp_mux_run_atom (R:beal_wp_mux_run) j`;
      `beal_pc_read_bot (beal_sm_series (Z:beal_sm))
                        (beal_wp_mux_run_atom (R:beal_wp_mux_run) j)`;
      `beal_wp_mux_level N (P:beal_wp_mux) (beal_wp_mux_sched_h S) tt j`]
     BEAL_PC_READ_COST_RAISE) THEN
    MP_TAC(ISPECL
     [`beal_sm_series (Z:beal_sm)`;
      `beal_wp_mux_run_atom (R:beal_wp_mux_run) j`;
      `beal_wp_mux_run_noise_read (k:K ring) v kappa N P S tt (Z:beal_sm)
         (R:beal_wp_mux_run) j
         (beal_wp_mux_run_win_mode k v kappa N P S tt j)`;
      `beal_wp_mux_level N (P:beal_wp_mux) (beal_wp_mux_sched_h S) tt j`]
     BEAL_PC_READ_COST_RAISE) THEN
    ASM_REWRITE_TAC[BEAL_SM_SERIES_U; BEAL_WP_MUX_RUN_ATOM_ENVS] THEN
    REPEAT DISCH_TAC THEN
    POP_ASSUM_LIST(fun ths ->
      BEAL_ASYM_LINARITH_TAC (filter beal_sens_ncost_is_asym ths));
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`beal_sm_uu (Z:beal_sm)`; `beal_wp_mux_noise D N (P:beal_wp_mux)`;
    `\j z. beal_pc_read_cost (beal_sm_series (Z:beal_sm))
             (beal_wp_mux_run_atom (R:beal_wp_mux_run) j)
             (beal_pc_read_raise (beal_sm_series Z)
                (beal_wp_mux_run_atom R j)
                (beal_pc_read_bot (beal_sm_series Z)
                                  (beal_wp_mux_run_atom R j))
                (beal_wp_mux_level N (P:beal_wp_mux) (beal_wp_mux_sched_h S)
                                   tt j))
             z +
           beal_sens_toll Z (beal_wp_mux_piece_val (ixsnd (ixsnd j)))
             (beal_wp_mux_run_ear (k:K ring) v kappa N P S tt j
                (beal_wp_mux_run_win_mode k v kappa N P S tt j)) z`;
    `\j. beal_pc_read_cost (beal_sm_series (Z:beal_sm))
           (beal_wp_mux_run_atom (R:beal_wp_mux_run) j)
           (beal_pc_read_raise (beal_sm_series Z)
              (beal_wp_mux_run_atom R j)
              (beal_wp_mux_run_noise_read (k:K ring) v kappa N P S tt Z R j
                 (beal_wp_mux_run_win_mode k v kappa N P S tt j))
              (beal_wp_mux_level N P (beal_wp_mux_sched_h S) tt j))`]
   BEAL_ASYM_LE_SUM) THEN
  ASM_REWRITE_TAC[] THEN
  ASM_SIMP_TAC[SUM_ADD] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `!z. beal_wp_mux_run_space (k:K ring) v kappa D N P S tt (Z:beal_sm)
          (beal_wp_mux_run_win_mode k v kappa N P S tt) z =
        sum (beal_wp_mux_noise D N P)
            (\j. beal_sens_toll Z (beal_wp_mux_piece_val (ixsnd (ixsnd j)))
                   (beal_wp_mux_run_ear k v kappa N P S tt j
                      (beal_wp_mux_run_win_mode k v kappa N P S tt j)) z)`
  ASSUME_TAC THENL
   [REWRITE_TAC[beal_wp_mux_run_space]; ALL_TAC] THEN
  RULE_ASSUM_TAC(CONV_RULE(REWRITE_CONV[ETA_AX] THENC
                           beal_sens_ncost_alpha_conv)) THEN
  CONV_TAC beal_sens_ncost_alpha_conv THEN
  POP_ASSUM_LIST(fun ths ->
    BEAL_ASYM_LINARITH_TAC
     (filter (fun th -> beal_sens_ncost_is_asym th ||
                        is_forall(concl th) &&
                        is_eq(snd(dest_forall(concl th)))) ths)));;

type_invention_error := false;;
