(* ========================================================================= *)
(* The valuations, typing and level bounds of a run: the absolute values of  *)
(* the gauge and of the phases, the valuations of the signal and noise       *)
(* coefficients, the typing of the signals and mixes in their sectors, and   *)
(* the nonnegativity and radiality facts that the bookkeeping conditions     *)
(* beal_wp_mux_sched_ok give.                                                *)
(*                                                                           *)
(* Definition: beal_wp_mux_run_gap P S tt i t (the score of the term t minus *)
(* the floor score). Theorems (arguments as in                               *)
(* Beal/beal_sensor_readings.ml), by the sections of the file.               *)
(*   The gauge and the phases: BEAL_WP_MUX_RUN_GAUGE_NE, _AV_GAUGE,          *)
(*     _GAP_POS, _AV_PHASE, _PHASE_O, _VAL_PHASE, _VAL_SIG_COEFF,            *)
(*     _VAL_NOISE_COEFF                                                      *)
(*   Typing in the sectors: BEAL_WP_MUX_RUN_SIG_TYPED, _NOISE_TYPED,         *)
(*     _SIG_MIX_TYPED, _MIX_TYPED                                            *)
(*   Levels and radial profiles: BEAL_WP_MUX_RUN_RAISE_NONNEG, _AT_SLOT,     *)
(*     _LEVEL_NONNEG, _RADIAL_FULL, _RADIAL_CAP, _RADIAL_EXTRA, _RADIAL_WIN, *)
(*     _RADIAL_EAR                                                           *)
(*                                                                           *)
(* Encoding (Beal/beal_sensor_bracket.ml, Beal/beal_sensor_readings.ml).     *)
(* - A run R is given by the ONE hypothesis                                  *)
(*   beal_wp_mux_run k v kappa A J D N P S tt Z R (it contains the protocol, *)
(*   the schedule, the scaled model and beal_wp_mux_sched_ok); the indices   *)
(*   are i IN D, t IN beal_wp_mux_term N P i, a IN beal_wp_mux_piece P i,    *)
(*   u IN beal_wp_mux_noise D N P, j < N, s IN J; the outer index is y:I (no *)
(*   condition), the total index is z.                                       *)
(* - The absolute value of the laboratory at y is                            *)
(*   beal_cone_pm_av (beal_lm_pm (beal_sm_lab Z y)), its subring O is        *)
(*   beal_lm_o (beal_sm_lab Z y), the zero of the arena field is             *)
(*   ring_0 (beal_sm_ring Z); the zoomed valuation is beal_sm_val Z u d      *)
(*   (Beal/beal_scaled_model_val.ml), at the families                        *)
(*   \z. beal_sm_red Z z (beal_wp_mux_run_phase .. (FST z)) and              *)
(*   beal_wp_mux_run_sig_coeff .. i j, beal_wp_mux_run_noise_coeff .. i j a  *)
(*   (functions of z).                                                       *)
(* - Eventually along the total ultrafilter is eventually .. (beal_sm_uu Z); *)
(*   the typing statements are beal_cone_env_typed A si f, at the            *)
(*   environments A, beal_wp_mux_run_atom R u z,                             *)
(*   beal_wp_mux_run_page_env A J z, beal_wp_mux_run_env A J D N P R z and   *)
(*   the sector beal_cut_i (beal_wp_win_cut (beal_wp_mux_win P i)) of the    *)
(*   sensor.                                                                 *)
(* - The radial profiles are beal_prof_radial (&0) f.                        *)
(* - Hypotheses weaker than the run: BEAL_WP_MUX_RUN_GAUGE_NE, _AV_GAUGE     *)
(*   need the scaled model only; BEAL_WP_MUX_RUN_GAP_POS, _RADIAL_FULL,      *)
(*   _RADIAL_CAP, _RADIAL_EXTRA, _RADIAL_WIN need beal_wp_mux_sched_ok only; *)
(*   BEAL_WP_MUX_RUN_SIG_TYPED and _AT_SLOT need the protocol only;          *)
(*   BEAL_WP_MUX_RUN_NOISE_TYPED nothing. The other statements have the run. *)
(* Proofs. BEAL_WP_MUX_RUN_AV_PHASE: the absolute value of a quotient        *)
(* (ABSOLUTE_VALUE_DIV in the field of the laboratory), the condition        *)
(* BEAL_WP_MUX_RUN_AV of the run, BEAL_WP_MUX_RUN_AV_GAUGE, exp of a         *)
(* difference. BEAL_WP_MUX_RUN_PHASE_O: BEAL_LM_MEM_O_OF_LT, exp of a        *)
(* negative number (BEAL_WP_MUX_RUN_GAP_POS, BEAL_SM_B_POS).                 *)
(* BEAL_WP_MUX_RUN_VAL_PHASE: the witness of beal_sm_val is the phase        *)
(* itself: in O and nonzero for every y, the reduction is the family by      *)
(* definition, and beal_sm_b Z y * (--log (the absolute value of the phase)) *)
(* is the constant gap. BEAL_WP_MUX_RUN_VAL_SIG_COEFF, _VAL_NOISE_COEFF:     *)
(* BEAL_WP_MUX_RUN_VAL_PHASE at the terms ixpair (Ixn j) ixnone,             *)
(* ixpair (Ixn j) (ixsome a), with BEAL_WP_MUX_SCORE_CLAUSES,                *)
(* BEAL_WP_MUX_SCHED_PORT_CLAUSES, _SCHED_CURVE_CLAUSES, and for the second  *)
(* BEAL_SM_VAL_MUL with BEAL_SM_VAL_GLOB for the denominator of the window.  *)
(* BEAL_WP_MUX_RUN_SIG_MIX_TYPED: the relation of a tuple                    *)
(* (BEAL_CONE_ENV_PI); BEAL_WP_MUX_RUN_MIX_TYPED: the relation of a product  *)
(* environment (BEAL_WP_MUX_RUN_ENV_RIG, BEAL_WP_MUX_RIG_ENV_REL); both with *)
(* BEAL_WP_MUX_RUN_SIG_TYPED and the lemma BEAL_SENS_PHASE_SIG_MIX_CONGR     *)
(* (the mixed signal at two tuples of pages that are related sheet by        *)
(* sheet; congruence of ring_sum).                                           *)
(* Inputs: Beal/beal_sensor_readings.ml (through it                          *)
(* Beal/beal_sensor_bracket.ml, Beal/beal_scaled_model_val.ml,               *)
(* Beal/beal_sensor_curve.ml and Beal/beal_sensor_port.ml).                  *)
(* Arithmetic priority: real. Every index binder is annotated (j:num).       *)
(* ========================================================================= *)

type_invention_error := false;;
needs "Beal/pbeal_prelude.ml";;
needs "Beal/beal_prelude.ml";;
needs "Beal/beal_sensor_readings.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* The gauge and the phases.                                                 *)
(* ------------------------------------------------------------------------- *)

let BEAL_WP_MUX_RUN_GAUGE_NE = prove
 (`!(k:K ring) v kappa (P:beal_wp_mux) S tt (Z:beal_sm) i y.
        beal_sm_scaled_model k v kappa Z
        ==> ~(beal_wp_mux_run_gauge P S tt Z i y = ring_0 (beal_sm_ring Z))`,
  ASM_SMT_TAC[BEAL_SM_LAB_RING; BEAL_CONE_PM_SCL_NE_ZERO;
    beal_wp_mux_run_gauge; BEAL_SM_LAB; BEAL_LM_PM]);;

let BEAL_WP_MUX_RUN_AV_GAUGE = prove
 (`!(k:K ring) v kappa (P:beal_wp_mux) S tt (Z:beal_sm) i y.
        beal_sm_scaled_model k v kappa Z
        ==> beal_cone_pm_av (beal_lm_pm (beal_sm_lab Z y))
                            (beal_wp_mux_run_gauge P S tt Z i y) =
            exp(--(beal_wp_mux_floor_score P (beal_wp_mux_sched_h S) tt i /
                   beal_sm_b Z y))`,
  ASM_SMT_TAC[beal_wp_mux_run_gauge; BEAL_CONE_PM_AV_SCL; BEAL_SM_LAB;
    BEAL_LM_PM]);;

let beal_wp_mux_run_gap = new_definition
 `beal_wp_mux_run_gap (P:beal_wp_mux) (S:beal_wp_mux_sched) (tt:real)
                      (i:idx) (t:idx) =
    beal_wp_mux_score P (beal_wp_mux_sched_h S) tt
      (beal_wp_mux_sched_delta S) (beal_wp_mux_sched_beta S) i t -
    beal_wp_mux_floor_score P (beal_wp_mux_sched_h S) tt i`;;

let BEAL_WP_MUX_RUN_GAP_POS = prove
 (`!(k:K ring) v kappa D (N:num) P S tt i t.
        beal_wp_mux_sched_ok k v kappa D N P S tt /\
        i IN D /\ t IN beal_wp_mux_term N P i
        ==> &0 < beal_wp_mux_run_gap P S tt i t`,
  ASM_SMT_TAC[beal_wp_mux_run_gap; BEAL_WP_MUX_SCHED_OK_SCORE_GT]);;

let BEAL_WP_MUX_RUN_AV_PHASE = prove
 (`!(k:K ring) v kappa A J D (N:num) P S tt (Z:beal_sm) (R:beal_wp_mux_run)
    i t y.
        beal_wp_mux_run k v kappa A J D N P S tt Z R /\
        i IN D /\ t IN beal_wp_mux_term N P i
        ==> beal_cone_pm_av (beal_lm_pm (beal_sm_lab Z y))
                            (beal_wp_mux_run_phase P S tt Z R i t y) =
            exp(--(beal_wp_mux_run_gap P S tt i t / beal_sm_b Z y))`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_WP_MUX_RUN_SM) THEN
  REWRITE_TAC[beal_wp_mux_run_phase] THEN
  MP_TAC(ISPECL
   [`beal_sm_ring (Z:beal_sm)`;
    `beal_cone_pm_av (beal_lm_pm (beal_sm_lab (Z:beal_sm) y))`;
    `beal_wp_mux_run_z (R:beal_wp_mux_run) (y:I) i t`;
    `beal_wp_mux_run_gauge (P:beal_wp_mux) S tt (Z:beal_sm) i y`]
   ABSOLUTE_VALUE_DIV) THEN
  ANTS_TAC THENL
   [ASM_SMT_TAC[BEAL_SM_FIELD; BEAL_SM_LAB_RING;
     NONARCHIMEDEAN_IMP_ABSOLUTE_VALUE; BEAL_CONE_PM_ULTRA; BEAL_SM_LAB;
     BEAL_LM_PM; BEAL_WP_MUX_RUN_Z; BEAL_WP_MUX_RUN_GAUGE];
    DISCH_THEN SUBST1_TAC] THEN
  ASM_SIMP_TAC[BEAL_WP_MUX_RUN_AV; BEAL_WP_MUX_RUN_AV_GAUGE] THEN
  ASM_SMT_TAC[REAL_EXP_SUB; beal_wp_mux_run_gap; real_div]);;

let BEAL_WP_MUX_RUN_PHASE_O = prove
 (`!(k:K ring) v kappa A J D (N:num) P S tt (Z:beal_sm) (R:beal_wp_mux_run)
    i t y.
        beal_wp_mux_run k v kappa A J D N P S tt Z R /\
        i IN D /\ t IN beal_wp_mux_term N P i
        ==> beal_wp_mux_run_phase P S tt Z R i t y IN
            beal_lm_o (beal_sm_lab Z y)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_WP_MUX_RUN_SM) THEN
  MATCH_MP_TAC BEAL_LM_MEM_O_OF_LT THEN
  EXISTS_TAC `tr_arith_fin_place_res_prime (k:K ring) v` THEN
  REPEAT CONJ_TAC THENL
   [ASM_SMT_TAC[BEAL_SM_LAB];
    ASM_SIMP_TAC[BEAL_SM_LAB_RING; BEAL_WP_MUX_RUN_PHASE];
    ASM_SIMP_TAC[BEAL_WP_MUX_RUN_AV_PHASE] THEN
    ASM_SMT_TAC[REAL_EXP_0; REAL_EXP_MONO_LT; REAL_LT_DIV;
      BEAL_WP_MUX_RUN_GAP_POS; BEAL_WP_MUX_RUN_OK; BEAL_SM_B_POS]]);;

let BEAL_WP_MUX_RUN_VAL_PHASE = prove
 (`!(k:K ring) v kappa A J D (N:num) P S tt (Z:beal_sm) (R:beal_wp_mux_run)
    i t.
        beal_wp_mux_run k v kappa A J D N P S tt Z R /\
        i IN D /\ t IN beal_wp_mux_term N P i
        ==> beal_sm_val Z
              (\z. beal_sm_red Z z
                     (beal_wp_mux_run_phase P S tt Z R i t (FST z)))
              (beal_wp_mux_run_gap P S tt i t)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_WP_MUX_RUN_SM) THEN
  REWRITE_TAC[beal_sm_val] THEN
  EXISTS_TAC
   `beal_wp_mux_run_phase (P:beal_wp_mux) S tt (Z:beal_sm)
                          (R:beal_wp_mux_run) i t:I->B` THEN
  SUBGOAL_THEN
   `!y:I. beal_cone_pm_av (beal_lm_pm (beal_sm_lab (Z:beal_sm) y))
            (beal_wp_mux_run_phase (P:beal_wp_mux) S tt Z
                                   (R:beal_wp_mux_run) i t y) =
          exp(--(beal_wp_mux_run_gap P S tt i t / beal_sm_b Z y))`
  ASSUME_TAC THENL
   [GEN_TAC THEN ASM_SIMP_TAC[BEAL_WP_MUX_RUN_AV_PHASE];
    ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [ASM_SMT_TAC[ALWAYS_EVENTUALLY; BEAL_WP_MUX_RUN_PHASE_O; BEAL_CONE_PM_ULTRA;
     BEAL_SM_LAB; BEAL_LM_PM; BEAL_SM_LAB_RING; ABSOLUTE_VALUE_0;
     NONARCHIMEDEAN_IMP_ABSOLUTE_VALUE; REAL_EXP_POS_LT];
    MATCH_MP_TAC ALWAYS_EVENTUALLY THEN REWRITE_TAC[];
    ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN
     `(\y:I. beal_sm_b (Z:beal_sm) y *
             --(lib_rlog
                 (exp(--(beal_wp_mux_run_gap (P:beal_wp_mux) S tt i t /
                         beal_sm_b Z y))))) =
      (\y. beal_wp_mux_run_gap P S tt i t)`
    SUBST1_TAC THENL
     [REWRITE_TAC[FUN_EQ_THM] THEN X_GEN_TAC `y:I` THEN
      SIMP_TAC[LIB_RLOG_POS; REAL_EXP_POS_LT; LOG_EXP] THEN
      FIRST_ASSUM(MP_TAC o SPEC `y:I` o MATCH_MP BEAL_SM_B_POS) THEN
      CONV_TAC REAL_FIELD;
      REWRITE_TAC[REALLIM_CONST]]]);;

let BEAL_WP_MUX_RUN_VAL_SIG_COEFF = prove
 (`!(k:K ring) v kappa A J D (N:num) P S tt (Z:beal_sm) (R:beal_wp_mux_run)
    i (j:num).
        beal_wp_mux_run k v kappa A J D N P S tt Z R /\ i IN D /\ j < N
        ==> beal_sm_val Z (beal_wp_mux_run_sig_coeff P S tt Z R i j)
              (beal_sens_port_slope (beal_wp_mux_sched_port P S tt i) j)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`k:K ring`; `v:K->bool`; `kappa:real`; `A:beal_env`; `J:idx->bool`;
    `D:idx->bool`; `N:num`; `P:beal_wp_mux`; `S:beal_wp_mux_sched`;
    `tt:real`; `Z:beal_sm`; `R:beal_wp_mux_run`; `i:idx`;
    `ixpair (Ixn j) ixnone`] BEAL_WP_MUX_RUN_VAL_PHASE) THEN
  ASM_REWRITE_TAC[BEAL_WP_MUX_MEM_TERM] THEN ANTS_TAC THENL
   [EXISTS_TAC `j:num` THEN REWRITE_TAC[] THEN ASM_ARITH_TAC; ALL_TAC] THEN
  MATCH_MP_TAC EQ_IMP THEN BINOP_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM; beal_wp_mux_run_sig_coeff];
    ASM_SMT_TAC[beal_wp_mux_run_gap; BEAL_WP_MUX_SCORE_CLAUSES;
      BEAL_WP_MUX_SCHED_PORT_CLAUSES; beal_wp_mux_sched_eta]]);;

let BEAL_WP_MUX_RUN_VAL_NOISE_COEFF = prove
 (`!(k:K ring) v kappa A J D (N:num) P S tt (Z:beal_sm) (R:beal_wp_mux_run)
    i (j:num) a.
        beal_wp_mux_run k v kappa A J D N P S tt Z R /\
        i IN D /\ j < N + 1 /\ a IN beal_wp_mux_piece P i
        ==> beal_sm_val Z (beal_wp_mux_run_noise_coeff P S tt Z R i j a)
              (beal_sens_curve_slope
                 (beal_wp_mux_sched_curve k v kappa N P S tt i a) j)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_WP_MUX_RUN_SM) THEN
  SUBGOAL_THEN `beal_wp_win (k:K ring) A (beal_wp_mux_win P i)`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[BEAL_WP_MUX_WIN; BEAL_WP_MUX_RUN_MUX];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:K ring`; `v:K->bool`; `kappa:real`; `Z:beal_sm`;
    `\z:beal_sm_iota.
        beal_sm_red (Z:beal_sm) z
          (beal_wp_mux_run_phase P S tt Z (R:beal_wp_mux_run) i
             (ixpair (Ixn j) (ixsome a)) (FST z))`;
    `\z:beal_sm_iota.
        beal_sm_glob (Z:beal_sm) z
          (beal_wp_win_d (beal_wp_mux_win (P:beal_wp_mux) i):K)`;
    `beal_wp_mux_run_gap (P:beal_wp_mux) S tt i
                         (ixpair (Ixn j) (ixsome a))`;
    `kappa * --(lib_rlog (tr_arith_fin_place_abv (k:K ring) v
                  (beal_wp_win_d (beal_wp_mux_win (P:beal_wp_mux) i))))`]
   BEAL_SM_VAL_MUL) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [ASM_SMT_TAC[BEAL_WP_MUX_RUN_VAL_PHASE; BEAL_WP_MUX_MEM_TERM];
      ASM_SMT_TAC[BEAL_SM_VAL_GLOB; BEAL_WP_WIN_NE; BEAL_WP_WIN_D_INTEGER]];
    ALL_TAC] THEN
  MATCH_MP_TAC EQ_IMP THEN BINOP_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM; beal_wp_mux_run_noise_coeff];
    ASM_SMT_TAC[beal_wp_mux_run_gap; BEAL_WP_MUX_SCORE_CLAUSES;
      BEAL_WP_MUX_SCHED_CURVE_CLAUSES; beal_wp_mux_sched_gamma;
      beal_wp_win_slope]]);;

(* ------------------------------------------------------------------------- *)
(* Typing in the sectors.                                                    *)
(* ------------------------------------------------------------------------- *)

let BEAL_WP_MUX_RUN_SIG_TYPED = prove
 (`!(k:K ring) A J D (N:num) P (Z:beal_sm) (R:beal_wp_mux_run) i.
        beal_wp_mux k A J D N P /\ i IN D
        ==> eventually
              (\z. beal_cone_env_typed A
                     (beal_cut_i (beal_wp_win_cut (beal_wp_mux_win P i)))
                     (beal_wp_mux_run_sig P Z R i z))
              (beal_sm_uu Z)`,
  ASM_SMT_TAC[ALWAYS_EVENTUALLY; BEAL_WP_WIN_TYPED; BEAL_WP_MUX_WIN;
    beal_cone_env_typed; beal_wp_mux_run_sig]);;

let BEAL_WP_MUX_RUN_NOISE_TYPED = prove
 (`!(Z:beal_sm) (R:beal_wp_mux_run) u.
        eventually
          (\z. beal_cone_env_typed (beal_wp_mux_run_atom R u z)
                 (beal_wp_mux_piece_val (ixsnd (ixsnd u)))
                 (beal_wp_mux_run_noise Z R z))
          (beal_sm_uu Z)`,
  REPEAT GEN_TAC THEN MATCH_MP_TAC ALWAYS_EVENTUALLY THEN
  REWRITE_TAC[BEAL_WP_MUX_RUN_ATOM_APPLY; BEAL_CONE_ENV_TYPED_ATOM]);;

(* Lemma: the mixed signal depends on the pages only up to the relation of   *)
(* A in the sector of the sensor                                             *)
let BEAL_SENS_PHASE_SIG_MIX_CONGR = prove
 (`!(k:K ring) A J D (N:num) P S tt (Z:beal_sm) (R:beal_wp_mux_run) i z x y.
        beal_wp_mux k A J D N P /\ i IN D /\
        beal_cone_env_typed A
          (beal_cut_i (beal_wp_win_cut (beal_wp_mux_win P i)))
          (beal_wp_mux_run_sig P Z R i z) /\
        (!s. s IN J
             ==> beal_cone_env_rel A
                   (beal_cut_i (beal_wp_win_cut (beal_wp_mux_win P i)))
                   (ixapp J x s) (ixapp J y s))
        ==> beal_wp_mux_run_sig_mix J N P S tt Z R i z x =
            beal_wp_mux_run_sig_mix J N P S tt Z R i z y`,
  ASM_SMT_TAC[beal_cone_env_typed; beal_wp_mux_run_sig_mix; RING_SUM_EQ;
    BEAL_WP_MUX_PAGE]);;

let BEAL_WP_MUX_RUN_SIG_MIX_TYPED = prove
 (`!(k:K ring) v kappa A J D (N:num) P S tt (Z:beal_sm) (R:beal_wp_mux_run)
    i.
        beal_wp_mux_run k v kappa A J D N P S tt Z R /\ FINITE J /\ i IN D
        ==> eventually
              (\z. beal_cone_env_typed (beal_wp_mux_run_page_env A J z)
                     (beal_cut_i (beal_wp_win_cut (beal_wp_mux_win P i)))
                     (beal_wp_mux_run_sig_mix J N P S tt Z R i z))
              (beal_sm_uu Z)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_WP_MUX_RUN_MUX) THEN
  MP_TAC(SPEC_ALL BEAL_WP_MUX_RUN_SIG_TYPED) THEN
  ASM_SMT_TAC[EVENTUALLY_MONO; beal_cone_env_typed;
    beal_wp_mux_run_page_env; BEAL_CONE_ENV_PI;
    BEAL_SENS_PHASE_SIG_MIX_CONGR]);;

let BEAL_WP_MUX_RUN_MIX_TYPED = prove
 (`!(k:K ring) v kappa A J D (N:num) P S tt (Z:beal_sm) (R:beal_wp_mux_run)
    i.
        beal_wp_mux_run k v kappa A J D N P S tt Z R /\
        FINITE J /\ FINITE D /\ i IN D
        ==> eventually
              (\z. beal_cone_env_typed (beal_wp_mux_run_env A J D N P R z)
                     (beal_cut_i (beal_wp_win_cut (beal_wp_mux_win P i)))
                     (beal_wp_mux_run_mix J D N P S tt Z R i z))
              (beal_sm_uu Z)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_WP_MUX_RUN_MUX) THEN
  MP_TAC(SPEC_ALL BEAL_WP_MUX_RUN_SIG_TYPED) THEN
  ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC(REWRITE_RULE[IMP_CONJ] EVENTUALLY_MONO) THEN
  X_GEN_TAC `z:beal_sm_iota` THEN REWRITE_TAC[] THEN DISCH_TAC THEN
  GEN_REWRITE_TAC I [beal_cone_env_typed] THEN
  ASM_SIMP_TAC[BEAL_WP_MUX_RUN_ENV_RIG; BEAL_WP_MUX_RIG_ENV_REL] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[beal_wp_mux_run_mix] THEN BINOP_TAC THENL
   [ASM_SMT_TAC[BEAL_SENS_PHASE_SIG_MIX_CONGR];
    ALL_TAC] THEN
  MATCH_MP_TAC RING_SUM_EQ THEN ASM_SMT_TAC[beal_wp_mux_run_noise_mix;
    RING_SUM_EQ; BEAL_WP_MUX_MEM_NOISE; TR_BASIC_IXPAIR;
    beal_wp_mux_sector; BEAL_WP_MUX_PIECE_LE]);;

(* ------------------------------------------------------------------------- *)
(* Levels and radial profiles.                                               *)
(* ------------------------------------------------------------------------- *)

let BEAL_WP_MUX_RUN_RAISE_NONNEG = prove
 (`!(k:K ring) v kappa A J D (N:num) P S tt (Z:beal_sm) (R:beal_wp_mux_run)
    s.
        beal_wp_mux_run k v kappa A J D N P S tt Z R /\ s IN J
        ==> &0 <= beal_wp_mux_sched_raise_by P S tt s`,
  ASM_SMT_TAC[beal_wp_mux_sched_raise_by; REAL_LE_MUL; BEAL_WP_MUX_OFF_POS;
    BEAL_WP_MUX_RUN_MUX; BEAL_WP_MUX_SCHED_POS;
    BEAL_WP_MUX_RUN_SCHED; BEAL_WP_MUX_SCHED_OK_T_POS; BEAL_WP_MUX_RUN_OK]);;

let BEAL_WP_MUX_RUN_AT_SLOT = prove
 (`!(k:K ring) A J D (N:num) P S tt i (j:num).
        beal_wp_mux k A J D N P /\ i IN D /\ j < N
        ==> beal_wp_mux_sched_raise_by P S tt (beal_wp_mux_page P i j) =
            beal_sens_port_level (beal_wp_mux_sched_port P S tt i) j`,
  ASM_SMT_TAC[beal_wp_mux_sched_raise_by; BEAL_WP_MUX_SCHED_PORT_CLAUSES;
    BEAL_WP_MUX_PAGE_OFF]);;

let BEAL_WP_MUX_RUN_LEVEL_NONNEG = prove
 (`!(k:K ring) v kappa A J D (N:num) P S tt (Z:beal_sm) (R:beal_wp_mux_run)
    u.
        beal_wp_mux_run k v kappa A J D N P S tt Z R /\
        u IN beal_wp_mux_noise D N P
        ==> &0 <= beal_wp_mux_level N P (beal_wp_mux_sched_h S) tt u`,
  REPEAT GEN_TAC THEN REWRITE_TAC[BEAL_WP_MUX_MEM_NOISE; RIGHT_AND_EXISTS_THM;
    LEFT_IMP_EXISTS_THM] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[] THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_WP_MUX_RUN_OK) THEN
  MP_TAC(ISPECL
   [`N:num`; `beal_wp_mux_sched_curve (k:K ring) v kappa N P S tt i a`;
    `j:num`] BEAL_SENS_CURVE_VALID_LEVEL) THEN
  ASM_SMT_TAC[BEAL_WP_MUX_SCHED_CURVE_CLAUSES; BEAL_WP_MUX_SCHED_OK_CURVE]);;

let BEAL_WP_MUX_RUN_RADIAL_FULL = prove
 (`!(k:K ring) v kappa D (N:num) P S tt i a.
        beal_wp_mux_sched_ok k v kappa D N P S tt /\
        i IN D /\ a IN beal_wp_mux_piece P i
        ==> beal_prof_radial (&0)
              (beal_wp_mux_run_full k v kappa N P S tt i a)`,
  ASM_SMT_TAC[beal_wp_mux_run_full; BEAL_SENS_CURVE_VALID_RADIAL_FULL;
    BEAL_WP_MUX_SCHED_OK_CURVE]);;

let BEAL_WP_MUX_RUN_RADIAL_CAP = prove
 (`!(k:K ring) v kappa D (N:num) P S tt i a.
        beal_wp_mux_sched_ok k v kappa D N P S tt /\
        i IN D /\ a IN beal_wp_mux_piece P i
        ==> beal_prof_radial (&0)
              (beal_wp_mux_run_cap k v kappa N P S tt i a)`,
  ASM_SMT_TAC[beal_wp_mux_run_cap; BEAL_SENS_CURVE_VALID_RADIAL_CAP;
    BEAL_WP_MUX_SCHED_OK_CURVE]);;

let BEAL_WP_MUX_RUN_RADIAL_EXTRA = prove
 (`!(k:K ring) v kappa D (N:num) P S tt u.
        beal_wp_mux_sched_ok k v kappa D N P S tt /\
        u IN beal_wp_mux_noise D N P
        ==> beal_prof_radial (&0)
              (beal_wp_mux_run_extra_mode k v kappa N P S tt u)`,
  ASM_SMT_TAC[BEAL_WP_MUX_MEM_NOISE; beal_wp_mux_run_extra_mode;
    TR_BASIC_IXPAIR;
    BEAL_SENS_CURVE_VALID_RADIAL_COMP; BEAL_WP_MUX_SCHED_OK_CURVE]);;

let BEAL_WP_MUX_RUN_RADIAL_WIN = prove
 (`!(k:K ring) v kappa D (N:num) P S tt u.
        beal_wp_mux_sched_ok k v kappa D N P S tt /\
        u IN beal_wp_mux_noise D N P
        ==> beal_prof_radial (&0)
              (beal_wp_mux_run_win_mode k v kappa N P S tt u)`,
  ASM_SMT_TAC[BEAL_WP_MUX_MEM_NOISE; beal_wp_mux_run_win_mode; TR_BASIC_IXPAIR;
    BEAL_SENS_CURVE_VALID_RADIAL_FULL; BEAL_WP_MUX_SCHED_OK_CURVE]);;

let BEAL_WP_MUX_RUN_RADIAL_EAR = prove
 (`!(k:K ring) v kappa A J D (N:num) P S tt (Z:beal_sm) (R:beal_wp_mux_run)
    u f.
        beal_wp_mux_run k v kappa A J D N P S tt Z R /\
        u IN beal_wp_mux_noise D N P /\ beal_prof_radial (&0) f
        ==> beal_prof_radial (&0)
              (beal_wp_mux_run_ear k v kappa N P S tt u f)`,
  ASM_SMT_TAC[beal_wp_mux_run_ear; BEAL_SENS_RADIAL_LISTEN;
    BEAL_WP_MUX_RUN_LEVEL_NONNEG; BEAL_WP_MUX_MEM_NOISE; TR_BASIC_IXPAIR;
      BEAL_SENS_CURVE_VALID_SLOPE;
    BEAL_WP_MUX_SCHED_OK_CURVE; BEAL_WP_MUX_RUN_OK]);;

type_invention_error := false;;
