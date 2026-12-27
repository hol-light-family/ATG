(* ========================================================================= *)
(* Taking the large-spacing limit: the sensor formula of a protocol, given   *)
(* the bracket estimate for all its runs. The curves and ports of a schedule *)
(* are those of a trajectory (the path of a piece), so the bookkeeping       *)
(* conditions hold for all large T, the slot errors tend to 0 and the exact  *)
(* residual reduction (the adjustment) tends to the correction; for a run    *)
(* the baseline minus the backing is the adjustment, and the bracket gives   *)
(* the formula within eps.                                                   *)
(*                                                                           *)
(*   beal_wp_mux_sched_path N P S i a                                        *)
(*                                 the path of the piece a of sensor i, a    *)
(*                                 trajectory (a literal tuple)              *)
(*   beal_wp_mux_sched_adjustment k v kappa D N P S tt                       *)
(*                                 the adjustment, a real                    *)
(* (Prefixes beal_wp_mux_sched_ for schedules and beal_wp_mux_run_ for runs, *)
(* as in Beal/beal_sensor_bracket.ml; the arguments are those needed of k v  *)
(* kappa A J D N P S tt Z R, then the others.)                               *)
(* The theorems: BEAL_WP_MUX_SCHED_PATH_CLAUSES (the components of the       *)
(* path), BEAL_WP_MUX_SCHED_PATH (the path is a trajectory),                 *)
(* BEAL_WP_MUX_SCHED_PATH_CURVE, _OFF_CORE, BEAL_WP_MUX_SCHED_PORT_PATH (the *)
(* port of a schedule is the port of the path of the core piece),            *)
(* _SENT_CORE, _TARGET_CORE, _EVENTUALLY_OK, _TENDS_SLOT_ERR,                *)
(* _TENDS_SUM_ZERO, _TENDS_ERROR,                                            *)
(* _TENDS_ADJUSTMENT, BEAL_WP_MUX_SCHED_OK_ZOOM_REDUCTION,                   *)
(* BEAL_WP_MUX_RUN_ADJUSTMENT_EQ, BEAL_WP_MUX_RUN_FINAL_BOUND,               *)
(* BEAL_WP_MUX_FORMULA_LIMIT.                                                *)
(*                                                                           *)
(* Encoding (Beal/beal_sensor_bracket.ml, Beal/beal_sensor_trajectory.ml).   *)
(* - beal_wp_mux_sched_path is the LITERAL tuple (B,h,off,top) :             *)
(*   beal_sens_trajectory with off = if the piece is the core sector then    *)
(*   start i else &N and top = \j. if the piece is the core sector then (if  *)
(*   j = N then &0 else top i j) else &0 (the form of                        *)
(*   Beal/beal_sensor_power_sensors.ml). That the piece a is the core sector *)
(*   is beal_wp_mux_piece_val a = beal_cut_j (beal_wp_win_cut                *)
(*   (beal_wp_mux_win P i)). That the path is valid (beal_sens_trajectory N) *)
(*   is BEAL_WP_MUX_SCHED_PATH.                                              *)
(* - A family g of N+1 reals is g:num->real; the gamma and the eta of the    *)
(*   sensor i are the partial applications beal_wp_mux_sched_gamma k v kappa *)
(*   P S i and beal_wp_mux_sched_eta S i; what a trajectory sends, its       *)
(*   target and its reduction are beal_sens_trajectory_sent N,               *)
(*   beal_sens_trajectory_target, beal_sens_trajectory_reduction N.          *)
(* - BEAL_WP_MUX_SCHED_PATH_CURVE, _OFF_CORE, _SENT_CORE are HOL equations   *)
(*   for all arguments (no hypothesis, no index bound);                      *)
(*   BEAL_WP_MUX_SCHED_TARGET_CORE needs j < N (the top of the path at j = N *)
(*   is 0).                                                                  *)
(* - A limit as the real T grows is (f ---> l) at_posinfinity; for all large *)
(*   T is eventually .. at_posinfinity; a limit along the net of the scaled  *)
(*   model is (f ---> l) (beal_sm_u Z). The integral against the logarithmic *)
(*   measure is beal_meas_integral_on beal_prof_log_haar (:real); the        *)
(*   integral against the Bose measure of the laboratory at y is             *)
(*   beal_meas_integral_on (beal_lm_mu (beal_sm_lab Z y)                     *)
(*   (beal_wp_mux_piece_val a) (beal_sm_b Z y)) (:real). The mass of the     *)
(*   piece is beal_cone_sector_mass (beal_wp_mux_piece_val a).               *)
(* - Asymptotic quantities are sequences I->real; equality is beal_asym_eq   *)
(*   (beal_sm_u Z); a constant a is \y. a; the absolute value of an          *)
(*   asymptotic quantity is the pointwise absolute value of the              *)
(*   representative; so the conclusion of BEAL_WP_MUX_RUN_FINAL_BOUND is     *)
(*   LITERALLY the conclusion inside beal_wp_mux_formula at the components   *)
(*   of the run (beal_wp_mux_run_raw, beal_wp_mux_run_protocol unfold to     *)
(*   them).                                                                  *)
(* - BEAL_WP_MUX_FORMULA_LIMIT proves the sensor formula for the protocol of *)
(*   its statement: its conclusion is beal_wp_mux_formula (:A) (:B) (:I) k A *)
(*   J D N P (Beal/beal_sensor_formula.ml) and its hypothesis is the bracket *)
(*   for ALL runs of P at the same types A, B, I (all v, kappa, schedules S, *)
(*   T, scaled models Z and runs R). In the proof the schedule is the        *)
(*   literal tuple (h,de,be) and the run the literal tuple                   *)
(*   (live,b,ka,e,sg,z) (BEAL_WP_MUX_SCHED_TUPLE, BEAL_WP_MUX_RUN_MK).       *)
(* - The Bose laws: BEAL_WP_MUX_SCHED_OK_ZOOM_REDUCTION uses the law         *)
(*   BEAL_BOSE_TENDS_MU of Beal/beal_bose_existence.ml; it and               *)
(*   BEAL_WP_MUX_RUN_ADJUSTMENT_EQ, BEAL_WP_MUX_RUN_FINAL_BOUND,             *)
(*   BEAL_WP_MUX_FORMULA_LIMIT, which rest on it, have the typing only.      *)
(* - Hypotheses. v and kappa enter the statements on schedules only through  *)
(*   the real numbers beal_wp_win_slope k w v kappa: these statements hold   *)
(*   for every v and kappa and for every field, so they have neither v IN    *)
(*   tr_arith_fin_place k nor number_field k; P and S are typed by           *)
(*   beal_wp_mux k A J D N P and beal_wp_mux_sched S where the statement is  *)
(*   not proved without them. BEAL_WP_MUX_FORMULA_LIMIT has number_field k   *)
(*   and the finiteness hypotheses of the law BEAL_WP_SENSOR_FORMULA.        *)
(* - BEAL_WP_MUX_SCHED_TENDS_SUM_ZERO is stated for a finite set s:C->bool.  *)
(* The proofs of four of them. BEAL_WP_MUX_SCHED_EVENTUALLY_OK: finite       *)
(* conjunctions over D, the pieces and the slots                             *)
(* (RH_PRICE_LIMIT_FORALL of Tensor/rh_price_limit.ml,                       *)
(* BEAL_SENS_EVENTUALLY_FORALL_LT) of BEAL_SENS_TRAJECTORY_EVENTUALLY_CURVE  *)
(* (at gamma i and at 0, through BEAL_WP_MUX_SCHED_PATH_CURVE),              *)
(* _EVENTUALLY_PORT (BEAL_WP_MUX_SCHED_OFF_CORE), _EVENTUALLY_WINDOW         *)
(* (BEAL_WP_MUX_SCHED_SENT_CORE), _EVENTUALLY_EXTERIOR (the offset of a      *)
(* piece other than the core is &N < start i),                               *)
(* BEAL_WP_MUX_EVENTUALLY_FLOOR_SCORE_LT and EVENTUALLY_AT_POSINFINITY for 0 *)
(* < T. BEAL_WP_MUX_SCHED_TENDS_ADJUSTMENT: REALLIM_SUM twice,               *)
(* BEAL_SENS_TRAJECTORY_TENDS_REDUCTION at the path, the mass of the sector  *)
(* as the sum of the masses of the parts (BEAL_CUT_PARTITION_PARTS and       *)
(* BEAL_CONE_SECTOR_PARTITION_MASS; the coding of the pieces is injective),  *)
(* BEAL_SENS_SUM_PROB. BEAL_WP_MUX_SCHED_OK_ZOOM_REDUCTION:                  *)
(* BEAL_BOSE_TENDS_MU along beal_sm_u Z (BEAL_SM_TENDSTO_B, BEAL_SM_LAB) at  *)
(* the reduction, integrable by BEAL_SENS_TRAJECTORY_INTEGRABLE_REDUCTION    *)
(* (BEAL_WP_MUX_SCHED_PATH_CURVE; BEAL_WP_MUX_SCHED_OK_NOMINAL,              *)
(* BEAL_WP_MUX_SCHED_OK_CURVE), and BEAL_MEAS_INTEGRAL_SUB with              *)
(* BEAL_SENS_INTEGRAL_READY                                                  *)
(* (BEAL_SENS_CURVE_VALID_RADIAL_RESID). BEAL_WP_MUX_RUN_ADJUSTMENT_EQ:      *)
(* BEAL_ASYM_EQ_CONST; unfold the baseline, the base cost and the backing:   *)
(* the first two summands cancel, the third is a finite sum of the limits of *)
(* BEAL_WP_MUX_SCHED_OK_ZOOM_REDUCTION. BEAL_WP_MUX_FORMULA_LIMIT rests on   *)
(* them through BEAL_WP_MUX_SCHED_TENDS_ERROR, BEAL_WP_MUX_RUN_FINAL_BOUND   *)
(* and BEAL_WP_MUX_RUN_MK.                                                   *)
(* Inputs: Beal/beal_sensor_bracket.ml (schedules, the bookkeeping           *)
(* conditions, slot errors, runs, the bracket; through it the formula, the   *)
(* baseline, the correction), Beal/beal_probe_calculus_partition.ml (the     *)
(* mass of a partition), Beal/beal_sensor_depth.ml                           *)
(* (beal_sens_trajectory_sent, beal_sens_trajectory_target,                  *)
(* BEAL_SENS_TRAJECTORY_TENDS_SENT, _EVENTUALLY_WINDOW,                      *)
(* _EVENTUALLY_EXTERIOR), Beal/beal_sensor_measure.ml                        *)
(* (BEAL_SENS_INTEGRAL_READY), Beal/beal_sensor_reduction.ml                 *)
(* (beal_sens_trajectory_reduction,                                          *)
(* BEAL_SENS_TRAJECTORY_INTEGRABLE_REDUCTION, _TENDS_REDUCTION),             *)
(* Beal/beal_bose_existence.ml (the Bose laws: BEAL_BOSE_TENDS_MU).          *)
(* Arithmetic priority: real. Every index binder is annotated (j:num).       *)
(* ========================================================================= *)
(* Pruned for this repository: 18 of the 19 theorems of this file are kept.  *)

type_invention_error := false;;
needs "Beal/pbeal_prelude.ml";;
needs "Beal/beal_prelude.ml";;
needs "Beal/beal_sensor_bracket.ml";;
needs "Beal/beal_probe_calculus_partition.ml";;
needs "Beal/beal_sensor_depth.ml";;
needs "Beal/beal_sensor_measure.ml";;
needs "Beal/beal_sensor_reduction.ml";;
needs "Beal/beal_bose_existence.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* Schedules: the path of a piece.                                           *)
(* ------------------------------------------------------------------------- *)

(* The trajectory of the piece a of sensor i (a literal tuple) *)
let beal_wp_mux_sched_path = new_definition
 `beal_wp_mux_sched_path (N:num) (P:beal_wp_mux) (S:beal_wp_mux_sched)
                         (i:idx) (a:idx) =
    ((beal_wp_mux_base P i,
      beal_wp_mux_sched_h S,
      (if beal_wp_mux_piece_val a =
          beal_cut_j (beal_wp_win_cut (beal_wp_mux_win P i))
       then beal_wp_mux_start P i else &N),
      (\j:num. if beal_wp_mux_piece_val a =
                  beal_cut_j (beal_wp_win_cut (beal_wp_mux_win P i))
               then (if j = N then &0 else beal_wp_mux_top P i j)
               else &0)):beal_sens_trajectory)`;;

(* The components of the path *)
let BEAL_WP_MUX_SCHED_PATH_CLAUSES = prove
 (`!(N:num) (P:beal_wp_mux) S i a.
        beal_sens_trajectory_b (beal_wp_mux_sched_path N P S i a) =
        beal_wp_mux_base P i /\
        beal_sens_trajectory_h (beal_wp_mux_sched_path N P S i a) =
        beal_wp_mux_sched_h S /\
        beal_sens_trajectory_off (beal_wp_mux_sched_path N P S i a) =
        (if beal_wp_mux_piece_val a =
            beal_cut_j (beal_wp_win_cut (beal_wp_mux_win P i))
         then beal_wp_mux_start P i else &N) /\
        (!j:num. beal_sens_trajectory_top (beal_wp_mux_sched_path N P S i a)
                                          j =
                 if beal_wp_mux_piece_val a =
                    beal_cut_j (beal_wp_win_cut (beal_wp_mux_win P i))
                 then (if j = N then &0 else beal_wp_mux_top P i j)
                 else &0)`,
  REWRITE_TAC[beal_wp_mux_sched_path; BEAL_SENS_TRAJECTORY_TUPLE]);;

(* The path is a trajectory *)
let BEAL_WP_MUX_SCHED_PATH = prove
 (`!(k:K ring) A J D (N:num) P S i a.
        beal_wp_mux k A J D N P /\ beal_wp_mux_sched S /\ i IN D
        ==> beal_sens_trajectory N (beal_wp_mux_sched_path N P S i a)`,
  ASM_SMT_TAC[beal_sens_trajectory; BEAL_WP_MUX_SCHED_PATH_CLAUSES; BEAL_WP_MUX_SCHED_POS;
    BEAL_WP_MUX_START_GT]);;

(* for all arguments *)
let BEAL_WP_MUX_SCHED_PATH_CURVE = prove
 (`!(N:num) (P:beal_wp_mux) S tt g i a.
        beal_wp_mux_curve N P (beal_wp_mux_sched_h S) tt g i a =
        beal_sens_trajectory_curve (beal_wp_mux_sched_path N P S i a) g tt`,
  ASM_SMT_TAC[beal_wp_mux_curve; beal_sens_trajectory_curve; BEAL_WP_MUX_SCHED_PATH_CLAUSES;
    PAIR_EQ; beal_wp_mux_height; beal_wp_mux_floor_score; BEAL_WP_MUX_LEVEL_MK;
    beal_wp_mux_coeff_score; beal_sens_rate]);;

let BEAL_WP_MUX_SCHED_OFF_CORE = prove
 (`!(N:num) (P:beal_wp_mux) S i.
        beal_sens_trajectory_off
          (beal_wp_mux_sched_path N P S i (beal_wp_mux_core P i)) =
        beal_wp_mux_start P i`,
  REWRITE_TAC[BEAL_WP_MUX_SCHED_PATH_CLAUSES; BEAL_WP_MUX_CORE_VAL]);;

(* The port of a schedule is the port of the path of the core piece (a step  *)
(* of the proofs of BEAL_WP_MUX_SCHED_SENT_CORE and                          *)
(* BEAL_WP_MUX_SCHED_EVENTUALLY_OK)                                          *)
let BEAL_WP_MUX_SCHED_PORT_PATH = prove
 (`!(N:num) (P:beal_wp_mux) S tt i.
        beal_wp_mux_sched_port P S tt i =
        beal_sens_trajectory_port
          (beal_wp_mux_sched_path N P S i (beal_wp_mux_core P i))
          (beal_wp_mux_start P i) (beal_wp_mux_sched_eta S i) tt`,
  REWRITE_TAC[beal_wp_mux_sched_port; beal_sens_trajectory_port;
              BEAL_WP_MUX_SCHED_PATH_CLAUSES; beal_wp_mux_coeff_score;
              beal_sens_rate]);;

(* for all arguments *)
let BEAL_WP_MUX_SCHED_SENT_CORE = prove
 (`!(k:K ring) v kappa (N:num) P S tt lower i (j:num).
        beal_wp_mux_sched_depth k v kappa N P S tt lower i j =
        beal_sens_trajectory_sent N
          (beal_wp_mux_sched_path N P S i (beal_wp_mux_core P i))
          (beal_wp_mux_sched_gamma k v kappa P S i)
          (beal_wp_mux_sched_eta S i) lower j tt`,
  REWRITE_TAC[beal_wp_mux_sched_depth; beal_sens_trajectory_sent;
              BEAL_WP_MUX_SCHED_OFF_CORE; GSYM BEAL_WP_MUX_SCHED_PORT_PATH; beal_wp_mux_sched_curve;
              BEAL_WP_MUX_SCHED_PATH_CURVE]);;

let BEAL_WP_MUX_SCHED_TARGET_CORE = prove
 (`!(k:K ring) v kappa (N:num) P S i (j:num).
        j < N
        ==> beal_wp_mux_sched_target k v kappa P S i j =
            beal_sens_trajectory_target
              (beal_wp_mux_sched_path N P S i (beal_wp_mux_core P i))
              (beal_wp_mux_sched_gamma k v kappa P S i)
              (beal_wp_mux_sched_eta S i) j`,
  ASM_SMT_TAC[beal_wp_mux_sched_target; beal_sens_trajectory_target; BEAL_WP_MUX_SCHED_PATH_CLAUSES;
    BEAL_WP_MUX_CORE_VAL; beal_wp_mux_band; beal_wp_mux_sched_gamma; beal_wp_mux_sched_eta]);;

(* ------------------------------------------------------------------------- *)
(* The limits as the spacing grows.                                          *)
(* ------------------------------------------------------------------------- *)

let BEAL_WP_MUX_SCHED_EVENTUALLY_OK = prove
 (`!(k:K ring) v kappa A J D (N:num) P S.
        beal_wp_mux k A J D N P /\ beal_wp_mux_sched S /\ FINITE D
        ==> eventually (\tt. beal_wp_mux_sched_ok k v kappa D N P S tt)
                       at_posinfinity`,
  let i_tac =
    REWRITE_TAC[IMP_CONJ; RIGHT_FORALL_IMP_THM] THEN
    MATCH_MP_TAC RH_PRICE_LIMIT_FORALL THEN
    ASM_REWRITE_TAC[] THEN X_GEN_TAC `i:idx` THEN DISCH_TAC in
  let a_tac =
    MATCH_MP_TAC RH_PRICE_LIMIT_FORALL THEN
    REWRITE_TAC[BEAL_WP_MUX_PIECE_FINITE] THEN
    X_GEN_TAC `a:idx` THEN DISCH_TAC in
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[beal_wp_mux_sched_ok; EVENTUALLY_AND] THEN REPEAT CONJ_TAC THENL
   [REWRITE_TAC[EVENTUALLY_AT_POSINFINITY] THEN EXISTS_TAC `&1` THEN
    REAL_ARITH_TAC;
    ASM_SIMP_TAC[BEAL_WP_MUX_EVENTUALLY_FLOOR_SCORE_LT; BEAL_WP_MUX_SCHED_POS];
    i_tac THEN a_tac THEN
    REWRITE_TAC[beal_wp_mux_sched_curve; BEAL_WP_MUX_SCHED_PATH_CURVE] THEN
    MATCH_MP_TAC BEAL_SENS_TRAJECTORY_EVENTUALLY_CURVE THEN ASM_SIMP_TAC[BEAL_WP_MUX_SCHED_PATH];
    i_tac THEN a_tac THEN
    REWRITE_TAC[BEAL_WP_MUX_SCHED_PATH_CURVE] THEN
    MATCH_MP_TAC BEAL_SENS_TRAJECTORY_EVENTUALLY_CURVE THEN ASM_SIMP_TAC[BEAL_WP_MUX_SCHED_PATH];
    i_tac THEN
    ONCE_REWRITE_TAC[ISPEC `N:num` BEAL_WP_MUX_SCHED_PORT_PATH] THEN
    MATCH_MP_TAC BEAL_SENS_TRAJECTORY_EVENTUALLY_PORT THEN
    ASM_SIMP_TAC[BEAL_WP_MUX_SCHED_OFF_CORE; REAL_LE_REFL; BEAL_WP_MUX_SCHED_PATH];
    REWRITE_TAC[FORALL_BOOL_THM; EVENTUALLY_AND] THEN CONJ_TAC THEN i_tac THEN
    ASM_SIMP_TAC[BEAL_SENS_EVENTUALLY_FORALL_LT; BEAL_WP_MUX_SCHED_SENT_CORE;
      BEAL_SENS_TRAJECTORY_EVENTUALLY_WINDOW; BEAL_WP_MUX_SCHED_PATH];
    i_tac THEN MATCH_MP_TAC BEAL_SENS_EVENTUALLY_FORALL_LT THEN
    X_GEN_TAC `j:num` THEN DISCH_TAC THEN REWRITE_TAC[] THEN a_tac THEN
    ASM_CASES_TAC `a = beal_wp_mux_core (P:beal_wp_mux) i` THEN
    ASM_SIMP_TAC[EVENTUALLY_TRUE; beal_wp_mux_sched_curve; BEAL_WP_MUX_SCHED_PATH_CURVE] THEN
    SUBGOAL_THEN
     `!tt. beal_wp_mux_sched_port (P:beal_wp_mux) S tt i =
           beal_sens_trajectory_port (beal_wp_mux_sched_path N P S i a)
             (beal_wp_mux_start P i) (beal_wp_mux_sched_eta S i) tt`
    (fun th -> REWRITE_TAC[th]) THENL
     [REWRITE_TAC[beal_wp_mux_sched_port; beal_sens_trajectory_port;
                  BEAL_WP_MUX_SCHED_PATH_CLAUSES; beal_wp_mux_coeff_score;
                  beal_sens_rate];
      ALL_TAC] THEN
    ASM_SMT_TAC[BEAL_SENS_TRAJECTORY_EVENTUALLY_EXTERIOR; BEAL_WP_MUX_SCHED_PATH_CLAUSES;
      BEAL_WP_MUX_MEM_PIECE; beal_wp_mux_core; BEAL_WP_MUX_PIECE_VAL_MK; BEAL_WP_MUX_START_GT;
        BEAL_WP_MUX_SCHED_PATH]]);;

let BEAL_WP_MUX_SCHED_TENDS_SLOT_ERR = prove
 (`!(k:K ring) v kappa A J D (N:num) P S lower i (j:num).
        beal_wp_mux k A J D N P /\ beal_wp_mux_sched S /\ i IN D /\ j < N
        ==> ((\tt. beal_wp_mux_sched_slot_err k v kappa N P S tt lower i j)
             ---> &0) at_posinfinity`,
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[beal_wp_mux_sched_slot_err; BEAL_WP_MUX_SCHED_TARGET_CORE;
    BEAL_WP_MUX_SCHED_SENT_CORE] THEN
  MP_TAC(ISPECL
   [`N:num`;
    `beal_wp_mux_sched_path N (P:beal_wp_mux) S i (beal_wp_mux_core P i)`;
    `beal_wp_mux_sched_gamma (k:K ring) v kappa P S i`;
    `beal_wp_mux_sched_eta S i`; `lower:bool`; `j:num`]
   BEAL_SENS_TRAJECTORY_TENDS_SENT) THEN
  ASM_SMT_TAC[BEAL_WP_MUX_SCHED_PATH; REALLIM_LMUL]);;

let BEAL_WP_MUX_SCHED_TENDS_SUM_ZERO = prove
 (`!(s:C->bool) (f:real->C->real).
        FINITE s /\
        (!j. j IN s ==> ((\tt. f tt j) ---> &0) at_posinfinity)
        ==> ((\tt. sum s (f tt)) ---> &0) at_posinfinity`,
  MATCH_ACCEPT_TAC REALLIM_NULL_SUM);;

let BEAL_WP_MUX_SCHED_TENDS_ERROR = prove
 (`!(k:K ring) v kappa A J D (N:num) P S lower.
        beal_wp_mux k A J D N P /\ beal_wp_mux_sched S /\
        FINITE D /\ FINITE J
        ==> ((\tt. beal_wp_mux_sched_error k v kappa J D N P S tt lower)
             ---> &0) at_posinfinity`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[beal_wp_mux_sched_error] THEN
  MATCH_MP_TAC BEAL_WP_MUX_SCHED_TENDS_SUM_ZERO THEN ASM_SIMP_TAC[BEAL_WP_MUX_SCHED_TENDS_SUM_ZERO;
    FINITE_NUMSEG_LT; IN_ELIM_THM; BEAL_WP_MUX_SCHED_TENDS_SLOT_ERR]);;

(* The adjustment: exact residual reduction, across sensors and pieces *)
let beal_wp_mux_sched_adjustment = new_definition
 `beal_wp_mux_sched_adjustment (k:K ring) (v:K->bool) (kappa:real)
                               (D:idx->bool) (N:num) (P:beal_wp_mux)
                               (S:beal_wp_mux_sched) (tt:real) =
    sum D (\i. sum (beal_wp_mux_piece P i)
                   (\a. beal_cone_sector_mass (beal_wp_mux_piece_val a) *
                        beal_meas_integral_on beal_prof_log_haar (:real)
                          (beal_sens_trajectory_reduction N
                             (beal_wp_mux_sched_path N P S i a)
                             (beal_wp_mux_sched_gamma k v kappa P S i) tt)))`;;

let BEAL_WP_MUX_SCHED_TENDS_ADJUSTMENT = prove
 (`!(k:K ring) v kappa A J D (N:num) P S.
        beal_wp_mux k A J D N P /\ beal_wp_mux_sched S /\ FINITE D
        ==> ((\tt. beal_wp_mux_sched_adjustment k v kappa D N P S tt)
             ---> beal_wp_mux_correction k D N P v kappa
                    (beal_wp_mux_sched_beta S)) at_posinfinity`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[beal_wp_mux_sched_adjustment; beal_wp_mux_correction] THEN
  MATCH_MP_TAC REALLIM_SUM THEN ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `i:idx` THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `beal_wp_mux_weight (P:beal_wp_mux) i *
    (sum {j:num | j < N + 1}
         (\j. beal_sens_prob N (beal_wp_mux_base P i) j *
              beal_wp_mux_sched_beta S i j) +
     beal_wp_win_slope (k:K ring) (beal_wp_mux_win P i) v kappa) =
    sum (beal_wp_mux_piece P i)
        (\a. beal_cone_sector_mass (beal_wp_mux_piece_val a) *
             sum {j:num | j < N + 1}
                 (\j. beal_sens_prob N
                        (beal_sens_trajectory_b
                           (beal_wp_mux_sched_path N P S i a)) j *
                      beal_wp_mux_sched_gamma k v kappa P S i j) /
             beal_band_lo
               (beal_sens_trajectory_b (beal_wp_mux_sched_path N P S i a)))`
  SUBST1_TAC THENL
   [REWRITE_TAC[BEAL_WP_MUX_SCHED_PATH_CLAUSES; SUM_RMUL; beal_wp_mux_weight;
                beal_wp_mux_sched_gamma; REAL_ADD_LDISTRIB] THEN
    SIMP_TAC[SUM_ADD; FINITE_NUMSEG_LT; SUM_RMUL; BEAL_SENS_SUM_PROB;
             REAL_MUL_LID] THEN
    SUBGOAL_THEN
     `sum (beal_wp_mux_piece (P:beal_wp_mux) i)
          (\a. beal_cone_sector_mass (beal_wp_mux_piece_val a)) =
      beal_cone_sector_mass
        (beal_cut_i (beal_wp_win_cut (beal_wp_mux_win P i)))`
    SUBST1_TAC THENL
     [SIMP_TAC[beal_wp_mux_piece; SUM_IMAGE; BEAL_WP_MUX_PIECE_MK_INJ; o_DEF;
        BEAL_WP_MUX_PIECE_VAL_MK; ETA_AX] THEN
      ASM_SMT_TAC[BEAL_CONE_SECTOR_PARTITION_MASS; BEAL_CUT_PARTITION_PARTS];
      REWRITE_TAC[real_div] THEN REAL_ARITH_TAC];
    ALL_TAC] THEN
  MATCH_MP_TAC REALLIM_SUM THEN ASM_SIMP_TAC[BEAL_WP_MUX_PIECE_FINITE; REALLIM_LMUL;
    BEAL_SENS_TRAJECTORY_TENDS_REDUCTION; BEAL_WP_MUX_SCHED_PATH]);;

(* uses the Bose laws (BEAL_BOSE_TENDS_MU) *)
let BEAL_WP_MUX_SCHED_OK_ZOOM_REDUCTION = prove
 (`!(k:K ring) v kappa A J D (N:num) P S tt (Z:beal_sm) i a.
        beal_wp_mux k A J D N P /\ beal_wp_mux_sched S /\
        beal_wp_mux_sched_ok k v kappa D N P S tt /\
        beal_sm_scaled_model k v kappa Z /\
        i IN D /\ a IN beal_wp_mux_piece P i
        ==> ((\y. beal_meas_integral_on
                    (beal_lm_mu (beal_sm_lab Z y) (beal_wp_mux_piece_val a)
                                (beal_sm_b Z y))
                    (:real)
                    (beal_sens_curve_resid N
                       (beal_wp_mux_curve N P (beal_wp_mux_sched_h S) tt
                                          (\j:num. &0) i a)) -
                  beal_meas_integral_on
                    (beal_lm_mu (beal_sm_lab Z y) (beal_wp_mux_piece_val a)
                                (beal_sm_b Z y))
                    (:real)
                    (beal_sens_curve_resid N
                       (beal_wp_mux_sched_curve k v kappa N P S tt i a)))
             ---> beal_cone_sector_mass (beal_wp_mux_piece_val a) *
                  beal_meas_integral_on beal_prof_log_haar (:real)
                    (beal_sens_trajectory_reduction N
                       (beal_wp_mux_sched_path N P S i a)
                       (beal_wp_mux_sched_gamma k v kappa P S i) tt))
            (beal_sm_u Z)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`tr_arith_fin_place_res_prime (k:K ring) v`;
    `\y:I. beal_sm_lab (Z:beal_sm) y`; `beal_sm_u (Z:beal_sm)`;
    `beal_wp_mux_piece_val a`; `beal_sm_b (Z:beal_sm)`;
    `beal_sens_trajectory_reduction N
       (beal_wp_mux_sched_path N (P:beal_wp_mux) S i a)
       (beal_wp_mux_sched_gamma (k:K ring) v kappa P S i) tt`]
   BEAL_BOSE_TENDS_MU) THEN
  ASM_SIMP_TAC[BEAL_SM_LAB] THEN
  ANTS_TAC THENL
   [ASM_SMT_TAC[BEAL_SM_TENDSTO_B; BEAL_SENS_TRAJECTORY_INTEGRABLE_REDUCTION;
     BEAL_WP_MUX_SCHED_PATH_CURVE; beal_wp_mux_sched_curve; BEAL_WP_MUX_SCHED_PATH;
       BEAL_WP_MUX_SCHED_OK_NOMINAL; BEAL_WP_MUX_SCHED_OK_CURVE];
    ALL_TAC] THEN
  MATCH_MP_TAC EQ_IMP THEN AP_THM_TAC THEN AP_THM_TAC THEN AP_TERM_TAC THEN
  GEN_REWRITE_TAC I [FUN_EQ_THM] THEN X_GEN_TAC `y:I` THEN REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `beal_sens_trajectory_reduction N
      (beal_wp_mux_sched_path N (P:beal_wp_mux) S i a)
      (beal_wp_mux_sched_gamma (k:K ring) v kappa P S i) tt =
    (\r. beal_sens_curve_resid N
           (beal_wp_mux_curve N P (beal_wp_mux_sched_h S) tt
                              (\j:num. &0) i a) r -
         beal_sens_curve_resid N
           (beal_wp_mux_sched_curve k v kappa N P S tt i a) r)`
  SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM; beal_sens_trajectory_reduction;
                beal_wp_mux_sched_curve; BEAL_WP_MUX_SCHED_PATH_CURVE];
    ALL_TAC] THEN
  ASM_SMT_TAC[BEAL_MEAS_INTEGRAL_SUB; BEAL_SENS_INTEGRAL_READY; BEAL_SENS_CURVE_VALID_RADIAL_RESID;
    BEAL_SM_LAB; BEAL_WP_MUX_SCHED_OK_NOMINAL; BEAL_WP_MUX_SCHED_OK_CURVE]);;

(* ------------------------------------------------------------------------- *)
(* Runs: the baseline against the backing, and the final bound.              *)
(* ------------------------------------------------------------------------- *)

let BEAL_WP_MUX_RUN_ADJUSTMENT_EQ = prove
 (`!(k:K ring) v kappa A J D (N:num) P S tt (Z:beal_sm) (R:beal_wp_mux_run).
        beal_wp_mux_run k v kappa A J D N P S tt Z R /\
        FINITE J /\ FINITE D
        ==> beal_asym_eq (beal_sm_u Z)
              (\y. beal_wp_mux_baseline A J D N P (beal_wp_mux_sched_h S) tt
                     Z (beal_wp_mux_run_b R) y -
                   beal_wp_mux_run_backing k v kappa A J D N P S tt Z R y)
              (\y. beal_wp_mux_sched_adjustment k v kappa D N P S tt)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_WP_MUX_RUN_SM) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_WP_MUX_RUN_MUX) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_WP_MUX_RUN_OK) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_WP_MUX_RUN_SCHED) THEN
  REWRITE_TAC[BEAL_ASYM_EQ_CONST] THEN
  SUBGOAL_THEN
   `(\y:I. beal_wp_mux_baseline A J D N P (beal_wp_mux_sched_h S) tt
             (Z:beal_sm) (beal_wp_mux_run_b (R:beal_wp_mux_run)) y -
           beal_wp_mux_run_backing (k:K ring) v kappa A J D N P S tt Z R y) =
    (\y. sum D (\i. sum (beal_wp_mux_piece P i)
           (\a. beal_meas_integral_on
                  (beal_lm_mu (beal_sm_lab Z y) (beal_wp_mux_piece_val a)
                              (beal_sm_b Z y))
                  (:real)
                  (beal_sens_curve_resid N
                     (beal_wp_mux_curve N P (beal_wp_mux_sched_h S) tt
                                        (\j:num. &0) i a)) -
                beal_meas_integral_on
                  (beal_lm_mu (beal_sm_lab Z y) (beal_wp_mux_piece_val a)
                              (beal_sm_b Z y))
                  (:real)
                  (beal_sens_curve_resid N
                     (beal_wp_mux_sched_curve k v kappa N P S tt i a)))))`
  SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM] THEN X_GEN_TAC `y:I` THEN
    REWRITE_TAC[beal_wp_mux_baseline; beal_wp_mux_base_cost;
                beal_wp_mux_run_backing; beal_wp_mux_sched_raise_by] THEN
    ASM_SIMP_TAC[SUM_SUB; BEAL_WP_MUX_PIECE_FINITE] THEN
    ASM_SMT_TAC[];
    ALL_TAC] THEN
  ASM_SIMP_TAC[beal_wp_mux_sched_adjustment; REALLIM_SUM; BEAL_WP_MUX_PIECE_FINITE;
    BEAL_WP_MUX_SCHED_OK_ZOOM_REDUCTION]);;

let BEAL_WP_MUX_RUN_FINAL_BOUND = prove
 (`!(k:K ring) v kappa A J D (N:num) P S tt (Z:beal_sm) (R:beal_wp_mux_run)
    eps.
        beal_wp_mux_run k v kappa A J D N P S tt Z R /\
        FINITE (beal_cone_env_carrier A) /\ ~(beal_cone_env_carrier A = {}) /\
        FINITE J /\ FINITE D /\
        beal_wp_mux_run_bracket k v kappa A J D N P S tt Z R /\
        (!lower. beal_wp_mux_sched_error k v kappa J D N P S tt lower <=
                 eps / &2) /\
        abs(beal_wp_mux_sched_adjustment k v kappa D N P S tt -
            beal_wp_mux_correction k D N P v kappa
              (beal_wp_mux_sched_beta S)) <= eps / &2
        ==> beal_asym_le (beal_sm_u Z)
              (\y. abs(beal_wp_mux_run_raw k A J D N P S tt Z R y -
                       beal_wp_mux_baseline A J D N P (beal_wp_mux_sched_h S)
                         tt Z (beal_wp_mux_run_b R) y -
                       (beal_wp_mux_run_protocol k v kappa A J D N P S Z R -
                        beal_wp_mux_correction k D N P v kappa
                          (beal_wp_mux_sched_beta S))))
              (\y. eps)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPEC_ALL BEAL_WP_MUX_RUN_ADJUSTMENT_EQ) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  FIRST_X_ASSUM(STRIP_ASSUME_TAC o
    GEN_REWRITE_RULE I [beal_wp_mux_run_bracket]) THEN
  FIRST_X_ASSUM(let tm1 = `T` and tm2 = `F` in fun th ->
    ASSUME_TAC(SPEC tm1 th) THEN ASSUME_TAC(SPEC tm2 th)) THEN
  POP_ASSUM_LIST(fun ths ->
    BEAL_ASYM_LINARITH_TAC
     (filter (fun th -> not(is_forall(concl th))) ths)));;

(* The sensor formula of the protocol P from the brackets of all its runs *)
let BEAL_WP_MUX_FORMULA_LIMIT = prove
 (`!(k:K ring) A J D (N:num) P.
        number_field k /\
        FINITE (beal_cone_env_carrier A) /\ ~(beal_cone_env_carrier A = {}) /\
        FINITE J /\ FINITE D /\
        beal_wp_mux k A J D N P /\
        (!v kappa S tt (Z:beal_sm) (R:beal_wp_mux_run).
            beal_wp_mux_run k v kappa A J D N P S tt Z R
            ==> beal_wp_mux_run_bracket k v kappa A J D N P S tt Z R)
        ==> beal_wp_mux_formula (:A) (:B) (:I) k A J D N P`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[beal_wp_mux_formula] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REPEAT GEN_TAC THEN
  DISCH_TAC THEN
  ABBREV_TAC `S:beal_wp_mux_sched = (h,de,be)` THEN
  SUBGOAL_THEN
   `beal_wp_mux_sched_h S = h /\ beal_wp_mux_sched_delta S = de /\
    beal_wp_mux_sched_beta S = be /\ beal_wp_mux_sched S`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "S" THEN
    ASM_REWRITE_TAC[BEAL_WP_MUX_SCHED_TUPLE; beal_wp_mux_sched];
    ALL_TAC] THEN
  MP_TAC(SPEC_ALL BEAL_WP_MUX_SCHED_EVENTUALLY_OK) THEN
  MP_TAC(ISPECL
   [`k:K ring`; `v:K->bool`; `kappa:real`; `A:beal_env`; `J:idx->bool`;
    `D:idx->bool`; `N:num`; `P:beal_wp_mux`; `S:beal_wp_mux_sched`; `T`]
   BEAL_WP_MUX_SCHED_TENDS_ERROR) THEN
  MP_TAC(ISPECL
   [`k:K ring`; `v:K->bool`; `kappa:real`; `A:beal_env`; `J:idx->bool`;
    `D:idx->bool`; `N:num`; `P:beal_wp_mux`; `S:beal_wp_mux_sched`; `F`]
   BEAL_WP_MUX_SCHED_TENDS_ERROR) THEN
  MP_TAC(SPEC_ALL BEAL_WP_MUX_SCHED_TENDS_ADJUSTMENT) THEN
  ASM_REWRITE_TAC[tendsto_real; REAL_SUB_RZERO] THEN
  DISCH_THEN(MP_TAC o SPEC `eps / &2`) THEN
  ASM_REWRITE_TAC[REAL_HALF] THEN DISCH_TAC THEN
  DISCH_THEN(MP_TAC o SPEC `eps / &2`) THEN
  ASM_REWRITE_TAC[REAL_HALF] THEN DISCH_TAC THEN
  DISCH_THEN(MP_TAC o SPEC `eps / &2`) THEN
  ASM_REWRITE_TAC[REAL_HALF] THEN DISCH_TAC THEN DISCH_TAC THEN
  REPEAT(FIRST_X_ASSUM(MP_TAC o check
     (fun th -> is_comb(concl th) && is_comb(rator(concl th)) &&
                is_const(rator(rator(concl th))) &&
                fst(dest_const(rator(rator(concl th)))) = "eventually"))) THEN
  REWRITE_TAC[IMP_IMP; GSYM EVENTUALLY_AND] THEN
  MATCH_MP_TAC(REWRITE_RULE[IMP_CONJ] EVENTUALLY_MONO) THEN
  X_GEN_TAC `tt:real` THEN REWRITE_TAC[] THEN STRIP_TAC THEN
  REPEAT GEN_TAC THEN
  STRIP_TAC THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  X_GEN_TAC `z:I->idx->idx->B` THEN DISCH_TAC THEN
  ABBREV_TAC `R:beal_wp_mux_run = (live,b,ka,e,sg,z)` THEN
  MP_TAC(SPEC_ALL BEAL_WP_MUX_RUN_FINAL_BOUND) THEN
  ASM_SIMP_TAC[REAL_LT_IMP_LE] THEN ANTS_TAC THENL
   [ASM_SMT_TAC[BEAL_WP_MUX_RUN_MK];
    ALL_TAC] THEN
  EXPAND_TAC "R" THEN
  ASM_SIMP_TAC[beal_wp_mux_run_raw; beal_wp_mux_run_protocol;
                  BEAL_WP_MUX_RUN_TUPLE]);;

type_invention_error := false;;
