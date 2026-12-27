(* ========================================================================= *)
(* Lifting the sensor mix: the mix of a sensor at a stage is the reduction   *)
(* of an element of the arena (the signal of the rig at the phases), which   *)
(* is eventually in the stage ring of the laboratory; and the signal of the  *)
(* rig at the sensor variables (the sensed polynomial) is the gauge times    *)
(* the lifted one and has absolute value at most 1.                          *)
(*                                                                           *)
(*   beal_wp_mux_run_codes Z z x y   x is in the stage ring of the           *)
(*                                   laboratory and reduces to y             *)
(*   beal_wp_mux_run_sensed k A J D N P S tt Z R i y : idx->B                *)
(*                                   the signal of the rig at the sensor     *)
(*                                   variables                               *)
(*   beal_wp_mux_run_lifted k A J D N P S tt Z R i z : idx->B                *)
(*                                   the signal of the rig at the phases     *)
(* (Prefix beal_wp_mux_run_; arguments as in Beal/beal_sensor_readings.ml.)  *)
(* The theorems: BEAL_WP_MUX_RUN_CODES_LAB (the laboratory of a stage is a   *)
(* local model on the arena and its stage ring a subring),                   *)
(* BEAL_WP_MUX_RUN_CODES_ADD, _CODES_MUL, _CODES_ZERO, _CODES_SUM,           *)
(* _CODES_GLOB, _EVENTUALLY_SEED, _EVENTUALLY_PHASE,                         *)
(* _SENSED_INTEGRAL, _SCALED, _TYPED_LIFTED, BEAL_WP_MUX_RUN_LIFT.           *)
(*                                                                           *)
(* Encoding (Beal/beal_sensor_readings.ml, Beal/beal_sensor_base_reading.ml, *)
(* Beal/beal_power_price_power_sensors.ml).                                  *)
(* - A run is the ONE hypothesis beal_wp_mux_run k v kappa A J D N P S tt Z  *)
(*   R; the finiteness of the index sets is FINITE J, FINITE D; a sensor and *)
(*   a term of it are i IN D, t IN beal_wp_mux_term N P i; y:I is the outer  *)
(*   index, z:beal_sm_iota the total index, with the components FST z, SND   *)
(*   z.                                                                      *)
(* - The arena is the field beal_sm_ring Z, the ring of the stage z is       *)
(*   beal_sm_r Z z; the stage ring of the laboratory is beal_lm_s            *)
(*   (beal_sm_lab Z (FST z)) (SND z); the reduction is beal_sm_red; an       *)
(*   integer of the number field is x IN ring_carrier (ring_of_integers k);  *)
(*   a seed value is x IN beal_bose_seed b; an assignment is x IN            *)
(*   beal_wp_mux_assign A J D N P (beal_wp_mux_run_b R y) and a datum of the *)
(*   stage is x IN beal_wp_mux_run_data A J D N P R z.                       *)
(* - beal_wp_mux_run_codes is a predicate on (Z, z, x, y); the sum of        *)
(*   BEAL_WP_MUX_RUN_CODES_SUM is ring_sum over a finite set s:C->bool, in   *)
(*   the arena and in the stage ring, and its hypothesis is for the indices  *)
(*   of the set s only. BEAL_WP_MUX_RUN_CODES_ADD, _CODES_MUL, _CODES_ZERO,  *)
(*   _CODES_SUM have the scaled model as their typing hypothesis.            *)
(* - The signal of the rig of the run at y is beal_pp_rig_signal             *)
(*   (beal_sm_ring Z) (beal_wp_mux_term N P) (beal_wp_mux_run_hardware k A J *)
(*   D N P S tt R y) (beal_wp_mux_run_sigma R) zz i, a function of the       *)
(*   assignment; the variables of beal_wp_mux_run_lifted are \j t.           *)
(*   beal_wp_mux_run_phase P S tt Z R j t (FST z).                           *)
(* - The absolute value of the laboratory at y is beal_cone_pm_av            *)
(*   (beal_lm_pm (beal_sm_lab Z y)); that f is typed in the environment of   *)
(*   the run at z is beal_cone_env_typed (beal_wp_mux_run_env A J D N P R z) *)
(*   si f; eventually in the total index is eventually .. (beal_sm_uu Z).    *)
(* The proofs. BEAL_WP_MUX_RUN_CODES_ADD, _CODES_MUL, _CODES_ZERO:           *)
(* BEAL_LM_S_SUBRING, BEAL_LM_RED_ADD, _RED_MUL, _RED_ZERO at the            *)
(* laboratory. BEAL_WP_MUX_RUN_CODES_SUM: induction on s (RING_SUM_CLAUSES). *)
(* BEAL_WP_MUX_RUN_CODES_GLOB: BEAL_WP_MUX_RUN_EMB, BEAL_SM_EMB_MEM,         *)
(* BEAL_SM_RED_EMB. BEAL_WP_MUX_RUN_EVENTUALLY_SEED: BEAL_SM_EVENTUALLY_IFF, *)
(* for every outer index a finite conjunction over the seed alphabet         *)
(* (RH_PRICE_LIMIT_FORALL of Tensor/rh_price_limit.ml,                       *)
(* BEAL_BOSE_SEED_FINITE) of BEAL_LM_EVENTUALLY_MEM_S at the images of the   *)
(* seed values, which are in O by BEAL_LM_MEM_O_OF_IS_INTEGRAL               *)
(* (BEAL_BOSE_SEED_VALUE_INTEGRAL and INTEGRAL_ELEMENT_HOMOMORPHIC_IMAGE);   *)
(* the reduction is the noise by definition.                                 *)
(* BEAL_WP_MUX_RUN_EVENTUALLY_PHASE: the same over the finite set of terms   *)
(* with BEAL_WP_MUX_RUN_PHASE_O. BEAL_WP_MUX_RUN_SENSED_INTEGRAL:            *)
(* BEAL_PP_RIG_AV_SIGNAL_LT at c = 1 with BEAL_WP_MUX_RUN_AV, exp of a       *)
(* negative number (BEAL_WP_MUX_FLOOR_SCORE_POS,                             *)
(* BEAL_WP_MUX_SCHED_OK_SCORE_GT, BEAL_SM_B_POS). BEAL_WP_MUX_RUN_SCALED:    *)
(* RING_SUM_LMUL, the definition of the phase and BEAL_WP_MUX_RUN_GAUGE_NE   *)
(* in the field. BEAL_WP_MUX_RUN_TYPED_LIFTED: BEAL_PP_RIG_SIGNAL_TYPED with *)
(* BEAL_WP_MUX_RIG_TYPED and BEAL_WP_MUX_RUN_ENV_RIG. BEAL_WP_MUX_RUN_LIFT:  *)
(* BEAL_WP_MUX_RUN_EVENTUALLY_SEED and BEAL_WP_MUX_RUN_EVENTUALLY_PHASE; the *)
(* sum over the terms splits into the terms (j, none) and (j, some a)        *)
(* (BEAL_WP_MUX_FORALL_IN_TERM, the coding of the terms), the last signal    *)
(* term vanishes (beal_wp_mux_carrier at j = N), and the summands are codes  *)
(* by BEAL_WP_MUX_RUN_CODES_MUL, BEAL_WP_MUX_RUN_CODES_GLOB and the two      *)
(* eventual facts (BEAL_WP_MUX_COEFFICIENT_CLAUSES against the definitions   *)
(* of beal_wp_mux_run_sig_mix, beal_wp_mux_run_noise_mix,                    *)
(* beal_wp_mux_run_mix).                                                     *)
(* Auxiliary lemmas: BEAL_SENS_LIFT_MUL_DIV_MUL (the                         *)
(* field arithmetic of BEAL_WP_MUX_RUN_SCALED), BEAL_SENS_LIFT_RING_SUM_TERM *)
(* (the sum over the terms of a sensor as the sum over the slots at the      *)
(* option none plus the double sum over the pieces and the slots),           *)
(* BEAL_SENS_LIFT_RING_SUM_LT_SUC (a sum over the slots j < N + 1 whose last *)
(* term vanishes), BEAL_SENS_LIFT_CODES_POINT (the pointwise step of         *)
(* BEAL_WP_MUX_RUN_LIFT).                                                    *)
(* Inputs: Beal/beal_sensor_base_reading.ml (beal_wp_mux_run_hardware;       *)
(* through it the phases and the readings).                                  *)
(* Arithmetic priority: real. Every index binder is annotated (j:num).       *)
(* ========================================================================= *)
(* Pruned for this repository: 19 of the 21 theorems of this file are kept.  *)

type_invention_error := false;;
needs "Beal/pbeal_prelude.ml";;
needs "Beal/beal_prelude.ml";;
needs "Beal/beal_sensor_base_reading.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* Reductions at one stage.                                                  *)
(* ------------------------------------------------------------------------- *)

(* x is in the stage ring of the laboratory and reduces to y *)
let beal_wp_mux_run_codes = new_definition
 `beal_wp_mux_run_codes (Z:beal_sm) (z:beal_sm_iota) (x:B) (y:idx) <=>
    x IN beal_lm_s (beal_sm_lab Z (FST z)) (SND z) /\
    beal_sm_red Z z x = y`;;

(* The laboratory of a stage: a local model on the arena field, whose stage  *)
(* ring is a subring of the arena (for the lemmas on beal_wp_mux_run_codes)  *)
let BEAL_WP_MUX_RUN_CODES_LAB = prove
 (`!(k:K ring) v kappa (Z:beal_sm) (z:beal_sm_iota).
        beal_sm_scaled_model k v kappa Z
        ==> beal_lm_local_model (tr_arith_fin_place_res_prime k v)
                                (beal_sm_lab Z (FST z)) /\
            beal_cone_pm_ring (beal_lm_pm (beal_sm_lab Z (FST z))) =
            beal_sm_ring Z /\
            beal_lm_s (beal_sm_lab Z (FST z)) (SND z) subring_of
            beal_sm_ring Z`,
  ASM_SMT_TAC[BEAL_SM_LAB; BEAL_SM_LAB_RING; BEAL_LM_S_SUBRING]);;

let BEAL_WP_MUX_RUN_CODES_ADD = prove
 (`!(k:K ring) v kappa (Z:beal_sm) z x x' y y'.
        beal_sm_scaled_model k v kappa Z /\
        beal_wp_mux_run_codes Z z x y /\ beal_wp_mux_run_codes Z z x' y'
        ==> beal_wp_mux_run_codes Z z (ring_add (beal_sm_ring Z) x x')
                                      (ring_add (beal_sm_r Z z) y y')`,
  ASM_SMT_TAC[beal_wp_mux_run_codes; BEAL_WP_MUX_RUN_CODES_LAB; IN_SUBRING_ADD;
    beal_sm_red; beal_sm_r; BEAL_LM_RED_ADD]);;

let BEAL_WP_MUX_RUN_CODES_MUL = prove
 (`!(k:K ring) v kappa (Z:beal_sm) z x x' y y'.
        beal_sm_scaled_model k v kappa Z /\
        beal_wp_mux_run_codes Z z x y /\ beal_wp_mux_run_codes Z z x' y'
        ==> beal_wp_mux_run_codes Z z (ring_mul (beal_sm_ring Z) x x')
                                      (ring_mul (beal_sm_r Z z) y y')`,
  ASM_SMT_TAC[beal_wp_mux_run_codes; BEAL_WP_MUX_RUN_CODES_LAB; IN_SUBRING_MUL;
    beal_sm_red; beal_sm_r; BEAL_LM_RED_MUL]);;

let BEAL_WP_MUX_RUN_CODES_ZERO = prove
 (`!(k:K ring) v kappa (Z:beal_sm) z.
        beal_sm_scaled_model k v kappa Z
        ==> beal_wp_mux_run_codes Z z (ring_0 (beal_sm_ring Z))
                                      (ring_0 (beal_sm_r Z z))`,
  ASM_SMT_TAC[beal_wp_mux_run_codes; BEAL_WP_MUX_RUN_CODES_LAB; IN_SUBRING_0;
    beal_sm_red; beal_sm_r; BEAL_LM_RED_ZERO]);;

let BEAL_WP_MUX_RUN_CODES_SUM = prove
 (`!(k:K ring) v kappa (Z:beal_sm) z (s:C->bool) x y.
        beal_sm_scaled_model k v kappa Z /\ FINITE s /\
        (!j. j IN s ==> beal_wp_mux_run_codes Z z (x j) (y j))
        ==> beal_wp_mux_run_codes Z z (ring_sum (beal_sm_ring Z) s x)
                                      (ring_sum (beal_sm_r Z z) s y)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN
  REWRITE_TAC[IMP_CONJ] THEN SPEC_TAC(`s:C->bool`,`s:C->bool`) THEN
  MATCH_MP_TAC FINITE_INDUCT_STRONG THEN CONJ_TAC THENL
   [ASM_SMT_TAC[RING_SUM_CLAUSES; BEAL_WP_MUX_RUN_CODES_ZERO];
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`a:C`; `s:C->bool`] THEN
  REWRITE_TAC[FORALL_IN_INSERT] THEN ASM_SMT_TAC[RING_SUM_CLAUSES;
    BEAL_WP_MUX_RUN_CODES_LAB; beal_wp_mux_run_codes; subring_of; BEAL_SM_RED;
    BEAL_WP_MUX_RUN_CODES_ADD]);;

let BEAL_WP_MUX_RUN_CODES_GLOB = prove
 (`!(k:K ring) v kappa A J D (N:num) P S tt (Z:beal_sm) (R:beal_wp_mux_run)
    z x.
        beal_wp_mux_run k v kappa A J D N P S tt Z R /\
        x IN ring_carrier (ring_of_integers k)
        ==> beal_wp_mux_run_codes Z z
              (beal_wp_mux_run_sigma R (beal_wp_mux_run_e R x))
              (beal_sm_glob Z z x)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_WP_MUX_RUN_SM) THEN
  SUBGOAL_THEN `(x:K) IN ring_carrier k` ASSUME_TAC THENL
   [UNDISCH_TAC `(x:K) IN ring_carrier (ring_of_integers k)` THEN
    REWRITE_TAC[RING_OF_INTEGERS_CARRIER; IN_ELIM_THM; INTEGRAL_ELEMENT_IN_CARRIER];
    ALL_TAC] THEN
  ASM_SIMP_TAC[BEAL_WP_MUX_RUN_EMB; beal_wp_mux_run_codes; BEAL_SM_EMB_MEM;
    BEAL_SM_RED_EMB]);;

let BEAL_WP_MUX_RUN_EVENTUALLY_SEED = prove
 (`!(k:K ring) v kappa A J D (N:num) P S tt (Z:beal_sm) (R:beal_wp_mux_run).
        beal_wp_mux_run k v kappa A J D N P S tt Z R
        ==> eventually
              (\z. !x. x IN beal_bose_seed (beal_wp_mux_run_b R (FST z))
                       ==> beal_wp_mux_run_codes Z z
                             (beal_wp_mux_run_sigma R
                                (beal_bose_seed_value (beal_wp_mux_run_f R)
                                   (beal_wp_mux_run_b R (FST z)) x))
                             (beal_wp_mux_run_noise Z R z x))
              (beal_sm_uu Z)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_WP_MUX_RUN_SM) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_WP_MUX_RUN_SIGMA) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP BEAL_WP_MUX_RUN_FIELD) THEN
  REWRITE_TAC[BEAL_SM_EVENTUALLY_IFF] THEN MATCH_MP_TAC ALWAYS_EVENTUALLY THEN
  X_GEN_TAC `y:I` THEN REWRITE_TAC[beal_wp_mux_run_codes;
                                   beal_wp_mux_run_noise] THEN
  MP_TAC(ISPECL
   [`beal_lm_u:((B)beal_lm_iota)net`;
    `\(x:idx) (j:(B)beal_lm_iota).
        beal_wp_mux_run_sigma (R:beal_wp_mux_run)
          (beal_bose_seed_value (beal_wp_mux_run_f R)
                                (beal_wp_mux_run_b R (y:I)) x) IN
        beal_lm_s (beal_sm_lab (Z:beal_sm) y) j`;
    `beal_bose_seed (beal_wp_mux_run_b (R:beal_wp_mux_run) (y:I))`]
   RH_PRICE_LIMIT_FORALL) THEN
  REWRITE_TAC[BEAL_BOSE_SEED_FINITE] THEN ANTS_TAC THENL
   [X_GEN_TAC `x:idx` THEN DISCH_TAC THEN
    MATCH_MP_TAC BEAL_LM_EVENTUALLY_MEM_S THEN
    ASM_SMT_TAC[BEAL_SM_LAB; BEAL_LM_MEM_O_OF_IS_INTEGRAL; BEAL_SM_LAB_RING;
      BEAL_PP_INTEGRAL_MAP; BEAL_BOSE_SEED_VALUE_INTEGRAL];
    ASM_SMT_TAC[]]);;

let BEAL_WP_MUX_RUN_EVENTUALLY_PHASE = prove
 (`!(k:K ring) v kappa A J D (N:num) P S tt (Z:beal_sm) (R:beal_wp_mux_run)
    i.
        beal_wp_mux_run k v kappa A J D N P S tt Z R /\ i IN D
        ==> eventually
              (\z. !t. t IN beal_wp_mux_term N P i
                       ==> beal_wp_mux_run_codes Z z
                             (beal_wp_mux_run_phase P S tt Z R i t (FST z))
                             (beal_sm_red Z z
                                (beal_wp_mux_run_phase P S tt Z R i t
                                                       (FST z))))
              (beal_sm_uu Z)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_WP_MUX_RUN_SM) THEN
  REWRITE_TAC[BEAL_SM_EVENTUALLY_IFF] THEN MATCH_MP_TAC ALWAYS_EVENTUALLY THEN
  X_GEN_TAC `y:I` THEN REWRITE_TAC[beal_wp_mux_run_codes] THEN
  MATCH_MP_TAC RH_PRICE_LIMIT_FORALL THEN
  ASM_SMT_TAC[BEAL_WP_MUX_TERM_FINITE; BEAL_LM_EVENTUALLY_MEM_S; BEAL_SM_LAB;
    BEAL_WP_MUX_RUN_PHASE_O]);;

(* ------------------------------------------------------------------------- *)
(* Sensor polynomials.                                                       *)
(* ------------------------------------------------------------------------- *)

(* The sensed polynomial: the signal of the rig at the sensor variables *)
let beal_wp_mux_run_sensed = new_definition
 `beal_wp_mux_run_sensed (k:K ring) (A:beal_env) (J:idx->bool) (D:idx->bool)
                         (N:num) (P:beal_wp_mux) (S:beal_wp_mux_sched)
                         (tt:real) (Z:beal_sm) (R:beal_wp_mux_run) (i:idx)
                         (y:I) =
    beal_pp_rig_signal (beal_sm_ring Z) (beal_wp_mux_term N P)
      (beal_wp_mux_run_hardware k A J D N P S tt R y)
      (beal_wp_mux_run_sigma R) (beal_wp_mux_run_z R y) i`;;

(* The lifted polynomial: the signal of the rig at the phases *)
let beal_wp_mux_run_lifted = new_definition
 `beal_wp_mux_run_lifted (k:K ring) (A:beal_env) (J:idx->bool) (D:idx->bool)
                         (N:num) (P:beal_wp_mux) (S:beal_wp_mux_sched)
                         (tt:real) (Z:beal_sm) (R:beal_wp_mux_run) (i:idx)
                         (z:beal_sm_iota) =
    beal_pp_rig_signal (beal_sm_ring Z) (beal_wp_mux_term N P)
      (beal_wp_mux_run_hardware k A J D N P S tt R (FST z))
      (beal_wp_mux_run_sigma R)
      (\j t. beal_wp_mux_run_phase P S tt Z R j t (FST z)) i`;;

let BEAL_WP_MUX_RUN_SENSED_INTEGRAL = prove
 (`!(k:K ring) v kappa A J D (N:num) P S tt (Z:beal_sm) (R:beal_wp_mux_run)
    i y x.
        beal_wp_mux_run k v kappa A J D N P S tt Z R /\
        FINITE J /\ FINITE D /\ i IN D /\
        x IN beal_wp_mux_assign A J D N P (beal_wp_mux_run_b R y)
        ==> beal_cone_pm_av (beal_lm_pm (beal_sm_lab Z y))
              (beal_wp_mux_run_sensed k A J D N P S tt Z R i y x) <= &1`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_WP_MUX_RUN_MUX) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_WP_MUX_RUN_SM) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_WP_MUX_RUN_OK) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_WP_MUX_RUN_SCHED) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_WP_MUX_RUN_SIGMA) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_WP_MUX_RUN_E) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP BEAL_WP_MUX_RUN_FIELD) THEN
  FIRST_ASSUM(ASSUME_TAC o SPEC `y:I` o MATCH_MP BEAL_SM_LAB) THEN
  FIRST_ASSUM(ASSUME_TAC o SPEC `y:I` o MATCH_MP BEAL_SM_LAB_RING) THEN
  FIRST_ASSUM(ASSUME_TAC o SPEC `y:I` o MATCH_MP BEAL_SM_B_POS) THEN
  MATCH_MP_TAC REAL_LT_IMP_LE THEN REWRITE_TAC[beal_wp_mux_run_sensed] THEN
  MP_TAC(ISPECL
   [`beal_wp_mux_run_f (R:beal_wp_mux_run)`;
    `beal_wp_mux_assign A J D N (P:beal_wp_mux)
                        (beal_wp_mux_run_b (R:beal_wp_mux_run) (y:I))`;
    `D:idx->bool`; `beal_wp_mux_term N (P:beal_wp_mux)`;
    `beal_wp_mux_run_hardware (k:K ring) A J D N P S tt (R:beal_wp_mux_run)
                              (y:I)`;
    `beal_lm_pm (beal_sm_lab (Z:beal_sm) (y:I))`;
    `beal_wp_mux_run_sigma (R:beal_wp_mux_run)`;
    `beal_wp_mux_run_z (R:beal_wp_mux_run) (y:I)`; `i:idx`; `&1`; `x:idx`]
   BEAL_PP_RIG_AV_SIGNAL_LT) THEN
  ASM_REWRITE_TAC[REAL_LT_01; BEAL_WP_MUX_TERM_FINITE] THEN
  DISCH_THEN MATCH_MP_TAC THEN REPEAT CONJ_TAC THENL
   [ASM_SMT_TAC[algebraically_closed_field];
    ASM_SMT_TAC[beal_wp_mux_run_hardware; BEAL_WP_MUX_RIG];
    ASM_SMT_TAC[BEAL_LM_PM];
    X_GEN_TAC `t:idx` THEN DISCH_TAC THEN CONJ_TAC THENL
     [ASM_SIMP_TAC[BEAL_WP_MUX_RUN_Z];
      ASM_SIMP_TAC[BEAL_WP_MUX_RUN_AV; REAL_EXP_NEG] THEN ASM_SMT_TAC[REAL_INV_LT_1;
        REAL_EXP_LT_1; REAL_LT_DIV; BEAL_WP_MUX_FLOOR_SCORE_POS;
        BEAL_WP_MUX_SCHED_POS; BEAL_WP_MUX_SCHED_OK_T_POS;
        BEAL_WP_MUX_SCHED_OK_SCORE_GT]]]);;

(* The field arithmetic of BEAL_WP_MUX_RUN_SCALED:                         *)
(* g * ((z / g) * c) = z * c                                               *)
let BEAL_SENS_LIFT_MUL_DIV_MUL = prove
 (`!(r:B ring) g zz c.
        field r /\ g IN ring_carrier r /\ zz IN ring_carrier r /\
        c IN ring_carrier r /\ ~(g = ring_0 r)
        ==> ring_mul r g (ring_mul r (ring_div r zz g) c) = ring_mul r zz c`,
  FIELD_TAC);;

let BEAL_WP_MUX_RUN_SCALED = prove
 (`!(k:K ring) v kappa A J D (N:num) P S tt (Z:beal_sm) (R:beal_wp_mux_run)
    i z x.
        beal_wp_mux_run k v kappa A J D N P S tt Z R /\
        FINITE J /\ FINITE D /\ i IN D /\
        x IN beal_wp_mux_run_data A J D N P R z
        ==> ring_mul (beal_sm_ring Z)
              (beal_wp_mux_run_gauge P S tt Z i (FST z))
              (beal_wp_mux_run_lifted k A J D N P S tt Z R i z x) =
            beal_wp_mux_run_sensed k A J D N P S tt Z R i (FST z) x`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_WP_MUX_RUN_MUX) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_WP_MUX_RUN_SM) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_WP_MUX_RUN_SIGMA) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_WP_MUX_RUN_E) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP BEAL_WP_MUX_RUN_FIELD) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_SM_FIELD) THEN
  SUBGOAL_THEN
   `!t. t IN beal_wp_mux_term N (P:beal_wp_mux) i
        ==> beal_wp_mux_run_z (R:beal_wp_mux_run) (FST(z:beal_sm_iota)) i t IN
            ring_carrier (beal_sm_ring (Z:beal_sm)) /\
            beal_wp_mux_run_sigma R
              (beal_pp_rig_coeff
                 (beal_wp_mux_run_hardware (k:K ring) A J D N P S tt R (FST z))
                 i t x) IN
            ring_carrier (beal_sm_ring Z)`
  ASSUME_TAC THENL
   [X_GEN_TAC `t:idx` THEN DISCH_TAC THEN CONJ_TAC THENL
     [ASM_SIMP_TAC[BEAL_WP_MUX_RUN_Z];
      MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
      EXISTS_TAC `beal_wp_mux_run_f (R:beal_wp_mux_run)` THEN
      ASM_SIMP_TAC[] THEN
      MATCH_MP_TAC BEAL_PP_RIG_COEFF THEN
      MAP_EVERY EXISTS_TAC
       [`beal_wp_mux_assign A J D N (P:beal_wp_mux)
           (beal_wp_mux_run_b (R:beal_wp_mux_run) (FST(z:beal_sm_iota)))`;
        `D:idx->bool`; `beal_wp_mux_term N (P:beal_wp_mux)`] THEN
      ASM_SIMP_TAC[] THEN
      CONJ_TAC THENL
       [ASM_SMT_TAC[beal_wp_mux_run_hardware; BEAL_WP_MUX_RIG];
        ASM_SMT_TAC[beal_wp_mux_run_data]]];
    ALL_TAC] THEN
  REWRITE_TAC[beal_wp_mux_run_lifted; beal_wp_mux_run_sensed;
              beal_pp_rig_signal] THEN
  ASM_SMT_TAC[RING_SUM_LMUL; BEAL_WP_MUX_TERM_FINITE; RING_MUL; BEAL_WP_MUX_RUN_PHASE;
    RING_SUM_EQ; beal_wp_mux_run_phase; BEAL_SENS_LIFT_MUL_DIV_MUL;
      BEAL_WP_MUX_RUN_GAUGE; BEAL_WP_MUX_RUN_GAUGE_NE]);;

let BEAL_WP_MUX_RUN_TYPED_LIFTED = prove
 (`!(k:K ring) v kappa A J D (N:num) P S tt (Z:beal_sm) (R:beal_wp_mux_run)
    i z.
        beal_wp_mux_run k v kappa A J D N P S tt Z R /\
        FINITE J /\ FINITE D /\ i IN D
        ==> beal_cone_env_typed (beal_wp_mux_run_env A J D N P R z)
              (beal_cut_i (beal_wp_win_cut (beal_wp_mux_win P i)))
              (beal_wp_mux_run_lifted k A J D N P S tt Z R i z)`,
  ASM_SMT_TAC[BEAL_WP_MUX_RUN_MUX; beal_wp_mux_run_lifted; BEAL_WP_MUX_RUN_ENV_RIG;
    BEAL_PP_RIG_SIGNAL_TYPED; beal_wp_mux_run_hardware; BEAL_WP_MUX_RIG_CLAUSES;
    beal_wp_mux_sector; BEAL_WP_MUX_RIG_TYPED]);;

(* The sum over the terms of a sensor: the slots at the option none, plus  *)
(* the pieces and the slots (on the codes of the terms)                    *)
let BEAL_SENS_LIFT_RING_SUM_TERM = prove
 (`!(r:C ring) (N:num) (P:beal_wp_mux) i F'.
        (!t. t IN beal_wp_mux_term N P i ==> F' t IN ring_carrier r)
        ==> ring_sum r (beal_wp_mux_term N P i) F' =
            ring_add r
              (ring_sum r {j:num | j < N + 1}
                 (\j. F' (ixpair (Ixn j) ixnone)))
              (ring_sum r (beal_wp_mux_piece P i)
                 (\a. ring_sum r {j:num | j < N + 1}
                        (\j. F' (ixpair (Ixn j) (ixsome a)))))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[BEAL_WP_MUX_FORALL_IN_TERM] THEN
  STRIP_TAC THEN REWRITE_TAC[beal_wp_mux_term] THEN
  MP_TAC(ISPECL
   [`r:C ring`; `ixnums (N + 1)`;
    `ixoption (beal_wp_mux_piece (P:beal_wp_mux) i)`; `F':idx->C`]
   TR_TENSOR_LAYOUT_RING_SUM_IXPROD) THEN
  ANTS_TAC THENL
   [ASM_SMT_TAC[TR_BASIC_FINITE_IXNUMS; TR_BASIC_FINITE_IXOPTION;
     BEAL_WP_MUX_PIECE_FINITE; TR_BASIC_IN_IXNUMS; ixoption; IN_IMAGE];
    DISCH_THEN SUBST1_TAC] THEN
  SIMP_TAC[ixnums; RING_SUM_IMAGE; TR_BASIC_IDX_INJ; o_DEF] THEN
  TRANS_TAC EQ_TRANS
   `ring_sum (r:C ring) {j:num | j < N + 1}
      (\j. ring_add r (F' (ixpair (Ixn j) ixnone))
             (ring_sum r (beal_wp_mux_piece (P:beal_wp_mux) i)
                (\a. F' (ixpair (Ixn j) (ixsome a)))))` THEN
  CONJ_TAC THENL
   [ASM_SMT_TAC[RING_SUM_EQ; ixoption; RING_SUM_CLAUSES; FINITE_IMAGE;
     BEAL_WP_MUX_PIECE_FINITE; IN_IMAGE; TR_BASIC_IXOPTION_INJ; RING_SUM_IMAGE;
     o_DEF];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`r:C ring`; `\j:num. (F':idx->C) (ixpair (Ixn j) ixnone)`;
    `\j:num. ring_sum (r:C ring) (beal_wp_mux_piece (P:beal_wp_mux) i)
               (\a. F' (ixpair (Ixn j) (ixsome a)))`;
    `{j:num | j < N + 1}`] RING_SUM_ADD) THEN
  REWRITE_TAC[] THEN ANTS_TAC THENL
   [ASM_SIMP_TAC[FINITE_NUMSEG_LT; IN_ELIM_THM; RING_SUM];
    DISCH_THEN SUBST1_TAC] THEN
  AP_TERM_TAC THEN
  MP_TAC(ISPECL
   [`r:C ring`; `\(j:num) (a:idx). (F':idx->C) (ixpair (Ixn j) (ixsome a))`;
    `{j:num | j < N + 1}`; `beal_wp_mux_piece (P:beal_wp_mux) i`]
   RING_SUM_SWAP) THEN
  REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
  ASM_SIMP_TAC[FINITE_NUMSEG_LT; BEAL_WP_MUX_PIECE_FINITE; IN_ELIM_THM]);;

(* A sum over the slots j < N + 1 whose last term vanishes *)
let BEAL_SENS_LIFT_RING_SUM_LT_SUC = prove
 (`!(r:C ring) (N:num) f.
        f N = ring_0 r
        ==> ring_sum r {j:num | j < N + 1} f = ring_sum r {j:num | j < N} f`,
  ASM_SMT_TAC[RING_SUM_SUPERSET]);;

(* The pointwise step of BEAL_WP_MUX_RUN_LIFT: where the seed values and   *)
(* the phases of the sensor are coded, the lifted polynomial codes the mix *)
let BEAL_SENS_LIFT_CODES_POINT = prove
 (`!(k:K ring) v kappa A J D (N:num) P S tt (Z:beal_sm) (R:beal_wp_mux_run)
    i z x.
        beal_wp_mux_run k v kappa A J D N P S tt Z R /\
        FINITE J /\ FINITE D /\ i IN D /\
        (!s. s IN beal_bose_seed (beal_wp_mux_run_b R (FST z))
             ==> beal_wp_mux_run_codes Z z
                   (beal_wp_mux_run_sigma R
                      (beal_bose_seed_value (beal_wp_mux_run_f R)
                         (beal_wp_mux_run_b R (FST z)) s))
                   (beal_wp_mux_run_noise Z R z s)) /\
        (!t. t IN beal_wp_mux_term N P i
             ==> beal_wp_mux_run_codes Z z
                   (beal_wp_mux_run_phase P S tt Z R i t (FST z))
                   (beal_sm_red Z z
                      (beal_wp_mux_run_phase P S tt Z R i t (FST z)))) /\
        x IN beal_wp_mux_run_data A J D N P R z
        ==> beal_wp_mux_run_codes Z z
              (beal_wp_mux_run_lifted k A J D N P S tt Z R i z x)
              (beal_wp_mux_run_mix J D N P S tt Z R i z x)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_WP_MUX_RUN_MUX) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_WP_MUX_RUN_SM) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_WP_MUX_RUN_SIGMA) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_WP_MUX_RUN_E) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP BEAL_WP_MUX_RUN_FIELD) THEN
  FIRST_X_ASSUM(MP_TAC o check (free_in
    `beal_wp_mux_run_data:beal_env->(idx->bool)->(idx->bool)->num->
             beal_wp_mux->beal_wp_mux_run->beal_sm_iota->idx->bool`
            o concl)) THEN
  REWRITE_TAC[beal_wp_mux_run_data] THEN DISCH_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP BEAL_WP_MUX_ASSIGN_PROJ) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `beal_wp_win_d (beal_wp_mux_win (P:beal_wp_mux) i) IN
    ring_carrier (ring_of_integers (k:K ring))`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[BEAL_WP_WIN_D_INTEGER; BEAL_WP_MUX_WIN];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!t. t IN beal_wp_mux_term N (P:beal_wp_mux) i
        ==> beal_wp_mux_run_phase P S tt (Z:beal_sm) (R:beal_wp_mux_run) i t
                                  (FST(z:beal_sm_iota)) IN
            ring_carrier (beal_sm_ring Z)`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN ASM_SIMP_TAC[BEAL_WP_MUX_RUN_PHASE];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!t. t IN beal_wp_mux_term N (P:beal_wp_mux) i
        ==> beal_wp_mux_coefficient (k:K ring) (beal_wp_mux_run_f R) J D N P
              (beal_wp_mux_run_e (R:beal_wp_mux_run)) (beal_wp_mux_run_live R)
              (beal_wp_mux_run_b R (FST(z:beal_sm_iota))) i t x IN
            ring_carrier (beal_wp_mux_run_f R)`
  ASSUME_TAC THENL
   [X_GEN_TAC `t:idx` THEN DISCH_TAC THEN
    MP_TAC(ISPECL
     [`beal_wp_mux_run_f (R:beal_wp_mux_run)`;
      `beal_wp_mux_assign A J D N (P:beal_wp_mux)
         (beal_wp_mux_run_b (R:beal_wp_mux_run) (FST(z:beal_sm_iota)))`;
      `D:idx->bool`; `beal_wp_mux_term N (P:beal_wp_mux)`;
      `beal_wp_mux_rig (k:K ring) (beal_wp_mux_run_f R) A J D N P
         (beal_wp_mux_run_e (R:beal_wp_mux_run)) (beal_wp_mux_sched_h S) tt
         (beal_wp_mux_run_live R) (beal_wp_mux_run_b R (FST(z:beal_sm_iota)))`;
      `i:idx`; `t:idx`; `x:idx`] BEAL_PP_RIG_COEFF) THEN
    ASM_SMT_TAC[BEAL_WP_MUX_RIG_CLAUSES; BEAL_WP_MUX_RIG];
    ALL_TAC] THEN
  REWRITE_TAC[beal_wp_mux_run_lifted; beal_pp_rig_signal;
              beal_wp_mux_run_hardware; BEAL_WP_MUX_RIG_CLAUSES] THEN
  MP_TAC(ISPECL
   [`beal_sm_ring (Z:beal_sm)`; `N:num`; `P:beal_wp_mux`; `i:idx`;
    `\t. ring_mul (beal_sm_ring (Z:beal_sm))
           (beal_wp_mux_run_phase (P:beal_wp_mux) S tt Z (R:beal_wp_mux_run)
                                  i t (FST(z:beal_sm_iota)))
           (beal_wp_mux_run_sigma R
              (beal_wp_mux_coefficient (k:K ring) (beal_wp_mux_run_f R) J D N
                 P (beal_wp_mux_run_e R) (beal_wp_mux_run_live R)
                 (beal_wp_mux_run_b R (FST z)) i t x))`]
   BEAL_SENS_LIFT_RING_SUM_TERM) THEN
  REWRITE_TAC[] THEN ANTS_TAC THENL
   [ASM_SMT_TAC[RING_MUL; RING_HOMOMORPHISM_IN_CARRIER];
    DISCH_THEN SUBST1_TAC] THEN
  REWRITE_TAC[BEAL_WP_MUX_COEFFICIENT_CLAUSES; beal_wp_mux_run_mix] THEN
  MATCH_MP_TAC BEAL_WP_MUX_RUN_CODES_ADD THEN
  MAP_EVERY EXISTS_TAC [`k:K ring`; `v:K->bool`; `kappa:real`] THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [W(MP_TAC o PART_MATCH (lhand o rand) BEAL_SENS_LIFT_RING_SUM_LT_SUC o
       rand o rator o snd) THEN
    REWRITE_TAC[] THEN ANTS_TAC THENL
     [REWRITE_TAC[beal_wp_mux_carrier; COND_ID] THEN
      FIRST_ASSUM(fun th -> REWRITE_TAC[MATCH_MP RING_HOMOMORPHISM_0 th]) THEN
      UNDISCH_TAC
       `ring_homomorphism (beal_wp_mux_run_f (R:beal_wp_mux_run),
                           beal_sm_ring (Z:beal_sm)) (beal_wp_mux_run_sigma R)` THEN
      DISCH_THEN(fun th -> REWRITE_TAC[MATCH_MP RING_HOMOMORPHISM_0 th]) THEN
      MATCH_MP_TAC RING_MUL_RZERO THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
      ASM_SMT_TAC[BEAL_WP_MUX_MEM_TERM];
      DISCH_THEN SUBST1_TAC] THEN
    REWRITE_TAC[beal_wp_mux_run_sig_mix] THEN
    MATCH_MP_TAC BEAL_WP_MUX_RUN_CODES_SUM THEN
    MAP_EVERY EXISTS_TAC [`k:K ring`; `v:K->bool`; `kappa:real`] THEN
    ASM_REWRITE_TAC[FINITE_NUMSEG_LT; IN_ELIM_THM] THEN
    X_GEN_TAC `j:num` THEN DISCH_TAC THEN
    MATCH_MP_TAC BEAL_WP_MUX_RUN_CODES_MUL THEN
    MAP_EVERY EXISTS_TAC [`k:K ring`; `v:K->bool`; `kappa:real`] THEN
    ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [REWRITE_TAC[beal_wp_mux_run_sig_coeff] THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
      REWRITE_TAC[BEAL_WP_MUX_MEM_TERM] THEN ASM_SMT_TAC[];
      ASM_SIMP_TAC[beal_wp_mux_carrier; beal_wp_mux_run_sig;
        ARITH_RULE `j < N ==> ~(j:num = N)`] THEN
      ASM_SMT_TAC[BEAL_WP_MUX_RUN_CODES_GLOB; BEAL_WP_MUX_WIN; beal_wp_win;
        BEAL_WP_MUX_PAGE; RING_HOMOMORPHISM_0; BEAL_WP_MUX_RUN_CODES_ZERO]];
    MATCH_MP_TAC BEAL_WP_MUX_RUN_CODES_SUM THEN
    MAP_EVERY EXISTS_TAC [`k:K ring`; `v:K->bool`; `kappa:real`] THEN
    ASM_REWRITE_TAC[BEAL_WP_MUX_PIECE_FINITE] THEN
    X_GEN_TAC `a:idx` THEN DISCH_TAC THEN
    REWRITE_TAC[beal_wp_mux_run_noise_mix] THEN
    MATCH_MP_TAC BEAL_WP_MUX_RUN_CODES_SUM THEN
    MAP_EVERY EXISTS_TAC [`k:K ring`; `v:K->bool`; `kappa:real`] THEN
    ASM_REWRITE_TAC[FINITE_NUMSEG_LT; IN_ELIM_THM] THEN
    X_GEN_TAC `j:num` THEN DISCH_TAC THEN
    ABBREV_TAC
     `s = ixapp (beal_wp_mux_noise D N (P:beal_wp_mux)) (ixsnd x)
                (ixpair i (ixpair (Ixn j) a))` THEN
    SUBGOAL_THEN
     `beal_wp_mux_run_e (R:beal_wp_mux_run)
        (beal_wp_win_d (beal_wp_mux_win (P:beal_wp_mux) i)) IN
      ring_carrier (beal_wp_mux_run_f R) /\
      beal_bose_seed_value (beal_wp_mux_run_f R)
        (beal_wp_mux_run_b R (FST(z:beal_sm_iota))) s IN
      ring_carrier (beal_wp_mux_run_f R)`
    STRIP_ASSUME_TAC THENL
     [CONJ_TAC THENL
       [MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
        EXISTS_TAC `k:K ring` THEN ASM_SIMP_TAC[] THEN
        UNDISCH_TAC
         `beal_wp_win_d (beal_wp_mux_win (P:beal_wp_mux) i) IN
          ring_carrier (ring_of_integers (k:K ring))` THEN
        REWRITE_TAC[RING_OF_INTEGERS_CARRIER; IN_ELIM_THM;
          INTEGRAL_ELEMENT_IN_CARRIER];
        ASM_SMT_TAC[BEAL_BOSE_SEED_VALUE_INTEGRAL; INTEGRAL_ELEMENT_IN_CARRIER]];
      ALL_TAC] THEN
    ASM_SMT_TAC[RING_HOMOMORPHISM_MUL; RING_HOMOMORPHISM_IN_CARRIER; RING_MUL_ASSOC;
      beal_wp_mux_run_noise_coeff; BEAL_WP_MUX_RUN_CODES_MUL;
      BEAL_WP_MUX_RUN_CODES_GLOB; BEAL_WP_MUX_MEM_TERM; BEAL_WP_MUX_MEM_NOISE]]);;

let BEAL_WP_MUX_RUN_LIFT = prove
 (`!(k:K ring) v kappa A J D (N:num) P S tt (Z:beal_sm) (R:beal_wp_mux_run)
    i.
        beal_wp_mux_run k v kappa A J D N P S tt Z R /\
        FINITE J /\ FINITE D /\ i IN D
        ==> eventually
              (\z. !x. x IN beal_wp_mux_run_data A J D N P R z
                       ==> beal_wp_mux_run_lifted k A J D N P S tt Z R i z x
                           IN beal_lm_s (beal_sm_lab Z (FST z)) (SND z) /\
                           beal_sm_red Z z
                             (beal_wp_mux_run_lifted k A J D N P S tt Z R
                                                     i z x) =
                           beal_wp_mux_run_mix J D N P S tt Z R i z x)
              (beal_sm_uu Z)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPEC_ALL BEAL_WP_MUX_RUN_EVENTUALLY_SEED) THEN
  MP_TAC(SPEC_ALL BEAL_WP_MUX_RUN_EVENTUALLY_PHASE) THEN
  ASM_REWRITE_TAC[IMP_IMP; GSYM EVENTUALLY_AND] THEN
  ASM_SMT_TAC[EVENTUALLY_MONO; beal_wp_mux_run_codes;
    BEAL_SENS_LIFT_CODES_POINT]);;

type_invention_error := false;;
