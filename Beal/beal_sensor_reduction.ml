(* ========================================================================= *)
(* The residual capacity correction: the reduction of the residual when the  *)
(* slope perturbation gamma is turned on has a limiting integral governed    *)
(* by the truncated geometric law (the key for the multiplexed sensor fee).  *)
(* The integrals of this file are of a difference: no single residual need   *)
(* be integrable for the limiting measure.                                   *)
(*                                                                           *)
(*   beal_sens_trajectory_reduction N z gm tt r                              *)
(*                                 the reduction of the residual             *)
(*   beal_sens_trajectory_limiting N z gm r                                  *)
(*                                 its limit for almost all r                *)
(*                                 (BEAL_SENS_TRAJECTORY_AE_LIMIT)           *)
(* Theorems: BEAL_SENS_TRAJECTORY_REDUCTION_EQ,                              *)
(* _LINE_SHIFT, _LID_SHIFT, _REDUCTION_LE, _INTEGRABLE_REDUCTION,            *)
(* _AE_LIMIT, _INTEGRAL_LIMITING, _TENDS_REDUCTION.                          *)
(*                                                                           *)
(* Encoding (that of Beal/beal_sensor_trajectory.ml).                        *)
(* - The curve without perturbation (gamma = 0) is                           *)
(*   beal_sens_trajectory_curve z (\j. &0) tt.                               *)
(* - The sums over the N + 1 indices are sum {j | j < N + 1}; the indicator  *)
(*   of a region is a conditional: if r IN beal_sens_region N B j then       *)
(*   gm j * inv r else &0, with B the band beal_sens_trajectory_b z.         *)
(* - Integrability is beal_meas_integrable_on beal_prof_log_haar (:real) f,  *)
(*   the integral is beal_meas_integral_on (0 when not integrable), for      *)
(*   almost all r is beal_meas_ae, the limit for tt to infinity is           *)
(*   (f ---> l) at_posinfinity, measurable is real_measurable_on (:real).    *)
(* - The variable K is here a real bound.                                    *)
(* - BEAL_SENS_TRAJECTORY_REDUCTION_EQ and _LINE_SHIFT hold for every        *)
(*   tuple z and every index and are stated without typing hypotheses (they  *)
(*   are identities). The other statements                                   *)
(*   have the typing hypothesis beal_sens_trajectory N z.                    *)
(* Inputs: Beal/beal_sensor_trajectory.ml and through it                     *)
(* Beal/beal_sensor_regions.ml (beal_sens_region, BEAL_SENS_AE_WINNER,       *)
(* BEAL_SENS_INTEGRAL_REGION_INV), Beal/beal_sensor_noise_profile.ml,        *)
(* Beal/beal_sensor_curve.ml, Beal/beal_sensor_slots.ml (beal_sens_prob)     *)
(* and the profile files.                                                    *)
(* Proofs. BEAL_SENS_TRAJECTORY_TENDS_REDUCTION is dominated convergence     *)
(* along at_posinfinity (BEAL_MEAS_DOMINATED_CONVERGENCE_AT_POSINFINITY of   *)
(* Beal/beal_lib_meas.ml) with the dominating function abs(gm j0) / r on     *)
(* {r | lo <= r}, where j0 is an index of largest abs(gm j) (by              *)
(* BEAL_SENS_EXISTS_MIN_LT of Beal/beal_sensor_regions.ml); the              *)
(* integrability of the functions for large tt is                            *)
(* BEAL_SENS_TRAJECTORY_INTEGRABLE_REDUCTION with                            *)
(* BEAL_SENS_TRAJECTORY_EVENTUALLY_CURVE. BEAL_SENS_TRAJECTORY_AE_LIMIT:     *)
(* the reduction is eventually constant (REALLIM_EVENTUALLY).                *)
(* Arithmetic priority: real. Every index binder is annotated (j:num).       *)
(* ========================================================================= *)
(* Pruned for this repository: 10 of the 11 theorems of this file are kept.  *)

type_invention_error := false;;
needs "Beal/pbeal_prelude.ml";;
needs "Beal/beal_prelude.ml";;
needs "Beal/beal_sensor_trajectory.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* The reduction of the residual when we turn on the slope perturbation *)
let beal_sens_trajectory_reduction = new_definition
 `beal_sens_trajectory_reduction (N:num) (z:beal_sens_trajectory)
                                 (gm:num->real) (tt:real) (r:real) =
    beal_sens_curve_resid N (beal_sens_trajectory_curve z (\i:num. &0) tt) r -
    beal_sens_curve_resid N (beal_sens_trajectory_curve z gm tt) r`;;

(* The reduction is a difference of caps (an identity; for every z) *)
let BEAL_SENS_TRAJECTORY_REDUCTION_EQ = prove
 (`!(N:num) z gm tt r.
        beal_sens_trajectory_reduction N z gm tt r =
        beal_sens_curve_cap N (beal_sens_trajectory_curve z gm tt) r -
        beal_sens_curve_cap N
          (beal_sens_trajectory_curve z (\i:num. &0) tt) r`,
  ASM_SMT_TAC[beal_sens_trajectory_reduction; beal_sens_curve_resid;
    BEAL_SENS_TRAJECTORY_FULL]);;

(* The lines differ by gm j / r (an identity; for every z and j) *)
let BEAL_SENS_TRAJECTORY_LINE_SHIFT = prove
 (`!z gm tt r (j:num).
        beal_sens_curve_line (beal_sens_trajectory_curve z gm tt) j r -
        beal_sens_curve_line
          (beal_sens_trajectory_curve z (\i:num. &0) tt) j r =
        gm j / r`,
  REWRITE_TAC[BEAL_SENS_TRAJECTORY_CURVE_LINE; real_div] THEN
  CONV_TAC REAL_RING);;

let BEAL_SENS_TRAJECTORY_LID_SHIFT = prove
 (`!(N:num) z gm K tt r.
        beal_sens_trajectory N z /\
        (!j:num. j < N + 1 ==> abs(gm j) <= K) /\ &0 < r
        ==> abs(beal_sens_curve_lid N (beal_sens_trajectory_curve z gm tt) r -
                beal_sens_curve_lid N
                  (beal_sens_trajectory_curve z (\i:num. &0) tt) r) <=
            K / r`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `!j:num. j < N + 1
            ==> abs(beal_sens_curve_line
                      (beal_sens_trajectory_curve z gm tt) j r -
                    beal_sens_curve_line
                      (beal_sens_trajectory_curve z (\i:num. &0) tt) j r) <=
                K / r`
  (LABEL_TAC "h") THENL
   [X_GEN_TAC `j:num` THEN DISCH_TAC THEN
    ASM_SIMP_TAC[BEAL_SENS_TRAJECTORY_LINE_SHIFT; REAL_ABS_DIV;
      REAL_ARITH `&0 < r ==> abs r = r`; REAL_LE_DIV2_EQ];
    ALL_TAC] THEN
  ASM_SMT_TAC[BEAL_SENS_CURVE_LID_INF]);;

let BEAL_SENS_TRAJECTORY_REDUCTION_LE = prove
 (`!(N:num) z gm K tt r.
        beal_sens_trajectory N z /\
        (!j:num. j < N + 1 ==> abs(gm j) <= K) /\ &0 < r
        ==> abs(beal_sens_trajectory_reduction N z gm tt r) <= K / r`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPEC_ALL BEAL_SENS_TRAJECTORY_LID_SHIFT) THEN
  ASM_SMT_TAC[BEAL_SENS_TRAJECTORY_REDUCTION_EQ; beal_sens_curve_cap;
    BEAL_SENS_TRAJECTORY_FULL]);;

let BEAL_SENS_TRAJECTORY_INTEGRABLE_REDUCTION = prove
 (`!(N:num) z gm tt.
        beal_sens_trajectory N z /\
        beal_sens_curve_valid N
          (beal_sens_trajectory_curve z (\i:num. &0) tt) /\
        beal_sens_curve_valid N (beal_sens_trajectory_curve z gm tt)
        ==> beal_meas_integrable_on beal_prof_log_haar (:real)
              (beal_sens_trajectory_reduction N z gm tt)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`\j:num. --abs((gm:num->real) j)`; `N:num`]
    BEAL_SENS_EXISTS_MIN_LT) THEN
  REWRITE_TAC[REAL_LE_NEG2] THEN
  DISCH_THEN(X_CHOOSE_THEN `j0:num` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN
   `beal_sens_trajectory_reduction N z gm tt =
    (\r. beal_sens_curve_resid N
           (beal_sens_trajectory_curve z (\i:num. &0) tt) r -
         beal_sens_curve_resid N (beal_sens_trajectory_curve z gm tt) r)`
  SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM; beal_sens_trajectory_reduction]; ALL_TAC] THEN
  MATCH_MP_TAC BEAL_PROF_RADIAL_LOG_INTEGRABLE_SUB THEN
  MAP_EVERY EXISTS_TAC [`&0`; `abs((gm:num->real) j0)`] THEN
  ASM_SIMP_TAC[ETA_AX; BEAL_SENS_CURVE_VALID_RADIAL_RESID] THEN
  ASM_SMT_TAC[beal_sens_trajectory_reduction;
    BEAL_SENS_TRAJECTORY_REDUCTION_LE]);;

let beal_sens_trajectory_limiting = new_definition
 `beal_sens_trajectory_limiting (N:num) (z:beal_sens_trajectory)
                                (gm:num->real) (r:real) =
    sum {j:num | j < N + 1}
        (\j. if r IN beal_sens_region N (beal_sens_trajectory_b z) j
             then gm j * inv r else &0)`;;

let BEAL_SENS_TRAJECTORY_AE_LIMIT = prove
 (`!(N:num) z gm.
        beal_sens_trajectory N z
        ==> beal_meas_ae beal_prof_log_haar
              (\r. ((\tt. beal_sens_trajectory_reduction N z gm tt r) --->
                    beal_sens_trajectory_limiting N z gm r) at_posinfinity)`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC BEAL_MEAS_AE_MONO THEN
  EXISTS_TAC
   `\r. &0 < r /\
        (r < beal_band_lo (beal_sens_trajectory_b z) \/
         ?k:num. beal_sens_winner N (beal_sens_trajectory_b z) k r)` THEN
  CONJ_TAC THENL
   [REWRITE_TAC[BEAL_MEAS_AE_AND; BEAL_PROF_LOG_HAAR_AE_POS;
                BEAL_SENS_AE_WINNER];
    ALL_TAC] THEN
  X_GEN_TAC `r:real` THEN REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN
  DISCH_THEN(DISJ_CASES_THEN2 ASSUME_TAC
   (X_CHOOSE_THEN `k:num` ASSUME_TAC)) THEN
  MATCH_MP_TAC REALLIM_EVENTUALLY THENL
   [MP_TAC(SPEC_ALL BEAL_SENS_TRAJECTORY_EVENTUALLY_CURVE) THEN
    MP_TAC(SPECL [`N:num`; `z:beal_sens_trajectory`; `\i:num. &0`]
      BEAL_SENS_TRAJECTORY_EVENTUALLY_CURVE) THEN
    ASM_REWRITE_TAC[IMP_IMP; GSYM EVENTUALLY_AND] THEN
    ASM_SMT_TAC[EVENTUALLY_MONO; BEAL_SENS_TRAJECTORY_REDUCTION_EQ;
      BEAL_SENS_TRAJECTORY_CAP_ZERO; REAL_LT_IMP_LE;
        beal_sens_trajectory_limiting; SUM_EQ_0; BEAL_SENS_REGION_SUBSET];
    ALL_TAC] THEN
  MP_TAC(SPECL [`N:num`; `z:beal_sens_trajectory`; `gm:num->real`;
                `k:num`; `r:real`] BEAL_SENS_TRAJECTORY_EVENTUALLY_CAP) THEN
  MP_TAC(SPECL [`N:num`; `z:beal_sens_trajectory`; `\i:num. &0`;
                `k:num`; `r:real`] BEAL_SENS_TRAJECTORY_EVENTUALLY_CAP) THEN
  ASM_REWRITE_TAC[IMP_IMP; GSYM EVENTUALLY_AND] THEN
  MATCH_MP_TAC(REWRITE_RULE[IMP_CONJ] EVENTUALLY_MONO) THEN
  X_GEN_TAC `tt:real` THEN REWRITE_TAC[] THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[BEAL_SENS_TRAJECTORY_REDUCTION_EQ;
    BEAL_SENS_TRAJECTORY_LINE_SHIFT; beal_sens_trajectory_limiting] THEN
  TRANS_TAC EQ_TRANS
   `sum {i:num | i < N + 1} (\i. if i = k then gm k * inv r else &0)` THEN
  CONJ_TAC THENL
   [ASM_SIMP_TAC[SUM_DELTA; IN_ELIM_THM; real_div; BEAL_SENS_WINNER_INDEX];
    ASM_SMT_TAC[SUM_EQ; BEAL_SENS_REGION_UNIQUE; BEAL_SENS_WINNER_INDEX;
      BEAL_SENS_WINNER_MEM]]);;

let BEAL_SENS_TRAJECTORY_INTEGRAL_LIMITING = prove
 (`!(N:num) z gm.
        beal_sens_trajectory N z
        ==> beal_meas_integral_on beal_prof_log_haar (:real)
              (beal_sens_trajectory_limiting N z gm) =
            sum {j:num | j < N + 1}
                (\j. beal_sens_prob N (beal_sens_trajectory_b z) j * gm j) /
            beal_band_lo (beal_sens_trajectory_b z)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `beal_sens_trajectory_limiting N z gm =
    (\r. sum {j:num | j < N + 1}
             (\j. if r IN beal_sens_region N (beal_sens_trajectory_b z) j
                  then gm j * inv r else &0))`
  SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM; beal_sens_trajectory_limiting]; ALL_TAC] THEN
  MP_TAC(ISPECL
   [`beal_prof_log_haar`; `(:real)`; `{j:num | j < N + 1}`;
    `\(j:num) (r:real).
        if r IN beal_sens_region N (beal_sens_trajectory_b z) j
        then (gm:num->real) j * inv r else &0`]
   BEAL_MEAS_INTEGRAL_SUM) THEN
  ASM_SIMP_TAC[FINITE_NUMSEG_LT; BEAL_MEAS_INTEGRAL_RESTRICT; INTER_UNIV;
    BEAL_MEAS_INTEGRAL_CMUL; BEAL_MEAS_INTEGRABLE_CMUL;
    BEAL_SENS_INTEGRABLE_ON_REGION_INV] THEN ASM_SMT_TAC[real_div; SUM_RMUL;
    SUM_EQ; BEAL_SENS_INTEGRAL_REGION_INV]);;

let BEAL_SENS_TRAJECTORY_TENDS_REDUCTION = prove
 (`!(N:num) z gm.
        beal_sens_trajectory N z
        ==> ((\tt. beal_meas_integral_on beal_prof_log_haar (:real)
                     (beal_sens_trajectory_reduction N z gm tt))
             ---> sum {j:num | j < N + 1}
                      (\j. beal_sens_prob N (beal_sens_trajectory_b z) j *
                           gm j) /
                  beal_band_lo (beal_sens_trajectory_b z))
            at_posinfinity`,
  REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[GSYM BEAL_SENS_TRAJECTORY_INTEGRAL_LIMITING] THEN
  MP_TAC(ISPECL [`\j:num. --abs((gm:num->real) j)`; `N:num`]
    BEAL_SENS_EXISTS_MIN_LT) THEN
  REWRITE_TAC[REAL_LE_NEG2] THEN
  DISCH_THEN(X_CHOOSE_THEN `j0:num` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL
   [`beal_prof_log_haar`; `(:real)`;
    `beal_sens_trajectory_reduction N z gm`;
    `beal_sens_trajectory_limiting N z gm`;
    `\r. if r IN {r | beal_band_lo (beal_sens_trajectory_b z) <= r}
         then abs((gm:num->real) j0) * inv r else &0`]
   BEAL_MEAS_DOMINATED_CONVERGENCE_AT_POSINFINITY) THEN
  REWRITE_TAC[BEAL_PROF_LOG_HAAR_MEAS; IN_UNIV] THEN
  ANTS_TAC THENL [ALL_TAC; SIMP_TAC[]] THEN
  REPEAT CONJ_TAC THENL
   [MP_TAC(SPEC_ALL BEAL_SENS_TRAJECTORY_EVENTUALLY_CURVE) THEN
    MP_TAC(SPECL [`N:num`; `z:beal_sens_trajectory`; `\i:num. &0`]
      BEAL_SENS_TRAJECTORY_EVENTUALLY_CURVE) THEN
    ASM_REWRITE_TAC[IMP_IMP; GSYM EVENTUALLY_AND] THEN
    REWRITE_TAC[BEAL_PROF_EVENTUALLY_AT_TOP] THEN
    DISCH_THEN(X_CHOOSE_THEN `u:real` ASSUME_TAC) THEN
    EXISTS_TAC `u:real` THEN X_GEN_TAC `tt:real` THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `tt:real`) THEN ASM_REWRITE_TAC[] THEN
    STRIP_TAC THEN CONJ_TAC THENL
     [ASM_SIMP_TAC[BEAL_SENS_TRAJECTORY_INTEGRABLE_REDUCTION];
      ALL_TAC] THEN
    MATCH_MP_TAC BEAL_MEAS_AE_MONO THEN EXISTS_TAC `\r:real. &0 < r` THEN
    REWRITE_TAC[BEAL_PROF_LOG_HAAR_AE_POS; IN_ELIM_THM] THEN
    X_GEN_TAC `r:real` THEN DISCH_TAC THEN COND_CASES_TAC THENL
     [ASM_SMT_TAC[real_div; BEAL_SENS_TRAJECTORY_REDUCTION_LE];
      REWRITE_TAC[BEAL_SENS_TRAJECTORY_REDUCTION_EQ] THEN
      MP_TAC(SPEC_ALL BEAL_SENS_TRAJECTORY_CAP_ZERO) THEN
      ASM_SMT_TAC[BEAL_SENS_TRAJECTORY_CAP_ZERO]];
    ASM_SIMP_TAC[BEAL_MEAS_INTEGRAL_RESTRICT; INTER_UNIV;
      BEAL_MEAS_INTEGRABLE_CMUL; BEAL_PROF_LOG_HAAR_INTEGRABLE_ON_ICI_INV;
      BEAL_BAND_POS];
    ASM_SIMP_TAC[BEAL_SENS_TRAJECTORY_AE_LIMIT]]);;

type_invention_error := false;;
