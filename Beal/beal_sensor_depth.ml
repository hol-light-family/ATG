(* ========================================================================= *)
(* Signal depths converge on the designated piece: the noise channels lead   *)
(* precisely to the target windows in the limit T -> infinity, and on        *)
(* exterior pieces the channels require no signal depth.                     *)
(*                                                                           *)
(*   beal_sens_trajectory_sent N z gm sg lower j tt                          *)
(*                                 the depth on the designated piece (a      *)
(*                                 function real->real)                      *)
(*   beal_sens_trajectory_target z gm sg j                                   *)
(*                                 the target depth there (a function        *)
(*                                 real->real)                               *)
(*   Theorems: BEAL_SENS_TRAJECTORY_DIV_BOUND, _CHEAP, _EVENTUALLY_EXTERIOR, *)
(*   _AE_SENT_EQ, _EVENTUALLY_TAIL, _EVENTUALLY_BOUNDED, _EVENTUALLY_WINDOW, *)
(*   _TENDS_SENT.                                                            *)
(*                                                                           *)
(* Encoding (that of Beal/beal_sensor_trajectory.ml).                        *)
(* - An index is j:num with j < N.                                           *)
(* - A window and a radial profile at 0 are beal_prof_window (&0) f and      *)
(*   beal_prof_radial (&0) f; the lid of a band is beal_band_lid             *)
(*   (Beal/beal_profile_band.ml).                                            *)
(* - For almost all r is beal_meas_ae beal_prof_log_haar; the integral is    *)
(*   beal_meas_integral_on beal_prof_log_haar (:real) (0 when the function   *)
(*   is not integrable); the limit 0 for T -> infinity is                    *)
(*   (f ---> &0) at_posinfinity.                                             *)
(* - BEAL_SENS_TRAJECTORY_DIV_BOUND is proved for every tuple z (only the    *)
(*   band of z enters).                                                      *)
(* - The other statements have the typing hypotheses beal_sens_trajectory N  *)
(*   z and j < N.                                                            *)
(* Inputs: Beal/beal_sensor_trajectory.ml and through it                     *)
(* Beal/beal_sensor_regions.ml, Beal/beal_sensor_port.ml,                    *)
(* Beal/beal_sensor_noise_profile.ml, Beal/beal_sensor_curve.ml and the      *)
(* profile files (beal_band_lid, beal_prof_window, beal_prof_log_haar, the   *)
(* measure library Beal/beal_lib_meas.ml).                                   *)
(* Proofs. BEAL_SENS_TRAJECTORY_TENDS_SENT is dominated convergence along    *)
(* at_posinfinity in the form of the measure library                         *)
(* (BEAL_MEAS_DOMINATED_CONVERGENCE_AT_POSINFINITY of Beal/beal_lib_meas.ml, *)
(* which asks integrability of the functions for large T: it follows from    *)
(* measurability and the domination, BEAL_MEAS_INTEGRABLE_BOUND); the        *)
(* dominating function is max (f r) (target r) with f of                     *)
(* _EVENTUALLY_BOUNDED, integrable by BEAL_PROF_WINDOW_SUP and               *)
(* BEAL_PROF_WINDOW_LOG_INTEGRABLE; the pointwise limit is _AE_SENT_EQ with  *)
(* REALLIM_EVENTUALLY.                                                       *)
(* Arithmetic priority: real. Every index binder is annotated (j:num).       *)
(* ========================================================================= *)

type_invention_error := false;;
needs "Beal/pbeal_prelude.ml";;
needs "Beal/beal_prelude.ml";;
needs "Beal/beal_sensor_trajectory.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* A bound of x / r for r from the lower end of the band on (for every z) *)
let BEAL_SENS_TRAJECTORY_DIV_BOUND = prove
 (`!(z:beal_sens_trajectory) r x.
        beal_band_lo (beal_sens_trajectory_b z) <= r
        ==> x / r <= abs x / beal_band_lo (beal_sens_trajectory_b z)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPEC `beal_sens_trajectory_b z` BEAL_BAND_POS) THEN DISCH_TAC THEN
  TRANS_TAC REAL_LE_TRANS `abs x / r` THEN
  ASM_SMT_TAC[REAL_LE_DIV2_EQ; real_div; REAL_LE_LMUL; REAL_LE_INV2]);;

let BEAL_SENS_TRAJECTORY_CHEAP = prove
 (`!(N:num) z gm sg (j:num) r tt d.
        beal_sens_trajectory N z /\ j < N /\
        beal_sens_curve_valid N (beal_sens_trajectory_curve z gm tt) /\
        beal_sens_port_valid N (beal_sens_trajectory_port z d sg tt) /\
        &0 < r /\ r <= beal_band_lo (beal_sens_trajectory_b z)
        ==> beal_sens_curve_cap N (beal_sens_trajectory_curve z gm tt) r <=
            beal_sens_port_line (beal_sens_trajectory_port z d sg tt) j r`,
  ASM_SMT_TAC[BEAL_SENS_TRAJECTORY_CAP_ZERO;
    BEAL_SENS_PORT_VALID_LINE_NONNEG]);;

let BEAL_SENS_TRAJECTORY_EVENTUALLY_EXTERIOR = prove
 (`!(N:num) z gm sg (j:num) d.
        beal_sens_trajectory N z /\ j < N /\ beal_sens_trajectory_off z < d
        ==> eventually
              (\tt. !r. &0 < r
                        ==> beal_sens_curve_cap N
                              (beal_sens_trajectory_curve z gm tt) r <=
                            beal_sens_port_line
                              (beal_sens_trajectory_port z d sg tt) j r)
              at_posinfinity`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPEC_ALL BEAL_SENS_TRAJECTORY_EVENTUALLY_CURVE) THEN
  MP_TAC(SPEC_ALL BEAL_SENS_TRAJECTORY_EVENTUALLY_PORT) THEN
  MP_TAC(SPECL [`N:num`; `z:beal_sens_trajectory`;
                `d - beal_sens_trajectory_off z`;
                `beal_sens_trajectory_top z j +
                 abs((gm:num->real) j - sg j) /
                 beal_band_lo (beal_sens_trajectory_b z)`]
    BEAL_SENS_TRAJECTORY_EVENTUALLY_STEP) THEN
  ASM_SIMP_TAC[REAL_SUB_LT; REAL_LT_IMP_LE; IMP_IMP; GSYM EVENTUALLY_AND] THEN
  MATCH_MP_TAC(REWRITE_RULE[IMP_CONJ] EVENTUALLY_MONO) THEN
  X_GEN_TAC `tt:real` THEN REWRITE_TAC[] THEN STRIP_TAC THEN
  X_GEN_TAC `r:real` THEN DISCH_TAC THEN
  ASM_CASES_TAC `r <= beal_band_lo (beal_sens_trajectory_b z)` THENL
   [MATCH_MP_TAC BEAL_SENS_TRAJECTORY_CHEAP THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  TRANS_TAC REAL_LE_TRANS `beal_sens_curve_line (beal_sens_trajectory_curve z
    gm tt) j r` THEN
  CONJ_TAC THENL
   [ASM_SMT_TAC[BEAL_SENS_CURVE_CAP_LE_LINE];
    MP_TAC(SPEC_ALL BEAL_SENS_TRAJECTORY_LINE_GAP) THEN
    ASM_SMT_TAC[BEAL_SENS_TRAJECTORY_DIV_BOUND]]);;

(* The depth on the designated piece *)
let beal_sens_trajectory_sent = new_definition
 `beal_sens_trajectory_sent (N:num) (z:beal_sens_trajectory) (gm:num->real)
                            (sg:num->real) (lower:bool) (j:num) (tt:real) =
    beal_sens_port_depth N
      (beal_sens_trajectory_port z (beal_sens_trajectory_off z) sg tt)
      (beal_sens_trajectory_curve z gm tt) lower j`;;

(* The target depth there *)
let beal_sens_trajectory_target = new_definition
 `beal_sens_trajectory_target (z:beal_sens_trajectory) (gm:num->real)
                              (sg:num->real) (j:num) =
    beal_band_lid (beal_sens_band_at (beal_sens_trajectory_b z) j) (&0)
                  (beal_sens_trajectory_top z j) (gm j - sg j)`;;

let BEAL_SENS_TRAJECTORY_AE_SENT_EQ = prove
 (`!(N:num) z gm sg lower (j:num).
        beal_sens_trajectory N z /\ j < N
        ==> beal_meas_ae beal_prof_log_haar
              (\r. eventually
                     (\tt. beal_sens_trajectory_sent N z gm sg lower j tt r =
                           beal_sens_trajectory_target z gm sg j r)
                     at_posinfinity)`,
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
  REWRITE_TAC[beal_sens_trajectory_sent; beal_sens_trajectory_target] THEN
  DISCH_THEN(DISJ_CASES_THEN2 ASSUME_TAC
   (X_CHOOSE_THEN `k:num` ASSUME_TAC)) THENL
   [MP_TAC(SPEC_ALL BEAL_SENS_TRAJECTORY_EVENTUALLY_CURVE) THEN
    MP_TAC(SPECL [`N:num`; `z:beal_sens_trajectory`;
                  `beal_sens_trajectory_off z`; `sg:num->real`]
      BEAL_SENS_TRAJECTORY_EVENTUALLY_PORT) THEN
    ASM_REWRITE_TAC[REAL_LE_REFL; IMP_IMP; GSYM EVENTUALLY_AND] THEN
    MATCH_MP_TAC(REWRITE_RULE[IMP_CONJ] EVENTUALLY_MONO) THEN
    X_GEN_TAC `tt:real` THEN REWRITE_TAC[] THEN STRIP_TAC THEN
    MATCH_MP_TAC(REAL_ARITH `a = &0 /\ b = &0 ==> a = b`) THEN CONJ_TAC THENL
     [MATCH_MP_TAC BEAL_SENS_PORT_DEPTH_ZERO THEN
     ASM_SMT_TAC[BEAL_SENS_TRAJECTORY_CHEAP; REAL_LT_IMP_LE];
      ASM_SMT_TAC[BEAL_BAND_LID_OF_NOT_MEM; BEAL_BAND_MEM_IFF;
        BEAL_SENS_LO_BASE]];
    ALL_TAC] THEN
  MP_TAC(SPEC_ALL BEAL_SENS_TRAJECTORY_EVENTUALLY_CURVE) THEN
  MP_TAC(SPECL [`N:num`; `z:beal_sens_trajectory`; `gm:num->real`;
                `k:num`; `r:real`] BEAL_SENS_TRAJECTORY_EVENTUALLY_CAP) THEN
  MP_TAC(SPECL [`N:num`; `z:beal_sens_trajectory`; `gm:num->real`;
                `sg:num->real`; `k:num`; `r:real`]
    BEAL_SENS_TRAJECTORY_EVENTUALLY_OTHER) THEN
  ASM_REWRITE_TAC[IMP_IMP; GSYM EVENTUALLY_AND] THEN
  MATCH_MP_TAC(REWRITE_RULE[IMP_CONJ] EVENTUALLY_MONO) THEN
  X_GEN_TAC `tt:real` THEN REWRITE_TAC[] THEN STRIP_TAC THEN
  ASM_CASES_TAC `j = k:num` THENL
   [FIRST_X_ASSUM(SUBST_ALL_TAC o SYM) THEN
    SUBGOAL_THEN
     `r IN beal_band_set (beal_sens_band_at (beal_sens_trajectory_b z) j)`
    ASSUME_TAC THENL
     [FIRST_ASSUM(MP_TAC o MATCH_MP BEAL_SENS_WINNER_MEM) THEN
      ASM_SIMP_TAC[BEAL_SENS_REGION_CAST];
      ALL_TAC] THEN
    ASM_SIMP_TAC[BEAL_BAND_LID_OF_MEM; beal_sens_port_depth;
      beal_sens_listen] THEN
    ASM_SMT_TAC[BEAL_SENS_PORT_CHANNEL_EQ_CAP; beal_sens_port_line;
      BEAL_SENS_TRAJECTORY_LINE_GAP];
    MATCH_MP_TAC(REAL_ARITH `a = &0 /\ b = &0 ==> a = b`) THEN CONJ_TAC THENL
     [ASM_SMT_TAC[BEAL_SENS_PORT_DEPTH_ZERO];
      MATCH_MP_TAC BEAL_BAND_LID_OF_NOT_MEM THEN DISCH_TAC THEN
      UNDISCH_TAC `~(j = k:num)` THEN REWRITE_TAC[] THEN
      MATCH_MP_TAC BEAL_SENS_REGION_UNIQUE THEN
      ASM_SMT_TAC[BEAL_SENS_REGION_CAST; BEAL_SENS_WINNER_INDEX;
        BEAL_SENS_WINNER_MEM]]]);;

(* Compact tail cutoff *)
let BEAL_SENS_TRAJECTORY_EVENTUALLY_TAIL = prove
 (`!(N:num) z gm sg (j:num).
        beal_sens_trajectory N z /\ j < N
        ==> eventually
              (\tt. !r. beal_band_lo (beal_sens_trajectory_b z) <= r /\
                        &2 * beal_band_hi
                               (beal_sens_band_at (beal_sens_trajectory_b z) j)
                        <= r
                        ==> beal_sens_curve_cap N
                              (beal_sens_trajectory_curve z gm tt) r <=
                            beal_sens_port_line
                              (beal_sens_trajectory_port z
                                 (beal_sens_trajectory_off z) sg tt) j r)
              at_posinfinity`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL
   [`N:num`; `z:beal_sens_trajectory`; `&1 / &2`;
    `beal_sens_trajectory_top z (j + 1) +
     abs((gm:num->real) (j + 1) - sg j) /
     beal_band_lo (beal_sens_trajectory_b z)`]
   BEAL_SENS_TRAJECTORY_EVENTUALLY_STEP) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `eventually (\tt:real. &0 <= tt) at_posinfinity` MP_TAC THENL
   [ASM_SMT_TAC[BEAL_PROF_EVENTUALLY_AT_TOP];
    ALL_TAC] THEN
  REWRITE_TAC[IMP_IMP; GSYM EVENTUALLY_AND] THEN
  MATCH_MP_TAC(REWRITE_RULE[IMP_CONJ] EVENTUALLY_MONO) THEN
  X_GEN_TAC `tt:real` THEN REWRITE_TAC[] THEN STRIP_TAC THEN
  X_GEN_TAC `r:real` THEN STRIP_TAC THEN
  TRANS_TAC REAL_LE_TRANS `beal_sens_curve_line (beal_sens_trajectory_curve z
    gm tt) (j + 1) r` THEN
  CONJ_TAC THENL
   [ASM_SMT_TAC[BEAL_SENS_CURVE_CAP_LE_LINE];
    ALL_TAC] THEN
  REWRITE_TAC[BEAL_SENS_TRAJECTORY_CURVE_LINE;
              BEAL_SENS_TRAJECTORY_PORT_LINE] THEN
  MP_TAC(SPEC `beal_sens_trajectory_b z` BEAL_BAND_POS) THEN DISCH_TAC THEN
  SUBGOAL_THEN `&0 < r` ASSUME_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  MP_TAC(SPECL [`z:beal_sens_trajectory`; `r:real`;
                `(gm:num->real) (j + 1) - sg j`]
    BEAL_SENS_TRAJECTORY_DIV_BOUND) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(SPECL [`beal_sens_trajectory_b z`; `j:num`; `r:real`]
    BEAL_SENS_LEAD_SUCC) THEN
  DISCH_TAC THEN
  SUBGOAL_THEN
   `beal_band_hi (beal_sens_band_at (beal_sens_trajectory_b z) j) / r <=
    &1 / &2`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[REAL_LE_LDIV_EQ] THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `&0 <= beal_sens_trajectory_h z * tt` ASSUME_TAC THENL
   [ASM_SMT_TAC[REAL_LE_MUL; BEAL_SENS_TRAJECTORY_POS];
    ALL_TAC] THEN
  MP_TAC(SPECL
   [`&1 / &2`;
    `beal_sens_lead (beal_sens_trajectory_b z) j r -
     beal_sens_lead (beal_sens_trajectory_b z) (j + 1) r`;
    `beal_sens_trajectory_h z * tt`] REAL_LE_RMUL) THEN
  ANTS_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  ASM_REAL_ARITH_TAC);;

let BEAL_SENS_TRAJECTORY_EVENTUALLY_BOUNDED = prove
 (`!(N:num) z gm sg lower (j:num).
        beal_sens_trajectory N z /\ j < N
        ==> ?f. beal_prof_window (&0) f /\
                eventually
                  (\tt. beal_prof_radial (&0)
                          (beal_sens_trajectory_sent N z gm sg lower j tt) /\
                        (!r. &0 < r
                             ==> beal_sens_trajectory_sent N z gm sg lower j
                                   tt r <= f r))
                  at_posinfinity`,
  REPEAT STRIP_TAC THEN
  ABBREV_TAC
   `K = beal_sens_trajectory_top z j +
        abs((gm:num->real) j - sg j) /
        beal_band_lo (beal_sens_trajectory_b z)` THEN
  ABBREV_TAC
   `s = real_interval
         [beal_band_lo (beal_sens_trajectory_b z),
          &2 * beal_band_hi
                 (beal_sens_band_at (beal_sens_trajectory_b z) j)]` THEN
  EXISTS_TAC `beal_prof_rise (&0) K s` THEN CONJ_TAC THENL
   [MATCH_MP_TAC BEAL_PROF_IS_BAND_WINDOW_RISE THEN EXPAND_TAC "s" THEN
    MATCH_MP_TAC BEAL_PROF_IS_BAND_ICC THEN REWRITE_TAC[BEAL_BAND_POS];
    ALL_TAC] THEN
  MP_TAC(SPEC_ALL BEAL_SENS_TRAJECTORY_EVENTUALLY_CURVE) THEN
  MP_TAC(SPECL [`N:num`; `z:beal_sens_trajectory`;
                `beal_sens_trajectory_off z`; `sg:num->real`]
    BEAL_SENS_TRAJECTORY_EVENTUALLY_PORT) THEN
  MP_TAC(SPEC_ALL BEAL_SENS_TRAJECTORY_EVENTUALLY_TAIL) THEN
  ASM_REWRITE_TAC[REAL_LE_REFL; IMP_IMP; GSYM EVENTUALLY_AND] THEN
  MATCH_MP_TAC(REWRITE_RULE[IMP_CONJ] EVENTUALLY_MONO) THEN
  X_GEN_TAC `tt:real` THEN REWRITE_TAC[] THEN STRIP_TAC THEN
  REWRITE_TAC[beal_sens_trajectory_sent] THEN CONJ_TAC THENL
   [MATCH_MP_TAC BEAL_SENS_PORT_VALID_RADIAL_DEPTH THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  X_GEN_TAC `r:real` THEN DISCH_TAC THEN
  ASM_CASES_TAC `(r:real) IN s` THENL
   [ASM_SIMP_TAC[BEAL_PROF_RISE_OF_MEM] THEN
    MP_TAC(SPECL
     [`N:num`;
      `beal_sens_trajectory_port z (beal_sens_trajectory_off z) sg tt`;
      `beal_sens_trajectory_curve z gm tt`; `lower:bool`; `j:num`; `r:real`]
     BEAL_SENS_PORT_DEPTH_LE) THEN
    ASM_REWRITE_TAC[] THEN
    MP_TAC(SPECL [`N:num`; `beal_sens_trajectory_curve z gm tt`; `r:real`;
                  `j:num`] BEAL_SENS_CURVE_CAP_LE_LINE) THEN
    ANTS_TAC THENL [UNDISCH_TAC `j < N:num` THEN ARITH_TAC; ALL_TAC] THEN
    MP_TAC(SPECL [`z:beal_sens_trajectory`; `gm:num->real`; `sg:num->real`;
                  `beal_sens_trajectory_off z`; `tt:real`; `j:num`; `r:real`]
      BEAL_SENS_TRAJECTORY_LINE_GAP) THEN
    MP_TAC(SPECL [`z:beal_sens_trajectory`; `r:real`;
                  `(gm:num->real) j - sg j`]
      BEAL_SENS_TRAJECTORY_DIV_BOUND) THEN
    ASM_SMT_TAC[IN_REAL_INTERVAL];
    ASM_SIMP_TAC[BEAL_PROF_RISE_OF_NOT_MEM] THEN
    MATCH_MP_TAC(REAL_ARITH `x = &0 ==> x <= &0`) THEN
    MATCH_MP_TAC BEAL_SENS_PORT_DEPTH_ZERO THEN ASM_REWRITE_TAC[] THEN
    ASM_CASES_TAC `r <= beal_band_lo (beal_sens_trajectory_b z)` THENL
     [MATCH_MP_TAC BEAL_SENS_TRAJECTORY_CHEAP THEN ASM_REWRITE_TAC[];
      ASM_SMT_TAC[IN_REAL_INTERVAL]]]);;

let BEAL_SENS_TRAJECTORY_EVENTUALLY_WINDOW = prove
 (`!(N:num) z gm sg lower (j:num).
        beal_sens_trajectory N z /\ j < N
        ==> eventually
              (\tt. beal_prof_window (&0)
                      (beal_sens_trajectory_sent N z gm sg lower j tt))
              at_posinfinity`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPEC_ALL BEAL_SENS_TRAJECTORY_EVENTUALLY_BOUNDED) THEN
  ASM_SMT_TAC[EVENTUALLY_MONO; BEAL_PROF_WINDOW_OF_LE;
    BEAL_PROF_RADIAL_MEASURABLE; BEAL_PROF_RADIAL_LE]);;

let BEAL_SENS_TRAJECTORY_TENDS_SENT = prove
 (`!(N:num) z gm sg lower (j:num).
        beal_sens_trajectory N z /\ j < N
        ==> ((\tt. beal_meas_integral_on beal_prof_log_haar (:real)
                     (\r. abs(beal_sens_trajectory_sent N z gm sg lower j tt
                                r -
                              beal_sens_trajectory_target z gm sg j r)))
             ---> &0) at_posinfinity`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPEC_ALL BEAL_SENS_TRAJECTORY_EVENTUALLY_BOUNDED) THEN
  ASM_REWRITE_TAC[BEAL_PROF_EVENTUALLY_AT_TOP] THEN
  DISCH_THEN(X_CHOOSE_THEN `f:real->real` (CONJUNCTS_THEN2 ASSUME_TAC
   (X_CHOOSE_THEN `u:real` (LABEL_TAC "hb")))) THEN
  SUBGOAL_THEN
   `beal_prof_window (&0) (beal_sens_trajectory_target z gm sg j)`
  ASSUME_TAC THENL
   [REWRITE_TAC[beal_sens_trajectory_target; BEAL_BAND_WINDOW_LID];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `beal_meas_integrable_on beal_prof_log_haar (:real)
      (\r. max (f r) (beal_sens_trajectory_target z gm sg j r))`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL
     [`&0`;
      `\r:real. max ((f:real->real) r)
                    (beal_sens_trajectory_target z gm sg j r)`]
     BEAL_PROF_WINDOW_LOG_INTEGRABLE) THEN
    REWRITE_TAC[REAL_SUB_RZERO] THEN DISCH_THEN MATCH_MP_TAC THEN
    MATCH_MP_TAC BEAL_PROF_WINDOW_SUP THEN ASM_REWRITE_TAC[ETA_AX];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`beal_prof_log_haar`; `(:real)`;
    `\(tt:real) (r:real).
        abs(beal_sens_trajectory_sent N z gm sg lower j tt r -
            beal_sens_trajectory_target z gm sg j r)`;
    `\r:real. &0`;
    `\r:real. max ((f:real->real) r)
                  (beal_sens_trajectory_target z gm sg j r)`]
   BEAL_MEAS_DOMINATED_CONVERGENCE_AT_POSINFINITY) THEN
  ASM_REWRITE_TAC[BEAL_PROF_LOG_HAAR_MEAS; IN_UNIV; BEAL_MEAS_INTEGRAL_CONST;
                  REAL_MUL_RZERO] THEN
  ANTS_TAC THENL [ALL_TAC; SIMP_TAC[]] THEN CONJ_TAC THENL
   [EXISTS_TAC `u:real` THEN X_GEN_TAC `tt:real` THEN DISCH_TAC THEN
    REMOVE_THEN "hb" (MP_TAC o SPEC `tt:real`) THEN ASM_REWRITE_TAC[] THEN
    STRIP_TAC THEN
    SUBGOAL_THEN
     `beal_meas_ae beal_prof_log_haar
       (\r. abs(abs(beal_sens_trajectory_sent N z gm sg lower j tt r -
                    beal_sens_trajectory_target z gm sg j r)) <=
            max (f r) (beal_sens_trajectory_target z gm sg j r))`
    ASSUME_TAC THENL
     [ASM_SMT_TAC[BEAL_MEAS_AE_MONO; BEAL_PROF_LOG_HAAR_AE_POS;
        BEAL_PROF_RADIAL_LE; BEAL_PROF_WINDOW_TO_RADIAL];
      ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC BEAL_MEAS_INTEGRABLE_BOUND THEN
    EXISTS_TAC
     `\r:real. max ((f:real->real) r)
                   (beal_sens_trajectory_target z gm sg j r)` THEN
    ASM_REWRITE_TAC[BEAL_PROF_LOG_HAAR_MEAS; REAL_LEBESGUE_MEASURABLE_UNIV;
                    IN_UNIV] THEN
    MATCH_MP_TAC REAL_MEASURABLE_ON_ABS THEN
    ASM_SMT_TAC[REAL_MEASURABLE_ON_SUB; ETA_AX; BEAL_PROF_RADIAL_MEASURABLE;
      BEAL_PROF_WINDOW_TO_RADIAL];
    MATCH_MP_TAC BEAL_MEAS_AE_MONO THEN
    EXISTS_TAC
     `\r. eventually
            (\tt. beal_sens_trajectory_sent N z gm sg lower j tt r =
                  beal_sens_trajectory_target z gm sg j r)
            at_posinfinity` THEN
    CONJ_TAC THENL
     [ASM_SIMP_TAC[BEAL_SENS_TRAJECTORY_AE_SENT_EQ];
      ALL_TAC] THEN
    ASM_SMT_TAC[REALLIM_EVENTUALLY; IMP_CONJ; EVENTUALLY_MONO]]);;

type_invention_error := false;;
