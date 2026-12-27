(* ========================================================================= *)
(* Straight tents for the high sensor batches: the nominal (unbent) shape    *)
(* of a batch, a fixed bound on its slopes, its window, and the depth and    *)
(* slack estimates on the core, the window and near an earlier stage.        *)
(*                                                                           *)
(* Encoding. Radii, stages and batches are those of                          *)
(* RH/rh_activation_high_batch.ml (a radius is a real r with                 *)
(* rh_activation_high_radius r), tents of RH/rh_activation_sensor_tent.ml,   *)
(* the straight tent rh_activation_tent_near of                              *)
(* RH/rh_activation_low_near.ml, windows of                                  *)
(* RH/rh_activation_gain_window.ml and small tents of                        *)
(* RH/rh_activation_extraction_cover.ml. The shape of a batch, the bound     *)
(* on its slopes and the slope are rh_activation_high_shape r b,             *)
(* rh_activation_high_bound r and rh_activation_high_steep r; the shape is   *)
(* rh_activation_tent_near with depth the stage depth, slope                 *)
(* rh_activation_high_steep r and scale the batch scale (the conditions on   *)
(* these parameters that the lemmas on rh_activation_tent_near need are      *)
(* RH_ACTIVATION_HIGH_TENTS_PARAMS).                                         *)
(*                                                                           *)
(* The lemmas assume rh_activation_high_radius r.                            *)
(* RH_ACTIVATION_HIGH_SHAPE: the shape of a batch is a tent. Internal:       *)
(* RH_ACTIVATION_HIGH_TENTS_PARAMS, _SHAPE_NEG, _SHAPE_HIGH, _SHAPE_LOW.     *)
(*                                                                           *)
(* Priority: prioritize_real.                                                *)
(* ========================================================================= *)

type_invention_error := false;;
needs "RH/rh_activation_high_batch.ml";;
needs "RH/rh_activation_gain_window.ml";;
needs "RH/rh_activation_extraction_cover.ml";;
needs "RH/rh_activation_low_near.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* The tent of a batch and the bound on its slopes.                          *)
(* ------------------------------------------------------------------------- *)

let rh_activation_high_steep = new_definition
 `rh_activation_high_steep (r:real) = &4 / r`;;

let rh_activation_high_shape = new_definition
 `rh_activation_high_shape (r:real) (b:rh_activation_high_batch) =
        rh_activation_tent_near
          (rh_activation_high_stage_depth (rh_activation_high_batch_stage b))
          (rh_activation_high_steep r)
          (rh_activation_high_batch_scale b)`;;

let rh_activation_high_bound = new_definition
 `rh_activation_high_bound (r:real) = &2 * rh_activation_high_steep r`;;

(* ------------------------------------------------------------------------- *)
(* Internal: the parameters of rh_activation_tent_near, and the shape away   *)
(* from the center, on the core and on the window.                           *)
(* ------------------------------------------------------------------------- *)

let RH_ACTIVATION_HIGH_TENTS_PARAMS = prove
 (`!r b. rh_activation_high_radius r
         ==> &0 < rh_activation_high_stage_depth
                    (rh_activation_high_batch_stage b) /\
             rh_activation_high_stage_depth (rh_activation_high_batch_stage b) <
             rh_activation_high_steep r /\
             &0 < rh_activation_high_batch_scale b /\
             &1 / &16 <= rh_activation_high_stage_depth
                           (rh_activation_high_batch_stage b) /\
             rh_activation_high_stage_depth (rh_activation_high_batch_stage b)
             <= &1 / &2 /\
             &16 <= rh_activation_high_steep r /\
             rh_activation_high_steep r * r = &4`,
  ASM_SMT_TAC[rh_activation_high_radius; RH_ACTIVATION_HIGH_STAGE_DEPTH_BOUNDS;
    RH_ACTIVATION_HIGH_BATCH_SCALE_POS; rh_activation_high_steep; REAL_LE_RDIV_EQ;
    REAL_DIV_RMUL]);;

let RH_ACTIVATION_HIGH_TENTS_SHAPE_NEG = prove
 (`!r b x. rh_activation_high_radius r /\
           r <= abs(log x - rh_activation_high_batch_center b)
           ==> rh_activation_tent_w (rh_activation_high_shape r b) x < &0`,
  ASM_SMT_TAC[REAL_NOT_LE; RH_ACTIVATION_HIGH_TENTS_PARAMS;
    RH_ACTIVATION_TENT_NEAR_SUPPORT; rh_activation_high_shape;
    RH_ACTIVATION_HIGH_BATCH_LOG_SCALE; rh_activation_high_radius]);;

let RH_ACTIVATION_HIGH_TENTS_SHAPE_HIGH = prove
 (`!r b x.
        rh_activation_high_radius r /\ x IN rh_activation_high_batch_core b r
        ==> (&3 / &4 *
             rh_activation_high_stage_depth (rh_activation_high_batch_stage b)) *
            x <= rh_activation_tent_w (rh_activation_high_shape r b) x`,
  REPEAT GEN_TAC THEN REWRITE_TAC[RH_ACTIVATION_HIGH_BATCH_MEM_CORE] THEN
  STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o SPEC `b:rh_activation_high_batch` o
    MATCH_MP RH_ACTIVATION_HIGH_TENTS_PARAMS) THEN
  MP_TAC(SPECL
   [`rh_activation_high_stage_depth (rh_activation_high_batch_stage b)`;
    `rh_activation_high_steep r`; `rh_activation_high_batch_scale b`;
    `x:real`; `rh_activation_high_radius_inner r`]
   RH_ACTIVATION_TENT_NEAR_REACH) THEN
  ASM_REWRITE_TAC[GSYM rh_activation_high_shape;
                  RH_ACTIVATION_HIGH_BATCH_LOG_SCALE] THEN
  ANTS_TAC THENL
   [ASM_SMT_TAC[RH_ACTIVATION_HIGH_RADIUS_INNER_SMALL];
    ALL_TAC] THEN
  MATCH_MP_TAC(REAL_ARITH `a <= b ==> b <= w ==> a <= w`) THEN
  ASM_SMT_TAC[REAL_LE_RMUL; rh_activation_high_radius_inner]);;

let RH_ACTIVATION_HIGH_TENTS_SHAPE_LOW = prove
 (`!r b x.
        rh_activation_high_radius r /\ x IN rh_activation_high_batch_window b r
        ==> rh_activation_tent_w (rh_activation_high_shape r b) x +
            rh_activation_high_batch_left b r / &100 <=
            (rh_activation_high_stage_depth (rh_activation_high_batch_stage b) +
             &1 / &100) * x`,
  ASM_SMT_TAC[rh_activation_high_batch_window; IN_REAL_INTERVAL;
    RH_ACTIVATION_HIGH_TENTS_PARAMS; rh_activation_high_shape;
    RH_ACTIVATION_TENT_W_NEAR; REAL_LE_MUL]);;

(* ------------------------------------------------------------------------- *)
(* The shape is a tent; positivity of the bound; small slopes.               *)
(* ------------------------------------------------------------------------- *)

let RH_ACTIVATION_HIGH_SHAPE = prove
 (`!r b. rh_activation_high_radius r
         ==> rh_activation_tent (rh_activation_high_shape r b)`,
  ASM_SMT_TAC[rh_activation_high_shape; RH_ACTIVATION_TENT_NEAR;
    RH_ACTIVATION_HIGH_TENTS_PARAMS]);;

let RH_ACTIVATION_HIGH_BOUND_POS = prove
 (`!r. rh_activation_high_radius r ==> &0 < rh_activation_high_bound r`,
  ASM_SMT_TAC[rh_activation_high_bound; RH_ACTIVATION_HIGH_TENTS_PARAMS]);;

let RH_ACTIVATION_HIGH_SHAPE_SMALL = prove
 (`!r b. rh_activation_high_radius r
         ==> rh_activation_tent_small (rh_activation_high_shape r b)
                                      (rh_activation_high_bound r)`,
  ASM_SMT_TAC[rh_activation_tent_small; rh_activation_high_shape;
    rh_activation_high_bound; RH_ACTIVATION_TENT_NEAR_SMALL;
    RH_ACTIVATION_HIGH_TENTS_PARAMS]);;

(* ------------------------------------------------------------------------- *)
(* Window, core height and slack.                                            *)
(* ------------------------------------------------------------------------- *)

let RH_ACTIVATION_HIGH_SHAPE_WINDOW = prove
 (`!r b hi.
        rh_activation_high_radius r /\ rh_activation_high_batch_scale b <= hi
        ==> rh_activation_tent_window (rh_activation_high_shape r b)
              (rh_activation_high_batch_left b r)
              (rh_activation_high_batch_right b r) hi`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o SPEC `b:rh_activation_high_batch` o
    MATCH_MP RH_ACTIVATION_HIGH_TENTS_PARAMS) THEN
  FIRST_ASSUM(ASSUME_TAC o SPEC `b:rh_activation_high_batch` o
    MATCH_MP RH_ACTIVATION_HIGH_BATCH_LEFT_LT_SCALE) THEN
  FIRST_ASSUM(ASSUME_TAC o SPEC `b:rh_activation_high_batch` o
    MATCH_MP RH_ACTIVATION_HIGH_BATCH_SCALE_LT_RIGHT) THEN
  MP_TAC(SPECL
   [`rh_activation_high_stage_depth (rh_activation_high_batch_stage b)`;
    `rh_activation_high_steep r`; `rh_activation_high_batch_scale b`;
    `rh_activation_high_batch_left b r`] RH_ACTIVATION_TENT_NEAR_LEFT) THEN
  MP_TAC(SPECL
   [`rh_activation_high_stage_depth (rh_activation_high_batch_stage b)`;
    `rh_activation_high_steep r`; `rh_activation_high_batch_scale b`;
    `rh_activation_high_batch_right b r`] RH_ACTIVATION_TENT_NEAR_RIGHT) THEN
  ASM_REWRITE_TAC[GSYM rh_activation_high_shape] THEN
  REPEAT DISCH_TAC THEN
  MP_TAC(SPECL [`r:real`; `b:rh_activation_high_batch`;
                `rh_activation_high_batch_left b r`]
    RH_ACTIVATION_HIGH_TENTS_SHAPE_NEG) THEN
  MP_TAC(SPECL [`r:real`; `b:rh_activation_high_batch`;
                `rh_activation_high_batch_right b r`]
    RH_ACTIVATION_HIGH_TENTS_SHAPE_NEG) THEN
  ASM_REWRITE_TAC[rh_activation_high_batch_left;
                  rh_activation_high_batch_right; LOG_EXP] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[rh_activation_high_batch_left;
                              rh_activation_high_batch_right;
                              rh_activation_high_radius]) THEN
  ASM_SIMP_TAC[REAL_ARITH `abs((c + r) - c) = abs r /\ abs((c - r) - c) = abs r`;
    REAL_ARITH `&0 < r ==> r <= abs r`] THEN
  REWRITE_TAC[rh_activation_tent_window; rh_activation_tent_w;
              REAL_EXP_POS_LT] THEN
  REPEAT DISCH_TAC THEN REPEAT CONJ_TAC THENL
   [ASM_REAL_ARITH_TAC; ASM_REAL_ARITH_TAC; ASM_REAL_ARITH_TAC;
    ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  X_GEN_TAC `s:real` THEN
  MP_TAC(SPECL
   [`rh_activation_high_stage_depth (rh_activation_high_batch_stage b)`;
    `rh_activation_high_steep r`; `rh_activation_high_batch_scale b`;
    `s:real`] RH_ACTIVATION_TENT_NEAR_PEAK) THEN
  ASM_REWRITE_TAC[GSYM rh_activation_high_shape; rh_activation_tent_w] THEN
  MATCH_MP_TAC(REAL_ARITH `y < z ==> x <= y ==> x < z`) THEN
  MATCH_MP_TAC REAL_LTE_TRANS THEN
  EXISTS_TAC `rh_activation_high_batch_scale b` THEN ASM_REWRITE_TAC[] THEN
  GEN_REWRITE_TAC RAND_CONV [GSYM REAL_MUL_LID] THEN
  MATCH_MP_TAC REAL_LT_RMUL THEN ASM_REAL_ARITH_TAC);;

let RH_ACTIVATION_HIGH_SHAPE_HIGH_CORE = prove
 (`!r b x.
        rh_activation_high_radius r /\ x IN rh_activation_high_batch_core b r
        ==> &1 / &100 * x <=
            rh_activation_tent_w (rh_activation_high_shape r b) x`,
  REPEAT STRIP_TAC THEN
  TRANS_TAC REAL_LE_TRANS `(&3 / &4 * rh_activation_high_stage_depth
    (rh_activation_high_batch_stage b)) * x` THEN
  ASM_SMT_TAC[RH_ACTIVATION_HIGH_TENTS_SHAPE_HIGH; REAL_LE_RMUL;
    RH_ACTIVATION_HIGH_BATCH_MEM_CORE; RH_ACTIVATION_HIGH_TENTS_PARAMS]);;

let RH_ACTIVATION_HIGH_SHAPE_LOW_CORE = prove
 (`!r b x.
        rh_activation_high_radius r /\ x IN rh_activation_high_batch_window b r
        ==> rh_activation_tent_w (rh_activation_high_shape r b) x +
            rh_activation_high_batch_left b r / &100 <= &3 / &4 * x`,
  ASM_SMT_TAC[REAL_LE_TRANS; RH_ACTIVATION_HIGH_TENTS_SHAPE_LOW; REAL_LE_RMUL;
    RH_ACTIVATION_HIGH_BATCH_MEM_WINDOW; RH_ACTIVATION_HIGH_TENTS_PARAMS]);;

let RH_ACTIVATION_HIGH_SHAPE_LOW_BOOST = prove
 (`!r b b0 x p y.
        rh_activation_high_radius r /\
        rh_activation_high_stage_can_back (rh_activation_high_batch_stage b0)
                                          (rh_activation_high_batch_stage b) /\
        &0 < x /\ &0 < p /\
        x * p IN rh_activation_high_batch_half_core b0 r /\
        y IN rh_activation_high_batch_window b r /\
        abs(log y - log x) <= rh_activation_high_radius_inner r / &2
        ==> rh_activation_tent_w (rh_activation_high_shape r b) y +
            rh_activation_high_batch_left b r / &100 <=
            rh_activation_tent_w (rh_activation_high_shape r b0) (p * y) / p`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `&0 < y` ASSUME_TAC THENL
   [ASM_MESON_TAC[RH_ACTIVATION_HIGH_BATCH_MEM_WINDOW]; ALL_TAC] THEN
  SUBGOAL_THEN `p * y IN rh_activation_high_batch_core b0 r` ASSUME_TAC THENL
   [MATCH_MP_TAC RH_ACTIVATION_HIGH_BATCH_CORE_OF_NEAR_HALF_CORE THEN
    ASM_SMT_TAC[REAL_LT_MUL; LOG_MUL];
    ALL_TAC] THEN
  MP_TAC(SPECL [`r:real`; `b:rh_activation_high_batch`; `y:real`]
    RH_ACTIVATION_HIGH_TENTS_SHAPE_LOW) THEN
  MP_TAC(SPECL [`r:real`; `b0:rh_activation_high_batch`; `p * y:real`]
    RH_ACTIVATION_HIGH_TENTS_SHAPE_HIGH) THEN
  ASM_SIMP_TAC[REAL_LE_RDIV_EQ] THEN
  MP_TAC(SPECL [`r:real`; `b0:rh_activation_high_batch`]
    RH_ACTIVATION_HIGH_TENTS_PARAMS) THEN
  MP_TAC(SPEC_ALL RH_ACTIVATION_HIGH_TENTS_PARAMS) THEN
  FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I
   [rh_activation_high_stage_can_back]) THEN ASM_REWRITE_TAC[] THEN
  SPEC_TAC(`rh_activation_high_stage_depth
              (rh_activation_high_batch_stage b0)`,`d0:real`) THEN
  SPEC_TAC(`rh_activation_high_stage_depth
              (rh_activation_high_batch_stage b)`,`d:real`) THEN
  SPEC_TAC(`rh_activation_tent_w (rh_activation_high_shape r b0) (p * y)`,
           `w0:real`) THEN
  SPEC_TAC(`rh_activation_tent_w (rh_activation_high_shape r b) y`,
           `w:real`) THEN
  SPEC_TAC(`rh_activation_high_batch_left b r`,`l:real`) THEN
  REPEAT STRIP_TAC THEN
  TRANS_TAC REAL_LE_TRANS `((d + &1 / &100) * y) * p` THEN
  CONJ_TAC THENL [MATCH_MP_TAC REAL_LE_RMUL THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  TRANS_TAC REAL_LE_TRANS `(&3 / &4 * d0) * p * y` THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `((d + &1 / &100) * y) * p = (d + &1 / &100) * (p * y)`
  SUBST1_TAC THENL [REAL_ARITH_TAC; ALL_TAC] THEN
  MATCH_MP_TAC REAL_LE_RMUL THEN CONJ_TAC THENL
   [ASM_REAL_ARITH_TAC; MATCH_MP_TAC REAL_LE_MUL THEN ASM_REAL_ARITH_TAC]);;
