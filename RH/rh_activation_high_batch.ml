(* ========================================================================= *)
(* Scales and intervals for high sensor batches, in logarithmic scale        *)
(* coordinates: radii, stages with their depths and the backing relation,    *)
(* batches with their scale, outer window, core and half core, installation  *)
(* histories, backing by installed half cores, and coverage modulo           *)
(* dilation.                                                                 *)
(*                                                                           *)
(* Encoding.                                                                 *)
(*  - A radius is a real r (the outer radius) with the predicate             *)
(*    rh_activation_high_radius r (0 < r and r <= 1/4). The inner radius is  *)
(*    rh_activation_high_radius_inner r = r / 1000.                          *)
(*  - The stages are the type rh_activation_high_stage (constructors         *)
(*    rh_activation_high_stage_first, _second, _third), with the depth       *)
(*    rh_activation_high_stage_depth and the backing relation                *)
(*    rh_activation_high_stage_can_back source target.                       *)
(*  - A batch (a stage and a center) is an element of the record type        *)
(*    rh_activation_high_batch with constructor rh_activation_high_batch_mk  *)
(*    and accessors rh_activation_high_batch_stage, _center. Its scale, the  *)
(*    two ends of its window, the window, the core and the half core are     *)
(*    rh_activation_high_batch_scale b, _left b r, _right b r, _window b r,  *)
(*    _core b r, _half_core b r (the intervals are real_interval).           *)
(*  - A block is a list of batches and a history is a list of blocks; that   *)
(*    a batch b belongs to the history hist is: MEM blk hist and MEM b blk   *)
(*    for some block blk. Backing and coverage are                           *)
(*    rh_activation_high_backed and rh_activation_high_covers; in the        *)
(*    latter, for all large s is: for all s at least some s0.                *)
(*  - Lemmas that use the bounds of a radius assume                          *)
(*    rh_activation_high_radius r.                                           *)
(*                                                                           *)
(* Priority: prioritize_real.                                                *)
(* ========================================================================= *)
(* Pruned for this repository: 34 of the 36 theorems of this file are kept.  *)

type_invention_error := false;;
needs "RH/rh_activation_log_interval.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* Radii.                                                                    *)
(* ------------------------------------------------------------------------- *)

let rh_activation_high_radius = new_definition
 `rh_activation_high_radius (r:real) <=> &0 < r /\ r <= &1 / &4`;;

let rh_activation_high_radius_inner = new_definition
 `rh_activation_high_radius_inner (r:real) = r / &1000`;;

let RH_ACTIVATION_HIGH_RADIUS_INNER_POS = prove
 (`!r. rh_activation_high_radius r ==> &0 < rh_activation_high_radius_inner r`,
  REWRITE_TAC[rh_activation_high_radius; rh_activation_high_radius_inner] THEN
  REAL_ARITH_TAC);;

let RH_ACTIVATION_HIGH_RADIUS_INNER_SMALL = prove
 (`!r. rh_activation_high_radius r
       ==> rh_activation_high_radius_inner r <= &1 / &4`,
  REWRITE_TAC[rh_activation_high_radius; rh_activation_high_radius_inner] THEN
  REAL_ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* Stages.                                                                   *)
(* ------------------------------------------------------------------------- *)

let rh_activation_high_stage_INDUCT,rh_activation_high_stage_RECURSION =
  define_type
   "rh_activation_high_stage = rh_activation_high_stage_first
                             | rh_activation_high_stage_second
                             | rh_activation_high_stage_third";;

let rh_activation_high_stage_depth = define
 `(rh_activation_high_stage_depth rh_activation_high_stage_first = &1 / &2) /\
  (rh_activation_high_stage_depth rh_activation_high_stage_second = &1 / &5) /\
  (rh_activation_high_stage_depth rh_activation_high_stage_third = &1 / &16)`;;

let RH_ACTIVATION_HIGH_STAGE_DEPTH_BOUNDS = prove
 (`!i. &1 / &16 <= rh_activation_high_stage_depth i /\
       rh_activation_high_stage_depth i <= &1 / &2`,
  ASM_SMT_TAC[rh_activation_high_stage_INDUCT; rh_activation_high_stage_depth]);;

let rh_activation_high_stage_can_back = new_definition
 `rh_activation_high_stage_can_back (source:rh_activation_high_stage) target <=>
        rh_activation_high_stage_depth target <=
        rh_activation_high_stage_depth source / &2`;;

let RH_ACTIVATION_HIGH_STAGE_FIRST_CAN_BACK = prove
 (`rh_activation_high_stage_can_back rh_activation_high_stage_first
                                     rh_activation_high_stage_second`,
  REWRITE_TAC[rh_activation_high_stage_can_back;
              rh_activation_high_stage_depth] THEN REAL_ARITH_TAC);;

let RH_ACTIVATION_HIGH_STAGE_SECOND_CAN_BACK = prove
 (`rh_activation_high_stage_can_back rh_activation_high_stage_second
                                     rh_activation_high_stage_third`,
  REWRITE_TAC[rh_activation_high_stage_can_back;
              rh_activation_high_stage_depth] THEN REAL_ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* Batches.                                                                  *)
(* ------------------------------------------------------------------------- *)

let rh_activation_high_batch_INDUCT,rh_activation_high_batch_RECURSION =
  define_type
   "rh_activation_high_batch =
      rh_activation_high_batch_mk rh_activation_high_stage real";;

let rh_activation_high_batch_stage = define
 `rh_activation_high_batch_stage (rh_activation_high_batch_mk st z) = st`;;

let rh_activation_high_batch_center = define
 `rh_activation_high_batch_center (rh_activation_high_batch_mk st z) = z`;;

let rh_activation_high_batch_scale = new_definition
 `rh_activation_high_batch_scale (b:rh_activation_high_batch) =
        exp(rh_activation_high_batch_center b)`;;

let rh_activation_high_batch_left = new_definition
 `rh_activation_high_batch_left (b:rh_activation_high_batch) (r:real) =
        exp(rh_activation_high_batch_center b - r)`;;

let rh_activation_high_batch_right = new_definition
 `rh_activation_high_batch_right (b:rh_activation_high_batch) (r:real) =
        exp(rh_activation_high_batch_center b + r)`;;

let rh_activation_high_batch_window = new_definition
 `rh_activation_high_batch_window (b:rh_activation_high_batch) (r:real) =
        real_interval[rh_activation_high_batch_left b r,
                      rh_activation_high_batch_right b r]`;;

let rh_activation_high_batch_core = new_definition
 `rh_activation_high_batch_core (b:rh_activation_high_batch) (r:real) =
        real_interval[exp(rh_activation_high_batch_center b -
                          rh_activation_high_radius_inner r),
                      exp(rh_activation_high_batch_center b +
                          rh_activation_high_radius_inner r)]`;;

let rh_activation_high_batch_half_core = new_definition
 `rh_activation_high_batch_half_core (b:rh_activation_high_batch) (r:real) =
        real_interval[exp(rh_activation_high_batch_center b -
                          rh_activation_high_radius_inner r / &2),
                      exp(rh_activation_high_batch_center b +
                          rh_activation_high_radius_inner r / &2)]`;;

let RH_ACTIVATION_HIGH_BATCH_SCALE_POS = prove
 (`!b. &0 < rh_activation_high_batch_scale b`,
  REWRITE_TAC[rh_activation_high_batch_scale; REAL_EXP_POS_LT]);;

let RH_ACTIVATION_HIGH_BATCH_LOG_SCALE = prove
 (`!b. log(rh_activation_high_batch_scale b) = rh_activation_high_batch_center b`,
  REWRITE_TAC[rh_activation_high_batch_scale; LOG_EXP]);;

let RH_ACTIVATION_HIGH_BATCH_LEFT_POS = prove
 (`!b r. &0 < rh_activation_high_batch_left b r`,
  REWRITE_TAC[rh_activation_high_batch_left; REAL_EXP_POS_LT]);;

let RH_ACTIVATION_HIGH_BATCH_EXP_RADIUS = prove
 (`!r. rh_activation_high_radius r ==> exp r <= &2`,
  ASM_SMT_TAC[rh_activation_high_radius; REAL_EXP_BOUND_LEMMA]);;

let RH_ACTIVATION_HIGH_BATCH_LEFT_LT_SCALE = prove
 (`!b r. rh_activation_high_radius r
         ==> rh_activation_high_batch_left b r < rh_activation_high_batch_scale b`,
  ASM_SMT_TAC[rh_activation_high_radius; rh_activation_high_batch_left;
    rh_activation_high_batch_scale; REAL_EXP_MONO_LT]);;

let RH_ACTIVATION_HIGH_BATCH_SCALE_LT_RIGHT = prove
 (`!b r. rh_activation_high_radius r
         ==> rh_activation_high_batch_scale b < rh_activation_high_batch_right b r`,
  ASM_SMT_TAC[rh_activation_high_radius; rh_activation_high_batch_right;
    rh_activation_high_batch_scale; REAL_EXP_MONO_LT]);;

let RH_ACTIVATION_HIGH_BATCH_HALF_SCALE_LE_LEFT = prove
 (`!b r. rh_activation_high_radius r
         ==> rh_activation_high_batch_scale b / &2 <=
             rh_activation_high_batch_left b r`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RH_ACTIVATION_HIGH_BATCH_EXP_RADIUS) THEN
  ASM_SIMP_TAC[rh_activation_high_batch_left; rh_activation_high_batch_scale;
    REAL_EXP_SUB; real_div; REAL_LE_LMUL; REAL_EXP_POS_LE; REAL_LE_INV2;
    REAL_EXP_POS_LT]);;

let RH_ACTIVATION_HIGH_BATCH_MEM_WINDOW = prove
 (`!b r s. s IN rh_activation_high_batch_window b r <=>
           &0 < s /\ abs(log s - rh_activation_high_batch_center b) <= r`,
  REWRITE_TAC[rh_activation_high_batch_window; rh_activation_high_batch_left;
              rh_activation_high_batch_right; RH_ACTIVATION_MEM_LOG_ICC]);;

let RH_ACTIVATION_HIGH_BATCH_MEM_CORE = prove
 (`!b r s. s IN rh_activation_high_batch_core b r <=>
           &0 < s /\
           abs(log s - rh_activation_high_batch_center b) <=
           rh_activation_high_radius_inner r`,
  REWRITE_TAC[rh_activation_high_batch_core; RH_ACTIVATION_MEM_LOG_ICC]);;

let RH_ACTIVATION_HIGH_BATCH_MEM_HALF_CORE = prove
 (`!b r s. s IN rh_activation_high_batch_half_core b r <=>
           &0 < s /\
           abs(log s - rh_activation_high_batch_center b) <=
           rh_activation_high_radius_inner r / &2`,
  REWRITE_TAC[rh_activation_high_batch_half_core; RH_ACTIVATION_MEM_LOG_ICC]);;

let RH_ACTIVATION_HIGH_BATCH_CORE_OF_NEAR_HALF_CORE = prove
 (`!b r s t. s IN rh_activation_high_batch_half_core b r /\ &0 < t /\
             abs(log t - log s) <= rh_activation_high_radius_inner r / &2
             ==> t IN rh_activation_high_batch_core b r`,
  ASM_SMT_TAC[RH_ACTIVATION_HIGH_BATCH_MEM_HALF_CORE;
    RH_ACTIVATION_HIGH_BATCH_MEM_CORE]);;

(* ------------------------------------------------------------------------- *)
(* Installation histories: backing and coverage.                             *)
(* ------------------------------------------------------------------------- *)

let rh_activation_high_backed = new_definition
 `rh_activation_high_backed (r:real) (hist:(rh_activation_high_batch list)list)
                            (target:rh_activation_high_stage) (s:real) <=>
        ?blk b. MEM blk hist /\ MEM b blk /\
                rh_activation_high_stage_can_back
                  (rh_activation_high_batch_stage b) target /\
                s IN rh_activation_high_batch_half_core b r`;;

let rh_activation_high_covers = new_definition
 `rh_activation_high_covers (r:real) (hist:(rh_activation_high_batch list)list)
                            (ell:real) <=>
        ?s0. !s. s0 <= s
                 ==> ?n blk b. MEM blk hist /\ MEM b blk /\
                               s / ell pow n IN
                               rh_activation_high_batch_core b r`;;
