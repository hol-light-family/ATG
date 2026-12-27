(* ========================================================================= *)
(* A sensor tent as a mask. A line l (slope a, intercept b) is the affine    *)
(* pair (a axis, b) on the plane; a tent is the two-clause mask whose head   *)
(* clause is the increasing branch and whose single side clause is the       *)
(* decreasing branch, so its mask profile at P is the tent profile           *)
(* rh_activation_tent_w t at the horizontal coordinate of P.                 *)
(*                                                                           *)
(* Encoding.                                                                 *)
(*  - Lines and tents are those of RH/rh_activation_sensor_tent.ml (lines    *)
(*    l:real#real with slope FST l and intercept SND l; tents are records    *)
(*    rh_activation_tent with validity rh_activation_tent t; sensors are     *)
(*    (L,R)rh_activation_sensors with validity rh_activation_sensors S).     *)
(*  - Masks and pairs are those of RH/rh_pressure_mask_basic.ml and          *)
(*    RH/rh_pressure_pl_pair.ml; the axis is rh_axis                         *)
(*    (RH/rh_price_geometry_axis.ml); the horizontal coordinate of P is      *)
(*    P$1.                                                                   *)
(*  - The affine pair of a line l is rh_activation_line_pair l; the mask of  *)
(*    a tent t is rh_activation_tent_mask t (its row set is the singleton of *)
(*    ixunit); that it is a mask is RH_ACTIVATION_TENT_MASK_VALID. The mask  *)
(*    of the sensor i of S is rh_activation_sensors_masks S i.               *)
(*  - The profile lemmas assume rh_activation_tent t;                        *)
(*    RH_ACTIVATION_SENSORS_NEG assumes rh_activation_sensors S and an index *)
(*    in the index set. RH_ACTIVATION_TENT_MASK_LOWER holds as an equality   *)
(*    of masks with no hypothesis.                                           *)
(*                                                                           *)
(* Overload priority: prioritize_real (stated in the preamble).              *)
(* ========================================================================= *)

type_invention_error := false;;
needs "RH/rh_activation_sensor_tent.ml";;
needs "RH/rh_pressure_mask_basic.ml";;
needs "RH/rh_price_geometry_axis.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* Lines as affine pairs.                                                    *)
(* ------------------------------------------------------------------------- *)

let rh_activation_line_pair = new_definition
 `rh_activation_line_pair (l:real#real) = rh_pair_mk (FST l % rh_axis) (SND l)`;;

let RH_ACTIVATION_LINE_PAIR_APPLY = prove
 (`!(l:real#real) (P:real^2).
        rh_pair_eval (rh_activation_line_pair l) P =
        rh_activation_line_eval l (P$1)`,
  REWRITE_TAC[rh_activation_line_pair; RH_PAIR_MK_APPLY; DOT_LMUL;
              RH_AXIS_INNER; rh_activation_line_eval]);;

let RH_ACTIVATION_LINE_PAIR_SITE = prove
 (`!l:real#real. rh_pair_site (rh_activation_line_pair l) = FST l % rh_axis`,
  REWRITE_TAC[rh_activation_line_pair; RH_PAIR_MK_PROJ]);;

let RH_ACTIVATION_LINE_PAIR_B = prove
 (`!l:real#real. rh_pair_b (rh_activation_line_pair l) = SND l`,
  REWRITE_TAC[rh_activation_line_pair; RH_PAIR_MK_PROJ]);;

let RH_ACTIVATION_LINE_PAIR_LOWER = prove
 (`!(l:real#real) r.
        rh_activation_line_pair (rh_activation_line_lower l r) =
        rh_activation_line_pair l + rh_pair_mk (vec 0) (--r)`,
  REWRITE_TAC[rh_activation_line_pair; rh_activation_line_lower; rh_pair_mk;
              PASTECART_ADD; GSYM LIFT_ADD; VECTOR_ADD_RID; real_sub]);;

(* ------------------------------------------------------------------------- *)
(* Tents as two-clause masks.                                                *)
(* ------------------------------------------------------------------------- *)

let rh_activation_tent_mask = new_definition
 `rh_activation_tent_mask (t:rh_activation_tent) =
    RhMask {ixunit} (rh_activation_tent_i t) (\y. rh_activation_tent_j t)
           (\y. rh_activation_line_pair (rh_activation_tent_row t))
           (\i. rh_activation_line_pair (rh_activation_tent_head t i))
           (\y j. rh_activation_line_pair (rh_activation_tent_side t j))`;;

let RH_ACTIVATION_TENT_MASK_VALID = prove
 (`!t:rh_activation_tent.
        rh_activation_tent t ==> rh_mask_valid (rh_activation_tent_mask t)`,
  SIMP_TAC[rh_activation_tent; rh_mask_valid; rh_activation_tent_mask; rh_mask_y;
    rh_mask_i; rh_mask_j; rh_mask_row; rh_mask_head; rh_mask_side;
    RH_ACTIVATION_LINE_PAIR_B; FINITE_SING]);;

let RH_ACTIVATION_TENT_MASK_HEAD_PROFILE = prove
 (`!(t:rh_activation_tent) (P:real^2).
        rh_activation_tent t
        ==> rh_pl_fun (rh_mask_head_profile (rh_activation_tent_mask t)) P =
            rh_activation_tent_f t (P$1)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP RH_ACTIVATION_TENT_FIN) THEN
  ASM_SIMP_TAC[rh_mask_head_profile; rh_activation_tent_mask; rh_mask_i;
    rh_mask_head; rh_activation_tent_f; RH_PL_SUP_PRIME_APPLY; RH_PAIR_PL_APPLY;
    RH_ACTIVATION_LINE_PAIR_APPLY]);;

let RH_ACTIVATION_TENT_MASK_SIDE_PROFILE = prove
 (`!(t:rh_activation_tent) y (P:real^2).
        rh_activation_tent t
        ==> rh_pl_fun (rh_mask_side_profile (rh_activation_tent_mask t) y) P =
            rh_activation_tent_g t (P$1)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP RH_ACTIVATION_TENT_FIN) THEN
  ASM_SIMP_TAC[rh_mask_side_profile; rh_activation_tent_g;
    rh_activation_tent_mask; rh_mask_j; RH_PL_SUP_PRIME_APPLY;
    RH_PAIR_PL_APPLY] THEN
  AP_TERM_TAC THEN MATCH_MP_TAC IMAGE_EQ THEN
  REWRITE_TAC[RH_MASK_IXOPTION_LEMMA] THEN REPEAT STRIP_TAC THEN
  ASM_REWRITE_TAC[RH_MASK_SIDE_FACET_NONE; RH_MASK_SIDE_FACET_SOME;
    RH_ACTIVATION_TENT_BRANCH; rh_mask_row; rh_mask_side;
    RH_ACTIVATION_LINE_PAIR_APPLY]);;

let RH_ACTIVATION_TENT_MASK_PROFILE = prove
 (`!(t:rh_activation_tent) (P:real^2).
        rh_activation_tent t
        ==> rh_pl_fun (rh_mask_profile (rh_activation_tent_mask t)) P =
            rh_activation_tent_w t (P$1)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[rh_mask_profile] THEN
  SUBGOAL_THEN `rh_mask_y (rh_activation_tent_mask t) = {ixunit}`
  SUBST1_TAC THENL [REWRITE_TAC[rh_activation_tent_mask; rh_mask_y]; ALL_TAC] THEN
  SIMP_TAC[RH_PL_INF_PRIME_APPLY; RH_MASK_IXOPTION_LEMMA; FINITE_SING] THEN
  ASM_SMT_TAC[ixoption; IMAGE_CLAUSES; INF_INSERT_FINITE; FINITE_INSERT;
    FINITE_EMPTY; NOT_INSERT_EMPTY; RH_MASK_CLAUSE_NONE; RH_MASK_CLAUSE_SOME;
    RH_ACTIVATION_TENT_MASK_HEAD_PROFILE; RH_ACTIVATION_TENT_MASK_SIDE_PROFILE;
    rh_activation_tent_w]);;

let RH_ACTIVATION_TENT_MASK_NEG = prove
 (`!t:rh_activation_tent.
        rh_activation_tent t
        ==> rh_pl_fun (rh_mask_profile (rh_activation_tent_mask t)) (vec 0) <
            &0`,
  ASM_SMT_TAC[RH_ACTIVATION_TENT_MASK_PROFILE; VEC_COMPONENT;
    rh_activation_tent_w; RH_ACTIVATION_TENT_F_NEG]);;

let RH_ACTIVATION_TENT_MASK_LOWER = prove
 (`!(t:rh_activation_tent) r.
        rh_activation_tent_mask (rh_activation_tent_lower t r) =
        rh_mask_shift (rh_activation_tent_mask t) (--(max r (&0)))`,
  REWRITE_TAC[rh_activation_tent_mask; rh_activation_tent_lower;
              rh_activation_tent_i; rh_activation_tent_j; rh_activation_tent_head;
              rh_activation_tent_row; rh_activation_tent_side; rh_mask_shift;
              rh_mask_y; rh_mask_i; rh_mask_j; rh_mask_row; rh_mask_head;
              rh_mask_side; RH_ACTIVATION_LINE_PAIR_LOWER]);;

(* ------------------------------------------------------------------------- *)
(* Sensors.                                                                  *)
(* ------------------------------------------------------------------------- *)

let rh_activation_sensors_masks = new_definition
 `rh_activation_sensors_masks (S:(L,R)rh_activation_sensors) (i:idx) =
    rh_activation_tent_mask (rh_activation_sensors_tent S i)`;;

let RH_ACTIVATION_SENSORS_NEG = prove
 (`!(S:(L,R)rh_activation_sensors) i.
        rh_activation_sensors S /\ i IN rh_activation_sensors_i S
        ==> rh_pl_fun (rh_mask_profile (rh_activation_sensors_masks S i))
                      (vec 0) < &0`,
  REWRITE_TAC[rh_activation_sensors; rh_activation_sensors_masks] THEN
  MESON_TAC[RH_ACTIVATION_TENT_MASK_NEG]);;
