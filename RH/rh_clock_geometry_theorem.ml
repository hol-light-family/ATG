(* ========================================================================= *)
(* The clock geometry theorem (RH_CLOCK_PITCH_EXISTS_GEOMETRY). For any      *)
(* clock pitch (the input geometry of one job) there are a timed fan with    *)
(* end bins, few bins and small time span, a peel profile, and, for every    *)
(* choice of walls tall off the open bins, speed control for tag propagation *)
(* in the scene.                                                             *)
(*                                                                           *)
(* Encoding (RH/rh_clock_geometry_scene.ml,                                  *)
(* RH/rh_clock_geometry_transfer.ml, RH/rh_clock_geometry_peel.ml,           *)
(* RH/rh_clock_peel_geometry.ml).                                            *)
(*  - A pitch is j:rh_clock_pitch with rh_clock_pitch p j; the theorem       *)
(*    assumes it and rh_clock_params p.                                      *)
(*  - The timed fan with end bins is the fan data n x y cut with             *)
(*    rh_fan n x y cut, a function time:rh_fan_bin->real and a set ends with *)
(*    FINITE ends and ends SUBSET rh_fan_bins n; the number of bins is       *)
(*    CARD (rh_fan_bins n); the time span is for bins of rh_fan_bins n.      *)
(*  - The peel profile is h with rh_clock_peel_geom p                        *)
(*    (rh_pl_fun (rh_cell_support (rh_clock_pitch_ux j))) (rh_fan_bins n)    *)
(*    (rh_fan_inside n x y cut) time ends h.                                 *)
(*  - The walls are functions walls:rh_fan_bin->real^2->bool with            *)
(*    rh_cell (walls i) for bins i; the wall condition is for bins i. Speed  *)
(*    control is the existence of forward and target with                    *)
(*    rh_clock_tag_speed p (rh_fan_bins n) s forward target, for the scene   *)
(*    s = rh_clock_pitch_scene j n x y cut time ends walls.                  *)
(* RH_CLOCK_PITCH_OR_TINY is an internal lemma.                              *)
(*                                                                           *)
(* Priority: prioritize_real (stated in the preamble).                       *)
(* ========================================================================= *)

type_invention_error := false;;
needs "RH/rh_clock_geometry_scene.ml";;
needs "RH/rh_clock_peel_geometry.ml";;
needs "RH/rh_clock_geometry_peel.ml";;
needs "RH/rh_clock_geometry_transfer.ml";;
needs "RH/rh_resonance_seed_endpoint_stable.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* Internal lemmas (RH_CLOCK_PITCH_OR_TINY and two small helpers).           *)
(* ------------------------------------------------------------------------- *)

let RH_CLOCK_PITCH_OR_TINY = prove
 (`!D U region (P:momentum).
        (!x. ~region x ==> D * norm x <= rh_pl_fun (rh_cell_support U) x) /\
        eventually (\x. rh_pl_fun (rh_cell_support U) x <= &3 / &4)
                   (rh_momentum_rigid P)
        ==> eventually (\x. region x \/ D * norm x <= &1) (rh_momentum_rigid P)`,
  ASM_SMT_TAC[EVENTUALLY_MONO]);;

let RH_CLOCK_PITCH_IN_LAMBDA = prove
 (`!(f:A->bool) x. x IN (\y. f y) <=> f x`,
  REWRITE_TAC[IN]);;

let RH_CLOCK_PITCH_EVENTUALLY_FORALL = prove
 (`!(net:A net) (p:B->A->bool) s.
        FINITE s /\ (!a. a IN s ==> eventually (p a) net)
        ==> eventually (\x. !a. a IN s ==> p a x) net`,
  REPEAT STRIP_TAC THEN ASM_CASES_TAC `s:B->bool = {}` THENL
   [ASM_REWRITE_TAC[NOT_IN_EMPTY; EVENTUALLY_TRUE];
    ASM_SIMP_TAC[EVENTUALLY_FORALL]]);;

let RH_CLOCK_PITCH_EXISTS_GEOMETRY = prove
 (`!p j.
        rh_clock_params p /\ rh_clock_pitch p j
        ==> ?n x y cut (time:rh_fan_bin->real) ends.
              rh_fan n x y cut /\
              FINITE ends /\ ends SUBSET rh_fan_bins n /\
              &(CARD (rh_fan_bins n)) <= exp(&(rh_clock_params_big_b p) pow 4) /\
              (!i i'. i IN rh_fan_bins n /\ i' IN rh_fan_bins n
                      ==> time i - time i' <= &4 / &(rh_clock_params_q p)) /\
              (?h. rh_clock_peel_geom p
                     (rh_pl_fun (rh_cell_support (rh_clock_pitch_ux j)))
                     (rh_fan_bins n) (rh_fan_inside n x y cut) time ends h) /\
              (!walls.
                  (!i. i IN rh_fan_bins n ==> rh_cell (walls i)) /\
                  (!i P. i IN rh_fan_bins n /\
                         ~(P IN rh_fan_inside n x y cut i)
                         ==> rh_clock_params_z p * norm P <=
                             rh_pl_fun (rh_cell_support (walls i)) P)
                  ==> ?forward target.
                        rh_clock_tag_speed p (rh_fan_bins n)
                          (rh_clock_pitch_scene j n x y cut time ends walls)
                          forward target)`,
  (REPEAT GEN_TAC THEN STRIP_TAC) THEN
  (ABBREV_TAC `fr = (rh_clock_pitch_ix j,rh_clock_pitch_iy j,rh_clock_pitch_iw j)`) THEN
  (SUBGOAL_THEN
   `rh_clock_geometry_frame p fr /\
    rh_clock_geometry_frame_ix fr = rh_clock_pitch_ix j /\
    rh_clock_geometry_frame_iy fr = rh_clock_pitch_iy j /\
    rh_clock_geometry_frame_iw fr = rh_clock_pitch_iw j`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[rh_clock_geometry_frame; rh_clock_geometry_frame_ix;
     rh_clock_geometry_frame_iy; rh_clock_geometry_frame_iw; RH_CLOCK_PITCH_TRIPLE];
    ALL_TAC]) THEN
  (MP_TAC(SPEC_ALL RH_CLOCK_GEOMETRY_FRAME_EXISTS_GRID) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `n:num` (X_CHOOSE_TAC `cut:num->real`))) THEN
  (FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [rh_clock_pitch])) THEN
  (MAP_EVERY EXISTS_TAC [`n:num`; `rh_clock_geometry_frame_normal fr`; `rh_axis`;
                       `cut:num->real`; `rh_clock_geometry_grid_time p cut`;
                       `rh_clock_geometry_grid_ends fr n cut`]) THEN
  REPEAT CONJ_TAC THENL
  [(ASM_SIMP_TAC[RH_CLOCK_GEOMETRY_GRID_FAN]);
   (MATCH_MP_TAC FINITE_SUBSET THEN EXISTS_TAC `rh_fan_bins n` THEN
  REWRITE_TAC[RH_FAN_BIN_CARD; SUBSET; RH_CLOCK_GEOMETRY_GRID_MEM_ENDS] THEN
  MESON_TAC[]);
   (REWRITE_TAC[SUBSET; RH_CLOCK_GEOMETRY_GRID_MEM_ENDS] THEN MESON_TAC[]);
   (MP_TAC(SPEC_ALL RH_CLOCK_GEOMETRY_GRID_CARD_LE) THEN
  ASM_SIMP_TAC[]);
   (REPEAT STRIP_TAC THEN ASM_SIMP_TAC[RH_CLOCK_GEOMETRY_GRID_SPAN]);
   (EXISTS_TAC `rh_clock_geometry_frame_h fr` THEN
  MATCH_MP_TAC RH_CLOCK_GEOMETRY_GRID_PEEL THEN
  ASM_SIMP_TAC[RH_CELL_SUPPORT_NONNEG_APPLY]);
   (X_GEN_TAC `walls:rh_fan_bin->real^2->bool` THEN STRIP_TAC THEN
  MATCH_MP_TAC RH_CLOCK_GEOMETRY_GRID_SPEED_SCENE THEN
  MAP_EVERY EXISTS_TAC [`fr:(real#real)#(real#real)#(real#real)`; `cut:num->real`] THEN
  ASM_REWRITE_TAC[rh_clock_geometry_grid_fits; rh_clock_pitch_scene;
    rh_clock_tag_scene_time; rh_clock_tag_scene_ends; rh_clock_tag_scene_cone;
    rh_clock_tag_scene_safe; rh_clock_tag_scene_anchor; rh_clock_tag_scene_letter;
    rh_clock_tag_scene_endpoint; rh_clock_tag_scene_rest; RH_CLOCK_PITCH_IN_LAMBDA;
    rh_clock_geometry_frame_anchor; rh_clock_geometry_frame_letter] THEN
  REPEAT CONJ_TAC) THENL
    [(REPEAT STRIP_TAC THEN MATCH_MP_TAC RH_CLOCK_PITCH_OR_TINY THEN
  EXISTS_TAC `rh_clock_pitch_uy j` THEN ASM_SIMP_TAC[]);
     (REPEAT STRIP_TAC THEN MATCH_MP_TAC RH_CLOCK_PITCH_OR_TINY THEN
  EXISTS_TAC `rh_clock_pitch_ux j` THEN ASM_SIMP_TAC[]);
     (REPEAT STRIP_TAC THEN REWRITE_TAC[RH_FAN_MEM_COVER_IFF] THEN
  MATCH_MP_TAC RH_CLOCK_PITCH_EVENTUALLY_FORALL THEN
  REWRITE_TAC[RH_FAN_CARD_SIDES] THEN
  X_GEN_TAC `v:real^2` THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`P:momentum`; `v:real^2`; `&0`] RH_MOMENTUM_EVENTUALLY_INNER_GE_IFF) THEN
  MATCH_MP_TAC(REWRITE_RULE[IMP_CONJ] EVENTUALLY_MONO) THEN ASM_SIMP_TAC[]);
     (REPEAT STRIP_TAC THEN MATCH_MP_TAC RH_CLOCK_PITCH_OR_TINY THEN
  EXISTS_TAC `(walls:rh_fan_bin->real^2->bool) i` THEN ASM_SIMP_TAC[]);
     (REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`rh_clock_sector_endpoint (rh_clock_pitch_iw j)`; `P:momentum`]
    RH_MOMENTUM_STABLE_EVENTUALLY) THEN
  ASM_REWRITE_TAC[RH_CLOCK_SECTOR_STABLE_ENDPOINT] THEN
  MATCH_MP_TAC(REWRITE_RULE[IMP_CONJ] EVENTUALLY_MONO) THEN
  REWRITE_TAC[RH_CLOCK_SECTOR_ENDPOINT_OF; IN_REAL_INTERVAL]);
     (REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`\P:momentum. rh_momentum_clock_horiz P /\
                               ~rh_clock_sector_endpoint (rh_clock_pitch_iw j) P`;
                 `P:momentum`] RH_MOMENTUM_STABLE_EVENTUALLY) THEN
  ANTS_TAC THENL
   [ASM_SMT_TAC[RH_MOMENTUM_STABLE_AND; RH_MOMENTUM_STABLE_CLOCK_HORIZ;
     RH_MOMENTUM_STABLE_NOT; RH_CLOCK_SECTOR_STABLE_ENDPOINT];
    ASM_SMT_TAC[EVENTUALLY_MONO; RH_CLOCK_SECTOR_ENDPOINT_OF;
      RH_MOMENTUM_CLOCK_HORIZ_OF; IN_REAL_INTERVAL]])]]);;
