(* ========================================================================= *)
(* Transfer of the speed geometry to compactified momentum space.            *)
(* Forward and target bounds are decided in rigid approximation (finitely    *)
(* many linear inequalities), which transfers the local propagation          *)
(* estimates of a transition R = Q + P to the closed addition relation: a    *)
(* scene that fits a clock grid has a speed control                          *)
(* (RH_CLOCK_GEOMETRY_GRID_SPEED_SCENE).                                     *)
(*                                                                           *)
(* Encoding (RH/rh_clock_geometry_motion.ml and the files it loads,          *)
(* RH/rh_clock_tag_speed.ml, RH/rh_clock_geometry_rigid.ml).                 *)
(*  - A frame is a sector triple fr with rh_clock_geometry_frame p fr; a     *)
(*    grid is the data n, cut with rh_clock_geometry_grid p fr n cut; its    *)
(*    bins are rh_fan_bins n, its closed and open bins rh_fan_cover and      *)
(*    rh_fan_inside of the fan data                                          *)
(*    n (rh_clock_geometry_frame_normal fr) rh_axis cut; the time of a bin   *)
(*    and the set of the end bins are rh_clock_geometry_grid_time p cut and  *)
(*    rh_clock_geometry_grid_ends fr n cut. The anchors, the letter momenta  *)
(*    and the interior of the output sector are                              *)
(*    rh_clock_geometry_frame_anchor p fr, _frame_letter p fr and            *)
(*    rh_clock_sector_interior (rh_clock_geometry_frame_iw fr); the rigid    *)
(*    approximation filter of P is rh_momentum_rigid P.                      *)
(*  - That a scene s fits the grid is the predicate                          *)
(*    rh_clock_geometry_grid_fits p fr n cut s, a conjunction of eight       *)
(*    conditions in this order: time (equal on the bins), ends (equal sets), *)
(*    then anchor, letter, cone, safe, endpoint, rest (cone and safe for     *)
(*    bins of rh_fan_bins n; endpoint and rest with x$1 in                   *)
(*    real_interval[&9 / &10,&11 / &10]).                                    *)
(*  - A speed control for s is the existence of forward and target with      *)
(*    rh_clock_tag_speed p (rh_fan_bins n) s forward target.                 *)
(*  - RH_CLOCK_GEOMETRY_GRID_SPEED_SCENE assumes rh_clock_params p and the   *)
(*    frame and grid predicates.                                             *)
(* The lemmas RH_CLOCK_GEOMETRY_TRANSFER_TESTABLE, _EXISTS, _TEST_FORWARD,   *)
(* _TEST_TARGET and _STEP are internal.                                      *)
(*                                                                           *)
(* Priority: prioritize_real (stated in the preamble).                       *)
(* ========================================================================= *)

type_invention_error := false;;
needs "RH/rh_reflection_fan_tree.ml";;
needs "RH/rh_clock_geometry_motion.ml";;
needs "RH/rh_clock_geometry_rigid.ml";;
needs "RH/rh_clock_tag_speed.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* Scenes fitting a grid.                                                    *)
(* ------------------------------------------------------------------------- *)

let rh_clock_geometry_grid_fits = new_definition
 `rh_clock_geometry_grid_fits (p:rh_clock_params)
      (fr:(real#real)#(real#real)#(real#real)) (n:num) (cut:num->real)
      (s:(rh_fan_bin)rh_clock_tag_scene) <=>
    (!i. i IN rh_fan_bins n
         ==> rh_clock_tag_scene_time s i = rh_clock_geometry_grid_time p cut i) /\
    rh_clock_tag_scene_ends s = rh_clock_geometry_grid_ends fr n cut /\
    (!P. P IN rh_clock_tag_scene_anchor s
         ==> eventually (\x. rh_clock_geometry_frame_anchor p fr x)
                        (rh_momentum_rigid P)) /\
    (!P. P IN rh_clock_tag_scene_letter s
         ==> eventually (\x. rh_clock_geometry_frame_letter p fr x)
                        (rh_momentum_rigid P)) /\
    (!i P. i IN rh_fan_bins n /\ P IN rh_clock_tag_scene_cone s i
           ==> eventually
                 (\x. x IN rh_fan_cover n (rh_clock_geometry_frame_normal fr)
                                         rh_axis cut i)
                 (rh_momentum_rigid P)) /\
    (!i P. i IN rh_fan_bins n /\ P IN rh_clock_tag_scene_safe s i
           ==> eventually
                 (\x. x IN rh_fan_inside n (rh_clock_geometry_frame_normal fr)
                                          rh_axis cut i \/
                      rh_clock_params_z p * norm x <= &1)
                 (rh_momentum_rigid P)) /\
    (!P. P IN rh_clock_tag_scene_endpoint s
         ==> eventually
               (\x. x$1 IN real_interval[&9 / &10,&11 / &10] /\
                    rh_clock_sector_interior (rh_clock_geometry_frame_iw fr) x)
               (rh_momentum_rigid P)) /\
    (!P. P IN rh_clock_tag_scene_rest s
         ==> eventually
               (\x. x$1 IN real_interval[&9 / &10,&11 / &10] /\
                    ~rh_clock_sector_interior (rh_clock_geometry_frame_iw fr) x)
               (rh_momentum_rigid P))`;;

(* ------------------------------------------------------------------------- *)
(* Internal lemmas; eventual truths in rigid approximation are realized      *)
(* (RH_CLOCK_GEOMETRY_TRANSFER_EXISTS).                                      *)
(* ------------------------------------------------------------------------- *)

let RH_CLOCK_GEOMETRY_TRANSFER_TESTABLE = prove
 (`!(P:momentum) f r.
        eventually (\x. f x <=> r) (rh_momentum_rigid P)
        ==> eventually (\x. f x ==> eventually f (rh_momentum_rigid P))
                       (rh_momentum_rigid P)`,
  ASM_SMT_TAC[EVENTUALLY_MONO]);;

let RH_CLOCK_GEOMETRY_TRANSFER_EXISTS = prove
 (`!(P:momentum) f. eventually f (rh_momentum_rigid P) ==> ?x. f x`,
  MESON_TAC[EVENTUALLY_HAPPENS; RH_MOMENTUM_RIGID_NE_BOT]);;

let RH_CLOCK_GEOMETRY_TRANSFER_TEST_FORWARD = prove
 (`!p fr n (P:momentum).
        eventually (\x. rh_clock_geometry_frame_forward p fr n x
                        ==> eventually (rh_clock_geometry_frame_forward p fr n)
                                       (rh_momentum_rigid P))
                   (rh_momentum_rigid P)`,
  REPEAT GEN_TAC THEN MATCH_MP_TAC RH_CLOCK_GEOMETRY_TRANSFER_TESTABLE THEN
  EXISTS_TAC `lib_ereal_le
                (lib_ereal (--(rh_clock_geometry_rho p / &100) -
                            &n * rh_clock_geometry_delta p))
                (rh_momentum_coord P
                   (rh_clock_geometry_frame_normal_lag fr (rh_clock_geometry_l_prime p)))` THEN
  REWRITE_TAC[rh_clock_geometry_frame_forward; GSYM RH_CLOCK_GEOMETRY_FRAME_LAG_INNER;
    RH_MOMENTUM_EVENTUALLY_INNER_GE_IFF]);;

let RH_CLOCK_GEOMETRY_TRANSFER_TEST_TARGET = prove
 (`!p fr n (P:momentum).
        eventually (\x. rh_clock_geometry_frame_target p fr n x
                        ==> eventually (rh_clock_geometry_frame_target p fr n)
                                       (rh_momentum_rigid P))
                   (rh_momentum_rigid P)`,
  REPEAT GEN_TAC THEN MATCH_MP_TAC RH_CLOCK_GEOMETRY_TRANSFER_TESTABLE THEN
  EXISTS_TAC
   `lib_ereal_le (lib_ereal (&8 / &10 + &n * rh_clock_geometry_delta p))
                 (rh_momentum_coord P (rh_clock_geometry_frame_normal fr)) /\
    lib_ereal_le (rh_momentum_coord P (basis 1))
                 (lib_ereal (&12 / &10 - &n * rh_clock_geometry_delta p)) /\
    lib_ereal_le (rh_momentum_coord P
                    (rh_clock_geometry_frame_normal_lag fr (rh_clock_geometry_h p)))
                 (lib_ereal (--(&n * rh_clock_geometry_delta p)))` THEN
  MP_TAC(ISPECL [`P:momentum`; `rh_clock_geometry_frame_normal fr`;
                 `&8 / &10 + &n * rh_clock_geometry_delta p`]
    RH_MOMENTUM_EVENTUALLY_INNER_GE_IFF) THEN
  MP_TAC(ISPECL [`P:momentum`; `basis 1:real^2`;
                 `&12 / &10 - &n * rh_clock_geometry_delta p`]
    RH_MOMENTUM_EVENTUALLY_INNER_LE_IFF) THEN
  MP_TAC(ISPECL [`P:momentum`;
                 `rh_clock_geometry_frame_normal_lag fr (rh_clock_geometry_h p)`;
                 `--(&n * rh_clock_geometry_delta p)`]
    RH_MOMENTUM_EVENTUALLY_INNER_LE_IFF) THEN
  REWRITE_TAC[IMP_IMP; GSYM EVENTUALLY_AND] THEN
  MATCH_MP_TAC(REWRITE_RULE[IMP_CONJ] EVENTUALLY_MONO) THEN
  ASM_SIMP_TAC[rh_clock_geometry_frame_target; rh_clock_geometry_frame_ell;
    RH_CLOCK_GEOMETRY_FRAME_LAG_INNER; DOT_BASIS; DIMINDEX_2; ARITH]);;

let RH_CLOCK_GEOMETRY_TRANSFER_STEP = prove
 (`!p fr n (P:momentum) Q R.
        rh_clock_params p /\ rh_clock_geometry_frame p fr /\
        rh_momentum_sums_to Q P R /\
        eventually (rh_clock_geometry_frame_letter p fr) (rh_momentum_rigid Q)
        ==> (eventually (rh_clock_geometry_frame_forward p fr n) (rh_momentum_rigid P)
             ==> eventually (rh_clock_geometry_frame_forward p fr (n + 1))
                            (rh_momentum_rigid R)) /\
            (eventually (rh_clock_geometry_frame_target p fr (n + 1))
                        (rh_momentum_rigid R)
             ==> eventually (rh_clock_geometry_frame_target p fr n)
                            (rh_momentum_rigid P))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN CONJ_TAC THEN DISCH_TAC THENL
   [MP_TAC(ISPECL [`Q:momentum`; `P:momentum`; `R:momentum`;
                   `rh_clock_geometry_frame_letter p fr`;
                   `rh_clock_geometry_frame_forward p fr n`;
                   `\z. rh_clock_geometry_frame_forward p fr (n + 1) z
                        ==> eventually (rh_clock_geometry_frame_forward p fr (n + 1))
                                       (rh_momentum_rigid R)`]
      RH_MOMENTUM_SUMS_TO_REALIZE) THEN
    ASM_SMT_TAC[RH_CLOCK_GEOMETRY_TRANSFER_TEST_FORWARD; RH_CLOCK_GEOMETRY_FRAME_STEP];
    MP_TAC(ISPECL [`Q:momentum`; `P:momentum`; `R:momentum`;
                   `rh_clock_geometry_frame_letter p fr`;
                   `\y. rh_clock_geometry_frame_target p fr n y
                        ==> eventually (rh_clock_geometry_frame_target p fr n)
                                       (rh_momentum_rigid P)`;
                   `rh_clock_geometry_frame_target p fr (n + 1)`]
      RH_MOMENTUM_SUMS_TO_REALIZE) THEN
    ASM_SMT_TAC[RH_CLOCK_GEOMETRY_TRANSFER_TEST_TARGET; RH_CLOCK_GEOMETRY_FRAME_STEP]]);;

(* ------------------------------------------------------------------------- *)
(* Speed control for a fitting scene.                                        *)
(* ------------------------------------------------------------------------- *)

let RH_CLOCK_GEOMETRY_GRID_SPEED_SCENE = prove
 (`!p fr n cut s.
        rh_clock_params p /\ rh_clock_geometry_frame p fr /\
        rh_clock_geometry_grid p fr n cut /\
        rh_clock_geometry_grid_fits p fr n cut s
        ==> ?forward target.
              rh_clock_tag_speed p (rh_fan_bins n) s forward target`,
  (REPEAT GEN_TAC THEN STRIP_TAC) THEN
  (FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [rh_clock_geometry_grid_fits])) THEN
  (FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP RH_CLOCK_GEOMETRY_RATES)) THEN
  (MP_TAC(SPEC_ALL RH_CLOCK_GEOMETRY_GRID_FAN) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC) THEN
  (EXISTS_TAC `\m:num. {P:momentum | eventually (rh_clock_geometry_frame_forward p fr m)
                                               (rh_momentum_rigid P)}` THEN
  EXISTS_TAC `\m:num. {P:momentum | eventually (rh_clock_geometry_frame_target p fr m)
                                               (rh_momentum_rigid P)}` THEN
  REWRITE_TAC[rh_clock_tag_speed; rh_clock_tag_scene_valid; SUBSET; IN_ELIM_THM]) THEN
  (RULE_ASSUM_TAC(REWRITE_RULE[ETA_AX])) THEN
  (SUBGOAL_THEN
   `!i P. i IN rh_fan_bins n /\ P IN rh_clock_tag_scene_endpoint s /\
          P IN rh_clock_tag_scene_cone s i
          ==> i IN rh_clock_geometry_grid_ends fr n cut`
  (LABEL_TAC "eb") THENL
   [ASM_SMT_TAC[RH_CLOCK_GEOMETRY_TRANSFER_EXISTS; EVENTUALLY_AND;
     RH_CLOCK_GEOMETRY_GRID_END_OF_COVER];
    ALL_TAC]) THEN
  REPEAT CONJ_TAC THENL
  [(ASM_REWRITE_TAC[] THEN MATCH_MP_TAC FINITE_SUBSET THEN
  EXISTS_TAC `rh_fan_bins n` THEN
  REWRITE_TAC[RH_FAN_BIN_CARD; SUBSET; RH_CLOCK_GEOMETRY_GRID_MEM_ENDS] THEN
  MESON_TAC[]);
   (ASM_REWRITE_TAC[RH_CLOCK_GEOMETRY_GRID_MEM_ENDS] THEN MESON_TAC[]);
   (REPEAT STRIP_TAC THEN MATCH_MP_TAC EVENTUALLY_MONO THEN
  EXISTS_TAC `rh_clock_geometry_frame_forward p fr a` THEN ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[rh_clock_geometry_frame_forward] THEN X_GEN_TAC `y:real^2` THEN
  SUBGOAL_THEN `&a * rh_clock_geometry_delta p <= &b * rh_clock_geometry_delta p`
  MP_TAC THENL
   [ASM_SMT_TAC[REAL_LE_RMUL];
    REAL_ARITH_TAC]);
   (REPEAT STRIP_TAC THEN MATCH_MP_TAC EVENTUALLY_MONO THEN
  EXISTS_TAC `rh_clock_geometry_frame_target p fr b` THEN ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[rh_clock_geometry_frame_target] THEN X_GEN_TAC `y:real^2` THEN
  SUBGOAL_THEN `&a * rh_clock_geometry_delta p <= &b * rh_clock_geometry_delta p`
  MP_TAC THENL
   [ASM_SMT_TAC[REAL_LE_RMUL];
    REAL_ARITH_TAC]);
   (X_GEN_TAC `P:momentum` THEN DISCH_TAC THEN MATCH_MP_TAC EVENTUALLY_MONO THEN
  EXISTS_TAC `rh_clock_geometry_frame_anchor p fr` THEN ASM_SIMP_TAC[] THEN
  REPEAT STRIP_TAC THEN MATCH_MP_TAC RH_CLOCK_GEOMETRY_FRAME_ANCHOR_FORWARD THEN
  ASM_REWRITE_TAC[]);
   (X_GEN_TAC `P:momentum` THEN DISCH_TAC THEN MATCH_MP_TAC EVENTUALLY_MONO THEN
  EXISTS_TAC `\x:real^2. x$1 IN real_interval[&9 / &10,&11 / &10] /\
                        rh_clock_sector_interior (rh_clock_geometry_frame_iw fr) x` THEN
  ASM_SIMP_TAC[] THEN REPEAT STRIP_TAC THEN
  MATCH_MP_TAC RH_CLOCK_GEOMETRY_FRAME_ENDPOINT_TARGET THEN ASM_REWRITE_TAC[]);
   (MAP_EVERY X_GEN_TAC [`m:num`; `P:momentum`; `Q:momentum`; `R:momentum`] THEN
  STRIP_TAC THEN MATCH_MP_TAC RH_CLOCK_GEOMETRY_TRANSFER_STEP THEN
  EXISTS_TAC `Q:momentum` THEN ASM_SIMP_TAC[]);
   (MAP_EVERY X_GEN_TAC [`m:num`; `i:rh_fan_bin`; `j:rh_fan_bin`; `P:momentum`;
                      `Q:momentum`; `R:momentum`] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`Q:momentum`; `P:momentum`; `R:momentum`;
     `\y:real^2. rh_clock_geometry_frame_letter p fr y /\
                 (y$1 <= rh_clock_params_a p / &4 <=>
                  lib_ereal_le (rh_momentum_s Q) (lib_ereal (rh_clock_params_a p / &4))) /\
                 (&4 * rh_clock_params_b p <= y$1 <=>
                  lib_ereal_le (lib_ereal (&4 * rh_clock_params_b p)) (rh_momentum_s Q))`;
     `\x:real^2. rh_clock_geometry_frame_forward p fr m x /\
                 x IN rh_fan_cover n (rh_clock_geometry_frame_normal fr) rh_axis cut j`;
     `\z:real^2. rh_clock_geometry_frame_target p fr (m + 1) z /\
                 z IN rh_fan_cover n (rh_clock_geometry_frame_normal fr) rh_axis cut i`]
    RH_MOMENTUM_SUMS_TO_REALIZE) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THEN ONCE_REWRITE_TAC[EVENTUALLY_AND] THEN
    ASM_SIMP_TAC[ETA_AX] THEN
    ONCE_REWRITE_TAC[EVENTUALLY_AND] THEN REWRITE_TAC[rh_momentum_s] THEN
    CONJ_TAC THENL
     [MP_TAC(ISPECL [`Q:momentum`; `basis 1:real^2`; `rh_clock_params_a p / &4`]
        RH_MOMENTUM_EVENTUALLY_INNER_LE_IFF);
      MP_TAC(ISPECL [`Q:momentum`; `basis 1:real^2`; `&4 * rh_clock_params_b p`]
        RH_MOMENTUM_EVENTUALLY_INNER_GE_IFF)] THEN
    SIMP_TAC[DOT_BASIS; DIMINDEX_2; ARITH];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `y:real^2` (X_CHOOSE_THEN `x:real^2`
    (STRIP_ASSUME_TAC o BETA_RULE))) THEN
  MP_TAC(ISPECL [`p:rh_clock_params`; `fr:(real#real)#(real#real)#(real#real)`;
                 `n:num`; `cut:num->real`; `x:real^2`; `y:real^2`; `m:num`;
                 `i:rh_fan_bin`; `j:rh_fan_bin`] RH_CLOCK_GEOMETRY_GRID_SPEED) THEN
  ASM_SIMP_TAC[]);
   (REPEAT GEN_TAC THEN
  STRIP_TAC THEN
  MP_TAC(ISPECL [`P:momentum`;
     `\x:real^2. rh_clock_geometry_frame_anchor p fr x /\
                 rh_clock_geometry_frame_target p fr 0 x /\
                 x IN rh_fan_cover n (rh_clock_geometry_frame_normal fr) rh_axis cut j`]
    RH_CLOCK_GEOMETRY_TRANSFER_EXISTS) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[EVENTUALLY_AND; ETA_AX];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `x:real^2` (STRIP_ASSUME_TAC o BETA_RULE)) THEN
  USE_THEN "eb" (MP_TAC o SPECL [`i:rh_fan_bin`; `R:momentum`]) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
  MP_TAC(ISPECL [`p:rh_clock_params`; `fr:(real#real)#(real#real)#(real#real)`;
                 `n:num`; `cut:num->real`; `x:real^2`; `j:rh_fan_bin`]
    RH_CLOCK_GEOMETRY_GRID_ANCHOR_TIME) THEN
  MP_TAC(SPEC_ALL RH_CLOCK_GEOMETRY_GRID_END_TIME_GE) THEN
  MP_TAC(SPEC_ALL RH_CLOCK_GEOMETRY_TWO_K_MUL_A) THEN
  ASM_SIMP_TAC[] THEN REWRITE_TAC[REAL_MUL_ASSOC] THEN ASM_REAL_ARITH_TAC);
   (REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`P:momentum`;
     `\x:real^2. rh_clock_geometry_frame_target p fr 0 x /\
                 (x IN rh_fan_inside n (rh_clock_geometry_frame_normal fr) rh_axis cut i \/
                  rh_clock_params_z p * norm x <= &1) /\
                 x IN rh_fan_cover n (rh_clock_geometry_frame_normal fr) rh_axis cut j`]
    RH_CLOCK_GEOMETRY_TRANSFER_EXISTS) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[EVENTUALLY_AND; ETA_AX];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `x:real^2` (STRIP_ASSUME_TAC o BETA_RULE)) THENL
   [ASM_SMT_TAC[RH_FAN_UNIQUE];
    ASM_SMT_TAC[RH_CLOCK_GEOMETRY_FRAME_TINY_LETTER; RH_CLOCK_GEOMETRY_FRAME_TINY;
      rh_clock_geometry_frame_target]]);
   (ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN USE_THEN "eb" MATCH_MP_TAC THEN
  EXISTS_TAC `P:momentum` THEN ASM_REWRITE_TAC[]);
   (ASM_REWRITE_TAC[] THEN REPEAT GEN_TAC THEN
  STRIP_TAC THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`P:momentum`;
     `\x:real^2. (x$1 IN real_interval[&9 / &10,&11 / &10] /\
                  ~rh_clock_sector_interior (rh_clock_geometry_frame_iw fr) x) /\
                 (x IN rh_fan_inside n (rh_clock_geometry_frame_normal fr) rh_axis cut i \/
                  rh_clock_params_z p * norm x <= &1)`]
    RH_CLOCK_GEOMETRY_TRANSFER_EXISTS) THEN
  ANTS_TAC THENL
   [ASM_SMT_TAC[EVENTUALLY_AND; RH_CLOCK_GEOMETRY_GRID_MEM_ENDS];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `x:real^2` (STRIP_ASSUME_TAC o BETA_RULE)) THENL
   [ASM_SMT_TAC[RH_CLOCK_GEOMETRY_GRID_END_INSIDE];
    ASM_SMT_TAC[RH_CLOCK_GEOMETRY_FRAME_TINY_LETTER; RH_CLOCK_GEOMETRY_FRAME_TINY;
      IN_REAL_INTERVAL]])]);;
