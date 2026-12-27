(* ========================================================================= *)
(* Fan walls. For sufficiently positive horizontal coordinate, small support *)
(* at a wall forces membership in the open sector of the bin, hence walls of *)
(* all other bins have large support; the pin estimate for two wall profiles *)
(* of a retained triple.                                                     *)
(*                                                                           *)
(*   RH_RESONANCE_PARAMS_WALL_LARGE                                          *)
(*   RH_RESONANCE_PARAMS_BIN_EQ_OF_SECTOR_COVER, _EQ_OF_SECTOR,              *)
(*   _WALL_SECTOR, _WALL_UNIQUE, _WALL_NEAR, _RETAIN_PIN                     *)
(*                                                                           *)
(* Encoding: the parameters are p:num#real with rh_resonance_params q p (a   *)
(* hypothesis); bins are elements of rh_resonance_params_bin p (a hypothesis *)
(* for each bin); the open sector of a bin i, its slope interval, that U is  *)
(* a wall for i and the retention of a triple are                            *)
(* rh_resonance_params_bin_sector p i, rh_resonance_params_bin_i p i,        *)
(* rh_resonance_params_bin_wall p i U,                                       *)
(* rh_resonance_params_bin_retain p x y w d; the cover of the bin j is       *)
(* rh_fan_cover of the pulse fan (RH/rh_resonance_geometry_bins.ml,          *)
(* RH/rh_reflection_fan_basic.ml). Cells U, V are sets; the support of U at  *)
(* P is rh_pl_fun (rh_cell_support U) P; the horizontal coordinate and the   *)
(* slope of P are P$1 and rh_resonance_slope P.                              *)
(* Arithmetic priority: real.                                                *)
(* ========================================================================= *)
(* Pruned for this repository: 7 of the 9 theorems of this file are kept.    *)

type_invention_error := false;;
needs "RH/rh_resonance_geometry_defs.ml";;
needs "RH/rh_resonance_geometry_fraction.ml";;
needs "RH/rh_resonance_geometry_tactic.ml";;
needs "RH/rh_reflection_fan_tree.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

let RH_RESONANCE_PARAMS_WALL_LARGE = prove
 (`!q (p:num#real) (P:real^2).
        rh_resonance_params q p /\ rh_resonance_params_eta p <= P$1
        ==> rh_resonance_params_b p pow 4 < rh_resonance_params_w p * norm P`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RH_RESONANCE_PARAMS_B_POS) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RH_RESONANCE_PARAMS_W_POS) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP RH_RESONANCE_GEOMETRY_TACTIC_BOUNDS) THEN
  SUBGOAL_THEN `rh_resonance_params_eta p <= norm(P:real^2)` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`P:real^2`; `1`] COMPONENT_LE_NORM) THEN ASM_REAL_ARITH_TAC;
  ALL_TAC] THEN
  SUBGOAL_THEN
   `rh_resonance_params_w p * rh_resonance_params_eta p =
  rh_resonance_params_b p pow 4998`
  ASSUME_TAC THENL
   [REWRITE_TAC[rh_resonance_params_w; rh_resonance_params_eta] THEN
  UNDISCH_TAC `&0 < rh_resonance_params_b p` THEN CONV_TAC REAL_FIELD;
  ALL_TAC] THEN
  SUBGOAL_THEN
   `rh_resonance_params_b p pow 4 < rh_resonance_params_b p pow 4998`
  ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_POW_MONO_LT THEN CONV_TAC NUM_REDUCE_CONV THEN
  ASM_REAL_ARITH_TAC;
  ALL_TAC] THEN
  MP_TAC(SPECL [`rh_resonance_params_w p`; `rh_resonance_params_eta p`;
              `norm(P:real^2)`] REAL_LE_LMUL) THEN
  ASM_SIMP_TAC[REAL_LT_IMP_LE] THEN ASM_REAL_ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* Bins and walls.                                                           *)
(* ------------------------------------------------------------------------- *)

let RH_RESONANCE_PARAMS_BIN_EQ_OF_SECTOR_COVER = prove
 (`!(p:num#real) i j (P:real^2).
        i IN rh_resonance_params_bin p /\ j IN rh_resonance_params_bin p /\
        P IN rh_resonance_params_bin_sector p i /\
        P IN rh_fan_cover (rh_resonance_params_count p)
               rh_resonance_params_fan_x rh_resonance_params_fan_y
               (rh_resonance_params_fan_cut p) j
        ==> i = j`,
  ASM_SMT_TAC[RH_FAN_UNIQUE; rh_resonance_params_bin;
    rh_resonance_params_bin_sector; RH_RESONANCE_PARAMS_FAN]);;

let RH_RESONANCE_PARAMS_BIN_EQ_OF_SECTOR = prove
 (`!(p:num#real) i j (P:real^2).
        i IN rh_resonance_params_bin p /\ j IN rh_resonance_params_bin p /\
        P IN rh_resonance_params_bin_sector p i /\
        P IN rh_resonance_params_bin_sector p j
        ==> i = j`,
  ASM_SMT_TAC[RH_RESONANCE_PARAMS_BIN_EQ_OF_SECTOR_COVER;
    RH_FAN_INSIDE_SUBSET_COVER; rh_resonance_params_bin_sector]);;

let RH_RESONANCE_PARAMS_BIN_WALL_SECTOR = prove
 (`!q (p:num#real) i (U:real^2->bool) (P:real^2).
        rh_resonance_params q p /\ rh_resonance_params_bin_wall p i U /\
        rh_resonance_params_eta p <= P$1 /\
        rh_pl_fun (rh_cell_support U) P <= rh_resonance_params_b p pow 4
        ==> P IN rh_resonance_params_bin_sector p i`,
  ASM_SMT_TAC[RH_RESONANCE_PARAMS_WALL_LARGE; rh_resonance_params_bin_wall]);;

let RH_RESONANCE_PARAMS_BIN_WALL_UNIQUE = prove
 (`!q (p:num#real) i j (U:real^2->bool) V (P:real^2).
        rh_resonance_params q p /\
        i IN rh_resonance_params_bin p /\ j IN rh_resonance_params_bin p /\
        rh_resonance_params_bin_wall p i U /\
        rh_resonance_params_bin_wall p j V /\
        rh_resonance_params_eta p <= P$1 /\
        rh_pl_fun (rh_cell_support U) P <= rh_resonance_params_b p pow 4 /\
        rh_pl_fun (rh_cell_support V) P <= rh_resonance_params_b p pow 4
        ==> i = j`,
  ASM_SMT_TAC[RH_RESONANCE_PARAMS_BIN_EQ_OF_SECTOR;
    RH_RESONANCE_PARAMS_BIN_WALL_SECTOR]);;

let RH_RESONANCE_PARAMS_BIN_WALL_NEAR = prove
 (`!(p:num#real) i (U:real^2->bool) (P:real^2).
        rh_resonance_params_bin_wall p i U /\
        rh_pl_fun (rh_cell_support U) P <= rh_resonance_params_b p pow 4
        ==> P IN rh_resonance_params_bin_sector p i \/
            rh_resonance_params_w p * norm P <= rh_resonance_params_b p pow 4`,
  ASM_SMT_TAC[rh_resonance_params_bin_wall]);;

let RH_RESONANCE_PARAMS_BIN_RETAIN_PIN = prove
 (`!q (p:num#real) x y w d (U:real^2->bool) V (X:real^2) (Y:real^2)
    (P:real^2).
        rh_resonance_params q p /\
        x IN rh_resonance_params_bin p /\ y IN rh_resonance_params_bin p /\
        w IN rh_resonance_params_bin p /\
        rh_resonance_params_bin_retain p x y w (d + 1) /\ 0 < d /\
        rh_resonance_params_bin_wall p x U /\
        rh_resonance_params_bin_wall p y V /\
        rh_pl_fun (rh_cell_support U) X <= rh_resonance_params_b p pow 4 /\
        rh_pl_fun (rh_cell_support V) Y <= rh_resonance_params_b p pow 4 /\
        X + Y = P /\ &0 < P$1 /\ P$1 <= rh_resonance_params_b p pow 2 /\
        rh_resonance_slope P IN rh_resonance_params_bin_i p w
        ==> abs(X$1 - P$1 / &(d + 1)) <= inv(rh_resonance_params_b p pow 8) /\
            abs(Y$1 / &d - P$1 / &(d + 1)) <=
            inv(rh_resonance_params_b p pow 8)`,
  ASM_SMT_TAC[RH_RESONANCE_PARAMS_BIN_RETAIN_PIN_OF_NEAR;
    RH_RESONANCE_PARAMS_BIN_WALL_NEAR]);;
