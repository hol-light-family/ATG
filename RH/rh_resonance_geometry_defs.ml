(* ========================================================================= *)
(* The holding geometry of a pulse (the circuit of the unary section of the  *)
(* ERH paper): the site sets K0 (mirror comparison), Kin (input labels),     *)
(* the common sites and the controller sites S, their hulls (cells Kin,      *)
(* Kcom, Kup, Kdown, S), the tips of a gap split, the elementary             *)
(* inclusions, and walls for the bins of the pulse fan.                      *)
(*                                                                           *)
(*   rh_resonance_params_k0sites p, _lower_site p, _kinsites p, _kin p,      *)
(*   _common p, _kcom p, _up_tip p, _down_tip p, _kup p, _kdown p,           *)
(*   _extent p, _ssites p, _s p    the sites, tips, extent and cells         *)
(*   rh_resonance_params_bin_wall p i U   U is a wall for the bin i          *)
(*   rh_resonance_walls p poly            poly i is a cell and a wall for    *)
(*                                        every bin i of p                   *)
(*                                                                           *)
(* Encoding. The parameters are p:num#real with rh_resonance_params q p      *)
(* (RH/rh_resonance_params.ml); the quantities W, T, B of p are              *)
(* rh_resonance_params_w p, _t p, _b p. The definitions of this file do not  *)
(* use q nor the validity of p, so they are functions of p alone and the     *)
(* inclusions hold for all p. Points of the plane are real^2, written        *)
(* vector[a; b]; the axis is rh_axis; the site sets are finite sets of       *)
(* points; cells are carriers with rh_cell (hull, sup and segment are        *)
(* rh_cell_hull, rh_cell_sup, rh_cell_seg; the order of cells is SUBSET).    *)
(* That the site sets are finite and that the five cells satisfy rh_cell     *)
(* is RH_RESONANCE_PARAMS_SITES_FINITE and RH_RESONANCE_PARAMS_CELLS.        *)
(* - Bins are rh_fan_bin with the bin set rh_resonance_params_bin p and the  *)
(*   open sector rh_resonance_params_bin_sector p i                          *)
(*   (RH/rh_resonance_geometry_bins.ml). The walls are a function            *)
(*   poly:rh_fan_bin->real^2->bool with the predicate rh_resonance_walls p   *)
(*   poly: for every bin i of p, poly i is a cell with the wall property.    *)
(* Arithmetic priority: real.                                                *)
(* ========================================================================= *)
(* Pruned for this repository: 25 of the 26 theorems of this file are kept.  *)

type_invention_error := false;;
needs "RH/rh_resonance_geometry_bins.ml";;
needs "RH/rh_price_geometry_cell.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* Sites and cells.                                                          *)
(* ------------------------------------------------------------------------- *)

let rh_resonance_params_k0sites = new_definition
 `rh_resonance_params_k0sites (p:num#real) =
    {vec 0:real^2,
     vector[--(rh_resonance_params_w p); &0],
     vector[rh_resonance_params_w p; rh_resonance_params_w p]}`;;

let rh_resonance_params_lower_site = new_definition
 `rh_resonance_params_lower_site (p:num#real) =
    vector[--(rh_resonance_params_w p) * rh_resonance_params_t p;
           --(rh_resonance_params_w p)]:real^2`;;

let rh_resonance_params_kinsites = new_definition
 `rh_resonance_params_kinsites (p:num#real) =
    rh_resonance_params_lower_site p INSERT rh_resonance_params_k0sites p`;;

let rh_resonance_params_kin = new_definition
 `rh_resonance_params_kin (p:num#real) =
    rh_cell_hull (rh_resonance_params_kinsites p)`;;

let rh_resonance_params_common = new_definition
 `rh_resonance_params_common (p:num#real) =
    {vec 0:real^2,
     vector[--(rh_resonance_params_w p); &0],
     rh_resonance_params_lower_site p}`;;

let rh_resonance_params_kcom = new_definition
 `rh_resonance_params_kcom (p:num#real) =
    rh_cell_hull (rh_resonance_params_common p)`;;

let rh_resonance_params_up_tip = new_definition
 `rh_resonance_params_up_tip (p:num#real) =
    vector[&3 * rh_resonance_params_b p pow 10;
           --(rh_resonance_params_b p pow 210)]:real^2`;;

let rh_resonance_params_down_tip = new_definition
 `rh_resonance_params_down_tip (p:num#real) =
    vector[&3 * rh_resonance_params_b p pow 10;
           rh_resonance_params_b p pow 210]:real^2`;;

let rh_resonance_params_kup = new_definition
 `rh_resonance_params_kup (p:num#real) =
    rh_cell_sup (rh_resonance_params_kcom p)
                (rh_cell_seg (rh_resonance_params_up_tip p))`;;

let rh_resonance_params_kdown = new_definition
 `rh_resonance_params_kdown (p:num#real) =
    rh_cell_sup (rh_resonance_params_kcom p)
                (rh_cell_seg (rh_resonance_params_down_tip p))`;;

let rh_resonance_params_extent = new_definition
 `rh_resonance_params_extent (p:num#real) = rh_resonance_params_b p pow 6000`;;

let rh_resonance_params_ssites = new_definition
 `rh_resonance_params_ssites (p:num#real) =
    rh_resonance_params_common p UNION
    {rh_resonance_params_up_tip p,
     &1000 % rh_axis,
     --(&1000) % rh_axis,
     vector[--(rh_resonance_params_extent p); &0],
     vector[rh_resonance_params_extent p; &0],
     vector[--(rh_resonance_params_extent p); --(rh_resonance_params_extent p)],
     vector[rh_resonance_params_extent p; --(rh_resonance_params_extent p)]}`;;

let rh_resonance_params_s = new_definition
 `rh_resonance_params_s (p:num#real) =
    rh_cell_hull (rh_resonance_params_ssites p)`;;

(* ------------------------------------------------------------------------- *)
(* Typing of the sites and cells.                                            *)
(* ------------------------------------------------------------------------- *)

let RH_RESONANCE_PARAMS_SITES_FINITE = prove
 (`!p:num#real.
        FINITE (rh_resonance_params_k0sites p) /\
        FINITE (rh_resonance_params_kinsites p) /\
        FINITE (rh_resonance_params_common p) /\
        FINITE (rh_resonance_params_ssites p)`,
  REWRITE_TAC[rh_resonance_params_k0sites; rh_resonance_params_kinsites;
              rh_resonance_params_common; rh_resonance_params_ssites;
              FINITE_INSERT; FINITE_EMPTY; FINITE_UNION]);;

let RH_RESONANCE_PARAMS_CELLS = prove
 (`!p:num#real.
        rh_cell (rh_resonance_params_kin p) /\
        rh_cell (rh_resonance_params_kcom p) /\
        rh_cell (rh_resonance_params_kup p) /\
        rh_cell (rh_resonance_params_kdown p) /\
        rh_cell (rh_resonance_params_s p)`,
  SIMP_TAC[rh_resonance_params_kin; rh_resonance_params_kcom;
           rh_resonance_params_kup; rh_resonance_params_kdown;
           rh_resonance_params_s; RH_CELL_HULL; RH_CELL_SUP; RH_CELL_SEG;
           RH_RESONANCE_PARAMS_SITES_FINITE]);;

(* ------------------------------------------------------------------------- *)
(* Elementary inclusions.                                                    *)
(* ------------------------------------------------------------------------- *)

let RH_RESONANCE_PARAMS_ZERO_MEM_SSITES = prove
 (`!p:num#real. vec 0 IN rh_resonance_params_ssites p`,
  REWRITE_TAC[rh_resonance_params_ssites; rh_resonance_params_common;
              IN_UNION; IN_INSERT]);;

let RH_RESONANCE_PARAMS_KCOM_LE_KIN = prove
 (`!p:num#real. rh_resonance_params_kcom p SUBSET rh_resonance_params_kin p`,
  GEN_TAC THEN
  REWRITE_TAC[rh_resonance_params_kcom; rh_resonance_params_kin; rh_cell_hull] THEN
  MATCH_MP_TAC HULL_MONO THEN
  REWRITE_TAC[rh_resonance_params_common; rh_resonance_params_kinsites;
              rh_resonance_params_k0sites] THEN
  SET_TAC[]);;

let RH_RESONANCE_PARAMS_KCOM_LE_KUP = prove
 (`!p:num#real. rh_resonance_params_kcom p SUBSET rh_resonance_params_kup p`,
  REWRITE_TAC[rh_resonance_params_kup; RH_CELL_LE_SUP]);;

let RH_RESONANCE_PARAMS_KCOM_LE_KDOWN = prove
 (`!p:num#real. rh_resonance_params_kcom p SUBSET rh_resonance_params_kdown p`,
  REWRITE_TAC[rh_resonance_params_kdown; RH_CELL_LE_SUP]);;

let RH_RESONANCE_PARAMS_KCOM_LE_S = prove
 (`!p:num#real. rh_resonance_params_kcom p SUBSET rh_resonance_params_s p`,
  ASM_SMT_TAC[rh_resonance_params_kcom; rh_resonance_params_s; rh_cell_hull;
    HULL_MONO; rh_resonance_params_ssites]);;

let RH_RESONANCE_PARAMS_KUP_LE_S = prove
 (`!p:num#real. rh_resonance_params_kup p SUBSET rh_resonance_params_s p`,
  ASM_SMT_TAC[rh_resonance_params_kup; RH_CELL_SUP_LE; RH_RESONANCE_PARAMS_CELLS;
    RH_RESONANCE_PARAMS_KCOM_LE_S; RH_CELL_SEG_LE; rh_resonance_params_s;
    RH_CELL_MEM_HULL; rh_resonance_params_ssites]);;

let RH_RESONANCE_PARAMS_SMUL_AXIS_MEM_S = prove
 (`!p:num#real. &1000 % rh_axis IN rh_resonance_params_s p`,
  SMT_TAC[rh_resonance_params_s; RH_CELL_MEM_HULL; rh_resonance_params_ssites]);;

let RH_RESONANCE_PARAMS_NEG_SMUL_AXIS_MEM_S = prove
 (`!p:num#real. --(&1000) % rh_axis IN rh_resonance_params_s p`,
  SMT_TAC[rh_resonance_params_s; RH_CELL_MEM_HULL; rh_resonance_params_ssites]);;

(* ------------------------------------------------------------------------- *)
(* Walls for the bins of the pulse fan.                                      *)
(* ------------------------------------------------------------------------- *)

let rh_resonance_params_bin_wall = new_definition
 `rh_resonance_params_bin_wall (p:num#real) (i:rh_fan_bin) (U:real^2->bool) <=>
    !P:real^2. ~(P IN rh_resonance_params_bin_sector p i)
               ==> rh_resonance_params_w p * norm P <=
                   rh_pl_fun (rh_cell_support U) P`;;

let rh_resonance_walls = new_definition
 `rh_resonance_walls (p:num#real) (poly:rh_fan_bin->real^2->bool) <=>
    !i. i IN rh_resonance_params_bin p
        ==> rh_cell (poly i) /\ rh_resonance_params_bin_wall p i (poly i)`;;
