(* ========================================================================= *)
(* The geometry for sharing the difference. A read frame is a finite set of  *)
(* anchors (where the output is held) and three finite sets of share sites,  *)
(* with the cell of the output (hull of the anchors), the read profile (mask *)
(* of the shares) and its specification rh_read_frame_good (aperture         *)
(* profile, width gain at the final site, integral lower bound, placement    *)
(* dichotomy for the tags of the output).                                    *)
(*                                                                           *)
(*   rh_read_frame r               the typing of a read frame r              *)
(*   rh_read_frame_anchors r, rh_read_frame_shares r                         *)
(*                                 the anchors and the share sites of r      *)
(*   rh_read_frame_cell r          the cell of the output                    *)
(*   rh_read_frame_f r             the read profile                          *)
(*   rh_read_frame_good r          the specification                         *)
(*                                                                           *)
(* Encoding (RH/rh_read_mask.ml, RH/rh_comparison_aperture.ml,               *)
(* RH/rh_comparison_gain.ml).                                                *)
(*  - A read frame is a pair r:(real^2->bool)#(num->real^2->bool) of the     *)
(*    anchors and the shares (the three share sets are those of the indices  *)
(*    i < 3), with the typing rh_read_frame r (finiteness of the anchors and *)
(*    of the three share sets).                                              *)
(*  - The cell is rh_cell_hull of the anchors; the read profile is           *)
(*    rh_profile_mask of the shares on the index set {i | i < 3}.            *)
(*  - rh_read_frame_good: the aperture profile is rh_aperture_profile        *)
(*    (rh_profile_fun ...); the width gain is stated with rh_cell_width,     *)
(*    rh_cell_sup and rh_cell_seg rh_final_site; the integral lower bound    *)
(*    with rh_profile_mass, rh_profile_sup and rh_profile_span of the        *)
(*    anchors.                                                               *)
(*  - placement: the momenta are those with rh_momentum_s P = lib_ereal(&1); *)
(*    the coordinate of P at u is rh_momentum_coord P u, the momentum of a   *)
(*    point x is rh_momentum_of x, the first coordinate of x is x$1, and i   *)
(*    ranges over the three share indices i < 3.                             *)
(*                                                                           *)
(* Overload priority: prioritize_real (stated in the preamble).              *)
(* ========================================================================= *)

type_invention_error := false;;
needs "RH/rh_comparison_aperture.ml";;
needs "RH/rh_comparison_gain.ml";;
needs "RH/rh_read_mask.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

let rh_read_frame_anchors = new_definition
 `rh_read_frame_anchors (r:(real^2->bool)#(num->real^2->bool)) = FST r`;;

let rh_read_frame_shares = new_definition
 `rh_read_frame_shares (r:(real^2->bool)#(num->real^2->bool)) = SND r`;;

let rh_read_frame = new_definition
 `rh_read_frame (r:(real^2->bool)#(num->real^2->bool)) <=>
    FINITE (rh_read_frame_anchors r) /\
    (!i. i < 3 ==> FINITE (rh_read_frame_shares r i))`;;

let rh_read_frame_cell = new_definition
 `rh_read_frame_cell (r:(real^2->bool)#(num->real^2->bool)) =
    rh_cell_hull (rh_read_frame_anchors r)`;;

let rh_read_frame_f = new_definition
 `rh_read_frame_f (r:(real^2->bool)#(num->real^2->bool)) =
    rh_profile_mask {i:num | i < 3} (rh_read_frame_shares r)`;;

let rh_read_frame_good = new_definition
 `rh_read_frame_good (r:(real^2->bool)#(num->real^2->bool)) <=>
    rh_aperture_profile (rh_profile_fun (rh_read_frame_f r)) /\
    rh_cell_width (rh_read_frame_cell r) + rh_aperture_mass / &100 <=
    rh_cell_width (rh_cell_sup (rh_read_frame_cell r)
                               (rh_cell_seg rh_final_site)) /\
    rh_aperture_mass <=
    rh_profile_mass (rh_profile_sup (rh_read_frame_f r)
                       (rh_profile_span (rh_read_frame_anchors r))) -
    rh_profile_mass (rh_profile_span (rh_read_frame_anchors r)) /\
    (!P. rh_momentum_s P = lib_ereal(&1)
         ==> (?u. u IN rh_read_frame_anchors r /\
                  lib_ereal_lt (lib_ereal(&3 / &4)) (rh_momentum_coord P u)) \/
             (?x:real^2. x IN rh_aperture_plus /\ P = rh_momentum_of x /\
                         x$1 = &1 /\
                         !i. i < 3
                             ==> ?u. u IN rh_read_frame_shares r i /\
                                     lib_ereal_lt (lib_ereal(&3 / &4))
                                                  (rh_momentum_coord P u)))`;;
