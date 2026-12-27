(* ========================================================================= *)
(* The scene of a fan for a clock pitch (rh_clock_pitch_scene, a scene of    *)
(* RH/rh_clock_tag_speed.ml on the bins of the fan).                         *)
(* Given bin times, end bins and a wall per bin, the cones are the closed    *)
(* fan bins and the spectral regions are given by rigid approximation: the   *)
(* safe region of a bin, the anchor and letter regions are where the support *)
(* of the wall (of rh_clock_pitch_uy j, of rh_clock_pitch_ux j) is at most   *)
(* 3/4 near the momentum; the endpoint and rest regions are those of the     *)
(* output sector.                                                            *)
(*                                                                           *)
(* Encoding.                                                                 *)
(*  - A pitch is j:rh_clock_pitch (RH/rh_clock_pitch.ml); the scene does     *)
(*    not use the clock parameters p, so p is not an argument.               *)
(*  - A fan is the data n x y cut of RH/rh_reflection_fan_basic.ml, a bin    *)
(*    has the type rh_fan_bin (the bins of the fan are rh_fan_bins n) and    *)
(*    the sides of the bin i are rh_fan_sides n x y cut i                    *)
(*    (RH/rh_reflection_fan_tree.ml). The bin times and the walls (cells)    *)
(*    are functions on rh_fan_bin, the end bins are a set of rh_fan_bin.     *)
(*  - The scene has the record type (rh_fan_bin)rh_clock_tag_scene           *)
(*    (RH/rh_clock_tag_speed.ml); its momentum sets are functions to bool.   *)
(*  - The coordinate of P along v is rh_momentum_coord P v (of type          *)
(*    lib_ereal), near the momentum P is eventually along                    *)
(*    rh_momentum_rigid P (RH/rh_clock_geometry_rigid.ml), the support of    *)
(*    a cell U at x is rh_pl_fun (rh_cell_support U) x, the endpoint and     *)
(*    rest regions are stated with                                           *)
(*    rh_clock_sector_endpoint (rh_clock_pitch_iw j) and                     *)
(*    rh_momentum_clock_horiz (RH/rh_resonance_seed_endpoint.ml).            *)
(*                                                                           *)
(* Priority: prioritize_real (stated in the preamble).                       *)
(* ========================================================================= *)

type_invention_error := false;;
needs "RH/rh_clock_pitch.ml";;
needs "RH/rh_clock_tag_speed.ml";;
needs "RH/rh_clock_geometry_rigid.ml";;
needs "RH/rh_resonance_seed_endpoint.ml";;
needs "RH/rh_reflection_fan_tree.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

let rh_clock_pitch_scene = new_definition
 `rh_clock_pitch_scene (j:rh_clock_pitch) (n:num) (x:real^2) (y:real^2)
                       (cut:num->real) (time:rh_fan_bin->real)
                       (ends:rh_fan_bin->bool)
                       (walls:rh_fan_bin->real^2->bool) =
    rh_clock_tag_scene_mk time ends
      (\i P. !v. v IN rh_fan_sides n x y cut i
                 ==> lib_ereal_le (lib_ereal(&0)) (rh_momentum_coord P v))
      (\i P. eventually
               (\z. rh_pl_fun (rh_cell_support (walls i)) z <= &3 / &4)
               (rh_momentum_rigid P))
      (\P. eventually
             (\z. rh_pl_fun (rh_cell_support (rh_clock_pitch_uy j)) z <=
                  &3 / &4)
             (rh_momentum_rigid P))
      (\P. eventually
             (\z. rh_pl_fun (rh_cell_support (rh_clock_pitch_ux j)) z <=
                  &3 / &4)
             (rh_momentum_rigid P))
      (\P. rh_clock_sector_endpoint (rh_clock_pitch_iw j) P)
      (\P. rh_momentum_clock_horiz P /\
           ~rh_clock_sector_endpoint (rh_clock_pitch_iw j) P)`;;
