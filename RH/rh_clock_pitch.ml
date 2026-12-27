(* ========================================================================= *)
(* The geometry supplied as input to one clock job (a pitch): sectors for    *)
(* the bit factor, the anchor and the output, and holding polytopes for the  *)
(* first two, with walls outside the open sectors.                           *)
(*                                                                           *)
(* Encoding. Clock parameters are those of RH/rh_clock_params.ml (used       *)
(* here: &(rh_clock_params_q p), rh_clock_params_big_m p and                 *)
(* rh_clock_params_z p); sectors are pairs real#real                         *)
(* (RH/rh_resonance_seed_sector.ml); cells are carriers K:real^2->bool with  *)
(* rh_cell K and supports rh_cell_support (RH/rh_price_geometry_cell.ml).    *)
(* - The data of a pitch (Ix, Iy, Iw, Ux, Uy) form the record type           *)
(*   rh_clock_pitch (constructor rh_clock_pitch_mk Ix Iy Iw Ux Uy, accessors *)
(*   rh_clock_pitch_ix, _iy, _iw, _ux, _uy).                                 *)
(* - The conditions form the predicate rh_clock_pitch p j: the triple        *)
(*   condition (rh_clock_triple, which includes the validity of the three    *)
(*   sectors), rh_cell of Ux and of Uy, and the walls of Ux and of Uy        *)
(*   outside the open sectors Ix and Iy. The triple condition is the         *)
(*   theorem RH_CLOCK_PITCH_TRIPLE.                                          *)
(* Arithmetic priority: real.                                                *)
(* ========================================================================= *)
(* Pruned for this repository: 9 of the 12 theorems of this file are kept.   *)

type_invention_error := false;;
needs "RH/rh_clock_params.ml";;
needs "RH/rh_price_geometry_cell.ml";;
needs "RH/rh_resonance_seed_sector.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* The data of a pitch and its validity.                                     *)
(* ------------------------------------------------------------------------- *)

let rh_clock_pitch_INDUCT,rh_clock_pitch_RECURSION = define_type
 "rh_clock_pitch = rh_clock_pitch_mk (real#real) (real#real) (real#real)
                                     (real^2->bool) (real^2->bool)";;

let rh_clock_pitch_ix = define
 `rh_clock_pitch_ix (rh_clock_pitch_mk ix iy iw ux uy) = ix`;;

let rh_clock_pitch_iy = define
 `rh_clock_pitch_iy (rh_clock_pitch_mk ix iy iw ux uy) = iy`;;

let rh_clock_pitch_iw = define
 `rh_clock_pitch_iw (rh_clock_pitch_mk ix iy iw ux uy) = iw`;;

let rh_clock_pitch_ux = define
 `rh_clock_pitch_ux (rh_clock_pitch_mk ix iy iw ux uy) = ux`;;

let rh_clock_pitch_uy = define
 `rh_clock_pitch_uy (rh_clock_pitch_mk ix iy iw ux uy) = uy`;;

let rh_clock_pitch = new_definition
 `rh_clock_pitch (p:rh_clock_params) (j:rh_clock_pitch) <=>
    rh_clock_triple (&(rh_clock_params_q p)) (rh_clock_params_big_m p)
                    (rh_clock_pitch_ix j) (rh_clock_pitch_iy j)
                    (rh_clock_pitch_iw j) /\
    rh_cell (rh_clock_pitch_ux j) /\
    rh_cell (rh_clock_pitch_uy j) /\
    (!P:real^2. ~rh_clock_sector_interior (rh_clock_pitch_ix j) P
                ==> rh_clock_params_z p * norm P <=
                    rh_pl_fun (rh_cell_support (rh_clock_pitch_ux j)) P) /\
    (!P:real^2. ~rh_clock_sector_interior (rh_clock_pitch_iy j) P
                ==> rh_clock_params_big_m p pow 10 * norm P <=
                    rh_pl_fun (rh_cell_support (rh_clock_pitch_uy j)) P)`;;

(* ------------------------------------------------------------------------- *)
(* The triple condition of a pitch as a theorem.                             *)
(* ------------------------------------------------------------------------- *)

let RH_CLOCK_PITCH_TRIPLE = prove
 (`!(p:rh_clock_params) (j:rh_clock_pitch).
        rh_clock_pitch p j
        ==> rh_clock_triple (&(rh_clock_params_q p)) (rh_clock_params_big_m p)
                            (rh_clock_pitch_ix j) (rh_clock_pitch_iy j)
                            (rh_clock_pitch_iw j)`,
  SIMP_TAC[rh_clock_pitch]);;
