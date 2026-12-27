(* ========================================================================= *)
(* The charge of a low signal: it is the log alphabet size times the         *)
(* increase in width from adjoining the segment to its destination.          *)
(*                                                                           *)
(*   RH_LOW_CHARGE_EQ      the formula for the charge                        *)
(*                                                                           *)
(* Encoding (RH/rh_comparison_low_signal.ml and                              *)
(* RH/rh_price_geometry_width.ml): a low signal is a:rh_low with             *)
(* rh_low q Es a (it gives rh_cell of its cell); the supremum of two cells,  *)
(* the segment to a point and the width of a cell are rh_cell_sup,           *)
(* rh_cell_seg and rh_cell_width; the log alphabet size is log(&q).          *)
(*                                                                           *)
(* Overload priority: prioritize_real (stated in the preamble).              *)
(* ========================================================================= *)

type_invention_error := false;;
needs "RH/rh_comparison_low_signal.ml";;
needs "RH/rh_price_geometry_width.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

let RH_LOW_CHARGE_EQ = prove
 (`!q Es (a:rh_low).
        rh_low q Es a
        ==> rh_low_charge q a =
            log(&q) *
            (rh_cell_width (rh_cell_sup (rh_low_cell a)
                                        (rh_cell_seg (rh_low_dest a))) -
             rh_cell_width (rh_low_cell a))`,
  ASM_SIMP_TAC[rh_low; RH_CELL_WIDTH_SUP_SEG_SUB; rh_low_charge; rh_low_dest;
    DOT_LMUL; RH_AXIS_INNER]);;
