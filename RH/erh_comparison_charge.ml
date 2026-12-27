(* ========================================================================= *)
(* The charge of a low signal, for a general number field K: it is the log   *)
(* alphabet size times the increase in width from adjoining the segment to   *)
(* its destination. General version of RH/rh_comparison_charge.ml.           *)
(*                                                                           *)
(*   ERH_LOW_CHARGE_EQ      the formula for the charge                       *)
(*                                                                           *)
(* Encoding (RH/erh_comparison_low_signal.ml and                             *)
(* RH/rh_price_geometry_width.ml): a low signal is a:(A)erh_low with         *)
(* erh_low kh Q Es a (it gives rh_cell of its cell); the supremum of two     *)
(* cells, the segment to a point and the width of a cell are rh_cell_sup,    *)
(* rh_cell_seg and rh_cell_width; the log alphabet size is                   *)
(* log(&(erh_digit_prime_q Q)).                                              *)
(*                                                                           *)
(* Overload priority: prioritize_real (stated in the preamble).              *)
(* ========================================================================= *)

type_invention_error := false;;
needs "RH/erh_comparison_low_signal.ml";;
needs "RH/rh_price_geometry_width.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

let ERH_LOW_CHARGE_EQ = prove
 (`!(kh:A ring) (Q:(A)erh_digit_prime_data) Es (a:(A)erh_low).
        erh_low kh Q Es a
        ==> erh_low_charge Q a =
            log(&(erh_digit_prime_q Q)) *
            (rh_cell_width (rh_cell_sup (erh_low_cell a)
                                        (rh_cell_seg (erh_low_dest a))) -
             rh_cell_width (erh_low_cell a))`,
  ASM_SIMP_TAC[erh_low; RH_CELL_WIDTH_SUP_SEG_SUB; erh_low_charge;
    erh_low_dest; DOT_LMUL; RH_AXIS_INNER]);;
