(* ========================================================================= *)
(* Geometry interface for peeling off the correction: the propagation        *)
(* region h for free reading (rh_clock_peel_geom), used to verify the peel   *)
(* condition (free knowledge modulo alpha to the N) for a high digit.        *)
(*                                                                           *)
(* Encoding. The plane is real^2 (no constant, see                           *)
(* Tensor/tr_tensor_price.ml) with norm; the first coordinate of P is P$1.   *)
(* The cells are a cell set c:C->bool, with ins:C->real^2->bool for the      *)
(* inside of a cell (inside is a HOL constant), time:C->real and the end     *)
(* cells ends:C->bool. The predicate rh_clock_peel_geom p u c ins time ends  *)
(* h is a conjunction of six conditions; the last one is for cells src, dst  *)
(* in c.                                                                     *)
(*                                                                           *)
(* This file needs only the clock parameters (RH/rh_clock_params.ml).        *)
(*                                                                           *)
(* Priority: prioritize_real.                                                *)
(* ========================================================================= *)

type_invention_error := false;;
needs "RH/rh_clock_params.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

let rh_clock_peel_geom = new_definition
 `rh_clock_peel_geom (p:rh_clock_params) (u:real^2->real) (c:C->bool)
                     (ins:C->real^2->bool) (time:C->real) (ends:C->bool)
                     (h:real^2->real) <=>
        (!P. &0 <= h P) /\
        (!P Q. h (P + Q) <= h P + h Q) /\
        (!P. h P <= rh_clock_params_z p * norm P) /\
        (!P. h P <= u P) /\
        (!i. i IN ends ==> !P. P IN ins i ==> P$1 <= h P) /\
        (!src dst. src IN c /\ dst IN c /\
                   rh_clock_params_a p <= time dst - time src
                   ==> !P Q. P IN ins src /\ P + Q IN ins dst
                             ==> h (P + Q) <=
                                 max (u Q) (rh_clock_params_v p * Q$1))`;;
