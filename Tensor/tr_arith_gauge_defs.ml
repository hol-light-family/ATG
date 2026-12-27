(* ========================================================================= *)
(* The gauge system of the places of a number field: archimedean costs,      *)
(* light functions (finite support) and the weighted mean over the places.   *)
(*                                                                           *)
(* Conventions: see the header of Tensor/tr_arith_place_defs.ml. The system  *)
(* is that of the places of a number field k:A ring, and a function on       *)
(* places is f:(A->real)+(A->bool)->real:                                    *)
(*                                                                           *)
(*   tr_arith_gauge_arch v c   = c at an infinite place v, 0 at a finite one *)
(*   tr_arith_gauge_light k f <=> f vanishes at all but finitely many places *)
(*   tr_arith_gauge_mean k f   = the sum over the places v of k of           *)
(*                               tr_arith_place_weight k v times f v         *)
(*                                                                           *)
(* (sum is 0 for an infinite support.) The absolute values of the system     *)
(* are tr_arith_place_abv k v, its archimedean places are those with         *)
(* tr_arith_place_is_inf v, and the absolute values of the other places are  *)
(* nonarchimedean (TR_ARITH_PLACE_IS_NONARCHIMEDEAN); the laws of the        *)
(* system (positivity, linearity, product formula) are theorems of           *)
(* Tensor/tr_arith_gauge_basic.ml.                                           *)
(*                                                                           *)
(* Priority: prioritize_real(); every arithmetic variable is typed anyway.   *)
(* ========================================================================= *)

type_invention_error := false;;
needs "Tensor/tr_arith_place_defs.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

let tr_arith_gauge_arch = new_definition
 `tr_arith_gauge_arch (v:(A->real)+(A->bool)) (c:real) =
        if tr_arith_place_is_inf v then c else &0`;;

let tr_arith_gauge_light = new_definition
 `tr_arith_gauge_light (k:A ring) (f:(A->real)+(A->bool)->real) <=>
        FINITE {v | v IN tr_arith_place k /\ ~(f v = &0)}`;;

let tr_arith_gauge_mean = new_definition
 `tr_arith_gauge_mean (k:A ring) (f:(A->real)+(A->bool)->real) =
        sum (tr_arith_place k) (\v. tr_arith_place_weight k v * f v)`;;
