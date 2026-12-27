(* ========================================================================= *)
(* Beal's conjecture: the two weight tables of the bound of degree six,      *)
(* beal_short_weight and beal_long_weight.                                   *)
(*                                                                           *)
(* The height bounds that the case analysis uses are the statements of       *)
(* three theorems: the bound of degree six, with the weights of this file,   *)
(* is BEAL_CYCLIC_DEGREE_SIX_OF_GLOBAL                                       *)
(* (Beal/beal_cyclic_degree_six_bound.ml); the two bounds of degree twelve   *)
(* are BEAL_CYCLIC_DEGREE_TWELVE_OF_GLOBAL                                   *)
(* (Beal/beal_cyclic_degree_twelve_estimate.ml); the three rational bounds   *)
(* are BEAL_CYCLIC_RATIONAL_BOUNDS (Beal/beal_cyclic_rational.ml), which     *)
(* the application cites. The three statements are the interface between     *)
(* the application (signatures, searches) and the analytic part.             *)
(* The decimal constants are written as fractions.                           *)
(* Priority: num (real quantities are annotated).                            *)
(* ========================================================================= *)

needs "Beal/pbeal_prelude.ml";;
needs "Beal/beal_primitive_sum.ml";;

prioritize_real();;
prioritize_num();;

let beal_short_weight = new_definition
 `beal_short_weight (a:num) (r:real) <=>
        a = 4 /\ r = &22362 / &100000 \/
        a = 5 /\ r = &25609 / &100000 \/
        a = 7 /\ r = &28297 / &100000 \/
        a = 11 /\ r = &29906 / &100000`;;

let beal_long_weight = new_definition
 `beal_long_weight (b:num) (r:real) <=>
        b = 4 /\ r = &8986 / &100000 \/
        b = 5 /\ r = &11453 / &100000 \/
        b = 7 /\ r = &13496 / &100000 \/
        b = 11 /\ r = &14718 / &100000`;;
