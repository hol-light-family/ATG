(* ========================================================================= *)
(* Definitions only; nothing to prove.                                       *)
(*                                                                           *)
(* Beal's conjecture, the bridge: the two cyclic covers (shapes) and their   *)
(* constants.                                                                *)
(*                                                                           *)
(* The constants.                                                            *)
(* - The shapes are the HOL type beal_cyclic_shape with the two              *)
(*   constructors beal_cyclic_square and beal_cyclic_hex (distinctness and   *)
(*   induction: BEAL_CYCLIC_SHAPE_DISTINCT, beal_cyclic_shape_INDUCT).       *)
(* - beal_cyclic_shape_n (2, 3), beal_cyclic_shape_e (0, 1), natural         *)
(*   numbers.                                                                *)
(* - beal_cyclic_shape_root s w (w^2 + e w + 1 = 0) for a complex number w.  *)
(*   All fields of the bridge are subfields of the complex numbers (the      *)
(*   algebraic numbers, number fields in them, and, in place of an           *)
(*   algebraic closure of the p-adic numbers, the algebraic numbers again    *)
(*   with an absolute value above p; see Beal/beal_cyclic_jets.ml).          *)
(* - The row is the pair                                                     *)
(*   beal_cyclic_shape_row s w z = (1 - z, w - (-w - e) z).                  *)
(* - beal_cyclic_shape_delta s = log(sqrt(4 - e^2)).                         *)
(* - beal_cyclic_shape_weight_log s short with short:bool.                   *)
(*                                                                           *)
(* Priority: num (real and complex quantities are annotated).                *)
(* ========================================================================= *)
(* Pruned for this repository: 9 of the 10 theorems of this file are kept.   *)

needs "Beal/pbeal_prelude.ml";;

prioritize_real();;
prioritize_num();;

let beal_cyclic_shape_INDUCT,beal_cyclic_shape_RECURSION = define_type
 "beal_cyclic_shape = beal_cyclic_square | beal_cyclic_hex";;

let BEAL_CYCLIC_SHAPE_DISTINCT = distinctness "beal_cyclic_shape";;

let beal_cyclic_shape_n = define
 `beal_cyclic_shape_n beal_cyclic_square = 2 /\
  beal_cyclic_shape_n beal_cyclic_hex = 3`;;

let beal_cyclic_shape_e = define
 `beal_cyclic_shape_e beal_cyclic_square = 0 /\
  beal_cyclic_shape_e beal_cyclic_hex = 1`;;

(* The cyclotomic identity w^2 + e w + 1 = 0. *)

let beal_cyclic_shape_root = new_definition
 `beal_cyclic_shape_root (s:beal_cyclic_shape) (w:complex) <=>
        w pow 2 + Cx(&(beal_cyclic_shape_e s)) * w + Cx(&1) = Cx(&0)`;;

let beal_cyclic_shape_row = new_definition
 `beal_cyclic_shape_row (s:beal_cyclic_shape) (w:complex) (z:complex) =
        (Cx(&1) - z,w - (--w - Cx(&(beal_cyclic_shape_e s))) * z)`;;

let beal_cyclic_shape_delta = new_definition
 `beal_cyclic_shape_delta (s:beal_cyclic_shape) =
        log(sqrt(&4 - &(beal_cyclic_shape_e s) pow 2))`;;

(* Log norm of a flag: shorter if z^n = 1 (short), longer if z^n = -1. *)

let beal_cyclic_shape_weight_log = define
 `beal_cyclic_shape_weight_log beal_cyclic_square short =
        (if short then &0 else log(&2) / &2) /\
  beal_cyclic_shape_weight_log beal_cyclic_hex short =
        (if short then log(&4 / &3) / &4 else log(&12) / &4)`;;
