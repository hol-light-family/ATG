(* ========================================================================= *)
(* The mask law: beside the Bose law, the lower and upper cost of applying   *)
(* one mask and the upper cost of one affine tap, all in the presence of a   *)
(* background weight. The lower bound needs no read.                         *)
(*                                                                           *)
(* Encoding (RH/rh_pressure_bose_law.ml, RH/rh_pressure_mask_defs.ml).       *)
(*  - No proposition names the mask law: its lower bound, upper bound and    *)
(*    tap bound are the three conjuncts of the theorem RH_MASK_LAW           *)
(*    (RH/rh_pressure_mask_proof.ml), polymorphic in the coefficient type A  *)
(*    and the field type B. This file binds no name; it loads the two files  *)
(*    of its Encoding line for the files that need it. The notes below are   *)
(*    about the statement of RH_MASK_LAW.                                    *)
(*  - The labels and the rows of a system are sets of idx. The typing of     *)
(*    the arguments is explicit: rh_pricing r k pr, rh_bose r TT with FINITE *)
(*    labels and rows, w IN ring_carrier (rh_bose_weights k TT),             *)
(*    rh_mask_valid M and z IN ring_carrier (rh_bose_signals r TT); the PL   *)
(*    function g and the pair a need none.                                   *)
(*  - The integral of the positive part of f - g against the Bose measure    *)
(*    at t is rh_bose_integral t (\x. max (f x - g x) (&0)) (0 when not      *)
(*    integrable); the profile of M at x is rh_pl_fun (rh_mask_profile M) x, *)
(*    the value of a pair a at x is rh_pair_eval a x, the value of g at the  *)
(*    origin is rh_pl_fun g (vec 0), the intercept of a is rh_pair_b a. The  *)
(*    weight w is renamed along ixinl:                                       *)
(*    rh_bose_weight_rename k (rh_bose_l TT) ixinl w. The addition of        *)
(*    extended reals is lib_ereal_add, associated to the left.               *)
(*                                                                           *)
(* Overload priority: prioritize_real (stated in the preamble).              *)
(* ========================================================================= *)

type_invention_error := false;;
needs "RH/rh_pressure_mask_defs.ml";;
needs "RH/rh_pressure_bose_law.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;
