(* ========================================================================= *)
(* Definitions only (no theorem).                                            *)
(*                                                                           *)
(* Beal's conjecture, signature (3,4,7): the initial lattice, local goal.    *)
(* The constants: beal_klein_initial_g, _t, _integral, _row, _primitive,     *)
(* _legal, _initial.                                                         *)
(*                                                                           *)
(* From an integer solution one gets the tensor in a frame. Testing that     *)
(* lattice locally (at 2, 3 and 5) gives                                     *)
(*  - complete integrality of the formulas for q, h, t in lattice            *)
(*    coordinates (beal_klein_initial_integral);                             *)
(*  - the mask restrictions for the screening of short vectors, at all       *)
(*    primitive vectors;                                                     *)
(*  - an obstruction to the simultaneous realization of exceptions of the    *)
(*    sift by the first two vectors of a basis.                              *)
(* The Bezout relation that gives volume 1 to the frame and these local      *)
(* results are stated together by the theorem BEAL_KLEIN_INITIAL_LOCAL_GOAL  *)
(* of Beal/beal_klein_initial_local.ml, which                                *)
(* Beal/beal_klein_initial_global.ml cites.                                  *)
(*                                                                           *)
(* Encoding.                                                                 *)
(* - beal_klein_initial_g A v, the components of beal_klein_iform_g3 A v     *)
(*   divided by 3 (div of HOL Light, the Euclidean division: for the divisor *)
(*   3 the floor), is written with the three projections of the triple.      *)
(* - beal_klein_initial_legal is the conjunction of the three local          *)
(*   conditions above; the third, the obstruction, is an implication with    *)
(*   conclusion F.                                                           *)
(* - beal_klein_initial_initial takes the three numbers u v z of a solution; *)
(*   so does BEAL_KLEIN_INITIAL_LOCAL_GOAL, with the hypothesis              *)
(*   beal_klein_solution u v z.                                              *)
(*                                                                           *)
(* Priority: int.                                                            *)
(* ========================================================================= *)

needs "Beal/pbeal_prelude.ml";;
needs "Beal/beal_klein_definitions.ml";;
needs "Beal/beal_klein_frame.ml";;
needs "Beal/beal_klein_params.ml";;

prioritize_num();;
prioritize_int();;

let beal_klein_initial_g = new_definition
 `beal_klein_initial_g (A:beal_klein_iform) (v:beal_klein_ivec) =
        (FST(beal_klein_iform_g3 A v) div &3,
         FST(SND(beal_klein_iform_g3 A v)) div &3,
         SND(SND(beal_klein_iform_g3 A v)) div &3)`;;

let beal_klein_initial_t = new_definition
 `beal_klein_initial_t (A:beal_klein_iform) (v:beal_klein_ivec) =
        beal_klein_ivec_dot (beal_klein_initial_g A v)
         (beal_klein_imat_mulvec
           (beal_klein_imat_adj (beal_klein_iform_bigm A v))
           (beal_klein_initial_g A v))`;;

let beal_klein_initial_integral = new_definition
 `beal_klein_initial_integral (A:beal_klein_iform) <=>
        !v. beal_klein_iform_g3 A v =
            beal_klein_ivec_scale (&3) (beal_klein_initial_g A v)`;;

let beal_klein_initial_row = new_definition
 `beal_klein_initial_row (A:beal_klein_iform) (v:beal_klein_ivec) (j:int) =
        (beal_klein_iform_q A v,beal_klein_iform_h A v,
         beal_klein_initial_t A v,j)`;;

let beal_klein_initial_primitive = new_definition
 `beal_klein_initial_primitive (v:beal_klein_ivec) <=>
        ?w. beal_klein_ivec_dot v w = &1`;;

let beal_klein_initial_legal = new_definition
 `beal_klein_initial_legal (A:beal_klein_iform) <=>
        beal_klein_initial_integral A /\
        (!v. beal_klein_initial_primitive v
             ==> beal_klein_allowed (beal_klein_iform_q A v)
                                    (beal_klein_iform_h A v)
                                    (beal_klein_initial_t A v)) /\
        (!v w (i:int) (j:int).
             beal_klein_initial_primitive (beal_klein_ivec_cross v w) /\
             MEM (beal_klein_initial_row A v i) beal_klein_exceptions /\
             MEM (beal_klein_initial_row A w j) beal_klein_exceptions
             ==> F)`;;

let beal_klein_initial_initial = new_definition
 `beal_klein_initial_initial (u:int) (v:int) (z:int) =
        (&0,z,v,u pow 2):beal_klein_iinvdata`;;
