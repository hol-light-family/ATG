(* ========================================================================= *)
(* Beal's conjecture, signature (3,4,5): specification of the descent and    *)
(* of the finite verification.                                               *)
(*                                                                           *)
(* Definitions only (no theorem).                                            *)
(*                                                                           *)
(* The equation is z^5 + y^3 + u^4 = 0 with integers z, y.                   *)
(* - beal_edwards_height (z,y) = max (|z|^5) (|y|^3).                        *)
(* - beal_edwards_bad z y: a primitive solution of height at most 2^270      *)
(*   (the bound comes from the two interface inequalities, see               *)
(*   Beal/beal_edwards_bridge.ml).                                           *)
(* - beal_edwards_last v: what the last step of the search uses of an        *)
(*   integral form v: three comparisons of heights of its values (the frame  *)
(*   is nearly reduced) and a coprime point (m,n) with |m| <= 25, 0 <= n <=  *)
(*   15 at which the pair (value of the form, value of its Hessian) is a bad *)
(*   pair.                                                                   *)
(* - beal_edwards_candidate v x y z: the conditions of an obstruction other  *)
(*   than beal_edwards_last v. Here x, y, z are the invariants at the first  *)
(*   vector of the reduced frame (not those of the solution), and the form v *)
(*   is recovered from them and from its slot 1 (chart Z) or its slots 1, 2, *)
(*   3 (chart Y).                                                            *)
(* - beal_edwards_obstruction v x y z: an obstruction, the conjunction of    *)
(*   beal_edwards_candidate v x y z and beal_edwards_last v.                 *)
(*                                                                           *)
(* Encoding.                                                                 *)
(* - beal_edwards_height has integer values: every use is a comparison, and  *)
(*   the integer form avoids casts.                                          *)
(* - Primitive is coprime(z,y) on int.                                       *)
(* - The obstruction is split in two named parts (beal_edwards_candidate,    *)
(*   beal_edwards_last) because the finite computation treats them           *)
(*   separately: the forms satisfying beal_edwards_candidate are enumerated  *)
(*   (Beal/beal_edwards_search_shear.ml), then each is shown not to satisfy  *)
(*   beal_edwards_last (Beal/beal_edwards_search_last.ml,                    *)
(*   Beal/beal_edwards_search_box.ml).                                       *)
(* - The components of the form are named a0 ... a12 in the definition of    *)
(*   beal_edwards_candidate.                                                 *)
(*                                                                           *)
(* Used in Beal/beal_edwards_bridge.ml (beal_edwards_bad),                   *)
(* Beal/beal_edwards_descent.ml (all),                                       *)
(* Beal/beal_edwards_search_shear.ml, Beal/beal_edwards_search_last.ml,      *)
(* Beal/beal_edwards_search_box.ml, Beal/beal_edwards_sound.ml,              *)
(* Beal/beal_edwards_main.ml.                                                *)
(* Priority: num (integer quantities are annotated).                         *)
(* ========================================================================= *)

needs "Beal/pbeal_prelude.ml";;
needs "Beal/beal_edwards_form.ml";;

prioritize_real();;
prioritize_num();;

let beal_edwards_height = new_definition
 `beal_edwards_height (z:int,y:int) = max (abs z pow 5) (abs y pow 3)`;;

let beal_edwards_bad = new_definition
 `beal_edwards_bad (z:int) (y:int) <=>
        ~(z = &0) /\
        ~(y = &0) /\
        coprime(z,y) /\
        beal_edwards_height (z,y) <= &2 pow 270 /\
        ?u:num. 0 < u /\ z pow 5 + y pow 3 + &u pow 4 = &0`;;

let beal_edwards_last = new_definition
 `beal_edwards_last (v:beal_edwards_form_int) <=>
        beal_edwards_height (beal_edwards_eval_int v (&1) 0) <=
        &16 * beal_edwards_height (beal_edwards_eval_int v (&0) 1) /\
        beal_edwards_height (beal_edwards_eval_int v (&0) 1) <=
        &16 * beal_edwards_height (beal_edwards_eval_int v (&1) 1) /\
        beal_edwards_height (beal_edwards_eval_int v (&0) 1) <=
        &16 * beal_edwards_height (beal_edwards_eval_int v (-- &1) 1) /\
        ?(m:int) (n:num).
            abs m <= &25 /\ n <= 15 /\ coprime(m,&n) /\
            beal_edwards_bad (FST (beal_edwards_eval_int v m n))
                             (SND (beal_edwards_eval_int v m n))`;;

let beal_edwards_candidate = new_definition
 `beal_edwards_candidate
    (a0:int,a1:int,a2:int,a3:int,a4:int,a5:int,a6:int,a7:int,a8:int,
     a9:int,a10:int,a11:int,a12:int) (x:int) (y:int) (z:int) <=>
        (~(z = &0) \/ ~(y = &0)) /\
        z pow 5 + y pow 3 + x pow 2 = &0 /\
        &0 <= x /\
        abs z <= &768 /\
        abs y <= &90000 /\
        &2 * abs a1 <= &600 + abs z /\
        abs a2 <= abs a1 + &2 * abs z /\
        y = z * a2 - a1 pow 2 /\
        &2 * x = z * (z * a3 - a1 * a2) - &2 * a1 * y /\
        z * a4 - &4 * a1 * a3 + &3 * a2 pow 2 = &0 /\
        beal_edwards_scale_int
          (a0,a1,a2,a3,a4,a5,a6,a7,a8,a9,a10,a11,a12) z =
        beal_edwards_shear_int (beal_edwards_chartz_int x y z) a1 /\
        beal_edwards_scale_int
          (a0,a1,a2,a3,a4,a5,a6,a7,a8,a9,a10,a11,a12) (&2 * y) =
        beal_edwards_shear_int
          (beal_edwards_scale_int (beal_edwards_charty_int x y z) (&2))
          (z * a3 - a1 * a2)`;;

let beal_edwards_obstruction = new_definition
 `beal_edwards_obstruction (v:beal_edwards_form_int)
                          (x:int) (y:int) (z:int) <=>
        beal_edwards_candidate v x y z /\ beal_edwards_last v`;;
