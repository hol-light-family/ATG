(* ========================================================================= *)
(* Route planning for assembly, made in terms of the seed alone: a sign      *)
(* matrix A with the polarization moments, the log scales start (input       *)
(* masks), hub (output masks) and far i (one large box scale per label) on   *)
(* the geometric grid of ratio 1 + 1/(8 s); the signed encoding              *)
(* abc_assembly_plan_y of the integer inputs; and the compatibility          *)
(* predicate abc_assembly_fits of the multiplicity parameters T and q.       *)
(*                                                                           *)
(* Encoding.                                                                 *)
(* - A plan is a record of the new type abc_assembly_plan,                   *)
(*     abc_assembly_plan_mk A start hub far,                                 *)
(*   with accessors abc_assembly_plan_a, abc_assembly_plan_start,            *)
(*   abc_assembly_plan_hub, abc_assembly_plan_far, and the validity          *)
(*   predicate abc_assembly_plan sc seed r (sc:real#num the scale of         *)
(*   ABC/abc_scale.ml, seed:abc_seed of ABC/abc_seed.ml), the conjunction    *)
(*   of nine conditions in this order: the signs of A, its moments, the      *)
(*   value of start, the grid and the two bounds of hub, the grid and the    *)
(*   two bounds of far. The predicate does not contain abc_scale sc or       *)
(*   abc_seed sc seed: theorems add them.                                    *)
(* - The sign matrix is A:num->idx->int (the values at j < n and x in the    *)
(*   axis matter); far is num->real (the values at the labels                *)
(*   i < abc_scale_big_n sc matter). The polarization moments are            *)
(*   abc_polar_moments of the set of j < n, the axis and A.                  *)
(* - abc_assembly_plan_y seed r i j (the seed explicit) is the isum over     *)
(*   the axis of A j x times z i x.                                          *)
(* - abc_assembly_fits sc T q is the conjunction of four conditions:         *)
(*   2 <= q, q <= T^2, and a lower and an upper bound of T (T is written     *)
(*   TT in HOL terms since T is a HOL constant).                             *)
(* Priority: real.                                                           *)
(* ========================================================================= *)

type_invention_error := false;;
needs "ABC/abc_seed.ml";;
needs "ABC/abc_scale_bounds.ml";;
needs "ABC/abc_polar_moments.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* Plans.                                                                    *)
(* ------------------------------------------------------------------------- *)

let abc_assembly_plan_INDUCT,abc_assembly_plan_RECURSION = define_type
 "abc_assembly_plan =
    abc_assembly_plan_mk (num->idx->int) real real (num->real)";;

let abc_assembly_plan_a = define
 `abc_assembly_plan_a
    (abc_assembly_plan_mk A (start:real) (hub:real) (far:num->real)) = A`;;

let abc_assembly_plan_start = define
 `abc_assembly_plan_start
    (abc_assembly_plan_mk A (start:real) (hub:real) (far:num->real)) = start`;;

let abc_assembly_plan_hub = define
 `abc_assembly_plan_hub
    (abc_assembly_plan_mk A (start:real) (hub:real) (far:num->real)) = hub`;;

let abc_assembly_plan_far = define
 `abc_assembly_plan_far
    (abc_assembly_plan_mk A (start:real) (hub:real) (far:num->real)) = far`;;

let abc_assembly_plan = new_definition
 `abc_assembly_plan (sc:real#num) (seed:abc_seed) (r:abc_assembly_plan) <=>
    (!j x. j < abc_scale_n sc /\ x IN abc_seed_axis seed
           ==> abs(abc_assembly_plan_a r j x) = &1:int) /\
    abc_polar_moments {j:num | j < abc_scale_n sc} (abc_seed_axis seed)
                      (abc_assembly_plan_a r) /\
    abc_assembly_plan_start r = &100 * abc_scale_s sc pow 196 /\
    (?t:num. abc_assembly_plan_hub r =
             (&1 + &1 / (&8 * &(abc_seed_s seed))) pow t *
             abc_assembly_plan_start r) /\
    abc_scale_s sc pow 214 <= abc_assembly_plan_hub r /\
    abc_assembly_plan_hub r <= &2 * abc_scale_s sc pow 214 /\
    (!i. i < abc_scale_big_n sc
         ==> ?t:num. abc_assembly_plan_far r i =
                     (&1 + &1 / (&8 * &(abc_seed_s seed))) pow t *
                     abc_assembly_plan_hub r) /\
    (!i. i < abc_scale_big_n sc
         ==> &10 * (abc_seed_h seed i / abc_seed_k seed) <=
             abc_assembly_plan_far r i) /\
    (!i. i < abc_scale_big_n sc
         ==> abc_assembly_plan_far r i <=
             &20 * (abc_seed_h seed i / abc_seed_k seed))`;;

(* ------------------------------------------------------------------------- *)
(* Signed encoding of the integer inputs.                                    *)
(* ------------------------------------------------------------------------- *)

let abc_assembly_plan_y = new_definition
 `abc_assembly_plan_y (seed:abc_seed) (r:abc_assembly_plan) (i:num) (j:num) =
    isum (abc_seed_axis seed)
         (\x. abc_assembly_plan_a r j x * abc_seed_z seed i x)`;;

(* ------------------------------------------------------------------------- *)
(* Compatible multiplicity parameters.                                       *)
(* ------------------------------------------------------------------------- *)

let abc_assembly_fits = new_definition
 `abc_assembly_fits (sc:real#num) (TT:num) (q:num) <=>
    2 <= q /\ q <= TT EXP 2 /\
    abc_scale_gamma sc * &(abc_scale_n sc) * &q <= &TT /\
    &TT <= &2 * abc_scale_gamma sc * &(abc_scale_n sc) * &q`;;
