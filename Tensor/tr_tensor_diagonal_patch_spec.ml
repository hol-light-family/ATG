(* ------------------------------------------------------------------------- *)
(* The patch rule (tr_tensor_diagonal_patch_rule): every bounded-size patch  *)
(* with ordered legs is a short signed sum, with dyadic factors, of disk     *)
(* patches of size linear in the number of legs, within width budgets (exact *)
(* equality).                                                                *)
(*                                                                           *)
(* Encoding:                                                                 *)
(* - A piece is a record (n, G, rule, leg, e) over a state type S, of type   *)
(*   (S)tr_tensor_diagonal_patch_piece (vertices are the numbers below n,    *)
(*   legs a function on the numbers below s);                                *)
(*   tr_tensor_diagonal_patch_piece s t is validity (size, map, local rules, *)
(*   injective fixed legs, connected, disk for the list of legs).            *)
(* - tr_tensor_diagonal_patch_piece_eval takes s; message vectors are        *)
(*   functions num->num#num (only the values below s matter).                *)
(* - tr_tensor_diagonal_patch_can_expand quantifies over finite vertex sets  *)
(*   of numbers with local rules whose states are numbers, and the pieces    *)
(*   have states in num.                                                     *)
(* - The condition for all sufficiently large w is an explicit threshold     *)
(*   (?W. !w. W <= w ==> ..).                                                *)
(* Arithmetic priority: prioritize_num.                                      *)
(* ------------------------------------------------------------------------- *)
(* Pruned for this repository: 12 of the 16 theorems of this file are kept.  *)

type_invention_error := false;;
needs "Tensor/tr_tensor_diagonal_disk.ml";;
needs "Tensor/tr_tensor_diagonal_patch_crossing.ml";;
needs "Tensor/tr_tensor_diagonal_patch_local.ml";;
prioritize_real();;
prioritize_complex();;
prioritize_num();;
type_invention_error := true;;

let tr_tensor_diagonal_patch_piece_INDUCT,tr_tensor_diagonal_patch_piece_RECURSION = define_type
 "tr_tensor_diagonal_patch_piece =
    tr_tensor_diagonal_patch_mk_piece num (num#num->num#num)
      (num->(A)tr_tensor_diagonal_local_rule) (num->num#num) int";;

let tr_tensor_diagonal_patch_piece_n = define
 `tr_tensor_diagonal_patch_piece_n (tr_tensor_diagonal_patch_mk_piece n G (rl:num->(S)tr_tensor_diagonal_local_rule)
                                      leg e) = n`;;

let tr_tensor_diagonal_patch_piece_G = define
 `tr_tensor_diagonal_patch_piece_G (tr_tensor_diagonal_patch_mk_piece n G (rl:num->(S)tr_tensor_diagonal_local_rule)
                                      leg e) = G`;;

let tr_tensor_diagonal_patch_piece_rule = define
 `tr_tensor_diagonal_patch_piece_rule (tr_tensor_diagonal_patch_mk_piece n G (rl:num->(S)tr_tensor_diagonal_local_rule)
                                         leg e) = rl`;;

let tr_tensor_diagonal_patch_piece_leg = define
 `tr_tensor_diagonal_patch_piece_leg (tr_tensor_diagonal_patch_mk_piece n G (rl:num->(S)tr_tensor_diagonal_local_rule)
                                        leg e) = leg`;;

let tr_tensor_diagonal_patch_piece_e = define
 `tr_tensor_diagonal_patch_piece_e (tr_tensor_diagonal_patch_mk_piece n G (rl:num->(S)tr_tensor_diagonal_local_rule)
                                      leg e) = e`;;

let tr_tensor_diagonal_patch_piece = new_definition
 `tr_tensor_diagonal_patch_piece s (t:(S)tr_tensor_diagonal_patch_piece) <=>
    tr_tensor_diagonal_patch_piece_n t <= 3 * s /\
    tr_tensor_diagonal_map {v | v < tr_tensor_diagonal_patch_piece_n t} (tr_tensor_diagonal_patch_piece_G t) /\
    (!v. v < tr_tensor_diagonal_patch_piece_n t ==> tr_tensor_diagonal_local_rule (tr_tensor_diagonal_patch_piece_rule t v)) /\
    (!i. i < s ==> tr_tensor_diagonal_patch_piece_leg t i IN tr_tensor_diagonal_dart {v | v < tr_tensor_diagonal_patch_piece_n t}) /\
    (!i j. i < s /\ j < s /\ tr_tensor_diagonal_patch_piece_leg t i = tr_tensor_diagonal_patch_piece_leg t j
           ==> i = j) /\
    (!i. i < s ==> tr_tensor_diagonal_patch_piece_G t (tr_tensor_diagonal_patch_piece_leg t i) =
                   tr_tensor_diagonal_patch_piece_leg t i) /\
    tr_tensor_diagonal_map_preconn {v | v < tr_tensor_diagonal_patch_piece_n t} (tr_tensor_diagonal_patch_piece_G t) /\
    tr_tensor_diagonal_map_disk {v | v < tr_tensor_diagonal_patch_piece_n t} (tr_tensor_diagonal_patch_piece_G t)
                (list_of_seq (tr_tensor_diagonal_patch_piece_leg t) s)`;;

let tr_tensor_diagonal_patch_piece_eval = new_definition
 `tr_tensor_diagonal_patch_piece_eval s (t:(S)tr_tensor_diagonal_patch_piece) x =
    tr_tensor_diagonal_map_partition {v | v < tr_tensor_diagonal_patch_piece_n t} (tr_tensor_diagonal_patch_piece_G t)
      (tr_tensor_diagonal_patch_piece_rule t) {i:num | i < s} (tr_tensor_diagonal_patch_piece_leg t) x`;;

let tr_tensor_diagonal_patch_piece_bounds = new_definition
 `tr_tensor_diagonal_patch_piece_bounds (t:(S)tr_tensor_diagonal_patch_piece) K M L H w <=>
    --(&L) * &w <= tr_tensor_diagonal_patch_piece_e t /\
    tr_tensor_diagonal_patch_piece_e t <= (&H + &M) * &w /\
    (!v. v < tr_tensor_diagonal_patch_piece_n t
         ==> tr_tensor_diagonal_local_rule_small (tr_tensor_diagonal_patch_piece_rule t v) (1000 * (K + 1) * w)) /\
    ((--(&L) + &M) * &w < tr_tensor_diagonal_patch_piece_e t /\ tr_tensor_diagonal_patch_piece_e t < &H * &w
     ==> !v. v < tr_tensor_diagonal_patch_piece_n t
             ==> tr_tensor_diagonal_local_rule_small (tr_tensor_diagonal_patch_piece_rule t v) (1000 * w))`;;

let tr_tensor_diagonal_patch_can_expand = new_definition
 `tr_tensor_diagonal_patch_can_expand K M L H w <=>
    !(V:num->bool) G (r:num->(num)tr_tensor_diagonal_local_rule) s leg.
      FINITE V /\ CARD V <= K /\ tr_tensor_diagonal_map V G /\
      (!v. v IN V ==> tr_tensor_diagonal_local_rule_small (r v) w) /\ 0 < s /\
      (!i. i < s ==> leg i IN tr_tensor_diagonal_dart V) /\
      (!i j. i < s /\ j < s /\ leg i = leg j ==> i = j) /\
      (!i. i < s ==> G (leg i) = leg i)
      ==> ?c (t:num->(num)tr_tensor_diagonal_patch_piece).
            c <= 2 EXP (2 * w) /\
            (!i. i < c ==> tr_tensor_diagonal_patch_piece s (t i) /\
                           tr_tensor_diagonal_patch_piece_bounds (t i) K M L H w) /\
            !x. real_of_int (tr_tensor_diagonal_map_partition V G r {i | i < s} leg x) =
                sum {i | i < c}
                    (\i. &2 zpow tr_tensor_diagonal_patch_piece_e (t i) *
                         real_of_int (tr_tensor_diagonal_patch_piece_eval s (t i) x))`;;

let tr_tensor_diagonal_patch_rule = new_definition
 `tr_tensor_diagonal_patch_rule <=>
    !K. ?M. 0 < M /\
            !L H. 2 * M < L /\ 2 * M < H
                  ==> ?W. !w. W <= w ==> tr_tensor_diagonal_patch_can_expand K M L H w`;;
