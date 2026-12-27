(* ------------------------------------------------------------------------- *)
(* The crossing rule: asymptotic resolution of a pair of crossing wires into *)
(* non-crossing wires, up to modular and absolute error                      *)
(* (tr_tensor_diagonal_crossing_rule). Its failure is no proposition of its  *)
(* own, but the statement ~tr_tensor_diagonal_crossing_rule of               *)
(* RH_PRICE_HEIGHT_NO_CROSSING (Tensor/rh_price_tensor_height.ml).           *)
(*                                                                           *)
(* Encoding:                                                                 *)
(* - The labels of width w (tr_tensor_diagonal_crossing_label w) are the     *)
(*   numbers below 2 EXP w; tables are functions num->num->num->int,         *)
(*   relevant on labels.                                                     *)
(* - A term is a record (u, v, t1, t2, t3, t4, e) with the width condition   *)
(*   u + v <= w as validity predicate tr_tensor_diagonal_crossing_term w t.  *)
(* - A family of r terms is a function on the numbers below r; the           *)
(*   condition for all sufficiently large w is an explicit threshold         *)
(*   (?W. !w. W <= w ==> ..).                                                *)
(* Arithmetic priority: prioritize_num.                                      *)
(* ------------------------------------------------------------------------- *)

type_invention_error := false;;
needs "Tensor/lib_prelude.ml";;
prioritize_real();;
prioritize_complex();;
prioritize_num();;
type_invention_error := true;;

let tr_tensor_diagonal_crossing_label = new_definition
 `tr_tensor_diagonal_crossing_label w = {x:num | x < 2 EXP w}`;;

let tr_tensor_diagonal_crossing_term_INDUCT,tr_tensor_diagonal_crossing_term_RECURSION = define_type
 "tr_tensor_diagonal_crossing_term =
    tr_tensor_diagonal_crossing_mk_term num num (num->num->num->int)
      (num->num->num->int) (num->num->num->int) (num->num->num->int) int";;

let tr_tensor_diagonal_crossing_term_u = define
 `tr_tensor_diagonal_crossing_term_u (tr_tensor_diagonal_crossing_mk_term u v t1 t2 t3 t4 e) = u`;;

let tr_tensor_diagonal_crossing_term_v = define
 `tr_tensor_diagonal_crossing_term_v (tr_tensor_diagonal_crossing_mk_term u v t1 t2 t3 t4 e) = v`;;

let tr_tensor_diagonal_crossing_term_t1 = define
 `tr_tensor_diagonal_crossing_term_t1 (tr_tensor_diagonal_crossing_mk_term u v t1 t2 t3 t4 e) = t1`;;

let tr_tensor_diagonal_crossing_term_t2 = define
 `tr_tensor_diagonal_crossing_term_t2 (tr_tensor_diagonal_crossing_mk_term u v t1 t2 t3 t4 e) = t2`;;

let tr_tensor_diagonal_crossing_term_t3 = define
 `tr_tensor_diagonal_crossing_term_t3 (tr_tensor_diagonal_crossing_mk_term u v t1 t2 t3 t4 e) = t3`;;

let tr_tensor_diagonal_crossing_term_t4 = define
 `tr_tensor_diagonal_crossing_term_t4 (tr_tensor_diagonal_crossing_mk_term u v t1 t2 t3 t4 e) = t4`;;

let tr_tensor_diagonal_crossing_term_e = define
 `tr_tensor_diagonal_crossing_term_e (tr_tensor_diagonal_crossing_mk_term u v t1 t2 t3 t4 e) = e`;;

let tr_tensor_diagonal_crossing_term = new_definition
 `tr_tensor_diagonal_crossing_term w t <=> tr_tensor_diagonal_crossing_term_u t + tr_tensor_diagonal_crossing_term_v t <= w`;;

let tr_tensor_diagonal_crossing_term_contract = new_definition
 `tr_tensor_diagonal_crossing_term_contract t x1 x2 x3 x4 =
    isum (tr_tensor_diagonal_crossing_label (tr_tensor_diagonal_crossing_term_u t)) (\i.
    isum (tr_tensor_diagonal_crossing_label (tr_tensor_diagonal_crossing_term_u t)) (\j.
    isum (tr_tensor_diagonal_crossing_label (tr_tensor_diagonal_crossing_term_v t)) (\a.
    isum (tr_tensor_diagonal_crossing_label (tr_tensor_diagonal_crossing_term_v t)) (\b.
      tr_tensor_diagonal_crossing_term_t1 t x1 i b * tr_tensor_diagonal_crossing_term_t2 t x2 i a *
      tr_tensor_diagonal_crossing_term_t3 t x3 j a * tr_tensor_diagonal_crossing_term_t4 t x4 j b))))`;;

let tr_tensor_diagonal_crossing_term_small = new_definition
 `tr_tensor_diagonal_crossing_term_small w t C <=>
    abs (tr_tensor_diagonal_crossing_term_e t) <= &(C * w) /\
    (!x i a. x IN tr_tensor_diagonal_crossing_label w /\ i IN tr_tensor_diagonal_crossing_label (tr_tensor_diagonal_crossing_term_u t) /\
             a IN tr_tensor_diagonal_crossing_label (tr_tensor_diagonal_crossing_term_v t)
             ==> abs (tr_tensor_diagonal_crossing_term_t1 t x i a) <= &2 pow (C * w) /\
                 abs (tr_tensor_diagonal_crossing_term_t2 t x i a) <= &2 pow (C * w) /\
                 abs (tr_tensor_diagonal_crossing_term_t3 t x i a) <= &2 pow (C * w) /\
                 abs (tr_tensor_diagonal_crossing_term_t4 t x i a) <= &2 pow (C * w))`;;

let tr_tensor_diagonal_crossing_rule = new_definition
 `tr_tensor_diagonal_crossing_rule <=>
    !A D. 0 < D
          ==> ?C W. !w. W <= w
              ==> ?r t. r <= 2 EXP (w DIV D) /\
                        (!i. i < r ==> tr_tensor_diagonal_crossing_term w (t i) /\
                                       tr_tensor_diagonal_crossing_term_small w (t i) C) /\
                        !x1 x2 x3 x4.
                          x1 IN tr_tensor_diagonal_crossing_label w /\ x2 IN tr_tensor_diagonal_crossing_label w /\
                          x3 IN tr_tensor_diagonal_crossing_label w /\ x4 IN tr_tensor_diagonal_crossing_label w
                          ==> ?z:int.
                                abs ((if x1 = x3 /\ x2 = x4 then &1 else &0) -
                                     sum {i | i < r}
                                       (\i. &2 zpow tr_tensor_diagonal_crossing_term_e (t i) *
                                            real_of_int
                                              (tr_tensor_diagonal_crossing_term_contract (t i)
                                                 x1 x2 x3 x4)) -
                                     &2 pow (A * w) * real_of_int z)
                                <= inv (&2 pow (A * w))`;;
