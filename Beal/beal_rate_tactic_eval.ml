(* ========================================================================= *)
(* The evaluator of boxes of the tactic BEAL_RATES_TAC: a part of            *)
(* Beal/beal_rate_tactic.ml, split off to keep that file below 1500 lines;   *)
(* Beal/beal_rate_tactic.ml loads it and documents the tactic.               *)
(*                                                                           *)
(* Every box is computed by inference: beal_rate_tactic_eval tm returns      *)
(* |- tm = v for a closed term tm made of the operations of                  *)
(* Beal/beal_rate_pair.ml (beal_rate_ladder_box_add, _box_mul, _box_inter,   *)
(* _box_home, _box_lit, ...), pairs of the constructors                      *)
(* Beal_rate_ladder_u_pos i, Beal_rate_ladder_u_zero,                        *)
(* Beal_rate_ladder_u_neg i, Beal_rate_ladder_u_any, and integer or          *)
(* natural literals; v is such a pair with integer literals, or T or F       *)
(* for the predicates beal_rate_ladder_box_le, _box_lt, _box_home_ok. It is  *)
(* a call-by-value evaluator of the definitions of Beal/beal_rate_ladder.ml  *)
(* (beal_rate_ladder_cap, _res, _plus_core, _plus_tail, _plus, _half),       *)
(* Beal/beal_rate_upper.ml and Beal/beal_rate_pair.ml: the arguments first,  *)
(* then the defining clause (a net of rewrites), conditionals by their       *)
(* condition, integer and natural arithmetic by the conversions of the       *)
(* core; 0.2 to 2 ms for an operation; the results are remembered in         *)
(* beal_rate_tactic_eval_memo.                                               *)
(*                                                                           *)
(*   beal_rate_tactic_eval : term -> thm       (with the table)              *)
(*   beal_rate_tactic_eval_raw : term -> thm   (without it)                  *)
(*   beal_rate_tactic_holds : term -> thm option  (|- p if p evaluates to T) *)
(*   beal_rate_tactic_is_u, beal_rate_tactic_is_box : term -> bool           *)
(*                                        (a bound, a box in normal form)    *)
(*                                                                           *)
(* No constant, no statement. Inputs: the definitions of                     *)
(* Beal/beal_rate_ladder.ml, Beal/beal_rate_upper.ml and                     *)
(* Beal/beal_rate_pair.ml.                                                   *)
(* Arithmetic priority: real.                                                *)
(* ========================================================================= *)

type_invention_error := false;;
needs "Beal/pbeal_prelude.ml";;
needs "Beal/beal_prelude.ml";;
needs "Beal/beal_rate.ml";;
needs "Beal/beal_rate_ladder.ml";;
needs "Beal/beal_rate_upper.ml";;
needs "Beal/beal_rate_pair.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* Part 1. Evaluation of closed box terms.                                   *)
(* ------------------------------------------------------------------------- *)

let beal_rate_tactic_eval_net =
  let ths =
   [beal_rate_ladder_cap; beal_rate_ladder_res;
    beal_rate_ladder_plus_core; beal_rate_ladder_plus_tail;
    beal_rate_ladder_plus; beal_rate_ladder_half;
    beal_rate_ladder_u_le; beal_rate_ladder_u_max; beal_rate_ladder_u_min;
    beal_rate_ladder_u_add_mixed; beal_rate_ladder_u_add;
    beal_rate_ladder_u_mul_nn; beal_rate_ladder_u_mul;
    beal_rate_ladder_u_inv; beal_rate_ladder_u_nonpos;
    beal_rate_ladder_u_negative; beal_rate_ladder_u_sqrt_u;
    beal_rate_ladder_u_sqrt_l; beal_rate_ladder_u_exp_u;
    beal_rate_ladder_u_exp_l; beal_rate_ladder_u_log_pos;
    beal_rate_ladder_u_log_u; beal_rate_ladder_u_log_l;
    beal_rate_ladder_box_any; beal_rate_ladder_box_rung;
    beal_rate_ladder_box_zero; beal_rate_ladder_box_one;
    beal_rate_ladder_box_nn; beal_rate_ladder_box_inter;
    beal_rate_ladder_box_above; beal_rate_ladder_box_below;
    beal_rate_ladder_box_le; beal_rate_ladder_box_lt;
    beal_rate_ladder_box_neg; beal_rate_ladder_box_add;
    beal_rate_ladder_box_sub; beal_rate_ladder_box_mul;
    beal_rate_ladder_box_inv; beal_rate_ladder_box_div;
    beal_rate_ladder_box_max; beal_rate_ladder_box_min;
    beal_rate_ladder_box_abs; beal_rate_ladder_box_sq;
    beal_rate_ladder_box_exp; beal_rate_ladder_box_log_nn;
    beal_rate_ladder_box_log; beal_rate_ladder_box_sqrt;
    beal_rate_ladder_box_floor; beal_rate_ladder_box_ceil;
    beal_rate_ladder_box_tiny; beal_rate_ladder_box_lit;
    beal_rate_ladder_box_home; beal_rate_ladder_box_home_ok;
    beal_rate_ladder_box_foreign; beal_rate_ladder_box_smaller;
    beal_rate_ladder_box_larger;
    FST; SND;
    TAUT `(T /\ T <=> T) /\ (T /\ F <=> F) /\ (F /\ T <=> F) /\
          (F /\ F <=> F)`] in
  itlist (net_of_thm false) (itlist (mk_rewrites false) ths []) empty_net;;

(* a bound in normal form, a box in normal form *)
let beal_rate_tactic_is_u tm =
  match tm with
    Const("Beal_rate_ladder_u_zero",_) -> true
  | Const("Beal_rate_ladder_u_any",_) -> true
  | Comb(Const("Beal_rate_ladder_u_pos",_),i) -> is_intconst i
  | Comb(Const("Beal_rate_ladder_u_neg",_),i) -> is_intconst i
  | _ -> false;;

let beal_rate_tactic_is_box tm =
  match tm with
    Comb(Comb(Const(",",_),l),u) ->
      beal_rate_tactic_is_u l && beal_rate_tactic_is_u u
  | _ -> false;;

let beal_rate_tactic_eval_raw =
  let top_rw = REWRITES_CONV beal_rate_tactic_eval_net
  and cond_t = GEN_REWRITE_CONV I [CONJUNCT1(SPEC_ALL COND_CLAUSES)]
  and cond_f = GEN_REWRITE_CONV I [CONJUNCT2(SPEC_ALL COND_CLAUSES)]
  and int_ty = `:int` in
  let builtin tm =
    match tm with
      Comb(Comb(Const(c,_),x),_) ->
       (match c with
          "int_add" -> INT_ADD_CONV tm
        | "int_sub" -> INT_SUB_CONV tm
        | "int_mul" -> INT_MUL_CONV tm
        | "int_lt" -> INT_LT_CONV tm
        | "int_le" -> INT_LE_CONV tm
        | "int_max" -> INT_MAX_CONV tm
        | "int_min" -> INT_MIN_CONV tm
        | "div" -> INT_DIV_CONV tm
        | "=" -> if type_of x = int_ty then INT_EQ_CONV tm
                 else NUM_EQ_CONV tm
        | "<=" -> NUM_LE_CONV tm
        | "<" -> NUM_LT_CONV tm
        | _ -> failwith "builtin")
    | Comb(Const(c,_),_) ->
       (match c with
          "int_neg" -> INT_NEG_CONV tm
        | "int_abs" -> INT_ABS_CONV tm
        | _ -> failwith "builtin")
    | _ -> failwith "builtin" in
  let rec ev tm =
    if is_intconst tm || is_numeral tm || beal_rate_tactic_is_u tm ||
       beal_rate_tactic_is_box tm
    then REFL tm else
    match tm with
      Comb(Comb(Comb(Const("COND",_) as cnd,c),a),b) ->
        let cth = ev c in
        let th1 = AP_THM (AP_THM (AP_TERM cnd cth) a) b in
        let tm1 = rand(concl th1) in
        (match rand(concl cth) with
           Const("T",_) -> TRANS th1 (TRANS (cond_t tm1) (ev a))
         | Const("F",_) -> TRANS th1 (TRANS (cond_f tm1) (ev b))
         | _ -> failwith "beal_rate_tactic_eval: undecided condition")
    | Comb(_,_) ->
        let f,args = strip_comb tm in
        let ths = map ev args in
        let th0 =
          if forall (fun th -> let l,r = dest_eq(concl th) in l == r) ths
          then REFL tm
          else rev_itlist (fun ath th -> MK_COMB(th,ath)) ths (REFL f) in
        let tm' = rand(concl th0) in
        if is_intconst tm' then th0 else
        (match (try Some(top_rw tm') with Failure _ -> None) with
           Some th1 -> TRANS th0 (TRANS th1 (ev(rand(concl th1))))
         | None ->
            (match (try Some(builtin tm') with Failure _ -> None) with
               Some th1 -> TRANS th0 th1
             | None -> th0))
    | Const(_,_) ->
        (match (try Some(top_rw tm) with Failure _ -> None) with
           Some th1 -> TRANS th1 (ev(rand(concl th1)))
         | None -> REFL tm)
    | _ -> REFL tm in
  ev;;

(* a hash of the whole term (the standard one looks at the top only) *)
let rec beal_rate_tactic_hash_all tm =
  match tm with
    Comb(f,x) ->
      (beal_rate_tactic_hash_all f * 65599 + beal_rate_tactic_hash_all x)
      land 0x3fffffff
  | Const("BIT0",_) -> 3
  | Const("BIT1",_) -> 5
  | Const(c,_) -> Hashtbl.hash c
  | Var(v,_) -> Hashtbl.hash v
  | Abs(_,b) -> (beal_rate_tactic_hash_all b * 31 + 7) land 0x3fffffff;;

(* the evaluations done so far (Hashtbl.reset empties it) *)
let beal_rate_tactic_eval_memo = (Hashtbl.create 4096 : (int,term * thm) Hashtbl.t);;

let beal_rate_tactic_eval =
  let tbl = beal_rate_tactic_eval_memo and t_tm = `T` and f_tm = `F` in
  fun tm ->
    let h = beal_rate_tactic_hash_all tm in
    try snd(find (fun (t,_) -> t = tm) (Hashtbl.find_all tbl h))
    with Failure _ ->
      let th = beal_rate_tactic_eval_raw tm in
      let v = rand(concl th) in
      if not(beal_rate_tactic_is_box v || v = t_tm || v = f_tm) then
        failwith ("beal_rate_tactic_eval: no normal form of " ^
                  string_of_term tm)
      else
       ((if Hashtbl.length tbl > 200000 then Hashtbl.reset tbl else ());
        Hashtbl.add tbl h (tm,th); th);;

(* |- tm if the closed predicate tm evaluates to T *)
let beal_rate_tactic_holds tm =
  let th = beal_rate_tactic_eval tm in
  match rand(concl th) with
    Const("T",_) -> Some(EQT_ELIM th)
  | _ -> None;;

type_invention_error := false;;
