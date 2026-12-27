(* ========================================================================= *)
(* COMPUTATION support (OCaml functions; the theorems proved here are small  *)
(* lemmas on integer literals and the straight-line programs of the forms).  *)
(*                                                                           *)
(* Beal's conjecture, signature (3,4,7): tools for the certificate check     *)
(* (Beal/beal_klein_verify.ml).                                              *)
(*                                                                           *)
(* - integer literals and their arithmetic by inference from NUM_ADD_CONV    *)
(*   and NUM_MULT_CONV, with tables for small operands (beal_kv_mul, _add,   *)
(*   _sub, _neg, _pow), reduction modulo a literal (beal_kv_reduce);         *)
(* - compiled evaluation of expressions (beal_kv_compile, beal_kv_eval);     *)
(* - straight-line programs: a theorem h1 ==> ... ==> hk ==> c whose         *)
(*   hypotheses define intermediate values one after the other, exactly or   *)
(*   modulo n; beal_kv_mk_slp, beal_kv_run_slp evaluate one on literals with *)
(*   every subterm computed once; beal_kv_modular derives the form modulo n  *)
(*   of an exact program; beal_kv_symbolic_gen runs one on polynomials;      *)
(* - the programs of the values q, h, t9 of a tensor at a vector:            *)
(*   BEAL_KLEIN_VERIFY_Q_VAL, _H_VAL, _T9_VAL (exact) and _Q_MOD, _H_MOD,    *)
(*   _T9_MOD (modulo n, after reduction of the entries of the tensor). The   *)
(*   value t9 costs 90 multiplications (30 for the third order contractions  *)
(*   with the vector, 18 for the matrix M, 12 for its adjugate, 18 for the   *)
(*   vector g3, 12 for the final quadratic form) instead of 232.             *)
(* OCaml values are beal_kv_... . Priority: int.                             *)
(* ========================================================================= *)
(* Pruned for this repository: 126 of the 129 phrases of this file are kept. *)

needs "Beal/beal_klein_verify_lemmas.ml";;

prioritize_num();;
prioritize_int();;

(* ------------------------------------------------------------------------- *)
(* Part 1: integer literals and their arithmetic by inference from the       *)
(* NUM_ conversions (no term nets), with tables for small operands.          *)
(* ------------------------------------------------------------------------- *)

let beal_kv_fail s = failwith ("beal_klein_verify: " ^ s);;

let beal_kv_int_ty = `:int` and beal_kv_num_ty = `:num`;;
let beal_kv_cast_tm = `int_of_num` and beal_kv_neg_tm = `int_neg`;;
let beal_kv_mul_tm = `int_mul` and beal_kv_add_tm = `int_add`
and beal_kv_sub_tm = `int_sub` and beal_kv_pow_tm = `int_pow`;;
let beal_kv_nmul_tm = `( * ):num->num->num`
and beal_kv_nadd_tm = `(+):num->num->num`
and beal_kv_nlt_tm = `(<):num->num->bool`
and beal_kv_nle_tm = `(<=):num->num->bool`;;

let beal_kv_n0 = Num.num_of_int 0 and beal_kv_n1 = Num.num_of_int 1
and beal_kv_n2 = Num.num_of_int 2;;

(* the literal of an integer: &n or -- &n *)

let beal_kv_lit (v:num) : term =
  if v </ beal_kv_n0 then
    mk_comb(beal_kv_neg_tm,mk_comb(beal_kv_cast_tm,mk_numeral(minus_num v)))
  else mk_comb(beal_kv_cast_tm,mk_numeral v);;

let beal_kv_ilit (i:int) : term = beal_kv_lit (Num.num_of_int i);;

let beal_kv_is_lit tm =
  match tm with
    Comb(Const("int_of_num",_),Comb(Const("NUMERAL",_),_)) -> true
  | Comb(Const("int_neg",_),
         Comb(Const("int_of_num",_),Comb(Const("NUMERAL",_),_))) -> true
  | _ -> false;;

let beal_kv_dest_lit tm : num =
  match tm with
    Comb(Const("int_of_num",_),n) -> dest_numeral n
  | Comb(Const("int_neg",_),Comb(Const("int_of_num",_),n)) ->
      minus_num(dest_numeral n)
  | _ -> beal_kv_fail "beal_kv_dest_lit";;

(* the numeral under the cast of a literal *)

let beal_kv_nat tm =
  match tm with
    Comb(Const("int_neg",_),Comb(_,n)) -> n
  | Comb(_,n) -> n
  | _ -> beal_kv_fail "beal_kv_nat";;

let beal_kv_zero_tm = beal_kv_ilit 0 and beal_kv_one_tm = beal_kv_ilit 1;;

let beal_kv_vm = `m:num` and beal_kv_vn = `n:num` and beal_kv_vp = `p:num`
and beal_kv_vx = `x:int` and beal_kv_vy = `y:int` and beal_kv_vz = `z:int`;;

let BEAL_KLEIN_VERIFY_IMUL = prove
 (`(!m n p. m * n = p ==> &m * &n:int = &p) /\
   (!m n p. m * n = p ==> -- &m * &n:int = -- &p) /\
   (!m n p. m * n = p ==> &m * -- &n:int = -- &p) /\
   (!m n p. m * n = p ==> -- &m * -- &n:int = &p) /\
   (!x:int. &0 * x = &0) /\ (!x:int. x * &0 = &0) /\
   (!x:int. &1 * x = x) /\ (!x:int. x * &1 = x)`,
  ASM_SMT_TAC[INT_OF_NUM_MUL]);;

let BEAL_KLEIN_VERIFY_IADD = prove
 (`(!m n p. m + n = p ==> &m + &n:int = &p) /\
   (!m n p. m + n = p ==> -- &m + -- &n:int = -- &p) /\
   (!m n p. n + p = m ==> &m + -- &n:int = &p) /\
   (!m n p. m + p = n ==> &m + -- &n:int = -- &p) /\
   (!m n p. m + p = n ==> -- &m + &n:int = &p) /\
   (!m n p. n + p = m ==> -- &m + &n:int = -- &p) /\
   (!x:int. &0 + x = x) /\ (!x:int. x + &0 = x)`,
  ASM_SMT_TAC[]);;

let BEAL_KLEIN_VERIFY_ISUB = prove
 (`(!x n z:int. x + -- &n = z ==> x - &n = z) /\
   (!x n z:int. x + &n = z ==> x - -- &n = z) /\
   (!x:int. x - &0 = x)`,
  ASM_SMT_TAC[]);;

let BEAL_KLEIN_VERIFY_INEG = prove
 (`(!n. -- (-- &n):int = &n) /\ (--(&0):int = &0)`,
  REWRITE_TAC[INT_NEG_NEG; INT_NEG_0]);;

(* comparison and subtraction of raw numerals (terms under NUMERAL) are done *)
(* on the values                                                             *)

let beal_kv_nmul m n = NUM_MULT_CONV (mk_comb(mk_comb(beal_kv_nmul_tm,m),n));;
let beal_kv_nadd m n = NUM_ADD_CONV (mk_comb(mk_comb(beal_kv_nadd_tm,m),n));;

(* A value: the integer and its literal term.                                *)

type beal_kv_val = { kv_n : num; kv_t : term };;

let beal_kv_val (v:num) = { kv_n = v; kv_t = beal_kv_lit v };;
let beal_kv_ival (i:int) = beal_kv_val (Num.num_of_int i);;
let beal_kv_val_of_term tm = { kv_n = beal_kv_dest_lit tm; kv_t = tm };;
let beal_kv_vzero = beal_kv_ival 0 and beal_kv_vone = beal_kv_ival 1;;

let beal_kv_small_bound = Num.num_of_int 4096;;
let beal_kv_is_small (v:num) =
  v </ beal_kv_small_bound && v >/ minus_num beal_kv_small_bound;;

let beal_kv_mul_table : (int,thm * beal_kv_val) Hashtbl.t = Hashtbl.create 100000;;
let beal_kv_add_table : (int,thm * beal_kv_val) Hashtbl.t = Hashtbl.create 100000;;
let beal_kv_sub_table : (int,thm * beal_kv_val) Hashtbl.t = Hashtbl.create 100000;;

(* counters of the operations on large operands (for the report) *)

let beal_kv_count_mul = ref 0 and beal_kv_count_add = ref 0;;

(* optional statistics of the multiplications: the largest operand and the   *)
(* sum of the products of the lengths of the operands (in bits)              *)

let beal_kv_stats = ref false;;
let beal_kv_stat_max = ref 0 and beal_kv_stat_sum = ref 0.0;;

let beal_kv_bits (v:num) : int =
  let rec go v k = if v =/ beal_kv_n0 then k
                   else go (quo_num v beal_kv_n2) (k + 1) in
  go (abs_num v) 0;;

let beal_kv_stat (a:num) (b:num) : unit =
  let x = beal_kv_bits a and y = beal_kv_bits b in
  if x > !beal_kv_stat_max then beal_kv_stat_max := x;
  if y > !beal_kv_stat_max then beal_kv_stat_max := y;
  beal_kv_stat_sum := !beal_kv_stat_sum +. float_of_int (x * y);;

(* |- a * b = c for literals *)

let beal_kv_mul_raw =
  let ths = map SPEC_ALL (CONJUNCTS BEAL_KLEIN_VERIFY_IMUL) in
  let pp = el 0 ths and np = el 1 ths and pn = el 2 ths and nn = el 3 ths
  and zl = el 4 ths and zr = el 5 ths and ol = el 6 ths and orr = el 7 ths in
  fun (a:beal_kv_val) (b:beal_kv_val) ->
    let sa = Num.sign_num a.kv_n and sb = Num.sign_num b.kv_n in
    if sa = 0 then (INST [b.kv_t,beal_kv_vx] zl,beal_kv_vzero) else
    if sb = 0 then (INST [a.kv_t,beal_kv_vx] zr,beal_kv_vzero) else
    if a.kv_n =/ beal_kv_n1 then (INST [b.kv_t,beal_kv_vx] ol,b) else
    if b.kv_n =/ beal_kv_n1 then (INST [a.kv_t,beal_kv_vx] orr,a) else
    let n1 = beal_kv_nat a.kv_t and n2 = beal_kv_nat b.kv_t in
    let th0 = (incr beal_kv_count_mul;
               if !beal_kv_stats then beal_kv_stat a.kv_n b.kv_n;
               beal_kv_nmul n1 n2) in
    let n3 = rand(concl th0) in
    let lem = if sa < 0 then (if sb < 0 then nn else np)
              else (if sb < 0 then pn else pp) in
    let th = MP (INST [n1,beal_kv_vm; n2,beal_kv_vn; n3,beal_kv_vp] lem) th0 in
    (th,{ kv_n = a.kv_n */ b.kv_n; kv_t = rand(concl th) });;

let beal_kv_mul (a:beal_kv_val) (b:beal_kv_val) =
  if beal_kv_is_small a.kv_n && beal_kv_is_small b.kv_n then
    let key = (Num.int_of_num a.kv_n + 4096) * 8192 +
              (Num.int_of_num b.kv_n + 4096) in
    try Hashtbl.find beal_kv_mul_table key with Not_found ->
      let r = beal_kv_mul_raw a b in
      Hashtbl.add beal_kv_mul_table key r; r
  else beal_kv_mul_raw a b;;

(* |- a + b = c for literals *)

let beal_kv_add_raw =
  let ths = map SPEC_ALL (CONJUNCTS BEAL_KLEIN_VERIFY_IADD) in
  let pp = el 0 ths and nn = el 1 ths and pn_p = el 2 ths
  and pn_n = el 3 ths and np_p = el 4 ths and np_n = el 5 ths
  and zl = el 6 ths and zr = el 7 ths in
  fun (a:beal_kv_val) (b:beal_kv_val) ->
    let sa = Num.sign_num a.kv_n and sb = Num.sign_num b.kv_n in
    if sa = 0 then (INST [b.kv_t,beal_kv_vx] zl,b) else
    if sb = 0 then (INST [a.kv_t,beal_kv_vx] zr,a) else
    let n1 = beal_kv_nat a.kv_t and n2 = beal_kv_nat b.kv_t in
    incr beal_kv_count_add;
    if sa = sb then
      let th0 = beal_kv_nadd n1 n2 in
      let n3 = rand(concl th0) in
      let th = MP (INST [n1,beal_kv_vm; n2,beal_kv_vn; n3,beal_kv_vp]
                        (if sa < 0 then nn else pp)) th0 in
      (th,{ kv_n = a.kv_n +/ b.kv_n; kv_t = rand(concl th) })
    else
      let c = a.kv_n +/ b.kv_n in
      let ac = abs_num c in
      let np = mk_numeral ac in
      let sc = Num.sign_num c in
      let th =
        if sa > 0 then
          (* &m + -- &n *)
          if sc >= 0 then
            MP (INST [n1,beal_kv_vm; n2,beal_kv_vn; np,beal_kv_vp] pn_p)
               (beal_kv_nadd n2 np)
          else
            MP (INST [n1,beal_kv_vm; n2,beal_kv_vn; np,beal_kv_vp] pn_n)
               (beal_kv_nadd n1 np)
        else
          (* -- &m + &n *)
          if sc >= 0 then
            MP (INST [n1,beal_kv_vm; n2,beal_kv_vn; np,beal_kv_vp] np_p)
               (beal_kv_nadd n1 np)
          else
            MP (INST [n1,beal_kv_vm; n2,beal_kv_vn; np,beal_kv_vp] np_n)
               (beal_kv_nadd n2 np) in
      (th,{ kv_n = c; kv_t = rand(concl th) });;

let beal_kv_add (a:beal_kv_val) (b:beal_kv_val) =
  if beal_kv_is_small a.kv_n && beal_kv_is_small b.kv_n then
    let key = (Num.int_of_num a.kv_n + 4096) * 8192 +
              (Num.int_of_num b.kv_n + 4096) in
    try Hashtbl.find beal_kv_add_table key with Not_found ->
      let r = beal_kv_add_raw a b in
      Hashtbl.add beal_kv_add_table key r; r
  else beal_kv_add_raw a b;;

(* the value of the negation of a literal (its literal is --a up to the      *)
(* double negation), and |- --a = b                                          *)

let beal_kv_negval (a:beal_kv_val) = beal_kv_val (minus_num a.kv_n);;

let beal_kv_neg =
  let ths = CONJUNCTS BEAL_KLEIN_VERIFY_INEG in
  let nn = SPEC_ALL (el 0 ths) and z = el 1 ths in
  fun (a:beal_kv_val) ->
    let s = Num.sign_num a.kv_n in
    if s = 0 then (z,a) else
    if s > 0 then
      let t = mk_comb(beal_kv_neg_tm,a.kv_t) in
      (REFL t,{ kv_n = minus_num a.kv_n; kv_t = t })
    else
      let n = beal_kv_nat a.kv_t in
      let th = INST [n,beal_kv_vn] nn in
      (th,{ kv_n = minus_num a.kv_n; kv_t = rand(concl th) });;

(* |- a - b = c for literals *)

let beal_kv_sub_raw =
  let ths = map SPEC_ALL (CONJUNCTS BEAL_KLEIN_VERIFY_ISUB) in
  let sp = el 0 ths and sn = el 1 ths and sz = el 2 ths in
  fun (a:beal_kv_val) (b:beal_kv_val) ->
    let sb = Num.sign_num b.kv_n in
    if sb = 0 then (INST [a.kv_t,beal_kv_vx] sz,a) else
    let nb = beal_kv_negval b in
    let (th0,c) = beal_kv_add a nb in
    let n2 = beal_kv_nat b.kv_t in
    let th = MP (INST [a.kv_t,beal_kv_vx; n2,beal_kv_vn; c.kv_t,beal_kv_vz]
                      (if sb < 0 then sn else sp)) th0 in
    (th,c);;

let beal_kv_sub (a:beal_kv_val) (b:beal_kv_val) =
  if beal_kv_is_small a.kv_n && beal_kv_is_small b.kv_n then
    let key = (Num.int_of_num a.kv_n + 4096) * 8192 +
              (Num.int_of_num b.kv_n + 4096) in
    try Hashtbl.find beal_kv_sub_table key with Not_found ->
      let r = beal_kv_sub_raw a b in
      Hashtbl.add beal_kv_sub_table key r; r
  else beal_kv_sub_raw a b;;

(* powers x pow k of a literal with a numeral exponent, by repeated          *)
(* multiplication: tables of |- x pow k = x pow (k - 1) * x                  *)

let beal_kv_pow_max = 40;;

let beal_kv_pow_step_TH0 = prove(`!x:int. x pow 0 = &1`,REWRITE_TAC[INT_POW]);;

let beal_kv_pow_step_TH1 = prove(`!x:int. x pow 1 = x`,REWRITE_TAC[INT_POW_1]);;

let beal_kv_pow_step =
  Array.init (beal_kv_pow_max + 1) (fun k ->
    if k = 0 then SPEC_ALL beal_kv_pow_step_TH0 else if k = 1 then SPEC_ALL beal_kv_pow_step_TH1
      else
    let tm = mk_eq(mk_comb(mk_comb(beal_kv_pow_tm,beal_kv_vx),
                           mk_small_numeral k),
                   mk_comb(mk_comb(beal_kv_mul_tm,
                     mk_comb(mk_comb(beal_kv_pow_tm,beal_kv_vx),
                             mk_small_numeral (k - 1))),beal_kv_vx)) in
    prove(tm,
      GEN_REWRITE_TAC (LAND_CONV o RAND_CONV) [ARITH_RULE `n = SUC(n - 1) <=> ~(n = 0)`
        |> fun th -> EQ_MP (SYM (SPEC (mk_small_numeral k) (GEN `n:num` th)))
                           (EQT_ELIM(NUM_REDUCE_CONV
                              (mk_neg(mk_eq(mk_small_numeral k,`0`)))))] THEN
      REWRITE_TAC[INT_POW] THEN CONV_TAC(ONCE_DEPTH_CONV NUM_SUB_CONV) THEN
      REWRITE_TAC[INT_MUL_SYM]));;

(* |- a pow k = c for a literal a and 0 <= k <= beal_kv_pow_max *)

let rec beal_kv_pow (a:beal_kv_val) (k:int) =
  if k = 0 then (INST [a.kv_t,beal_kv_vx] beal_kv_pow_step.(0),beal_kv_vone)
  else if k = 1 then (INST [a.kv_t,beal_kv_vx] beal_kv_pow_step.(1),a) else
  let (th1,b) = beal_kv_pow a (k - 1) in
  let (th2,c) = beal_kv_mul b a in
  let th0 = INST [a.kv_t,beal_kv_vx] beal_kv_pow_step.(k) in
  (* th0: a pow k = a pow (k-1) * a;  th1: a pow (k-1) = b;  th2: b * a = c *)
  let th3 = AP_THM (AP_TERM beal_kv_mul_tm th1) a.kv_t in
  (TRANS th0 (TRANS th3 th2),c);;

(* ------------------------------------------------------------------------- *)
(* Part 2: evaluation of closed expressions, reduction modulo a literal,     *)
(* straight-line programs (lemmas whose hypotheses define intermediate       *)
(* values one after the other).                                              *)
(* ------------------------------------------------------------------------- *)

let BEAL_KLEIN_VERIFY_REDUCE = prove
 (`(!x n k r:int. x = n * k + r ==> (x == r) (mod n)) /\
   (!x n:int. (x == x) (mod n)) /\
   (!e l r n:int. e = l /\ (l == r) (mod n) ==> (e == r) (mod n))`,
  REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  REPEAT(POP_ASSUM MP_TAC) THEN CONV_TAC INTEGER_RULE);;

(* |- (a == r) (mod n) with 0 <= r < n, for literals a and n > 0 *)

let beal_kv_reduce =
  let ths = CONJUNCTS BEAL_KLEIN_VERIFY_REDUCE in
  let red = SPEC_ALL (el 0 ths) and refl = SPEC_ALL (el 1 ths) in
  let vk = `k:int` and vr = `r:int` and vni = `n:int` in
  fun (a:beal_kv_val) (n:beal_kv_val) ->
    if Num.sign_num a.kv_n >= 0 && a.kv_n </ n.kv_n then
      (INST [a.kv_t,beal_kv_vx; n.kv_t,vni] refl,a)
    else
      let r = mod_num a.kv_n n.kv_n in
      let k = quo_num (a.kv_n -/ r) n.kv_n in
      let kv = beal_kv_val k and rv = beal_kv_val r in
      let (th1,p) = beal_kv_mul n kv in
      let (th2,_) = beal_kv_add p rv in
      let th3 = TRANS (AP_THM (AP_TERM beal_kv_add_tm th1) rv.kv_t) th2 in
      (MP (INST [a.kv_t,beal_kv_vx; n.kv_t,vni; kv.kv_t,vk; rv.kv_t,vr] red)
          (SYM th3),rv);;

(* Compilation of an expression over variables (given by an index function)  *)
(* into a function from environments to |- e[env] = literal.                 *)

type beal_kv_env = (thm * beal_kv_val) array;;

let beal_kv_small_pow : (int,thm * beal_kv_val) Hashtbl.t = Hashtbl.create 1000;;

let beal_kv_pow_cached (a:beal_kv_val) (k:int) =
  if beal_kv_is_small a.kv_n then
    let key = (Num.int_of_num a.kv_n + 4096) * 64 + k in
    try Hashtbl.find beal_kv_small_pow key with Not_found ->
      let r = beal_kv_pow a k in Hashtbl.add beal_kv_small_pow key r; r
  else beal_kv_pow a k;;

let rec beal_kv_compile (index:term -> int) (tm:term)
    : beal_kv_env -> thm * beal_kv_val =
  if beal_kv_is_lit tm then
    let r = (REFL tm,beal_kv_val_of_term tm) in (fun env -> r)
  else match tm with
    Var(_,_) -> let i = index tm in (fun env -> Array.get env i)
  | Comb(Comb(Const("int_pow",_) as op,a),k) ->
      let ca = beal_kv_compile index a in
      let ki = Num.int_of_num (dest_numeral k) in
      let leaf = is_var a || beal_kv_is_lit a in
      (fun env ->
         let (tha,va) = ca env in
         let (thp,vp) = beal_kv_pow_cached va ki in
         if leaf then (thp,vp)
         else (TRANS (AP_THM (AP_TERM op tha) k) thp,vp))
  | Comb(Comb(Const(name,_) as op,a),b) ->
      let atom =
        if name = "int_mul" then beal_kv_mul
        else if name = "int_add" then beal_kv_add
        else if name = "int_sub" then beal_kv_sub
        else beal_kv_fail ("beal_kv_compile: " ^ name) in
      let ca = beal_kv_compile index a and cb = beal_kv_compile index b in
      let la = is_var a || beal_kv_is_lit a
      and lb = is_var b || beal_kv_is_lit b in
      if la && lb then
        (fun env ->
           let (_,va) = ca env and (_,vb) = cb env in atom va vb)
      else if la then
        (fun env ->
           let (_,va) = ca env and (thb,vb) = cb env in
           let (thc,vc) = atom va vb in
           (TRANS (AP_TERM (mk_comb(op,va.kv_t)) thb) thc,vc))
      else if lb then
        (fun env ->
           let (tha,va) = ca env and (_,vb) = cb env in
           let (thc,vc) = atom va vb in
           (TRANS (AP_THM (AP_TERM op tha) vb.kv_t) thc,vc))
      else
        (fun env ->
           let (tha,va) = ca env and (thb,vb) = cb env in
           let (thc,vc) = atom va vb in
           (TRANS (MK_COMB(AP_TERM op tha,thb)) thc,vc))
  | Comb(Const("int_neg",_) as op,a) ->
      let ca = beal_kv_compile index a in
      (fun env ->
         let (tha,va) = ca env in
         let (thc,vc) = beal_kv_neg va in
         (TRANS (AP_TERM op tha) thc,vc))
  | _ -> beal_kv_fail ("beal_kv_compile: " ^ string_of_term tm);;

(* |- tm = literal for a closed expression (not compiled) *)

let beal_kv_eval (tm:term) : thm * beal_kv_val =
  beal_kv_compile (fun _ -> beal_kv_fail "beal_kv_eval: variable") tm [||];;

(* Straight-line programs. The theorem has the form                          *)
(*    h1 ==> h2 ==> ... ==> hk ==> c                                         *)
(* where the hypothesis hi is  ei = vi  (kind 0),  (ei == vi) (mod n)        *)
(* (kind 1) or  ei = &2 * vi  (kind 2), vi a variable that does not occur    *)
(* in h1 ... h(i-1), and ei is an expression in the input variables and in   *)
(* v1 ... v(i-1).                                                            *)

type beal_kv_slp =
 { slp_thm : thm;
   slp_vars : term array;                       (* all variables, by index *)
   slp_ninputs : int;                           (* the first ones are inputs *)
   slp_modulus : int;                           (* index of n, or -1 *)
   slp_steps : (int * int * (beal_kv_env -> thm * beal_kv_val)) array };;
                                                (* kind, index of vi, ei *)

let beal_kv_dest_cong tm =
  match tm with
    Comb(Comb(Comb(Const("==",_),e),v),Comb(Const("int_mod",_),n)) -> (e,v,n)
  | _ -> failwith "beal_kv_dest_cong";;

let beal_kv_two_tm = beal_kv_ilit 2;;

let beal_kv_mk_slp (inputs:term list) (th:thm) : beal_kv_slp =
  let rec hyps tm acc =
    if is_imp tm then let (a,b) = dest_imp tm in hyps b (a::acc)
    else rev acc in
  let hs = hyps (concl th) [] in
  let step h =
    if is_eq h then
      let (e,r) = dest_eq h in
      if is_var r then (0,e,r,[])
      else (match r with
              Comb(Comb(Const("int_mul",_),two),v)
                when two = beal_kv_two_tm && is_var v -> (2,e,v,[])
            | _ -> beal_kv_fail "beal_kv_mk_slp: hypothesis")
    else
      let (e,v,n) = beal_kv_dest_cong h in (1,e,v,[n]) in
  let sts = map step hs in
  let moduli = setify (flat (map (fun (_,_,_,l) -> l) sts)) in
  let modv = match moduli with
      [] -> [] | [n] -> [n] | _ -> beal_kv_fail "beal_kv_mk_slp: moduli" in
  let inputs' = inputs @ subtract modv inputs in
  let outs = map (fun (_,_,v,_) -> v) sts in
  let vars = Array.of_list (inputs' @ outs) in
  let index v =
    let rec go i = if i >= Array.length vars then
                     beal_kv_fail ("beal_kv_mk_slp: variable " ^ string_of_term v)
                   else if Array.get vars i = v then i else go (i + 1) in
    go 0 in
  { slp_thm = th;
    slp_vars = vars;
    slp_ninputs = length inputs';
    slp_modulus = (match modv with [n] -> index n | _ -> -1);
    slp_steps = Array.of_list (map (fun (k,e,v,_) ->
                    (k,index v,beal_kv_compile index e)) sts) };;

(* Run: the values of the inputs (and of the modulus, last, if it is not an  *)
(* input) are given; the first hypotheses may be given as theorems with the  *)
(* values of their variables (a prefix computed earlier with the same        *)
(* inputs). Returns the instance of the conclusion, the environment and the  *)
(* proved hypotheses.                                                        *)

(* from |- e = l (l a literal with value v): |- (e == r) (mod n), r reduced   *)

let beal_kv_cong_eq =
  let ths = CONJUNCTS BEAL_KLEIN_VERIFY_REDUCE in
  let ceq = SPEC_ALL (el 2 ths) in
  let ve = `e:int` and vl = `l:int` and vr = `r:int` and vni = `n:int` in
  fun (th:thm) (v:beal_kv_val) (modulus:beal_kv_val) ->
    let (thr,r) = beal_kv_reduce v modulus in
    let e = lhand(concl th) in
    (MP (INST [e,ve; v.kv_t,vl; r.kv_t,vr; modulus.kv_t,vni] ceq)
        (CONJ th thr),r);;

let beal_kv_run_slp (slp:beal_kv_slp) (inputs:beal_kv_val list)
    (given:(thm * beal_kv_val) list) =
  let nv = Array.length slp.slp_vars in
  let env : beal_kv_env = Array.make nv (TRUTH,beal_kv_vzero) in
  List.iteri (fun i v -> Array.set env i (REFL v.kv_t,v)) inputs;
  let nsteps = Array.length slp.slp_steps in
  let hyp = Array.make nsteps TRUTH in
  let ngiven = length given in
  List.iteri (fun i (th,v) ->
    let (_,j,_) = Array.get slp.slp_steps i in
    Array.set hyp i th; Array.set env j (REFL v.kv_t,v)) given;
  let modulus = if slp.slp_modulus >= 0 then snd(Array.get env slp.slp_modulus)
                else beal_kv_vzero in
  for i = ngiven to nsteps - 1 do
    let (kind,j,f) = Array.get slp.slp_steps i in
    let (th,v) = f env in
    if kind = 0 then
      (Array.set hyp i th; Array.set env j (REFL v.kv_t,v))
    else if kind = 1 then
      let (th',r) = beal_kv_cong_eq th v modulus in
      (Array.set hyp i th'; Array.set env j (REFL r.kv_t,r))
    else
      let h = quo_num v.kv_n beal_kv_n2 in
      let hv = beal_kv_val h in
      let (thm2,v') = beal_kv_mul (beal_kv_val beal_kv_n2) hv in
      if not (v'.kv_n =/ v.kv_n) then beal_kv_fail "beal_kv_run_slp: odd" else
      (Array.set hyp i (TRANS th (SYM thm2));
       Array.set env j (REFL hv.kv_t,hv))
  done;
  let inst = Array.to_list (Array.mapi (fun i v ->
               ((snd(Array.get env i)).kv_t,v)) slp.slp_vars) in
  let th0 = INST inst slp.slp_thm in
  let res = Array.fold_left MP th0 hyp in
  (res,env,hyp);;

(* ------------------------------------------------------------------------- *)
(* Part 3: the straight-line programs of the values q, h, t9 of a tensor at  *)
(* a vector, of the pull-back of a tensor, and their forms modulo n.         *)
(* ------------------------------------------------------------------------- *)

(* From |- obj = struct(e1,...,ek) and variables v1,...,vk:                  *)
(* e1 = v1, ..., ek = vk |- obj = struct(v1,...,vk)                          *)

let beal_kv_abstract (pairs:(term * term) list) (th:thm) : thm =
  let eqs = map (fun (e,v) -> ASSUME (mk_eq(e,v))) pairs in
  CONV_RULE (RAND_CONV (PURE_REWRITE_CONV eqs)) th;;

let beal_kv_ivars (names:string list) = map (fun s -> mk_var(s,beal_kv_int_ty)) names;;

let beal_kv_form_names =
  ["xxxx";"xxxy";"xxxz";"xxyy";"xxyz";"xxzz";"xyyy";"xyyz";"xyzz";"xzzz";
   "yyyy";"yyyz";"yyzz";"yzzz";"zzzz"];;

let beal_kv_form_vars = beal_kv_ivars beal_kv_form_names;;

let beal_kv_mk_tuple (tms:term list) = end_itlist (curry mk_pair) tms;;

let beal_kv_form_tm = beal_kv_mk_tuple beal_kv_form_vars;;

let beal_kv_vec_tm = `(x:int,y:int,z:int)`;;

(* the third order contractions of the tensor with the vector (x,y,z)       *)

let beal_kv_t_exprs =
 [`x * (&2 * xxxx) + y * xxxy + z * xxxz`;
  `x * xxxy + y * xxyy + z * xxyz`;
  `x * xxxz + y * xxyz + z * xxzz`;
  `x * xxyy + y * xyyy + z * xyyz`;
  `x * xxyz + y * xyyz + z * xyzz`;
  `x * xxzz + y * xyzz + z * xzzz`;
  `x * xyyy + y * (&2 * yyyy) + z * yyyz`;
  `x * xyyz + y * yyyz + z * yyzz`;
  `x * xyzz + y * yyzz + z * yzzz`;
  `x * xzzz + y * yzzz + z * (&2 * zzzz)`];;

let beal_kv_t_vars = beal_kv_ivars
 ["t1";"t2";"t3";"t4";"t5";"t6";"t7";"t8";"t9";"t10"];;

let beal_kv_m_exprs =
 [`x * t1 + y * t2 + z * t3`;
  `x * t2 + y * t4 + z * t5`;
  `x * t3 + y * t5 + z * t6`;
  `x * t4 + y * t7 + z * t8`;
  `x * t5 + y * t8 + z * t9`;
  `x * t6 + y * t9 + z * t10`];;

let beal_kv_m_vars = beal_kv_ivars ["m1";"m2";"m3";"m4";"m5";"m6"];;

let beal_kv_a_exprs =
 [`m4 * m6 - m5 * m5`;
  `m3 * m5 - m2 * m6`;
  `m2 * m5 - m3 * m4`;
  `m1 * m6 - m3 * m3`;
  `m2 * m3 - m1 * m5`;
  `m1 * m4 - m2 * m2`];;

let beal_kv_a_vars = beal_kv_ivars ["a1";"a2";"a3";"a4";"a5";"a6"];;

let beal_kv_g_exprs =
 [`--(a1 * t1 + a4 * t4 + a6 * t6 + &2 * (a2 * t2 + a3 * t3 + a5 * t5))`;
  `--(a1 * t2 + a4 * t7 + a6 * t9 + &2 * (a2 * t4 + a3 * t5 + a5 * t8))`;
  `--(a1 * t3 + a4 * t8 + a6 * t10 + &2 * (a2 * t5 + a3 * t6 + a5 * t9))`];;

let beal_kv_g_vars = beal_kv_ivars ["g1";"g2";"g3"];;

let beal_kv_w_exprs =
 [`a1 * g1 + a2 * g2 + a3 * g3`;
  `a2 * g1 + a4 * g2 + a5 * g3`;
  `a3 * g1 + a5 * g2 + a6 * g3`];;

let beal_kv_w_vars = beal_kv_ivars ["w1";"w2";"w3"];;

let beal_kv_symm_tm l =
  match l with
    [a;b;c;d;e;f] ->
      mk_pair(beal_kv_mk_tuple [a;b;c],
              mk_pair(beal_kv_mk_tuple [b;d;e],beal_kv_mk_tuple [c;e;f]))
  | _ -> beal_kv_fail "beal_kv_symm_tm";;

let beal_kv_pick l is = map (fun i -> el (i - 1) l) is;;

(* stage T: the three partial matrices *)

let beal_kv_stage_t =
  let mk c is =
    let th = prove
     (mk_eq(list_mk_comb(c,[beal_kv_form_tm;beal_kv_vec_tm]),
            beal_kv_symm_tm (beal_kv_pick beal_kv_t_exprs is)),
      BEAL_KLEIN_VERIFY_RING_TAC) in
    beal_kv_abstract (zip beal_kv_t_exprs beal_kv_t_vars) th in
  [mk `beal_klein_iform_partial_x` [1;2;3;4;5;6];
   mk `beal_klein_iform_partial_y` [2;4;5;7;8;9];
   mk `beal_klein_iform_partial_z` [3;5;6;8;9;10]];;

let beal_kv_px_tm = beal_kv_symm_tm (beal_kv_pick beal_kv_t_vars [1;2;3;4;5;6])
and beal_kv_py_tm = beal_kv_symm_tm (beal_kv_pick beal_kv_t_vars [2;4;5;7;8;9])
and beal_kv_pz_tm = beal_kv_symm_tm (beal_kv_pick beal_kv_t_vars [3;5;6;8;9;10]);;

(* stage M: the matrix M of the tensor at the vector *)

let beal_kv_mm_tm = beal_kv_symm_tm beal_kv_m_vars;;
let beal_kv_aa_tm = beal_kv_symm_tm beal_kv_a_vars;;

let beal_kv_stage_m_TH_1 = prove
 (mk_eq(vsubst [beal_kv_px_tm,`px:beal_klein_imat`;
                beal_kv_py_tm,`py:beal_klein_imat`;
                beal_kv_pz_tm,`pz:beal_klein_imat`]
         `beal_klein_imat_add
           (beal_klein_imat_add (beal_klein_imat_scale x px)
                                (beal_klein_imat_scale y py))
           (beal_klein_imat_scale z pz)`,
        beal_kv_symm_tm beal_kv_m_exprs),
  BEAL_KLEIN_VERIFY_RING_TAC);;

let beal_kv_stage_m =
  beal_kv_abstract (zip beal_kv_m_exprs beal_kv_m_vars) beal_kv_stage_m_TH_1;;

let beal_kv_stage_a_TH_1 = prove
 (mk_eq(mk_comb(`beal_klein_imat_adj`,beal_kv_mm_tm),
        beal_kv_symm_tm beal_kv_a_exprs),
  BEAL_KLEIN_VERIFY_RING_TAC);;

(* stage A: the adjugate of M, and its determinant *)

let beal_kv_stage_a =
  beal_kv_abstract (zip beal_kv_a_exprs beal_kv_a_vars) beal_kv_stage_a_TH_1;;

let beal_kv_stage_det_TH_1 = prove
 (mk_eq(mk_comb(`beal_klein_imat_det`,beal_kv_mm_tm),
        vsubst (zip beal_kv_a_exprs beal_kv_a_vars)
               `m1 * a1 + m2 * a2 + m3 * a3`),
  BEAL_KLEIN_VERIFY_RING_TAC);;

let beal_kv_stage_det =
  beal_kv_abstract (zip (beal_kv_pick beal_kv_a_exprs [1;2;3])
                        (beal_kv_pick beal_kv_a_vars [1;2;3])) beal_kv_stage_det_TH_1;;

let beal_kv_stage_g_MK p = mk_comb(`int_neg`,
  list_mk_comb(`beal_klein_imat_dot`,
    [mk_comb(`beal_klein_imat_transpose`,beal_kv_aa_tm);p]));;

let beal_kv_stage_g_TH_1 = prove
 (mk_eq(beal_kv_mk_tuple [beal_kv_stage_g_MK beal_kv_px_tm;beal_kv_stage_g_MK
                          beal_kv_py_tm;beal_kv_stage_g_MK beal_kv_pz_tm],
        beal_kv_mk_tuple beal_kv_g_exprs),
  BEAL_KLEIN_VERIFY_RING_TAC);;

(* stage G: the vector g3 *)

let beal_kv_stage_g =
  beal_kv_abstract (zip beal_kv_g_exprs beal_kv_g_vars) beal_kv_stage_g_TH_1;;

(* stage W: the adjugate applied to g3 *)

let beal_kv_gg_tm = beal_kv_mk_tuple beal_kv_g_vars;;

let beal_kv_stage_w_TH_1 = prove
 (mk_eq(list_mk_comb(`beal_klein_imat_mulvec`,[beal_kv_aa_tm;beal_kv_gg_tm]),
        beal_kv_mk_tuple beal_kv_w_exprs),
  BEAL_KLEIN_VERIFY_RING_TAC);;

let beal_kv_stage_w =
  beal_kv_abstract (zip beal_kv_w_exprs beal_kv_w_vars) beal_kv_stage_w_TH_1;;

(* The chain of hypotheses in the order of the stages. *)

let beal_kv_chain (pairs:(term * term) list) (th:thm) : thm =
  let hs = map mk_eq pairs in
  if not (forall (fun h -> mem h hs) (hyp th)) then
    beal_kv_fail "beal_kv_chain: stray hypothesis" else
  itlist DISCH hs th;;

let beal_kv_bigm_conv =
  PURE_REWRITE_CONV[beal_klein_iform_bigm; beal_klein_iform_pair] THENC
  PURE_REWRITE_CONV beal_kv_stage_t THENC
  PURE_REWRITE_CONV[beal_kv_stage_m];;

(* beal_klein_iform_t9 (xxxx,...,zzzz) (x,y,z) = g1 * w1 + g2 * w2 + g3 * w3 *)

let BEAL_KLEIN_VERIFY_T9_SLP =
  let tm = list_mk_comb(`beal_klein_iform_t9`,[beal_kv_form_tm;beal_kv_vec_tm]) in
  let th =
   (PURE_REWRITE_CONV[beal_klein_iform_t9; beal_klein_iform_g3] THENC
    beal_kv_bigm_conv THENC
    PURE_REWRITE_CONV[beal_kv_stage_a] THENC
    PURE_REWRITE_CONV beal_kv_stage_t THENC
    PURE_REWRITE_CONV[beal_kv_stage_g] THENC
    PURE_REWRITE_CONV[beal_kv_stage_w] THENC
    PURE_REWRITE_CONV[beal_klein_ivec_dot]) tm in
  beal_kv_chain (zip beal_kv_t_exprs beal_kv_t_vars @
                 zip beal_kv_m_exprs beal_kv_m_vars @
                 zip beal_kv_a_exprs beal_kv_a_vars @
                 zip beal_kv_g_exprs beal_kv_g_vars @
                 zip beal_kv_w_exprs beal_kv_w_vars) th;;

(* beal_klein_iform_h (xxxx,...,zzzz) (x,y,z) =                              *)
(*   --(m1 * a1 + m2 * a2 + m3 * a3)                                         *)

let BEAL_KLEIN_VERIFY_H_SLP =
  let tm = list_mk_comb(`beal_klein_iform_h`,[beal_kv_form_tm;beal_kv_vec_tm]) in
  let th =
   (PURE_REWRITE_CONV[beal_klein_iform_h] THENC
    beal_kv_bigm_conv THENC
    PURE_REWRITE_CONV[beal_kv_stage_det]) tm in
  beal_kv_chain (zip beal_kv_t_exprs beal_kv_t_vars @
                 zip beal_kv_m_exprs beal_kv_m_vars @
                 zip (beal_kv_pick beal_kv_a_exprs [1;2;3])
                     (beal_kv_pick beal_kv_a_vars [1;2;3])) th;;

(* The form modulo n of a straight-line program: from                        *)
(*   e1 = v1 ==> ... ==> ek = vk ==> lhs = rhs                               *)
(* to (e1 == v1) (mod n) ==> ... ==> (ek == vk) (mod n) ==>                  *)
(*    (lhs == rhs) (mod n).                                                  *)

let BEAL_KLEIN_VERIFY_CONG_NEG = INTEGER_RULE
 `!x y n:int. (x == y) (mod n) ==> (--x == --y) (mod n)`;;

let beal_kv_modular =
  let n = `n:int` in
  let mk_cong e v =
    list_mk_comb(`(==):int->int->(int->int->bool)->bool`,
                 [e;v;mk_comb(`int_mod`,n)]) in
  let refl = SPECL [`x:int`; n] INT_CONG_REFL
  and trans = SPECL [`x:int`; `y:int`; `z:int`; n] INT_CONG_TRANS
  and cneg = SPECL [`x:int`; `y:int`; n] BEAL_KLEIN_VERIFY_CONG_NEG
  and cpow = SPEC n INT_CONG_POW in
  fun (th:thm) ->
    let rec hyps tm acc =
      if is_imp tm then let (a,b) = dest_imp tm in hyps b (dest_eq a::acc)
      else (rev acc,dest_eq tm) in
    let (pairs,(lhs,rhs)) = hyps (concl th) [] in
    let vs = map snd pairs in
    if mem n (frees (concl th)) then beal_kv_fail "beal_kv_modular: n" else
    (* exact terms and congruences, in order *)
    let rec structural (cths:(term * (term * thm)) list) tm =
      (* |- (tm[E] == tm) (mod n) *)
      if is_var tm && can (assoc tm) cths then snd(assoc tm cths)
      else if not (exists (fun v -> free_in v tm) vs) then
        INST [tm,`x:int`] refl
      else match tm with
        Comb(Comb(Const("int_pow",_),a),k) ->
          MATCH_MP (SPEC k cpow) (structural cths a)
      | Comb(Comb(Const(name,_),a),b) ->
          let lem = if name = "int_add" then INT_CONG_ADD
                    else if name = "int_sub" then INT_CONG_SUB
                    else if name = "int_mul" then INT_CONG_MUL
                    else beal_kv_fail ("beal_kv_modular: " ^ name) in
          MATCH_MP lem (CONJ (structural cths a) (structural cths b))
      | Comb(Const("int_neg",_),a) -> MATCH_MP cneg (structural cths a)
      | _ -> beal_kv_fail "beal_kv_modular: term" in
    let cths = itlist (fun (e,v) cths ->
        let cths = cths in cths) [] [] in
    let cths = ref cths in
    List.iter (fun (e,v) ->
        let sub = map (fun (v',(ex,_)) -> (ex,v')) !cths in
        let ex = vsubst sub e in
        let th1 = structural !cths e in
        (* th1: (ex == e) (mod n); hypothesis (e == v) (mod n) *)
        let th2 = ASSUME (mk_cong e v) in
        let th3 = MP (INST [ex,`x:int`; e,`y:int`; v,`z:int`] trans)
                     (CONJ th1 th2) in
        cths := (v,(ex,th3)) :: !cths) pairs;
    let sub = map (fun (v',(ex,_)) -> (ex,v')) !cths in
    (* the exact instance of the theorem *)
    let thi = INST sub th in
    let thx = rev_itlist (fun (e,v) th ->
                 MP th (REFL (vsubst sub v))) pairs thi in
    (* thx: lhs = rhs[E] *)
    let thr = structural !cths rhs in
    let thf = EQ_MP (SYM (AP_THM (AP_THM (AP_TERM
                 `(==):int->int->(int->int->bool)->bool` thx) rhs)
                 (mk_comb(`int_mod`,n)))) thr in
    itlist (fun (e,v) th -> DISCH (mk_cong e v) th) pairs thf;;

(* A copy stage in front: the entries of the tensor are replaced by          *)
(* variables c1,...,c15 (their residues, in the form modulo n).              *)

let beal_kv_copy_vars = beal_kv_ivars
 ["c1";"c2";"c3";"c4";"c5";"c6";"c7";"c8";"c9";"c10";
  "c11";"c12";"c13";"c14";"c15"];;

let beal_kv_with_copy (th:thm) : thm =
  let sub = zip beal_kv_copy_vars beal_kv_form_vars in
  let thc = INST sub th in
  let (hs,c) = splitlist dest_imp (concl thc) in
  let thu = rev_itlist (fun h th -> MP th (ASSUME h)) hs thc in
  let eqs = map (fun (c,b) -> ASSUME (mk_eq(b,c))) sub in
  let (l,r) = dest_eq c in
  let thl = PURE_REWRITE_CONV eqs (vsubst (zip beal_kv_form_vars beal_kv_copy_vars) l) in
  (* thl: l[b] = l[c] *)
  let thf = TRANS thl thu in
  itlist DISCH (map (fun (c,b) -> mk_eq(b,c)) sub @ hs) thf;;

(* The value q: beal_klein_iform_q (xxxx,...,zzzz) (x,y,z) =                 *)
(*   (((xxxx * x + q3) * x + q2) * x + q1) * x + q0                          *)

let beal_kv_q_vars = beal_kv_ivars ["q3";"q2";"q1";"q0"];;

let BEAL_KLEIN_VERIFY_Q_SLP =
  let th = SPEC_ALL beal_klein_iform_q in
  let r = rand(concl th) in
  (* r = (((xxxx * x + c3) * x + c2) * x + c1) * x + c0 *)
  let c0 = rand r in
  let r1 = lhand(lhand r) in
  let c1 = rand r1 in
  let r2 = lhand(lhand r1) in
  let c2 = rand r2 in
  let r3 = lhand(lhand r2) in
  let c3 = rand r3 in
  let pairs = zip [c3;c2;c1;c0] beal_kv_q_vars in
  beal_kv_chain pairs (beal_kv_abstract pairs th);;

(* A last step: the value of the final expression.                           *)

let beal_kv_final (v:term) (th:thm) : thm =
  let (hs,c) = splitlist dest_imp (concl th) in
  let thu = rev_itlist (fun h th -> MP th (ASSUME h)) hs th in
  let h = mk_eq(rand c,v) in
  itlist DISCH (hs @ [h]) (TRANS thu (ASSUME h));;

let BEAL_KLEIN_VERIFY_Q_VAL = beal_kv_final `qv:int` BEAL_KLEIN_VERIFY_Q_SLP;;
let BEAL_KLEIN_VERIFY_H_VAL = beal_kv_final `hv:int` BEAL_KLEIN_VERIFY_H_SLP;;
let BEAL_KLEIN_VERIFY_T9_VAL = beal_kv_final `tv:int` BEAL_KLEIN_VERIFY_T9_SLP;;

let BEAL_KLEIN_VERIFY_Q_MOD = beal_kv_modular (beal_kv_with_copy BEAL_KLEIN_VERIFY_Q_VAL);;
let BEAL_KLEIN_VERIFY_H_MOD = beal_kv_modular (beal_kv_with_copy BEAL_KLEIN_VERIFY_H_VAL);;
let BEAL_KLEIN_VERIFY_T9_MOD = beal_kv_modular (beal_kv_with_copy BEAL_KLEIN_VERIFY_T9_VAL);;

let beal_kv_xyz = beal_kv_ivars ["x";"y";"z"];;

let beal_kv_q_mod = beal_kv_mk_slp (beal_kv_form_vars @ beal_kv_xyz) BEAL_KLEIN_VERIFY_Q_MOD;;
let beal_kv_h_mod = beal_kv_mk_slp (beal_kv_form_vars @ beal_kv_xyz) BEAL_KLEIN_VERIFY_H_MOD;;
let beal_kv_t9_mod = beal_kv_mk_slp (beal_kv_form_vars @ beal_kv_xyz) BEAL_KLEIN_VERIFY_T9_MOD;;

(* Symbolic run of a straight-line program: the inputs are polynomials (terms), every   *)
(* hypothesis is discharged by normalization (INT_POLY_CONV).                           *)

let beal_kv_symbolic_gen (red:conv) (inst:(term * term) list) (th:thm) : thm =
  let rec go th =
    let c = concl th in
    if is_imp c then
      let (h,_) = dest_imp c in
      let (e,v) = dest_eq h in
      let the = CONV_RULE (RAND_CONV red) (INT_POLY_CONV e) in
      go (MP (INST [rand(concl the),v] th) the)
    else th in
  go (INST inst th);;

(* The same with every intermediate polynomial reduced modulo the syzygy     *)
(* j^2 = rhs(q,h,t) (which becomes an assumption of the result).             *)

let beal_kv_syz_tm =
  mk_eq(`(j:int) pow 2`,rand(concl(SPEC_ALL beal_klein_iinvdata_rhs)));;

let beal_kv_syz_reduce =
  let syz = ASSUME beal_kv_syz_tm in
  let j2 = lhand beal_kv_syz_tm in
  let rules = syz :: map (fun n ->
    let a = n / 2 and b = n mod 2 in
    let pa = mk_comb(mk_comb(`int_pow`,j2),mk_small_numeral a) in
    let tm = mk_eq(mk_comb(mk_comb(`int_pow`,`j:int`),mk_small_numeral n),
                   if b = 0 then pa else mk_binop `int_mul` pa `j:int`) in
    CONV_RULE (RAND_CONV (PURE_REWRITE_CONV[syz])) (INT_RING tm)) (3--14) in
  fun tm ->
    let th = PURE_REWRITE_CONV rules tm in
    if rand(concl th) = tm then th else
    CONV_RULE (RAND_CONV INT_POLY_CONV) th;;

let beal_kv_symbolic_syz = beal_kv_symbolic_gen beal_kv_syz_reduce;;

let BEAL_KLEIN_VERIFY_FRAME_DEFS =
 [beal_klein_iinvdata_f0000; beal_klein_iinvdata_f0001; beal_klein_iinvdata_f0003;
  beal_klein_iinvdata_f0011; beal_klein_iinvdata_f0013; beal_klein_iinvdata_f0022;
  beal_klein_iinvdata_f0023; beal_klein_iinvdata_f0033; beal_klein_iinvdata_f0111;
  beal_klein_iinvdata_f0112; beal_klein_iinvdata_f0113; beal_klein_iinvdata_f0122;
  beal_klein_iinvdata_f0123; beal_klein_iinvdata_f0133; beal_klein_iinvdata_f0222;
  beal_klein_iinvdata_f0223; beal_klein_iinvdata_f0233; beal_klein_iinvdata_f0333;
  beal_klein_iinvdata_f1111; beal_klein_iinvdata_f1112; beal_klein_iinvdata_f1113;
  beal_klein_iinvdata_f1122; beal_klein_iinvdata_f1123; beal_klein_iinvdata_f1133;
  beal_klein_iinvdata_f1222; beal_klein_iinvdata_f1223; beal_klein_iinvdata_f1233;
  beal_klein_iinvdata_f1333; beal_klein_iinvdata_f2222; beal_klein_iinvdata_f2223;
  beal_klein_iinvdata_f2233; beal_klein_iinvdata_f2333; beal_klein_iinvdata_f3333];;

(* the chart tensor with its entries as normalized polynomials *)

let rec beal_kv_tuple_conv conv tm =
  if is_pair tm then COMB2_CONV (RAND_CONV conv) (beal_kv_tuple_conv conv) tm
  else conv tm;;

let beal_kv_chart_poly tm =
  (REWRITE_CONV(beal_klein_iinvdata_mainform :: beal_klein_iinvdata_sideform ::
                BEAL_KLEIN_VERIFY_FRAME_DEFS) THENC
   beal_kv_tuple_conv INT_POLY_CONV) tm;;

