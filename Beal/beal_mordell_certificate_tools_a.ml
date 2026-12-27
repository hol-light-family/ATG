(* ========================================================================= *)
(* COMPUTATION support (OCaml functions; proves no theorem of its own except *)
(* tables of closed facts).                                                  *)
(*                                                                           *)
(* Beal's conjecture, signature (3,4,k), k >= 11: the prover of the          *)
(* exclusion by inference, part a: arithmetic.                               *)
(*                                                                           *)
(* - integer literals and their arithmetic by inference from NUM_ADD_CONV,   *)
(*   NUM_MULT_CONV, NUM_LT_CONV, ... (beal_mc_imul, _iadd, _isub, _ilt, _ile, *)
(*   _ine), evaluation of closed integer and natural number expressions      *)
(*   (beal_mc_eval, beal_mc_neval) without term nets, with tables for the    *)
(*   powers of two, the shifts and small products;                           *)
(* - proof of the closed atoms of an instantiated lemma and discharge of its *)
(*   hypotheses (beal_mc_atom, beal_mc_mp), instantiation by variable names  *)
(*   (beal_mc_inst);                                                         *)
(* - tables: thresholds of the exponents (2^167 < th^(2j+1)), integer cube   *)
(*   and square roots of powers of two, powers D^m (cached), residues        *)
(*   modulo 9, Bezout and cofactor certificates.                             *)
(* OCaml values are beal_mc_... . Priority: num.                             *)
(* ========================================================================= *)
(* Pruned for this repository: 89 of the 91 phrases of this file are kept.   *)

needs "Beal/beal_mordell_certificate_lemmas_a.ml";;
needs "Beal/beal_mordell_certificate_lemmas_b.ml";;

prioritize_real();;
prioritize_num();;

(* ------------------------------------------------------------------------- *)
(* Part 1: literals, arithmetic of literals by inference, evaluation of      *)
(* closed expressions, proof of closed atoms, discharge of hypotheses.       *)
(* ------------------------------------------------------------------------- *)

let beal_mc_fail s = failwith ("beal_mordell_certificate: " ^ s);;

let beal_mc_num_ty = `:num` and beal_mc_int_ty = `:int`;;
let beal_mc_cast = `int_of_num` and beal_mc_neg = `int_neg`;;
let beal_mc_numeral = `NUMERAL` and beal_mc_bit0 = `BIT0` and beal_mc_bit1 = `BIT1`
and beal_mc_zero = `_0`;;

let beal_mc_lit (v:num) : term =
  if v </ num_0 then
    mk_comb(beal_mc_neg,mk_comb(beal_mc_cast,mk_numeral(minus_num v)))
  else mk_comb(beal_mc_cast,mk_numeral v);;

let beal_mc_ilit (i:int) : term = beal_mc_lit (num i);;

let beal_mc_is_neg tm =
  match tm with Comb(Const("int_neg",_),_) -> true | _ -> false;;

let beal_mc_is_zero tm =
  match tm with
    Comb(Const("int_of_num",_),Comb(Const("NUMERAL",_),Const("_0",_))) -> true
  | _ -> false;;

let beal_mc_is_lit tm =
  match tm with
    Comb(Const("int_of_num",_),Comb(Const("NUMERAL",_),_)) -> true
  | Comb(Const("int_neg",_),
         Comb(Const("int_of_num",_),Comb(Const("NUMERAL",_),_))) -> true
  | _ -> false;;

(* the numeral (with NUMERAL) of the absolute value of a literal *)

let beal_mc_nat tm =
  match tm with
    Comb(Const("int_neg",_),Comb(_,n)) -> n
  | Comb(_,n) -> n
  | _ -> beal_mc_fail "beal_mc_nat";;

let beal_mc_neglit tm =
  match tm with
    Comb(Const("int_neg",_),t) -> t
  | _ -> if beal_mc_is_zero tm then tm else mk_comb(beal_mc_neg,tm);;

(* comparison and subtraction of raw numerals (terms under NUMERAL) *)

let rec beal_mc_rawcmp m n =
  if m == n then 0 else
  match (m,n) with
    (Const("_0",_),Const("_0",_)) -> 0
  | (Const("_0",_),_) -> -1
  | (_,Const("_0",_)) -> 1
  | (Comb(Const(a,_),x),Comb(Const(b,_),y)) ->
      let c = beal_mc_rawcmp x y in
      if c <> 0 then c else compare a b
  | _ -> beal_mc_fail "beal_mc_rawcmp";;

let beal_mc_double tm =
  match tm with Const("_0",_) -> tm | _ -> mk_comb(beal_mc_bit0,tm);;

let rec beal_mc_rawsub m n =
  match (m,n) with
    (_,Const("_0",_)) -> m
  | (Comb(Const("BIT0",_),x),Comb(Const("BIT0",_),y)) ->
      beal_mc_double (beal_mc_rawsub x y)
  | (Comb(Const("BIT1",_),x),Comb(Const("BIT1",_),y)) ->
      beal_mc_double (beal_mc_rawsub x y)
  | (Comb(Const("BIT1",_),x),Comb(Const("BIT0",_),y)) ->
      mk_comb(beal_mc_bit1,beal_mc_rawsub x y)
  | (Comb(Const("BIT0",_),x),Comb(Const("BIT1",_),y)) ->
      mk_comb(beal_mc_bit1,beal_mc_rawsbc x y)
  | _ -> beal_mc_fail "beal_mc_rawsub"
and beal_mc_rawsbc m n =
  match (m,n) with
    (Comb(Const("BIT0",_),x),Const("_0",_)) ->
      mk_comb(beal_mc_bit1,beal_mc_rawsbc x n)
  | (Comb(Const("BIT1",_),x),Const("_0",_)) -> beal_mc_double x
  | (Comb(Const("BIT0",_),x),Comb(Const("BIT0",_),y)) ->
      mk_comb(beal_mc_bit1,beal_mc_rawsbc x y)
  | (Comb(Const("BIT1",_),x),Comb(Const("BIT1",_),y)) ->
      mk_comb(beal_mc_bit1,beal_mc_rawsbc x y)
  | (Comb(Const("BIT1",_),x),Comb(Const("BIT0",_),y)) ->
      beal_mc_double (beal_mc_rawsub x y)
  | (Comb(Const("BIT0",_),x),Comb(Const("BIT1",_),y)) ->
      beal_mc_double (beal_mc_rawsbc x y)
  | _ -> beal_mc_fail "beal_mc_rawsbc";;

(* comparison and difference of numerals NUMERAL m, NUMERAL n *)

let beal_mc_ncmp m n = beal_mc_rawcmp (rand m) (rand n);;
let beal_mc_nsub m n = mk_comb(beal_mc_numeral,beal_mc_rawsub (rand m) (rand n));;

let beal_mc_vm = `m:num` and beal_mc_vn = `n:num` and beal_mc_vp = `p:num`
and beal_mc_vx = `x:int` and beal_mc_vz = `z:int`;;
let beal_mc_nmul_tm = `( * ):num->num->num` and beal_mc_nadd_tm = `(+):num->num->num`
and beal_mc_nlt_tm = `(<):num->num->bool` and beal_mc_nle_tm = `(<=):num->num->bool`
and beal_mc_neq_tm = `(=):num->num->bool`;;
let beal_mc_n0_tm = `0`;;

let beal_mc_nmul m n = NUM_MULT_CONV (mk_comb(mk_comb(beal_mc_nmul_tm,m),n));;
let beal_mc_nadd m n = NUM_ADD_CONV (mk_comb(mk_comb(beal_mc_nadd_tm,m),n));;
let beal_mc_nlt m n =
  let th = NUM_LT_CONV (mk_comb(mk_comb(beal_mc_nlt_tm,m),n)) in
  try EQT_ELIM th with Failure _ -> beal_mc_fail "beal_mc_nlt: false";;
let beal_mc_nle m n =
  let th = NUM_LE_CONV (mk_comb(mk_comb(beal_mc_nle_tm,m),n)) in
  try EQT_ELIM th with Failure _ -> beal_mc_fail "beal_mc_nle: false";;
let beal_mc_nne m n =
  let th = NUM_EQ_CONV (mk_comb(mk_comb(beal_mc_neq_tm,m),n)) in
  try EQF_ELIM th with Failure _ -> beal_mc_fail "beal_mc_nne: equal";;

let beal_mc_imul =
  let ths = map SPEC_ALL (CONJUNCTS BEAL_MORDELL_CERTIFICATE_IMUL) in
  let pp = el 0 ths and np = el 1 ths and pn = el 2 ths and nn = el 3 ths
  and zl = el 4 ths and zr = el 5 ths in
  fun t1 t2 ->
    if beal_mc_is_zero t1 then INST [t2,beal_mc_vx] zl else
    if beal_mc_is_zero t2 then INST [t1,beal_mc_vx] zr else
    let n1 = beal_mc_nat t1 and n2 = beal_mc_nat t2 in
    let th0 = beal_mc_nmul n1 n2 in
    let n3 = rand(concl th0) in
    let lem = if beal_mc_is_neg t1 then (if beal_mc_is_neg t2 then nn else np)
              else (if beal_mc_is_neg t2 then pn else pp) in
    MP (INST [n1,beal_mc_vm; n2,beal_mc_vn; n3,beal_mc_vp] lem) th0;;

let beal_mc_iadd =
  let ths = map SPEC_ALL (CONJUNCTS BEAL_MORDELL_CERTIFICATE_IADD) in
  let pp = el 0 ths and nn = el 1 ths and pn_p = el 2 ths
  and pn_n = el 3 ths and np_p = el 4 ths and np_n = el 5 ths in
  fun t1 t2 ->
    let n1 = beal_mc_nat t1 and n2 = beal_mc_nat t2 in
    let s1 = beal_mc_is_neg t1 and s2 = beal_mc_is_neg t2 in
    if s1 = s2 then
      let th0 = beal_mc_nadd n1 n2 in
      let n3 = rand(concl th0) in
      MP (INST [n1,beal_mc_vm; n2,beal_mc_vn; n3,beal_mc_vp] (if s1 then nn else pp)) th0
    else
      let c = beal_mc_ncmp n1 n2 in
      if not s1 then
        (* &m + -- &n *)
        if c >= 0 then
          let np = beal_mc_nsub n1 n2 in
          MP (INST [n1,beal_mc_vm; n2,beal_mc_vn; np,beal_mc_vp] pn_p) (beal_mc_nadd n2 np)
        else
          let np = beal_mc_nsub n2 n1 in
          MP (INST [n1,beal_mc_vm; n2,beal_mc_vn; np,beal_mc_vp] pn_n) (beal_mc_nadd n1 np)
      else
        (* -- &m + &n *)
        if c <= 0 then
          let np = beal_mc_nsub n2 n1 in
          MP (INST [n1,beal_mc_vm; n2,beal_mc_vn; np,beal_mc_vp] np_p) (beal_mc_nadd n1 np)
        else
          let np = beal_mc_nsub n1 n2 in
          MP (INST [n1,beal_mc_vm; n2,beal_mc_vn; np,beal_mc_vp] np_n) (beal_mc_nadd n2 np);;

let beal_mc_isub =
  let ths = map SPEC_ALL (CONJUNCTS BEAL_MORDELL_CERTIFICATE_ISUB) in
  let sp = el 0 ths and sn = el 1 ths and sz = el 2 ths in
  fun t1 t2 ->
    if beal_mc_is_zero t2 then INST [t1,beal_mc_vx] sz else
    let n2 = beal_mc_nat t2 in
    let th0 = beal_mc_iadd t1 (beal_mc_neglit t2) in
    let t3 = rand(concl th0) in
    MP (INST [t1,beal_mc_vx; n2,beal_mc_vn; t3,beal_mc_vz]
             (if beal_mc_is_neg t2 then sn else sp)) th0;;

let beal_mc_ilt =
  let ths = map SPEC_ALL (CONJUNCTS BEAL_MORDELL_CERTIFICATE_ILT) in
  let pp = el 0 ths and np = el 1 ths and nn = el 2 ths in
  fun t1 t2 ->
    let n1 = beal_mc_nat t1 and n2 = beal_mc_nat t2 in
    match (beal_mc_is_neg t1,beal_mc_is_neg t2) with
      (false,false) -> MP (INST [n1,beal_mc_vm; n2,beal_mc_vn] pp) (beal_mc_nlt n1 n2)
    | (true,false) -> MP (INST [n1,beal_mc_vm; n2,beal_mc_vn] np)
                         (beal_mc_nlt beal_mc_n0_tm n1)
    | (true,true) -> MP (INST [n1,beal_mc_vm; n2,beal_mc_vn] nn) (beal_mc_nlt n2 n1)
    | (false,true) -> beal_mc_fail "beal_mc_ilt: false";;

let beal_mc_ile =
  let ths = map SPEC_ALL (CONJUNCTS BEAL_MORDELL_CERTIFICATE_ILE) in
  let pp = el 0 ths and np = el 1 ths and nn = el 2 ths in
  fun t1 t2 ->
    let n1 = beal_mc_nat t1 and n2 = beal_mc_nat t2 in
    match (beal_mc_is_neg t1,beal_mc_is_neg t2) with
      (false,false) -> MP (INST [n1,beal_mc_vm; n2,beal_mc_vn] pp) (beal_mc_nle n1 n2)
    | (true,false) -> INST [n1,beal_mc_vm; n2,beal_mc_vn] np
    | (true,true) -> MP (INST [n1,beal_mc_vm; n2,beal_mc_vn] nn) (beal_mc_nle n2 n1)
    | (false,true) -> beal_mc_fail "beal_mc_ile: false";;

let beal_mc_ine =
  let ths = map SPEC_ALL (CONJUNCTS BEAL_MORDELL_CERTIFICATE_INE) in
  let pp = el 0 ths and np = el 1 ths and pn = el 2 ths and nn = el 3 ths in
  fun t1 t2 ->
    let n1 = beal_mc_nat t1 and n2 = beal_mc_nat t2 in
    match (beal_mc_is_neg t1,beal_mc_is_neg t2) with
      (false,false) -> MP (INST [n1,beal_mc_vm; n2,beal_mc_vn] pp) (beal_mc_nne n1 n2)
    | (true,false) -> MP (INST [n1,beal_mc_vm; n2,beal_mc_vn] np)
                         (beal_mc_nlt beal_mc_n0_tm n1)
    | (false,true) -> MP (INST [n1,beal_mc_vm; n2,beal_mc_vn] pn)
                         (beal_mc_nlt beal_mc_n0_tm n2)
    | (true,true) -> MP (INST [n1,beal_mc_vm; n2,beal_mc_vn] nn) (beal_mc_nne n1 n2);;

(* |- tm = literal, for tm built from literals by * + - *)

let rec beal_mc_eval tm =
  match tm with
    Comb(Comb(Const(name,_) as op,s),t) ->
      let atom =
        if name = "int_mul" then beal_mc_imul
        else if name = "int_add" then beal_mc_iadd
        else if name = "int_sub" then beal_mc_isub
        else beal_mc_fail ("beal_mc_eval: " ^ name) in
      if beal_mc_is_lit s && beal_mc_is_lit t then atom s t else
      let ths = beal_mc_eval s and tht = beal_mc_eval t in
      let th1 = MK_COMB(AP_TERM op ths,tht) in
      TRANS th1 (atom (rand(concl ths)) (rand(concl tht)))
  | _ -> if beal_mc_is_lit tm then REFL tm else failwith "beal_mc_eval";;

(* table of powers of two: |- 2 EXP k = N and |- N = 2 EXP k *)

let beal_mc_pow2_size = 700;;
let beal_mc_pow2_term = `(EXP) 2`;;
let beal_mc_pow2, beal_mc_pow2_sym, beal_mc_pow2_num =
  let ths = Array.init beal_mc_pow2_size (fun k ->
    NUM_EXP_CONV (mk_comb(beal_mc_pow2_term,mk_small_numeral k))) in
  ths, Array.map SYM ths, Array.map (fun th -> rand(concl th)) ths;;

(* the value of a numeral below 2^20, or -1 *)

let beal_mc_small tm =
  let rec go t k acc =
    if k > 20 then -1 else
    match t with
      Const("_0",_) -> acc
    | Comb(Const("BIT0",_),u) -> go u (k + 1) acc
    | Comb(Const("BIT1",_),u) -> go u (k + 1) (acc + (1 lsl k))
    | _ -> -1 in
  match tm with
    Comb(Const("NUMERAL",_),t) -> go t 0 0
  | _ -> -1;;

let beal_mc_small_products : thm option array = Array.make (16 * 1024) None;;

let beal_mc_shift_r_BASE = prove
 (`!n. NUMERAL n * 1 = NUMERAL n`,
  REWRITE_TAC[MULT_CLAUSES]);;

let beal_mc_shift_r_STEP_1 = prove
 (`!n p q. NUMERAL n * NUMERAL p = NUMERAL q
           ==> NUMERAL n * NUMERAL(BIT0 p) = NUMERAL(BIT0 q)`,
  REWRITE_TAC[NUMERAL; BIT0] THEN REPEAT GEN_TAC THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN REWRITE_TAC[LEFT_ADD_DISTRIB]);;

(* multiplication of a numeral by a power of two: tables of               *)
(* |- NUMERAL n * 2^k = NUMERAL(BIT0^k n) and the commuted form, n free      *)

let beal_mc_shift_r, beal_mc_shift_l =
  let n = `n:num` and p = `p:num` and q = `q:num` in
  let step' = SPEC_ALL beal_mc_shift_r_STEP_1 in
  let ths = Array.make beal_mc_pow2_size (SPEC n beal_mc_shift_r_BASE) in
  for k = 1 to beal_mc_pow2_size - 1 do
    let th = Array.get ths (k - 1) in
    let pt = rand(rand(lhand(concl th))) and qt = rand(rand(concl th)) in
    Array.set ths k (MP (INST [pt,p; qt,q] step') th)
  done;
  ths, Array.map (ONCE_REWRITE_RULE[MULT_SYM]) ths;;

(* k if the numeral is 2^k, else -1 *)

let beal_mc_pow2_exp tm =
  let rec go t k =
    match t with
      Comb(Const("BIT0",_),u) -> go u (k + 1)
    | Comb(Const("BIT1",_),Const("_0",_)) -> k
    | _ -> -1 in
  match tm with
    Comb(Const("NUMERAL",_),t) -> go t 0
  | _ -> -1;;

let beal_mc_nvar = `n:num` and beal_mc_two_tm = `2`;;

(* |- tm = numeral for natural number expressions with + * EXP - SUC *)

let rec beal_mc_neval tm =
  match tm with
    Comb(Const("NUMERAL",_),_) -> REFL tm
  | Comb(Comb(Const(name,_) as op,s),t) ->
      let ths = beal_mc_neval s and tht = beal_mc_neval t in
      let s' = rand(concl ths) and t' = rand(concl tht) in
      let tm' = mk_comb(mk_comb(op,s'),t') in
      let th2 =
        if name = "+" then NUM_ADD_CONV tm'
        else if name = "*" then
          (let i = beal_mc_small s' and j = beal_mc_small t' in
           let kr = beal_mc_pow2_exp t' and kl = beal_mc_pow2_exp s' in
           if kr >= 1 && kr < beal_mc_pow2_size && i <> 0 then
             INST [rand s',beal_mc_nvar] (Array.get beal_mc_shift_r kr)
           else if kl >= 1 && kl < beal_mc_pow2_size && j <> 0 then
             INST [rand t',beal_mc_nvar] (Array.get beal_mc_shift_l kl)
           else
           if i >= 0 && i < 16 && j >= 0 && j < 1024 then
             (let key = i * 1024 + j in
              match Array.get beal_mc_small_products key with
                Some th -> th
              | None -> let th = NUM_MULT_CONV tm' in
                        Array.set beal_mc_small_products key (Some th); th)
           else NUM_MULT_CONV tm')
        else if name = "-" then NUM_SUB_CONV tm'
        else if name = "EXP" then
          (let k = try Num.int_of_num(dest_numeral t') with Failure _ -> -1 in
           if s' = beal_mc_two_tm && k >= 0 && k < beal_mc_pow2_size
           then Array.get beal_mc_pow2 k else NUM_EXP_CONV tm')
        else beal_mc_fail ("beal_mc_neval: " ^ name) in
      if s' == s && t' == t then th2
      else TRANS (MK_COMB(AP_TERM op ths,tht)) th2
  | Comb(Const("SUC",_) as op,s) ->
      let ths = beal_mc_neval s in
      let th2 = NUM_SUC_CONV (mk_comb(op,rand(concl ths))) in
      TRANS (AP_TERM op ths) th2
  | _ -> failwith "beal_mc_neval";;

(* closed atoms of natural numbers: e1 = e2, e1 <= e2, e1 < e2, ~(e1 = e2) *)

let beal_mc_nprove tm =
  match tm with
    Comb(Comb(Const(name,_) as op,l),r) ->
      let thl = beal_mc_neval l and thr = beal_mc_neval r in
      let l' = rand(concl thl) and r' = rand(concl thr) in
      if name = "=" then
        (if l' = r' then TRANS thl (SYM thr)
         else failwith "beal_mc_nprove: false")
      else
        let th0 = if name = "<=" then beal_mc_nle l' r'
                  else if name = "<" then beal_mc_nlt l' r'
                  else beal_mc_fail ("beal_mc_nprove: " ^ name) in
        EQ_MP (SYM (MK_COMB(AP_TERM op thl,thr))) th0
  | Comb(Const("~",_) as ng,Comb(Comb(Const("=",_) as op,l),r)) ->
      let thl = beal_mc_neval l and thr = beal_mc_neval r in
      let th0 = beal_mc_nne (rand(concl thl)) (rand(concl thr)) in
      EQ_MP (SYM (AP_TERM ng (MK_COMB(AP_TERM op thl,thr)))) th0
  | _ -> failwith "beal_mc_nprove";;

(* closed atoms of integers and natural numbers *)

let rec beal_mc_atom tm =
  match tm with
    Comb(Comb(Const("=",_),l),r) ->
      if type_of l = beal_mc_int_ty then
        (let thl = beal_mc_eval l in
         if beal_mc_is_lit r then
           (if rand(concl thl) = r then thl
            else failwith "beal_mc_atom: false")
         else
           let thr = beal_mc_eval r in
           if rand(concl thl) = rand(concl thr) then TRANS thl (SYM thr)
           else failwith "beal_mc_atom: false")
      else beal_mc_nprove tm
  | Comb(Comb(Const(name,_) as op,l),r)
        when name = "int_lt" || name = "int_le" ->
      let thl = beal_mc_eval l and thr = beal_mc_eval r in
      let l' = rand(concl thl) and r' = rand(concl thr) in
      let th0 = if name = "int_lt" then beal_mc_ilt l' r' else beal_mc_ile l' r' in
      if l' == l && r' == r then th0
      else EQ_MP (SYM (MK_COMB(AP_TERM op thl,thr))) th0
  | Comb(Comb(Const(name,_),_),_) when name = "<=" || name = "<" ->
      beal_mc_nprove tm
  | Comb(Const("~",_) as ng,Comb(Comb(Const("=",_) as op,l),r)) ->
      if type_of l = beal_mc_int_ty then
        (let thl = beal_mc_eval l and thr = beal_mc_eval r in
         let th0 = beal_mc_ine (rand(concl thl)) (rand(concl thr)) in
         EQ_MP (SYM (AP_TERM ng (MK_COMB(AP_TERM op thl,thr)))) th0)
      else beal_mc_nprove tm
  | Comb(Comb(Const("\\/",_),p),q) ->
      (try DISJ1 (beal_mc_atom p) q with Failure _ -> DISJ2 p (beal_mc_atom q))
  | _ -> failwith "beal_mc_atom";;

(* hypotheses of an instantiated lemma: the provided theorems (looked for    *)
(* first at the head of the list, so they should be given in the order of    *)
(* the hypotheses) or closed atoms                                           *)

let beal_mc_mp ith prov =
  let rest = ref prov in
  let rec hyp tm =
    match !rest with
      th::tl when aconv (concl th) tm -> rest := tl; th
    | _ ->
        match tm with
          Comb(Comb(Const("/\\",_),l),r) ->
            let thl = hyp l in
            let thr = hyp r in
            CONJ thl thr
        | _ ->
            try beal_mc_atom tm with Failure s ->
              (try find (fun th -> aconv (concl th) tm) prov
               with Failure _ ->
                 beal_mc_fail ("hypothesis: " ^ s ^ ": " ^ string_of_term tm)) in
  MP ith (hyp (lhand(concl ith)));;

(* instantiation of a lemma by the names of its variables *)

let beal_mc_inst lemma names =
  let th = SPEC_ALL lemma in
  let fvs = frees(concl th) in
  let vars = map (fun s ->
    try find (fun v -> fst(dest_var v) = s) fvs
    with Failure _ -> beal_mc_fail ("beal_mc_inst: no variable " ^ s)) names in
  fun tms -> INST (zip tms vars) th;;

(* ------------------------------------------------------------------------- *)
(* Part 2: ordinary arithmetic helpers, tables, bounds by powers of two.     *)
(* ------------------------------------------------------------------------- *)

let beal_mc_two62 = power_num (num 2) (num 62);;

let rec beal_mc_bits (x:num) : int =
  let x = abs_num x in
  if x </ beal_mc_two62 then
    (let rec go k n = if n = 0 then k else go (k + 1) (n lsr 1) in
     go 0 (Num.int_of_num x))
  else 62 + beal_mc_bits (quo_num x beal_mc_two62);;

let beal_mc_pow2n k = power_num (num 2) (num k);;

(* floor of log2 for x >= 1 *)

let beal_mc_fl2 x = beal_mc_bits x - 1;;

let rec beal_mc_egcd a b =
  if b =/ num_0 then
    (if a </ num_0 then (minus_num a,num(-1),num_0) else (a,num 1,num_0))
  else
    let q = quo_num a b and r = mod_num a b in
    let (g,u,v) = beal_mc_egcd b r in (g,v,u -/ q */ v);;

let rec beal_mc_coprime_part n h =
  let e = gcd_num n h in
  if e =/ num 1 then n else beal_mc_coprime_part (quo_num n e) h;;

let rec beal_mc_val3 n = if mod_num n (num 3) =/ num_0
                     then 1 + beal_mc_val3 (quo_num n (num 3)) else 0;;

(* floor division and modulus of ordinary integers (divisor positive) *)

let beal_mc_fdiv a b = if a >= 0 then a / b else -((-a + b - 1) / b);;
let beal_mc_fmod a b = a - b * beal_mc_fdiv a b;;
let beal_mc_cdiv a b = -(beal_mc_fdiv (-a) b);;

(* numerals *)

let beal_mc_sn = mk_small_numeral;;

(* |- n < 2 EXP k and |- 2 EXP k <= n for a numeral n *)

let beal_mc_lt_pow2 n k =
  let th1 = beal_mc_nlt n (Array.get beal_mc_pow2_num k) in
  EQ_MP (AP_TERM (mk_comb(beal_mc_nlt_tm,n)) (Array.get beal_mc_pow2_sym k)) th1;;

let beal_mc_pow2_le k n =
  let th1 = beal_mc_nle (Array.get beal_mc_pow2_num k) n in
  EQ_MP (AP_THM (AP_TERM beal_mc_nle_tm (Array.get beal_mc_pow2_sym k)) n) th1;;

(* integer literals against powers of two *)

let beal_mc_vk = `k:num`;;

let beal_mc_ilt_pow2 =
  let ths = map SPEC_ALL (CONJUNCTS BEAL_MORDELL_CERTIFICATE_LT_POW2) in
  let pos = el 0 ths and neg = el 1 ths in
  fun t k ->
    let n = beal_mc_nat t and kt = beal_mc_sn k in
    if beal_mc_is_neg t then INST [n,beal_mc_vn; kt,beal_mc_vk] neg
    else MP (INST [n,beal_mc_vn; kt,beal_mc_vk] pos) (beal_mc_lt_pow2 n k);;

let beal_mc_abs_lt_pow2 =
  let ths = map SPEC_ALL (CONJUNCTS BEAL_MORDELL_CERTIFICATE_ABS_LT_POW2) in
  let pos = el 0 ths and neg = el 1 ths in
  fun t k ->
    let n = beal_mc_nat t and kt = beal_mc_sn k in
    MP (INST [n,beal_mc_vn; kt,beal_mc_vk] (if beal_mc_is_neg t then neg else pos))
       (beal_mc_lt_pow2 n k);;

let beal_mc_pow2_le_abs =
  let ths = map SPEC_ALL (CONJUNCTS BEAL_MORDELL_CERTIFICATE_POW2_LE_ABS) in
  let pos = el 0 ths and neg = el 1 ths in
  fun k t ->
    let n = beal_mc_nat t and kt = beal_mc_sn k in
    MP (INST [n,beal_mc_vn; kt,beal_mc_vk] (if beal_mc_is_neg t then neg else pos))
       (beal_mc_pow2_le k n);;

let beal_mc_vb = `b:num`;;

let beal_mc_abs_le =
  let ths = map SPEC_ALL (CONJUNCTS BEAL_MORDELL_CERTIFICATE_ABS_LE) in
  let pos = el 0 ths and neg = el 1 ths in
  fun t b ->
    let n = beal_mc_nat t in
    MP (INST [n,beal_mc_vn; b,beal_mc_vb] (if beal_mc_is_neg t then neg else pos))
       (beal_mc_nle n b);;

let beal_mc_le_abs =
  let ths = map SPEC_ALL (CONJUNCTS BEAL_MORDELL_CERTIFICATE_LE_ABS) in
  let pos = el 0 ths and neg = el 1 ths in
  fun b t ->
    let n = beal_mc_nat t in
    MP (INST [n,beal_mc_vn; b,beal_mc_vb] (if beal_mc_is_neg t then neg else pos))
       (beal_mc_nle b n);;

let beal_mc_ne_abs =
  let ths = map SPEC_ALL (CONJUNCTS BEAL_MORDELL_CERTIFICATE_NE_ABS) in
  let pos = el 0 ths and neg = el 1 ths in
  let vw = `w:num` in
  fun t w ->
    let n = beal_mc_nat t in
    MP (INST [n,beal_mc_vn; w,vw] (if beal_mc_is_neg t then neg else pos))
       (beal_mc_nne n w);;

let beal_mc_iabs =
  let ths = map SPEC_ALL (CONJUNCTS BEAL_MORDELL_CERTIFICATE_IABS) in
  let pos = el 0 ths and neg = el 1 ths in
  fun t -> INST [beal_mc_nat t,beal_mc_vn] (if beal_mc_is_neg t then neg else pos);;

(* coprimality of two literals by a Bezout identity *)

let beal_mc_bezout =
  let inst = beal_mc_inst BEAL_MORDELL_CERTIFICATE_COP_BEZ ["x"; "y"; "u"; "v"] in
  fun (x:num) (y:num) ->
    let (g,u,v) = beal_mc_egcd x y in
    if not (g =/ num 1) then beal_mc_fail "beal_mc_bezout: not coprime" else
    let ith = inst [beal_mc_lit x; beal_mc_lit y; beal_mc_lit u; beal_mc_lit v] in
    MP ith (beal_mc_atom (lhand(concl ith)));;

(* divisibility of literals by a cofactor: |- n divides w, and the product *)
(* |- n * j = w when one was needed                                         *)

let beal_mc_divides2 =
  let inst = beal_mc_inst BEAL_MORDELL_CERTIFICATE_DIV_MUL ["n"; "j"; "w"] in
  let refl = SPEC_ALL INT_DIVIDES_REFL and zero = SPEC_ALL INT_DIVIDES_0 in
  let vx = hd(frees(concl refl)) and vz = hd(frees(concl zero)) in
  fun (n:num) (w:num) ->
    let ln = beal_mc_lit n in
    if w =/ num_0 then (INST [ln,vz] zero,None) else
    if n =/ w then (INST [ln,vx] refl,None) else
    let j = quo_num w n in
    if not (j */ n =/ w) then beal_mc_fail "beal_mc_divides: not divisible" else
    let lj = beal_mc_lit j in
    let pth = beal_mc_imul ln lj in
    (MP (inst [ln; lj; rand(concl pth)]) pth,Some(pth,j,lj));;

let beal_mc_divides n w = fst(beal_mc_divides2 n w);;

(* rounding by powers of two and cube roots *)

let beal_mc_cdiv_pow2 x k =
  let p = beal_mc_pow2n k in quo_num (x +/ p -/ num 1) p;;

let beal_mc_fdiv_pow2 x k = quo_num x (beal_mc_pow2n k);;

let beal_mc_icbrt_up (n:num) =
  if n <=/ num_0 then num_0 else
  let b = beal_mc_bits n in
  let rec search lo hi =
    if hi -/ lo =/ num 1 then hi else
    let mid = quo_num (lo +/ hi) (num 2) in
    if mid */ mid */ mid >=/ n then search lo mid else search mid hi in
  search num_0 (beal_mc_pow2n ((b + 2) / 3 + 1));;

(* coprimality with 3 *)

let beal_mc_cop3 =
  let c1 = beal_mc_inst (CONJUNCT1 BEAL_MORDELL_CERTIFICATE_COP3) ["M"; "q"]
  and c2 = beal_mc_inst (CONJUNCT2 BEAL_MORDELL_CERTIFICATE_COP3) ["M"; "q"] in
  fun (n:num) ->
    let r = mod_num n (num 3) and q = quo_num n (num 3) in
    if r =/ num_0 || n </ num_0 then beal_mc_fail "beal_mc_cop3" else
    let ith = (if r =/ num 1 then c1 else c2) [beal_mc_lit n; beal_mc_lit q] in
    MP ith (beal_mc_atom (lhand(concl ith)));;

(* powers of 3 as integer literals: |- &3 pow i = &G *)

let beal_mc_pow3 =
  let tbl = Hashtbl.create 100 in
  let pow_tm = `(pow):int->num->int` and three = `&3:int` in
  fun i ->
    try Hashtbl.find tbl i with Not_found ->
      let th = INT_POW_CONV (mk_comb(mk_comb(pow_tm,three),beal_mc_sn i)) in
      Hashtbl.add tbl i th; th;;

(* thresholds of the exponents: for j the least th >= 2 with                *)
(* 2^167 < th^(2j+1), and the two facts                                      *)

let beal_mc_lim167 = beal_mc_pow2n 167;;

let beal_mc_expo_table =
  let tbl = Hashtbl.create 100 in
  let yv = `y:num` and jv = `j:num`
  and pat = `2 EXP 167 < y EXP (2 * j + 1)` in
  fun j ->
    try Hashtbl.find tbl j with Not_found ->
      let e = 2 * j + 1 in
      let rec go y = if power_num (num y) (num e) >/ beal_mc_lim167 then y
                     else go (y + 1) in
      let th = go 2 in
      let tht = beal_mc_sn th in
      let th1 = beal_mc_nprove (mk_comb(mk_comb(beal_mc_nle_tm,beal_mc_sn 2),tht)) in
      let tm2 = subst [tht,yv; beal_mc_sn j,jv] pat in
      let th2 = beal_mc_nprove tm2 in
      let r = (th,tht,th1,th2) in
      Hashtbl.add tbl j r; r;;

(* thresholds for cubes and squares: |- 2 EXP e <= c EXP 3 (or 2), c least *)

let beal_mc_root_table =
  let tbl = Hashtbl.create 100 in
  let cv = `c:num` and ev = `e:num` and gv = `g:num`
  and pat = `2 EXP e <= c EXP g` in
  fun (deg:int) (e:int) ->
    try Hashtbl.find tbl (deg,e) with Not_found ->
      let p = beal_mc_pow2n e in
      let rec go c = if power_num (num c) (num deg) >=/ p then c
                     else go (c + 1) in
      let c = go 1 in
      let ct = beal_mc_sn c in
      let tm = subst [ct,cv; beal_mc_sn e,ev; beal_mc_sn deg,gv] pat in
      let r = (c,ct,beal_mc_nprove tm) in
      Hashtbl.add tbl (deg,e) r; r;;

(* powers D^m as numerals, cached: (value, numeral, |- D EXP m = T) *)

let beal_mc_pow_cache : (int * int,num * term * thm) Hashtbl.t =
  Hashtbl.create 50000;;

let beal_mc_pow =
  let step = beal_mc_inst BEAL_MORDELL_CERTIFICATE_POW_STEP
               ["D"; "m"; "m'"; "tn"; "tn'"] in
  let exp_tm = `(EXP)` and suc_tm = `SUC` in
  let rec pow d m =
    try Hashtbl.find beal_mc_pow_cache (d,m) with Not_found ->
      let r =
        if m <= 5 || not (Hashtbl.mem beal_mc_pow_cache (d,m - 1)) then
          (let th = NUM_EXP_CONV
                     (mk_comb(mk_comb(exp_tm,beal_mc_sn d),beal_mc_sn m)) in
           (power_num (num d) (num m),rand(concl th),th))
        else
          (let (t0,n0,th0) = pow d (m - 1) in
           let dt = beal_mc_sn d in
           let th1 = beal_mc_nmul n0 dt in
           let n1 = rand(concl th1) in
           let ith = step [dt; beal_mc_sn (m - 1); beal_mc_sn m; n0; n1] in
           let th = MP ith (CONJ th0 (CONJ
                      (NUM_SUC_CONV (mk_comb(suc_tm,beal_mc_sn (m - 1)))) th1)) in
           (t0 */ num d,n1,th)) in
      Hashtbl.add beal_mc_pow_cache (d,m) r; r in
  pow;;

(* residues modulo 9 of powers: |- (&r pow m == &v) (mod &9) *)

let beal_mc_pow9 =
  let tbl = Hashtbl.create 500 in
  let rv = `r:int` and mv = `m:num` and vv = `v:int`
  and pat = `((r:int) pow m == v) (mod &9)` in
  fun (r:int) (m:int) ->
    try Hashtbl.find tbl (r,m) with Not_found ->
      let v = Num.int_of_num (mod_num (power_num (num r) (num m)) (num 9)) in
      let tm = subst [beal_mc_ilit r,rv; beal_mc_sn m,mv; beal_mc_ilit v,vv] pat in
      let th = EQT_ELIM((REWRITE_CONV[GSYM INT_REM_EQ] THENC
                         INT_REDUCE_CONV) tm) in
      let res = (v,th) in
      Hashtbl.add tbl (r,m) res; res;;

(* the residue conditions of the sieve: for r in 0..8, v in 1..8 with r <> v *)
(* and r + v <> 9                                                            *)

let beal_mc_res9 =
  let tbl = Hashtbl.create 100 in
  let rv = `r:int` and vv = `v:int`
  and pat = `~(r:int = v) /\ ~(r + v = &9) /\ &0 <= r /\ r < &9` in
  fun (r:int) (v:int) ->
    try Hashtbl.find tbl (r,v) with Not_found ->
      let tm = subst [beal_mc_ilit r,rv; beal_mc_ilit v,vv] pat in
      let th = EQT_ELIM(INT_REDUCE_CONV tm) in
      Hashtbl.add tbl (r,v) th; th;;

(* closed facts of small natural numbers, remembered by a key *)

let beal_mc_memo : (int list,thm) Hashtbl.t = Hashtbl.create 50000;;

let beal_mc_memo_nprove key tm =
  try Hashtbl.find beal_mc_memo key with Not_found ->
    let th = beal_mc_nprove tm in
    Hashtbl.add beal_mc_memo key th; th;;
