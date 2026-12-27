(* ========================================================================= *)
(* Beal's conjecture, signature (3,4,7): the engine of the local scan of the *)
(* initial lattice at 4, 5 and 9 (a computation), second of three files      *)
(* (beal_klein_initial_local_lemmas, _tools, _run). OCaml functions only; no *)
(* theorem is proved when the file loads.                                    *)
(*                                                                           *)
(* LOADED FROM THE MIDDLE OF Beal/beal_klein_initial_local.ml; it cannot be  *)
(* loaded alone (see Beal/beal_klein_initial_local_lemmas.ml).               *)
(*                                                                           *)
(* beal_kil_check proves |- beal_klein_initial_check c for a configuration   *)
(* c = (n,p,k,mask,left,right). The method, with what a step costs:          *)
(*                                                                           *)
(* - Residues. All values are residues modulo n (or k, or p), written as     *)
(*   literals &0, ..., &8. beal_kil_ceval proves (e == &c) (mod &m) for a    *)
(*   closed expression e from tables of the operations on residues, which    *)
(*   are filled on demand by INT_REDUCE_CONV (at most 81 entries for each    *)
(*   operation and modulus).                                                 *)
(* - Programs. The forms of Beal/beal_klein_initial_local_lemmas.ml are cut  *)
(*   into steps of a few fixed shapes (beal_kil_shapes: a * b + c * d,       *)
(*   a * b - c * d, s + a * b, ...). beal_kil_extract returns, for an        *)
(*   expression, a variable v and the theorem (expression == v) (mod n)      *)
(*   whose hypotheses are the steps (shape of earlier variables == new       *)
(*   variable) (mod n); equal steps are shared. A chain is such a theorem    *)
(*   with its hypotheses discharged in order: first those of the label (the  *)
(*   multiples of the entries of the tensor), as implications, then those of *)
(*   the vector, as one conjunction. There are three chains: the value q (17 *)
(*   steps at a vector), the values h, g3 and the adjugate of M (55 steps:   *)
(*   20 for the ten contractions, 12 for M, 6 for the adjugate, 2 for h, 15  *)
(*   for g3), and BEAL_KLEIN_INITIAL_LOCAL_VAL_INTRO with its hypotheses on  *)
(*   the division by 3 and on the quadratic form of the adjugate turned into *)
(*   11 steps.                                                               *)
(* - A vector costs: the values of all variables by OCaml arithmetic; three  *)
(*   instantiations of chains by these residues; for each step the entry of  *)
(*   the table of its shape at its residues (a hash table for each modulus,  *)
(*   filled on demand through beal_kil_ceval), joined by CONJ; and           *)
(*   about ten applications of MP. The index, the bit of the mask and the    *)
(*   flags are tables on the 64, 125 or 243 indices.                         *)
(*   Only one vector of each class under multiplication by the units modulo  *)
(*   n is treated in this way (36 of 64, 32 of 125, 131 of 729): at c v the  *)
(*   residues are c^4 q, c^6 h, c^14 t                                       *)
(*   (BEAL_KLEIN_INITIAL_LOCAL_VAL_SCALE; one instantiation and six          *)
(*   applications of MP).                                                    *)
(* - A label costs: its relevance (three tests on residues); if relevant,    *)
(*   the tensor as 15 polynomials at the label, reduced by beal_kil_ceval,   *)
(*   the three chains at the label, all vectors of the box (a lemma with     *)
(*   n^3 hypotheses made once, beal_kil_box), and the sets for the flagged   *)
(*   vectors, chosen by inspection of the indices found.                     *)
(* Nothing is trusted: every value computed by OCaml only selects a table    *)
(* entry or a lemma, and a wrong value makes an inference fail.              *)
(*                                                                           *)
(* OCaml values: beal_kil_... . Priority: int.                               *)
(* ========================================================================= *)

needs "Beal/beal_klein_initial_local_lemmas.ml";;

prioritize_num();;
prioritize_int();;

(* ------------------------------------------------------------------------- *)
(* Part 1. Arithmetic of residues: closed expressions modulo m, from tables  *)
(* of the operations on residues.                                            *)
(* ------------------------------------------------------------------------- *)

let beal_kil_cast_tm = `int_of_num`;;
let beal_kil_lits =
  Array.init 16 (fun i -> mk_comb(beal_kil_cast_tm,mk_small_numeral i));;
let beal_kil_nums = Array.init 256 (fun i -> mk_small_numeral i);;

let beal_kil_is_lit tm =
  match tm with
    Comb(Const("int_of_num",_),Comb(Const("NUMERAL",_),_)) -> true
  | Comb(Const("int_neg",_),
         Comb(Const("int_of_num",_),Comb(Const("NUMERAL",_),_))) -> true
  | _ -> false;;

let beal_kil_dest_lit tm : int =
  match tm with
    Comb(Const("int_of_num",_),n) -> Num.int_of_num (dest_numeral n)
  | Comb(Const("int_neg",_),Comb(Const("int_of_num",_),n)) ->
      - (Num.int_of_num (dest_numeral n))
  | _ -> beal_kil_fail "dest_lit";;

let beal_kil_cong_tm = `(==):int->int->(int->int->bool)->bool`
and beal_kil_mod_tm = `int_mod`;;

let beal_kil_mk_cong a b nn =
  mk_comb(mk_comb(mk_comb(beal_kil_cong_tm,a),b),mk_comb(beal_kil_mod_tm,nn));;

let beal_kil_dest_cong tm =
  match tm with
    Comb(Comb(Comb(Const("==",_),a),b),Comb(Const("int_mod",_),n)) -> (a,b,n)
  | _ -> beal_kil_fail "dest_cong";;

let beal_kil_add_tm = `int_add` and beal_kil_sub_tm = `int_sub`
and beal_kil_mul_tm = `int_mul` and beal_kil_neg_tm = `int_neg`
and beal_kil_pow_tm = `int_pow` and beal_kil_rem_tm = `(rem)`;;

let beal_kil_va = `a:int` and beal_kil_vb = `b:int` and beal_kil_vc = `c:int`
and beal_kil_vn = `n:int` and beal_kil_vk = `k:num`
and beal_kil_vw = `w:int`;;

let beal_kil_rules =
  Array.of_list
   (map SPEC_ALL (CONJUNCTS BEAL_KLEIN_INITIAL_LOCAL_CONG_RULES));;

let beal_kil_r_refl = beal_kil_rules.(0)
and beal_kil_r_trans = beal_kil_rules.(1)
and beal_kil_r_add = beal_kil_rules.(2)
and beal_kil_r_sub = beal_kil_rules.(3)
and beal_kil_r_mul = beal_kil_rules.(4)
and beal_kil_r_neg = beal_kil_rules.(5)
and beal_kil_r_pow = beal_kil_rules.(6)
and beal_kil_r_rem = beal_kil_rules.(7)
and beal_kil_r_eq = beal_kil_rules.(8);;

(* A modulus with its tables.                                                *)

type beal_kil_ctx =
 { cx_m : int;
   cx_mt : term;
   cx_prim : (int,thm * int) Hashtbl.t;
   cx_lit : (int,thm * int) Hashtbl.t;
   cx_pow : (int,thm * int) Hashtbl.t;
   cx_ops : (int,thm) Hashtbl.t };;

let beal_kil_new_ctx (m:int) : beal_kil_ctx =
  { cx_m = m;
    cx_mt = mk_comb(beal_kil_cast_tm,mk_small_numeral m);
    cx_prim = Hashtbl.create 1000;
    cx_lit = Hashtbl.create 100;
    cx_pow = Hashtbl.create 100;
    cx_ops = Hashtbl.create 20000 };;

let beal_kil_refl (cx:beal_kil_ctx) (tm:term) : thm =
  INST [tm,beal_kil_vx; cx.cx_mt,beal_kil_vn] beal_kil_r_refl;;

let beal_kil_trans (cx:beal_kil_ctx) (th1:thm) (th2:thm) : thm =
  let (x,y,_) = beal_kil_dest_cong (concl th1) in
  let (_,z,_) = beal_kil_dest_cong (concl th2) in
  MP (MP (INST [x,beal_kil_vx; y,beal_kil_vy; z,beal_kil_vz;
                cx.cx_mt,beal_kil_vn] beal_kil_r_trans) th1) th2;;

(* |- (tm == &c) (mod &m) with 0 <= c < m, for a closed term, by evaluation  *)
(* of its remainder                                                          *)

let beal_kil_by_rem (cx:beal_kil_ctx) (tm:term) : thm * int =
  let th0 = INT_REDUCE_CONV
              (mk_comb(mk_comb(beal_kil_rem_tm,tm),cx.cx_mt)) in
  let c = beal_kil_dest_lit (rand(concl th0)) in
  if c < 0 || c >= cx.cx_m then beal_kil_fail "by_rem" else
  (MP (INST [tm,beal_kil_vx; beal_kil_lits.(c),beal_kil_vc;
             cx.cx_mt,beal_kil_vn] beal_kil_r_rem) th0,c);;

(* |- (&a op &b == &c) (mod &m) for residues a, b; op = 0 (+), 1 (-), 2 (x) *)

let beal_kil_prim (cx:beal_kil_ctx) (op:int) (a:int) (b:int) : thm * int =
  let key = (op * 16 + a) * 16 + b in
  try Hashtbl.find cx.cx_prim key with Not_found ->
    let optm = if op = 0 then beal_kil_add_tm
               else if op = 1 then beal_kil_sub_tm else beal_kil_mul_tm in
    let r = beal_kil_by_rem cx
             (mk_comb(mk_comb(optm,beal_kil_lits.(a)),beal_kil_lits.(b))) in
    Hashtbl.add cx.cx_prim key r; r;;

let beal_kil_prim_neg (cx:beal_kil_ctx) (a:int) : thm * int =
  let key = 3 * 256 + a in
  try Hashtbl.find cx.cx_prim key with Not_found ->
    let r = beal_kil_by_rem cx (mk_comb(beal_kil_neg_tm,beal_kil_lits.(a))) in
    Hashtbl.add cx.cx_prim key r; r;;

let beal_kil_prim_pow (cx:beal_kil_ctx) (a:int) (k:term) : thm * int =
  let key = a * 1024 + Num.int_of_num (dest_numeral k) in
  try Hashtbl.find cx.cx_pow key with Not_found ->
    let r = beal_kil_by_rem cx
             (mk_comb(mk_comb(beal_kil_pow_tm,beal_kil_lits.(a)),k)) in
    Hashtbl.add cx.cx_pow key r; r;;

let beal_kil_prim_lit (cx:beal_kil_ctx) (tm:term) : thm * int =
  let v = beal_kil_dest_lit tm in
  if 0 <= v && v < cx.cx_m then (beal_kil_refl cx tm,v) else
  try Hashtbl.find cx.cx_lit v with Not_found ->
    let r = beal_kil_by_rem cx tm in
    Hashtbl.add cx.cx_lit v r; r;;

(* |- (tm == &c) (mod &m) for a closed expression in literals with +, -, x, *)
(* negation and powers with numeral exponents                                *)

let rec beal_kil_ceval (cx:beal_kil_ctx) (tm:term) : thm * int =
  if beal_kil_is_lit tm then beal_kil_prim_lit cx tm else
  match tm with
    Comb(Comb(Const("int_pow",_),x),k) ->
      let (thx,a) = beal_kil_ceval cx x in
      let (thp,c) = beal_kil_prim_pow cx a k in
      let th1 = MP (INST [x,beal_kil_vx; beal_kil_lits.(a),beal_kil_va;
                          k,beal_kil_vk; cx.cx_mt,beal_kil_vn]
                         beal_kil_r_pow) thx in
      (beal_kil_trans cx th1 thp,c)
  | Comb(Comb(Const(name,_),x),y) ->
      let (op,rule) =
        if name = "int_add" then (0,beal_kil_r_add)
        else if name = "int_sub" then (1,beal_kil_r_sub)
        else if name = "int_mul" then (2,beal_kil_r_mul)
        else beal_kil_fail ("ceval: " ^ name) in
      let (thx,a) = beal_kil_ceval cx x and (thy,b) = beal_kil_ceval cx y in
      let (thp,c) = beal_kil_prim cx op a b in
      let th1 = MP (MP (INST [x,beal_kil_vx; beal_kil_lits.(a),beal_kil_va;
                              y,beal_kil_vy; beal_kil_lits.(b),beal_kil_vb;
                              cx.cx_mt,beal_kil_vn] rule) thx) thy in
      (beal_kil_trans cx th1 thp,c)
  | Comb(Const("int_neg",_),x) ->
      let (thx,a) = beal_kil_ceval cx x in
      let (thp,c) = beal_kil_prim_neg cx a in
      let th1 = MP (INST [x,beal_kil_vx; beal_kil_lits.(a),beal_kil_va;
                          cx.cx_mt,beal_kil_vn] beal_kil_r_neg) thx in
      (beal_kil_trans cx th1 thp,c)
  | _ -> beal_kil_fail ("ceval: " ^ string_of_term tm);;

(* ------------------------------------------------------------------------- *)
(* Part 2. Programs. An expression is cut into steps of a few fixed shapes;  *)
(* each step is a hypothesis (shape of atoms == new variable) (mod m), so    *)
(* that the expression is congruent to a variable under these hypotheses.    *)
(* At run time the variables are instantiated by residues and each           *)
(* hypothesis is an entry of the table of its shape.                         *)
(* ------------------------------------------------------------------------- *)

let beal_kil_qs =
  Array.init 4
   (fun i -> mk_var("q%" ^ string_of_int (i + 1),beal_kil_int_ty));;

let beal_kil_two_tm = beal_kil_lits.(2);;

(* shapes: number (1..15), pattern, pattern variables *)

let beal_kil_shapes =
  let q i = beal_kil_qs.(i - 1) in
  let mul a b = mk_comb(mk_comb(beal_kil_mul_tm,a),b)
  and add a b = mk_comb(mk_comb(beal_kil_add_tm,a),b)
  and sub a b = mk_comb(mk_comb(beal_kil_sub_tm,a),b)
  and neg a = mk_comb(beal_kil_neg_tm,a) in
  [| (0,q 1,[]);
     (1,add (mul (q 1) (q 2)) (mul (q 3) (q 4)),[q 1; q 2; q 3; q 4]);
     (2,sub (mul (q 1) (q 2)) (mul (q 3) (q 4)),[q 1; q 2; q 3; q 4]);
     (3,neg (add (q 1) (mul (q 2) (q 3))),[q 1; q 2; q 3]);
     (4,neg (add (q 1) (mul beal_kil_two_tm (q 2))),[q 1; q 2]);
     (5,add (q 1) (mul (q 2) (q 3)),[q 1; q 2; q 3]);
     (6,add (mul (q 1) (q 2)) (q 3),[q 1; q 2; q 3]);
     (7,mul (q 1) (q 2),[q 1; q 2]);
     (8,add (q 1) (q 2),[q 1; q 2]);
     (9,sub (q 1) (q 2),[q 1; q 2]);
     (10,neg (q 1),[q 1]) |];;

let beal_kil_decompose (tm:term) : int * term list =
  match tm with
    Comb(Const("int_neg",_),
         Comb(Comb(Const("int_add",_),s),
              Comb(Comb(Const("int_mul",_),a),b))) ->
      if a = beal_kil_two_tm then (4,[s; b]) else (3,[s; a; b])
  | Comb(Comb(Const("int_add",_),Comb(Comb(Const("int_mul",_),a),b)),
         Comb(Comb(Const("int_mul",_),c),d)) -> (1,[a; b; c; d])
  | Comb(Comb(Const("int_sub",_),Comb(Comb(Const("int_mul",_),a),b)),
         Comb(Comb(Const("int_mul",_),c),d)) -> (2,[a; b; c; d])
  | Comb(Comb(Const("int_add",_),s),Comb(Comb(Const("int_mul",_),a),b)) ->
      (5,[s; a; b])
  | Comb(Comb(Const("int_add",_),Comb(Comb(Const("int_mul",_),a),b)),s) ->
      (6,[a; b; s])
  | Comb(Comb(Const("int_mul",_),a),b) -> (7,[a; b])
  | Comb(Comb(Const("int_add",_),a),b) -> (8,[a; b])
  | Comb(Comb(Const("int_sub",_),a),b) -> (9,[a; b])
  | Comb(Const("int_neg",_),a) -> (10,[a])
  | _ -> beal_kil_fail ("decompose: " ^ string_of_term tm);;

(* |- (pat[subterms] == pat[atoms]) (mod m) from the congruences of the      *)
(* subterms                                                                  *)

let rec beal_kil_scong (cx:beal_kil_ctx) (env:(term * thm) list) (pat:term)
    : thm =
  if is_var pat then assoc pat env
  else if beal_kil_is_lit pat then beal_kil_refl cx pat else
  match pat with
    Comb(Comb(Const(name,_),p1),p2) ->
      let rule = if name = "int_add" then beal_kil_r_add
                 else if name = "int_sub" then beal_kil_r_sub
                 else if name = "int_mul" then beal_kil_r_mul
                 else beal_kil_fail "scong" in
      let th1 = beal_kil_scong cx env p1 and th2 = beal_kil_scong cx env p2 in
      let (x,a,_) = beal_kil_dest_cong (concl th1)
      and (y,b,_) = beal_kil_dest_cong (concl th2) in
      MP (MP (INST [x,beal_kil_vx; a,beal_kil_va; y,beal_kil_vy;
                    b,beal_kil_vb; cx.cx_mt,beal_kil_vn] rule) th1) th2
  | Comb(Const("int_neg",_),p1) ->
      let th1 = beal_kil_scong cx env p1 in
      let (x,a,_) = beal_kil_dest_cong (concl th1) in
      MP (INST [x,beal_kil_vx; a,beal_kil_va; cx.cx_mt,beal_kil_vn]
               beal_kil_r_neg) th1
  | _ -> beal_kil_fail "scong";;

(* A step: the shape, its atoms (variables or literals), the new variable    *)
(* and the hypothesis as an assumption; a step is of the label if all its    *)
(* atoms are (the entries of the tensor and what is computed from them).     *)

type beal_kil_step =
 { sp_shape : int;
   sp_atoms : term list;
   sp_out : term;
   sp_hyp : thm;
   sp_label : bool };;

type beal_kil_prog =
 { pg_ctx : beal_kil_ctx;
   pg_prefix : string;
   mutable pg_count : int;
   mutable pg_steps : beal_kil_step list;        (* newest first *)
   pg_tbl : (term,beal_kil_step) Hashtbl.t;
   mutable pg_lvars : term list };;

let beal_kil_new_prog (cx:beal_kil_ctx) (prefix:string) (lvars:term list)
    : beal_kil_prog =
  { pg_ctx = cx; pg_prefix = prefix; pg_count = 0; pg_steps = [];
    pg_tbl = Hashtbl.create 200; pg_lvars = lvars };;

(* the atom to which the expression is congruent, with the theorem           *)
(* hypotheses |- (tm == atom) (mod m)                                        *)

let rec beal_kil_extract (pg:beal_kil_prog) (tm:term) : term * thm =
  let cx = pg.pg_ctx in
  if is_var tm || beal_kil_is_lit tm then (tm,beal_kil_refl cx tm) else
  let (sh,subs) = beal_kil_decompose tm in
  let (_,pat,qs) = beal_kil_shapes.(sh) in
  let res = map (beal_kil_extract pg) subs in
  let atoms = map fst res in
  let inst = vsubst (zip atoms qs) pat in
  let th1 = beal_kil_scong cx (zip qs (map snd res)) pat in
  let st =
    try Hashtbl.find pg.pg_tbl inst with Not_found ->
      let v = (pg.pg_count <- pg.pg_count + 1;
               mk_var(pg.pg_prefix ^ string_of_int pg.pg_count,
                      beal_kil_int_ty)) in
      let lab = forall (fun a -> beal_kil_is_lit a || mem a pg.pg_lvars)
                       atoms in
      let st = { sp_shape = sh; sp_atoms = atoms; sp_out = v;
                 sp_hyp = ASSUME (beal_kil_mk_cong inst v cx.cx_mt);
                 sp_label = lab } in
      (if lab then pg.pg_lvars <- v :: pg.pg_lvars);
      pg.pg_steps <- st :: pg.pg_steps;
      Hashtbl.add pg.pg_tbl inst st; st in
  (st.sp_out,beal_kil_trans cx th1 st.sp_hyp);;

(* The steps at run time: slots of an array of residues for the variables.   *)

type beal_kil_rop =
 { ro_ctx : beal_kil_ctx;
   ro_shape : int;
   ro_args : int array;          (* slot, or -(v+1) for the literal v *)
   ro_out : int;
   ro_fn : int array -> int;
   ro_buf : int array };;

let rec beal_kil_compile (pat:term) : int array -> int =
  if is_var pat then
    let rec find i = if beal_kil_qs.(i) = pat then i else find (i + 1) in
    let i = find 0 in (fun b -> Array.get b i)
  else if beal_kil_is_lit pat then
    let v = beal_kil_dest_lit pat in (fun b -> v)
  else match pat with
    Comb(Comb(Const(name,_),p1),p2) ->
      let f1 = beal_kil_compile p1 and f2 = beal_kil_compile p2 in
      if name = "int_add" then (fun b -> f1 b + f2 b)
      else if name = "int_sub" then (fun b -> f1 b - f2 b)
      else if name = "int_mul" then (fun b -> f1 b * f2 b)
      else beal_kil_fail "compile"
  | Comb(Const("int_neg",_),p1) ->
      let f1 = beal_kil_compile p1 in (fun b -> - (f1 b))
  | _ -> beal_kil_fail "compile";;

let beal_kil_shape_fns =
  Array.map (fun (_,pat,_) -> beal_kil_compile pat) beal_kil_shapes;;

(* slots *)

type beal_kil_slots =
 { mutable sl_n : int; sl_tbl : (term,int) Hashtbl.t };;

let beal_kil_new_slots () = { sl_n = 0; sl_tbl = Hashtbl.create 500 };;

let beal_kil_slot (sl:beal_kil_slots) (v:term) : int =
  try Hashtbl.find sl.sl_tbl v with Not_found ->
    let i = sl.sl_n in
    (sl.sl_n <- i + 1; Hashtbl.add sl.sl_tbl v i; i);;

let beal_kil_mk_rop (cx:beal_kil_ctx) (sl:beal_kil_slots) (sh:int)
    (atoms:term list) (out:term) : beal_kil_rop =
  let arg a =
    if beal_kil_is_lit a then
      let v = beal_kil_dest_lit a in
      if v < 0 || v > 15 then beal_kil_fail "mk_rop: literal" else -(v + 1)
    else beal_kil_slot sl a in
  { ro_ctx = cx; ro_shape = sh;
    ro_args = Array.of_list (map arg atoms);
    ro_out = beal_kil_slot sl out;
    ro_fn = beal_kil_shape_fns.(sh);
    ro_buf = Array.make (length atoms) 0 };;

let beal_kil_rop_of_step (cx:beal_kil_ctx) (sl:beal_kil_slots)
    (st:beal_kil_step) : beal_kil_rop =
  beal_kil_mk_rop cx sl st.sp_shape st.sp_atoms st.sp_out;;

(* the values: run the steps in order *)

let beal_kil_compute (ops:beal_kil_rop array) (env:int array) : unit =
  for j = 0 to Array.length ops - 1 do
    let r = Array.get ops j in
    let buf = r.ro_buf and args = r.ro_args in
    for i = 0 to Array.length args - 1 do
      let a = Array.get args i in
      Array.set buf i (if a >= 0 then Array.get env a else -a - 1)
    done;
    let m = r.ro_ctx.cx_m in
    let v = (r.ro_fn buf) mod m in
    Array.set env r.ro_out (if v < 0 then v + m else v)
  done;;

(* the table entry of a step at the present values; its conclusion is made   *)
(* of the same subterms as the instances of the chains                       *)

let beal_kil_entry (r:beal_kil_rop) (env:int array) : thm =
  let buf = r.ro_buf and args = r.ro_args in
  let key = ref r.ro_shape in
  for i = 0 to Array.length args - 1 do
    let a = Array.get args i in
    let v = if a >= 0 then Array.get env a else -a - 1 in
    Array.set buf i v; key := !key * 16 + v
  done;
  let cx = r.ro_ctx in
  try Hashtbl.find cx.cx_ops !key with Not_found ->
    let (_,pat,qs) = beal_kil_shapes.(r.ro_shape) in
    let closed = vsubst (map2 (fun q v -> (beal_kil_lits.(v),q)) qs
                              (Array.to_list buf)) pat in
    let (th,c) = beal_kil_ceval cx closed in
    if c <> Array.get env r.ro_out then beal_kil_fail "entry" else
    let th' = EQ_MP (REFL (beal_kil_mk_cong closed beal_kil_lits.(c) cx.cx_mt))
                    th in
    (Hashtbl.add cx.cx_ops !key th'; th');;

(* ------------------------------------------------------------------------- *)
(* Part 3. The three chains of a configuration: the value q; the values h,   *)
(* g3 and the adjugate of M; and the value of the scan at the vector.        *)
(* ------------------------------------------------------------------------- *)

let beal_kil_flat (tm:term) : term list = striplist dest_pair tm;;

(* A chain: l1 ==> ... ==> lk ==> ... ==> (v1 /\ ... /\ vm) ==> ... ==> c    *)
(* with the steps of the label l1, ..., lk and the steps of the vector       *)
(* v1, ..., vm; the variables of the label and of the vector with their      *)
(* slots (the flag says that the variable is a natural number).              *)

type beal_kil_chain =
 { ch_thm : thm;
   ch_lvars : (term * int) list;
   ch_lops : beal_kil_rop array;
   ch_vvars : (term * int * bool) array;
   ch_vops : beal_kil_rop array };;

let beal_kil_eq_cong (cx:beal_kil_ctx) (the:thm) (thc:thm) : thm =
  let (x,y) = dest_eq(concl the) in
  let (_,z,_) = beal_kil_dest_cong (concl thc) in
  MP (MP (INST [x,beal_kil_vx; y,beal_kil_vy; z,beal_kil_vz;
                cx.cx_mt,beal_kil_vn] beal_kil_r_eq) the) thc;;

let beal_kil_split_steps (pg:beal_kil_prog) =
  let steps = rev pg.pg_steps in
  (filter (fun st -> st.sp_label) steps,
   filter (fun st -> not st.sp_label) steps);;

let beal_kil_xyz = [beal_kil_vx; beal_kil_vy; beal_kil_vz];;

(* the variables in the order of the number of their occurrences in the      *)
(* theorem (an instantiation looks each occurrence up in the list)           *)

let beal_kil_sort_vars (th:thm) (vars:term list) : term list =
  let tbl = Hashtbl.create 200 in
  let rec go tm =
    match tm with
      Var(_,_) ->
        Hashtbl.replace tbl tm
          (1 + (try Hashtbl.find tbl tm with Not_found -> 0))
    | Comb(a,b) -> go a; go b
    | Abs(_,b) -> go b
    | Const(_,_) -> () in
  go (concl th);
  let cnt v = try Hashtbl.find tbl v with Not_found -> 0 in
  map snd (sort (fun (a,_) (b,_) -> a > b) (map (fun v -> (cnt v,v)) vars));;

(* the hypotheses hs of th, which are the steps of the vector, as one        *)
(* conjunction, discharged                                                   *)

let beal_kil_disch_conj (hs:term list) (th:thm) : thm =
  let cjt = list_mk_conj hs in
  DISCH cjt (itlist PROVE_HYP (CONJUNCTS (ASSUME cjt)) th);;

let beal_kil_chain_of (cx:beal_kil_ctx) (sl:beal_kil_slots)
    (pg:beal_kil_prog) (th:thm) : beal_kil_chain =
  let (ls,vs) = beal_kil_split_steps pg in
  let th' = itlist (fun st th -> DISCH (concl st.sp_hyp) th) ls
    (beal_kil_disch_conj (map (fun st -> concl st.sp_hyp) vs) th) in
  if hyp th' <> [] then beal_kil_fail "chain_of: hypotheses" else
  { ch_thm = th';
    ch_lvars = map (fun v -> (v,beal_kil_slot sl v))
                   (beal_kil_cvars @ map (fun st -> st.sp_out) ls);
    ch_lops = Array.of_list (map (beal_kil_rop_of_step cx sl) ls);
    ch_vvars = Array.of_list (map (fun v -> (v,beal_kil_slot sl v,false))
      (beal_kil_sort_vars th'
        (beal_kil_xyz @ map (fun st -> st.sp_out) vs)));
    ch_vops = Array.of_list (map (beal_kil_rop_of_step cx sl) vs) };;

(* the value q: the chain and the variable of the value *)

let beal_kil_q_chain (cx:beal_kil_ctx) (sl:beal_kil_slots)
    : beal_kil_chain * term =
  let pg = beal_kil_new_prog cx "u" beal_kil_cvars in
  let (rq,th) = beal_kil_extract pg
                  (rand(concl BEAL_KLEIN_INITIAL_LOCAL_EXACT_Q)) in
  let qf = beal_kil_eq_cong cx BEAL_KLEIN_INITIAL_LOCAL_EXACT_Q th in
  (beal_kil_chain_of cx sl pg qf,rq);;

(* the values h, g3 and the adjugate: the chain and the variables of h, of   *)
(* the three entries of g3 and of the nine entries of the adjugate           *)

let beal_kil_main_chain (cx:beal_kil_ctx) (sl:beal_kil_slots)
    : beal_kil_chain * term * term list * term list =
  let pg = beal_kil_new_prog cx "v" beal_kil_cvars in
  let tha = BEAL_KLEIN_INITIAL_LOCAL_FORM_ADJ
  and thh = BEAL_KLEIN_INITIAL_LOCAL_FORM_H
  and thg = BEAL_KLEIN_INITIAL_LOCAL_FORM_G3 in
  let aes = beal_kil_flat (rand(concl tha)) in
  let ares = map (beal_kil_extract pg) aes in
  let (rh,hth) = beal_kil_extract pg (rand(concl thh)) in
  let ges = beal_kil_flat (rand(concl thg)) in
  let gres = map (beal_kil_extract pg) ges in
  let hf = beal_kil_eq_cong cx thh hth in
  let gf = rev_itlist (fun th1 th -> MP th th1) (map snd gres)
    (MP (SPECL ([cx.cx_mt; lhand(concl thg)] @ ges @ map fst gres)
               BEAL_KLEIN_INITIAL_LOCAL_VEC_INTRO) thg) in
  let af = rev_itlist (fun th1 th -> MP th th1) (map snd ares)
    (MP (SPECL ([cx.cx_mt; lhand(concl tha)] @ aes @ map fst ares)
               BEAL_KLEIN_INITIAL_LOCAL_MAT_INTRO) tha) in
  (beal_kil_chain_of cx sl pg (CONJ hf (CONJ gf af)),
   rh,map fst gres,map fst ares);;

(* The residues at the vector: BEAL_KLEIN_INITIAL_LOCAL_VAL_INTRO for the    *)
(* moduli n and k, given the cancellation property and that n divides 20 or  *)
(* 3 divides n. The chain is                                                 *)
(*   (B == tensor) ==> (q == rq) ==> (h == rh) /\ (g3 == ..) /\ (adj == ..)  *)
(*   ==> steps ==> val n k B (x,y,z) rq rh rt                                *)

let beal_kil_bvar = `B:beal_klein_iform` and beal_kil_ivar_i = `i:num`;;

let beal_kil_fin_chain (cx:beal_kil_ctx) (cxk:beal_kil_ctx)
    (sl:beal_kil_slots) (nt:term) (kt:term) (cancel:thm) (disj:thm)
    (rq:term) (rh:term) (gs:term list) (as9:term list) : beal_kil_chain =
  let a6 = match as9 with
      [a11;a12;a13;a21;a22;a23;a31;a32;a33] ->
        if a12 = a21 && a13 = a31 && a23 = a32 then [a11;a12;a13;a22;a23;a33]
        else beal_kil_fail "fin_chain: symmetry"
    | _ -> beal_kil_fail "fin_chain" in
  let thx = INST (zip a6 beal_kil_avars) BEAL_KLEIN_INITIAL_LOCAL_EXACT_THAT in
  let pg = beal_kil_new_prog cxk "w" [] in
  let (rt,tht) = beal_kil_extract pg (rand(concl thx)) in
  let that = beal_kil_eq_cong cxk thx tht in
  let th0 = SPECL ([nt; kt; beal_kil_bvar; beal_kil_cc; beal_kil_vv; rq; rh] @
                   gs @ [beal_kil_symm a6] @ beal_kil_evars @ [rt])
                  BEAL_KLEIN_INITIAL_LOCAL_VAL_INTRO in
  let cjs = conjuncts(lhand(concl th0)) in
  let th1 = UNDISCH_ALL (PURE_REWRITE_RULE[IMP_CONJ] th0) in
  let th2 = PROVE_HYP cancel (PROVE_HYP disj (PROVE_HYP that th1)) in
  let lf = el 2 cjs and qf = el 3 cjs and hf = el 4 cjs and gf = el 5 cjs
  and af = el 6 cjs and thirds = [el 7 cjs; el 8 cjs; el 9 cjs] in
  let cjt = mk_conj(hf,mk_conj(gf,af)) in
  let cj = ASSUME cjt in
  let th3 = PROVE_HYP (CONJUNCT1 cj)
             (PROVE_HYP (CONJUNCT1(CONJUNCT2 cj))
               (PROVE_HYP (CONJUNCT2(CONJUNCT2 cj)) th2)) in
  let (_,vs) = beal_kil_split_steps pg in
  let th4 = itlist DISCH [lf; qf; cjt]
    (beal_kil_disch_conj (thirds @ map (fun st -> concl st.sp_hyp) vs) th3) in
  if hyp th4 <> [] then beal_kil_fail "fin_chain: hypotheses" else
  let three = beal_kil_lits.(3) in
  let tops = map2 (fun e g -> beal_kil_mk_rop cx sl 7 [three; e] g)
                  beal_kil_evars gs in
  let vvars = beal_kil_sort_vars th4
    (beal_kil_xyz @ [rq; rh] @ gs @ a6 @ beal_kil_evars @
     map (fun st -> st.sp_out) vs) in
  { ch_thm = th4;
    ch_lvars = map (fun v -> (v,beal_kil_slot sl v)) beal_kil_cvars;
    ch_lops = [||];
    ch_vvars = Array.of_list
      (map (fun v -> (v,beal_kil_slot sl v,false)) vvars);
    ch_vops = Array.of_list
      (tops @ map (beal_kil_rop_of_step cxk sl) vs) };;

(* instantiation of the variables of a chain by the present values *)

let beal_kil_theta (vars:(term * int * bool) array) (env:int array)
    : (term * term) list =
  let rec go i acc =
    if i < 0 then acc else
    let (v,s,isnum) = Array.get vars i in
    let x = Array.get env s in
    go (i - 1) (((if isnum then Array.get beal_kil_nums x
                  else Array.get beal_kil_lits x),v) :: acc) in
  go (Array.length vars - 1) [];;

(* the steps of the label, one after the other *)

let beal_kil_discharge (ops:beal_kil_rop array) (env:int array) (th:thm)
    : thm =
  let r = ref th in
  for j = 0 to Array.length ops - 1 do
    r := MP !r (beal_kil_entry (Array.get ops j) env)
  done;
  !r;;

(* the conjunction of the steps of the vector *)

let beal_kil_entries (ops:beal_kil_rop array) (env:int array) : thm =
  let k = Array.length ops in
  let r = ref (beal_kil_entry (Array.get ops (k - 1)) env) in
  for j = k - 2 downto 0 do
    r := CONJ (beal_kil_entry (Array.get ops j) env) !r
  done;
  !r;;

(* ------------------------------------------------------------------------- *)
(* Part 4. Boxes and flags.                                                  *)
(* ------------------------------------------------------------------------- *)

(* |- !P. P(&0) /\ ... /\ P(&(n-1)) ==> !x. &0 <= x /\ x < &n ==> P x *)

let beal_kil_range =
  let pv = `P:int->bool` and xv = `x:int`
  and le = `&0 <= (x:int)` and lt = `(<):int->int->bool` in
  fun (n:int) ->
    let nt = mk_small_numeral n in
    let lits = map (fun i -> beal_kil_lits.(i)) (0--(n - 1)) in
    let hyps = end_itlist (curry mk_conj) (map (fun l -> mk_comb(pv,l)) lits)
    and bound = mk_conj(le,mk_comb(mk_comb(lt,xv),
                                   mk_comb(beal_kil_cast_tm,nt)))
    and cases = end_itlist (curry mk_disj) (map (fun l -> mk_eq(xv,l)) lits) in
    prove(mk_forall(pv,mk_imp(hyps,mk_forall(xv,mk_imp(bound,
                                                       mk_comb(pv,xv))))),
          GEN_TAC THEN STRIP_TAC THEN GEN_TAC THEN DISCH_TAC THEN
          SUBGOAL_THEN cases MP_TAC THENL
           [POP_ASSUM MP_TAC THEN INT_ARITH_TAC; ALL_TAC] THEN
          STRIP_TAC THEN ASM_REWRITE_TAC[]);;

(* The box [0,n)^3: |- R v0 /\ ... /\ R vlast ==> !v. inbox n v ==> R v with *)
(* the vectors in lexicographic order, and these vectors.                    *)

let beal_kil_box =
  let rv = `R:beal_klein_ivec->bool`
  and zv = `z:int` and yv = `y:int` and xv = `x:int` in
  fun (n:int) ->
    let range = beal_kil_range n in
    let bound v =
      vsubst [v,xv]
        (lhand(snd(dest_forall(rand(snd(dest_forall(concl range))))))) in
    let lit i = beal_kil_lits.(i) in
    let vterms = Array.init (n * n * n) (fun i ->
      beal_kil_tuple
       [lit (i / (n * n)); lit ((i / n) mod n); lit (i mod n)]) in
    let big = end_itlist (curry mk_conj)
                (map (fun v -> mk_comb(rv,v)) (Array.to_list vterms)) in
    let ths = Array.of_list (CONJUNCTS (ASSUME big)) in
    let step (p:term) (l:thm list) : thm =
      MP (BETA_RULE (ISPEC p range)) (end_itlist CONJ l) in
    let level_z a b =
      step (mk_abs(zv,mk_comb(rv,beal_kil_tuple [lit a; lit b; zv])))
           (map (fun c -> ths.((a * n + b) * n + c)) (0--(n - 1))) in
    let inner_z y =
      mk_forall(zv,mk_imp(bound zv,mk_comb(rv,beal_kil_tuple [xv; y; zv]))) in
    let level_y a =
      step (mk_abs(yv,vsubst [lit a,xv] (inner_z yv)))
           (map (level_z a) (0--(n - 1))) in
    let inner_y = mk_forall(yv,mk_imp(bound yv,inner_z yv)) in
    let th = step (mk_abs(xv,inner_y)) (map level_y (0--(n - 1))) in
    let th' = MATCH_MP BEAL_KLEIN_INITIAL_LOCAL_BOX_OF_RANGE th in
    (DISCH big th',vterms);;

(* |- flagged n k xs i <=> MEM i [numerals], and the numerals *)

let beal_kil_flags (nt:term) (kt:term) (xs:term) : thm * int list =
  let th0 = SPECL [nt; kt; xs; beal_kil_ivar_i]
                  BEAL_KLEIN_INITIAL_LOCAL_FLAGGED_MAP in
  let conv =
    REWRITE_CONV[beal_klein_exceptions; FILTER] THENC
    DEPTH_CONV GEN_BETA_CONV THENC INT_REDUCE_CONV THENC
    REWRITE_CONV[MAP] THENC DEPTH_CONV GEN_BETA_CONV THENC
    REWRITE_CONV[beal_klein_initial_index; beal_klein_residue] THENC
    INT_REDUCE_CONV THENC REWRITE_CONV[NUM_OF_INT_OF_NUM] THENC
    NUM_REDUCE_CONV in
  let th1 = CONV_RULE (RAND_CONV (RAND_CONV conv)) th0 in
  (th1,map dest_small_numeral (dest_list(rand(rand(concl th1)))));;

(* ------------------------------------------------------------------------- *)
(* Part 5. The check of a configuration.                                     *)
(* ------------------------------------------------------------------------- *)

let beal_kil_cfg_vars =
  [`n:num`; `p:num`; `k:num`; `mask:num`;
   `left:(beal_klein_iinvdata)list`; `right:(beal_klein_iinvdata)list`];;

let beal_kil_vh = `h:int` and beal_kil_vt = `t:int` and beal_kil_vj = `j:int`
and beal_kil_vr = `r:int` and beal_kil_vs = `s:int`
and beal_kil_vd = `d:beal_klein_ivec` and beal_kil_vvec = `v:beal_klein_ivec`
and beal_kil_vsl = `sl:beal_klein_ivec->bool`
and beal_kil_vsr = `sr:beal_klein_ivec->bool`
and beal_kil_vrr = `R:beal_klein_ivec->bool`
and beal_kil_vw_vec = `w:beal_klein_ivec`
and beal_kil_vrq = `rq:int` and beal_kil_vrh = `rh:int`
and beal_kil_vrt = `rt:int` and beal_kil_vrq' = `rq':int`
and beal_kil_vrh' = `rh':int` and beal_kil_vrt' = `rt':int`;;

let beal_kil_divisible_tm = `beal_klein_initial_divisible`
and beal_kil_online_tm = `beal_klein_initial_local_online`
and beal_kil_none_tm = `beal_klein_initial_local_none`
and beal_kil_any_tm = `beal_klein_initial_local_any`
and beal_kil_index_tm = `beal_klein_initial_index`
and beal_kil_odd_tm = `ODD` and beal_kil_div_tm = `(DIV)`
and beal_kil_exp2_tm = `(EXP) 2` and beal_kil_idiv_tm = `int_divides`;;

let rec beal_kil_last_concl tm =
  if is_imp tm then beal_kil_last_concl (rand tm) else tm;;

(* closed facts by evaluation *)

let beal_kil_decide (ths:thm list) (tm:term) : thm =
  EQT_ELIM((REWRITE_CONV ths THENC INT_REDUCE_CONV THENC NUM_REDUCE_CONV THENC
            REWRITE_CONV[]) tm);;

(* counts for the report: the modulus, relevant labels, vectors, vectors at  *)
(* which the forms are evaluated, pairs of flagged vectors, and the times    *)

let beal_kil_stats =
  ref ([]:(int * int * int * int * int * float * float) list);;

(* cdef: |- c = (n,p,k,mask,left,right);                                     *)
(* cancel: |- !x. &n divides &3 * x ==> &k divides x;                        *)
(* disj: |- &n divides &20 \/ &3 divides &n; maskdef: |- mask = numeral.     *)
(* Returns |- beal_klein_initial_check c.                                    *)

let beal_kil_check (cdef:thm) (cancel:thm) (disj:thm) (maskdef:thm) : thm =
  let t_start = Sys.time() in
  let comps = beal_kil_flat (rand(concl cdef)) in
  let nt = el 0 comps and pt = el 1 comps and kt = el 2 comps
  and maskt = el 3 comps and leftt = el 4 comps and rightt = el 5 comps in
  let n = dest_small_numeral nt and p = dest_small_numeral pt
  and k = dest_small_numeral kt in
  let cx = beal_kil_new_ctx n in
  let cxk = if k = n then cx else beal_kil_new_ctx k in
  let cxp = if p = n then cx else if p = k then cxk else beal_kil_new_ctx p in
  let sl = beal_kil_new_slots() in
  let (chq,rq) = beal_kil_q_chain cx sl in
  let (chm,rh,gs,as9) = beal_kil_main_chain cx sl in
  let chf = beal_kil_fin_chain cx cxk sl nt kt cancel disj rq rh gs as9 in
  let env = Array.make (sl.sl_n + 1) 0 in
  let slot v = beal_kil_slot sl v in
  let sx = slot beal_kil_vx and sy = slot beal_kil_vy
  and sz = slot beal_kil_vz
  and srq = slot rq and srh = slot rh
  and srt = (chf.ch_vops.(Array.length chf.ch_vops - 1)).ro_out
  and sg = Array.of_list (map slot gs)
  and se = Array.of_list (map slot beal_kil_evars)
  and sc = Array.of_list (map slot beal_kil_cvars) in
  if sl.sl_n >= Array.length env then beal_kil_fail "check: slots" else
  let lit i = Array.get beal_kil_lits i
  and num i = Array.get beal_kil_nums i in
  let fold th = PURE_REWRITE_RULE[SYM cdef] th in
  let special th = fold (SPEC_ALL (SPECL comps th)) in
  let cinst = zip comps beal_kil_cfg_vars in
  let forms = Array.map (fun th -> fold (INST cinst th))
                        BEAL_KLEIN_INITIAL_LOCAL_GOOD_FORMS in
  let scan_l = special BEAL_KLEIN_INITIAL_LOCAL_SCAN_OF_GOOD
  and dok_yes = special BEAL_KLEIN_INITIAL_LOCAL_DOK_YES
  and dok_not = Array.of_list
    (map special (CONJUNCTS BEAL_KLEIN_INITIAL_LOCAL_DOK_NOT))
  and check_l = special BEAL_KLEIN_INITIAL_LOCAL_CHECK_OF_DOK in
  (* val n k B v rq rh rt ==> index n k rq rh rt = i ==> at c B v i *)
  let at_val = PURE_REWRITE_RULE[IMP_CONJ]
                 (special BEAL_KLEIN_INITIAL_LOCAL_AT_OF_VAL) in
  (* val n k B v rq rh rt ==> (w == c v) ==> (c^4 rq == rq') ==>             *)
  (* (c^6 rh == rh') ==> (c^14 rt == rt') ==> index n k rq' rh' rt' = i      *)
  (* ==> at c B w i                                                          *)
  let at_scale =
    let th0 = SPEC_ALL (SPECL [nt; kt] BEAL_KLEIN_INITIAL_LOCAL_VAL_SCALE) in
    let hs = conjuncts(lhand(concl th0)) in
    let th1 = PROVE_HYP cancel (PROVE_HYP disj
                (UNDISCH_ALL (PURE_REWRITE_RULE[IMP_CONJ] th0))) in
    let th2 = INST [beal_kil_vw_vec,beal_kil_vvec; beal_kil_vrq',beal_kil_vrq;
                    beal_kil_vrh',beal_kil_vrh; beal_kil_vrt',beal_kil_vrt]
                   at_val in
    itlist DISCH (tl(tl hs)) (MP th2 th1) in
  let (boxth,vterms) = beal_kil_box n in
  let nvec = n * n * n in
  let tensor_l = SPEC_ALL (SPEC nt BEAL_KLEIN_INITIAL_LOCAL_TENSOR_UNFOLD)
  and error_l = SPEC_ALL (SPEC nt BEAL_KLEIN_INITIAL_LOCAL_ERROR_UNFOLD) in
  let htj h t j = [lit h,beal_kil_vh; lit t,beal_kil_vt; lit j,beal_kil_vj] in
  (* tables *)
  let index_tbl = Hashtbl.create 500 in
  let index_entry rq rh rt =
    let key = (rq * 16 + rh) * 16 + rt in
    try Hashtbl.find index_tbl key with Not_found ->
      let tm = list_mk_comb(beal_kil_index_tm,
                            [nt; kt; lit rq; lit rh; lit rt]) in
      let th = (REWRITE_CONV[beal_klein_initial_index; beal_klein_residue;
                             INT_OF_NUM_REM; NUM_OF_INT_OF_NUM] THENC
                NUM_REDUCE_CONV) tm in
      let r = (th,dest_small_numeral(rand(concl th))) in
      Hashtbl.add index_tbl key r; r in
  let bit_tbl = Hashtbl.create 500 in
  let bit i =
    try Hashtbl.find bit_tbl i with Not_found ->
      let tm = mk_comb(beal_kil_odd_tm,
                 mk_comb(mk_comb(beal_kil_div_tm,maskt),
                         mk_comb(beal_kil_exp2_tm,num i))) in
      let th = (REWRITE_CONV[maskdef] THENC NUM_REDUCE_CONV) tm in
      let r = if rand(concl th) = `T` then Some(EQT_ELIM th) else None in
      Hashtbl.add bit_tbl i r; r in
  let (lflag_th,lflag_l) = beal_kil_flags nt kt leftt
  and (rflag_th,rflag_l) = beal_kil_flags nt kt rightt in
  let noflag_tbl = Hashtbl.create 500 in
  let noflag side i =
    let key = i * 2 + side in
    try Hashtbl.find noflag_tbl key with Not_found ->
      let th0 = INST [num i,beal_kil_ivar_i]
                     (if side = 0 then lflag_th else rflag_th) in
      let th1 = (REWRITE_CONV[MEM] THENC NUM_REDUCE_CONV) (rand(concl th0)) in
      let th = EQF_ELIM (TRANS th0 th1) in
      Hashtbl.add noflag_tbl key th; th in
  let divvec_tbl = Hashtbl.create 100 in
  let divvec vi =
    try Hashtbl.find divvec_tbl vi with Not_found ->
      let tm = mk_comb(mk_comb(beal_kil_divisible_tm,pt),
                       Array.get vterms vi) in
      let th = beal_kil_decide [beal_klein_initial_divisible;
                                GSYM INT_REM_EQ_0] tm in
      Hashtbl.add divvec_tbl vi th; th in
  let div1 a =
    beal_kil_decide [GSYM INT_REM_EQ_0]
      (mk_comb(mk_comb(beal_kil_idiv_tm,mk_comb(beal_kil_cast_tm,pt)),
               lit a)) in
  (* a closed congruence modulo the modulus of cxm, by evaluation *)
  let cong cxm tm =
    let (l,r,_) = beal_kil_dest_cong tm in
    let (th1,c1) = beal_kil_ceval cxm l and (th2,c2) = beal_kil_ceval cxm r in
    if c1 <> c2 then beal_kil_fail "check: congruence" else
    beal_kil_trans cxm th1
      (MP (INST [r,beal_kil_vx; lit c2,beal_kil_vy; cxm.cx_mt,beal_kil_vn]
                BEAL_KLEIN_INITIAL_LOCAL_CONG_SYM_RULE) th2) in
  (* w = c v modulo n, for the vectors with numbers wi and vi *)
  let scale_tbl = Hashtbl.create 1000 in
  let scale_fact wi c vi =
    let key = wi * 16 + c in
    try Hashtbl.find scale_tbl key with Not_found ->
      let th0 = SPECL (cx.cx_mt :: beal_kil_flat (Array.get vterms wi) @
                       [lit c] @ beal_kil_flat (Array.get vterms vi))
                      BEAL_KLEIN_INITIAL_LOCAL_MODEQ_SCALE_INTRO in
      let th = MP th0 (end_itlist CONJ
                        (map (cong cx) (conjuncts(lhand(concl th0))))) in
      Hashtbl.add scale_tbl key th; th in
  (* a hypothesis (c pow e * r == r') (mod m) of at_scale *)
  let pow_tbl = Hashtbl.create 1000 in
  let pow_fact cxm e c r (tm:term) =
    let key = ((e * 16 + c) * 16 + r) * 16 + cxm.cx_m in
    try Hashtbl.find pow_tbl key with Not_found ->
      let th = cong cxm tm in
      Hashtbl.add pow_tbl key th; th in
  let units = filter (fun c -> gcd c n = 1) (1--(n - 1)) in
  let nz = Array.init n (fun r ->
    if r = 0 then TRUTH else
    let th = SPECL [nt; num r] BEAL_KLEIN_INITIAL_LOCAL_NONZERO in
    let xv = fst(dest_forall(concl th)) in
    let (hy,c) = dest_imp(snd(dest_forall(concl th))) in
    let h1 = hd(conjuncts hy) in
    prove(mk_forall(xv,mk_imp(h1,c)),
          GEN_TAC THEN DISCH_TAC THEN MATCH_MP_TAC(SPEC xv th) THEN
          ASM_REWRITE_TAC[] THEN ARITH_TAC)) in
  let nonsq_tbl = Hashtbl.create 20 in
  let nonsq j (tm:term) =
    try Hashtbl.find nonsq_tbl j with Not_found ->
      let th = prove(tm,
        CONV_TAC EXPAND_CASES_CONV THEN REWRITE_TAC[GSYM INT_REM_EQ_0] THEN
        CONV_TAC INT_REDUCE_CONV THEN REWRITE_TAC[]) in
      Hashtbl.add nonsq_tbl j th; th in
  let inv3 = if n mod 3 = 0 then 0 else
             let rec find i = if (3 * i) mod n = 1 then i else find (i + 1) in
             find 1 in
  let md a = let r = a mod n in if r < 0 then r + n else r in
  let rec powmod a e = if e = 0 then 1 mod n else md (a * powmod a (e - 1)) in
  let all_v = 0--(nvec - 1) in
  let coords vi = (vi / (n * n),(vi / n) mod n,vi mod n) in
  let is_div vi = let (x,y,z) = coords vi in
                  x mod p = 0 && y mod p = 0 && z mod p = 0 in
  let n_rel = ref 0 and n_vec = ref 0 and n_eval = ref 0 and n_pairs = ref 0
  and t_vec = ref 0.0 in
  let mdk a = let r = a mod k in if r < 0 then r + k else r in
  (* a relevant label *)
  let run_label (h,t,j) (dterm:term) : thm =
    let a = powmod (powmod h 3) 11 in
    let b = md ((1 - a * powmod h 3) * powmod j 11) in
    let tht = CONV_RULE
      (RAND_CONV (COMB2_CONV (RAND_CONV INT_REDUCE_CONV) INT_REDUCE_CONV))
      (INST (htj h t j) tensor_l) in
    let thp = INST ([lit a,beal_kil_vr; lit b,beal_kil_vs] @ htj h t j)
                   BEAL_KLEIN_INITIAL_LOCAL_MAINFORM_POLY in
    let the = TRANS tht thp in
    let bterm = lhand(concl the) in
    let ps = beal_kil_flat (rand(concl the)) in
    let res = map (beal_kil_ceval cx) ps in
    let cs = map snd res in
    let lf = rev_itlist (fun th1 th -> MP th th1) (map fst res)
      (MP (SPECL ([cx.cx_mt; bterm] @ ps @ map lit cs)
                 BEAL_KLEIN_INITIAL_LOCAL_FORM_INTRO) the) in
    let err =
      let th1 = INST (htj h t j) error_l in
      EQT_ELIM (TRANS th1 (INT_REDUCE_CONV (rand(concl th1)))) in
    List.iteri (fun i c -> Array.set env (Array.get sc i) c) cs;
    beal_kil_compute chq.ch_lops env;
    beal_kil_compute chm.ch_lops env;
    let ltheta ch =
      map (fun (v,s) -> (lit (Array.get env s),v)) ch.ch_lvars in
    let thq_l = beal_kil_discharge chq.ch_lops env
                  (INST (ltheta chq) chq.ch_thm)
    and thm_l = beal_kil_discharge chm.ch_lops env
                  (INST (ltheta chm) chm.ch_thm)
    and thf_l = MP (INST ((bterm,beal_kil_bvar) :: ltheta chf) chf.ch_thm)
                   lf in
    let at_val_l = INST [bterm,beal_kil_bvar] at_val
    and at_scale_l = INST [bterm,beal_kil_bvar] at_scale in
    let ats = Array.make nvec TRUTH and idx = Array.make nvec (-1) in
    let t0 = Sys.time() in
    for vi = 0 to nvec - 1 do
      if Array.get idx vi < 0 then begin
        (* the residues at this vector, by the chains *)
        let (x,y,z) = coords vi in
        Array.set env sx x; Array.set env sy y; Array.set env sz z;
        beal_kil_compute chq.ch_vops env;
        beal_kil_compute chm.ch_vops env;
        for jj = 0 to 2 do
          let g = Array.get env (Array.get sg jj) in
          Array.set env (Array.get se jj)
            (if inv3 = 0 then
               (if g mod 3 <> 0 then beal_kil_fail "g3 not divisible by 3"
                else g / 3)
             else (inv3 * g) mod n)
        done;
        beal_kil_compute chf.ch_vops env;
        let thq = MP (INST (beal_kil_theta chq.ch_vvars env) thq_l)
                     (beal_kil_entries chq.ch_vops env) in
        let thm = MP (INST (beal_kil_theta chm.ch_vvars env) thm_l)
                     (beal_kil_entries chm.ch_vops env) in
        let thv = MP (MP (MP (INST (beal_kil_theta chf.ch_vvars env) thf_l)
                             thq) thm)
                     (beal_kil_entries chf.ch_vops env) in
        let rq = Array.get env srq and rh = Array.get env srh
        and rt = Array.get env srt in
        let vt = Array.get vterms vi in
        n_eval := !n_eval + 1;
        (* the index at the vectors c v for the units c *)
        List.iter (fun c ->
          let wi = (md (c * x) * n + md (c * y)) * n + md (c * z) in
          if Array.get idx wi < 0 then begin
            let c2 = c * c in
            let c4 = md (c2 * c2) in
            let c6 = md (c4 * c2) in
            let c14 = md (c6 * c6 * c2) in
            let rq' = md (c4 * rq) and rh' = md (c6 * rh)
            and rt' = mdk (c14 * rt) in
            let (thi,i) = index_entry rq' rh' rt' in
            let th =
              if c = 1 then
                MP (MP (INST [vt,beal_kil_vvec; lit rq,beal_kil_vrq;
                              lit rh,beal_kil_vrh; lit rt,beal_kil_vrt;
                              num i,beal_kil_ivar_i] at_val_l) thv) thi
              else
                let th1 = MP (MP (INST
                  [vt,beal_kil_vvec; Array.get vterms wi,beal_kil_vw_vec;
                   lit c,beal_kil_vc; lit rq,beal_kil_vrq;
                   lit rh,beal_kil_vrh; lit rt,beal_kil_vrt;
                   lit rq',beal_kil_vrq'; lit rh',beal_kil_vrh';
                   lit rt',beal_kil_vrt'; num i,beal_kil_ivar_i] at_scale_l)
                  thv) (scale_fact wi c vi) in
                let th2 = MP th1 (pow_fact cx 4 c rq (lhand(concl th1))) in
                let th3 = MP th2 (pow_fact cx 6 c rh (lhand(concl th2))) in
                let th4 = MP th3 (pow_fact cxk 14 c rt (lhand(concl th3))) in
                MP th4 thi in
            Array.set ats wi th; Array.set idx wi i
          end) units
      end
    done;
    t_vec := !t_vec +. (Sys.time() -. t0);
    n_vec := !n_vec + nvec;
    (* the flagged vectors and the sets that contain them *)
    let lfl vi = mem (Array.get idx vi) lflag_l
    and rfl vi = mem (Array.get idx vi) rflag_l in
    let lset = filter lfl all_v and rset = filter rfl all_v in
    n_pairs := !n_pairs + length lset * length rset;
    let any_fact vi =
      SPEC (Array.get vterms vi) BEAL_KLEIN_INITIAL_LOCAL_ANY in
    let no_fact (vi:int) : thm = beal_kil_fail "flagged vector in no set" in
    let divt = mk_comb(beal_kil_divisible_tm,pt) in
    let (slt,srt,pairth,lfact,rfact) =
      if lset = [] then
        (beal_kil_none_tm,beal_kil_any_tm,
         SPEC pt BEAL_KLEIN_INITIAL_LOCAL_PAIR_NONE_ANY,no_fact,any_fact)
      else if rset = [] then
        (beal_kil_any_tm,beal_kil_none_tm,
         SPEC pt BEAL_KLEIN_INITIAL_LOCAL_PAIR_ANY_NONE,any_fact,no_fact)
      else if forall is_div lset then
        (divt,beal_kil_any_tm,
         SPEC pt BEAL_KLEIN_INITIAL_LOCAL_PAIR_DIV_ANY,divvec,any_fact)
      else if forall is_div rset then
        (beal_kil_any_tm,divt,
         SPEC pt BEAL_KLEIN_INITIAL_LOCAL_PAIR_ANY_DIV,any_fact,divvec)
      else
        let (u1,u2,u3) = coords (find (fun vi -> not (is_div vi)) lset) in
        let u1 = u1 mod p and u2 = u2 mod p and u3 = u3 mod p in
        let ut = beal_kil_tuple [lit u1; lit u2; lit u3] in
        let st = mk_comb(mk_comb(beal_kil_online_tm,pt),ut) in
        let fact vi =
          let (x,y,z) = coords vi in
          let ok c = (x - c * u1) mod p = 0 && (y - c * u2) mod p = 0 &&
                     (z - c * u3) mod p = 0 in
          let c = try find ok (0--(p - 1)) with Failure _ ->
                    beal_kil_fail "flagged vector off the line" in
          let th0 = SPECL
            [pt; lit c; lit u1; lit u2; lit u3; lit x; lit y; lit z]
            BEAL_KLEIN_INITIAL_LOCAL_ONLINE_INTRO in
          MP th0 (end_itlist CONJ
                   (map (cong cxp) (conjuncts(lhand(concl th0))))) in
        (st,st,SPECL [pt; ut] BEAL_KLEIN_INITIAL_LOCAL_PAIR_ONLINE,
         fact,fact) in
    let linst = [bterm,beal_kil_bvar; slt,beal_kil_vsl; srt,beal_kil_vsr] in
    let forms_l = Array.map (INST linst) forms in
    let good vi =
      let i = Array.get idx vi in
      let (bc,bth) = match bit i with
          Some th -> (0,th)
        | None -> (1,divvec vi) in
      let (lc,lth) = if lfl vi then (1,lfact vi) else (0,noflag 0 i)
      and (rc,rth) = if rfl vi then (1,rfact vi) else (0,noflag 1 i) in
      MP (MP (MP (MP (INST [Array.get vterms vi,beal_kil_vvec;
                            num i,beal_kil_ivar_i]
                           (Array.get forms_l (bc * 4 + lc * 2 + rc)))
                     (Array.get ats vi)) bth) lth) rth in
    let conj = end_itlist CONJ (map good all_v) in
    let pred = rator(beal_kil_last_concl(concl(Array.get forms_l 0))) in
    let boxed = MP (INST [pred,beal_kil_vrr] boxth) conj in
    let scan = MP (INST linst scan_l) (CONJ boxed pairth) in
    MP (INST [dterm,beal_kil_vd] dok_yes) (CONJ err scan) in
  (* a label *)
  let do_label li : thm =
    let (h,t,j) = coords li in
    let r1 = md (j * j + t * t * t - powmod h 7) in
    if r1 <> 0 then
      let th0 = INST (htj h t j) (Array.get dok_not 0) in
      let e = rand(rand(lhand(concl th0))) in
      let (the,r) = beal_kil_ceval cx e in
      if r <> r1 then beal_kil_fail "label: residue" else
      MP th0 (MP (SPEC e (Array.get nz r)) the)
    else if j mod p = 0 && t mod p = 0 then
      MP (INST (htj h t j) (Array.get dok_not 1)) (CONJ (div1 j) (div1 t))
    else if not (exists (fun u -> (j - u * u) mod n = 0) (0--(n - 1))) then
      let th0 = INST (htj h t j) (Array.get dok_not 2) in
      MP th0 (nonsq j (lhand(concl th0)))
    else
      (n_rel := !n_rel + 1; run_label (h,t,j) (Array.get vterms li)) in
  let doks = map do_label all_v in
  let predd = rator(rand(concl dok_yes)) in
  let boxed = MP (INST [predd,beal_kil_vrr] boxth) (end_itlist CONJ doks) in
  let th = MP check_l boxed in
  beal_kil_stats := (n,!n_rel,!n_vec,!n_eval,!n_pairs,!t_vec,
                     Sys.time() -. t_start) :: !beal_kil_stats;
  th;;
