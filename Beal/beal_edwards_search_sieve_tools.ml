(* ========================================================================= *)
(* Beal's conjecture, signature (3,4,5): the finite verification, part C1    *)
(* (the sieve): the OCaml functions that find the certificates and build     *)
(* the proofs.                                                               *)
(*                                                                           *)
(* The search is described in the header of                                  *)
(* Beal/beal_edwards_search_sieve.ml. The lemmas, the constants and the      *)
(* shape of a statement of the search are in                                 *)
(* Beal/beal_edwards_search_sieve_lemmas.ml. The method is that of           *)
(* Beal/pbeal_search_tools.ml, with these differences: the kills are facts   *)
(* about the residue of the candidate itself; the kills of a row come from   *)
(* one fact for each modulus; a candidate for which the equation has a       *)
(* solution is not killed but settled by its root (the exception list of     *)
(* the statement); lemmas are kept with their antecedent as a hypothesis,    *)
(* so that a step of a row is one cut and one conjunction.                   *)
(*                                                                           *)
(* The proof of one row (a number z, a relation R, the candidates y < n):    *)
(* - The candidates are split into residue classes by a few moduli (the      *)
(*   levels of a tree); a class is dead as a whole when its residue modulo   *)
(*   the modulus of the level is impossible for the row; the members of the  *)
(*   surviving classes of the last level are tested one by one with further  *)
(*   moduli. A member that no modulus kills is an exception: the equation    *)
(*   has a solution there, which must be in the list.                        *)
(* - All lemmas about classes and members are theorems in a free predicate   *)
(*   variable Q, shared by all rows and all three relations. The facts of a  *)
(*   row (one for each modulus used, one for each exception) are assumed as  *)
(*   one conjunction about Q; the tree is replayed, Q is instantiated with   *)
(*   the relation of the row, and the facts are proved.                      *)
(* - Residues of numerals are computed along their binary digits; all terms  *)
(*   are built from a pool of numerals.                                      *)
(*                                                                           *)
(* Everything is inside the module Beal_edwards_search_sieve; its main       *)
(* functions are make_tree, std_leaves, prove_stmt and reset. This file      *)
(* proves no theorem of its own.                                             *)
(* Priority: num.                                                            *)
(* ========================================================================= *)

needs "Beal/pbeal_prelude.ml";;
needs "Beal/pbeal_search_lemmas.ml";;
needs "Beal/beal_edwards_search_sieve_lemmas.ml";;

prioritize_real();;
prioritize_num();;

module Beal_edwards_search_sieve = struct

(* ------------------------------------------------------------------------- *)
(* Integer helpers (ordinary OCaml).                                         *)
(* ------------------------------------------------------------------------- *)

let rec powmod b e m =
  if e = 0 then 1 mod m else
  let h = powmod b (e / 2) m in
  let h2 = (h * h) mod m in
  if e mod 2 = 1 then (h2 * (b mod m)) mod m else h2

let is_prime n =
  n >= 2 && (let rec go d = d * d > n || (n mod d <> 0 && go (d + 1)) in go 2)

(* the root of a perfect square, or -1 *)

let isqrt d =
  if d < 0 then -1 else
  let r = ref (int_of_float (float_sqrt (float_of_int d))) in
  while !r * !r > d do decr r done;
  while (!r + 1) * (!r + 1) <= d do incr r done;
  if !r * !r = d then !r else -1

(* ------------------------------------------------------------------------- *)
(* Terms: a pool of numerals, so that equal numerals are the same object.    *)
(* ------------------------------------------------------------------------- *)

let poolsize = 131072
let bit0_c = `BIT0` and bit1_c = `BIT1` and zero_c = `_0`
and numeral_c = `NUMERAL`
let bits = Array.make poolsize zero_c
let nums = Array.make poolsize (mk_comb(numeral_c,zero_c))

let () =
  for x = 1 to poolsize - 1 do
    bits.(x) <- mk_comb((if x land 1 = 1 then bit1_c else bit0_c),
                        bits.(x lsr 1));
    nums.(x) <- mk_comb(numeral_c,bits.(x))
  done

let num x = if x < poolsize then nums.(x) else mk_small_numeral x

let exp_tm = `(EXP):num->num->num` and mod_tm = `(MOD):num->num->num`
and add_tm = `(+):num->num->num` and mul_tm = `( * ):num->num->num`
and lt_tm = `(<):num->num->bool` and le_tm = `(<=):num->num->bool`
and suc_tm = `SUC`

let mk2 op a b = mk_comb(mk_comb(op,a),b)

let qv = `Q:num->bool` and nv = `n:num` and zv = `z:num`

let kill_c = `beal_edwards_search_sieve_kill`
and ks_c = `beal_edwards_search_sieve_ks`
and cls_c = `beal_edwards_search_sieve_cls`
and clsj_c = `beal_edwards_search_sieve_clsj`
and memj_c = `beal_edwards_search_sieve_memj`
and all_c = `beal_edwards_search_sieve_all`
and row_c = `beal_edwards_search_sieve_row`
and resb_c = `pbeal_sv_resb`

(* the conjunction constant as the rule CONJ produces it *)

let and_c = rator(rator(concl(CONJ TRUTH TRUTH)))

let mk_conj (a : term array) =
  let k = Array.length a in
  let acc = ref a.(k - 1) in
  for i = k - 2 downto 0 do
    acc := mk_comb(mk_comb(and_c,a.(i)),!acc)
  done;
  !acc

let conjuncts th k =
  let a = Array.make k th in
  let cur = ref th in
  for i = 0 to k - 2 do
    a.(i) <- CONJUNCT1 (!cur); cur := CONJUNCT2 (!cur)
  done;
  a.(k - 1) <- !cur; a

let conj_all (a : thm array) =
  let k = Array.length a in
  let acc = ref a.(k - 1) in
  for i = k - 2 downto 0 do acc := CONJ a.(i) (!acc) done;
  !acc

(* the same theorem with the given (alpha-equivalent) term as conclusion *)

let reshare tm th = EQ_MP (REFL tm) th

(* cut: from G1 |- p and G2, p |- q the theorem G1, G2 |- q *)

let cut ath bth = EQ_MP (DEDUCT_ANTISYM_RULE ath bth) ath

(* a lemma with its quantifiers stripped, and its variables *)

let sp th = let vs,_ = strip_forall(concl th) in (vs,SPECL vs th)

let inst (vs,th) tms =
  let rec zp ts vs = match ts with
      [] -> []
    | t::ts' -> (t,hd vs) :: zp ts' (tl vs) in
  INST (zp tms vs) th

let dummy = TRUTH
let dummy_tm = `T`

(* ------------------------------------------------------------------------- *)
(* Small arithmetic facts on numerals.                                       *)
(* ------------------------------------------------------------------------- *)

let lt a b = EQT_ELIM(NUM_LT_CONV(mk2 lt_tm (num a) (num b)))
let le a b = EQT_ELIM(NUM_LE_CONV(mk2 le_tm (num a) (num b)))
let add a b = NUM_ADD_CONV(mk2 add_tm (num a) (num b))
let neq a b = EQF_ELIM(NUM_EQ_CONV(mk_eq(num a,num b)))
let nonzero a = neq a 0

let mult_memo : (int * int,thm) Hashtbl.t = Hashtbl.create 5000

let mult a b =
  try Hashtbl.find mult_memo (a,b) with Not_found ->
    (let th = NUM_MULT_CONV(mk2 mul_tm (num a) (num b)) in
     Hashtbl.add mult_memo (a,b) th; th)

let suc_memo = Array.make 1024 dummy

let suc k =
  let th = suc_memo.(k) in
  if th != dummy then th else
  (let th = NUM_SUC_CONV(mk_comb(suc_tm,num k)) in suc_memo.(k) <- th; th)

(* |- (a + b) MOD m = c for a, b < m *)

let modadd_memo : (int,thm) Hashtbl.t = Hashtbl.create 20000

let modadd =
  let lt_sp = sp PBEAL_SV_MODADD_LT and ge_sp = sp PBEAL_SV_MODADD_GE in
  let memo = modadd_memo in
  fun m a b ->
    let key = (m * 4096 + a) * 4096 + b in
    try Hashtbl.find memo key with Not_found ->
    let s = a + b in
    let th =
      if s < m then
        MP (MP (inst lt_sp [num a; num b; num s; num m]) (add a b)) (lt s m)
      else
        let c = s - m in
        MP (MP (MP (inst ge_sp [num a; num b; num c; num m; num s])
                   (add a b)) (add m c)) (lt c m) in
    (Hashtbl.add memo key th; th)

(* |- pbeal_sv_upto P n from the theorems |- P k for k < n *)

let chain =
  let z_sp = sp PBEAL_SV_UPTO_0 and s_sp = sp PBEAL_SV_UPTO_SUC in
  fun qpred n (f : int -> thm) ->
    let th = ref (inst z_sp [qpred]) in
    for k = 0 to n - 1 do
      th := MP (MP (MP (inst s_sp [qpred; num k; num (k + 1)]) (suc k)) (!th))
               (f k)
    done;
    !th

(* |- w EXP e MOD m = t for w < m *)

let evalpow_memo : (int,thm) Hashtbl.t = Hashtbl.create 20000

let evalpow m e w =
  let key = (m * 4096 + w) * 8 + e in
  try Hashtbl.find evalpow_memo key with Not_found ->
  let t = powmod w e m in
  let lhs = mk2 mod_tm (mk2 exp_tm (num w) (num e)) (num m) in
  let th = reshare (mk_eq(lhs,num t)) (NUM_REDUCE_CONV lhs) in
  (Hashtbl.add evalpow_memo key th; th)

(* ------------------------------------------------------------------------- *)
(* The registry of moduli and the data kept for each of them.                *)
(* ------------------------------------------------------------------------- *)

let maxmod = 256
let rsize = 90001                 (* numerals with residues: below this    *)
let modtab : (int,int) Hashtbl.t = Hashtbl.create 500
let modval = Array.make maxmod 0
let nmod = ref 0

let step0 : thm array array = Array.make maxmod [||]
let step1 : thm array array = Array.make maxmod [||]
let resmemo : thm array array = Array.make maxmod [||]
let facttm : term array array = Array.make maxmod [||]
let leafw : thm array array = Array.make maxmod [||]
let leafmemo : thm array array = Array.make maxmod [||]
let rowpowmemo : thm array array = Array.make maxmod [||]
let fix : int array array = Array.make maxmod [||]
let sqset : bool array array = Array.make maxmod [||]
let cube : int array array = Array.make maxmod [||]

let modix m =
  try Hashtbl.find modtab m with Not_found ->
    let i = !nmod in
    if i >= maxmod then failwith "modix: too many moduli" else
    if m >= 4096 then failwith "modix: modulus too large" else
    (Hashtbl.add modtab m i; modval.(i) <- m; nmod := i + 1;
     step0.(i) <- Array.make m dummy;
     step1.(i) <- Array.make m dummy;
     facttm.(i) <- Array.init m (fun w ->
        mk_comb(mk_comb(mk_comb(kill_c,num m),num w),qv));
     leafw.(i) <- Array.make m dummy;
     fix.(i) <- Array.make m (-1);
     sqset.(i) <- (let a = Array.make m false in
                   for x = 0 to m - 1 do a.((x * x) mod m) <- true done; a);
     cube.(i) <- Array.init m (fun w -> powmod w 3 m);
     i)

(* ------------------------------------------------------------------------- *)
(* Residues of numerals: |- bits MOD m = w, along the bits of the numeral.   *)
(* The step lemmas have their antecedent n MOD m = w as a hypothesis.        *)
(* ------------------------------------------------------------------------- *)

let getstep0 =
  let sp0 = sp PBEAL_SV_RES_BIT0 in
  fun mi w ->
    let a = step0.(mi) in
    if a.(w) != dummy then a.(w) else
    let m = modval.(mi) in
    let w0 = (w + w) mod m in
    let th = UNDISCH (MP (inst sp0 [num m; num w; num w0]) (modadd m w w)) in
    (a.(w) <- th; th)

let getstep1 =
  let sp1 = sp PBEAL_SV_RES_BIT1 in
  fun mi w ->
    let a = step1.(mi) in
    if a.(w) != dummy then a.(w) else
    let m = modval.(mi) in
    let w0 = (w + w) mod m in
    let w1 = (w0 + 1) mod m in
    let th = UNDISCH (MP (MP (inst sp1 [num m; num w; num w0; num w1])
                             (modadd m w w)) (modadd m w0 1)) in
    (a.(w) <- th; th)

let res =
  let zsp = sp PBEAL_SV_RES_ZERO in
  let rec res mi x =
    (if Array.length resmemo.(mi) = 0
     then resmemo.(mi) <- Array.make rsize dummy);
    let memo = resmemo.(mi) in
    if memo.(x) != dummy then memo.(x) else
    let m = modval.(mi) in
    let th =
      if x = 0 then inst zsp [num m] else
      let p = x lsr 1 in
      let thp = res mi p in
      let w = p mod m in
      let step = if x land 1 = 0 then getstep0 mi w else getstep1 mi w in
      cut thp (INST [bits.(p),nv] step) in
    (memo.(x) <- th; th) in
  res

(* |- NUMERAL bits MOD m = w *)

let rest =
  let rsp = sp PBEAL_SV_RES_NUMERAL in
  fun mi x ->
    let m = modval.(mi) in
    MP (inst rsp [bits.(x); num m; num (x mod m)]) (res mi x)

(* |- z EXP 5 MOD m = a for the numeral z *)

let rowpow =
  let psp = sp PBEAL_SV_POW_RES in
  fun mi z ->
    (if Array.length rowpowmemo.(mi) = 0
     then rowpowmemo.(mi) <- Array.make 1024 dummy);
    let memo = rowpowmemo.(mi) in
    if memo.(z) != dummy then memo.(z) else
    let m = modval.(mi) in
    let w = z mod m in
    let a = powmod w 5 m in
    let th = MP (MP (inst psp [num m; num 5; num w; num a; num z])
                    (evalpow m 5 w)) (rest mi z) in
    (memo.(z) <- th; th)

(* ------------------------------------------------------------------------- *)
(* The squares modulo m as a list, and |- ..._nonres m t.                    *)
(* ------------------------------------------------------------------------- *)

type resinfo = {
  rlist : int array;          (* the squares modulo m, sorted                *)
  rsuff : term array;         (* the suffixes of the list as terms           *)
  rthm : thm;                 (* |- beal_edwards_search_sieve_resl m L       *)
  rnon : thm array}           (* |- ..._nonres m t, made on demand           *)

let resinfo_memo : (int,resinfo) Hashtbl.t = Hashtbl.create 200

let resinfo =
  let memo = resinfo_memo in
  let head_sp = sp PBEAL_SV_MEM_HEAD and tail_sp = sp PBEAL_SV_MEM_TAIL
  and resb_sp = sp PBEAL_SV_RESB
  and a_sp = sp BEAL_EDWARDS_SEARCH_SIEVE_RESL in
  let nil_tm = `[]:num list` in
  fun m ->
    try Hashtbl.find memo m with Not_found ->
    let rset = sqset.(modix m) in
    let rl = ref [] in
    for t = m - 1 downto 0 do if rset.(t) then rl := t :: (!rl) done;
    let rlist = Array.of_list (!rl) in
    let k = Array.length rlist in
    let rsuff = Array.make (k + 1) nil_tm in
    for i = k - 1 downto 0 do
      rsuff.(i) <- mk_cons (num rlist.(i)) rsuff.(i + 1)
    done;
    let ltm = rsuff.(0) in
    let memth = Array.make k dummy in
    for i = k - 1 downto 0 do
      for j = i + 1 to k - 1 do
        memth.(j) <- MP (inst tail_sp
           [num rlist.(j); num rlist.(i); rsuff.(i + 1)]) memth.(j)
      done;
      memth.(i) <- inst head_sp [num rlist.(i); rsuff.(i + 1)]
    done;
    let pos = Array.make m (-1) in
    Array.iteri (fun i t -> pos.(t) <- i) rlist;
    let qpred = list_mk_comb(resb_c,[num m; num 2; ltm]) in
    let f w =
      let t = (w * w) mod m in
      MP (MP (inst resb_sp [num m; num 2; ltm; num w; num t])
             (evalpow m 2 w)) memth.(pos.(t)) in
    let up = chain qpred m f in
    let rthm = MP (MP (inst a_sp [num m; ltm]) (nonzero m)) up in
    let ri = { rlist = rlist; rsuff = rsuff; rthm = rthm;
               rnon = Array.make m dummy } in
    (Hashtbl.add memo m ri; ri)

let nonres =
  let nil_sp = sp PBEAL_SV_NOTMEM_NIL
  and cons_sp = sp PBEAL_SV_NOTMEM_CONS
  and non_sp = sp BEAL_EDWARDS_SEARCH_SIEVE_NONRES in
  fun m t ->
    let ri = resinfo m in
    if ri.rnon.(t) != dummy then ri.rnon.(t) else
    let k = Array.length ri.rlist in
    let th = ref (inst nil_sp [num t]) in
    for i = k - 1 downto 0 do
      let h = ri.rlist.(i) in
      th := MP (MP (inst cons_sp [num t; num h; ri.rsuff.(i + 1)])
                   (neq t h)) (!th)
    done;
    let r = MP (MP (inst non_sp [num m; ri.rsuff.(0); num t]) ri.rthm)
               (!th) in
    (ri.rnon.(t) <- r; r)

(* ------------------------------------------------------------------------- *)
(* The three relations (modes).                                              *)
(* ------------------------------------------------------------------------- *)

type mode = {
  mid : int;                           (* 0: A, 1: B, 2: C                   *)
  mname : string;
  mrel : term;                         (* the relation                       *)
  mdcon : term;                        (* its set of dead residues           *)
  mks : term list * thm;               (* the fact of a modulus holds        *)
  mdintro : term list * thm;           (* a residue is dead                  *)
  mexc : term list * thm;              (* a candidate with a solution        *)
  mzero : thm;                         (* the candidate 0 (not for B)        *)
  mdead : bool array array array;      (* modulus index, a: w -> dead        *)
  mkst : term array array;             (* modulus index, a: ks m (D m a) Q   *)
  mkk : thm array array array;         (* modulus index, a, w:               *)
                                       (*   ks m (D m a) Q |- kill m w Q     *)
  mksz : thm array array;              (* modulus index, a: |- z EXP 5 MOD m *)
                                       (*   = a ==> ks m (D m a) (R z)       *)
  mutable mleaf : int array}           (* the moduli for single candidates,  *)
                                       (* extended on demand                 *)

let make_mode id name rel dcon ksth dintro exc zero =
  { mid = id; mname = name; mrel = rel; mdcon = dcon; mks = sp ksth;
    mdintro = sp dintro; mexc = sp exc; mzero = zero;
    mdead = Array.make maxmod [||]; mkst = Array.make maxmod [||];
    mkk = Array.make maxmod [||]; mksz = Array.make maxmod [||];
    mleaf = [||] }

let mode_a = make_mode 0 "A"
  `beal_edwards_search_sieve_ra` `beal_edwards_search_sieve_da`
  BEAL_EDWARDS_SEARCH_SIEVE_KS_A BEAL_EDWARDS_SEARCH_SIEVE_DA_INTRO
  BEAL_EDWARDS_SEARCH_SIEVE_EXC_A BEAL_EDWARDS_SEARCH_SIEVE_ZERO_A

let mode_b = make_mode 1 "B"
  `beal_edwards_search_sieve_rb` `beal_edwards_search_sieve_db`
  BEAL_EDWARDS_SEARCH_SIEVE_KS_B BEAL_EDWARDS_SEARCH_SIEVE_DB_INTRO
  BEAL_EDWARDS_SEARCH_SIEVE_EXC_B TRUTH

let mode_c = make_mode 2 "C"
  `beal_edwards_search_sieve_rc` `beal_edwards_search_sieve_dc`
  BEAL_EDWARDS_SEARCH_SIEVE_KS_C BEAL_EDWARDS_SEARCH_SIEVE_DC_INTRO
  BEAL_EDWARDS_SEARCH_SIEVE_EXC_C BEAL_EDWARDS_SEARCH_SIEVE_ZERO_C

(* the residue x^2 would have: t with x^2 = a + b (A), x^2 + b = a (B),     *)
(* x^2 + a = b (C), where a and b are the residues of z^5 and y^3            *)

let target md m a b =
  if md.mid = 0 then (a + b) mod m
  else if md.mid = 1 then (a + m - b) mod m
  else (b + m - a) mod m

(* the residues w (of y) that are dead when z^5 MOD m = a *)

let dead_arr md mi a =
  let m = modval.(mi) in
  (if Array.length md.mdead.(mi) = 0 then md.mdead.(mi) <- Array.make m [||]);
  let per = md.mdead.(mi) in
  if Array.length per.(a) > 0 then per.(a) else
  let sq = sqset.(mi) and cb = cube.(mi) in
  let d = Array.init m (fun w -> not sq.(target md m a cb.(w))) in
  (per.(a) <- d; d)

(* the term ks m (D m a) Q *)

let ksterm md mi a =
  let m = modval.(mi) in
  (if Array.length md.mkst.(mi) = 0
   then md.mkst.(mi) <- Array.make m dummy_tm);
  let t = md.mkst.(mi).(a) in
  if t != dummy_tm then t else
  let dtm = mk_comb(mk_comb(md.mdcon,num m),num a) in
  let t = mk_comb(mk_comb(mk_comb(ks_c,num m),dtm),qv) in
  (md.mkst.(mi).(a) <- t; t)

(* |- D m a w for a dead residue w *)

let dfact md mi a w =
  let m = modval.(mi) in
  let b = cube.(mi).(w) in
  let t = target md m a b in
  let th0 = MP (inst md.mdintro [num m; num a; num w; num b; num t])
               (evalpow m 3 w) in
  if md.mid = 0 then MP (MP th0 (modadd m a b)) (nonres m t)
  else if md.mid = 1 then
    MP (MP (MP th0 (lt t m)) (modadd m t b)) (nonres m t)
  else MP (MP (MP th0 (lt t m)) (modadd m t a)) (nonres m t)

(* ks m (D m a) Q |- kill m w Q *)

let kk =
  let kk_sp = sp BEAL_EDWARDS_SEARCH_SIEVE_KK in
  fun md mi a w ->
    let m = modval.(mi) in
    (if Array.length md.mkk.(mi) = 0 then md.mkk.(mi) <- Array.make m [||]);
    let per = md.mkk.(mi) in
    (if Array.length per.(a) = 0 then per.(a) <- Array.make m dummy);
    let th = per.(a).(w) in
    if th != dummy then th else
    let kst = ksterm md mi a in
    let dtm = rand(rator kst) in
    let th = MP (MP (inst kk_sp [num m; dtm; num w; qv]) (dfact md mi a w))
                (ASSUME kst) in
    let th' = reshare facttm.(mi).(w) th in
    (per.(a).(w) <- th'; th')

(* |- z EXP 5 MOD m = a ==> ks m (D m a) (R z)   (z free) *)

let ksz md mi a =
  let m = modval.(mi) in
  (if Array.length md.mksz.(mi) = 0 then md.mksz.(mi) <- Array.make m dummy);
  let th = md.mksz.(mi).(a) in
  if th != dummy then th else
  let th = inst md.mks [num m; num a; zv] in
  (md.mksz.(mi).(a) <- th; th)

(* ------------------------------------------------------------------------- *)
(* Leaves: kill m w Q |- Q y for a numeral y with y MOD m = w.               *)
(* ------------------------------------------------------------------------- *)

let getleafw =
  let lsp = sp BEAL_EDWARDS_SEARCH_SIEVE_LEAFW in
  fun mi w ->
    let a = leafw.(mi) in
    if a.(w) != dummy then a.(w) else
    let m = modval.(mi) in
    let th0 = inst lsp [num m; num w; nv; qv] in
    let th = MP (UNDISCH th0) (ASSUME facttm.(mi).(w)) in
    (a.(w) <- th; th)

(* ------------------------------------------------------------------------- *)
(* The tree of residue classes of the candidates y < n. A level is a pair    *)
(* (q,m): the classes are split modulo q, and a class is dead by a kill      *)
(* modulo m, which divides the product of the q so far.                      *)
(* ------------------------------------------------------------------------- *)

type tree = {
  tn : int;                            (* the candidates are the y < n       *)
  tlev : int;                          (* number of levels                   *)
  tq : int array;                      (* level i: q                         *)
  tm : int array;                      (* level i: m                         *)
  tmi : int array;                     (* level i: the index of m            *)
  tmm : int array;                     (* level i: the product of q up to i  *)
  tnode : term array array;            (* level i, class c: ..._cls .. Q     *)
  tqy : term array;                    (* y: Q y                             *)
  tsplit : thm array array;            (* level i, class c: split lemma      *)
  tdead : thm array array;             (* level i, class c: dead lemma       *)
  tmemb : thm array;                   (* last level, class c: members       *)
  tgen : thm array;                    (* the same for a variable c, by the  *)
                                       (* number of members below n          *)
  tle : thm;                           (* |- n <= k * M for the last level   *)
  tk : int;                            (* that k                             *)
  troot : thm}                         (* ..._cls n 1 0 Q ==> ..._all n Q    *)

let make_tree =
  let root_sp = sp BEAL_EDWARDS_SEARCH_SIEVE_ROOT in
  fun n (levels : (int * int) list) ->
    let lev = length levels in
    let tq = Array.make (lev + 1) 1 and tm = Array.make (lev + 1) 1
    and tmi = Array.make (lev + 1) 0 and tmm = Array.make (lev + 1) 1 in
    let rec fill i l = match l with
        [] -> ()
      | (q,m)::rest ->
          tq.(i) <- q; tm.(i) <- m; tmm.(i) <- tmm.(i - 1) * q;
          (if tmm.(i) mod m <> 0 then failwith "make_tree: bad level");
          tmi.(i) <- modix m;
          fill (i + 1) rest in
    fill 1 levels;
    (if n > rsize || tmm.(lev) >= poolsize then failwith "make_tree: size");
    let tnode = Array.init (lev + 1) (fun i -> Array.init tmm.(i) (fun c ->
      list_mk_comb(cls_c,[num n; num tmm.(i); num c; qv]))) in
    let k = (n + tmm.(lev) - 1) / tmm.(lev) in
    let letm = mk2 le_tm (num n) (mk2 mul_tm (num k) (num tmm.(lev))) in
    { tn = n; tlev = lev; tq = tq; tm = tm; tmi = tmi; tmm = tmm;
      tnode = tnode;
      tqy = Array.init n (fun y -> mk_comb(qv,nums.(y)));
      tsplit = Array.init (lev + 1) (fun i -> Array.make tmm.(i) dummy);
      tdead = Array.init (lev + 1) (fun i -> Array.make tmm.(i) dummy);
      tmemb = Array.make tmm.(lev) dummy;
      tgen = Array.make (k + 1) dummy;
      tle = EQT_ELIM(NUM_REDUCE_CONV letm); tk = k;
      troot = reshare
        (mk_imp(tnode.(0).(0),list_mk_comb(all_c,[num n; qv])))
        (inst root_sp [num n; qv]) }

(* kill m w Q |- Q y *)

let leaf tr mi y =
  (if Array.length leafmemo.(mi) = 0
   then leafmemo.(mi) <- Array.make rsize dummy);
  let a = leafmemo.(mi) in
  if a.(y) != dummy then a.(y) else
  let m = modval.(mi) in
  let th = cut (res mi y) (INST [bits.(y),nv] (getleafw mi (y mod m))) in
  let th' = reshare tr.tqy.(y) th in
  (a.(y) <- th'; th')

(* kill m w Q |- ..._cls n M c Q, for the class c of level i *)

let deadl =
  let dsp = sp BEAL_EDWARDS_SEARCH_SIEVE_DEAD in
  fun tr i c ->
    let a = tr.tdead.(i) in
    if a.(c) != dummy then a.(c) else
    let m = tr.tm.(i) and mi = tr.tmi.(i) and mm = tr.tmm.(i) in
    let w = c mod m in
    let th0 = inst dsp
      [num tr.tn; num mm; num c; num m; num (mm / m); num w; qv] in
    let th1 = MP (MP (MP th0 (mult m (mm / m))) (rest mi c))
                 (ASSUME facttm.(mi).(w)) in
    let th = reshare tr.tnode.(i).(c) th1 in
    (a.(c) <- th; th)

(* A_0 /\ ... /\ A_(q-1) |- ..._cls n M c Q, where A_j is                    *)
(* ..._cls n (M * q) (c + j * M) Q                                           *)

let split =
  let clsj_sp = sp BEAL_EDWARDS_SEARCH_SIEVE_CLSJ
  and split_sp = sp BEAL_EDWARDS_SEARCH_SIEVE_SPLIT in
  fun tr i c ->
    let a = tr.tsplit.(i) in
    if a.(c) != dummy then a.(c) else
    let n = tr.tn in
    let q = tr.tq.(i + 1) and mm = tr.tmm.(i) and mm' = tr.tmm.(i + 1) in
    let kids = Array.init q (fun j -> tr.tnode.(i + 1).(c + j * mm)) in
    let conjtm = mk_conj kids in
    let ths = conjuncts (ASSUME conjtm) q in
    let qpred = list_mk_comb(clsj_c,[num n; num mm; num q; num c; qv]) in
    let f j =
      let t = j * mm in
      let c' = c + t in
      MP (MP (MP (MP (inst clsj_sp
            [num n; num mm; num q; num c; qv; num j; num mm'; num t; num c'])
          (mult mm q)) (mult j mm)) (add c t)) ths.(j) in
    let up = chain qpred q f in
    let th = MP (MP (inst split_sp [num n; num mm; num q; num c; qv])
                    (nonzero q)) up in
    let th' = reshare tr.tnode.(i).(c) th in
    (a.(c) <- th'; th')

(* The members lemma of the last level for a variable class c with nm        *)
(* members below n, the members y_j = c + j * M being variables too:         *)
(*   c + t_1 = y_1, ..., c + t_(k-1) = y_(k-1), n <= y_j (for j >= nm),      *)
(*   Q c /\ Q y_1 /\ ... /\ Q y_(nm-1) |- ..._cls n M c Q                    *)

let cvar = `c:num`
let yvars = Array.init 64 (fun j -> mk_var("y" ^ string_of_int j,`:num`))

let memb_generic =
  let in_sp = sp BEAL_EDWARDS_SEARCH_SIEVE_MEMJ_IN
  and out_sp = sp BEAL_EDWARDS_SEARCH_SIEVE_MEMJ_OUT
  and memb_sp = sp BEAL_EDWARDS_SEARCH_SIEVE_MEMBERS in
  let add0 = SPEC cvar ADD_0 in
  fun tr nm ->
    let n = tr.tn and mm = tr.tmm.(tr.tlev) and k = tr.tk in
    let ytm j = if j = 0 then cvar else yvars.(j) in
    let conjtm = mk_conj (Array.init nm (fun j -> mk_comb(qv,ytm j))) in
    let ths = conjuncts (ASSUME conjtm) nm in
    let qpred = list_mk_comb(memj_c,[num n; num mm; cvar; qv]) in
    let f j =
      let t = j * mm in
      let args = [num n; num mm; cvar; qv; num j; num t; ytm j] in
      let eqth =
        if j = 0 then add0
        else ASSUME (mk_eq(mk2 add_tm cvar (num t),ytm j)) in
      if j >= nm then
        MP (MP (MP (inst out_sp args) (mult j mm)) eqth)
           (ASSUME (mk2 le_tm (num n) (ytm j)))
      else
        MP (MP (MP (inst in_sp args) (mult j mm)) eqth) ths.(j) in
    let up = chain qpred k f in
    MP (MP (MP (inst memb_sp [num n; num mm; cvar; qv; num k])
               (nonzero mm)) tr.tle) up

(* Q y1 /\ ... /\ Q yk |- ..._cls n M c Q for a class c of the last level,   *)
(* where y1 < ... < yk are its members below n (there is at least one): an   *)
(* instance of the lemma above, the sums evaluated                           *)

let memb tr c =
  let a = tr.tmemb in
  if a.(c) != dummy then a.(c) else
  let n = tr.tn and mm = tr.tmm.(tr.tlev) and k = tr.tk in
  let nm = (n - c + mm - 1) / mm in
  (if tr.tgen.(nm) == dummy then tr.tgen.(nm) <- memb_generic tr nm);
  let th = ref (INST
    ((num c,cvar) ::
     map (fun j -> (num (c + j * mm),yvars.(j))) (1 -- (k - 1)))
    tr.tgen.(nm)) in
  for j = 1 to k - 1 do th := cut (add c (j * mm)) (!th) done;
  for j = nm to k - 1 do th := cut (le n (c + j * mm)) (!th) done;
  (* the hypothesis and the conclusion as the shared terms *)
  let conjtm = mk_conj (Array.init nm (fun j -> tr.tqy.(c + j * mm))) in
  let th' = reshare tr.tnode.(tr.tlev).(c) (cut (ASSUME conjtm) (!th)) in
  (a.(c) <- th'; th')

(* ------------------------------------------------------------------------- *)
(* The list of the statement: |- MEM (z,y,x) beal_edwards_search_squares for *)
(* its triples, by their values.                                             *)
(* ------------------------------------------------------------------------- *)

let int_of_intconst tm = Num.int_of_num (dest_intconst tm)

let memtab : (int * int * int,thm) Hashtbl.t =
  let tab = Hashtbl.create 500 in
  let def = beal_edwards_search_squares in
  let ltm = rand(concl def) in
  let els = Array.of_list (dest_list ltm) in
  let k = Array.length els in
  let ety = type_of els.(0) in
  let hth = prove
   (`!(h:A) t. MEM h (CONS h t)`,REWRITE_TAC[MEM])
  and tth = prove
   (`!(a:A) h t. MEM a t ==> MEM a (CONS h t)`,SIMP_TAC[MEM]) in
  let head_sp = sp (INST_TYPE [ety,`:A`] hth)
  and tail_sp = sp (INST_TYPE [ety,`:A`] tth) in
  let suff = Array.make (k + 1) (mk_list([],ety)) in
  for i = k - 1 downto 0 do suff.(i) <- mk_cons els.(i) suff.(i + 1) done;
  let memth = Array.make k dummy in
  for i = k - 1 downto 0 do
    for j = i + 1 to k - 1 do
      memth.(j) <- MP (inst tail_sp [els.(j); els.(i); suff.(i + 1)]) memth.(j)
    done;
    memth.(i) <- inst head_sp [els.(i); suff.(i + 1)]
  done;
  let memc = rator(rator(concl memth.(0))) in
  let sdef = SYM def in
  for i = 0 to k - 1 do
    let th = EQ_MP (AP_TERM (mk_comb(memc,els.(i))) sdef) memth.(i) in
    (match striplist dest_pair els.(i) with
       [tz;ty;tx] ->
         Hashtbl.add tab
           (int_of_intconst tz,int_of_intconst ty,int_of_intconst tx) th
     | _ -> failwith "memtab")
  done;
  tab

(* |- R z y for an exception: a candidate y of the row z with the root x     *)

let exception_thm md z y x =
  let key =
    if md.mid = 0 then (-z,-y,x) else if md.mid = 1 then (-z,y,x)
    else (z,-y,x) in
  let mth =
    try Hashtbl.find memtab key
    with Not_found -> failwith
      ("exception_thm: a solution that is not in the list: mode " ^
       md.mname ^ " z = " ^ string_of_int z ^ " y = " ^ string_of_int y ^
       " x = " ^ string_of_int x) in
  let th0 = inst md.mexc [num z; num y; num x] in
  let th1 = MP th0 (EQT_ELIM(NUM_REDUCE_CONV(lhand(concl th0)))) in
  MP th1 mth

(* ------------------------------------------------------------------------- *)
(* One row. First the search, in ordinary OCaml: it finds a kill for every   *)
(* dead class and every member of a surviving class, or the root of an       *)
(* exception, numbers the facts used and writes the shape of the tree on a   *)
(* tape. Then the proof: the facts are assumed as one conjunction about the  *)
(* variable Q, the tree is replayed, and Q is instantiated at the end.       *)
(* ------------------------------------------------------------------------- *)

let tape = ref (Array.make 65536 0)
let tp = ref 0

let emit v =
  (if !tp >= Array.length (!tape) then
     (let a = Array.make (2 * Array.length (!tape)) 0 in
      Array.blit (!tape) 0 a 0 (!tp); tape := a));
  (!tape).(!tp) <- v; tp := !tp + 1

(* the facts of the row: kind 0: a kill (modulus index, residue); kind 1:    *)
(* the candidate 0; kind 2: an exception (candidate, root)                   *)

let maxfact = 65536
let fkind = Array.make maxfact 0 and fa = Array.make maxfact 0
and fb = Array.make maxfact 0
let nf = ref 0

(* the moduli used in the row, and the position of a modulus among them      *)

let rowmods = Array.make maxmod 0
let nrowmods = ref 0
let modpos = Array.make maxmod (-1)

let newfact k a b =
  let i = !nf in
  if i >= maxfact then failwith "newfact: too many facts" else
  (fkind.(i) <- k; fa.(i) <- a; fb.(i) <- b; nf := i + 1; i)

let fact_index mi w =
  let a = fix.(mi) in
  let i = a.(w) in
  if i >= 0 then i else
  let i = newfact 0 mi w in
  (a.(w) <- i;
   (if modpos.(mi) < 0 then
      (modpos.(mi) <- !nrowmods; rowmods.(!nrowmods) <- mi;
       nrowmods := !nrowmods + 1));
   i)

(* counts: tested members, dead classes, split classes, classes of the last  *)
(* level, facts, exceptions, rows                                            *)

let count_leaf = ref 0 and count_dead = ref 0 and count_split = ref 0
and count_memb = ref 0 and count_fact = ref 0 and count_exc = ref 0
and count_row = ref 0

(* Codes on the tape, in the order of the traversal. In a split class, for   *)
(* each child: the number of the fact that kills it, or -1 (the child is     *)
(* treated next). In a class of the last level, for each member: the number  *)
(* of the fact that settles it.                                              *)

let pass1 md tr z =
  for i = 0 to !nf - 1 do
    if fkind.(i) = 0 then fix.(fa.(i)).(fb.(i)) <- (-1)
  done;
  for p = 0 to !nrowmods - 1 do modpos.(rowmods.(p)) <- (-1) done;
  tp := 0; nf := 0; nrowmods := 0;
  let u = z * z * z * z * z in
  let lev = tr.tlev and n = tr.tn in
  let cdead = Array.init (lev + 1) (fun i ->
    if i = 0 then [||] else
    let mi = tr.tmi.(i) in dead_arr md mi (u mod modval.(mi))) in
  let lf = md.mleaf in
  let nl = Array.length lf in
  let ldead = Array.make nl [||] in
  let exact y =
    let y3 = y * y * y in
    isqrt (if md.mid = 0 then u + y3 else if md.mid = 1 then u - y3
           else y3 - u) in
  (* the moduli beyond the list at the start of the row; new primes are      *)
  (* added to the list when all of them fail                                 *)
  let rec further y k =
    if k < Array.length md.mleaf then
      (let mi = md.mleaf.(k) in
       let m = modval.(mi) in
       if (dead_arr md mi (u mod m)).(y mod m) then mi else further y (k + 1))
    else if k > 200 then failwith
      ("pass1: no modulus for z = " ^ string_of_int z ^ " y = " ^
       string_of_int y)
    else
      (let rec np p = if is_prime p then p else np (p + 1) in
       let p = np (modval.(md.mleaf.(k - 1)) + 1) in
       md.mleaf <- Array.append md.mleaf [|modix p|];
       further y k) in
  let member y =
    if y = 0 && md.mid <> 1 then emit (newfact 1 0 0) else
    let rec go k =
      if k >= nl then -1 else
      (let mi = lf.(k) in
       (if Array.length ldead.(k) = 0 then
          ldead.(k) <- dead_arr md mi (u mod modval.(mi)));
       if ldead.(k).(y mod modval.(mi)) then mi else go (k + 1)) in
    let mi = go 0 in
    if mi >= 0 then emit (fact_index mi (y mod modval.(mi))) else
    let x = exact y in
    if x >= 0 then emit (newfact 2 y x) else
    (let mi = further y nl in
     emit (fact_index mi (y mod modval.(mi)))) in
  let rec node i c =
    if i = lev then
      (let mm = tr.tmm.(i) in
       let y = ref c in
       while !y < n do member (!y); y := !y + mm done)
    else
      (let q = tr.tq.(i + 1) and mm = tr.tmm.(i) in
       let d = cdead.(i + 1) and m = tr.tm.(i + 1) and mi = tr.tmi.(i + 1) in
       for j = 0 to q - 1 do
         let c' = c + j * mm in
         let w = c' mod m in
         if d.(w) then emit (fact_index mi w)
         else (emit (-1); node (i + 1) c')
       done) in
  node 0 0

let pass2 tr (facts : thm array) =
  let pos = ref 0 in
  let tape = !tape in
  let lev = tr.tlev and n = tr.tn in
  let rec node i c =
    if i = lev then
      (let lem = memb tr c in
       let mm = tr.tmm.(i) in
       let k = (n - c + mm - 1) / mm in
       let ths = Array.make k dummy in
       for a = 0 to k - 1 do
         let f = tape.(!pos) in
         pos := !pos + 1;
         ths.(a) <- (if fkind.(f) = 0
                     then cut facts.(f) (leaf tr fa.(f) (c + a * mm))
                     else facts.(f))
       done;
       count_memb := !count_memb + 1;
       count_leaf := !count_leaf + k;
       cut (conj_all ths) lem)
    else
      (let lem = split tr i c in
       let q = tr.tq.(i + 1) and mm = tr.tmm.(i) in
       let ths = Array.make q dummy in
       count_split := !count_split + 1;
       for j = 0 to q - 1 do
         let c' = c + j * mm in
         let code = tape.(!pos) in
         pos := !pos + 1;
         ths.(j) <-
           (if code >= 0 then
              (count_dead := !count_dead + 1;
               cut facts.(code) (deadl tr (i + 1) c'))
            else node (i + 1) c')
       done;
       cut (conj_all ths) lem) in
  let th = node 0 0 in
  MP tr.troot th

(* |- ..._all n (R z) *)

let prove_row md tr z =
  pass1 md tr z;
  let nfacts = !nf and nm = !nrowmods in
  count_fact := !count_fact + nfacts;
  count_row := !count_row + 1;
  let u = z * z * z * z * z in
  (* the conjuncts of the hypothesis: the facts of the moduli, then the      *)
  (* special facts                                                           *)
  let nsp = ref 0 in
  let sppos = Array.make nfacts (-1) in
  for i = 0 to nfacts - 1 do
    if fkind.(i) <> 0 then (sppos.(i) <- nm + !nsp; nsp := !nsp + 1)
  done;
  let nc = nm + !nsp in
  let ctm = Array.make nc dummy_tm in
  for p = 0 to nm - 1 do
    let mi = rowmods.(p) in
    ctm.(p) <- ksterm md mi (u mod modval.(mi))
  done;
  for i = 0 to nfacts - 1 do
    if fkind.(i) <> 0 then ctm.(sppos.(i)) <- tr.tqy.(fa.(i))
  done;
  let htm = mk_conj ctm in
  let hths = conjuncts (ASSUME htm) nc in
  let facts = Array.init nfacts (fun i ->
    if fkind.(i) = 0 then
      (let mi = fa.(i) in
       cut hths.(modpos.(mi)) (kk md mi (u mod modval.(mi)) fb.(i)))
    else hths.(sppos.(i))) in
  let th = pass2 tr facts in
  let th1 = DISCH htm th in
  let ztm = num z in
  let th2 = INST [mk_comb(md.mrel,ztm),qv] th1 in
  let rf = Array.make nc dummy in
  for p = 0 to nm - 1 do
    let mi = rowmods.(p) in
    rf.(p) <- MP (INST [ztm,zv] (ksz md mi (u mod modval.(mi))))
                 (rowpow mi z)
  done;
  for i = 0 to nfacts - 1 do
    if fkind.(i) = 1 then rf.(sppos.(i)) <- SPEC ztm md.mzero
    else if fkind.(i) = 2 then
      (count_exc := !count_exc + 1;
       rf.(sppos.(i)) <- exception_thm md z fa.(i) fb.(i))
  done;
  let res = MP th2 (conj_all rf) in
  if hyp res = [] then res else failwith "prove_row: hypotheses"

(* ------------------------------------------------------------------------- *)
(* One statement: |- pbeal_sv_upto (..._row n R) nz for the relation R of    *)
(* the mode, with a report of the counts.                                    *)
(* ------------------------------------------------------------------------- *)

let prove_stmt =
  let zero_sp = sp BEAL_EDWARDS_SEARCH_SIEVE_ROW_ZERO
  and intro_sp = sp BEAL_EDWARDS_SEARCH_SIEVE_ROW_INTRO in
  fun md tr nz ->
    let t0 = Sys.time() in
    let l0 = !count_leaf and d0 = !count_dead and s0 = !count_split
    and m0 = !count_memb and f0 = !count_fact and e0 = !count_exc
    and r0 = !count_row in
    let args = [num tr.tn; md.mrel] in
    let rowpred = list_mk_comb(row_c,args) in
    let f z =
      if z = 0 then inst zero_sp args
      else MP (inst intro_sp (args @ [num z])) (prove_row md tr z) in
    let th = chain rowpred nz f in
    Printf.printf
      "sieve %s: %d rows, %d members tested, %d dead classes, "
      md.mname (!count_row - r0) (!count_leaf - l0) (!count_dead - d0);
    Printf.printf "%d split classes, %d last classes, %d facts, "
      (!count_split - s0) (!count_memb - m0) (!count_fact - f0);
    Printf.printf "%d exceptions, %d moduli, %.1f s\n%!"
      (!count_exc - e0) (!nmod) (Sys.time() -. t0);
    if hyp th = [] then th else failwith "prove_stmt: hypotheses"

(* the standard moduli for single candidates: the primes below 200 that do  *)
(* not divide the modulus of the last level                                  *)

let std_leaves tr =
  let l = ref [] in
  for p = 199 downto 3 do
    if is_prime p && tr.tmm.(tr.tlev) mod p <> 0 then l := modix p :: (!l)
  done;
  Array.of_list (!l)

(* Forget all tables (they hold several hundred megabytes after a run).      *)

let reset () =
  Hashtbl.reset modtab; nmod := 0;
  for i = 0 to maxmod - 1 do
    step0.(i) <- [||]; step1.(i) <- [||]; resmemo.(i) <- [||];
    facttm.(i) <- [||]; leafw.(i) <- [||]; leafmemo.(i) <- [||];
    rowpowmemo.(i) <- [||]; fix.(i) <- [||]; sqset.(i) <- [||];
    cube.(i) <- [||]; modpos.(i) <- (-1)
  done;
  List.iter (fun md ->
    Array.fill md.mdead 0 maxmod [||]; Array.fill md.mkst 0 maxmod [||];
    Array.fill md.mkk 0 maxmod [||]; Array.fill md.mksz 0 maxmod [||];
    md.mleaf <- [||]) [mode_a; mode_b; mode_c];
  Hashtbl.reset mult_memo; Hashtbl.reset modadd_memo;
  Hashtbl.reset evalpow_memo; Hashtbl.reset resinfo_memo;
  Array.fill suc_memo 0 (Array.length suc_memo) dummy;
  tape := Array.make 16 0; tp := 0; nf := 0; nrowmods := 0

end;;
