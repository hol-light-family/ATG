(* ========================================================================= *)
(* The finite search below 2^57 as a sieve by residues: the OCaml            *)
(* functions that find the certificates and build the proofs.                *)
(*                                                                           *)
(* Source: the paper "Beal's conjecture and primes of order three", Lemma    *)
(* 2.1, with the lemmas of Beal/pbeal_search_lemmas.ml (see its header for   *)
(* the shape of a statement of the search).                                  *)
(*                                                                           *)
(* The proof of a statement, row by row (a row is a value of y):             *)
(* - The bases x of a row are split into residue classes by a few moduli     *)
(*   (the levels of a tree); a class on which x^ex is constant modulo the    *)
(*   modulus of a kill of the row is dead as a whole; the members of the     *)
(*   surviving classes of the last level are tested one by one with          *)
(*   further moduli, or with a common prime factor of x and y.               *)
(* - All lemmas about classes and members are theorems in a free predicate   *)
(*   variable Q; the kills of the row are assumed as one conjunction of      *)
(*   facts pbeal_sv_kill m s Q. So a row costs one MP and one CONJ for       *)
(*   each node of its tree and one instantiation of Q at the end, followed   *)
(*   by the proof of the kills for the value of the row.                     *)
(* - Residues of numerals are computed along their binary digits; all        *)
(*   terms are built from a pool of numerals, so that comparisons of equal   *)
(*   terms are comparisons of pointers.                                      *)
(*                                                                           *)
(* Main functions: pbs_prove_stmt (one statement) and pbs_run_family (all    *)
(* the statements of a family, stored in pbs_table). OCaml values are        *)
(* pbs_.... This file proves no theorem of its own.                          *)
(* Priority: num.                                                            *)
(* ========================================================================= *)

needs "Beal/pbeal_prelude.ml";;
needs "Beal/pbeal_defs.ml";;
needs "Beal/pbeal_search_lemmas.ml";;

prioritize_real();;
prioritize_num();;

(* ------------------------------------------------------------------------- *)
(* Integer helpers (ordinary OCaml).                                         *)
(* ------------------------------------------------------------------------- *)

let rec pbs_powmod b e m =
  if e = 0 then 1 mod m else
  let h = pbs_powmod b (e / 2) m in
  let h2 = (h * h) mod m in
  if e mod 2 = 1 then (h2 * (b mod m)) mod m else h2;;

let rec pbs_gcd a b = if b = 0 then a else pbs_gcd b (a mod b);;

let pbs_lim57 = 1 lsl 57;;

(* the least b with b^e >= 2^57 *)

let pbs_nbase =
  let memo : (int,int) Hashtbl.t = Hashtbl.create 20 in
  let rec pw b k acc =
    if k = 0 then acc else
    if acc > pbs_lim57 / b then pbs_lim57 else pw b (k - 1) (acc * b) in
  let rec go e b = if pw b e 1 >= pbs_lim57 then b else go e (b + 1) in
  fun e -> try Hashtbl.find memo e with Not_found ->
           (let b = go e 1 in Hashtbl.add memo e b; b);;

(* the smallest prime factor *)

let pbs_spf n =
  let rec go d =
    if d * d > n then n else if n mod d = 0 then d else go (d + 1) in
  go 2;;

let pbs_is_prime n = n >= 2 && pbs_spf n = n;;

(* the moduli for the tests of single pairs, for a third exponent ez: 9, 16  *)
(* or ez^2, then the primes that are 1 modulo 3, 4 or ez                     *)

let pbs_leaf_moduli ez count =
  let md = if ez = 4 then 4 else ez in
  let rec primes n k acc =
    if k = 0 then List.rev acc else
    if pbs_is_prime n && (n - 1) mod md = 0
    then primes (n + 1) (k - 1) (n :: acc) else primes (n + 1) k acc in
  let first = if ez = 3 then [9] else if ez = 4 then [16] else [ez * ez] in
  first @ primes 2 count [];;

(* ------------------------------------------------------------------------- *)
(* Terms: a pool of numerals, so that equal numerals are the same object.    *)
(* ------------------------------------------------------------------------- *)

let pbs_poolsize = 65536;;
let pbs_bit0_c = `BIT0` and pbs_bit1_c = `BIT1` and pbs_zero_c = `_0`
and pbs_numeral_c = `NUMERAL`;;
let pbs_bits = Array.make pbs_poolsize pbs_zero_c;;
let pbs_nums = Array.make pbs_poolsize (mk_comb(pbs_numeral_c,pbs_zero_c));;

for x = 1 to pbs_poolsize - 1 do
  pbs_bits.(x) <- mk_comb((if x land 1 = 1 then pbs_bit1_c else pbs_bit0_c),
                          pbs_bits.(x lsr 1));
  pbs_nums.(x) <- mk_comb(pbs_numeral_c,pbs_bits.(x))
done;;

let pbs_num x =
  if x < pbs_poolsize then pbs_nums.(x) else mk_small_numeral x;;

let pbs_exp_tm = `(EXP):num->num->num` and pbs_mod_tm = `(MOD):num->num->num`
and pbs_add_tm = `(+):num->num->num` and pbs_mul_tm = `( * ):num->num->num`
and pbs_lt_tm = `(<):num->num->bool` and pbs_le_tm = `(<=):num->num->bool`
and pbs_suc_tm = `SUC`;;

let pbs_qv = `Q:num->bool` and pbs_vv = `v:num` and pbs_nv = `n:num`;;

let pbs_kill_c = `pbeal_sv_kill` and pbs_cls_c = `pbeal_sv_cls`
and pbs_clsj_c = `pbeal_sv_clsj` and pbs_memj_c = `pbeal_sv_memj`
and pbs_resb_c = `pbeal_sv_resb` and pbs_all_c = `pbeal_sv_all`
and pbs_row_c =
  `pbeal_sv_row:num->num->num->(num->num->bool)->num->bool`
and pbs_sum_c = `pbeal_sv_sum` and pbs_dif_c = `pbeal_sv_dif`;;

(* the conjunction constant as the rule CONJ produces it *)

let pbs_and = rator(rator(concl(CONJ TRUTH TRUTH)));;

let pbs_mk_conj (a : term array) =
  let k = Array.length a in
  let acc = ref a.(k - 1) in
  for i = k - 2 downto 0 do
    acc := mk_comb(mk_comb(pbs_and,a.(i)),!acc)
  done;
  !acc;;

let pbs_conjuncts th k =
  let a = Array.make k th in
  let cur = ref th in
  for i = 0 to k - 2 do
    a.(i) <- CONJUNCT1 (!cur); cur := CONJUNCT2 (!cur)
  done;
  a.(k - 1) <- !cur; a;;

(* the same theorem with the given (alpha-equivalent) term as conclusion *)

let pbs_reshare tm th = EQ_MP (REFL tm) th;;

(* a lemma with its quantifiers stripped, and its variables *)

let pbs_sp th =
  let vs,_ = strip_forall(concl th) in (vs,SPECL vs th);;

let pbs_inst (vs,th) tms =
  let rec zp ts vs = match ts with
      [] -> []
    | t::ts' -> (t,hd vs) :: zp ts' (tl vs) in
  INST (zp tms vs) th;;

let pbs_dummy = TRUTH;;

(* ------------------------------------------------------------------------- *)
(* Small arithmetic facts on numerals.                                       *)
(* ------------------------------------------------------------------------- *)

let pbs_lt a b =
  EQT_ELIM(NUM_LT_CONV(mk_binop pbs_lt_tm (pbs_num a) (pbs_num b)));;
let pbs_le a b =
  EQT_ELIM(NUM_LE_CONV(mk_binop pbs_le_tm (pbs_num a) (pbs_num b)));;
let pbs_add a b = NUM_ADD_CONV(mk_binop pbs_add_tm (pbs_num a) (pbs_num b));;
let pbs_neq a b = EQF_ELIM(NUM_EQ_CONV(mk_eq(pbs_num a,pbs_num b)));;
let pbs_nonzero a = pbs_neq a 0;;

let pbs_mult =
  let memo : (int * int,thm) Hashtbl.t = Hashtbl.create 5000 in
  fun a b -> try Hashtbl.find memo (a,b) with Not_found ->
    (let th = NUM_MULT_CONV(mk_binop pbs_mul_tm (pbs_num a) (pbs_num b)) in
     Hashtbl.add memo (a,b) th; th);;

(* |- (a + b) MOD m = c for a, b < m *)

let pbs_modadd =
  let lt_sp = pbs_sp PBEAL_SV_MODADD_LT
  and ge_sp = pbs_sp PBEAL_SV_MODADD_GE in
  fun m a b ->
    let s = a + b in
    if s < m then
      MP (MP (pbs_inst lt_sp [pbs_num a; pbs_num b; pbs_num s; pbs_num m])
             (pbs_add a b)) (pbs_lt s m)
    else
      let c = s - m in
      MP (MP (MP (pbs_inst ge_sp
                   [pbs_num a; pbs_num b; pbs_num c; pbs_num m; pbs_num s])
                 (pbs_add a b)) (pbs_add m c)) (pbs_lt c m);;

let pbs_modmul m a b =
  NUM_REDUCE_CONV(mk_binop pbs_mod_tm
     (mk_binop pbs_mul_tm (pbs_num a) (pbs_num b)) (pbs_num m));;

(* ------------------------------------------------------------------------- *)
(* The registry of moduli and the data kept for each of them.                *)
(* ------------------------------------------------------------------------- *)

let pbs_maxmod = 4096;;
let pbs_modtab : (int,int) Hashtbl.t = Hashtbl.create 500;;
let pbs_modval = Array.make pbs_maxmod 0;;
let pbs_nmod = ref 0;;
let pbs_ressize = 20000;;

let pbs_step0 : thm array array = Array.make pbs_maxmod [||];;
let pbs_step1 : thm array array = Array.make pbs_maxmod [||];;
let pbs_resmemo : thm array array = Array.make pbs_maxmod [||];;
let pbs_killtm : term array array = Array.make pbs_maxmod [||];;
let pbs_facttm : term array array = Array.make pbs_maxmod [||];;
let pbs_fix : int array array = Array.make pbs_maxmod [||];;

let pbs_modix m =
  try Hashtbl.find pbs_modtab m with Not_found ->
    let i = !pbs_nmod in
    if i >= pbs_maxmod then failwith "pbs_modix: too many moduli" else
    (Hashtbl.add pbs_modtab m i; pbs_modval.(i) <- m; pbs_nmod := i + 1;
     pbs_step0.(i) <- Array.make m pbs_dummy;
     pbs_step1.(i) <- Array.make m pbs_dummy;
     pbs_killtm.(i) <- Array.init m (fun s ->
        mk_comb(mk_comb(pbs_kill_c,pbs_num m),pbs_num s));
     pbs_facttm.(i) <- Array.init m (fun s ->
        mk_comb(pbs_killtm.(i).(s),pbs_qv));
     pbs_fix.(i) <- Array.make m (-1);
     i);;

(* ------------------------------------------------------------------------- *)
(* Residues of numerals: |- bits MOD m = w, along the bits of the numeral.   *)
(* ------------------------------------------------------------------------- *)

let pbs_getstep0 =
  let sp = pbs_sp PBEAL_SV_RES_BIT0 in
  fun mi w ->
    let a = pbs_step0.(mi) in
    if a.(w) != pbs_dummy then a.(w) else
    let m = pbs_modval.(mi) in
    let w0 = (w + w) mod m in
    let th = MP (pbs_inst sp [pbs_num m; pbs_num w; pbs_num w0])
                (pbs_modadd m w w) in
    (a.(w) <- th; th);;

let pbs_getstep1 =
  let sp = pbs_sp PBEAL_SV_RES_BIT1 in
  fun mi w ->
    let a = pbs_step1.(mi) in
    if a.(w) != pbs_dummy then a.(w) else
    let m = pbs_modval.(mi) in
    let w0 = (w + w) mod m in
    let w1 = (w0 + 1) mod m in
    let th = MP (MP (pbs_inst sp
                      [pbs_num m; pbs_num w; pbs_num w0; pbs_num w1])
                    (pbs_modadd m w w)) (pbs_modadd m w0 1) in
    (a.(w) <- th; th);;

let pbs_res =
  let zsp = pbs_sp PBEAL_SV_RES_ZERO in
  let rec res mi x =
    (if Array.length pbs_resmemo.(mi) = 0
     then pbs_resmemo.(mi) <- Array.make pbs_ressize pbs_dummy);
    let memo = pbs_resmemo.(mi) in
    if x < pbs_ressize && memo.(x) != pbs_dummy then memo.(x) else
    let m = pbs_modval.(mi) in
    let th =
      if x = 0 then pbs_inst zsp [pbs_num m] else
      let p = x lsr 1 in
      let thp = res mi p in
      let w = p mod m in
      let step = if x land 1 = 0 then pbs_getstep0 mi w
                 else pbs_getstep1 mi w in
      MP (INST [pbs_bits.(p),pbs_nv] step) thp in
    (if x < pbs_ressize then memo.(x) <- th);
    th in
  res;;

(* |- NUMERAL bits MOD m = w *)

let pbs_rest =
  let sp = pbs_sp PBEAL_SV_RES_NUMERAL in
  fun mi x ->
    let m = pbs_modval.(mi) in
    MP (pbs_inst sp [pbs_bits.(x); pbs_num m; pbs_num (x mod m)])
       (pbs_res mi x);;

(* ------------------------------------------------------------------------- *)
(* Powers of residues: |- w EXP e MOD m = t for w < m.                       *)
(* ------------------------------------------------------------------------- *)

let pbs_evalpow =
  let memo : (int * int * int,thm) Hashtbl.t = Hashtbl.create 20000 in
  let even_sp = pbs_sp PBEAL_SV_EVALPOW_EVEN
  and odd_sp = pbs_sp PBEAL_SV_EVALPOW_ODD in
  let rec evalpow m e w =
    try Hashtbl.find memo (m,e,w) with Not_found ->
    let t = pbs_powmod w e m in
    let th =
      if e <= 5 then
        let lhs = mk_binop pbs_mod_tm
                   (mk_binop pbs_exp_tm (pbs_num w) (pbs_num e)) (pbs_num m) in
        pbs_reshare (mk_eq(lhs,pbs_num t)) (NUM_REDUCE_CONV lhs)
      else
        let f = e / 2 in
        let thf = evalpow m f w in
        let u = pbs_powmod w f m in
        let v = (u * u) mod m in
        if e mod 2 = 0 then
          MP (MP (MP (pbs_inst even_sp
                 [pbs_num w; pbs_num f; pbs_num e; pbs_num m; pbs_num u;
                  pbs_num t])
               (pbs_add f f)) thf) (pbs_modmul m u u)
        else
          MP (MP (MP (MP (pbs_inst odd_sp
                 [pbs_num w; pbs_num f; pbs_num e; pbs_num m; pbs_num u;
                  pbs_num v; pbs_num t])
               (NUM_REDUCE_CONV(mk_comb(pbs_suc_tm,
                    mk_binop pbs_add_tm (pbs_num f) (pbs_num f))))) thf)
               (pbs_modmul m u u)) (pbs_modmul m v w) in
    (Hashtbl.add memo (m,e,w) th; th) in
  evalpow;;

(* |- n MOD m = w ==> NUMERAL n EXP e MOD m = t   (n free) *)

let pbs_poww =
  let memo : (int * int * int,thm) Hashtbl.t = Hashtbl.create 20000 in
  let sp = pbs_sp PBEAL_SV_POWW in
  fun mi e w ->
    try Hashtbl.find memo (mi,e,w) with Not_found ->
    let m = pbs_modval.(mi) in
    let t = pbs_powmod w e m in
    let th = MP (pbs_inst sp [pbs_num m; pbs_num e; pbs_num w; pbs_num t])
                (pbs_evalpow m e w) in
    (Hashtbl.add memo (mi,e,w) th; th);;

(* |- n MOD m = w ==> pbeal_sv_kill m s Q ==> Q (NUMERAL n EXP e)            *)
(* (n and Q free)                                                            *)

let pbs_leafw =
  let memo : (int * int * int,thm) Hashtbl.t = Hashtbl.create 20000 in
  let sp = pbs_sp PBEAL_SV_LEAFW in
  fun mi e w ->
    try Hashtbl.find memo (mi,e,w) with Not_found ->
    let m = pbs_modval.(mi) in
    let s = pbs_powmod w e m in
    let th = MP (pbs_inst sp [pbs_num m; pbs_num e; pbs_num w; pbs_num s])
                (pbs_evalpow m e w) in
    (Hashtbl.add memo (mi,e,w) th; th);;

(* ------------------------------------------------------------------------- *)
(* Chains: |- pbeal_sv_upto Q n from the theorems |- Q k for k < n.          *)
(* ------------------------------------------------------------------------- *)

let pbs_upto =
  let z_sp = pbs_sp PBEAL_SV_UPTO_0 and s_sp = pbs_sp PBEAL_SV_UPTO_SUC in
  fun qpred n (f : int -> thm) ->
    let th = ref (pbs_inst z_sp [qpred]) in
    for k = 0 to n - 1 do
      let ths = NUM_SUC_CONV(mk_comb(pbs_suc_tm,pbs_num k)) in
      th := MP (MP (MP (pbs_inst s_sp [qpred; pbs_num k; pbs_num (k + 1)])
                       ths) (!th)) (f k)
    done;
    !th;;

(* ------------------------------------------------------------------------- *)
(* Bounds of bases, lists of residues of powers, non-residues.               *)
(* ------------------------------------------------------------------------- *)

(* |- !z. z EXP e < 2 EXP 57 ==> z < n *)

let pbs_bound =
  let memo : (int,thm) Hashtbl.t = Hashtbl.create 20 in
  let sp = pbs_sp PBEAL_SV_BOUND in
  fun e ->
    try Hashtbl.find memo e with Not_found ->
    let n = pbs_nbase e in
    let th0 = pbs_inst sp [pbs_num n; pbs_num e] in
    let th = MP th0 (EQT_ELIM(NUM_REDUCE_CONV(lhand(concl th0)))) in
    (Hashtbl.add memo e th; th);;

(* the residues modulo m of the e-th powers below 2^57 (of all e-th powers   *)
(* when the bases are not all below m)                                       *)

let pbs_resset =
  let memo : (int * int,bool array) Hashtbl.t = Hashtbl.create 200 in
  fun m e ->
    try Hashtbl.find memo (m,e) with Not_found ->
    let nz = pbs_nbase e in
    let bound = if m <= nz then m else nz in
    let rset = Array.make m false in
    for w = 0 to bound - 1 do rset.(pbs_powmod w e m) <- true done;
    (Hashtbl.add memo (m,e) rset; rset);;

type pbs_resinfo = {
  rlist : int array;          (* the residues, sorted                        *)
  rsuff : term array;         (* the suffixes of the list as terms           *)
  rthm : thm;                 (* |- pbeal_sv_resl m e L                      *)
  rnon : thm array};;         (* |- pbeal_sv_nonres m e t, made on demand    *)

let pbs_resinfo =
  let memo : (int * int,pbs_resinfo) Hashtbl.t = Hashtbl.create 200 in
  let head_sp = pbs_sp PBEAL_SV_MEM_HEAD and tail_sp = pbs_sp PBEAL_SV_MEM_TAIL
  and resb_sp = pbs_sp PBEAL_SV_RESB and a_sp = pbs_sp PBEAL_SV_RESL_A
  and b_sp = pbs_sp PBEAL_SV_RESL_B in
  fun m e ->
    try Hashtbl.find memo (m,e) with Not_found ->
    let nz = pbs_nbase e in
    let bound = if m <= nz then m else nz in
    let rset = pbs_resset m e in
    let rl = ref [] in
    for t = m - 1 downto 0 do if rset.(t) then rl := t :: (!rl) done;
    let rlist = Array.of_list (!rl) in
    let k = Array.length rlist in
    let rsuff = Array.make (k + 1) `[]:num list` in
    for i = k - 1 downto 0 do
      rsuff.(i) <- mk_cons (pbs_num rlist.(i)) rsuff.(i + 1)
    done;
    let ltm = rsuff.(0) in
    (* membership theorems |- MEM t L, by position *)
    let memth = Array.make k pbs_dummy in
    for i = k - 1 downto 0 do
      for j = i + 1 to k - 1 do
        memth.(j) <- MP (pbs_inst tail_sp
           [pbs_num rlist.(j); pbs_num rlist.(i); rsuff.(i + 1)]) memth.(j)
      done;
      memth.(i) <- pbs_inst head_sp [pbs_num rlist.(i); rsuff.(i + 1)]
    done;
    let pos = Array.make m (-1) in
    Array.iteri (fun i t -> pos.(t) <- i) rlist;
    let qpred = list_mk_comb(pbs_resb_c,[pbs_num m; pbs_num e; ltm]) in
    let f w =
      let t = pbs_powmod w e m in
      MP (MP (pbs_inst resb_sp
               [pbs_num m; pbs_num e; ltm; pbs_num w; pbs_num t])
             (pbs_evalpow m e w)) memth.(pos.(t)) in
    let up = pbs_upto qpred bound f in
    let rthm =
      if m <= nz then
        MP (MP (pbs_inst a_sp [pbs_num m; pbs_num e; ltm]) (pbs_nonzero m)) up
      else
        MP (MP (pbs_inst b_sp [pbs_num m; pbs_num e; ltm; pbs_num nz])
               (pbs_bound e)) up in
    let ri = { rlist = rlist; rsuff = rsuff; rthm = rthm;
               rnon = Array.make m pbs_dummy } in
    (Hashtbl.add memo (m,e) ri; ri);;

(* |- pbeal_sv_nonres m e t *)

let pbs_nonres =
  let nil_sp = pbs_sp PBEAL_SV_NOTMEM_NIL
  and cons_sp = pbs_sp PBEAL_SV_NOTMEM_CONS
  and non_sp = pbs_sp PBEAL_SV_NONRES in
  fun m e t ->
    let ri = pbs_resinfo m e in
    if ri.rnon.(t) != pbs_dummy then ri.rnon.(t) else
    let k = Array.length ri.rlist in
    let th = ref (pbs_inst nil_sp [pbs_num t]) in
    for i = k - 1 downto 0 do
      let h = ri.rlist.(i) in
      th := MP (MP (pbs_inst cons_sp [pbs_num t; pbs_num h; ri.rsuff.(i + 1)])
                   (pbs_neq t h)) (!th)
    done;
    let res = MP (MP (pbs_inst non_sp
                       [pbs_num m; pbs_num e; ri.rsuff.(0); pbs_num t])
                     ri.rthm) (!th) in
    (ri.rnon.(t) <- res; res);;

(* ------------------------------------------------------------------------- *)
(* The context of a relation (sum or difference, third exponent).            *)
(* ------------------------------------------------------------------------- *)

type pbs_tctx = {
  tsum : bool;                                          (* sum or difference *)
  tez : int;                                           (* the third exponent *)
  trel : term;                         (* pbeal_sv_sum ez or pbeal_sv_dif ez *)
  tmods : int array;                 (* moduli for the tests of single pairs *)
  tdead : bool array array array;   (* modulus index, r: the dead residues s *)
  tvk : (int * int * int,thm) Hashtbl.t};;    (* (modulus index, r, s): kill *)

let pbs_make_tctx =
  let memo : (bool * int,pbs_tctx) Hashtbl.t = Hashtbl.create 50 in
  fun sum ez ->
    try Hashtbl.find memo (sum,ez) with Not_found ->
    let tc =
     { tsum = sum; tez = ez;
       trel = mk_comb((if sum then pbs_sum_c else pbs_dif_c),pbs_num ez);
       tmods = Array.of_list(pbs_leaf_moduli ez 60);
       tdead = Array.make pbs_maxmod [||];
       tvk = Hashtbl.create 5000 } in
    (Hashtbl.add memo (sum,ez) tc; tc);;

(* the residues s (of u) that are dead when v MOD m = r *)

let pbs_dead_arr tc mi r =
  let m = pbs_modval.(mi) in
  (if Array.length tc.tdead.(mi) = 0 then tc.tdead.(mi) <- Array.make m [||]);
  let per = tc.tdead.(mi) in
  if Array.length per.(r) > 0 then per.(r) else
  let rset = pbs_resset m tc.tez in
  let d = Array.init m (fun s ->
    pbs_gcd (pbs_gcd r s) m > 1 ||
    (if tc.tsum then not rset.((s + r) mod m)
     else not rset.((r + m - s) mod m) && not rset.((s + m - r) mod m))) in
  (per.(r) <- d; d);;

(* |- v MOD m = r ==> pbeal_sv_kill m s (R v)   (v free) *)

let pbs_vk =
  let sgcd_sp = pbs_sp PBEAL_SV_KILL_SUM_GCD
  and dgcd_sp = pbs_sp PBEAL_SV_KILL_DIF_GCD
  and sres_sp = pbs_sp PBEAL_SV_KILL_SUM
  and dres_sp = pbs_sp PBEAL_SV_KILL_DIF in
  fun tc mi r s ->
    try Hashtbl.find tc.tvk (mi,r,s) with Not_found ->
    let m = pbs_modval.(mi) and ez = tc.tez in
    let g = pbs_gcd (pbs_gcd r s) m in
    let th =
      if g > 1 then
        let d = pbs_spf g in
        MP (MP (MP (MP (pbs_inst (if tc.tsum then sgcd_sp else dgcd_sp)
              [pbs_num d; pbs_num (m / d); pbs_num (r / d); pbs_num (s / d);
               pbs_num m; pbs_num r; pbs_num s; pbs_num ez])
            (pbs_lt 1 d)) (pbs_mult d (m / d))) (pbs_mult d (r / d)))
           (pbs_mult d (s / d))
      else if tc.tsum then
        let t = (s + r) mod m in
        MP (MP (pbs_inst sres_sp
              [pbs_num m; pbs_num ez; pbs_num r; pbs_num s; pbs_num t])
            (pbs_modadd m s r)) (pbs_nonres m ez t)
      else
        let t1 = (r + m - s) mod m and t2 = (s + m - r) mod m in
        MP (MP (MP (MP (MP (MP (pbs_inst dres_sp
              [pbs_num m; pbs_num ez; pbs_num r; pbs_num s; pbs_num t1;
               pbs_num t2])
            (pbs_lt t1 m)) (pbs_lt t2 m)) (pbs_modadd m s t1))
            (pbs_modadd m r t2)) (pbs_nonres m ez t1)) (pbs_nonres m ez t2) in
    let target =
      mk_imp(mk_eq(mk_binop pbs_mod_tm pbs_vv (pbs_num m),pbs_num r),
             mk_comb(pbs_killtm.(mi).(s),mk_comb(tc.trel,pbs_vv))) in
    let th' = pbs_reshare target th in
    (Hashtbl.add tc.tvk (mi,r,s) th'; th');;

(* ------------------------------------------------------------------------- *)
(* The context of the row variable: exponent, range, residues of powers.     *)
(* ------------------------------------------------------------------------- *)

type pbs_yctx = {
  ye : int; yn : int;
  ypow : term array;                                             (* y EXP ey *)
  ypw : int array array;                   (* modulus index: w -> w^ey mod m *)
  ypowres : thm array array};;       (* modulus index: |- y EXP ey MOD m = r *)

let pbs_make_yctx =
  let memo : (int,pbs_yctx) Hashtbl.t = Hashtbl.create 50 in
  fun e ->
    try Hashtbl.find memo e with Not_found ->
    let n = pbs_nbase e in
    let yc =
     { ye = e; yn = n;
       ypow = Array.init n (fun y ->
                mk_binop pbs_exp_tm (pbs_num y) (pbs_num e));
       ypw = Array.make pbs_maxmod [||];
       ypowres = Array.make pbs_maxmod [||] } in
    (Hashtbl.add memo e yc; yc);;

let pbs_yres yc mi y =
  let m = pbs_modval.(mi) in
  (if Array.length yc.ypw.(mi) = 0 then
     yc.ypw.(mi) <- Array.init m (fun w -> pbs_powmod w yc.ye m));
  yc.ypw.(mi).(y mod m);;

let pbs_ypowres yc mi y =
  (if Array.length yc.ypowres.(mi) = 0 then
     yc.ypowres.(mi) <- Array.make yc.yn pbs_dummy);
  let a = yc.ypowres.(mi) in
  if a.(y) != pbs_dummy then a.(y) else
  let m = pbs_modval.(mi) in
  let th = MP (INST [pbs_bits.(y),pbs_nv] (pbs_poww mi yc.ye (y mod m)))
              (pbs_res mi y) in
  (a.(y) <- th; th);;

(* ------------------------------------------------------------------------- *)
(* The context of the column variable: exponent, range, the tree of residue  *)
(* classes with its lemmas (made on demand). A level of the tree is a triple *)
(* (q,a,m): the classes are split modulo q; a kill modulo m applies to the   *)
(* whole class, because x^ex modulo m is a function of x modulo a, and a     *)
(* divides the product of the q of the levels so far.                        *)
(* ------------------------------------------------------------------------- *)

type pbs_xctx = {
  xe : int; xn : int;
  xpow : term array;                                             (* x EXP ex *)
  xqx : term array;                                          (* Q (x EXP ex) *)
  xleaf : thm array array;                   (* modulus index, x: leaf lemma *)
  xres : int array array;                    (* modulus index, x: x^ex mod m *)
  xlev : int;                                            (* number of levels *)
  xcq : int array;                                             (* level i: q *)
  xca : int array;                                             (* level i: a *)
  xcm : int array;                                             (* level i: m *)
  xcmi : int array;                               (* level i: the index of m *)
  xamp : thm array;                       (* level i: |- !x. x^e MOD m = ... *)
  xmm : int array;                      (* level i: the product of q up to i *)
  xcs : int array array;                     (* level i, class c: x^ex mod m *)
  xnode : term array array;           (* level i, class c: pbeal_sv_cls .. Q *)
  xsplit : thm array array;                 (* level i, class c: split lemma *)
  xdeadl : thm array array;                  (* level i, class c: dead lemma *)
  xmemb : thm array array;                (* level i, class c: members lemma *)
  xmembers : int array array array;         (* level i, class c: the members *)
  mutable xroot : thm};;            (* |- pbeal_sv_cls n e 1 0 Q ==> ..all.. *)

let pbs_amp =
  let std_sp = pbs_sp PBEAL_SV_AMP_STD in
  fun q m e ->
    if q = m then GEN `x:num` (pbs_inst std_sp [pbs_num m; pbs_num e])
    else if q = 2 && m = 16 && e = 4 then PBEAL_SV_AMP_16
    else if q = 5 && m = 25 && e = 5 then PBEAL_SV_AMP_25
    else failwith "pbs_amp: no amplification theorem";;

let pbs_make_xctx =
  let memo : (int * (int * int * int) list,pbs_xctx) Hashtbl.t =
    Hashtbl.create 200 in
  let root_sp = pbs_sp PBEAL_SV_ROOT in
  fun e (levels : (int * int * int) list) ->
    try Hashtbl.find memo (e,levels) with Not_found ->
    let n = pbs_nbase e in
    let lev = length levels in
    let xcq = Array.make (lev + 1) 1 and xca = Array.make (lev + 1) 1
    and xcm = Array.make (lev + 1) 1 and xcmi = Array.make (lev + 1) 0
    and xmm = Array.make (lev + 1) 1
    and xamp = Array.make (lev + 1) pbs_dummy in
    let rec fill i l = match l with
        [] -> ()
      | (q,a,m)::rest ->
          xcq.(i) <- q; xca.(i) <- a; xcm.(i) <- m;
          xmm.(i) <- xmm.(i - 1) * q;
          (if xmm.(i) mod a <> 0 then failwith "pbs_make_xctx: bad level");
          xcmi.(i) <- pbs_modix m;
          xamp.(i) <- pbs_amp a m e;
          fill (i + 1) rest in
    fill 1 levels;
    (if xmm.(lev) >= pbs_poolsize then failwith "pbs_make_xctx: too deep");
    let xpow = Array.init n (fun x ->
      mk_binop pbs_exp_tm (pbs_num x) (pbs_num e)) in
    let xnode = Array.init (lev + 1) (fun i -> Array.init xmm.(i) (fun c ->
      list_mk_comb(pbs_cls_c,
        [pbs_num n; pbs_num e; pbs_num xmm.(i); pbs_num c; pbs_qv]))) in
    let xc =
     { xe = e; xn = n; xpow = xpow;
       xqx = Array.map (fun t -> mk_comb(pbs_qv,t)) xpow;
       xleaf = Array.make pbs_maxmod [||];
       xres = Array.make pbs_maxmod [||];
       xlev = lev; xcq = xcq; xca = xca; xcm = xcm; xcmi = xcmi; xamp = xamp;
       xmm = xmm;
       xcs = Array.init (lev + 1) (fun i ->
         if i = 0 then [||] else
         Array.init xmm.(i) (fun c -> pbs_powmod (c mod xca.(i)) e xcm.(i)));
       xnode = xnode;
       xsplit = Array.init (lev + 1) (fun i -> Array.make xmm.(i) pbs_dummy);
       xdeadl = Array.init (lev + 1) (fun i -> Array.make xmm.(i) pbs_dummy);
       xmemb = Array.init (lev + 1) (fun i -> Array.make xmm.(i) pbs_dummy);
       xmembers = Array.init (lev + 1) (fun i -> Array.make xmm.(i) [||]);
       xroot = pbs_dummy } in
    xc.xroot <- pbs_reshare
       (mk_imp(xnode.(0).(0),
               list_mk_comb(pbs_all_c,[pbs_num n; pbs_num e; pbs_qv])))
       (pbs_inst root_sp [pbs_num n; pbs_num e; pbs_qv]);
    (Hashtbl.add memo (e,levels) xc; xc);;

let pbs_xres xc mi =
  (if Array.length xc.xres.(mi) = 0 then
     (let m = pbs_modval.(mi) in
      let pw = Array.init m (fun w -> pbs_powmod w xc.xe m) in
      xc.xres.(mi) <- Array.init xc.xn (fun x -> pw.(x mod m))));
  xc.xres.(mi);;

(* |- pbeal_sv_kill m s Q ==> Q (x EXP ex) *)

let pbs_leaf xc mi x =
  (if Array.length xc.xleaf.(mi) = 0 then
     xc.xleaf.(mi) <- Array.make xc.xn pbs_dummy);
  let a = xc.xleaf.(mi) in
  if a.(x) != pbs_dummy then a.(x) else
  let m = pbs_modval.(mi) in
  let w = x mod m in
  let s = (pbs_xres xc mi).(x) in
  let th = MP (INST [pbs_bits.(x),pbs_nv] (pbs_leafw mi xc.xe w))
              (pbs_res mi x) in
  let th' = pbs_reshare (mk_imp(pbs_facttm.(mi).(s),xc.xqx.(x))) th in
  (a.(x) <- th'; th');;

(* |- pbeal_sv_kill m s Q ==> pbeal_sv_cls n e M c Q *)

let pbs_deadl =
  let sp = pbs_sp PBEAL_SV_DEAD in
  fun xc i c ->
    let a = xc.xdeadl.(i) in
    if a.(c) != pbs_dummy then a.(c) else
    let q = xc.xca.(i) and m = xc.xcm.(i) and mm = xc.xmm.(i) in
    let w = c mod q in
    let s = xc.xcs.(i).(c) in
    let th0 = pbs_inst sp
      [pbs_num xc.xn; pbs_num xc.xe; pbs_num mm; pbs_num c; pbs_num q;
       pbs_num m; pbs_num (mm / q); pbs_num w; pbs_num s; pbs_qv] in
    let th1 = MP (MP (MP (MP th0 xc.xamp.(i)) (pbs_mult q (mm / q)))
                     (pbs_rest (pbs_modix q) c)) (pbs_evalpow m xc.xe w) in
    let th = pbs_reshare
      (mk_imp(pbs_facttm.(xc.xcmi.(i)).(s),xc.xnode.(i).(c))) th1 in
    (a.(c) <- th; th);;

(* |- A_0 /\ ... /\ A_(q-1) ==> pbeal_sv_cls n e M c Q, where A_j is         *)
(* pbeal_sv_cls n e (M * q) (c + j * M) Q                                    *)

let pbs_split =
  let clsj_sp = pbs_sp PBEAL_SV_CLSJ and split_sp = pbs_sp PBEAL_SV_SPLIT in
  fun xc i c ->
    let a = xc.xsplit.(i) in
    if a.(c) != pbs_dummy then a.(c) else
    let n = xc.xn and e = xc.xe in
    let q = xc.xcq.(i + 1) and mm = xc.xmm.(i) and mm' = xc.xmm.(i + 1) in
    let kids = Array.init q (fun j -> xc.xnode.(i + 1).(c + j * mm)) in
    let conjtm = pbs_mk_conj kids in
    let ths = pbs_conjuncts (ASSUME conjtm) q in
    let qpred = list_mk_comb(pbs_clsj_c,
      [pbs_num n; pbs_num e; pbs_num mm; pbs_num q; pbs_num c; pbs_qv]) in
    let f j =
      let t = j * mm in
      let c' = c + t in
      MP (MP (MP (MP (pbs_inst clsj_sp
            [pbs_num n; pbs_num e; pbs_num mm; pbs_num q; pbs_num c; pbs_qv;
             pbs_num j; pbs_num mm'; pbs_num t; pbs_num c'])
          (pbs_mult mm q)) (pbs_mult j mm)) (pbs_add c t)) ths.(j) in
    let up = pbs_upto qpred q f in
    let th = MP (MP (pbs_inst split_sp
          [pbs_num n; pbs_num e; pbs_num mm; pbs_num q; pbs_num c; pbs_qv])
        (pbs_nonzero q)) up in
    let th' = pbs_reshare (mk_imp(conjtm,xc.xnode.(i).(c)))
                          (DISCH conjtm th) in
    (a.(c) <- th'; th');;

(* |- Q (x1 EXP e) /\ ... /\ Q (xk EXP e) ==> pbeal_sv_cls n e M c Q, where  *)
(* x1 < ... < xk are the numbers 0 < x < n in the class (kept in xmembers);  *)
(* no antecedent if there is none                                            *)

let pbs_memb =
  let in_sp = pbs_sp PBEAL_SV_MEMJ_IN and zero_sp = pbs_sp PBEAL_SV_MEMJ_ZERO
  and out_sp = pbs_sp PBEAL_SV_MEMJ_OUT
  and memb_sp = pbs_sp PBEAL_SV_MEMBERS in
  fun xc i c ->
    let a = xc.xmemb.(i) in
    if a.(c) != pbs_dummy then a.(c) else
    let n = xc.xn and e = xc.xe and mm = xc.xmm.(i) in
    let k = (n + mm - 1) / mm in
    let xs = ref [] in
    for j = k - 1 downto 0 do
      let x = c + j * mm in
      if 0 < x && x < n then xs := x :: (!xs)
    done;
    let mem = Array.of_list (!xs) in
    let nm = Array.length mem in
    let conjtm =
      if nm > 0 then pbs_mk_conj (Array.map (fun x -> xc.xqx.(x)) mem)
      else `T` in
    let ths = if nm > 0 then pbs_conjuncts (ASSUME conjtm) nm else [||] in
    let qpred = list_mk_comb(pbs_memj_c,
      [pbs_num n; pbs_num e; pbs_num mm; pbs_num c; pbs_qv]) in
    let idx = ref 0 in
    let f j =
      let t = j * mm in
      let x = c + t in
      if x = 0 then
        MP (MP (pbs_inst zero_sp
              [pbs_num n; pbs_num e; pbs_num mm; pbs_num c; pbs_qv; pbs_num j;
               pbs_num t])
            (pbs_mult j mm)) (pbs_add c t)
      else if x >= n then
        MP (MP (MP (pbs_inst out_sp
              [pbs_num n; pbs_num e; pbs_num mm; pbs_num c; pbs_qv; pbs_num j;
               pbs_num t; pbs_num x])
            (pbs_mult j mm)) (pbs_add c t)) (pbs_le n x)
      else
        let th = MP (MP (MP (pbs_inst in_sp
              [pbs_num n; pbs_num e; pbs_num mm; pbs_num c; pbs_qv; pbs_num j;
               pbs_num t; pbs_num x])
            (pbs_mult j mm)) (pbs_add c t)) ths.(!idx) in
        (idx := !idx + 1; th) in
    let up = pbs_upto qpred k f in
    let th0 = pbs_inst memb_sp
      [pbs_num n; pbs_num e; pbs_num mm; pbs_num c; pbs_qv; pbs_num k] in
    let th1 = MP th0 (pbs_nonzero mm) in
    let th2 = MP th1 (EQT_ELIM(NUM_REDUCE_CONV(lhand(concl th1)))) in
    let th = MP th2 up in
    let th' =
      if nm > 0 then
        pbs_reshare (mk_imp(conjtm,xc.xnode.(i).(c))) (DISCH conjtm th)
      else pbs_reshare xc.xnode.(i).(c) th in
    (a.(c) <- th'; xc.xmembers.(i).(c) <- mem; th');;

(* ------------------------------------------------------------------------- *)
(* One row. First the search, in ordinary OCaml: it finds a kill for every   *)
(* dead class and every member of a surviving class, numbers the kills used  *)
(* (the facts of the row) and writes the shape of the tree on a tape. Then   *)
(* the proof: the facts are assumed as one conjunction about the variable Q, *)
(* the tree is replayed with MP and CONJ, and Q is instantiated at the end.  *)
(* ------------------------------------------------------------------------- *)

let pbs_tape = ref (Array.make 65536 0);;
let pbs_tp = ref 0;;

let pbs_emit v =
  (if !pbs_tp >= Array.length (!pbs_tape) then
     (let a = Array.make (2 * Array.length (!pbs_tape)) 0 in
      Array.blit (!pbs_tape) 0 a 0 (!pbs_tp); pbs_tape := a));
  (!pbs_tape).(!pbs_tp) <- v; pbs_tp := !pbs_tp + 1;;

(* the facts of the row: modulus index (-1 for the special pair) and residue *)

let pbs_fmi = Array.make 16384 0 and pbs_fs = Array.make 16384 0;;
let pbs_nf = ref 0;;

let pbs_fact_index mi s =
  let a = pbs_fix.(mi) in
  let i = a.(s) in
  if i >= 0 then i else
  let i = !pbs_nf in
  (a.(s) <- i; pbs_fmi.(i) <- mi; pbs_fs.(i) <- s; pbs_nf := i + 1; i);;

let pbs_special_fact x =
  let i = !pbs_nf in
  (pbs_fmi.(i) <- (-1); pbs_fs.(i) <- x; pbs_nf := i + 1; i);;

(* after this many moduli a pair with a common factor is dismissed by it *)

let pbs_gcd_after = 8;;

(* counts of the nodes of the trees: tested pairs, dead classes, split       *)
(* classes, classes of the last level, facts, rows                           *)

let pbs_count_leaf = ref 0 and pbs_count_dead = ref 0
and pbs_count_split = ref 0 and pbs_count_memb = ref 0
and pbs_count_fact = ref 0 and pbs_count_row = ref 0;;

(* Codes on the tape, in the order of the traversal. In a split class, for   *)
(* each child: the number of the fact that kills it, or -1 (the child is     *)
(* treated next), or -2 (the child has no member). In a class of the last    *)
(* level, for each member: the number of the fact that kills it.             *)

let pbs_pass1 tc xc yc (lmi : int array) y =
  pbs_tp := 0; pbs_nf := 0;
  let nl = Array.length lmi in
  let lev = xc.xlev and n = xc.xn in
  let cdead = Array.init (lev + 1) (fun i ->
    if i = 0 then [||] else
    let mi = xc.xcmi.(i) in pbs_dead_arr tc mi (pbs_yres yc mi y)) in
  let ldead = Array.make nl [||] and lxres = Array.make nl [||] in
  let gcdkill x =
    let l = pbs_spf (pbs_gcd x y) in
    pbs_emit (pbs_fact_index (pbs_modix l) 0) in
  let fallback x =
    if pbs_gcd x y > 1 then gcdkill x
    else if x = 1 && y = 1 && not tc.tsum then pbs_emit (pbs_special_fact x)
    else failwith ("pbs_pass1: primitive survivor x = " ^ string_of_int x ^
                   " y = " ^ string_of_int y) in
  let rec go x li =
    if li >= nl || (x = 1 && y = 1 && not tc.tsum) then fallback x else
    ((if Array.length ldead.(li) = 0 then
       (let mi = lmi.(li) in
        ldead.(li) <- pbs_dead_arr tc mi (pbs_yres yc mi y);
        lxres.(li) <- pbs_xres xc mi));
     let s = lxres.(li).(x) in
     if ldead.(li).(s) then pbs_emit (pbs_fact_index lmi.(li) s)
     else if li = pbs_gcd_after && pbs_gcd x y > 1 then gcdkill x
     else go x (li + 1)) in
  let rec node i c =
    if i = lev then
      (let mm = xc.xmm.(i) in
       let x = ref (if c = 0 then mm else c) in
       while !x < n do go (!x) 0; x := !x + mm done)
    else
      (let q = xc.xcq.(i + 1) and mm = xc.xmm.(i) and mm' = xc.xmm.(i + 1) in
       let d = cdead.(i + 1) and cs = xc.xcs.(i + 1)
       and mi = xc.xcmi.(i + 1) in
       for j = 0 to q - 1 do
         let c' = c + j * mm in
         let s = cs.(c') in
         if d.(s) then pbs_emit (pbs_fact_index mi s)
         else if i + 1 < lev && (c' >= n || (c' = 0 && mm' >= n))
         then pbs_emit (-2)
         else (pbs_emit (-1); node (i + 1) c')
       done) in
  node 0 0;;

let pbs_pass2 xc (facts : thm array) =
  let pos = ref 0 in
  let tape = !pbs_tape in
  let lev = xc.xlev in
  let rec node i c =
    if i = lev then
      (let lem = pbs_memb xc i c in
       let mem = xc.xmembers.(i).(c) in
       let k = Array.length mem in
       pbs_count_memb := !pbs_count_memb + 1;
       if k = 0 then lem else
       (let ths = Array.make k pbs_dummy in
        for a = 0 to k - 1 do
          let f = tape.(!pos) in
          pos := !pos + 1;
          let mi = pbs_fmi.(f) in
          ths.(a) <- (if mi < 0 then facts.(f)
                      else MP (pbs_leaf xc mi mem.(a)) facts.(f))
        done;
        pbs_count_leaf := !pbs_count_leaf + k;
        let acc = ref ths.(k - 1) in
        for a = k - 2 downto 0 do acc := CONJ ths.(a) (!acc) done;
        MP lem (!acc)))
    else
      (let lem = pbs_split xc i c in
       let q = xc.xcq.(i + 1) and mm = xc.xmm.(i) in
       let ths = Array.make q pbs_dummy in
       pbs_count_split := !pbs_count_split + 1;
       for j = 0 to q - 1 do
         let c' = c + j * mm in
         let code = tape.(!pos) in
         pos := !pos + 1;
         ths.(j) <-
           (if code >= 0 then
              (pbs_count_dead := !pbs_count_dead + 1;
               MP (pbs_deadl xc (i + 1) c') facts.(code))
            else if code = -2 then pbs_memb xc (i + 1) c'
            else node (i + 1) c')
       done;
       let acc = ref ths.(q - 1) in
       for j = q - 2 downto 0 do acc := CONJ ths.(j) (!acc) done;
       MP lem (!acc)) in
  let th = node 0 0 in
  MP xc.xroot th;;

(* |- pbeal_sv_all nx ex (R (y EXP ey)) *)

let pbs_prove_row =
  let one_sp = pbs_sp PBEAL_SV_DIF_ONE in
  fun tc xc yc lmi y ->
    pbs_pass1 tc xc yc lmi y;
    let nf = !pbs_nf in
    pbs_count_fact := !pbs_count_fact + nf;
    pbs_count_row := !pbs_count_row + 1;
    let ftm = Array.init nf (fun i ->
      let mi = pbs_fmi.(i) in
      if mi < 0 then xc.xqx.(pbs_fs.(i)) else pbs_facttm.(mi).(pbs_fs.(i))) in
    let htm = pbs_mk_conj ftm in
    let facts = pbs_conjuncts (ASSUME htm) nf in
    let th = pbs_pass2 xc facts in
    let th1 = DISCH htm th in
    let ypw = yc.ypow.(y) in
    let th2 = INST [mk_comb(tc.trel,ypw),pbs_qv] th1 in
    let rf = Array.init nf (fun i ->
      let mi = pbs_fmi.(i) in
      if mi < 0 then
        pbs_inst one_sp [pbs_num tc.tez; pbs_num xc.xe; pbs_num yc.ye]
      else
        let s = pbs_fs.(i) in
        let r = pbs_yres yc mi y in
        MP (INST [ypw,pbs_vv] (pbs_vk tc mi r s)) (pbs_ypowres yc mi y)) in
    let acc = ref rf.(nf - 1) in
    for i = nf - 2 downto 0 do acc := CONJ rf.(i) (!acc) done;
    let res = MP th2 (!acc) in
    for i = 0 to nf - 1 do
      let mi = pbs_fmi.(i) in
      if mi >= 0 then pbs_fix.(mi).(pbs_fs.(i)) <- (-1)
    done;
    res;;

(* ------------------------------------------------------------------------- *)
(* One statement: |- pbeal_sv_upto (pbeal_sv_row nx ex ey R) ny, where R is  *)
(* pbeal_sv_sum ez (sum = true) or pbeal_sv_dif ez, with the given levels    *)
(* of the tree of classes of x.                                              *)
(* ------------------------------------------------------------------------- *)

let pbs_prove_stmt =
  let zero_sp = pbs_sp PBEAL_SV_ROW_ZERO
  and intro_sp = pbs_sp PBEAL_SV_ROW_INTRO in
  fun sum ex ey ez levels ->
    let tc = pbs_make_tctx sum ez in
    let xc = pbs_make_xctx ex levels in
    let yc = pbs_make_yctx ey in
    let clsmods = map (fun (q,a,m) -> m) levels in
    let lmi = Array.of_list (map pbs_modix
      (filter (fun m -> not (mem m clsmods)) (Array.to_list tc.tmods))) in
    let args = [pbs_num xc.xn; pbs_num ex; pbs_num ey; tc.trel] in
    let rowpred = list_mk_comb(pbs_row_c,args) in
    let f y =
      if y = 0 then pbs_inst zero_sp args
      else MP (pbs_inst intro_sp (args @ [pbs_num y]))
              (pbs_prove_row tc xc yc lmi y) in
    let th = pbs_upto rowpred yc.yn f in
    if hyp th = [] then th else failwith "pbs_prove_stmt: hypotheses";;

(* ------------------------------------------------------------------------- *)
(* The statements needed, from the triples of exponents (i,j,k) of the       *)
(* equation a^i + b^j = c^k: exponents 3, 4 and the primes from 5 to 53, at  *)
(* most one 3 and at most one 4. The term with the least exponent is the     *)
(* third term z^ez; the two others are x^ex and y^ey with ex <= ey.          *)
(* ------------------------------------------------------------------------- *)

let pbs_exps = [3; 4; 5; 7; 11; 13; 17; 19; 23; 29; 31; 37; 41; 43; 47; 53];;

let pbs_valid (i,j,k) =
  not (i = 3 && j = 3) && not (i = 3 && k = 3) && not (j = 3 && k = 3) &&
  not (i = 4 && j = 4) && not (i = 4 && k = 4) && not (j = 4 && k = 4);;

(* the statement (sum,ex,ey,ez) that settles a^i + b^j = c^k, and the number *)
(* of the conclusion of PBEAL_SV_RED_SUM or PBEAL_SV_RED_DIF (in             *)
(* Beal/pbeal_search.ml) that is this equation                               *)

let pbs_stmt_of (i,j,k) =
  if k <= i && k <= j then
    if i <= j then ((true,i,j,k),0) else ((true,j,i,k),1)
  else if i <= j then
    if j <= k then ((false,j,k,i),0) else ((false,k,j,i),1)
  else
    if i <= k then ((false,i,k,j),2) else ((false,k,i,j),3);;

let pbs_all_stmts =
  let l = ref [] in
  List.iter (fun i -> List.iter (fun j -> List.iter (fun k ->
    if pbs_valid (i,j,k) then
      (let st = fst(pbs_stmt_of (i,j,k)) in
       if not (List.mem st (!l)) then l := st :: (!l)))
    pbs_exps) pbs_exps) pbs_exps;
  List.rev (!l);;

(* The families: 1: a fourth power, a p-th power and a cube; 2: two powers   *)
(* with prime exponents >= 5 and a cube; 3: two such powers and a fourth     *)
(* power; 4: three powers with prime exponents >= 5.                         *)

let pbs_family (sum,ex,ey,ez) =
  if ez = 3 then (if ex = 4 then 1 else 2)
  else if ez = 4 then 3 else 4;;

(* the levels of the tree of classes of x (chosen by counting the nodes of   *)
(* the trees in a simulation without proofs)                                 *)

let pbs_config (sum,ex,ey,ez) =
  if ez = 3 then
    (if ex = 4 then [(2,2,16); (7,7,7); (9,9,9); (13,13,13)]
     else if ex = 5 then [(7,7,7); (9,9,9); (13,13,13)]
     else if ex = 7 then [(7,7,7); (9,9,9)]
     else [])
  else if ez = 4 then
    (if ex = 5 then
       (if sum then [(16,16,16); (5,5,25); (13,13,13)]
        else [(16,16,16); (17,17,17)])
     else if ex = 7 then [(16,16,16); (5,5,5)]
     else [])
  else if ez = 5 then
    (if ex = 5 then [(5,5,25); (71,71,71)]
     else if ex = 7 then [(11,11,11)]
     else [])
  else if ez = 7 then
    (if ex = 7 then [(71,71,71)] else [])
  else [];;

(* the statements proved so far *)

let pbs_table : (bool * int * int * int,thm) Hashtbl.t = Hashtbl.create 2000;;

(* Prove the statements of a family, store them in pbs_table and return      *)
(* their conjunction.                                                        *)

let pbs_run_family fam =
  let t0 = Sys.time() in
  let sts = filter (fun st -> pbs_family st = fam) pbs_all_stmts in
  let l0 = !pbs_count_leaf and d0 = !pbs_count_dead
  and s0 = !pbs_count_split and m0 = !pbs_count_memb
  and f0 = !pbs_count_fact and r0 = !pbs_count_row in
  let ths = map (fun ((sum,ex,ey,ez) as st) ->
    let th = pbs_prove_stmt sum ex ey ez (pbs_config st) in
    Hashtbl.replace pbs_table st th; th) sts in
  let t1 = Sys.time() in
  Printf.printf "pbs_run_family %d: %d statements, %d rows, %d pairs tested, "
    fam (length sts) (!pbs_count_row - r0) (!pbs_count_leaf - l0);
  Printf.printf "%d dead classes, %d split classes, %d last classes, "
    (!pbs_count_dead - d0) (!pbs_count_split - s0) (!pbs_count_memb - m0);
  Printf.printf "%d facts, %.1f s\n%!" (!pbs_count_fact - f0) (t1 -. t0);
  end_itlist CONJ ths;;
