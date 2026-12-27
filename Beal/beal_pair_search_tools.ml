(* ========================================================================= *)
(* Beal's conjecture: the finite searches of the Pair cases as a sieve by    *)
(* residue classes. The OCaml functions that find the certificates and       *)
(* build the proofs.                                                         *)
(*                                                                           *)
(* The lemmas are in Beal/beal_pair_search_lemmas.ml (see its header for     *)
(* the statements and the constants). This file proves no theorem of its     *)
(* own. OCaml values are beal_pst_....                                       *)
(*                                                                           *)
(* The proof of one row (a value v = z^k, a relation R = beal_ps_ydif i j or *)
(* beal_ps_ysum i j, the candidates 0 < y < n):                              *)
(* - The candidates are a tree of classes y0 + K * s, s < S, from the root   *)
(*   1 + 1 * s, s < n - 1. A class is split either into the classes modulo   *)
(*   K * q (a level of the job), or into its members. In both cases the      *)
(*   children that the kill modulus of the level excludes cost nothing: the  *)
(*   lemma of the split, made once for the residue of the base of the class  *)
(*   and the residue of the row modulo that modulus, has only the surviving  *)
(*   children as hypotheses. A surviving member is excluded by one further   *)
(*   kill modulus (a leaf).                                                  *)
(* - All lemmas are theorems about a variable y0, the base of the class at   *)
(*   hand, under hypotheses on its residues, and about a predicate variable  *)
(*   Q. The proof of a class is assembled in these variables by cuts (two    *)
(*   primitive inferences each); it is moved into the frame of the parent    *)
(*   class by one instantiation of y0 with y0 + K * b, after which the       *)
(*   residue hypotheses are replaced by those of the parent. Only at the     *)
(*   root y0 becomes 1. So no numeral of the size of the candidates is ever  *)
(*   computed with, and nothing is stored per candidate.                     *)
(* - The facts of the row all come from the one hypothesis                   *)
(*   beal_ps_hyp (D,Q,v), discharged at the end by BEAL_PS_HYP_DIF or        *)
(*   BEAL_PS_HYP_SUM after instantiating Q with R v.                         *)
(* - The kernel keeps the hypotheses of a theorem sorted. The terms are      *)
(*   shaped so that the next hypothesis to cut is found at once: the         *)
(*   hypothesis of the row first, then the kills of a modulus (beal_ps_kw),  *)
(*   then the residues (beal_ps_rw, with a tag named after the modulus),     *)
(*   then the children; numerals are kept under an abstraction of y0 so      *)
(*   that the instantiation of a frame does not traverse them (beal_ps_rw,   *)
(*   beal_ps_cw, beal_ps_hw).                                                *)
(* - A level whose kill modulus has few residues has a lemma for every pair  *)
(*   (residue of the base of the class, residue of the row); for the other   *)
(*   levels (the refinements modulo p^2 of a level p) the dead children are  *)
(*   cut one by one.                                                         *)
(*                                                                           *)
(* Main functions: beal_pst_make_job, beal_pst_stmt (one statement),         *)
(* beal_pst_rect_job (the rectangles beal_pair_rect i j k Y Z of a pair i,   *)
(* j), beal_pst_sim (the same search without proofs, to count),              *)
(* beal_pst_auto (the levels of a job from a sample of its rows),            *)
(* beal_pst_range and beal_pst_large_piece (a search cut into pieces),       *)
(* beal_pst_all_four, _seven, _five (the case analysis over the exponents).  *)
(* Priority: num.                                                            *)
(* ========================================================================= *)
(* Pruned for this repository: 168 of the 169 phrases of this file are kept. *)

needs "Beal/pbeal_prelude.ml";;
needs "Beal/pbeal_search_lemmas.ml";;
needs "Beal/beal_pair_search_lemmas.ml";;

prioritize_real();;
prioritize_num();;

(* ------------------------------------------------------------------------- *)
(* Integer helpers (ordinary OCaml).                                         *)
(* ------------------------------------------------------------------------- *)

let rec beal_pst_powmod b e m =
  if e = 0 then 1 mod m else
  let h = beal_pst_powmod b (e / 2) m in
  let h2 = (h * h) mod m in
  if e mod 2 = 1 then (h2 * (b mod m)) mod m else h2;;

let rec beal_pst_gcd a b = if b = 0 then a else beal_pst_gcd b (a mod b);;

let beal_pst_spf n =
  let rec go d =
    if d * d > n then n else if n mod d = 0 then d else go (d + 1) in
  go 2;;

let beal_pst_is_prime n = n >= 2 && beal_pst_spf n = n;;

(* the least n with n^e >= 2^bits *)

let beal_pst_bound e bits =
  let lim = power_num (num 2) (num bits) in
  let f = int_of_float (2.0 ** (float_of_int bits /. float_of_int e)) in
  let rec down n =
    if n > 1 && power_num (num (n - 1)) (num e) >=/ lim then down (n - 1)
    else n in
  let rec up n = if power_num (num n) (num e) </ lim then up (n + 1) else n in
  down (up (max f 1));;

let beal_pst_grow (a : 'a array) n (d : 'a) =
  if Array.length a > n then a else
  let b = Array.make (max (n + 1) (2 * Array.length a + 4)) d in
  (Array.blit a 0 b 0 (Array.length a); b);;

(* ------------------------------------------------------------------------- *)
(* Terms: numerals are shared objects, so that comparisons of equal terms    *)
(* are comparisons of pointers.                                              *)
(* ------------------------------------------------------------------------- *)

let beal_pst_poolsize = 65536;;
let beal_pst_bit0_c = `BIT0` and beal_pst_bit1_c = `BIT1`
and beal_pst_zero_c = `_0` and beal_pst_numeral_c = `NUMERAL`;;
let beal_pst_bits = Array.make beal_pst_poolsize beal_pst_zero_c;;
let beal_pst_nums =
  Array.make beal_pst_poolsize (mk_comb(beal_pst_numeral_c,beal_pst_zero_c));;

for x = 1 to beal_pst_poolsize - 1 do
  beal_pst_bits.(x) <-
    mk_comb((if x land 1 = 1 then beal_pst_bit1_c else beal_pst_bit0_c),
            beal_pst_bits.(x lsr 1));
  beal_pst_nums.(x) <- mk_comb(beal_pst_numeral_c,beal_pst_bits.(x))
done;;

let beal_pst_bignum : (int,term) Hashtbl.t = Hashtbl.create 1000;;

let rec beal_pst_bitsof x =
  if x < beal_pst_poolsize then beal_pst_bits.(x) else
  mk_comb((if x land 1 = 1 then beal_pst_bit1_c else beal_pst_bit0_c),
          beal_pst_bitsof (x lsr 1));;

let beal_pst_num x =
  if x < beal_pst_poolsize then beal_pst_nums.(x) else
  try Hashtbl.find beal_pst_bignum x with Not_found ->
    (let t = mk_comb(beal_pst_numeral_c,beal_pst_bitsof x) in
     Hashtbl.add beal_pst_bignum x t; t);;

let beal_pst_exp_tm = `(EXP):num->num->num`
and beal_pst_mod_tm = `(MOD):num->num->num`
and beal_pst_add_tm = `(+):num->num->num`
and beal_pst_mul_tm = `( * ):num->num->num`
and beal_pst_lt_tm = `(<):num->num->bool`
and beal_pst_le_tm = `(<=):num->num->bool`
and beal_pst_suc_tm = `SUC`;;

let beal_pst_mk2 op a b = mk_comb(mk_comb(op,a),b);;

let beal_pst_qv = `Q:num->bool` and beal_pst_y0 = `y0:num`
and beal_pst_vv = `v:num`;;

let beal_pst_cls_c = `beal_ps_cls` and beal_pst_child_c = `beal_ps_child`
and beal_pst_mem_c = `beal_ps_mem` and beal_pst_ykill_c = `beal_ps_ykill`
and beal_pst_ks_c = `beal_ps_ks` and beal_pst_rr_c = `beal_ps_rr`
and beal_pst_hyp_c = `beal_ps_hyp` and beal_pst_ddif_c = `beal_ps_ddif`
and beal_pst_dsum_c = `beal_ps_dsum` and beal_pst_ydif_c = `beal_ps_ydif`
and beal_pst_ysum_c = `beal_ps_ysum`
and beal_pst_row_c = `beal_ps_row` and beal_pst_all_c = `beal_ps_all`
and beal_pst_resb_c = `pbeal_sv_resb`;;

let beal_pst_pair_c = `(,):num->num->num#num`;;
let beal_pst_rw_c = `beal_ps_rw` and beal_pst_cw_c = `beal_ps_cw`
and beal_pst_hw_c = `beal_ps_hw` and beal_pst_kw_c = `beal_ps_kw`;;

(* the pair constants of beal_ps_rw (t,x,f) *)

let beal_pst_pair1_c,beal_pst_pair2_c =
  let tm = mk_pair(`t:bool`,mk_pair(`x:num`,`f:num->num#num`)) in
  rator(rator tm),rator(rator(rand tm));;

(* \y0. (a,b): the substitution of the kernel for y0 does not enter it *)

let beal_pst_mkabs atm btm =
  mk_abs(beal_pst_y0,mk_comb(mk_comb(beal_pst_pair_c,atm),btm));;

(* beal_ps_rw (tag,x,(\y0. (a,g))): the residue of x modulo a is g *)

let beal_pst_mkrw tag xtm abstm =
  mk_comb(beal_pst_rw_c,
    mk_comb(mk_comb(beal_pst_pair1_c,tag),
            mk_comb(mk_comb(beal_pst_pair2_c,xtm),abstm)));;

(* beal_ps_cw Q x (\y0. (K,S)) *)

let beal_pst_mkcw xtm abstm =
  mk_comb(mk_comb(mk_comb(beal_pst_cw_c,beal_pst_qv),xtm),abstm);;

let beal_pst_dummy = TRUTH;;
let beal_pst_dummy_tm = `T`;;

(* the same theorem with the given (alpha-equivalent) term as conclusion *)

let beal_pst_reshare tm th = EQ_MP (REFL tm) th;;

(* cut: from G1 |- p and G2, p |- q the theorem G1, G2 |- q *)

let beal_pst_cut ath bth = EQ_MP (DEDUCT_ANTISYM_RULE ath bth) ath;;

(* a lemma with its quantifiers stripped, and its variables *)

let beal_pst_sp th =
  let vs,_ = strip_forall(concl th) in (vs,SPECL vs th);;

let beal_pst_inst (vs,th) tms =
  let rec zp ts vs = match ts with
      [] -> []
    | t::ts' -> (t,hd vs) :: zp ts' (tl vs) in
  INST (zp tms vs) th;;

(* ------------------------------------------------------------------------- *)
(* Counts and times (of the making of lemmas: splits, leaves, dead           *)
(* residues).                                                                *)
(* ------------------------------------------------------------------------- *)

let beal_pst_count_lem = ref 0;;
let beal_pst_time_lem = ref 0.0 and beal_pst_time_leaf = ref 0.0
and beal_pst_time_dead = ref 0.0;;

(* ------------------------------------------------------------------------- *)
(* Small arithmetic facts on numerals.                                       *)
(* ------------------------------------------------------------------------- *)

let beal_pst_lt a b =
  EQT_ELIM(NUM_LT_CONV(beal_pst_mk2 beal_pst_lt_tm
     (beal_pst_num a) (beal_pst_num b)));;

let beal_pst_neq a b =
  EQF_ELIM(NUM_EQ_CONV(mk_eq(beal_pst_num a,beal_pst_num b)));;

let beal_pst_red tm = EQT_ELIM(NUM_REDUCE_CONV tm);;

let beal_pst_mult =
  let memo : (int * int,thm) Hashtbl.t = Hashtbl.create 5000 in
  fun a b -> try Hashtbl.find memo (a,b) with Not_found ->
    (let th = NUM_MULT_CONV(beal_pst_mk2 beal_pst_mul_tm
                 (beal_pst_num a) (beal_pst_num b)) in
     Hashtbl.add memo (a,b) th; th);;

let beal_pst_suc =
  let memo = ref (Array.make 1024 beal_pst_dummy) in
  fun k ->
    (memo := beal_pst_grow (!memo) k beal_pst_dummy);
    let th = (!memo).(k) in
    if th != beal_pst_dummy then th else
    (let th = NUM_SUC_CONV(mk_comb(beal_pst_suc_tm,beal_pst_num k)) in
     (!memo).(k) <- th; th);;

(* |- a < b, kept *)

let beal_pst_ltc =
  let memo : (int,thm) Hashtbl.t = Hashtbl.create 20000 in
  fun a b ->
    let key = (a lsl 30) lor b in
    try Hashtbl.find memo key with Not_found ->
      (let th = beal_pst_lt a b in Hashtbl.add memo key th; th);;

let beal_pst_addc a b =
  NUM_ADD_CONV(beal_pst_mk2 beal_pst_add_tm (beal_pst_num a) (beal_pst_num b));;

let beal_pst_mulc a b =
  NUM_MULT_CONV(beal_pst_mk2 beal_pst_mul_tm (beal_pst_num a) (beal_pst_num b));;

(* |- (x + y) MOD m = z for x, y < m, kept *)

let beal_pst_madd =
  let memo : (int,thm) Hashtbl.t = Hashtbl.create 50000 in
  let lt_sp = beal_pst_sp PBEAL_SV_MODADD_LT
  and ge_sp = beal_pst_sp PBEAL_SV_MODADD_GE in
  fun m x y ->
    let key = (((m lsl 20) lor x) lsl 20) lor y in
    try Hashtbl.find memo key with Not_found ->
    let sm = x + y in
    let th =
      if sm < m then
        MP (MP (beal_pst_inst lt_sp
                 [beal_pst_num x; beal_pst_num y; beal_pst_num sm;
                  beal_pst_num m])
               (beal_pst_addc x y)) (beal_pst_ltc sm m)
      else
        let c = sm - m in
        MP (MP (MP (beal_pst_inst ge_sp
                 [beal_pst_num x; beal_pst_num y; beal_pst_num c;
                  beal_pst_num m; beal_pst_num sm])
               (beal_pst_addc x y)) (beal_pst_addc m c)) (beal_pst_ltc c m) in
    (Hashtbl.add memo key th; th);;

(* |- n MOD m = r by the certificate q * m + r = n *)

let beal_pst_modcert =
  let sp = beal_pst_sp BEAL_PS_MOD_CERT in
  fun n m ->
    let q = n / m and r = n mod m in
    MP (MP (MP (beal_pst_inst sp
             [beal_pst_num n; beal_pst_num q; beal_pst_num m;
              beal_pst_num (q * m); beal_pst_num r])
           (beal_pst_mulc q m)) (beal_pst_addc (q * m) r)) (beal_pst_ltc r m);;

(* |- (u * v) MOD m = t *)

let beal_pst_modmul =
  let sp = beal_pst_sp BEAL_PS_MODMUL in
  fun m u v ->
    let p = u * v in
    let q = p / m and t = p mod m in
    MP (MP (MP (MP (beal_pst_inst sp
             [beal_pst_num u; beal_pst_num v; beal_pst_num p; beal_pst_num q;
              beal_pst_num m; beal_pst_num (q * m); beal_pst_num t])
           (beal_pst_mulc u v)) (beal_pst_mulc q m)) (beal_pst_addc (q * m) t))
       (beal_pst_ltc t m);;

(* |- S <= b + q * S', kept *)

let beal_pst_lecert =
  let memo : (int * int * int,thm) Hashtbl.t = Hashtbl.create 5000 in
  let sp = beal_pst_sp BEAL_PS_LE_CERT in
  fun s b q s' ->
    try Hashtbl.find memo (s,b,q) with Not_found ->
    let pr = q * s' in
    let c = b + pr in
    let th = MP (MP (MP (beal_pst_inst sp
               [beal_pst_num s; beal_pst_num b; beal_pst_num q;
                beal_pst_num s'; beal_pst_num pr; beal_pst_num c])
             (beal_pst_mulc q s')) (beal_pst_addc b pr))
             (EQT_ELIM(NUM_LE_CONV(beal_pst_mk2 beal_pst_le_tm
                (beal_pst_num s) (beal_pst_num c)))) in
    (Hashtbl.add memo (s,b,q) th; th);;

(* |- pbeal_sv_upto P n from the theorems |- P k for k < n *)

let beal_pst_upto =
  let z_sp = beal_pst_sp PBEAL_SV_UPTO_0
  and s_sp = beal_pst_sp PBEAL_SV_UPTO_SUC in
  fun qpred n (f : int -> thm) ->
    let th = ref (beal_pst_inst z_sp [qpred]) in
    for k = 0 to n - 1 do
      th := MP (MP (MP (beal_pst_inst s_sp
                  [qpred; beal_pst_num k; beal_pst_num (k + 1)])
                (beal_pst_suc k)) (!th)) (f k)
    done;
    !th;;

(* |- w EXP e MOD m = t for w < m and e > 0 *)

let beal_pst_evalpow =
  let memo : (int * int * int,thm) Hashtbl.t = Hashtbl.create 20000 in
  let even_sp = beal_pst_sp PBEAL_SV_EVALPOW_EVEN
  and odd_sp = beal_pst_sp PBEAL_SV_EVALPOW_ODD
  and one_sp = beal_pst_sp BEAL_PS_EXP1 in
  let sucmemo : (int,thm) Hashtbl.t = Hashtbl.create 100 in
  let sucff f =
    try Hashtbl.find sucmemo f with Not_found ->
      (let th = NUM_REDUCE_CONV(mk_comb(beal_pst_suc_tm,
                  beal_pst_mk2 beal_pst_add_tm
                    (beal_pst_num f) (beal_pst_num f))) in
       Hashtbl.add sucmemo f th; th) in
  let rec evalpow m e w =
    try Hashtbl.find memo (m,e,w) with Not_found ->
    let t = beal_pst_powmod w e m in
    let th =
      if e = 1 then
        MP (beal_pst_inst one_sp [beal_pst_num w; beal_pst_num m])
           (beal_pst_ltc w m)
      else
        let f = e / 2 in
        let thf = evalpow m f w in
        let u = beal_pst_powmod w f m in
        let v = (u * u) mod m in
        if e mod 2 = 0 then
          MP (MP (MP (beal_pst_inst even_sp
                 [beal_pst_num w; beal_pst_num f; beal_pst_num e;
                  beal_pst_num m; beal_pst_num u; beal_pst_num t])
               (beal_pst_addc f f)) thf) (beal_pst_modmul m u u)
        else
          MP (MP (MP (MP (beal_pst_inst odd_sp
                 [beal_pst_num w; beal_pst_num f; beal_pst_num e;
                  beal_pst_num m; beal_pst_num u; beal_pst_num v;
                  beal_pst_num t])
               (sucff f)) thf) (beal_pst_modmul m u u))
               (beal_pst_modmul m v w) in
    (Hashtbl.add memo (m,e,w) th; th) in
  evalpow;;

(* ------------------------------------------------------------------------- *)
(* Lists of residues of powers and non-residues: |- beal_ps_nonres m e t.    *)
(* ------------------------------------------------------------------------- *)

type beal_pst_resinfo = {
  rlist : int array;          (* the residues, sorted                        *)
  rsuff : term array;         (* the suffixes of the list as terms           *)
  rthm : thm;                 (* |- beal_ps_resl m e L                       *)
  rnon : thm array};;         (* |- beal_ps_nonres m e t, made on demand     *)

let beal_pst_resset =
  let memo : (int * int,bool array) Hashtbl.t = Hashtbl.create 200 in
  fun m e ->
    try Hashtbl.find memo (m,e) with Not_found ->
    let rset = Array.make m false in
    for w = 0 to m - 1 do rset.(beal_pst_powmod w e m) <- true done;
    (Hashtbl.add memo (m,e) rset; rset);;

let beal_pst_resinfo =
  let memo : (int * int,beal_pst_resinfo) Hashtbl.t = Hashtbl.create 200 in
  let head_sp = beal_pst_sp PBEAL_SV_MEM_HEAD
  and tail_sp = beal_pst_sp PBEAL_SV_MEM_TAIL
  and resb_sp = beal_pst_sp PBEAL_SV_RESB
  and a_sp = beal_pst_sp BEAL_PS_RESL in
  fun m e ->
    try Hashtbl.find memo (m,e) with Not_found ->
    let rset = beal_pst_resset m e in
    let rl = ref [] in
    for t = m - 1 downto 0 do if rset.(t) then rl := t :: (!rl) done;
    let rlist = Array.of_list (!rl) in
    let k = Array.length rlist in
    let rsuff = Array.make (k + 1) `[]:num list` in
    for i = k - 1 downto 0 do
      rsuff.(i) <- mk_cons (beal_pst_num rlist.(i)) rsuff.(i + 1)
    done;
    let ltm = rsuff.(0) in
    let memth = Array.make k beal_pst_dummy in
    for i = k - 1 downto 0 do
      for j = i + 1 to k - 1 do
        memth.(j) <- MP (beal_pst_inst tail_sp
           [beal_pst_num rlist.(j); beal_pst_num rlist.(i); rsuff.(i + 1)])
           memth.(j)
      done;
      memth.(i) <- beal_pst_inst head_sp
           [beal_pst_num rlist.(i); rsuff.(i + 1)]
    done;
    let pos = Array.make m (-1) in
    Array.iteri (fun i t -> pos.(t) <- i) rlist;
    let qpred = list_mk_comb(beal_pst_resb_c,
                  [beal_pst_num m; beal_pst_num e; ltm]) in
    let f w =
      let t = beal_pst_powmod w e m in
      MP (MP (beal_pst_inst resb_sp
               [beal_pst_num m; beal_pst_num e; ltm; beal_pst_num w;
                beal_pst_num t])
             (beal_pst_evalpow m e w)) memth.(pos.(t)) in
    let up = beal_pst_upto qpred m f in
    let rthm =
      MP (MP (beal_pst_inst a_sp [beal_pst_num m; beal_pst_num e; ltm])
             (beal_pst_neq m 0)) up in
    let ri = { rlist = rlist; rsuff = rsuff; rthm = rthm;
               rnon = Array.make m beal_pst_dummy } in
    (Hashtbl.add memo (m,e) ri; ri);;

let beal_pst_nonres =
  let nil_sp = beal_pst_sp PBEAL_SV_NOTMEM_NIL
  and cons_sp = beal_pst_sp PBEAL_SV_NOTMEM_CONS
  and non_sp = beal_pst_sp BEAL_PS_NONRES in
  fun m e t ->
    let ri = beal_pst_resinfo m e in
    if ri.rnon.(t) != beal_pst_dummy then ri.rnon.(t) else
    let k = Array.length ri.rlist in
    let th = ref (beal_pst_inst nil_sp [beal_pst_num t]) in
    for i = k - 1 downto 0 do
      let h = ri.rlist.(i) in
      th := MP (MP (beal_pst_inst cons_sp
                     [beal_pst_num t; beal_pst_num h; ri.rsuff.(i + 1)])
                   (beal_pst_neq t h)) (!th)
    done;
    let res = MP (MP (beal_pst_inst non_sp
                       [beal_pst_num m; beal_pst_num e; ri.rsuff.(0);
                        beal_pst_num t])
                     ri.rthm) (!th) in
    (ri.rnon.(t) <- res; res);;

(* ------------------------------------------------------------------------- *)
(* Residue moduli. For a = 0 the residue is the number itself (n MOD 0 = n); *)
(* it is used for the base 1 only.                                           *)
(* ------------------------------------------------------------------------- *)

type beal_pst_amod = {
  av : int;                            (* the modulus a                      *)
  aidx : int;                          (* its index                          *)
  atm : term;                          (* the numeral                        *)
  atag : term;                         (* the tag: a boolean variable        *)
  aabs : term array;                   (* g -> \y0. (a,g)                    *)
  arr : term array;                    (* g -> beal_ps_rw (tag,y0,\y0.(a,g)) *)
  ayk : term array;                    (* w -> beal_ps_ykill a w Q           *)
  mutable aroot : thm;                 (* |- beal_ps_rw (tag,1,\y0.(a,1))    *)
  mutable aslot : int};;               (* slot in the masks of the job       *)

let beal_pst_amods : (int,beal_pst_amod) Hashtbl.t = Hashtbl.create 500;;
let beal_pst_namod = ref 0;;

(* The tags are ordered by the kernel as their names, that is, as the moduli *)

let beal_pst_amod a =
  try Hashtbl.find beal_pst_amods a with Not_found ->
    let atm = beal_pst_num a in
    let tag = mk_var(Printf.sprintf "r%09d" a,bool_ty) in
    let aabs = Array.init a (fun g -> beal_pst_mkabs atm (beal_pst_num g)) in
    let am =
     { av = a; aidx = !beal_pst_namod; atm = atm; atag = tag; aabs = aabs;
       arr = Array.init a (fun g -> beal_pst_mkrw tag beal_pst_y0 aabs.(g));
       ayk = Array.init a (fun w ->
               mk_comb(mk_comb(mk_comb(beal_pst_ykill_c,atm),beal_pst_num w),
                       beal_pst_qv));
       aroot = beal_pst_dummy; aslot = -1 } in
    (beal_pst_namod := !beal_pst_namod + 1;
     Hashtbl.add beal_pst_amods a am; am);;

(* the terms \y0. (a,g), beal_ps_rw (tag,x,\y0. (a,g)), beal_ps_ykill a w Q  *)
(* (for a = 0 the residues are the numbers themselves: no tables)            *)

let beal_pst_aabs am g =
  if am.av > 0 then am.aabs.(g) else beal_pst_mkabs am.atm (beal_pst_num g);;

let beal_pst_arr am g =
  if am.av > 0 then am.arr.(g)
  else beal_pst_mkrw am.atag beal_pst_y0 (beal_pst_aabs am g);;

let beal_pst_ayk am w =
  if am.av > 0 then am.ayk.(w) else
  mk_comb(mk_comb(mk_comb(beal_pst_ykill_c,am.atm),beal_pst_num w),
          beal_pst_qv);;

(* beal_ps_rw (tag,x,\y0. (a,g)) |- beal_ps_rr (x MOD a,g) *)

let beal_pst_rr_of =
  let sp = beal_pst_sp BEAL_PS_RW in
  fun am xtm g ->
    EQ_MP (beal_pst_inst sp [am.atag; xtm; am.atm; beal_pst_num g])
          (ASSUME (if xtm == beal_pst_y0 then beal_pst_arr am g
                   else beal_pst_mkrw am.atag xtm (beal_pst_aabs am g)));;

(* from G |- beal_ps_rr (x MOD a,w) to G |- beal_ps_rw (tag,x,\y0. (a,w)) *)

let beal_pst_to_rw =
  let sp = beal_pst_sp BEAL_PS_RW in
  fun am xtm w th ->
    beal_pst_reshare (beal_pst_mkrw am.atag xtm (beal_pst_aabs am w))
      (EQ_MP (SYM (beal_pst_inst sp [am.atag; xtm; am.atm; beal_pst_num w]))
             th);;

(* |- (g + kb) MOD a = w *)

let beal_pst_modadd =
  let sp = beal_pst_sp BEAL_PS_MOD0_ADD in
  fun am g kb ->
    if am.av > 0 then beal_pst_madd am.av g kb else
    MP (beal_pst_inst sp [beal_pst_num g; beal_pst_num kb;
                          beal_pst_num (g + kb)])
       (beal_pst_addc g kb);;

(* |- beal_ps_rw (tag,1,\y0. (a,g)) where g is 1 mod a *)

let beal_pst_aroot =
  let sp = beal_pst_sp BEAL_PS_RR in
  fun am ->
    if am.aroot != beal_pst_dummy then am.aroot else
    let one = beal_pst_num 1 in
    let lhs = beal_pst_mk2 beal_pst_mod_tm one am.atm in
    let g = if am.av = 0 then 1 else 1 mod am.av in
    let th = MP (beal_pst_inst sp [lhs; beal_pst_num g])
                (if am.av = 0 then SPEC one MOD_ZERO
                 else beal_pst_modcert 1 am.av) in
    let th' = beal_pst_to_rw am one g th in
    (am.aroot <- th'; th');;

(* ------------------------------------------------------------------------- *)
(* Steps K: the terms and lemmas that depend on K and a residue modulus only *)
(* (they are shared by all jobs).                                            *)
(* ------------------------------------------------------------------------- *)

type beal_pst_cell = {
  cth : thm;                  (* the lemma                                   *)
  mutable crow : int;         (* the row for which crt is valid              *)
  mutable crt : thm};;        (* the lemma with the fact of the row cut      *)

let beal_pst_dummy_cell =
  { cth = beal_pst_dummy; crow = -1; crt = beal_pst_dummy };;

type beal_pst_amtab = {
  mutable tprod : thm array;                  (* s -> |- (K * s) MOD a = kb  *)
  mutable tleaf : beal_pst_cell array array;  (* s, g -> leaf lemma          *)
  mutable tstep : thm array array};;          (* b, g -> step lemma          *)

type beal_pst_ktype = {
  kv : int;                           (* K                                   *)
  ktm : term;                         (* its numeral                         *)
  kmul : term;                        (* the partial application ( * ) K     *)
  mutable kkb : term array;           (* s -> K * s                          *)
  mutable kyb : term array;           (* s -> y0 + K * s                     *)
  mutable kmem : term array;          (* s -> Q (y0 + K * s)                 *)
  mutable kam : beal_pst_amtab array};;   (* by the index of the modulus     *)

let beal_pst_dummy_amtab = { tprod = [||]; tleaf = [||]; tstep = [||] };;

(* shared partial applications, so that two members are compared quickly *)

let beal_pst_addy0 = mk_comb(beal_pst_add_tm,beal_pst_y0);;

let beal_pst_ktypes : (int,beal_pst_ktype) Hashtbl.t = Hashtbl.create 500;;

let beal_pst_ktype kv =
  try Hashtbl.find beal_pst_ktypes kv with Not_found ->
    let ktm = beal_pst_num kv in
    let kt = { kv = kv; ktm = ktm; kmul = mk_comb(beal_pst_mul_tm,ktm);
               kkb = [||]; kyb = [||]; kmem = [||]; kam = [||] } in
    (Hashtbl.add beal_pst_ktypes kv kt; kt);;

let beal_pst_kterms kt s =
  if Array.length kt.kmem > s && kt.kmem.(s) != beal_pst_dummy_tm then () else
  (kt.kkb <- beal_pst_grow kt.kkb s beal_pst_dummy_tm;
   kt.kyb <- beal_pst_grow kt.kyb s beal_pst_dummy_tm;
   kt.kmem <- beal_pst_grow kt.kmem s beal_pst_dummy_tm;
   let kb = mk_comb(kt.kmul,beal_pst_num s) in
   let yb = mk_comb(beal_pst_addy0,kb) in
   kt.kkb.(s) <- kb; kt.kyb.(s) <- yb;
   kt.kmem.(s) <- mk_comb(beal_pst_qv,yb));;

let beal_pst_kkb kt s = beal_pst_kterms kt s; kt.kkb.(s);;
let beal_pst_kyb kt s = beal_pst_kterms kt s; kt.kyb.(s);;
let beal_pst_kmem kt s = beal_pst_kterms kt s; kt.kmem.(s);;

let beal_pst_amtab kt (am : beal_pst_amod) =
  (kt.kam <- beal_pst_grow kt.kam am.aidx beal_pst_dummy_amtab);
  let t = kt.kam.(am.aidx) in
  if t != beal_pst_dummy_amtab then t else
  (let t = { tprod = [||]; tleaf = [||]; tstep = [||] } in
   kt.kam.(am.aidx) <- t; t);;

(* |- (K * s) MOD a = kb, from s - 1 *)

let beal_pst_kprod =
  let z_sp = beal_pst_sp BEAL_PS_KPROD_0
  and s_sp = beal_pst_sp BEAL_PS_KPROD_SUC
  and m0_sp = beal_pst_sp BEAL_PS_MOD0_MUL in
  fun kt am s ->
    let a = am.av in
    if a = 0 then
      MP (beal_pst_inst m0_sp [kt.ktm; beal_pst_num s;
                               beal_pst_num (kt.kv * s)])
         (NUM_MULT_CONV (beal_pst_kkb kt s))
    else
    let tab = beal_pst_amtab kt am in
    (tab.tprod <- beal_pst_grow tab.tprod s beal_pst_dummy);
    let th = tab.tprod.(s) in
    if th != beal_pst_dummy then th else
    let kk = kt.kv mod a in
    let kkth = lazy (beal_pst_modcert kt.kv a) in
    let rec fill x =
      let th = tab.tprod.(x) in
      if th != beal_pst_dummy then th else
      let th =
        if x = 0 then beal_pst_inst z_sp [kt.ktm; am.atm] else
        let prev = fill (x - 1) in
        let r = (kt.kv * (x - 1)) mod a in
        let r' = (r + kk) mod a in
        MP (MP (MP (MP (beal_pst_inst s_sp
              [kt.ktm; am.atm; beal_pst_num (x - 1); beal_pst_num x;
               beal_pst_num r; beal_pst_num kk; beal_pst_num r'])
            (beal_pst_suc (x - 1))) prev) (Lazy.force kkth))
            (beal_pst_madd a r kk) in
      (tab.tprod.(x) <- beal_pst_reshare
         (mk_eq(beal_pst_mk2 beal_pst_mod_tm (beal_pst_kkb kt x) am.atm,
                beal_pst_num ((kt.kv * x) mod a))) th;
       tab.tprod.(x)) in
    (* fill in increasing order, to keep the recursion shallow *)
    let lo = ref s in
    while !lo > 0 && tab.tprod.(!lo - 1) == beal_pst_dummy do
      lo := !lo - 1
    done;
    for x = !lo to s do ignore (fill x) done;
    tab.tprod.(s);;

(* the residue of y0 + K * s modulo a, when that of y0 is g *)

let beal_pst_resof kt am s g =
  if am.av = 0 then g + kt.kv * s else (g + kt.kv * s) mod am.av;;

(* leaf lemma: beal_ps_rr (y0 MOD a,g), beal_ps_ykill a w Q |- Q (y0 + K*s)  *)
(* (for a = 0, where g is the base itself, it is made anew at every call)    *)

let beal_pst_leaf =
  let sp = beal_pst_sp BEAL_PS_LEAF in
  let make kt am s g =
    let kb = if am.av = 0 then kt.kv * s else (kt.kv * s) mod am.av in
    let w = beal_pst_resof kt am s g in
    let th = MP (MP (MP (MP (beal_pst_inst sp
                 [am.atm; beal_pst_num g; beal_pst_num kb; beal_pst_num w;
                  beal_pst_qv; beal_pst_y0; beal_pst_kkb kt s])
               (beal_pst_modadd am g kb)) (beal_pst_kprod kt am s))
               (ASSUME (beal_pst_ayk am w))) (beal_pst_rr_of am beal_pst_y0 g) in
    { cth = beal_pst_reshare (beal_pst_kmem kt s) th;
      crow = -1; crt = beal_pst_dummy } in
  fun kt am s g ->
    if am.av = 0 then make kt am s g else
    let tab = beal_pst_amtab kt am in
    (tab.tleaf <- beal_pst_grow tab.tleaf s [||]);
    let row =
      let r = tab.tleaf.(s) in
      if Array.length r > 0 then r else
      (let r = Array.make am.av beal_pst_dummy_cell in
       tab.tleaf.(s) <- r; r) in
    let c = row.(g) in
    if c != beal_pst_dummy_cell then c else
    let t0 = Sys.time() in
    let c = make kt am s g in
    (beal_pst_time_leaf := !beal_pst_time_leaf +. (Sys.time() -. t0);
     row.(g) <- c; c);;

(* step lemma: beal_ps_rr (y0 MOD a,g) |- beal_ps_rr ((y0 + K * b) MOD a,w)  *)

let beal_pst_step =
  let sp = beal_pst_sp BEAL_PS_RSTEP in
  let make kt am b g =
    let kb = if am.av = 0 then kt.kv * b else (kt.kv * b) mod am.av in
    let w = beal_pst_resof kt am b g in
    beal_pst_to_rw am (beal_pst_kyb kt b) w
     (MP (MP (MP (beal_pst_inst sp
         [am.atm; beal_pst_num g; beal_pst_num kb; beal_pst_num w;
          beal_pst_y0; beal_pst_kkb kt b])
       (beal_pst_modadd am g kb)) (beal_pst_kprod kt am b))
       (beal_pst_rr_of am beal_pst_y0 g)) in
  fun kt am b g ->
    if am.av = 0 then make kt am b g else
    let tab = beal_pst_amtab kt am in
    (tab.tstep <- beal_pst_grow tab.tstep b [||]);
    let row =
      let r = tab.tstep.(b) in
      if Array.length r > 0 then r else
      (let r = Array.make am.av beal_pst_dummy in
       tab.tstep.(b) <- r; r) in
    let th = row.(g) in
    if th != beal_pst_dummy then th else
    (let th = make kt am b g in row.(g) <- th; th);;

(* ------------------------------------------------------------------------- *)
(* Classes (K,S).                                                            *)
(* ------------------------------------------------------------------------- *)

type beal_pst_stype = {
  sk : beal_pst_ktype;
  ss : int;                           (* the number S of members             *)
  sstm : term;
  sabs : term;                        (* \y0. (K,S)                          *)
  scls : term;                        (* beal_ps_cw Q y0 (\y0. (K,S))        *)
  sid : int};;

let beal_pst_stypes : (int * int,beal_pst_stype) Hashtbl.t =
  Hashtbl.create 1000;;
let beal_pst_nstype = ref 0;;

let beal_pst_stype kv s =
  try Hashtbl.find beal_pst_stypes (kv,s) with Not_found ->
    let kt = beal_pst_ktype kv in
    let stm = beal_pst_num s in
    let sabs = beal_pst_mkabs kt.ktm stm in
    let st = { sk = kt; ss = s; sstm = stm; sabs = sabs;
               scls = beal_pst_mkcw beal_pst_y0 sabs;
               sid = !beal_pst_nstype } in
    (beal_pst_nstype := !beal_pst_nstype + 1;
     if st.sid >= 65536 then failwith "beal_pst_stype: too many classes";
     Hashtbl.add beal_pst_stypes (kv,s) st; st);;

(* beal_ps_cw Q x (\y0. (K,S)) |- beal_ps_cls Q x K S *)

let beal_pst_cls_of =
  let sp = beal_pst_sp BEAL_PS_CW in
  fun st xtm ->
    EQ_MP (beal_pst_inst sp [beal_pst_qv; xtm; st.sk.ktm; st.sstm])
          (ASSUME (beal_pst_mkcw xtm st.sabs));;

(* from G |- beal_ps_cls Q y0 K S to G |- beal_ps_cw Q y0 (\y0. (K,S)) *)

let beal_pst_to_cw =
  let sp = beal_pst_sp BEAL_PS_CW in
  fun st th ->
    beal_pst_reshare st.scls
      (EQ_MP (SYM (beal_pst_inst sp
                [beal_pst_qv; beal_pst_y0; st.sk.ktm; st.sstm])) th);;

(* ------------------------------------------------------------------------- *)
(* Kinds (the relation and the exponents i, j) and their kill moduli (a,m):  *)
(* y^j modulo m is a function of y modulo a, and the residue w of a          *)
(* candidate is dead for a row with residue r when D a m r w.                *)
(* ------------------------------------------------------------------------- *)

type beal_pst_kmod = {
  mid : int;                      (* index within the kind                   *)
  ma : beal_pst_amod;
  mm : int;                       (* the modulus m                           *)
  mmtm : term;
  mamp : thm;                     (* |- !x. x EXP j MOD m = ...              *)
  mpw : int array;                (* w -> w^j mod m, for w < a               *)
  mres : bool array;              (* the residues of i-th powers modulo m    *)
  mdead : bool array array;       (* r -> w -> dead                          *)
  mdfact : thm array array;       (* r -> w -> |- D a m r w                  *)
  mks : term array;               (* r -> KS: beal_ps_kw (\y0. (D a m r,a,Q)) *)
  mykl : thm array array;         (* r -> w -> KS |- beal_ps_ykill a w Q     *)
  mhks : thm array;               (* r -> |- v MOD m = r ==> hyp ==> KS      *)
  mutable mzmod : thm array;      (* z -> |- z MOD m = w                     *)
  mutable mrow : int;             (* the row for which the next are valid    *)
  mutable mr : int;               (* the residue of the row                  *)
  mutable mdr : bool array;       (* the dead residues for the row           *)
  mutable mksf : thm;             (* H |- KS (for m = 0: H |- beal_ps_ks ..) *)
  mykf : thm array;               (* w -> H |- beal_ps_ykill a w Q           *)
  mykrow : int array};;           (* w -> the row for which mykf is valid    *)

type beal_pst_lem = {
  lth : thm;                      (* the lemma of a split                    *)
  lorder : int array;             (* the surviving children, in the order of *)
                                  (* the hypotheses                          *)
  lkill : bool;                   (* whether a kill is used                  *)
  mutable lrow : int;
  mutable lrt : thm};;

type beal_pst_kind = {
  ksum : bool;                    (* sum or difference                       *)
  ki : int;                       (* the exponent of the tested power        *)
  kj : int;                       (* the exponent of the candidates          *)
  kdtm : term;                    (* beal_ps_ddif i j or beal_ps_dsum i j    *)
  krtm : term;                    (* beal_ps_ydif i j or beal_ps_ysum i j    *)
  khyp : thm;                     (* |- beal_ps_hw (\y0. (D,R v,v)), v free  *)
  kkm : (int * int,beal_pst_kmod) Hashtbl.t;
  mutable knkm : int;
  klem : (int,beal_pst_lem) Hashtbl.t};;

let beal_pst_make_kind =
  let d_sp = beal_pst_sp BEAL_PS_HYP_DIF
  and s_sp = beal_pst_sp BEAL_PS_HYP_SUM in
  fun sum i j ->
    let itm = beal_pst_num i and jtm = beal_pst_num j in
    { ksum = sum; ki = i; kj = j;
      kdtm = beal_pst_mk2 (if sum then beal_pst_dsum_c else beal_pst_ddif_c)
                          itm jtm;
      krtm = beal_pst_mk2 (if sum then beal_pst_ysum_c else beal_pst_ydif_c)
                          itm jtm;
      khyp =
       (let th = beal_pst_inst (if sum then s_sp else d_sp)
                               [itm; jtm; beal_pst_vv] in
        let tup = rand(concl th) in
        beal_pst_reshare
          (mk_comb(beal_pst_hw_c,mk_abs(beal_pst_y0,tup)))
          (EQ_MP (SYM (ISPEC tup BEAL_PS_HW)) th));
      kkm = Hashtbl.create 100; knkm = 0; klem = Hashtbl.create 10000 };;

(* whether y^j modulo m is a function of y modulo a (the cases supported)    *)

let beal_pst_amp_ok j a m =
  a = m || (j = 4 && a = 2 && m = 16) || (a = j && m = j * j);;

let beal_pst_amp =
  let std_sp = beal_pst_sp PBEAL_SV_AMP_STD in
  fun j a m ->
    if a = m then
      GEN `x:num` (beal_pst_inst std_sp [beal_pst_num m; beal_pst_num j])
    else if j = 4 && a = 2 && m = 16 then PBEAL_SV_AMP_16
    else if a = j && m = j * j then
      GEN_REWRITE_RULE (BINDER_CONV o BINOP_CONV o RAND_CONV)
        [beal_pst_mult j j] (SPEC (beal_pst_num j) BEAL_PS_AMP_SQ)
    else failwith "beal_pst_amp: no amplification theorem";;

(* the kill modulus (a,m) of a kind; (0,0) is the special pair 1, 1          *)

let beal_pst_kmod kd a m =
  try Hashtbl.find kd.kkm (a,m) with Not_found ->
    (if m > 0 && not (beal_pst_amp_ok kd.kj a m)
     then failwith "beal_pst_kmod: bad pair");
    let am = beal_pst_amod a in
    let sm = max m 2 and sa = max a 2 in
    let km =
     { mid = kd.knkm; ma = am; mm = m; mmtm = beal_pst_num m;
       mamp = (if m = 0 then beal_pst_dummy else beal_pst_amp kd.kj a m);
       mpw = (if m = 0 then [||] else
              Array.init a (fun w -> beal_pst_powmod w kd.kj m));
       mres = (if m = 0 then [||] else beal_pst_resset m kd.ki);
       mdead = Array.make sm [||]; mdfact = Array.make sm [||];
       mks = Array.make sm beal_pst_dummy_tm; mykl = Array.make sm [||];
       mhks = Array.make sm beal_pst_dummy; mzmod = [||];
       mrow = -1; mr = 0; mdr = [||]; mksf = beal_pst_dummy;
       mykf = Array.make sa beal_pst_dummy; mykrow = Array.make sa (-1) } in
    (kd.knkm <- kd.knkm + 1;
     Hashtbl.add kd.kkm (a,m) km; km);;

(* the dead residues w for a row with residue r *)

let beal_pst_deadrow kd km r =
  let d = km.mdead.(r) in
  if Array.length d > 0 then d else
  let a = km.ma.av and m = km.mm in
  let d =
    if m = 0 then [||] else
    let gmr = beal_pst_gcd m r in
    Array.init a (fun w ->
      beal_pst_gcd (beal_pst_gcd a w) gmr > 1 ||
      (let s = km.mpw.(w) in
       if kd.ksum then not km.mres.((s + r) mod m)
       else not km.mres.((r + m - s) mod m) &&
            not km.mres.((s + m - r) mod m))) in
  (km.mdead.(r) <- d; d);;

(* |- D a m r w for a dead residue (m > 0) *)

let beal_pst_dfact =
  let dgcd_sp = beal_pst_sp BEAL_PS_DDIF_GCD
  and sgcd_sp = beal_pst_sp BEAL_PS_DSUM_GCD
  and dres_sp = beal_pst_sp BEAL_PS_DDIF_RES
  and sres_sp = beal_pst_sp BEAL_PS_DSUM_RES in
  fun kd km r w ->
    let a = km.ma.av and m = km.mm in
    (if Array.length km.mdfact.(r) = 0 then
       km.mdfact.(r) <- Array.make a beal_pst_dummy);
    let th = km.mdfact.(r).(w) in
    if th != beal_pst_dummy then th else
    let itm = beal_pst_num kd.ki and jtm = beal_pst_num kd.kj in
    let t0 = Sys.time() in
    let th =
      let g = beal_pst_gcd (beal_pst_gcd a w) (beal_pst_gcd m r) in
      if g > 1 then
        let d = beal_pst_spf g in
        MP (MP (MP (MP (MP (beal_pst_inst
              (if kd.ksum then sgcd_sp else dgcd_sp)
              [itm; jtm; km.ma.atm; km.mmtm; beal_pst_num r; beal_pst_num w;
               beal_pst_num d; beal_pst_num (a / d); beal_pst_num (w / d);
               beal_pst_num (m / d); beal_pst_num (r / d)])
            (beal_pst_ltc 1 d)) (beal_pst_mult d (a / d)))
            (beal_pst_mult d (w / d))) (beal_pst_mult d (m / d)))
            (beal_pst_mult d (r / d))
      else
        let s = km.mpw.(w) in
        if kd.ksum then
          let t = (s + r) mod m in
          MP (MP (MP (MP (beal_pst_inst sres_sp
                [itm; jtm; km.ma.atm; km.mmtm; beal_pst_num r; beal_pst_num w;
                 beal_pst_num s; beal_pst_num t])
              km.mamp) (beal_pst_evalpow m kd.kj w)) (beal_pst_madd m s r))
              (beal_pst_nonres m kd.ki t)
        else
          let t1 = (r + m - s) mod m and t2 = (s + m - r) mod m in
          MP (MP (MP (MP (MP (MP (MP (MP (beal_pst_inst dres_sp
                [itm; jtm; km.ma.atm; km.mmtm; beal_pst_num r; beal_pst_num w;
                 beal_pst_num s; beal_pst_num t1; beal_pst_num t2])
              km.mamp) (beal_pst_evalpow m kd.kj w)) (beal_pst_ltc t1 m))
              (beal_pst_ltc t2 m)) (beal_pst_madd m t1 s))
              (beal_pst_madd m t2 r))
              (beal_pst_nonres m kd.ki t1)) (beal_pst_nonres m kd.ki t2) in
    (beal_pst_time_dead := !beal_pst_time_dead +. (Sys.time() -. t0);
     km.mdfact.(r).(w) <- th; th);;

(* the kills of a modulus for the residue r of the row, in the form          *)
(* beal_ps_kw (\y0. (D a m r,a,Q)) (which the kernel orders before the       *)
(* residues and the children)                                                *)

let beal_pst_ksterm kd km r =
  let t = km.mks.(r) in
  if t != beal_pst_dummy_tm then t else
  let dr = list_mk_comb(kd.kdtm,[km.ma.atm; km.mmtm; beal_pst_num r]) in
  let t = mk_comb(beal_pst_kw_c,
            mk_abs(beal_pst_y0,mk_pair(dr,mk_pair(km.ma.atm,beal_pst_qv)))) in
  (km.mks.(r) <- t; t);;

(* beal_ps_kw (\y0. (D a m r,a,Q)) |- beal_ps_ks (D a m r) a Q *)

let beal_pst_ks_of =
  let sp = beal_pst_sp BEAL_PS_KW in
  fun kd km r ->
    let dr = list_mk_comb(kd.kdtm,[km.ma.atm; km.mmtm; beal_pst_num r]) in
    EQ_MP (beal_pst_inst sp [dr; km.ma.atm; beal_pst_qv])
          (ASSUME (beal_pst_ksterm kd km r));;

(* beal_ps_kw (\y0. (D a m r,a,Q)) |- beal_ps_ykill a w Q *)

let beal_pst_ykl =
  let sp = beal_pst_sp BEAL_PS_KS_YKILL in
  fun kd km r w ->
    (if Array.length km.mykl.(r) = 0 then
       km.mykl.(r) <- Array.make km.ma.av beal_pst_dummy);
    let th = km.mykl.(r).(w) in
    if th != beal_pst_dummy then th else
    let ksth = beal_pst_ks_of kd km r in
    let th = MP (MP (beal_pst_inst sp
                 [rand(rator(rator(concl ksth))); km.ma.atm; beal_pst_num w;
                  beal_pst_qv])
               (beal_pst_dfact kd km r w)) ksth in
    let th' = beal_pst_reshare km.ma.ayk.(w) th in
    (km.mykl.(r).(w) <- th'; th');;

(* |- v MOD m = r ==> beal_ps_hyp (D,Q,v) ==> beal_ps_ks (D a m r) a Q       *)

let beal_pst_hks =
  let sp = beal_pst_sp BEAL_PS_HYP_KS
  and kw_sp = beal_pst_sp BEAL_PS_KW in
  fun kd km r ->
    let th = km.mhks.(r) in
    if th != beal_pst_dummy then th else
    let th = beal_pst_inst sp
       [kd.kdtm; beal_pst_qv; beal_pst_vv; km.ma.atm; km.mmtm;
        beal_pst_num r] in
    let a1,rest = dest_imp(concl th) in
    let a2,kst = dest_imp rest in
    let dr = rand(rator(rator kst)) in
    let eth = beal_pst_inst kw_sp [dr; km.ma.atm; beal_pst_qv] in
    let th1 = EQ_MP (SYM eth) (UNDISCH (UNDISCH th)) in
    let th' = beal_pst_reshare
       (mk_imp(a1,mk_imp(a2,beal_pst_ksterm kd km r)))
       (DISCH a1 (DISCH a2 th1)) in
    (km.mhks.(r) <- th'; th');;

(* ------------------------------------------------------------------------- *)
(* The state of the current row.                                             *)
(* ------------------------------------------------------------------------- *)

let beal_pst_row = ref 0;;                    (* the stamp of the row        *)
let beal_pst_z = ref 0 and beal_pst_k = ref 0;;
let beal_pst_vtm = ref beal_pst_dummy_tm;;    (* z EXP k                     *)
let beal_pst_htm = ref beal_pst_dummy_tm;;    (* H: beal_ps_hw (\y0. (D,Q,z EXP k))  *)
let beal_pst_hth = ref beal_pst_dummy;;       (* H |- beal_ps_hyp (D,Q,z EXP k) *)

let beal_pst_rowinit kd km =
  if km.mrow <> !beal_pst_row then
   (km.mrow <- !beal_pst_row;
    if km.mm = 0 then (km.mr <- 0; km.mdr <- [||]) else
    (let r = beal_pst_powmod (!beal_pst_z) (!beal_pst_k) km.mm in
     km.mr <- r; km.mdr <- beal_pst_deadrow kd km r);
    km.mksf <- beal_pst_dummy);;

(* |- z MOD m = w, from z - 1 when that is there *)

let beal_pst_zmod =
  let sp = beal_pst_sp BEAL_PS_MOD_SUC in
  fun km z ->
    (km.mzmod <- beal_pst_grow km.mzmod z beal_pst_dummy);
    let th = km.mzmod.(z) in
    if th != beal_pst_dummy then th else
    let m = km.mm in
    let th =
      if z > 0 && km.mzmod.(z - 1) != beal_pst_dummy then
        (let w' = (z - 1) mod m in
         let w = z mod m in
         MP (MP (MP (beal_pst_inst sp
               [beal_pst_num (z - 1); beal_pst_num z; km.mmtm;
                beal_pst_num w'; beal_pst_num w])
             (beal_pst_suc (z - 1))) km.mzmod.(z - 1))
             (if m = 1 then beal_pst_modcert (w' + 1) 1
              else beal_pst_madd m w' 1))
      else beal_pst_modcert z m in
    (km.mzmod.(z) <- th; th);;

(* H |- beal_ps_ks (D a m r) a Q for the current row; for the modulus 0 the  *)
(* residue r of the row is the term z EXP k itself                           *)

let beal_pst_ksf =
  let pow_sp = beal_pst_sp PBEAL_SV_POW_RES
  and hks_sp = beal_pst_sp BEAL_PS_HYP_KS in
  fun kd km ->
    if km.mksf != beal_pst_dummy then km.mksf else
    let r = km.mr and m = km.mm and z = !beal_pst_z and k = !beal_pst_k in
    let th =
      if m = 0 then
        MP (MP (beal_pst_inst hks_sp
                 [kd.kdtm; beal_pst_qv; !beal_pst_vtm; km.ma.atm; km.mmtm;
                  !beal_pst_vtm])
               (SPEC (!beal_pst_vtm) MOD_ZERO)) (!beal_pst_hth)
      else
        let w = z mod m in
        let zres =
          MP (MP (beal_pst_inst pow_sp
                   [km.mmtm; beal_pst_num k; beal_pst_num w; beal_pst_num r;
                    beal_pst_num z])
                 (beal_pst_evalpow m k w)) (beal_pst_zmod km z) in
        let th1 = INST [!beal_pst_vtm,beal_pst_vv] (beal_pst_hks kd km r) in
        MP (MP th1 zres) (!beal_pst_hth) in
    (km.mksf <- th; th);;

(* H |- beal_ps_ykill a w Q for the current row. For the modulus 0, w is a   *)
(* candidate with a common factor with z, or 1 when z = 1 in a difference.   *)

let beal_pst_ykf =
  let ksyk_sp = beal_pst_sp BEAL_PS_KS_YKILL
  and one_sp = beal_pst_sp BEAL_PS_DDIF_ONE_ROW
  and dcom_sp = beal_pst_sp BEAL_PS_DDIF_COMMON
  and scom_sp = beal_pst_sp BEAL_PS_DSUM_COMMON in
  fun kd km w ->
    if km.mm = 0 then
      (let z = !beal_pst_z and k = !beal_pst_k in
       let itm = beal_pst_num kd.ki and jtm = beal_pst_num kd.kj
       and ktm = beal_pst_num k in
       let dth =
         if z = 1 && w = 1 && not kd.ksum
         then beal_pst_inst one_sp [itm; jtm; ktm] else
         let d = beal_pst_spf (beal_pst_gcd w z) in
         (if d <= 1 then failwith "beal_pst_ykf: coprime");
         MP (MP (MP (MP (beal_pst_inst
               (if kd.ksum then scom_sp else dcom_sp)
               [itm; jtm; ktm; beal_pst_num z; beal_pst_num w; beal_pst_num d;
                beal_pst_num (w / d); beal_pst_num (z / d)])
             (beal_pst_ltc 1 d)) (beal_pst_mulc d (w / d)))
             (beal_pst_mulc d (z / d))) (beal_pst_neq k 0) in
       let ksth = beal_pst_ksf kd km in
       let dr = rand(rator(rator(concl ksth))) in
       MP (MP (beal_pst_inst ksyk_sp
                [dr; km.ma.atm; beal_pst_num w; beal_pst_qv]) dth) ksth)
    else
    if km.mykrow.(w) = !beal_pst_row then km.mykf.(w) else
    let th = beal_pst_cut (beal_pst_ksf kd km) (beal_pst_ykl kd km km.mr w) in
    (km.mykf.(w) <- th; km.mykrow.(w) <- !beal_pst_row; th);;

(* ------------------------------------------------------------------------- *)
(* The lemmas of the splits. The key of a lemma: the class (K,S), the kill   *)
(* modulus, the kind of split (q > 0: into classes modulo K * q; q = 0: into *)
(* members), the residue g of the base and the residue r of the row.         *)
(* ------------------------------------------------------------------------- *)

let beal_pst_lemkey st (km : beal_pst_kmod option) q g r =
  match km with
    None -> ((st.sid * 1024) * 512 + q) * 2
  | Some km ->
      let a = max km.ma.av 1 and m = max km.mm 1 in
      (((((st.sid * 1024 + km.mid + 1) * 512 + q) * 2 + 1) * a + g) * m + r);;

(* the order of the kernel on the terms of the children *)

let beal_pst_order (tms : term array) (alive : int list) =
  let a = Array.of_list alive in
  (Array.sort (fun x y -> alphaorder tms.(x) tms.(y)) a; a);;

(* The lemma of a split with a kill modulus is the lemma of the split without *)
(* kill (all children as hypotheses; one for each class, made once), from    *)
(* which the dead children are cut: a dead child is a cached lemma           *)
(*   beal_ps_rw (tag,y0,..), beal_ps_ykill a w Q |- child                    *)
(* (for a member: the leaf lemma), cut against the kill for the residue r of *)
(* the row.                                                                  *)

type beal_pst_plain = {
  pth : thm;                      (* all children |- the class               *)
  ptm : term array;               (* the children                            *)
  pord : int array};;             (* the children in the order of the hyps   *)

let beal_pst_plains : (int,beal_pst_plain) Hashtbl.t = Hashtbl.create 1000;;

(* split of (K,S) into the classes y0 + K * b, b < q, of step K * q; every   *)
(* child gets ceil(S / q) members (so a child may have one member beyond     *)
(* the class, which is excluded like the others; in exchange there is one    *)
(* kind of class for each K, and half as many lemmas)                        *)

let beal_pst_plainreg =
  let child_sp = beal_pst_sp BEAL_PS_CHILD
  and split_sp = beal_pst_sp BEAL_PS_SPLIT in
  fun st q ->
    let key = st.sid * 512 + q in
    try Hashtbl.find beal_pst_plains key with Not_found ->
    let kt = st.sk in
    let kv = kt.kv and s = st.ss in
    let kv' = kv * q in
    let ktm' = beal_pst_num kv' and qtm = beal_pst_num q in
    let sb (b : int) = (s + q - 1) / q in
    let cst = Array.init q (fun b -> beal_pst_stype kv' (sb b)) in
    let ctm = Array.init q (fun b ->
      beal_pst_mkcw (beal_pst_kyb kt b) cst.(b).sabs) in
    let qpred = list_mk_comb(beal_pst_child_c,
      [beal_pst_qv; beal_pst_y0; kt.ktm; qtm; ktm'; st.sstm]) in
    let f b =
      let th0 = beal_pst_inst child_sp
         [beal_pst_qv; beal_pst_y0; kt.ktm; qtm; ktm'; st.sstm;
          beal_pst_num b; beal_pst_num (sb b)] in
      MP (MP th0 (beal_pst_lecert s b q (sb b)))
         (beal_pst_cls_of cst.(b) (beal_pst_kyb kt b)) in
    let up = beal_pst_upto qpred q f in
    let th = MP (MP (MP (beal_pst_inst split_sp
          [beal_pst_qv; beal_pst_y0; kt.ktm; qtm; ktm'; st.sstm])
        (beal_pst_neq q 0)) (beal_pst_mult kv q)) up in
    let pl = { pth = beal_pst_to_cw st th; ptm = ctm;
               pord = beal_pst_order ctm (0 -- (q - 1)) } in
    (Hashtbl.add beal_pst_plains key pl; pl);;

(* split of (K,S) into its members y0 + K * s, s < S *)

let beal_pst_plainflat =
  let mem_sp = beal_pst_sp BEAL_PS_MEM
  and final_sp = beal_pst_sp BEAL_PS_FINAL in
  fun st ->
    let key = st.sid * 512 in
    try Hashtbl.find beal_pst_plains key with Not_found ->
    let kt = st.sk in
    let s = st.ss in
    let mtm = Array.init s (fun x -> beal_pst_kmem kt x) in
    let qpred = list_mk_comb(beal_pst_mem_c,
      [beal_pst_qv; beal_pst_y0; kt.ktm]) in
    let f x =
      MP (beal_pst_inst mem_sp
            [beal_pst_qv; beal_pst_y0; kt.ktm; beal_pst_num x])
         (ASSUME mtm.(x)) in
    let up = beal_pst_upto qpred s f in
    let th = MP (beal_pst_inst final_sp
          [beal_pst_qv; beal_pst_y0; kt.ktm; st.sstm]) up in
    let pl = { pth = beal_pst_to_cw st th; ptm = mtm;
               pord = beal_pst_order mtm (0 -- (s - 1)) } in
    (Hashtbl.add beal_pst_plains key pl; pl);;

(* a dead class: beal_ps_rw (tag,y0,..), beal_ps_ykill a w Q |- child b      *)

let beal_pst_deadcls =
  let memo : (int * int * int * int * int,thm) Hashtbl.t =
    Hashtbl.create 10000 in
  let dead_sp = beal_pst_sp BEAL_PS_DEADCLS
  and cw_sp = beal_pst_sp BEAL_PS_CW in
  fun st q (pl : beal_pst_plain) (am : beal_pst_amod) b g ->
    let key = (st.sid,q,am.aidx,b,g) in
    try Hashtbl.find memo key with Not_found ->
    let kt = st.sk in
    let kv = kt.kv and s = st.ss in
    let kv' = kv * q in
    let ktm' = beal_pst_num kv' in
    let sb = (s + q - 1) / q in
    let a = am.av in
    let kb = (kv * b) mod a in
    let w = (g + kb) mod a in
    let th = MP (MP (MP (MP (MP (beal_pst_inst dead_sp
          [am.atm; beal_pst_num g; beal_pst_num kb; beal_pst_num w;
           beal_pst_qv; beal_pst_y0; beal_pst_kkb kt b;
           beal_pst_num (kv' / a); ktm'; beal_pst_num sb])
        (beal_pst_modadd am g kb)) (beal_pst_kprod kt am b))
        (beal_pst_mult a (kv' / a))) (ASSUME (beal_pst_ayk am w)))
        (beal_pst_rr_of am beal_pst_y0 g) in
    let th' = beal_pst_reshare pl.ptm.(b)
       (EQ_MP (SYM (beal_pst_inst cw_sp
           [beal_pst_qv; beal_pst_kyb kt b; ktm'; beal_pst_num sb])) th) in
    (Hashtbl.add memo key th'; th');;

let beal_pst_reglem =
  fun kd st q (kmo : beal_pst_kmod option) g r ->
    let key = beal_pst_lemkey st kmo q g r in
    try Hashtbl.find kd.klem key with Not_found ->
    let t0 = Sys.time() in
    let kt = st.sk in
    let pl = beal_pst_plainreg st q in
    let acc = ref pl.pth in
    let alive = ref [] and anyd = ref false in
    (match kmo with
       None -> alive := Array.to_list pl.pord
     | Some km ->
         let am = km.ma in
         let a = am.av in
         let ok = a > 0 && (kt.kv * q) mod a = 0 in
         let d = beal_pst_deadrow kd km r in
         Array.iter (fun b ->
           let w = if ok then beal_pst_resof kt am b g else 0 in
           if ok && d.(w) then
             (anyd := true;
              acc := beal_pst_cut
                (beal_pst_cut (beal_pst_ykl kd km r w)
                              (beal_pst_deadcls st q pl am b g))
                (!acc))
           else alive := b :: (!alive)) pl.pord;
         alive := rev (!alive));
    let lem = { lth = !acc; lorder = Array.of_list (!alive);
                lkill = !anyd; lrow = -1; lrt = beal_pst_dummy } in
    (beal_pst_count_lem := !beal_pst_count_lem + 1;
     beal_pst_time_lem := !beal_pst_time_lem +. (Sys.time() -. t0);
     Hashtbl.add kd.klem key lem; lem);;

let beal_pst_flatlem =
  fun kd st (kmo : beal_pst_kmod option) g r ->
    let key = beal_pst_lemkey st kmo 0 g r in
    try Hashtbl.find kd.klem key with Not_found ->
    let t0 = Sys.time() in
    let kt = st.sk in
    let pl = beal_pst_plainflat st in
    let acc = ref pl.pth in
    let alive = ref [] and anyd = ref false in
    (match kmo with
       None -> alive := Array.to_list pl.pord
     | Some km ->
         let am = km.ma in
         let d = beal_pst_deadrow kd km r in
         Array.iter (fun x ->
           let w = beal_pst_resof kt am x g in
           if d.(w) then
             (anyd := true;
              acc := beal_pst_cut
                (beal_pst_cut (beal_pst_ykl kd km r w)
                              (beal_pst_leaf kt am x g).cth)
                (!acc))
           else alive := x :: (!alive)) pl.pord;
         alive := rev (!alive));
    let lem = { lth = !acc; lorder = Array.of_list (!alive);
                lkill = !anyd; lrow = -1; lrt = beal_pst_dummy } in
    (beal_pst_count_lem := !beal_pst_count_lem + 1;
     beal_pst_time_lem := !beal_pst_time_lem +. (Sys.time() -. t0);
     Hashtbl.add kd.klem key lem; lem);;

(* the lemma with the fact of the row cut *)

let beal_pst_lemrow kd (kmo : beal_pst_kmod option) lem =
  if not lem.lkill then lem.lth else
  if lem.lrow = !beal_pst_row then lem.lrt else
  match kmo with
    None -> failwith "beal_pst_lemrow"
  | Some km ->
      let th = beal_pst_cut (beal_pst_ksf kd km) lem.lth in
      (lem.lrt <- th; lem.lrow <- !beal_pst_row; th);;

(* ------------------------------------------------------------------------- *)
(* Jobs: a kind, the bound n of the candidates, the levels (q, kill modulus, *)
(* forced) and the kill moduli for single candidates.                        *)
(* ------------------------------------------------------------------------- *)

(* A level with a lemma for every pair of residues (of the base of a class   *)
(* modulo a, of the row modulo m) pays only when these lemmas are used many  *)
(* times: when a * m exceeds this bound, the dead children of a split into   *)
(* classes are cut one by one instead, and the level is not used for splits  *)
(* into members.                                                             *)

let beal_pst_maxvar = ref 2500;;

type beal_pst_job = {
  jkind : beal_pst_kind;
  jn : int;                                       (* candidates 0 < y < n    *)
  jlev : (int * beal_pst_kmod * bool) array;
  jind : bool array;             (* levels whose dead children are cut one   *)
                                 (* by one (no lemma for each pair of        *)
                                 (* residues)                                *)
  jleaf : beal_pst_kmod array;
  jthr : int;                    (* split into classes when S >= jthr * q    *)
  jflat : int;                   (* levels tried for a split into members    *)
  jroot : thm;                   (* |- beal_ps_cw Q 1 (\y0. (1,N)) ==> ..all *)
  mutable jslots : beal_pst_amod array;           (* the moduli of the masks *)
  mutable jnslot : int;
  mutable jextra : beal_pst_kmod list};;          (* moduli added on demand  *)

let beal_pst_slot job (am : beal_pst_amod) =
  if am.aslot >= 0 && am.aslot < job.jnslot &&
     job.jslots.(am.aslot) == am then am.aslot else
  if job.jnslot >= 62 then failwith "beal_pst_slot: too many moduli" else
  let i = job.jnslot in
  (job.jslots <- beal_pst_grow job.jslots i am;
   job.jslots.(i) <- am; am.aslot <- i; job.jnslot <- i + 1; i);;

let beal_pst_make_job =
  let root_sp = beal_pst_sp BEAL_PS_ROOT
  and cw_sp = beal_pst_sp BEAL_PS_CW in
  fun kd n (levels : (int * int * int * bool) list)
      (leaves : (int * int) list) thr ->
    let jlev = Array.of_list (map (fun (q,a,m,f) ->
      let km = beal_pst_kmod kd a m in
      (if q >= 512 || km.mid >= 1023
       then failwith "beal_pst_make_job: level too large");
      (q,km,f)) levels) in
    let jleaf = Array.of_list (map (fun (a,m) -> beal_pst_kmod kd a m)
                                   leaves) in
    let th0 = beal_pst_inst root_sp
       [beal_pst_num n; beal_pst_num (n - 1); beal_pst_qv] in
    let th1 = MP th0 (beal_pst_suc (n - 1)) in
    let one = beal_pst_num 1 in
    let cwt = beal_pst_mkcw one (beal_pst_stype 1 (n - 1)).sabs in
    let jroot = DISCH cwt (MP th1 (EQ_MP (beal_pst_inst cw_sp
          [beal_pst_qv; one; one; beal_pst_num (n - 1)]) (ASSUME cwt))) in
    let jind = Array.map (fun (q,km,_) ->
      km.ma.av * km.mm > !beal_pst_maxvar) jlev in
    { jkind = kd; jn = n; jlev = jlev; jind = jind; jleaf = jleaf;
      jthr = thr; jflat = 4;
      jroot = jroot; jslots = [||]; jnslot = 0; jextra = [] };;

(* counts: classes split into classes, classes split into members, leaves,   *)
(* rows                                                                      *)

let beal_pst_count_reg = ref 0 and beal_pst_count_flat = ref 0
and beal_pst_count_leaf = ref 0 and beal_pst_count_row = ref 0;;

(* The choice of the split of the class (K,S) with base y0v, from level li   *)
(* on: (level, true) for a split into classes, (level, false) for a split    *)
(* into members with the kill modulus of the level, (-1, false) for a split  *)
(* into members without kill.                                                *)

let beal_pst_choose job kv s y0v li =
  let kd = job.jkind in
  let nlev = Array.length job.jlev in
  let rec flat l best bestn tries =
    if l >= nlev || tries = 0 then (best,false) else
    if job.jind.(l) then flat (l + 1) best bestn tries else
    let (_,km,_) = job.jlev.(l) in
    let a = km.ma.av in
    (beal_pst_rowinit kd km);
    let d = km.mdr in
    let g = y0v mod a and kk = kv mod a in
    let cnt = ref 0 in
    for x = 0 to s - 1 do
      if d.((g + kk * x) mod a) then cnt := !cnt + 1
    done;
    if !cnt > bestn then flat (l + 1) l (!cnt) (tries - 1)
    else flat (l + 1) best bestn (tries - 1) in
  let rec choose l =
    if l >= nlev then (-1,false) else
    let (q,km,forced) = job.jlev.(l) in
    let a = km.ma.av in
    if s >= job.jthr * q && s > q then
      (beal_pst_rowinit kd km;
       let d = km.mdr in
       if (kv * q) mod a <> 0 then
         (if forced then (l,true) else choose (l + 1))
       else
         let g = y0v mod a and kk = kv mod a in
         let rec any b = b < q && (d.((g + kk * b) mod a) || any (b + 1)) in
         if forced || any 0 then (l,true) else choose (l + 1))
    else flat l (-1) 0 job.jflat in
  choose li;;

(* the kill modulus for the single candidate y (z is the base of the row)    *)

exception Beal_pst_survivor of int;;

let beal_pst_killer job y =
  let kd = job.jkind in
  let lf = job.jleaf in
  let n = Array.length lf in
  let rec go i =
    if i >= n then None else
    let km = lf.(i) in
    (beal_pst_rowinit kd km);
    if km.mdr.(y mod km.ma.av) then Some km else go (i + 1) in
  match go 0 with
    Some km -> km
  | None ->
      let z = !beal_pst_z in
      if beal_pst_gcd y z > 1 || (y = 1 && z = 1 && not kd.ksum) then
        (let km = beal_pst_kmod kd 0 0 in
         (beal_pst_rowinit kd km); km)
      else
      let rec extra l = match l with
          [] -> None
        | km::rest ->
            (beal_pst_rowinit kd km);
            if km.mdr.(y mod km.ma.av) then Some km else extra rest in
      (match extra job.jextra with
         Some km -> km
       | None ->
           (* further primes q with q = 1 modulo i (or modulo 8) *)
           let md = if kd.ki = 4 then 8 else kd.ki in
           let rec search q tries =
             if tries = 0 then raise (Beal_pst_survivor y) else
             if q mod md = 1 && beal_pst_is_prime q &&
                not (Hashtbl.mem kd.kkm (q,q)) then
               (let km = beal_pst_kmod kd q q in
                (beal_pst_rowinit kd km);
                job.jextra <- km :: job.jextra;
                if km.mdr.(y mod q) then km else search (q + 1) (tries - 1))
             else search (q + 1) tries in
           search 3 400);;

(* ------------------------------------------------------------------------- *)
(* The proof of a class, in the frame of its base y0: a theorem              *)
(*   H, beal_ps_rr (y0 MOD a,g), ... |- beal_ps_cls Q y0 K S                 *)
(* and the mask of the residue moduli a that occur.                          *)
(* ------------------------------------------------------------------------- *)

let beal_pst_sortbuf = Array.make 64 (beal_pst_amod 1);;

let rec beal_pst_node job (st : beal_pst_stype) y0v li =
  let kd = job.jkind in
  let kt = st.sk in
  let kv = kt.kv and s = st.ss in
  let (l,reg) = beal_pst_choose job kv s y0v li in
  if reg then
    (let (q,km,_) = job.jlev.(l) in
     let am = km.ma in
     let a = am.av in
     let app = (kv * q) mod a = 0 in
     let ind = app && job.jind.(l) in
     let pl = beal_pst_plainreg st q in
     let acc,ord,mask =
       if ind then (ref pl.pth,pl.pord,ref 0)
       else
         (let lem =
            if app then beal_pst_reglem kd st q (Some km) (y0v mod a) km.mr
            else beal_pst_reglem kd st q None 0 0 in
          (ref (beal_pst_lemrow kd (Some km) lem),lem.lorder,
           ref (if lem.lkill then 1 lsl (beal_pst_slot job am) else 0))) in
     let kv' = kv * q in
     beal_pst_count_reg := !beal_pst_count_reg + 1;
     for idx = 0 to Array.length ord - 1 do
       let b = ord.(idx) in
       if ind && km.mdr.((y0v + kv * b) mod a) then
         (* a dead child, cut by itself *)
         (acc := beal_pst_cut
            (beal_pst_cut (beal_pst_ykf kd km ((y0v + kv * b) mod a))
                          (beal_pst_deadcls st q pl am b (y0v mod a)))
            (!acc);
          mask := !mask lor (1 lsl (beal_pst_slot job am)))
       else
       (let cst = beal_pst_stype kv' ((s + q - 1) / q) in
        let (cth,cmask) = beal_pst_node job cst (y0v + kv * b) (l + 1) in
        let sh = ref (INST [beal_pst_kyb kt b,beal_pst_y0] cth) in
        (* the residue hypotheses, in the order of the kernel (of the moduli) *)
        let na = ref 0 in
        for sl = 0 to job.jnslot - 1 do
          if cmask land (1 lsl sl) <> 0 then
            (let am' = job.jslots.(sl) in
             let i = ref (!na) in
             while !i > 0 && beal_pst_sortbuf.(!i - 1).av > am'.av do
               beal_pst_sortbuf.(!i) <- beal_pst_sortbuf.(!i - 1); i := !i - 1
             done;
             beal_pst_sortbuf.(!i) <- am'; na := !na + 1)
        done;
        for i = 0 to !na - 1 do
          let am' = beal_pst_sortbuf.(i) in
          let g = if am'.av = 0 then y0v else y0v mod am'.av in
          sh := beal_pst_cut (beal_pst_step kt am' b g) (!sh)
        done;
        acc := beal_pst_cut (!sh) (!acc);
        mask := !mask lor cmask)
     done;
     (!acc,!mask))
  else
    (let kmo = if l < 0 then None else
               (let (_,km,_) = job.jlev.(l) in Some km) in
     (if l < 0 && s > 4096 then
        failwith "beal_pst_node: the levels of the job do not suffice");
     let lem =
       match kmo with
         None -> beal_pst_flatlem kd st None 0 0
       | Some km -> beal_pst_flatlem kd st kmo (y0v mod km.ma.av) km.mr in
     let acc = ref (beal_pst_lemrow kd kmo lem) in
     let mask = ref (match kmo with
         None -> 0
       | Some km -> if lem.lkill then 1 lsl (beal_pst_slot job km.ma)
                    else 0) in
     let ord = lem.lorder in
     let row = !beal_pst_row in
     beal_pst_count_flat := !beal_pst_count_flat + 1;
     beal_pst_count_leaf := !beal_pst_count_leaf + Array.length ord;
     for idx = 0 to Array.length ord - 1 do
       let x = ord.(idx) in
       let y = y0v + kv * x in
       let km = beal_pst_killer job y in
       let am = km.ma in
       let a = am.av in
       let g = if a = 0 then y0v else y0v mod a in
       let c = beal_pst_leaf kt am x g in
       (if c.crow <> row then
          (c.crt <- beal_pst_cut
                      (beal_pst_ykf kd km (if a = 0 then y else y mod a))
                      c.cth;
           c.crow <- row));
       acc := beal_pst_cut c.crt (!acc);
       mask := !mask lor (1 lsl (beal_pst_slot job am))
     done;
     (!acc,!mask));;

(* The same search without proofs: the numbers of classes split into         *)
(* classes, of classes split into members, and of leaves.                    *)

let rec beal_pst_simnode job kv s y0v li (cnt : int array) =
  let (l,reg) = beal_pst_choose job kv s y0v li in
  if reg then
    (let (q,km,_) = job.jlev.(l) in
     let a = km.ma.av in
     let d = km.mdr in
     let ok = (kv * q) mod a = 0 in
     cnt.(0) <- cnt.(0) + 1;
     for b = 0 to q - 1 do
       if not (ok && d.((y0v + kv * b) mod a)) then
         beal_pst_simnode job (kv * q) ((s + q - 1) / q) (y0v + kv * b)
                          (l + 1) cnt
     done)
  else
    (cnt.(1) <- cnt.(1) + 1;
     for x = 0 to s - 1 do
       let y = y0v + kv * x in
       let dead =
         l >= 0 && (let (_,km,_) = job.jlev.(l) in km.mdr.(y mod km.ma.av)) in
       if not dead then
         (cnt.(2) <- cnt.(2) + 1;
          let km = beal_pst_killer job y in
          cnt.(3) <- max cnt.(3) km.mid)
     done);;

let beal_pst_setrow kd k z =
  beal_pst_row := !beal_pst_row + 1;
  beal_pst_z := z; beal_pst_k := k;
  let vtm = beal_pst_mk2 beal_pst_exp_tm (beal_pst_num z) (beal_pst_num k) in
  let tup = mk_pair(kd.kdtm,mk_pair(beal_pst_qv,vtm)) in
  let htm = mk_comb(beal_pst_hw_c,mk_abs(beal_pst_y0,tup)) in
  beal_pst_vtm := vtm; beal_pst_htm := htm;
  beal_pst_hth := EQ_MP (ISPEC tup BEAL_PS_HW) (ASSUME htm);;

(* the counts of one row: classes, member splits, leaves *)

let beal_pst_sim job k z =
  let cnt = Array.make 4 0 in
  beal_pst_setrow job.jkind k z;
  beal_pst_simnode job 1 (job.jn - 1) 1 0 cnt;
  cnt;;

(* ------------------------------------------------------------------------- *)
(* One row: |- beal_ps_all n (R (z EXP k)).                                  *)
(* ------------------------------------------------------------------------- *)

let beal_pst_prove_row job k z =
  let kd = job.jkind in
  beal_pst_setrow kd k z;
  beal_pst_count_row := !beal_pst_count_row + 1;
  job.jnslot <- 0;
  let st = beal_pst_stype 1 (job.jn - 1) in
  let (th0,mask) = beal_pst_node job st 1 0 in
  let th1 = ref (INST [beal_pst_num 1,beal_pst_y0] th0) in
  for sl = 0 to job.jnslot - 1 do
    if mask land (1 lsl sl) <> 0 then
      th1 := beal_pst_cut (beal_pst_aroot job.jslots.(sl)) (!th1)
  done;
  let th2 = MP job.jroot (!th1) in
  let rv = mk_comb(kd.krtm,!beal_pst_vtm) in
  let th3 = INST [rv,beal_pst_qv] th2 in
  let th4 = beal_pst_cut (INST [!beal_pst_vtm,beal_pst_vv] kd.khyp) th3 in
  if hyp th4 = [] then th4 else failwith "beal_pst_prove_row: hypotheses";;

(* ------------------------------------------------------------------------- *)
(* One statement: |- pbeal_sv_upto (beal_ps_row n k R) nz.                   *)
(* ------------------------------------------------------------------------- *)

let beal_pst_stmt =
  let zero_sp = beal_pst_sp BEAL_PS_ROW_ZERO
  and intro_sp = beal_pst_sp BEAL_PS_ROW_INTRO in
  fun job k nz ->
    let kd = job.jkind in
    let args = [beal_pst_num job.jn; beal_pst_num k; kd.krtm] in
    let rowpred = list_mk_comb(beal_pst_row_c,args) in
    let f z =
      if z = 0 then beal_pst_inst zero_sp args
      else MP (beal_pst_inst intro_sp (args @ [beal_pst_num z]))
              (beal_pst_prove_row job k z) in
    beal_pst_upto rowpred nz f;;

(* ------------------------------------------------------------------------- *)
(* The levels and the kill moduli of a job, chosen on a sample of its rows.  *)
(* A candidate (a,m): the fraction of the residues w modulo a that are dead, *)
(* averaged over the sample, and the average of -log of the surviving        *)
(* fraction.                                                                 *)
(* ------------------------------------------------------------------------- *)

let beal_pst_kappa sum i j (a,m) (rows : (int * int) list) =
  let pw = Array.init a (fun w -> beal_pst_powmod w j m) in
  let res = beal_pst_resset m i in
  let sk = ref 0.0 and sl = ref 0.0 in
  List.iter (fun (k,z) ->
    let r = beal_pst_powmod z k m in
    let gmr = beal_pst_gcd m r in
    let cnt = ref 0 in
    for w = 0 to a - 1 do
      if beal_pst_gcd (beal_pst_gcd a w) gmr > 1 ||
         (let s = pw.(w) in
          if sum then not res.((s + r) mod m)
          else not res.((r + m - s) mod m) && not res.((s + m - r) mod m))
      then cnt := !cnt + 1
    done;
    let kap = float_of_int (!cnt) /. float_of_int a in
    sk := !sk +. kap;
    sl := !sl -. log (max (1.0 -. kap) (0.1 /. float_of_int a))) rows;
  let nr = float_of_int (max 1 (length rows)) in
  (!sk /. nr, !sl /. nr);;

(* a sample of the rows (k,z) of the exponents ks with z^k < 2^zbits *)

let beal_pst_sample (ks : int list) zbits cnt =
  match ks with
    [] -> []
  | k::_ ->
      let rows = beal_pst_bound k zbits - 1 in
      if rows <= cnt then map (fun z -> (k,z)) (1 -- rows) else
      map (fun t -> (k,2 + (t * (rows - 3)) / cnt + t mod 2)) (0 -- (cnt - 1));;

let beal_pst_candidates i j =
  let l = ref [] in
  let add a m = if not (mem (a,m) (!l)) then l := (a,m) :: (!l) in
  for e = 1 to 6 do
    let m = 1 lsl e in
    if j = 4 && m = 16 then add 2 16 else add m m
  done;
  List.iter (fun p ->
    let m = ref p in
    while !m <= 400 do add (!m) (!m); m := !m * p done)
    [3; 5; 7; 11; 13; 17; 19];
  (if j > 4 && beal_pst_is_prime j then add j (j * j));
  (if i * i <= 12000 then add (i * i) (i * i));
  let qmax = if i <= 4 then 420 else if i <= 7 then 900
             else max 1200 (45 * i) in
  for q = 23 to qmax do
    if beal_pst_is_prime q && beal_pst_gcd i (q - 1) > 1 then add q q
  done;
  rev (!l);;

(* the configuration: levels (q,a,m,forced) and the moduli for the leaves    *)

let beal_pst_verbose = ref false;;


let beal_pst_auto sum i j (rows : (int * int) list) =
  let cands = beal_pst_candidates i j in
  let tab = map (fun c -> (c,beal_pst_kappa sum i j c rows)) cands in
  let kap c = fst(assoc c tab) and eff (a,m) =
    snd(assoc (a,m) tab) /. log (float_of_int a) in
  let has c = can (assoc c) tab in
  (* the chain of the prime 2 *)
  let two =
    if i mod 2 = 1 then
      (let rec go e acc =
         let m = 1 lsl e in
         if e <= 6 && kap (m,m) > kap (m / 2,m / 2) +. 0.001
         then go (e + 1) ((2,m,m,false) :: acc) else rev acc in
       (2,2,2,true) :: go 2 [])
    else [] in
  (* the bases with their refinements *)
  let bases = ref [] in
  let small (a,m) = a * m <= !beal_pst_maxvar in
  let addbase q a m refs =
    if a > 1 && q < 512 && has (a,m) && small (a,m) && kap (a,m) > 0.02 then
      bases := (eff (a,m),(q,a,m,false) :: refs) :: (!bases) in
  (if i mod 2 = 0 then
     (if j = 4 then addbase 2 2 16 [] else addbase 16 16 16 []));
  List.iter (fun p ->
    if p = j && has (j,j * j) && kap (j,j * j) > kap (j,j) +. 0.01 then
      addbase j j (j * j) []
    else
      (let rec best m bm be =
         if m > 127 then bm else
         if kap (m,m) > 0.02 && eff (m,m) > be
         then best (m * p) m (eff (m,m)) else best (m * p) bm be in
       let m0 = best p 0 0.0 in
       if m0 > 0 then
         (let rec refs m acc =
            if m * p <= 400 &&
               kap (m * p,m * p) > kap (m,m) +. 0.005
            then refs (m * p) ((p,m * p,m * p,false) :: acc) else rev acc in
          addbase m0 m0 m0 (refs m0 []))))
    [3; 5; 7; 11; 13; 17; 19];
  List.iter (fun (a,m) ->
    if a > 19 && beal_pst_is_prime a then addbase a a m [])
    cands;
  let sorted = sort (fun (e1,_) (e2,_) -> e1 > e2) (!bases) in
  let levels = two @ flat (map snd (filter (fun (e,_) -> e > 0.12) sorted)) in
  let islev (a,m) = exists (fun (_,a',m',_) -> a' = a && m' = m) levels in
  let lv = sort (fun (m1,_) (m2,_) -> m1 < m2)
            (map (fun ((a,m),_) -> (m,(a,m)))
              (filter (fun ((a,m),(k,_)) ->
                 k > 0.15 && (islev (a,m) || beal_pst_is_prime m)) tab)) in
  let rec take n l = if n = 0 then [] else match l with
      [] -> [] | h::t -> h :: take (n - 1) t in
  let leaves = map snd (take 60 lv) in
  (if !beal_pst_verbose then
     (Printf.printf "levels:";
      List.iter (fun (q,a,m,f) ->
        Printf.printf " (%d,%d,%d%s)" q a m (if f then ",f" else "")) levels;
      Printf.printf "\nleaves:";
      List.iter (fun (a,m) -> Printf.printf " (%d,%d)" a m) leaves;
      Printf.printf "\n%!"));
  (levels,leaves);;

(* ------------------------------------------------------------------------- *)
(* A rectangle: |- beal_pair_rect i j k (2 EXP ybits) (2 EXP zbits), for the *)
(* exponents k of the list; the theorems are stored in beal_pst_rects.       *)
(* ------------------------------------------------------------------------- *)

let beal_pst_rects : (int * int * int * int * int,thm) Hashtbl.t =
  Hashtbl.create 3000;;

let beal_pst_thr = ref 12;;

let beal_pst_rect_job =
  let rect_sp = beal_pst_sp BEAL_PS_RECT in
  let two = beal_pst_num 2 in
  fun i j ybits zbits (ks : int list) ->
    let t0 = Sys.time() in
    let r0 = !beal_pst_count_reg and f0 = !beal_pst_count_flat
    and l0 = !beal_pst_count_leaf and w0 = !beal_pst_count_row
    and m0 = !beal_pst_count_lem in
    let tl0 = !beal_pst_time_lem and tf0 = !beal_pst_time_leaf
    and td0 = !beal_pst_time_dead in
    let n = beal_pst_bound j ybits in
    let rows = beal_pst_sample ks zbits 60 in
    let mk sum =
      let kd = beal_pst_make_kind sum i j in
      let (levels,leaves) = beal_pst_auto sum i j rows in
      beal_pst_make_job kd n levels leaves (!beal_pst_thr) in
    (* few rows: fewer lemmas *)
    let nrows = itlist (fun k acc -> acc + beal_pst_bound k zbits - 1) ks 0 in
    let mv = !beal_pst_maxvar in
    beal_pst_maxvar := min mv (max 300 (nrows / 4));
    let jd = mk false in
    let js = if j mod 2 = 1 then Some (mk true) else None in
    beal_pst_maxvar := mv;
    let ytm = beal_pst_mk2 beal_pst_exp_tm two (beal_pst_num ybits)
    and ztm = beal_pst_mk2 beal_pst_exp_tm two (beal_pst_num zbits) in
    List.iter (fun k ->
      let nz = beal_pst_bound k zbits in
      let thd = beal_pst_stmt jd k nz in
      let th0 = beal_pst_inst rect_sp
         [beal_pst_num i; beal_pst_num j; beal_pst_num k; ytm; ztm;
          beal_pst_num n; beal_pst_num nz] in
      let th1 = MP th0 (beal_pst_red (lhand(concl th0))) in
      let th2 = MP th1 (beal_pst_red (lhand(concl th1))) in
      let th3 = MP th2 thd in
      let otm = lhand(concl th3) in
      let ths =
        match js with
          Some jb -> DISCH (lhand otm) (beal_pst_stmt jb k nz)
        | None ->
            prove(otm,CONV_TAC(LAND_CONV NUM_REDUCE_CONV) THEN
                      REWRITE_TAC[]) in
      let th = MP th3 ths in
      (if hyp th <> [] then failwith "beal_pst_rect_job: hypotheses");
      Hashtbl.replace beal_pst_rects (i,j,k,ybits,zbits) th) ks;
    Printf.printf
     "beal_pst_rect_job (%d,%d) %d/%d bits: %d exponents, %d rows, "
      i j ybits zbits (length ks) (!beal_pst_count_row - w0);
    Printf.printf "%d class splits, %d member splits, %d leaves, "
      (!beal_pst_count_reg - r0) (!beal_pst_count_flat - f0)
      (!beal_pst_count_leaf - l0);
    Printf.printf "%d lemmas, %.1f s (lemmas %.1f, leaves %.1f, dead %.1f)\n%!"
      (!beal_pst_count_lem - m0) (Sys.time() -. t0)
      (!beal_pst_time_lem -. tl0) (!beal_pst_time_leaf -. tf0)
      (!beal_pst_time_dead -. td0);;

(* the exponents of the searches: 4 and the odd primes, from lo to hi        *)

let beal_pst_exps lo hi =
  filter (fun e -> lo <= e && e <= hi && (e = 4 || (e > 2 && beal_pst_is_prime e)))
         (0 -- hi);;

(* ------------------------------------------------------------------------- *)
(* From the rectangles in beal_pst_rects to the propositions of              *)
(* Beal/beal_pair_rectangles.ml: the case analysis over the reduced          *)
(* exponents from 4 to 103 (BEAL_PS_CASES, BEAL_PAIR_MEM_EXPS).              *)
(* ------------------------------------------------------------------------- *)

let beal_pst_explist =
  [4;5;7;11;13;17;19;23;29;31;37;41;43;47;53;59;61;67;71;73;
   79;83;89;97;101;103];;

(* |- !e. MEM e [4;...;103] ==> body[e/v], from theorems for the 26 cases    *)

let beal_pst_cases (v : term) (body : term) (f : int -> term -> thm) =
  let th = BETA_RULE (ISPEC (mk_abs(v,body)) BEAL_PS_CASES) in
  let cjs = conjuncts (rand(concl th)) in
  EQ_MP (SYM th) (end_itlist CONJ (map2 f beal_pst_explist cjs));;

(* |- ant ==> con for the term c = ant ==> con: from a theorem |- con, or    *)
(* because the arithmetic of ant is false                                    *)

let beal_pst_imp_case =
  let sp = beal_pst_sp BEAL_PS_VACUOUS in
  fun (c : term) (tho : thm option) ->
    match tho with
      Some th -> DISCH (lhand c) th
    | None ->
        let eth = NUM_REDUCE_CONV (lhand c) in
        MP (beal_pst_inst sp [lhand c; rand c]) eth;;

let beal_pst_find i j k ybits zbits =
  try Hashtbl.find beal_pst_rects (i,j,k,ybits,zbits) with Not_found ->
    failwith ("beal_pst_find: no rectangle " ^ string_of_int i ^ " " ^
              string_of_int j ^ " " ^ string_of_int k);;

(* |- !i. MEM i L ==> !j. MEM j L ==> !k. MEM k L ==>                        *)
(*      4 <= i /\ i <= j /\ j <= k /\ 5 <= k /\ k <= 73                      *)
(*      ==> beal_pair_rect i j k (2 EXP 74) (2 EXP 74)                       *)

let beal_pst_all_four =
  let i = `i:num` and j = `j:num` and k = `k:num` in
  let body = `4 <= i /\ i <= j /\ j <= k /\ 5 <= k /\ k <= 73
              ==> beal_pair_rect i j k (2 EXP 74) (2 EXP 74)`
  and memtm = `MEM:num->num list->bool`
  and ltm = `[4;5;7;11;13;17;19;23;29;31;37;41;43;47;53;59;61;67;71;73;
              79;83;89;97;101;103]` in
  fun () ->
    let mem v = mk_comb(mk_comb(memtm,v),ltm) in
    let sk = mk_forall(k,mk_imp(mem k,body)) in
    let sj = mk_forall(j,mk_imp(mem j,sk)) in
    beal_pst_cases i sj (fun iv _ ->
      let itm = beal_pst_num iv in
      beal_pst_cases j (vsubst [itm,i] sk) (fun jv _ ->
        let jtm = beal_pst_num jv in
        beal_pst_cases k (vsubst [itm,i; jtm,j] body) (fun kv c ->
          beal_pst_imp_case c
           (if 4 <= iv && iv <= jv && jv <= kv && 5 <= kv && kv <= 73
            then Some (beal_pst_find iv jv kv 74 74) else None))));;

(* |- !j. MEM j L ==> !k. MEM k L ==> 7 <= j /\ j <= k /\ k <= 103           *)
(*      ==> beal_pair_rect 3 j k (2 EXP 102) (2 EXP 102)                     *)

let beal_pst_all_seven =
  let j = `j:num` and k = `k:num` in
  let body = `7 <= j /\ j <= k /\ k <= 103
              ==> beal_pair_rect 3 j k (2 EXP 102) (2 EXP 102)`
  and memtm = `MEM:num->num list->bool`
  and ltm = `[4;5;7;11;13;17;19;23;29;31;37;41;43;47;53;59;61;67;71;73;
              79;83;89;97;101;103]` in
  fun () ->
    let mem v = mk_comb(mk_comb(memtm,v),ltm) in
    let sk = mk_forall(k,mk_imp(mem k,body)) in
    beal_pst_cases j sk (fun jv _ ->
      let jtm = beal_pst_num jv in
      beal_pst_cases k (vsubst [jtm,j] body) (fun kv c ->
        beal_pst_imp_case c
         (if 7 <= jv && jv <= kv && kv <= 103
          then Some (beal_pst_find 3 jv kv 102 102) else None)));;

(* |- !k. MEM k L ==> 7 <= k /\ k <= 103                                     *)
(*      ==> beal_pair_rect 3 5 k (2 EXP ybits) (2 EXP zbits)                 *)

let beal_pst_all_five =
  let k = `k:num` in
  let small = `7 <= k /\ k <= 103
               ==> beal_pair_rect 3 5 k (2 EXP 75) (2 EXP 102)`
  and large = `7 <= k /\ k <= 103
               ==> beal_pair_rect 3 5 k (2 EXP 129) (2 EXP 99)` in
  fun ybits zbits ->
    let body = if ybits = 75 && zbits = 102 then small
               else if ybits = 129 && zbits = 99 then large
               else failwith "beal_pst_all_five" in
    beal_pst_cases k body (fun kv c ->
      beal_pst_imp_case c
       (if 7 <= kv && kv <= 103
        then Some (beal_pst_find 3 5 kv ybits zbits) else None));;

(* ------------------------------------------------------------------------- *)
(* For the files of the searches: the counts and the time of a file, and the *)
(* tactic that proves MEM e [4;...;103] for a reduced exponent e in range.   *)
(* ------------------------------------------------------------------------- *)

let beal_pst_start () =
  (Sys.time(),!beal_pst_count_row,!beal_pst_count_reg,!beal_pst_count_flat,
   !beal_pst_count_leaf,!beal_pst_count_lem);;

let beal_pst_report name (t0,w0,r0,f0,l0,m0) =
  Printf.printf
   "%s: %d rows, %d class splits, %d member splits, %d leaves, %d lemmas, %.1f s"
    name (!beal_pst_count_row - w0) (!beal_pst_count_reg - r0)
    (!beal_pst_count_flat - f0) (!beal_pst_count_leaf - l0)
    (!beal_pst_count_lem - m0) (Sys.time() -. t0);
  Printf.printf ", heap %d MB\n%!"
    ((Gc.quick_stat()).Gc.top_heap_words / 131072);;

let (BEAL_PST_MEM_TAC : tactic) =
  REWRITE_TAC[GSYM BEAL_PAIR_MEM_EXPS] THEN ASM_REWRITE_TAC[] THEN
  ASM_ARITH_TAC;;

(* ------------------------------------------------------------------------- *)
(* A search cut into several files: the rows z1 <= z < z2 of an exponent k   *)
(* give |- beal_ps_rng (beal_ps_row n k R) z1 z2 (stored in                  *)
(* beal_pst_ranges); the pieces are joined into a rectangle at the end.      *)
(* ------------------------------------------------------------------------- *)

let beal_pst_ranges : (bool * int * int * int * int,thm) Hashtbl.t =
  Hashtbl.create 100;;

(* |- beal_ps_rng (beal_ps_row n k R) z1 z2 *)

let beal_pst_range =
  let z_sp = beal_pst_sp BEAL_PS_RNG_0
  and s_sp = beal_pst_sp BEAL_PS_RNG_SUC
  and intro_sp = beal_pst_sp BEAL_PS_ROW_INTRO in
  fun job k z1 z2 ->
    let kd = job.jkind in
    let args = [beal_pst_num job.jn; beal_pst_num k; kd.krtm] in
    let rowpred = list_mk_comb(beal_pst_row_c,args) in
    let z1tm = beal_pst_num z1 in
    let th = ref (beal_pst_inst z_sp [rowpred; z1tm]) in
    for z = z1 to z2 - 1 do
      let rth = MP (beal_pst_inst intro_sp (args @ [beal_pst_num z]))
                   (beal_pst_prove_row job k z) in
      th := MP (MP (MP (beal_pst_inst s_sp
                  [rowpred; z1tm; beal_pst_num z; beal_pst_num (z + 1)])
                (beal_pst_suc z)) (!th)) rth
    done;
    Hashtbl.replace beal_pst_ranges (kd.ksum,kd.kj,k,z1,z2) (!th);
    !th;;

(* |- pbeal_sv_upto (beal_ps_row n k R) nz from the ranges stored, which     *)
(* must cover 1 <= z < nz in consecutive pieces starting at the given cuts   *)

let beal_pst_join_ranges =
  let join_sp = beal_pst_sp BEAL_PS_RNG_JOIN
  and upto_sp = beal_pst_sp BEAL_PS_RNG_UPTO
  and zero_sp = beal_pst_sp BEAL_PS_ROW_ZERO in
  fun kd n k (cuts : int list) ->
    let args = [beal_pst_num n; beal_pst_num k; kd.krtm] in
    let rowpred = list_mk_comb(beal_pst_row_c,args) in
    let rec pieces l = match l with
        a::(b::_ as rest) ->
          (try Hashtbl.find beal_pst_ranges (kd.ksum,kd.kj,k,a,b)
           with Not_found -> failwith
             ("beal_pst_join_ranges: no range " ^ string_of_int a ^ " " ^
              string_of_int b)) :: pieces rest
      | _ -> [] in
    let ths = pieces cuts in
    let nz = last cuts in
    let rec join l (a : int) (acc : thm) (b : int) = match l with
        [] -> acc
      | (th,c)::rest ->
          join rest a
            (MP (MP (beal_pst_inst join_sp
                 [rowpred; beal_pst_num a; beal_pst_num b; beal_pst_num c])
               acc) th) c in
    let ends = tl cuts in
    let all = join (tl (zip ths ends)) (hd cuts) (hd ths) (hd ends) in
    (if hd cuts <> 1 then failwith "beal_pst_join_ranges: start");
    MP (MP (beal_pst_inst upto_sp [rowpred; beal_pst_num nz])
           (beal_pst_inst zero_sp args)) all;;

(* the rectangle beal_pair_rect i j k (2 EXP ybits) (2 EXP zbits) from the   *)
(* two statements (the second is None for even j); stored in beal_pst_rects  *)

let beal_pst_rect_of_stmts =
  let rect_sp = beal_pst_sp BEAL_PS_RECT in
  let two = beal_pst_num 2 in
  fun i j k ybits zbits n nz (thd : thm) (thso : thm option) ->
    let ytm = beal_pst_mk2 beal_pst_exp_tm two (beal_pst_num ybits)
    and ztm = beal_pst_mk2 beal_pst_exp_tm two (beal_pst_num zbits) in
    let th0 = beal_pst_inst rect_sp
       [beal_pst_num i; beal_pst_num j; beal_pst_num k; ytm; ztm;
        beal_pst_num n; beal_pst_num nz] in
    let th1 = MP th0 (beal_pst_red (lhand(concl th0))) in
    let th2 = MP th1 (beal_pst_red (lhand(concl th1))) in
    let th3 = MP th2 thd in
    let otm = lhand(concl th3) in
    let ths =
      match thso with
        Some th -> DISCH (lhand otm) th
      | None ->
          prove(otm,CONV_TAC(LAND_CONV NUM_REDUCE_CONV) THEN REWRITE_TAC[]) in
    let th = MP th3 ths in
    (if hyp th <> [] then failwith "beal_pst_rect_of_stmts: hypotheses");
    Hashtbl.replace beal_pst_rects (i,j,k,ybits,zbits) th; th;;

(* ------------------------------------------------------------------------- *)
(* The large rectangle (the theorem BEAL_PAIR_SEARCH_FIVE_LARGE of           *)
(* Beal/beal_pair_search_five_large.ml): exponents (3,5,k), y^5 < 2^129,     *)
(* z^k < 2^99.                                                               *)
(* The levels are fixed by hand: the residues modulo 2, 4, 8, 9, 27, 7, 49,  *)
(* 13, 169, 19 and 361 give the classes modulo 31122 and their refinements;  *)
(* these are split modulo 31 and then into members with the kills of 61.     *)
(* The rows of k = 7 are cut into twelve pieces.                             *)
(* ------------------------------------------------------------------------- *)

let beal_pst_large_n = beal_pst_bound 5 129;;
let beal_pst_large_nz k = beal_pst_bound k 99;;

let beal_pst_large_levels =
  [(2,2,2,true); (2,4,4,false); (2,8,8,false); (9,9,9,false); (3,27,27,false);
   (7,7,7,false); (7,49,49,false); (13,13,13,false); (13,169,169,false);
   (19,19,19,false); (19,361,361,false); (31,31,31,false); (61,61,61,false)];;

let beal_pst_large_leaves =
  let lv = [7; 13; 19; 31; 61] in
  map (fun q -> (q,q))
      (filter (fun q -> beal_pst_is_prime q && q mod 3 = 1 && not (mem q lv))
              (7 -- 600)) @
  map (fun q -> (q,q)) lv @
  [(9,9); (27,27); (8,8); (4,4); (2,2); (49,49); (169,169); (361,361)];;

let beal_pst_large_jobs =
  let memo = ref None in
  fun () ->
    match !memo with
      Some p -> p
    | None ->
        let mk sum =
          beal_pst_make_job (beal_pst_make_kind sum 3 5) beal_pst_large_n
            beal_pst_large_levels beal_pst_large_leaves 12 in
        let mv = !beal_pst_maxvar in
        (beal_pst_maxvar := 4000;
         let p = (mk false,mk true) in
         beal_pst_maxvar := mv; memo := Some p; p);;

(* the cuts of the rows of k = 7: 1 = c0 < c1 < ... < c12 = nz *)

let beal_pst_large_cuts =
  let nz = beal_pst_large_nz 7 in
  map (fun i -> if i = 12 then nz else 1 + i * ((nz - 1) / 12)) (0 -- 12);;

(* the piece number i (from 1 to 12) of the rows of k = 7, both relations *)

let beal_pst_large_piece i =
  let (jd,js) = beal_pst_large_jobs () in
  let z1 = el (i - 1) beal_pst_large_cuts and z2 = el i beal_pst_large_cuts in
  ignore (beal_pst_range jd 7 z1 z2);
  ignore (beal_pst_range js 7 z1 z2);;

(* the rectangle of k = 7 from the twelve pieces *)

let beal_pst_large_seven () =
  let (jd,js) = beal_pst_large_jobs () in
  let n = beal_pst_large_n and nz = beal_pst_large_nz 7 in
  let thd = beal_pst_join_ranges jd.jkind n 7 beal_pst_large_cuts
  and ths = beal_pst_join_ranges js.jkind n 7 beal_pst_large_cuts in
  beal_pst_rect_of_stmts 3 5 7 129 99 n nz thd (Some ths);;

(* the rectangles of the other exponents *)

let beal_pst_large_rest () =
  let (jd,js) = beal_pst_large_jobs () in
  let n = beal_pst_large_n in
  List.iter (fun k ->
    let nz = beal_pst_large_nz k in
    let thd = beal_pst_stmt jd k nz in
    let ths = beal_pst_stmt js k nz in
    ignore (beal_pst_rect_of_stmts 3 5 k 129 99 n nz thd (Some ths)))
    (beal_pst_exps 11 103);;
