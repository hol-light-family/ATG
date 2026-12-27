(* ========================================================================= *)
(* A sieve by residue classes over an initial segment of the naturals:       *)
(* definitions, lemmas and the OCaml functions that build the proofs.        *)
(*                                                                           *)
(* The part of the finite check of Beal/beal_twocubes_sieve.ml that does     *)
(* not depend on the statement that is sieved:                               *)
(*                                                                           *)
(* - A statement !k. k <= K ==> Q k is proved from kills                     *)
(*   beal_twocubes_sieve_kill p s Q (Q holds for all k with k MOD p = s) by  *)
(*   a tree of residue classes beal_twocubes_sieve_cls K M c Q (Q holds for  *)
(*   all k <= K with k MOD M = c): a class is split into the classes modulo  *)
(*   M * q (BEAL_TWOCUBES_SIEVE_SPLIT), is dead by a kill modulo a divisor   *)
(*   of M (BEAL_TWOCUBES_SIEVE_DEAD), or is reduced to its members c + M * j *)
(*   (BEAL_TWOCUBES_SIEVE_MEMBERS), each of which is dead by a kill          *)
(*   (BEAL_TWOCUBES_SIEVE_LEAF). The members are never added up: the lemmas  *)
(*   about them are theorems in the variable c.                              *)
(* - Residues of numerals along their binary digits                          *)
(*   (BEAL_TWOCUBES_SIEVE_RES_BIT0, _RES_BIT1), sums, products and powers    *)
(*   modulo m of numerals (BEAL_TWOCUBES_SIEVE_MODADD, _MODADD_LT,           *)
(*   _MODADD_GE, _MODMUL, _POW_1, _POW_EVEN, _POW_ODD).                      *)
(* - The OCaml functions: a pool of numerals (equal small numerals are the   *)
(*   same object), the arithmetic facts above on numerals (beal_tcs_res,     *)
(*   beal_tcs_modadd, beal_tcs_modmul, beal_tcs_pow), the lemmas of a tree   *)
(*   for given moduli and levels, made on demand and kept (beal_tcs_split,   *)
(*   beal_tcs_deadl, beal_tcs_memb, beal_tcs_leafl), and the proof of a row  *)
(*   (beal_tcs_tree): ordinary OCaml finds a kill for every dead class and   *)
(*   every member of a surviving class and writes the shape of the tree on   *)
(*   a tape (beal_tcs_pass1); the proof assumes the kills used as one        *)
(*   conjunction of facts about the free predicate variable Q and replays    *)
(*   the tree with MP and CONJ (beal_tcs_pass2). The caller instantiates Q   *)
(*   and proves the facts.                                                   *)
(*                                                                           *)
(* All lemmas about classes and members are theorems in the variable Q, so   *)
(* that they are shared by all rows with the same range and moduli.          *)
(*                                                                           *)
(* Names: constants beal_twocubes_sieve_..., theorems                        *)
(* BEAL_TWOCUBES_SIEVE_..., OCaml values beal_tcs_....                       *)
(* Used in Beal/beal_twocubes_sieve.ml.                                      *)
(* Priority: num.                                                            *)
(* ========================================================================= *)

needs "Beal/pbeal_prelude.ml";;

prioritize_real();;
prioritize_num();;

(* ------------------------------------------------------------------------- *)
(* The sieve: definitions.                                                   *)
(* ------------------------------------------------------------------------- *)

let beal_twocubes_sieve_kill = new_definition
 `beal_twocubes_sieve_kill (p:num) (s:num) (Q:num->bool) <=>
        !k. k MOD p = s ==> Q k`;;

let beal_twocubes_sieve_cls = new_definition
 `beal_twocubes_sieve_cls (N:num) (M:num) (c:num) (Q:num->bool) <=>
        !k. k <= N /\ k MOD M = c ==> Q k`;;

let beal_twocubes_sieve_upto = new_definition
 `beal_twocubes_sieve_upto (P:num->bool) (n:num) <=> !j. j < n ==> P j`;;

let beal_twocubes_sieve_memj = new_definition
 `beal_twocubes_sieve_memj (Q:num->bool) (c:num) (M:num) (j:num) <=>
        Q (c + M * j)`;;

let beal_twocubes_sieve_clsj = new_definition
 `beal_twocubes_sieve_clsj (N:num) (M':num) (c:num) (M:num) (Q:num->bool)
                           (j:num) <=>
        beal_twocubes_sieve_cls N M' (c + M * j) Q`;;

(* ------------------------------------------------------------------------- *)
(* Chains over an initial segment; the tree of residue classes.              *)
(* ------------------------------------------------------------------------- *)

let BEAL_TWOCUBES_SIEVE_UPTO_0 = prove
 (`!P. beal_twocubes_sieve_upto P 0`,
  REWRITE_TAC[beal_twocubes_sieve_upto; LT]);;

let BEAL_TWOCUBES_SIEVE_UPTO_SUC = prove
 (`!P k k'. SUC k = k' ==> beal_twocubes_sieve_upto P k ==> P k
            ==> beal_twocubes_sieve_upto P k'`,
  ASM_SMT_TAC[beal_twocubes_sieve_upto]);;

let BEAL_TWOCUBES_SIEVE_ROOT = prove
 (`!N Q. beal_twocubes_sieve_cls N 1 0 Q ==> !k. k <= N ==> Q k`,
  REWRITE_TAC[beal_twocubes_sieve_cls; MOD_1] THEN MESON_TAC[]);;

let BEAL_TWOCUBES_SIEVE_SPLIT = prove
 (`!N M q M' c Q.
        ~(q = 0) ==> M * q = M'
        ==> beal_twocubes_sieve_upto (beal_twocubes_sieve_clsj N M' c M Q) q
        ==> beal_twocubes_sieve_cls N M c Q`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  REWRITE_TAC[beal_twocubes_sieve_upto; beal_twocubes_sieve_clsj;
              beal_twocubes_sieve_cls] THEN
  ASM_SMT_TAC[MOD_MULT_MOD]);;

let BEAL_TWOCUBES_SIEVE_CHILD = prove
 (`!N M' c M Q j t c'.
        M * j = t ==> c + t = c' ==> beal_twocubes_sieve_cls N M' c' Q
        ==> beal_twocubes_sieve_clsj N M' c M Q j`,
  ASM_SMT_TAC[beal_twocubes_sieve_clsj]);;

let BEAL_TWOCUBES_SIEVE_DEAD = prove
 (`!N M c p t s Q.
        p * t = M ==> c MOD p = s ==> beal_twocubes_sieve_kill p s Q
        ==> beal_twocubes_sieve_cls N M c Q`,
  ASM_SMT_TAC[beal_twocubes_sieve_kill; beal_twocubes_sieve_cls; MOD_MOD]);;

let BEAL_TWOCUBES_SIEVE_MEMBERS = prove
 (`!N M c l Q.
        N < c + M * l
        ==> beal_twocubes_sieve_upto (beal_twocubes_sieve_memj Q c M) l
        ==> beal_twocubes_sieve_cls N M c Q`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  REWRITE_TAC[beal_twocubes_sieve_upto; beal_twocubes_sieve_memj;
              beal_twocubes_sieve_cls] THEN
  DISCH_TAC THEN X_GEN_TAC `k:num` THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `k DIV M`) THEN
  MP_TAC(SPECL [`k:num`; `M:num`] (CONJUNCT1 DIVISION_SIMP)) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN `c + M * k DIV M = k` SUBST1_TAC THENL
   [ASM_ARITH_TAC; ALL_TAC] THEN
  DISCH_THEN MATCH_MP_TAC THEN
  REWRITE_TAC[GSYM NOT_LE] THEN DISCH_TAC THEN
  SUBGOAL_THEN `M * l <= M * k DIV M` MP_TAC THENL
   [ASM_REWRITE_TAC[LE_MULT_LCANCEL]; ASM_ARITH_TAC]);;

let BEAL_TWOCUBES_SIEVE_THRESH = prove
 (`!N M l t c. N < t + M * l ==> t <= c ==> N < c + M * l`,
  ARITH_TAC);;

let BEAL_TWOCUBES_SIEVE_MEMJ = prove
 (`!Q c M j. Q (c + M * j) ==> beal_twocubes_sieve_memj Q c M j`,
  REWRITE_TAC[beal_twocubes_sieve_memj]);;

let BEAL_TWOCUBES_SIEVE_LEAF = prove
 (`!p M j b a s c Q.
        (M * j) MOD p = b ==> (a + b) MOD p = s ==> c MOD p = a
        ==> beal_twocubes_sieve_kill p s Q ==> Q (c + M * j)`,
  ASM_SMT_TAC[beal_twocubes_sieve_kill; MOD_ADD_MOD]);;

(* ------------------------------------------------------------------------- *)
(* Residues of numerals along their binary digits, sums, products, powers.   *)
(* ------------------------------------------------------------------------- *)

let BEAL_TWOCUBES_SIEVE_RES_ZERO = prove
 (`!m. _0 MOD m = 0`,
  GEN_TAC THEN MP_TAC(SPEC `m:num` MOD_0) THEN REWRITE_TAC[NUMERAL]);;

let BEAL_TWOCUBES_SIEVE_RES_BIT0 = prove
 (`!m w w0 n. (w + w) MOD m = w0 ==> n MOD m = w ==> BIT0 n MOD m = w0`,
  ASM_SMT_TAC[BIT0; MOD_ADD_MOD]);;

let BEAL_TWOCUBES_SIEVE_RES_BIT1 = prove
 (`!m w w0 w1 n.
        (w + w) MOD m = w0 ==> (w0 + 1) MOD m = w1 ==> n MOD m = w
        ==> BIT1 n MOD m = w1`,
  REPEAT GEN_TAC THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  SUBGOAL_THEN `BIT1 n = (n + n) + 1` SUBST1_TAC THENL
   [GEN_REWRITE_TAC LAND_CONV [BIT1] THEN REWRITE_TAC[ADD1]; ALL_TAC] THEN
  ASM_SMT_TAC[MOD_ADD_MOD; MOD_MOD_REFL]);;

let BEAL_TWOCUBES_SIEVE_RES_NUMERAL = prove
 (`!n m w. n MOD m = w ==> NUMERAL n MOD m = w`,
  REWRITE_TAC[NUMERAL]);;

let BEAL_TWOCUBES_SIEVE_MODADD_LT = prove
 (`!a b c m. a + b = c ==> c < m ==> (a + b) MOD m = c`,
  REPEAT GEN_TAC THEN DISCH_THEN SUBST1_TAC THEN SIMP_TAC[MOD_LT]);;

let BEAL_TWOCUBES_SIEVE_MODADD_GE = prove
 (`!a b c m s. a + b = s ==> m + c = s ==> c < m ==> (a + b) MOD m = c`,
  REPEAT GEN_TAC THEN DISCH_THEN SUBST1_TAC THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN DISCH_TAC THEN
  MATCH_MP_TAC MOD_UNIQ THEN EXISTS_TAC `1` THEN ASM_REWRITE_TAC[] THEN
  ARITH_TAC);;

let BEAL_TWOCUBES_SIEVE_MODADD = prove
 (`!a b c m s. a + b = s ==> s MOD m = c ==> (a + b) MOD m = c`,
  REPEAT GEN_TAC THEN DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[]);;

let BEAL_TWOCUBES_SIEVE_MODMUL = prove
 (`!a b c m s. a * b = s ==> s MOD m = c ==> (a * b) MOD m = c`,
  REPEAT GEN_TAC THEN DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[]);;

let BEAL_TWOCUBES_SIEVE_POW_1 = prove
 (`!w m. w MOD m = w ==> w EXP 1 MOD m = w`,
  REWRITE_TAC[EXP_1]);;

let BEAL_TWOCUBES_SIEVE_POW_EVEN = prove
 (`!w f e m u t. f + f = e ==> w EXP f MOD m = u ==> (u * u) MOD m = t
                 ==> w EXP e MOD m = t`,
  ASM_SMT_TAC[EXP_ADD; MOD_MULT_MOD2]);;

let BEAL_TWOCUBES_SIEVE_POW_ODD = prove
 (`!w f e m u v t.
        SUC(f + f) = e ==> w EXP f MOD m = u ==> (u * u) MOD m = v
        ==> (v * w) MOD m = t ==> w EXP e MOD m = t`,
  ASM_SMT_TAC[EXP; EXP_ADD; MOD_MULT_LMOD]);;

(* ------------------------------------------------------------------------- *)
(* The OCaml side: integer helpers.                                          *)
(* ------------------------------------------------------------------------- *)

let rec beal_tcs_powmod b e m =
  if e = 0 then 1 mod m else
  let h = beal_tcs_powmod b (e / 2) m in
  let h2 = (h * h) mod m in
  if e mod 2 = 1 then (h2 * (b mod m)) mod m else h2;;

let beal_tcs_isqrt x =
  let rec bs lo hi = if hi - lo <= 1 then lo else
    let mid = (lo + hi) / 2 in
    if mid * mid <= x then bs mid hi else bs lo mid in
  bs 0 (1 lsl 30);;

(* ------------------------------------------------------------------------- *)
(* Terms: a pool of numerals, so that equal small numerals are one object.   *)
(* ------------------------------------------------------------------------- *)

let beal_tcs_poolsize = 65536;;
let beal_tcs_bit0_c = `BIT0` and beal_tcs_bit1_c = `BIT1`
and beal_tcs_zero_c = `_0` and beal_tcs_numeral_c = `NUMERAL`;;
let beal_tcs_bits = Array.make beal_tcs_poolsize beal_tcs_zero_c;;
let beal_tcs_nums =
  Array.make beal_tcs_poolsize (mk_comb(beal_tcs_numeral_c,beal_tcs_zero_c));;

for x = 1 to beal_tcs_poolsize - 1 do
  beal_tcs_bits.(x) <-
    mk_comb((if x land 1 = 1 then beal_tcs_bit1_c else beal_tcs_bit0_c),
            beal_tcs_bits.(x lsr 1));
  beal_tcs_nums.(x) <- mk_comb(beal_tcs_numeral_c,beal_tcs_bits.(x))
done;;

let rec beal_tcs_bitsof x =
  if x < beal_tcs_poolsize then beal_tcs_bits.(x) else
  mk_comb((if x land 1 = 1 then beal_tcs_bit1_c else beal_tcs_bit0_c),
          beal_tcs_bitsof (x lsr 1));;

let beal_tcs_num x =
  if x < beal_tcs_poolsize then beal_tcs_nums.(x)
  else mk_comb(beal_tcs_numeral_c,beal_tcs_bitsof x);;

let beal_tcs_exp_tm = `(EXP):num->num->num`
and beal_tcs_mod_tm = `(MOD):num->num->num`
and beal_tcs_add_tm = `(+):num->num->num`
and beal_tcs_mul_tm = `( * ):num->num->num`
and beal_tcs_lt_tm = `(<):num->num->bool`
and beal_tcs_le_tm = `(<=):num->num->bool`
and beal_tcs_suc_tm = `SUC`;;

let beal_tcs_qv = `Q:num->bool` and beal_tcs_cv = `c:num`
and beal_tcs_nv = `n:num`;;

let beal_tcs_kill_c = `beal_twocubes_sieve_kill`
and beal_tcs_cls_c = `beal_twocubes_sieve_cls`
and beal_tcs_clsj_c = `beal_twocubes_sieve_clsj`
and beal_tcs_memj_c = `beal_twocubes_sieve_memj`;;

(* the conjunction constant as the rule CONJ produces it *)

let beal_tcs_and = rator(rator(concl(CONJ TRUTH TRUTH)));;

let beal_tcs_mk_conj (a : term array) =
  let k = Array.length a in
  let acc = ref a.(k - 1) in
  for i = k - 2 downto 0 do
    acc := mk_comb(mk_comb(beal_tcs_and,a.(i)),!acc)
  done;
  !acc;;

let beal_tcs_conjuncts th k =
  let a = Array.make k th in
  let cur = ref th in
  for i = 0 to k - 2 do
    a.(i) <- CONJUNCT1 (!cur); cur := CONJUNCT2 (!cur)
  done;
  a.(k - 1) <- !cur; a;;

let beal_tcs_conj (a : thm array) =
  let k = Array.length a in
  let acc = ref a.(k - 1) in
  for i = k - 2 downto 0 do acc := CONJ a.(i) (!acc) done;
  !acc;;

(* the same theorem with the given (alpha-equivalent) term as conclusion *)

let beal_tcs_reshare tm th = EQ_MP (REFL tm) th;;

(* a lemma with its quantifiers stripped, and its variables *)

let beal_tcs_sp th =
  let vs,_ = strip_forall(concl th) in (vs,SPECL vs th);;

let beal_tcs_inst (vs,th) tms =
  let rec zp ts vs = match ts with
      [] -> []
    | t::ts' -> (t,hd vs) :: zp ts' (tl vs) in
  INST (zp tms vs) th;;

let beal_tcs_dummy = TRUTH;;

(* ------------------------------------------------------------------------- *)
(* Small arithmetic facts on numerals.                                       *)
(* ------------------------------------------------------------------------- *)

let beal_tcs_lt a b =
  EQT_ELIM(NUM_LT_CONV(mk_binop beal_tcs_lt_tm (beal_tcs_num a)
                                               (beal_tcs_num b)));;
let beal_tcs_le a b =
  EQT_ELIM(NUM_LE_CONV(mk_binop beal_tcs_le_tm (beal_tcs_num a)
                                               (beal_tcs_num b)));;
let beal_tcs_add a b =
  NUM_ADD_CONV(mk_binop beal_tcs_add_tm (beal_tcs_num a) (beal_tcs_num b));;
let beal_tcs_neq a b =
  EQF_ELIM(NUM_EQ_CONV(mk_eq(beal_tcs_num a,beal_tcs_num b)));;

let beal_tcs_mult =
  let memo : (int * int,thm) Hashtbl.t = Hashtbl.create 5000 in
  fun a b -> try Hashtbl.find memo (a,b) with Not_found ->
    (let th = NUM_MULT_CONV(mk_binop beal_tcs_mul_tm (beal_tcs_num a)
                                                     (beal_tcs_num b)) in
     Hashtbl.add memo (a,b) th; th);;

let beal_tcs_suc =
  let memo = Array.make 4096 beal_tcs_dummy in
  fun k ->
    if k < 4096 && memo.(k) != beal_tcs_dummy then memo.(k) else
    let th = NUM_SUC_CONV(mk_comb(beal_tcs_suc_tm,beal_tcs_num k)) in
    (if k < 4096 then memo.(k) <- th); th;;

(* |- (a + b) MOD m = c for a, b < m, by comparison with m (used for the    *)
(* steps of the residues of numerals below)                                  *)

let beal_tcs_modadd0 =
  let lt_sp = beal_tcs_sp BEAL_TWOCUBES_SIEVE_MODADD_LT
  and ge_sp = beal_tcs_sp BEAL_TWOCUBES_SIEVE_MODADD_GE in
  fun m a b ->
    let s = a + b in
    if s < m then
      MP (MP (beal_tcs_inst lt_sp
               [beal_tcs_num a; beal_tcs_num b; beal_tcs_num s;
                beal_tcs_num m])
             (beal_tcs_add a b)) (beal_tcs_lt s m)
    else
      let c = s - m in
      MP (MP (MP (beal_tcs_inst ge_sp
                   [beal_tcs_num a; beal_tcs_num b; beal_tcs_num c;
                    beal_tcs_num m; beal_tcs_num s])
                 (beal_tcs_add a b)) (beal_tcs_add m c)) (beal_tcs_lt c m);;

(* ------------------------------------------------------------------------- *)
(* The registry of moduli and the data kept for each of them.                *)
(* ------------------------------------------------------------------------- *)

let beal_tcs_maxmod = 256;;
let beal_tcs_modtab : (int,int) Hashtbl.t = Hashtbl.create 500;;
let beal_tcs_modval = Array.make beal_tcs_maxmod 0;;
let beal_tcs_nmod = ref 0;;
let beal_tcs_ressize = 65536;;

let beal_tcs_step0 : thm array array = Array.make beal_tcs_maxmod [||];;
let beal_tcs_step1 : thm array array = Array.make beal_tcs_maxmod [||];;
let beal_tcs_resmemo : thm array array = Array.make beal_tcs_maxmod [||];;
let beal_tcs_restmemo : thm array array = Array.make beal_tcs_maxmod [||];;
let beal_tcs_facttm : term array array = Array.make beal_tcs_maxmod [||];;

let beal_tcs_modix m =
  try Hashtbl.find beal_tcs_modtab m with Not_found ->
    let i = !beal_tcs_nmod in
    if i >= beal_tcs_maxmod then failwith "beal_tcs_modix: too many moduli"
    else
    (Hashtbl.add beal_tcs_modtab m i; beal_tcs_modval.(i) <- m;
     beal_tcs_nmod := i + 1;
     beal_tcs_step0.(i) <- Array.make m beal_tcs_dummy;
     beal_tcs_step1.(i) <- Array.make m beal_tcs_dummy;
     beal_tcs_facttm.(i) <- Array.init m (fun s ->
        mk_comb(mk_comb(mk_comb(beal_tcs_kill_c,beal_tcs_num m),
                        beal_tcs_num s),beal_tcs_qv));
     i);;

(* ------------------------------------------------------------------------- *)
(* Residues of numerals: |- bits MOD m = w, along the bits of the numeral.   *)
(* ------------------------------------------------------------------------- *)

let beal_tcs_getstep0 =
  let sp = beal_tcs_sp BEAL_TWOCUBES_SIEVE_RES_BIT0 in
  fun mi w ->
    let a = beal_tcs_step0.(mi) in
    if a.(w) != beal_tcs_dummy then a.(w) else
    let m = beal_tcs_modval.(mi) in
    let w0 = (w + w) mod m in
    let th = MP (beal_tcs_inst sp
                  [beal_tcs_num m; beal_tcs_num w; beal_tcs_num w0])
                (beal_tcs_modadd0 m w w) in
    (a.(w) <- th; th);;

let beal_tcs_getstep1 =
  let sp = beal_tcs_sp BEAL_TWOCUBES_SIEVE_RES_BIT1 in
  fun mi w ->
    let a = beal_tcs_step1.(mi) in
    if a.(w) != beal_tcs_dummy then a.(w) else
    let m = beal_tcs_modval.(mi) in
    let w0 = (w + w) mod m in
    let w1 = (w0 + 1) mod m in
    let th = MP (MP (beal_tcs_inst sp
                      [beal_tcs_num m; beal_tcs_num w; beal_tcs_num w0;
                       beal_tcs_num w1])
                    (beal_tcs_modadd0 m w w)) (beal_tcs_modadd0 m w0 1) in
    (a.(w) <- th; th);;

let beal_tcs_res =
  let zsp = beal_tcs_sp BEAL_TWOCUBES_SIEVE_RES_ZERO in
  let rec res mi x =
    (if Array.length beal_tcs_resmemo.(mi) = 0 then
       beal_tcs_resmemo.(mi) <- Array.make beal_tcs_ressize beal_tcs_dummy);
    let memo = beal_tcs_resmemo.(mi) in
    if x < beal_tcs_ressize && memo.(x) != beal_tcs_dummy then memo.(x) else
    let m = beal_tcs_modval.(mi) in
    let th =
      if x = 0 then beal_tcs_inst zsp [beal_tcs_num m] else
      let p = x lsr 1 in
      let thp = res mi p in
      let w = p mod m in
      let step = if x land 1 = 0 then beal_tcs_getstep0 mi w
                 else beal_tcs_getstep1 mi w in
      MP (INST [beal_tcs_bitsof p,beal_tcs_nv] step) thp in
    (if x < beal_tcs_ressize then memo.(x) <- th);
    th in
  res;;

(* |- NUMERAL bits MOD m = w *)

let beal_tcs_rest =
  let sp = beal_tcs_sp BEAL_TWOCUBES_SIEVE_RES_NUMERAL in
  fun mi x ->
    (if Array.length beal_tcs_restmemo.(mi) = 0 then
       beal_tcs_restmemo.(mi) <- Array.make beal_tcs_ressize beal_tcs_dummy);
    let memo = beal_tcs_restmemo.(mi) in
    if x < beal_tcs_ressize && memo.(x) != beal_tcs_dummy then memo.(x) else
    let m = beal_tcs_modval.(mi) in
    let th = MP (beal_tcs_inst sp
                  [beal_tcs_bitsof x; beal_tcs_num m; beal_tcs_num (x mod m)])
                (beal_tcs_res mi x) in
    (if x < beal_tcs_ressize then memo.(x) <- th);
    th;;

(* |- (a + b) MOD m = c *)

let beal_tcs_modadd =
  let sp = beal_tcs_sp BEAL_TWOCUBES_SIEVE_MODADD in
  fun mi a b ->
    let m = beal_tcs_modval.(mi) in
    let s = a + b in
    MP (MP (beal_tcs_inst sp
             [beal_tcs_num a; beal_tcs_num b; beal_tcs_num (s mod m);
              beal_tcs_num m; beal_tcs_num s])
           (beal_tcs_add a b)) (beal_tcs_rest mi s);;

(* |- (a * b) MOD m = c *)

let beal_tcs_modmul =
  let sp = beal_tcs_sp BEAL_TWOCUBES_SIEVE_MODMUL in
  fun mi a b ->
    let m = beal_tcs_modval.(mi) in
    let s = a * b in
    MP (MP (beal_tcs_inst sp
             [beal_tcs_num a; beal_tcs_num b; beal_tcs_num (s mod m);
              beal_tcs_num m; beal_tcs_num s])
           (beal_tcs_mult a b)) (beal_tcs_rest mi s);;

(* |- w EXP e MOD m = t for w < m and e > 0 *)

let beal_tcs_pow =
  let memo : (int * int * int,thm) Hashtbl.t = Hashtbl.create 20000 in
  let one_sp = beal_tcs_sp BEAL_TWOCUBES_SIEVE_POW_1
  and even_sp = beal_tcs_sp BEAL_TWOCUBES_SIEVE_POW_EVEN
  and odd_sp = beal_tcs_sp BEAL_TWOCUBES_SIEVE_POW_ODD in
  let sucmemo : (int,thm) Hashtbl.t = Hashtbl.create 100 in
  let sucdbl f =
    try Hashtbl.find sucmemo f with Not_found ->
    (let ft = beal_tcs_num f in
     let th = NUM_REDUCE_CONV(mk_comb(beal_tcs_suc_tm,
                 mk_binop beal_tcs_add_tm ft ft)) in
     Hashtbl.add sucmemo f th; th) in
  let rec pow mi e w =
    try Hashtbl.find memo (mi,e,w) with Not_found ->
    let m = beal_tcs_modval.(mi) in
    let t = beal_tcs_powmod w e m in
    let th =
      if e = 1 then
        MP (beal_tcs_inst one_sp [beal_tcs_num w; beal_tcs_num m])
           (beal_tcs_rest mi w)
      else
        let f = e / 2 in
        let thf = pow mi f w in
        let u = beal_tcs_powmod w f m in
        let v = (u * u) mod m in
        if e mod 2 = 0 then
          MP (MP (MP (beal_tcs_inst even_sp
                 [beal_tcs_num w; beal_tcs_num f; beal_tcs_num e;
                  beal_tcs_num m; beal_tcs_num u; beal_tcs_num t])
               (beal_tcs_add f f)) thf) (beal_tcs_modmul mi u u)
        else
          MP (MP (MP (MP (beal_tcs_inst odd_sp
                 [beal_tcs_num w; beal_tcs_num f; beal_tcs_num e;
                  beal_tcs_num m; beal_tcs_num u; beal_tcs_num v;
                  beal_tcs_num t])
               (sucdbl f)) thf) (beal_tcs_modmul mi u u))
             (beal_tcs_modmul mi v w) in
    (Hashtbl.add memo (mi,e,w) th; th) in
  pow;;

(* ------------------------------------------------------------------------- *)
(* Chains: |- beal_twocubes_sieve_upto P n from the theorems |- P k, k < n.  *)
(* ------------------------------------------------------------------------- *)

let beal_tcs_upto =
  let z_sp = beal_tcs_sp BEAL_TWOCUBES_SIEVE_UPTO_0
  and s_sp = beal_tcs_sp BEAL_TWOCUBES_SIEVE_UPTO_SUC in
  fun qpred n (f : int -> thm) ->
    let th = ref (beal_tcs_inst z_sp [qpred]) in
    for k = 0 to n - 1 do
      th := MP (MP (MP (beal_tcs_inst s_sp
                         [qpred; beal_tcs_num k; beal_tcs_num (k + 1)])
                       (beal_tcs_suc k)) (!th)) (f k)
    done;
    !th;;

(* ------------------------------------------------------------------------- *)
(* The tree of residue classes of the candidates 0..k for a list of moduli   *)
(* (primes): the levels (each a modulus of the list), and its lemmas, made   *)
(* on demand. All are theorems in the free predicate variable Q.             *)
(* ------------------------------------------------------------------------- *)

type beal_tcs_xctx = {
  xk : int;                          (* the candidates are 0..xk             *)
  xp : int array;                    (* the moduli                           *)
  xpi : int array;                   (* their indices in the registry        *)
  xlev : int;                        (* the number of levels                 *)
  xli : int array;                   (* level i: its modulus, as an index    *)
  xq : int array;                    (* level i: the modulus                 *)
  xmi : int array;                   (* level i: the registry index          *)
  xmm : int array;                   (* level i: the product of the moduli   *)
  xnode : term array array;          (* level i, class c: cls k M c Q        *)
  xsplit : thm array array;          (* level i, class c: the split lemma    *)
  xdeadl : thm array array;          (* level i, class c: the dead lemma     *)
  xmemb : thm array;                 (* last level, class c: members lemma   *)
  xgen : (int,thm * thm) Hashtbl.t;  (* member count: the generic lemmas     *)
  xleafl : thm array array array;    (* modulus, member j, residue: leaf     *)
  xroot : thm};;

let beal_tcs_make_xctx =
  let root_sp = beal_tcs_sp BEAL_TWOCUBES_SIEVE_ROOT in
  fun (ps : int list) kk (levels : int list) ->
    let xp = Array.of_list ps in
    let xpi = Array.map beal_tcs_modix xp in
    let lev = length levels in
    let xli = Array.make (lev + 1) 0 and xq = Array.make (lev + 1) 1
    and xmi = Array.make (lev + 1) 0 and xmm = Array.make (lev + 1) 1 in
    let rec fill i l = match l with
        [] -> ()
      | li::rest ->
          xli.(i) <- li; xq.(i) <- xp.(li); xmi.(i) <- xpi.(li);
          xmm.(i) <- xmm.(i - 1) * xq.(i);
          (if xmm.(i - 1) > kk then failwith "beal_tcs_make_xctx: bad levels");
          fill (i + 1) rest in
    fill 1 levels;
    (if xmm.(lev) >= beal_tcs_poolsize then
       failwith "beal_tcs_make_xctx: too deep");
    let num = beal_tcs_num in
    let xnode = Array.init (lev + 1) (fun i -> Array.init xmm.(i) (fun c ->
      list_mk_comb(beal_tcs_cls_c,
        [num kk; num xmm.(i); num c; beal_tcs_qv]))) in
    let mk i = Array.make xmm.(i) beal_tcs_dummy in
    { xk = kk; xp = xp; xpi = xpi;
      xlev = lev; xli = xli; xq = xq; xmi = xmi; xmm = xmm;
      xnode = xnode;
      xsplit = Array.init (lev + 1) mk; xdeadl = Array.init (lev + 1) mk;
      xmemb = mk lev; xgen = Hashtbl.create 10;
      xleafl = Array.make (Array.length xp) [||];
      xroot = beal_tcs_inst root_sp [num kk; beal_tcs_qv] };;

(* the number of members of the class c of the last level *)

let beal_tcs_count xc c =
  if c > xc.xk then 0 else (xc.xk - c) / xc.xmm.(xc.xlev) + 1;;

(* |- beal_twocubes_sieve_kill p s Q ==> beal_twocubes_sieve_cls k M c Q *)

let beal_tcs_deadl =
  let sp = beal_tcs_sp BEAL_TWOCUBES_SIEVE_DEAD in
  fun xc i c ->
    let a = xc.xdeadl.(i) in
    if a.(c) != beal_tcs_dummy then a.(c) else
    let p = xc.xq.(i) and mm = xc.xmm.(i) and mi = xc.xmi.(i) in
    let num = beal_tcs_num in
    let th0 = beal_tcs_inst sp
      [num xc.xk; num mm; num c; num p; num (mm / p); num (c mod p);
       beal_tcs_qv] in
    let th = MP (MP th0 (beal_tcs_mult p (mm / p))) (beal_tcs_rest mi c) in
    (a.(c) <- th; th);;

(* |- A_0 /\ ... /\ A_(q-1) ==> beal_twocubes_sieve_cls k M c Q, where A_j   *)
(* is beal_twocubes_sieve_cls k (M * q) (c + M * j) Q with the class number  *)
(* as a numeral                                                              *)

let beal_tcs_split =
  let child_sp = beal_tcs_sp BEAL_TWOCUBES_SIEVE_CHILD
  and split_sp = beal_tcs_sp BEAL_TWOCUBES_SIEVE_SPLIT in
  fun xc i c ->
    let a = xc.xsplit.(i) in
    if a.(c) != beal_tcs_dummy then a.(c) else
    let num = beal_tcs_num and qv = beal_tcs_qv in
    let kk = xc.xk in
    let q = xc.xq.(i + 1) and mm = xc.xmm.(i) and mm' = xc.xmm.(i + 1) in
    let kids = Array.init q (fun j -> xc.xnode.(i + 1).(c + mm * j)) in
    let conjtm = beal_tcs_mk_conj kids in
    let ths = beal_tcs_conjuncts (ASSUME conjtm) q in
    let qpred = list_mk_comb(beal_tcs_clsj_c,
      [num kk; num mm'; num c; num mm; qv]) in
    let f j =
      let t = mm * j in
      MP (MP (MP (beal_tcs_inst child_sp
            [num kk; num mm'; num c; num mm; qv; num j; num t; num (c + t)])
          (beal_tcs_mult mm j)) (beal_tcs_add c t)) ths.(j) in
    let up = beal_tcs_upto qpred q f in
    let th = MP (MP (MP (beal_tcs_inst split_sp
          [num kk; num mm; num q; num mm'; num c; qv])
        (beal_tcs_neq q 0)) (beal_tcs_mult mm q)) up in
    let th' = beal_tcs_reshare (mk_imp(conjtm,xc.xnode.(i).(c)))
                               (DISCH conjtm th) in
    (a.(c) <- th'; th');;

(* For a class of the last level with l members, in the variable c:          *)
(* |- k < c + M * l ==> Q (c + M * 0) /\ ... /\ Q (c + M * (l - 1))          *)
(*    ==> beal_twocubes_sieve_cls k M c Q        (no conjunction if l = 0)   *)
(* and |- t <= c ==> k < c + M * l for the least such t                      *)

let beal_tcs_membgen =
  let memj_sp = beal_tcs_sp BEAL_TWOCUBES_SIEVE_MEMJ
  and memb_sp = beal_tcs_sp BEAL_TWOCUBES_SIEVE_MEMBERS
  and thr_sp = beal_tcs_sp BEAL_TWOCUBES_SIEVE_THRESH in
  fun xc cnt ->
    try Hashtbl.find xc.xgen cnt with Not_found ->
    let num = beal_tcs_num and qv = beal_tcs_qv and cv = beal_tcs_cv in
    let kk = xc.xk and mm = xc.xmm.(xc.xlev) in
    let memtm j = mk_comb(qv,mk_binop beal_tcs_add_tm cv
                    (mk_binop beal_tcs_mul_tm (num mm) (num j))) in
    let th0 = beal_tcs_inst memb_sp [num kk; num mm; cv; num cnt; qv] in
    let side = lhand(concl th0) in
    let qpred = list_mk_comb(beal_tcs_memj_c,[qv; cv; num mm]) in
    let gen =
      if cnt = 0 then
        DISCH side (MP (UNDISCH th0) (beal_tcs_upto qpred 0 (fun j -> TRUTH)))
      else
        let conjtm = beal_tcs_mk_conj (Array.init cnt memtm) in
        let ths = beal_tcs_conjuncts (ASSUME conjtm) cnt in
        let up = beal_tcs_upto qpred cnt (fun j ->
          MP (beal_tcs_inst memj_sp [qv; cv; num mm; num j]) ths.(j)) in
        DISCH side (DISCH conjtm (MP (UNDISCH th0) up)) in
    let thr = max 0 (kk + 1 - mm * cnt) in
    let th1 = beal_tcs_inst thr_sp [num kk; num mm; num cnt; num thr; cv] in
    let thrth = MP th1 (EQT_ELIM(NUM_REDUCE_CONV(lhand(concl th1)))) in
    (Hashtbl.add xc.xgen cnt (gen,thrth); (gen,thrth));;

(* |- Q (c + M * 0) /\ ... /\ Q (c + M * (l - 1))                            *)
(*    ==> beal_twocubes_sieve_cls k M c Q        for a numeral c             *)

let beal_tcs_memb xc c =
  let a = xc.xmemb in
  if a.(c) != beal_tcs_dummy then a.(c) else
  let cnt = beal_tcs_count xc c in
  let (gen,thrth) = beal_tcs_membgen xc cnt in
  let thr = max 0 (xc.xk + 1 - xc.xmm.(xc.xlev) * cnt) in
  let cinst = [beal_tcs_num c,beal_tcs_cv] in
  let th = MP (INST cinst gen) (MP (INST cinst thrth) (beal_tcs_le thr c)) in
  (a.(c) <- th; th);;

(* |- c MOD p = a ==> beal_twocubes_sieve_kill p s Q ==> Q (c + M * j),      *)
(* in the variable c, where s = (a + M * j) MOD p                            *)

let beal_tcs_leafl =
  let sp = beal_tcs_sp BEAL_TWOCUBES_SIEVE_LEAF in
  fun xc li j a ->
    let p = xc.xp.(li) and mi = xc.xpi.(li) in
    (if Array.length xc.xleafl.(li) = 0 then
       xc.xleafl.(li) <- Array.make (beal_tcs_count xc 0) [||]);
    let aj = xc.xleafl.(li) in
    (if Array.length aj.(j) = 0 then aj.(j) <- Array.make p beal_tcs_dummy);
    let aa = aj.(j) in
    if aa.(a) != beal_tcs_dummy then aa.(a) else
    let num = beal_tcs_num in
    let mm = xc.xmm.(xc.xlev) in
    let b = (mm * j) mod p in
    let s = (a + b) mod p in
    let th0 = beal_tcs_inst sp [num p; num mm; num j; num b; num a; num s] in
    let th = MP (MP th0 (beal_tcs_modmul mi mm j)) (beal_tcs_modadd mi a b) in
    (aa.(a) <- th; th);;

(* ------------------------------------------------------------------------- *)
(* The tree of one row. A row is given by its kills: dead.(i).(s) says that  *)
(* the residue class s of the i-th modulus is a kill; one candidate (diag,   *)
(* or -1 for none) is exempt. First the search, in ordinary OCaml: it finds  *)
(* a kill for every dead class and for every member of a surviving class of  *)
(* the last level (trying the moduli in the order leaford), numbers the      *)
(* kills used (the facts of the row) and writes the shape of the tree on a   *)
(* tape. Then the proof: the facts are assumed as one conjunction about the  *)
(* variable Q and the tree is replayed with MP and CONJ.                     *)
(* ------------------------------------------------------------------------- *)

let beal_tcs_tape = ref (Array.make 65536 0);;
let beal_tcs_tp = ref 0;;

let beal_tcs_emit v =
  (if !beal_tcs_tp >= Array.length (!beal_tcs_tape) then
     (let a = Array.make (2 * Array.length (!beal_tcs_tape)) 0 in
      Array.blit (!beal_tcs_tape) 0 a 0 (!beal_tcs_tp); beal_tcs_tape := a));
  (!beal_tcs_tape).(!beal_tcs_tp) <- v; beal_tcs_tp := !beal_tcs_tp + 1;;

(* the facts of the row: the modulus (as an index; -1 for the exempt         *)
(* candidate) and the residue (for the exempt candidate: its class c and     *)
(* its number j in the class)                                                *)

let beal_tcs_fli = Array.make 65536 0 and beal_tcs_fs = Array.make 65536 0
and beal_tcs_fj = Array.make 65536 0;;
let beal_tcs_nf = ref 0;;

(* counts of the nodes of the trees: members tested, dead classes, split     *)
(* classes, classes of the last level, facts, rows                           *)

let beal_tcs_count_leaf = ref 0 and beal_tcs_count_dead = ref 0
and beal_tcs_count_split = ref 0 and beal_tcs_count_memb = ref 0
and beal_tcs_count_fact = ref 0 and beal_tcs_count_row = ref 0;;

(* Codes on the tape, in the order of the traversal. In a split class, for   *)
(* each child: the number of the fact that kills it, or -1 (the child is     *)
(* treated next). In a class of the last level, for each member: the number  *)
(* of the fact that kills it.                                                *)

let beal_tcs_pass1 xc (leaford : int array) (dead : bool array array) diag =
  beal_tcs_tp := 0; beal_tcs_nf := 0;
  let lev = xc.xlev in
  let fix = Array.map (fun p -> Array.make p (-1)) xc.xp in
  let fact li s =
    let i = fix.(li).(s) in
    if i >= 0 then i else
    let i = !beal_tcs_nf in
    (fix.(li).(s) <- i; beal_tcs_fli.(i) <- li; beal_tcs_fs.(i) <- s;
     beal_tcs_nf := i + 1; i) in
  let special c j =
    let i = !beal_tcs_nf in
    (beal_tcs_fli.(i) <- (-1); beal_tcs_fs.(i) <- c; beal_tcs_fj.(i) <- j;
     beal_tcs_nf := i + 1; i) in
  let nleaf = Array.length leaford in
  let rec leaf c j k l =
    if k = diag then beal_tcs_emit (special c j) else
    if l >= nleaf then
      failwith ("beal_tcs_pass1: the candidate " ^ string_of_int k ^
                " survives")
    else
      let li = leaford.(l) in
      let s = k mod xc.xp.(li) in
      if dead.(li).(s) then beal_tcs_emit (fact li s)
      else leaf c j k (l + 1) in
  let rec node i c =
    if i = lev then
      (let mm = xc.xmm.(i) in
       for j = 0 to beal_tcs_count xc c - 1 do leaf c j (c + mm * j) 0 done)
    else
      (let li = xc.xli.(i + 1) and q = xc.xq.(i + 1) and mm = xc.xmm.(i) in
       let d = dead.(li) in
       for j = 0 to q - 1 do
         let c' = c + mm * j in
         let s = c' mod q in
         if d.(s) then beal_tcs_emit (fact li s)
         else (beal_tcs_emit (-1); node (i + 1) c')
       done) in
  node 0 0;;

let beal_tcs_pass2 xc (facts : thm array) =
  let pos = ref 0 in
  let tape = !beal_tcs_tape in
  let lev = xc.xlev in
  let rec node i c =
    if i = lev then
      (let lem = beal_tcs_memb xc c in
       let cnt = beal_tcs_count xc c in
       beal_tcs_count_memb := !beal_tcs_count_memb + 1;
       if cnt = 0 then lem else
       (let ths = Array.make cnt beal_tcs_dummy in
        let cinst = [beal_tcs_num c,beal_tcs_cv] in
        for j = 0 to cnt - 1 do
          let f = tape.(!pos) in
          pos := !pos + 1;
          let li = beal_tcs_fli.(f) in
          ths.(j) <-
            (if li < 0 then facts.(f) else
             MP (MP (INST cinst (beal_tcs_leafl xc li j (c mod xc.xp.(li))))
                    (beal_tcs_rest xc.xpi.(li) c)) facts.(f))
        done;
        beal_tcs_count_leaf := !beal_tcs_count_leaf + cnt;
        MP lem (beal_tcs_conj ths)))
    else
      (let lem = beal_tcs_split xc i c in
       let q = xc.xq.(i + 1) and mm = xc.xmm.(i) in
       let ths = Array.make q beal_tcs_dummy in
       beal_tcs_count_split := !beal_tcs_count_split + 1;
       for j = 0 to q - 1 do
         let c' = c + mm * j in
         let code = tape.(!pos) in
         pos := !pos + 1;
         ths.(j) <-
           (if code >= 0 then
              (beal_tcs_count_dead := !beal_tcs_count_dead + 1;
               MP (beal_tcs_deadl xc (i + 1) c') facts.(code))
            else node (i + 1) c')
       done;
       MP lem (beal_tcs_conj ths)) in
  MP xc.xroot (node 0 0);;

(* The theorem |- F_1 /\ ... /\ F_r ==> !k. k <= K ==> Q k of a row, where   *)
(* the F_i are its facts: beal_twocubes_sieve_kill p s Q for a kill, and     *)
(* Q (c + M * j) for the exempt candidate. The facts are left in the arrays  *)
(* beal_tcs_fli, beal_tcs_fs, beal_tcs_fj (beal_tcs_nf of them); the second  *)
(* component is the function that gives the term c + M * j of a fact.        *)

let beal_tcs_tree xc leaford dead diag =
  let num = beal_tcs_num in
  beal_tcs_pass1 xc leaford dead diag;
  let nf = !beal_tcs_nf in
  beal_tcs_count_fact := !beal_tcs_count_fact + nf;
  beal_tcs_count_row := !beal_tcs_count_row + 1;
  let mm = xc.xmm.(xc.xlev) in
  let memtm i = mk_binop beal_tcs_add_tm (num beal_tcs_fs.(i))
                  (mk_binop beal_tcs_mul_tm (num mm) (num beal_tcs_fj.(i))) in
  let ftm = Array.init nf (fun i ->
    let li = beal_tcs_fli.(i) in
    if li < 0 then mk_comb(beal_tcs_qv,memtm i)
    else beal_tcs_facttm.(xc.xpi.(li)).(beal_tcs_fs.(i))) in
  let htm = beal_tcs_mk_conj ftm in
  let facts = beal_tcs_conjuncts (ASSUME htm) nf in
  (DISCH htm (beal_tcs_pass2 xc facts),memtm);;
