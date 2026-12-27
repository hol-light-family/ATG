(* ========================================================================= *)
(* Beal's conjecture, signature (3,4,5): the finite verification, part C5:   *)
(* the boxes. No coprime point of the box |m| <= 25, 0 <= n <= 15 gives a    *)
(* bad pair for any of the 33 forms.                                         *)
(*                                                                           *)
(* COMPUTATION, proved here by inference.                                    *)
(*                                                                           *)
(* BEAL_EDWARDS_SEARCH_BOX: for v in beal_edwards_search_box_forms, an       *)
(* integer m with |m| <= 25, a natural number n <= 15 and coprime(m,&n), the *)
(* pair (z',y') = beal_edwards_eval_int v m n does not satisfy               *)
(* beal_edwards_bad.                                                         *)
(*                                                                           *)
(* Size: 33 forms (coefficients up to 17 bits), 481 coprime points each,     *)
(* 15,873 points; z' has up to 70 bits and y' up to 117 bits. Why the pair   *)
(* is not bad:                                                               *)
(*   9,265 points: z' and y' have a common prime factor, always 2, 3 or 5;   *)
(*   6,600 points: the equation z'^5 + y'^3 + u^4 = 0 is impossible modulo   *)
(*          q, for q = 16 or a prime q = 1 modulo 4 (the least that serves;  *)
(*          the largest needed is 137): the residue that u^4 would have is   *)
(*          not a fourth power;                                              *)
(*       8 points: by the exact values (z' = 0 at two points, y' = 0 at two, *)
(*          z'^5 + y'^3 >= 0 at four).                                       *)
(* The height bound 2^270 in beal_edwards_bad is not needed for any point.   *)
(*                                                                           *)
(* The method. No value is computed exactly (but for the 8 points): the two  *)
(* values are reduced modulo q on a whole class of points, m = i and n = j   *)
(* modulo q, by a walk through the expression of beal_edwards_eval_int       *)
(* (BEAL_EDWARDS_SEARCH_BOX_UNFOLD) as a graph with shared nodes; a step is  *)
(* one instance of a lemma taken from the tables of the arithmetic modulo q  *)
(* (made on demand), with the residues of the operands as hypotheses. The    *)
(* nodes without m and n are reduced once for a form and a modulus, those    *)
(* without n once for each i. A class serves all its points (4,166 classes   *)
(* for the 15,865 points, 370,916 steps). Which reason applies at a point is *)
(* found by ordinary OCaml arithmetic. Time: about 5 seconds.                *)
(*                                                                           *)
(* Needs: Beal/beal_edwards_spec.ml (beal_edwards_bad),                      *)
(* Beal/beal_edwards_search.ml (the list), Beal/pbeal_search_lemmas.ml       *)
(* (chains, residues of numerals, lists).                                    *)
(* Used in Beal/beal_edwards_sound.ml (BEAL_EDWARDS_SEARCH_LAST).            *)
(* The other constants and theorems of the file are                          *)
(* beal_edwards_search_box_..., BEAL_EDWARDS_SEARCH_BOX_...; the OCaml       *)
(* functions are in the module Beal_edwards_search_box. Priority: num        *)
(* (integer variables are annotated).                                        *)
(* ========================================================================= *)

needs "Beal/pbeal_prelude.ml";;
needs "Beal/pbeal_search_lemmas.ml";;
needs "Beal/beal_edwards_form.ml";;
needs "Beal/beal_edwards_spec.ml";;
needs "Beal/beal_edwards_search.ml";;

prioritize_real();;
prioritize_num();;

(* ------------------------------------------------------------------------- *)
(* Fourth powers modulo q.                                                   *)
(* ------------------------------------------------------------------------- *)

let beal_edwards_search_box_resl = new_definition
 `beal_edwards_search_box_resl (q:num) (L:num list) <=>
    !u. MEM (u EXP 4 MOD q) L`;;

let beal_edwards_search_box_nonres = new_definition
 `beal_edwards_search_box_nonres (q:num) (t:num) <=>
    !u. ~(u EXP 4 MOD q = t)`;;

let BEAL_EDWARDS_SEARCH_BOX_RESL = prove
 (`!q L. ~(q = 0) ==> pbeal_sv_upto (pbeal_sv_resb q 4 L) q
         ==> beal_edwards_search_box_resl q L`,
  ASM_SMT_TAC[pbeal_sv_upto; pbeal_sv_resb; beal_edwards_search_box_resl;
    MOD_EXP_MOD]);;

let BEAL_EDWARDS_SEARCH_BOX_NONRES = prove
 (`!q L t. beal_edwards_search_box_resl q L ==> ~MEM t L
           ==> beal_edwards_search_box_nonres q t`,
  ASM_SMT_TAC[beal_edwards_search_box_resl; beal_edwards_search_box_nonres]);;

(* ------------------------------------------------------------------------- *)
(* Tables of the arithmetic of residues, entry by entry.                     *)
(* ------------------------------------------------------------------------- *)

let BEAL_EDWARDS_SEARCH_BOX_MUL = prove
 (`!a b p q c. a * b = p ==> p MOD q = c ==> (a * b) MOD q = c`,
  REPEAT GEN_TAC THEN DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[]);;

let BEAL_EDWARDS_SEARCH_BOX_EXP_0 = prove
 (`!a q c. 1 MOD q = c ==> a EXP 0 MOD q = c`,
  REWRITE_TAC[EXP]);;

let BEAL_EDWARDS_SEARCH_BOX_EXP_SUC = prove
 (`!a k k' c c' q.
        SUC k = k' ==> a EXP k MOD q = c ==> (c * a) MOD q = c'
        ==> a EXP k' MOD q = c'`,
  ASM_SMT_TAC[EXP; MOD_MULT_MOD2; MOD_MOD_REFL]);;

(* ------------------------------------------------------------------------- *)
(* Residues of integer expressions.                                          *)
(* ------------------------------------------------------------------------- *)

let BEAL_EDWARDS_SEARCH_BOX_R_NUM = prove
 (`!n q r. n MOD q = r ==> (&n:int) rem &q = &r`,
  ASM_SMT_TAC[INT_OF_NUM_REM]);;

let BEAL_EDWARDS_SEARCH_BOX_R_NEG = prove
 (`!(x:int) q r r'.
        (r + r') MOD q = 0 ==> r' < q ==> x rem &q = &r
        ==> (--x) rem &q = &r'`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `(&r':int) rem &q = &r'` (SUBST1_TAC o SYM) THENL
   [ASM_SIMP_TAC[INT_OF_NUM_REM; MOD_LT]; ALL_TAC] THEN
  REWRITE_TAC[INT_REM_EQ] THEN
  MATCH_MP_TAC(INTEGER_RULE
   `!r:int. (x == r) (mod q) /\ (r + r' == &0) (mod q)
            ==> (--x == r') (mod q)`) THEN
  EXISTS_TAC `&r:int` THEN ASM_SMT_TAC[INT_REM_EQ; INT_REM_REM;
    INT_OF_NUM_REM]);;

let BEAL_EDWARDS_SEARCH_BOX_R_ADD = prove
 (`!q a b c (x:int) (y:int).
        (a + b) MOD q = c ==> x rem &q = &a ==> y rem &q = &b
        ==> (x + y) rem &q = &c`,
  ASM_SMT_TAC[INT_ADD_REM; INT_OF_NUM_REM]);;

let BEAL_EDWARDS_SEARCH_BOX_R_MUL = prove
 (`!q a b c (x:int) (y:int).
        (a * b) MOD q = c ==> x rem &q = &a ==> y rem &q = &b
        ==> (x * y) rem &q = &c`,
  ASM_SMT_TAC[INT_MUL_REM; INT_OF_NUM_MUL; INT_OF_NUM_REM]);;

let BEAL_EDWARDS_SEARCH_BOX_R_SUB = prove
 (`!q a b c (x:int) (y:int).
        (c + b) MOD q = a ==> c < q ==> x rem &q = &a ==> y rem &q = &b
        ==> (x - y) rem &q = &c`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `(&c:int) rem &q = &c` (SUBST1_TAC o SYM) THENL
   [ASM_SIMP_TAC[INT_OF_NUM_REM; MOD_LT]; ALL_TAC] THEN
  REWRITE_TAC[INT_REM_EQ] THEN
  MATCH_MP_TAC(INTEGER_RULE
   `!a b:int. (x == a) (mod q) /\ (y == b) (mod q) /\ (c + b == a) (mod q)
              ==> (x - y == c) (mod q)`) THEN
  MAP_EVERY EXISTS_TAC [`&a:int`; `&b:int`] THEN
  ASM_SMT_TAC[INT_REM_EQ; INT_OF_NUM_REM; INT_REM_REM]);;

let BEAL_EDWARDS_SEARCH_BOX_R_POW = prove
 (`!q a k c (x:int).
        a EXP k MOD q = c ==> x rem &q = &a ==> (x pow k) rem &q = &c`,
  ASM_SMT_TAC[INT_POW_REM; INT_OF_NUM_POW; INT_OF_NUM_REM]);;

(* ------------------------------------------------------------------------- *)
(* Why a pair is not bad.                                                    *)
(* ------------------------------------------------------------------------- *)

let BEAL_EDWARDS_SEARCH_BOX_CANCEL = prove
 (`!m x t s. t < m /\ (x + s) MOD m = (t + s) MOD m ==> x MOD m = t`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `(x == t) (mod m)` MP_TAC THENL
   [MATCH_MP_TAC(NUMBER_RULE
     `!s x y m:num. (x + s == y + s) (mod m) ==> (x == y) (mod m)`) THEN
    EXISTS_TAC `s:num` THEN ASM_REWRITE_TAC[CONG];
    ASM_SIMP_TAC[CONG; MOD_LT]]);;

(* A common divisor of the two values.                                       *)

let BEAL_EDWARDS_SEARCH_BOX_KILLG = prove
 (`!p (Z:int) (Y:int).
        Z rem &p = &0 ==> Y rem &p = &0 ==> 2 <= p
        ==> ~beal_edwards_bad Z Y`,
  REPEAT GEN_TAC THEN REWRITE_TAC[INT_REM_EQ_0] THEN
  DISCH_TAC THEN DISCH_TAC THEN DISCH_TAC THEN
  REWRITE_TAC[beal_edwards_bad] THEN STRIP_TAC THEN
  SUBGOAL_THEN `(&p:int) divides &1` MP_TAC THENL
   [UNDISCH_TAC `coprime(Z:int,Y)` THEN
    UNDISCH_TAC `(&p:int) divides Z` THEN
    UNDISCH_TAC `(&p:int) divides Y` THEN
    SPEC_TAC(`&p:int`,`d:int`) THEN CONV_TAC INTEGER_RULE;
    ASM_SMT_TAC[INT_DIVIDES_ONE]]);;

(* The equation is impossible modulo q.                                      *)

let BEAL_EDWARDS_SEARCH_BOX_KILLR = prove
 (`!q a b a5 b3 t (Z:int) (Y:int).
        Z rem &q = &a ==> Y rem &q = &b
        ==> a EXP 5 MOD q = a5 ==> b EXP 3 MOD q = b3
        ==> (a5 + b3 + t) MOD q = 0 ==> t < q
        ==> beal_edwards_search_box_nonres q t
        ==> ~beal_edwards_bad Z Y`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN DISCH_TAC THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  DISCH_TAC THEN DISCH_TAC THEN
  REWRITE_TAC[beal_edwards_search_box_nonres] THEN DISCH_TAC THEN
  REWRITE_TAC[beal_edwards_bad] THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `u:num`) THEN REWRITE_TAC[] THEN
  MATCH_MP_TAC BEAL_EDWARDS_SEARCH_BOX_CANCEL THEN
  EXISTS_TAC `a EXP 5 MOD q + b EXP 3 MOD q` THEN ASM_REWRITE_TAC[] THEN
  ONCE_REWRITE_TAC[ADD_SYM] THEN ASM_REWRITE_TAC[GSYM ADD_ASSOC] THEN
  REWRITE_TAC[ADD_ASSOC] THEN
  SUBGOAL_THEN `(a EXP 5 + b EXP 3 + u EXP 4 == 0) (mod q)` MP_TAC THENL
   [REWRITE_TAC[num_congruent; GSYM INT_OF_NUM_ADD; GSYM INT_OF_NUM_POW] THEN
    FIRST_X_ASSUM(SUBST1_TAC o SYM o check
     (fun th -> is_eq(concl th) && rand(concl th) = `&0:int` &&
                is_binop `(+):int->int->int` (lhand(concl th)))) THEN
    MATCH_MP_TAC INT_CONG_ADD THEN CONJ_TAC THENL
     [MATCH_MP_TAC INT_CONG_POW; ALL_TAC] THEN
    TRY(MATCH_MP_TAC INT_CONG_ADD THEN CONJ_TAC THENL
     [MATCH_MP_TAC INT_CONG_POW; REWRITE_TAC[INT_CONG_REFL]]) THEN
    ONCE_REWRITE_TAC[INT_CONG_SYM] THEN
    ONCE_REWRITE_TAC[GSYM INT_CONG_LREM] THEN
    ASM_REWRITE_TAC[INT_CONG_REFL];
    REWRITE_TAC[CONG; MOD_0] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    GEN_REWRITE_TAC LAND_CONV [GSYM MOD_ADD_MOD] THEN
    GEN_REWRITE_TAC (LAND_CONV o LAND_CONV o LAND_CONV)
     [GSYM MOD_ADD_MOD] THEN
    REWRITE_TAC[MOD_MOD_REFL] THEN
    GEN_REWRITE_TAC (RAND_CONV o LAND_CONV) [ARITH_RULE
     `a + b + c:num = (a + b) + c`] THEN
    ASM_SMT_TAC[MOD_ADD_MOD]]);;

(* Exact values.                                                             *)

let BEAL_EDWARDS_SEARCH_BOX_KILLZ = prove
 (`(!Y:int. ~beal_edwards_bad (&0) Y) /\ (!Z:int. ~beal_edwards_bad Z (&0))`,
  REWRITE_TAC[beal_edwards_bad]);;

let BEAL_EDWARDS_SEARCH_BOX_KILLS = prove
 (`!(Z:int) (Y:int). &0 <= Z pow 5 + Y pow 3 ==> ~beal_edwards_bad Z Y`,
  ASM_SMT_TAC[beal_edwards_bad; INT_POW_LT]);;

(* The second form of the kill modulo q: with the sum taken in two steps of  *)
(* the table of additions.                                                   *)

let BEAL_EDWARDS_SEARCH_BOX_KILLR2 = prove
 (`!q a b a5 b3 t s (Z:int) (Y:int).
        a EXP 5 MOD q = a5 ==> b EXP 3 MOD q = b3
        ==> (b3 + t) MOD q = s ==> (a5 + s) MOD q = 0 ==> t < q
        ==> beal_edwards_search_box_nonres q t
        ==> Z rem &q = &a ==> Y rem &q = &b
        ==> ~beal_edwards_bad Z Y`,
  REPEAT GEN_TAC THEN REPLICATE_TAC 8 DISCH_TAC THEN
  MP_TAC(SPEC_ALL BEAL_EDWARDS_SEARCH_BOX_KILLR) THEN
  ASM_SMT_TAC[MOD_ADD_MOD; MOD_MOD_REFL]);;

(* ------------------------------------------------------------------------- *)
(* The points of the box.                                                    *)
(* ------------------------------------------------------------------------- *)

let beal_edwards_search_box_ok = new_definition
 `beal_edwards_search_box_ok (v:beal_edwards_form_int) (m:int) (n:num) <=>
    coprime(m,&n)
    ==> ~beal_edwards_bad (FST (beal_edwards_eval_int v m n))
                          (SND (beal_edwards_eval_int v m n))`;;

let BEAL_EDWARDS_SEARCH_BOX_OK = prove
 (`!(v:beal_edwards_form_int) (m:int) (n:num).
        ~beal_edwards_bad (FST (beal_edwards_eval_int v m n))
                          (SND (beal_edwards_eval_int v m n))
        ==> beal_edwards_search_box_ok v m n`,
  SIMP_TAC[beal_edwards_search_box_ok]);;

let BEAL_EDWARDS_SEARCH_BOX_OK_NC = prove
 (`!(v:beal_edwards_form_int) (m:int) (n:num) d.
        2 <= d ==> (&d:int) divides m ==> (&d:int) divides &n
        ==> beal_edwards_search_box_ok v m n`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN DISCH_TAC THEN DISCH_TAC THEN
  REWRITE_TAC[beal_edwards_search_box_ok] THEN DISCH_TAC THEN
  SUBGOAL_THEN `(&d:int) divides &1` MP_TAC THENL
   [UNDISCH_TAC `coprime(m:int,&n)` THEN
    UNDISCH_TAC `(&d:int) divides m` THEN
    UNDISCH_TAC `(&d:int) divides &n` THEN
    SPEC_TAC(`&n:int`,`k:int`) THEN SPEC_TAC(`&d:int`,`e:int`) THEN
    CONV_TAC INTEGER_RULE;
    ASM_SMT_TAC[INT_DIVIDES_ONE]]);;

let beal_edwards_search_box_ms = new_definition
 (mk_eq(`beal_edwards_search_box_ms:int list`,
        mk_list(map (fun k ->
                  if k < 0 then mk_comb(`int_neg`,mk_comb(`int_of_num`,
                                           mk_small_numeral (-k)))
                  else mk_comb(`int_of_num`,mk_small_numeral k))
                (-25 -- 25),`:int`)));;

let beal_edwards_search_box_ns = new_definition
 (mk_eq(`beal_edwards_search_box_ns:num list`,
        mk_list(map mk_small_numeral (0 -- 15),`:num`)));;

let BEAL_EDWARDS_SEARCH_BOX_MS = prove
 (`!m:int. abs m <= &25 ==> MEM m beal_edwards_search_box_ms`,
  GEN_TAC THEN
  DISJ_CASES_THEN (X_CHOOSE_THEN `k:num` SUBST1_TAC)
   (SPEC `m:int` INT_IMAGE) THEN
  REWRITE_TAC[INT_ABS_NEG; INT_ABS_NUM; INT_OF_NUM_LE;
              ARITH_RULE `k <= 25 <=> k < 26`] THEN
  SPEC_TAC(`k:num`,`k:num`) THEN CONV_TAC EXPAND_CASES_CONV THEN
  REWRITE_TAC[beal_edwards_search_box_ms; MEM] THEN
  CONV_TAC INT_REDUCE_CONV);;

let BEAL_EDWARDS_SEARCH_BOX_NS = prove
 (`!n. n <= 15 ==> MEM n beal_edwards_search_box_ns`,
  REWRITE_TAC[ARITH_RULE `k <= 15 <=> k < 16`] THEN
  CONV_TAC EXPAND_CASES_CONV THEN
  ASM_SIMP_TAC[beal_edwards_search_box_ns; MEM]);;

let BEAL_EDWARDS_SEARCH_BOX_COVER = prove
 (`!v:beal_edwards_form_int.
        ALL (\m. ALL (beal_edwards_search_box_ok v m)
                     beal_edwards_search_box_ns)
            beal_edwards_search_box_ms
        ==> !m n. abs m <= &25 /\ n <= 15 /\ coprime(m,&n)
                  ==> ~beal_edwards_bad
                        (FST (beal_edwards_eval_int v m n))
                        (SND (beal_edwards_eval_int v m n))`,
  ASM_SMT_TAC[ALL_MEM; BEAL_EDWARDS_SEARCH_BOX_MS; BEAL_EDWARDS_SEARCH_BOX_NS;
    beal_edwards_search_box_ok]);;

(* Divisibility of numerals from a product.                                  *)

let BEAL_EDWARDS_SEARCH_BOX_DIVIDES = prove
 (`!d k c:int. d * k = c ==> d divides c`,
  REPEAT GEN_TAC THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  CONV_TAC INTEGER_RULE);;

(* ------------------------------------------------------------------------- *)
(* The value of a form at a point as two expressions in m and n: the         *)
(* definition unfolded.                                                      *)
(* ------------------------------------------------------------------------- *)

let BEAL_EDWARDS_SEARCH_BOX_UNFOLD =
  let vt = `(a0:int,a1:int,a2:int,a3:int,a4:int,a5:int,a6:int,a7:int,a8:int,
             a9:int,a10:int,a11:int,a12:int)` in
  GENL (striplist dest_pair vt)
   ((REWRITE_CONV[beal_edwards_eval_int] THENC TOP_DEPTH_CONV let_CONV THENC
     REWRITE_CONV[beal_edwards_hor10_int])
    (list_mk_comb(`beal_edwards_eval_int`,[vt; `m:int`; `n:num`])));;

(* ------------------------------------------------------------------------- *)
(* The OCaml functions of the computation C5.                                *)
(* ------------------------------------------------------------------------- *)

module Beal_edwards_search_box = struct

(* Terms: a pool of numerals, so that equal numerals are the same object.    *)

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
and iadd_tm = `(+):int->int->int` and isub_tm = `(-):int->int->int`
and imul_tm = `( * ):int->int->int` and ineg_tm = `(--):int->int`
and ipow_tm = `(pow):int->num->int` and irem_tm = `(rem):int->int->int`
and iofnum_tm = `int_of_num`

let mk2 op a b = mk_comb(mk_comb(op,a),b)
let inum x = mk_comb(iofnum_tm,num x)

let xv = `x:int` and yv = `y:int` and mv = `m:int` and nv = `n:num`
and bv = `n:num`
let nint = mk_comb(iofnum_tm,nv)                      (* the term &n         *)

let dummy = TRUTH
let dummy_tm = `T`

let reshare tm th = EQ_MP (REFL tm) th
let cut ath bth = EQ_MP (DEDUCT_ANTISYM_RULE ath bth) ath
let sp th = let vs,_ = strip_forall(concl th) in (vs,SPECL vs th)

let inst (vs,th) tms =
  let rec zp ts vs = match ts with
      [] -> []
    | t::ts' -> (t,hd vs) :: zp ts' (tl vs) in
  INST (zp tms vs) th

let lt a b = EQT_ELIM(NUM_LT_CONV(mk2 lt_tm (num a) (num b)))
let le a b = EQT_ELIM(NUM_LE_CONV(mk2 le_tm (num a) (num b)))
let add a b = NUM_ADD_CONV(mk2 add_tm (num a) (num b))
let neq a b = EQF_ELIM(NUM_EQ_CONV(mk_eq(num a,num b)))

let suc_memo = Array.make 4096 dummy

let suc k =
  let th = suc_memo.(k) in
  if th != dummy then th else
  (let th = NUM_SUC_CONV(mk_comb(suc_tm,num k)) in suc_memo.(k) <- th; th)

let chain =
  let z_sp = sp PBEAL_SV_UPTO_0 and s_sp = sp PBEAL_SV_UPTO_SUC in
  fun qpred n (f : int -> thm) ->
    let th = ref (inst z_sp [qpred]) in
    for k = 0 to n - 1 do
      th := MP (MP (MP (inst s_sp [qpred; num k; num (k + 1)]) (suc k)) (!th))
               (f k)
    done;
    !th

(* ------------------------------------------------------------------------- *)
(* Moduli: residues of numerals, tables of the arithmetic of residues, and   *)
(* the lemmas of the operations on residues (with the residues of the        *)
(* operands as hypotheses), all made on demand.                              *)
(* ------------------------------------------------------------------------- *)

let maxmod = 64
let maxexp = 11
let modtab : (int,int) Hashtbl.t = Hashtbl.create 100
let modval = Array.make maxmod 0
let nmod = ref 0

let step0 : thm array array = Array.make maxmod [||]
let step1 : thm array array = Array.make maxmod [||]
let resmemo : thm array array = Array.make maxmod [||]
let addt : thm array array = Array.make maxmod [||]
let mult : thm array array = Array.make maxmod [||]
let expt : thm array array = Array.make maxmod [||]
let addl : thm array array = Array.make maxmod [||]
let subl : thm array array = Array.make maxmod [||]
let mull : thm array array = Array.make maxmod [||]
let powl : thm array array = Array.make maxmod [||]
let negl : thm array array = Array.make maxmod [||]
let qtm : term array = Array.make maxmod dummy_tm          (* &q             *)

let modix q =
  try Hashtbl.find modtab q with Not_found ->
    let i = !nmod in
    if i >= maxmod then failwith "modix: too many moduli" else
    (Hashtbl.add modtab q i; modval.(i) <- q; nmod := i + 1;
     step0.(i) <- Array.make q dummy;
     step1.(i) <- Array.make q dummy;
     resmemo.(i) <- Array.make poolsize dummy;
     addt.(i) <- Array.make (q * q) dummy;
     mult.(i) <- Array.make (q * q) dummy;
     expt.(i) <- Array.make (q * maxexp) dummy;
     addl.(i) <- Array.make (q * q) dummy;
     subl.(i) <- Array.make (q * q) dummy;
     mull.(i) <- Array.make (q * q) dummy;
     powl.(i) <- Array.make (q * maxexp) dummy;
     negl.(i) <- Array.make q dummy;
     qtm.(i) <- inum q;
     i)

(* |- (a + b) MOD q = c for a, b < q *)

let addf =
  let lt_sp = sp PBEAL_SV_MODADD_LT and ge_sp = sp PBEAL_SV_MODADD_GE in
  fun qi a b ->
    let q = modval.(qi) in
    let tab = addt.(qi) in
    let th = tab.(a * q + b) in
    if th != dummy then th else
    let s = a + b in
    let th =
      if s < q then
        MP (MP (inst lt_sp [num a; num b; num s; num q]) (add a b)) (lt s q)
      else
        let c = s - q in
        MP (MP (MP (inst ge_sp [num a; num b; num c; num q; num s])
                   (add a b)) (add q c)) (lt c q) in
    (tab.(a * q + b) <- th; th)

(* |- bits MOD q = w, along the bits of the numeral *)

let res =
  let sp0 = sp PBEAL_SV_RES_BIT0 and sp1 = sp PBEAL_SV_RES_BIT1
  and zsp = sp PBEAL_SV_RES_ZERO in
  let getstep0 qi w =
    let a = step0.(qi) in
    if a.(w) != dummy then a.(w) else
    let q = modval.(qi) in
    let w0 = (w + w) mod q in
    let th = UNDISCH (MP (inst sp0 [num q; num w; num w0]) (addf qi w w)) in
    (a.(w) <- th; th)
  and getstep1 qi w =
    let a = step1.(qi) in
    if a.(w) != dummy then a.(w) else
    let q = modval.(qi) in
    let w0 = (w + w) mod q in
    let w1 = (w0 + 1) mod q in
    let th = UNDISCH (MP (MP (inst sp1 [num q; num w; num w0; num w1])
                             (addf qi w w)) (addf qi w0 1)) in
    (a.(w) <- th; th) in
  let rec res qi x =
    let memo = resmemo.(qi) in
    if memo.(x) != dummy then memo.(x) else
    let q = modval.(qi) in
    let th =
      if x = 0 then inst zsp [num q] else
      let p = x lsr 1 in
      let thp = res qi p in
      let w = p mod q in
      let step = if x land 1 = 0 then getstep0 qi w else getstep1 qi w in
      cut thp (INST [bits.(p),bv] step) in
    (memo.(x) <- th; th) in
  res

(* |- NUMERAL bits MOD q = w *)

let rest =
  let rsp = sp PBEAL_SV_RES_NUMERAL in
  fun qi x ->
    let q = modval.(qi) in
    MP (inst rsp [bits.(x); num q; num (x mod q)]) (res qi x)

(* |- (a * b) MOD q = c for a, b < q *)

let mulf =
  let m_sp = sp BEAL_EDWARDS_SEARCH_BOX_MUL in
  fun qi a b ->
    let q = modval.(qi) in
    let tab = mult.(qi) in
    let th = tab.(a * q + b) in
    if th != dummy then th else
    let p = a * b in
    let th = MP (MP (inst m_sp [num a; num b; num p; num q; num (p mod q)])
                    (NUM_MULT_CONV (mk2 mul_tm (num a) (num b))))
                (rest qi p) in
    (tab.(a * q + b) <- th; th)

(* |- a EXP k MOD q = c for a < q, k < maxexp *)

let rec powmod b e m =
  if e = 0 then 1 mod m else
  let h = powmod b (e / 2) m in
  let h2 = (h * h) mod m in
  if e mod 2 = 1 then (h2 * (b mod m)) mod m else h2

let rec expf =
  let z_sp = sp BEAL_EDWARDS_SEARCH_BOX_EXP_0
  and s_sp = sp BEAL_EDWARDS_SEARCH_BOX_EXP_SUC in
  fun qi a k ->
    let q = modval.(qi) in
    let tab = expt.(qi) in
    let th = tab.(a * maxexp + k) in
    if th != dummy then th else
    let th =
      if k = 0 then
        MP (inst z_sp [num a; num q; num (1 mod q)]) (rest qi 1)
      else
        let c = powmod a (k - 1) q in
        let c' = (c * a) mod q in
        MP (MP (MP (inst s_sp
                      [num a; num (k - 1); num k; num c; num c'; num q])
                   (suc (k - 1))) (expf qi a (k - 1))) (mulf qi c a) in
    (tab.(a * maxexp + k) <- th; th)

(* the lemmas of the operations: x rem &q = &a, y rem &q = &b |- ...         *)

let add_lemma =
  let lsp = sp BEAL_EDWARDS_SEARCH_BOX_R_ADD in
  fun qi a b ->
    let q = modval.(qi) in
    let tab = addl.(qi) in
    let th = tab.(a * q + b) in
    if th != dummy then th else
    let c = (a + b) mod q in
    let th = UNDISCH (UNDISCH (MP
      (inst lsp [num q; num a; num b; num c; xv; yv]) (addf qi a b))) in
    (tab.(a * q + b) <- th; th)

let mul_lemma =
  let lsp = sp BEAL_EDWARDS_SEARCH_BOX_R_MUL in
  fun qi a b ->
    let q = modval.(qi) in
    let tab = mull.(qi) in
    let th = tab.(a * q + b) in
    if th != dummy then th else
    let c = (a * b) mod q in
    let th = UNDISCH (UNDISCH (MP
      (inst lsp [num q; num a; num b; num c; xv; yv]) (mulf qi a b))) in
    (tab.(a * q + b) <- th; th)

let sub_lemma =
  let lsp = sp BEAL_EDWARDS_SEARCH_BOX_R_SUB in
  fun qi a b ->
    let q = modval.(qi) in
    let tab = subl.(qi) in
    let th = tab.(a * q + b) in
    if th != dummy then th else
    let c = (a + q - b) mod q in
    let th = UNDISCH (UNDISCH (MP (MP
      (inst lsp [num q; num a; num b; num c; xv; yv]) (addf qi c b))
      (lt c q))) in
    (tab.(a * q + b) <- th; th)

let pow_lemma =
  let lsp = sp BEAL_EDWARDS_SEARCH_BOX_R_POW in
  fun qi a k ->
    let q = modval.(qi) in
    let tab = powl.(qi) in
    let th = tab.(a * maxexp + k) in
    if th != dummy then th else
    let c = powmod a k q in
    let th = UNDISCH (MP
      (inst lsp [num q; num a; num k; num c; xv]) (expf qi a k)) in
    (tab.(a * maxexp + k) <- th; th)

let neg_lemma =
  let lsp = sp BEAL_EDWARDS_SEARCH_BOX_R_NEG in
  fun qi a ->
    let q = modval.(qi) in
    let tab = negl.(qi) in
    let th = tab.(a) in
    if th != dummy then th else
    let c = (q - a) mod q in
    let th = UNDISCH (MP (MP
      (inst lsp [xv; num q; num a; num c]) (addf qi a c)) (lt c q)) in
    (tab.(a) <- th; th)

(* |- &c rem &q = &r for a numeral c *)

let const_res =
  let lsp = sp BEAL_EDWARDS_SEARCH_BOX_R_NUM in
  fun qi c ->
    let q = modval.(qi) in
    MP (inst lsp [num c; num q; num (c mod q)]) (rest qi c)

(* ------------------------------------------------------------------------- *)
(* Fourth powers modulo q: |- beal_edwards_search_box_nonres q t.            *)
(* ------------------------------------------------------------------------- *)

type resinfo = {
  rset : bool array;          (* the fourth powers modulo q                  *)
  rlist : int array;          (* the same, sorted                            *)
  rsuff : term array;         (* the suffixes of the list as terms           *)
  rthm : thm;                 (* |- beal_edwards_search_box_resl q L         *)
  rnon : thm array}           (* |- ..._nonres q t, made on demand           *)

let fourth_set q =
  let a = Array.make q false in
  for x = 0 to q - 1 do a.(powmod x 4 q) <- true done; a

let resinfo =
  let memo : (int,resinfo) Hashtbl.t = Hashtbl.create 100 in
  let head_sp = sp PBEAL_SV_MEM_HEAD and tail_sp = sp PBEAL_SV_MEM_TAIL
  and resb_sp = sp PBEAL_SV_RESB
  and a_sp = sp BEAL_EDWARDS_SEARCH_BOX_RESL in
  let nil_tm = `[]:num list` and resb_c = `pbeal_sv_resb` in
  fun q ->
    try Hashtbl.find memo q with Not_found ->
    let qi = modix q in
    let rset = fourth_set q in
    let rl = ref [] in
    for t = q - 1 downto 0 do if rset.(t) then rl := t :: (!rl) done;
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
    let pos = Array.make q (-1) in
    Array.iteri (fun i t -> pos.(t) <- i) rlist;
    let qpred = list_mk_comb(resb_c,[num q; num 4; ltm]) in
    let f w =
      let t = powmod w 4 q in
      MP (MP (inst resb_sp [num q; num 4; ltm; num w; num t])
             (expf qi w 4)) memth.(pos.(t)) in
    let up = chain qpred q f in
    let rthm = MP (MP (inst a_sp [num q; ltm]) (neq q 0)) up in
    let ri = { rset = rset; rlist = rlist; rsuff = rsuff; rthm = rthm;
               rnon = Array.make q dummy } in
    (Hashtbl.add memo q ri; ri)

let nonres =
  let nil_sp = sp PBEAL_SV_NOTMEM_NIL
  and cons_sp = sp PBEAL_SV_NOTMEM_CONS
  and non_sp = sp BEAL_EDWARDS_SEARCH_BOX_NONRES in
  fun q t ->
    let ri = resinfo q in
    if ri.rnon.(t) != dummy then ri.rnon.(t) else
    let k = Array.length ri.rlist in
    let th = ref (inst nil_sp [num t]) in
    for i = k - 1 downto 0 do
      let h = ri.rlist.(i) in
      th := MP (MP (inst cons_sp [num t; num h; ri.rsuff.(i + 1)])
                   (neq t h)) (!th)
    done;
    let r = MP (MP (inst non_sp [num q; ri.rsuff.(0); num t]) ri.rthm)
               (!th) in
    (ri.rnon.(t) <- r; r)

(* ------------------------------------------------------------------------- *)
(* An expression in m and &n as a graph with shared nodes. A node is closed  *)
(* (support 0), depends on m only (1), on n only (2) or on both (3).         *)
(* ------------------------------------------------------------------------- *)

type node = {
  kind : int;                 (* 0 m, 1 &n, 2 constant, 3 neg, 4 add,        *)
                              (* 5 sub, 6 mul, 7 pow                         *)
  c1 : int; c2 : int;         (* children, the constant, or the exponent     *)
  tm : term;                  (* the term, built from those of the children  *)
  supp : int}

type graph = {
  mutable nodes : node array;
  mutable nn : int;
  keys : (int * int * int,int) Hashtbl.t}

let new_graph () =
  { nodes = Array.make 256 { kind = 0; c1 = 0; c2 = 0; tm = mv; supp = 1 };
    nn = 0; keys = Hashtbl.create 500 }

let add_node g kind c1 c2 tm supp =
  try Hashtbl.find g.keys (kind,c1,c2) with Not_found ->
    (if g.nn >= Array.length g.nodes then
       (let a = Array.make (2 * g.nn) g.nodes.(0) in
        Array.blit g.nodes 0 a 0 g.nn; g.nodes <- a));
    let i = g.nn in
    g.nodes.(i) <- { kind = kind; c1 = c1; c2 = c2; tm = tm; supp = supp };
    g.nn <- i + 1; Hashtbl.add g.keys (kind,c1,c2) i; i

let rec build g tm =
  if tm = mv then add_node g 0 0 0 mv 1
  else if tm = nint then add_node g 1 0 0 nint 2
  else if is_comb tm && rator tm = iofnum_tm then
    (let c = dest_small_numeral (rand tm) in
     add_node g 2 c 0 (inum c) 0)
  else if is_comb tm && rator tm = ineg_tm then
    (let a = build g (rand tm) in
     add_node g 3 a 0 (mk_comb(ineg_tm,g.nodes.(a).tm)) g.nodes.(a).supp)
  else
    let op,args = strip_comb tm in
    match args with
      [l;r] when op = ipow_tm ->
        let a = build g l in
        let k = dest_small_numeral r in
        (if k >= maxexp then failwith "build: exponent");
        add_node g 7 a k (mk2 ipow_tm g.nodes.(a).tm (num k)) g.nodes.(a).supp
    | [l;r] ->
        let kind = if op = iadd_tm then 4 else if op = isub_tm then 5
                   else if op = imul_tm then 6 else failwith "build" in
        let a = build g l in
        let b = build g r in
        add_node g kind a b (mk2 op g.nodes.(a).tm g.nodes.(b).tm)
                 (g.nodes.(a).supp lor g.nodes.(b).supp)
    | _ -> failwith "build"

(* the exact values of all nodes at a point *)

let exact_values g m n =
  let v = Array.make g.nn (Num.num_of_int 0) in
  for i = 0 to g.nn - 1 do
    let nd = g.nodes.(i) in
    v.(i) <-
      (match nd.kind with
         0 -> Num.num_of_int m
       | 1 -> Num.num_of_int n
       | 2 -> Num.num_of_int nd.c1
       | 3 -> Num.minus_num v.(nd.c1)
       | 4 -> Num.add_num v.(nd.c1) v.(nd.c2)
       | 5 -> Num.sub_num v.(nd.c1) v.(nd.c2)
       | 6 -> Num.mult_num v.(nd.c1) v.(nd.c2)
       | _ -> Num.power_num v.(nd.c1) (Num.num_of_int nd.c2))
  done;
  v

(* ------------------------------------------------------------------------- *)
(* A form: its graph, and the residues of its nodes for a modulus and a      *)
(* class (i,j) of (m,n): theorems  m rem &q = &i, &n rem &q = &j |- t rem &q *)
(* = &r, kept for the closed nodes and for those depending on m only.        *)
(* ------------------------------------------------------------------------- *)

let fst_tm = `FST:int#int->int` and snd_tm = `SND:int#int->int`
and izero_tm = `&0:int`

type form = {
  fterm : term;                               (* the form                    *)
  fg : graph;
  fz : int; fy : int;                         (* the nodes of the two values *)
  fok : thm;                  (* |- ~bad Z Y ==> ..._ok f m n, for the terms *)
                              (*    Z, Y of the two nodes                    *)
  fpair : thm;                (* |- eval f m n = (Z,Y), the unfolding        *)
  fcr : int array array;                      (* modulus: closed residues    *)
  fct : thm array array;
  fmr : int array array array;                (* modulus, i: residues        *)
  fmt : thm array array array;
  fclass : (int,thm) Hashtbl.t}               (* the class theorems          *)

let bad_c = `beal_edwards_bad` and not_c = `(~)`

let make_form f =
  let th0 = SPECL (striplist dest_pair f) BEAL_EDWARDS_SEARCH_BOX_UNFOLD in
  let ztm,ytm = dest_pair(rand(concl th0)) in
  let g = new_graph () in
  let zi = build g ztm in
  let yi = build g ytm in
  let zc = g.nodes.(zi).tm and yc = g.nodes.(yi).tm in
  let eqz = CONV_RULE (RAND_CONV (REWR_CONV FST)) (AP_TERM fst_tm th0)
  and eqy = CONV_RULE (RAND_CONV (REWR_CONV SND)) (AP_TERM snd_tm th0) in
  let be = AP_TERM not_c (MK_COMB (AP_TERM bad_c eqz,eqy)) in
  let target = mk_comb(not_c,mk_comb(mk_comb(bad_c,zc),yc)) in
  let be' = TRANS be (ALPHA (rand(concl be)) target) in
  let okth = SPECL [f; mv; nv] BEAL_EDWARDS_SEARCH_BOX_OK in
  let fok = DISCH target (MP okth (EQ_MP (SYM be') (ASSUME target))) in
  { fterm = f; fg = g; fz = zi; fy = yi; fok = fok; fpair = th0;
    fcr = Array.make maxmod [||]; fct = Array.make maxmod [||];
    fmr = Array.make maxmod [||]; fmt = Array.make maxmod [||];
    fclass = Hashtbl.create 500 }

(* the hypotheses of a class *)

let hyp_m =
  let memo : (int,term) Hashtbl.t = Hashtbl.create 500 in
  fun qi i ->
    let key = qi * 4096 + i in
    try Hashtbl.find memo key with Not_found ->
      (let t = mk_eq(mk2 irem_tm mv qtm.(qi),inum i) in
       Hashtbl.add memo key t; t)

let hyp_n =
  let memo : (int,term) Hashtbl.t = Hashtbl.create 500 in
  fun qi j ->
    let key = qi * 4096 + j in
    try Hashtbl.find memo key with Not_found ->
      (let t = mk_eq(mk2 irem_tm nint qtm.(qi),inum j) in
       Hashtbl.add memo key t; t)

let count_ops = ref 0

(* the residues of the two values on the class (i,j) modulo q *)

let eval_class fm qi i j =
  let q = modval.(qi) in
  let g = fm.fg in
  let nn = g.nn in
  (if Array.length fm.fcr.(qi) = 0 then
     (fm.fcr.(qi) <- Array.make nn (-1); fm.fct.(qi) <- Array.make nn dummy;
      fm.fmr.(qi) <- Array.make q [||]; fm.fmt.(qi) <- Array.make q [||]));
  (if Array.length fm.fmr.(qi).(i) = 0 then
     (fm.fmr.(qi).(i) <- Array.make nn (-1);
      fm.fmt.(qi).(i) <- Array.make nn dummy));
  let cr = fm.fcr.(qi) and ct = fm.fct.(qi)
  and mr = fm.fmr.(qi).(i) and mt = fm.fmt.(qi).(i) in
  let br = Array.make nn (-1) and bt = Array.make nn dummy in
  let getr k =
    let s = g.nodes.(k).supp in
    if s = 0 then cr.(k) else if s = 1 then mr.(k) else br.(k)
  and gett k =
    let s = g.nodes.(k).supp in
    if s = 0 then ct.(k) else if s = 1 then mt.(k) else bt.(k) in
  for k = 0 to nn - 1 do
    let nd = g.nodes.(k) in
    let s = nd.supp in
    let known = if s = 0 then cr.(k) >= 0 else if s = 1 then mr.(k) >= 0
                else false in
    if not known then
      (let r,th =
         match nd.kind with
           0 -> i,ASSUME (hyp_m qi i)
         | 1 -> j,ASSUME (hyp_n qi j)
         | 2 -> nd.c1 mod q,const_res qi nd.c1
         | 3 ->
             let a = getr nd.c1 in
             (q - a) mod q,
             cut (gett nd.c1) (INST [g.nodes.(nd.c1).tm,xv] (neg_lemma qi a))
         | 7 ->
             let a = getr nd.c1 in
             powmod a nd.c2 q,
             cut (gett nd.c1)
                 (INST [g.nodes.(nd.c1).tm,xv] (pow_lemma qi a nd.c2))
         | kd ->
             let a = getr nd.c1 and b = getr nd.c2 in
             let lem,r =
               if kd = 4 then add_lemma qi a b,(a + b) mod q
               else if kd = 5 then sub_lemma qi a b,(a + q - b) mod q
               else mul_lemma qi a b,(a * b) mod q in
             r,
             cut (gett nd.c2) (cut (gett nd.c1)
               (INST [g.nodes.(nd.c1).tm,xv; g.nodes.(nd.c2).tm,yv] lem)) in
       count_ops := !count_ops + 1;
       if s = 0 then (cr.(k) <- r; ct.(k) <- th)
       else if s = 1 then (mr.(k) <- r; mt.(k) <- th)
       else (br.(k) <- r; bt.(k) <- th))
  done;
  (getr fm.fz,gett fm.fz,getr fm.fy,gett fm.fy)

(* ------------------------------------------------------------------------- *)
(* The theorem of a class: m rem &q = &i, &n rem &q = &j |- ..._ok f m n, by *)
(* a common divisor q of the two values (gcd = true) or because the equation *)
(* is impossible modulo q.                                                   *)
(* ------------------------------------------------------------------------- *)

let count_class = ref 0

let class_thm =
  let g_sp = sp BEAL_EDWARDS_SEARCH_BOX_KILLG
  and r_sp = sp BEAL_EDWARDS_SEARCH_BOX_KILLR2 in
  fun fm gcd q i j ->
    let qi = modix q in
    let key = ((qi * 4096 + i) * 4096 + j) * 2 + (if gcd then 1 else 0) in
    try Hashtbl.find fm.fclass key with Not_found ->
    let a,tha,b,thb = eval_class fm qi i j in
    let ztm = fm.fg.nodes.(fm.fz).tm and ytm = fm.fg.nodes.(fm.fy).tm in
    let th =
      if gcd then
        (if a <> 0 || b <> 0 then failwith "class_thm: no common divisor";
         MP (MP (MP (inst g_sp [num q; ztm; ytm]) tha) thb) (le 2 q))
      else
        (let a5 = powmod a 5 q and b3 = powmod b 3 q in
         let t = (2 * q - a5 - b3) mod q in
         let s = (b3 + t) mod q in
         let ri = resinfo q in
         if ri.rset.(t) then failwith "class_thm: a fourth power" else
         MP (MP (MP (MP (MP (MP (MP (MP (inst r_sp
           [num q; num a; num b; num a5; num b3; num t; num s; ztm; ytm])
           (expf qi a 5)) (expf qi b 3)) (addf qi b3 t)) (addf qi a5 s))
           (lt t q)) (nonres q t)) tha) thb) in
    let th' = MP fm.fok th in
    count_class := !count_class + 1;
    (Hashtbl.add fm.fclass key th'; th')

(* ------------------------------------------------------------------------- *)
(* The points. |- &m0 rem &q = &i and |- &n0 rem &q = &j for the numerals    *)
(* of a point; the theorem of a point, |- ..._ok f (&m0) n0, from that of    *)
(* its class.                                                                *)
(* ------------------------------------------------------------------------- *)

let mterm m0 =
  if m0 < 0 then mk_comb(ineg_tm,inum (-m0)) else inum m0

let mres =
  let memo : (int,thm) Hashtbl.t = Hashtbl.create 2000 in
  fun qi m0 ->
    let key = qi * 4096 + (m0 + 2048) in
    try Hashtbl.find memo key with Not_found ->
    let q = modval.(qi) in
    let th =
      if m0 >= 0 then const_res qi m0 else
      let a = (-m0) mod q in
      cut (const_res qi (-m0)) (INST [inum (-m0),xv] (neg_lemma qi a)) in
    (Hashtbl.add memo key th; th)

let point_of_class fm gcd q m0 n0 =
  let qi = modix q in
  let i = ((m0 mod q) + q) mod q and j = n0 mod q in
  let th = class_thm fm gcd q i j in
  cut (const_res qi n0)
      (cut (mres qi m0) (INST [mterm m0,mv; num n0,nv] th))

(* the theorem of a point, |- ..._ok f (&m0) n0, by exact evaluation, for a  *)
(* value 0 or a sum z^5 + y^3 >= 0                                           *)

let point_exact fm m0 n0 =
  let th0 = INST [mterm m0,mv; num n0,nv] fm.fpair in
  let th1 = CONV_RULE (RAND_CONV INT_REDUCE_CONV) th0 in
  let ztm,ytm = dest_pair(rand(concl th1)) in
  let goal = mk_comb(not_c,
    mk_comb(mk_comb(bad_c,mk_comb(fst_tm,lhand(concl th1))),
            mk_comb(snd_tm,lhand(concl th1)))) in
  let eq = REWRITE_CONV[th1; FST; SND] goal in
  let zero = izero_tm in
  let th2 =
    if ztm = zero then SPEC ytm (CONJUNCT1 BEAL_EDWARDS_SEARCH_BOX_KILLZ)
    else if ytm = zero then
      SPEC ztm (CONJUNCT2 BEAL_EDWARDS_SEARCH_BOX_KILLZ)
    else
      (let th3 = SPECL [ztm; ytm] BEAL_EDWARDS_SEARCH_BOX_KILLS in
       MP th3 (EQT_ELIM(INT_REDUCE_CONV(lhand(concl th3))))) in
  MP (SPECL [fm.fterm; mterm m0; num n0] BEAL_EDWARDS_SEARCH_BOX_OK)
     (EQ_MP (SYM eq) th2)

(* ------------------------------------------------------------------------- *)
(* The search for the reason at a point (ordinary OCaml, exact values).      *)
(* ------------------------------------------------------------------------- *)

let small_primes = [2; 3; 5; 7; 11; 13; 17; 19; 23; 29; 31; 37; 41; 43; 47]

let is_prime n =
  n >= 2 && (let rec go d = d * d > n || (n mod d <> 0 && go (d + 1)) in go 2)

(* the moduli for the equation: 16, then the primes that are 1 modulo 4 *)

let res_moduli =
  let l = ref [] in
  for p = 1000 downto 5 do
    if is_prime p && p mod 4 = 1 then l := p :: (!l)
  done;
  16 :: (!l)

let fourth_memo : (int,bool array) Hashtbl.t = Hashtbl.create 100

let fourths q =
  try Hashtbl.find fourth_memo q with Not_found ->
    (let a = fourth_set q in Hashtbl.add fourth_memo q a; a)

let num_mod x q =
  Num.int_of_num (Num.mod_num x (Num.num_of_int q))

let count_gcd = ref 0 and count_res = ref 0 and count_exact = ref 0
and count_point = ref 0

let point_thm fm m0 n0 =
  let v = exact_values fm.fg m0 n0 in
  let zv = v.(fm.fz) and yv = v.(fm.fy) in
  count_point := !count_point + 1;
  let rec common l = match l with
      [] -> 0
    | p::rest -> if num_mod zv p = 0 && num_mod yv p = 0 then p
                 else common rest in
  let p = common small_primes in
  if p > 0 then (count_gcd := !count_gcd + 1; point_of_class fm true p m0 n0)
  else
    let rec find l = match l with
        [] -> 0
      | q::rest ->
          let a = num_mod zv q and b = num_mod yv q in
          let t = (2 * q - powmod a 5 q - powmod b 3 q) mod q in
          if (fourths q).(t) then find rest else q in
    let q = find res_moduli in
    if q > 0 then
      (count_res := !count_res + 1; point_of_class fm false q m0 n0)
    else
      let s = Num.add_num (Num.power_num zv (Num.num_of_int 5))
                          (Num.power_num yv (Num.num_of_int 3)) in
      if Num.sign_num zv = 0 || Num.sign_num yv = 0 || Num.sign_num s >= 0
      then (count_exact := !count_exact + 1; point_exact fm m0 n0)
      else failwith ("point_thm: no reason at m = " ^ string_of_int m0 ^
                     " n = " ^ string_of_int n0)

end;;

(* ------------------------------------------------------------------------- *)
(* The 33 forms: for each, the 816 points of the box (a point that is not    *)
(* coprime has nothing to prove), then the statement.                        *)
(* ------------------------------------------------------------------------- *)

let BEAL_EDWARDS_SEARCH_BOX_ALL =
  let t0 = Sys.time() in
  let bdef = beal_edwards_search_box_forms in
  let bltm = rand(concl bdef) in
  let forms = dest_list bltm in
  let fty = type_of (hd forms) in
  let ok_c = `beal_edwards_search_box_ok` in
  let mterm = Beal_edwards_search_box.mterm in
  let ntm k = Beal_edwards_search_box.num k in
  let gcd a b =
    Num.int_of_num (gcd_num (Num.num_of_int a) (Num.num_of_int b)) in
  (* the points that are not coprime: |- ok v (&m0) n0 with v free *)
  let vv = mk_var("v",fty) in
  let imul_tm = `( * ):int->int->int` and iofnum_tm = `int_of_num`
  and num_ty = `:num` and int_ty = `:int` in
  let dvd d c =
    (* |- &d divides c for an integer numeral c *)
    let dtm = mk_intconst (Num.num_of_int d) in
    let k = mk_intconst (quo_num (dest_intconst c) (Num.num_of_int d)) in
    MP (SPECL [dtm; k; c] BEAL_EDWARDS_SEARCH_BOX_DIVIDES)
       (INT_MUL_CONV (mk_binop imul_tm dtm k)) in
  let noncoprime = Array.init 51 (fun mi -> Array.init 16 (fun n0 ->
    let m0 = mi - 25 in
    let g = gcd (abs m0) n0 in
    if g = 1 then TRUTH else
    let d = if g = 0 then 2 else
            (let rec sp k = if g mod k = 0 then k else sp (k + 1) in sp 2) in
    let th0 = SPECL [vv; mterm m0; ntm n0; ntm d]
                    BEAL_EDWARDS_SEARCH_BOX_OK_NC in
    MP (MP (MP th0 (EQT_ELIM(NUM_LE_CONV(lhand(concl th0)))))
           (dvd d (mterm m0)))
       (dvd d (mk_comb(iofnum_tm,ntm n0))))) in
  (* lists *)
  let allc ty = INST_TYPE [ty,hd(type_vars_in_term (concl ALL))] ALL in
  let all_chain ty ptm (els : term list) (ths : thm list) =
    (* |- ALL ptm [els] from the theorems |- ptm el *)
    let ac = allc ty in
    let nilc = CONJUNCT1 ac and consc = CONJUNCT2 ac in
    let pvar = rand(rator(lhand(concl nilc))) in
    let hvar = lhand(rand(lhand(concl consc)))
    and tvar = rand(rand(lhand(concl consc))) in
    itlist (fun (e,th) acc ->
        let t = rand(concl acc) in
        EQ_MP (SYM (INST [ptm,pvar; e,hvar; t,tvar] consc)) (CONJ th acc))
      (zip els ths) (EQT_ELIM (INST [ptm,pvar] nilc)) in
  let mdef = beal_edwards_search_box_ms
  and ndef = beal_edwards_search_box_ns in
  let mels = dest_list (rand(concl mdef))
  and nels = dest_list (rand(concl ndef)) in
  let mm = mk_var("m",int_ty) in
  let one f =
    let fm = Beal_edwards_search_box.make_form f in
    let okf = mk_comb(ok_c,f) in
    let rows = map (fun mi ->
      let m0 = mi - 25 in
      let mt = el mi mels in
      let pm = mk_comb(okf,mt) in
      let ths = map (fun n0 ->
        if gcd (abs m0) n0 <> 1 then INST [f,vv] noncoprime.(mi).(n0) else
        Beal_edwards_search_box.point_thm fm m0 n0) (0 -- 15) in
      let ath = all_chain num_ty pm nels ths in
      EQ_MP (AP_TERM (rator(concl ath)) (SYM ndef)) ath) (0 -- 50) in
    let inner = mk_abs(mm,mk_comb(mk_comb(
       rator(rator(concl(hd rows))),mk_comb(okf,mm)),lhand(concl ndef))) in
    let rows' = map2 (fun mt th ->
      EQ_MP (SYM (BETA_CONV (mk_comb(inner,mt)))) th) mels rows in
    let ath = all_chain int_ty inner mels rows' in
    let ath' = EQ_MP (AP_TERM (rator(concl ath)) (SYM mdef)) ath in
    MP (SPEC f BEAL_EDWARDS_SEARCH_BOX_COVER) ath' in
  let ths = map one forms in
  (* |- ALL (\v. !m n. ...) forms, then the statement with MEM *)
  let body = concl(SPEC vv BEAL_EDWARDS_SEARCH_BOX_COVER) in
  let ptm = mk_abs(vv,rand body) in
  let ths' = map2 (fun f th ->
    EQ_MP (SYM (BETA_CONV (mk_comb(ptm,f)))) th) forms ths in
  let allth = all_chain fty ptm forms ths' in
  let th1 = EQ_MP (SYM (ISPECL [ptm; bltm] ALL_MEM)) allth in
  let th2 = CONV_RULE (BINDER_CONV (RAND_CONV BETA_CONV)) th1 in
  let th3 = GEN_REWRITE_RULE (BINDER_CONV o LAND_CONV o RAND_CONV)
              [SYM bdef] th2 in
  Printf.printf
    "box: %d forms, %d points, %d with a common divisor, %d excluded by a \
     modulus, %d by exact values, %d classes, %d operations, %d moduli, \
     %.1f s\n%!"
    (length forms) (!Beal_edwards_search_box.count_point)
    (!Beal_edwards_search_box.count_gcd) (!Beal_edwards_search_box.count_res)
    (!Beal_edwards_search_box.count_exact)
    (!Beal_edwards_search_box.count_class)
    (!Beal_edwards_search_box.count_ops) (!Beal_edwards_search_box.nmod)
    (Sys.time() -. t0);
  th3;;

let BEAL_EDWARDS_SEARCH_BOX = prove
 (`!(v:beal_edwards_form_int) (m:int) (n:num).
        MEM v beal_edwards_search_box_forms /\
        abs m <= &25 /\ n <= 15 /\ coprime(m,&n)
        ==> ~beal_edwards_bad (FST (beal_edwards_eval_int v m n))
                              (SND (beal_edwards_eval_int v m n))`,
  ASM_SMT_TAC[BEAL_EDWARDS_SEARCH_BOX_ALL]);;
