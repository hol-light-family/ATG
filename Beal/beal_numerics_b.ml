(* ========================================================================= *)
(* Rational interval arithmetic for closed real terms, second part: the      *)
(* rules.                                                                    *)
(*                                                                           *)
(* The interface of the tool, with examples, is described in the header of   *)
(* Beal/beal_numerics.ml; the lemmas are in Beal/beal_numerics_a.ml. This    *)
(* file contains no theorem of its own: it is the OCaml code that applies    *)
(* the lemmas to numerals (every step is an inference).                      *)
(*                                                                           *)
(* Contents.                                                                 *)
(* Part 7. Numbers (bit lengths, outward rounding, integer roots, floats     *)
(*   for first guesses), numerals, evaluation of numeral expressions.        *)
(* Part 8. The exponential at a dyadic point: beal_num_exp_core (the series  *)
(*   for 0 < z <= 1), beal_num_exp_point (halving and squaring).             *)
(* Part 9. Rounding of an enclosure; the rules beal_num_exp_rule and         *)
(*   beal_num_log_rule; the enclosure of log 2 (beal_num_log2).              *)
(* Part 10. The rules of the arithmetic operations, of sqrt and of root.     *)
(* Part 11. The evaluation of a term (beal_num_enc): exact values            *)
(*   |- t = c or enclosures |- l <= t /\ t <= u, the control of the sizes    *)
(*   (beal_num_trim), the table of results at rational constants.            *)
(*                                                                           *)
(* The OCaml functions on floats are written with Stdlib or Float (sqrt is   *)
(* also the name of a theorem of HOL Light, and a file may shadow exp or     *)
(* log), and Num.int_of_num is the function (int_of_num is a theorem).       *)
(* Priority: num (real quantities are annotated).                            *)
(* ========================================================================= *)

needs "Beal/pbeal_prelude.ml";;
needs "Beal/beal_numerics_a.ml";;

prioritize_real();;
prioritize_num();;

(* ------------------------------------------------------------------------- *)
(* Part 7. OCaml support: numbers, numerals, small evaluators.               *)
(* ------------------------------------------------------------------------- *)

let beal_num_pow2 k = power_num (num 2) (num k);;

(* Number of bits of a positive integer n: 2^(k-1) <= n < 2^k. *)

let beal_num_bitlen =
  let rec adjust k n =
    if beal_num_pow2 k <=/ n then adjust (k + 1) n else k in
  fun n ->
    if n <=/ num 0 then 0 else
    let d = String.length(string_of_num n) in
    adjust (int_of_float(float_of_int(d - 1) *. 3.32192)) n;;

let beal_num_scale n t =
  if t >= 0 then n */ beal_num_pow2 t else n // beal_num_pow2 (-t);;

let beal_num_floor_scaled q t = floor_num(beal_num_scale q t);;

let beal_num_ceil_scaled q t =
  minus_num(floor_num(beal_num_scale (minus_num q) t));;

(* An integer e with 2^(e-1) < |q| < 2^(e+1), for q nonzero. *)

let beal_num_expo q =
  let a,b = numdom(abs_num q) in beal_num_bitlen a - beal_num_bitlen b;;

(* Outward rounding to dyadic numbers with about p significant bits. *)

let beal_num_round_down p q =
  if q =/ num 0 then q else
  let t = p - beal_num_expo q in
  beal_num_scale (beal_num_floor_scaled q t) (-t);;

let beal_num_round_up p q = minus_num(beal_num_round_down p (minus_num q));;

(* Sizes of a rational a/b in lowest terms: the bits of a and of b without   *)
(* their factors of two (so that 2^240 and 1/2^100 are small).               *)

let beal_num_odd_bits n =
  if n =/ num 0 then 0 else
  let k = beal_num_bitlen n in
  beal_num_bitlen(quo_num n (gcd_num n (beal_num_pow2 k)));;

let beal_num_sigbits q =
  let a,b = numdom(abs_num q) in
  max (beal_num_odd_bits a) (beal_num_odd_bits b);;

(* The ends of an enclosure are rounded when they have more than about       *)
(* twice the working precision pw, or a large odd denominator (sums of such  *)
(* fractions are expensive).                                                 *)

let beal_num_big_end pw q =
  let a,b = numdom(abs_num q) in
  let db = beal_num_odd_bits b in
  db > 32 || max (beal_num_odd_bits a) db > 2 * pw + 8;;

let beal_num_is_even n = mod_num n (num 2) =/ num 0;;

(* Floats, only used for first guesses. *)

let beal_num_to_float q =
  if q =/ num 0 then 0.0 else
  let s = 60 - beal_num_expo (abs_num q) in
  let n = beal_num_floor_scaled (abs_num q) s in
  let f = ldexp (float_of_num n) (-s) in
  if q </ num 0 then -. f else f;;

let beal_num_of_float f =
  let a = num_of_string(Printf.sprintf "%.0f" (abs_float f)) in
  if f < 0.0 then minus_num a else a;;

(* Integer roots: the largest r with r^n <= s, for integers s >= 0, n >= 1. *)

let beal_num_iroot n s =
  if s </ num 2 || n = 1 then s else
  let nn = num n and n1 = num(n - 1) in
  let rec iter x =
    let y = quo_num (n1 */ x +/ quo_num s (power_num x n1)) nn in
    if y >=/ x then x else iter y in
  iter (beal_num_pow2 ((beal_num_bitlen s + n - 1) / n));;

(* Terms. *)

let beal_num_real_ty = `:real`;;
let beal_num_amp_tm = `real_of_num`;;
let beal_num_mk_real n = mk_comb(beal_num_amp_tm,mk_numeral n);;
let beal_num_mk_binop op a b = mk_comb(mk_comb(op,a),b);;

let beal_num_mul_tm = `( * ):num->num->num`
and beal_num_add_tm = `( + ):num->num->num`
and beal_num_le_tm = `( <= ):num->num->bool`
and beal_num_lt_tm = `( < ):num->num->bool`
and beal_num_zero_tm = `0`;;

let beal_num_rle_tm = `( <= ):real->real->bool`
and beal_num_rlt_tm = `( < ):real->real->bool`
and beal_num_rdiv_tm = `( / ):real->real->real`
and beal_num_rneg_tm = `( -- ):real->real`
and beal_num_rzero_tm = `&0:real`;;

let beal_num_mk_rle = beal_num_mk_binop beal_num_rle_tm
and beal_num_mk_rlt = beal_num_mk_binop beal_num_rlt_tm
and beal_num_mk_rdiv = beal_num_mk_binop beal_num_rdiv_tm;;

(* &n / &m (not reduced). *)

let beal_num_mk_frac n m =
  beal_num_mk_rdiv (beal_num_mk_real n) (beal_num_mk_real m);;

(* Facts about numerals. *)

let beal_num_prove_mul a b =
  NUM_MULT_CONV(beal_num_mk_binop beal_num_mul_tm a b);;
let beal_num_prove_add a b =
  NUM_ADD_CONV(beal_num_mk_binop beal_num_add_tm a b);;
let beal_num_prove_le a b =
  EQT_ELIM(NUM_LE_CONV(beal_num_mk_binop beal_num_le_tm a b));;
let beal_num_prove_lt a b =
  EQT_ELIM(NUM_LT_CONV(beal_num_mk_binop beal_num_lt_tm a b));;
let beal_num_prove_nz a =
  EQF_ELIM(NUM_EQ_CONV(mk_eq(a,beal_num_zero_tm)));;
let beal_num_prove_pos a = beal_num_prove_lt beal_num_zero_tm a;;

(* Evaluation of an expression of numerals with + and *, and proof of an    *)
(* inequality e1 <= e2 between two of them.                                  *)

let rec beal_num_ev tm =
  if is_numeral tm then REFL tm else
  let lop,r = dest_comb tm in
  let op,l = dest_comb lop in
  let th = MK_COMB(AP_TERM op (beal_num_ev l),beal_num_ev r) in
  let tm' = rand(concl th) in
  TRANS th (if op = beal_num_mul_tm then NUM_MULT_CONV tm'
            else if op = beal_num_add_tm then NUM_ADD_CONV tm'
            else failwith "beal_num_ev");;

let beal_num_ev_le tm =
  let lop,r = dest_comb tm in
  let op,l = dest_comb lop in
  let th = MK_COMB(AP_TERM op (beal_num_ev l),beal_num_ev r) in
  EQ_MP (SYM th) (EQT_ELIM(NUM_LE_CONV(rand(concl th))));;

(* Facts about rational constants. *)

let beal_num_rat_le a b = EQT_ELIM(REAL_RAT_LE_CONV(beal_num_mk_rle a b));;
let beal_num_rat_lt a b = EQT_ELIM(REAL_RAT_LT_CONV(beal_num_mk_rlt a b));;

(* A lemma !v1 ... vn. A ==> B as a rule: terms for v1 ... vn and a theorem *)
(* of A give B.                                                              *)

let beal_num_mk_rule th =
  let vs = fst(strip_forall(concl th)) in
  let th' = SPEC_ALL th in
  fun tms hyp -> MP (INST (zip tms vs) th') hyp;;

(* The parts l, x, u of a theorem |- l <= x /\ x <= u. *)

let beal_num_dest_iv th =
  let c = concl th in
  let lx = lhand c in
  lhand lx,rand lx,rand(rand c);;

(* ------------------------------------------------------------------------- *)
(* Part 8. The exponential at a dyadic point.                                *)
(* ------------------------------------------------------------------------- *)

let beal_num_guard = 8;;

(* beal_num_exp_core zn dzn dn odd, for integers 0 < zn <= dzn and dn > 0,  *)
(* returns |- &el / &dn <= exp(&zn / &dzn) /\ exp(&zn / &dzn) <= &eu / &dn  *)
(* with el, eu (odd if the flag is set).                                     *)

let beal_num_exp_core =
  let step_base = SPEC_ALL BEAL_NUM_EXP_STEP
  and fin_base = SPEC_ALL BEAL_NUM_EXP_FINAL
  and init_rule = beal_num_mk_rule BEAL_NUM_EXP_INIT in
  let v s = mk_var(s,`:num`) in
  let jv = v "j" and dzv = v "dz" and zv = v "z" and dv = v "d"
  and tlv = v "tl" and slv = v "sl" and ev = v "e" and fv = v "f"
  and jdv = v "jd" and mlv = v "ml" and plv = v "pl" and rv = v "r"
  and tl'v = v "tl'" and sl'v = v "sl'" and f'v = v "f'"
  and su'v = v "su'" in
  let step_tbl = Hashtbl.create 64 and fin_tbl = Hashtbl.create 64
  and jd_tbl = Hashtbl.create 256 in
  let step_thm j =
    try Hashtbl.find step_tbl j with Not_found ->
      let e = if j = 0 then 0 else 2 and f = 2 * j in
      let th1 = INST [mk_small_numeral j,jv; mk_small_numeral e,ev;
                      mk_small_numeral f,fv; mk_small_numeral (f + 2),f'v]
                     step_base in
      let th2 = MP th1 (EQT_ELIM(NUM_REDUCE_CONV(lhand(concl th1)))) in
      let th3 = CONV_RULE(DEPTH_CONV NUM_SUC_CONV) th2 in
      Hashtbl.add step_tbl j th3; th3
  and fin_thm j =
    try Hashtbl.find fin_tbl j with Not_found ->
      let e = if j = 0 then 0 else 2 and f = 2 * j in
      let th = INST [mk_small_numeral j,jv; mk_small_numeral e,ev;
                     mk_small_numeral f,fv] fin_base in
      Hashtbl.add fin_tbl j th; th
  and jd_thm j dzs dztm =
    try Hashtbl.find jd_tbl (j,dzs) with Not_found ->
      let th = beal_num_prove_mul (mk_small_numeral (j + 1)) dztm in
      Hashtbl.add jd_tbl (j,dzs) th; th in
  fun zn dzn dn odd ->
    let ztm = mk_numeral zn and dztm = mk_numeral dzn
    and dtm = mk_numeral dn in
    let nzd = beal_num_prove_nz dtm in
    let side = CONJ (beal_num_prove_nz dztm)
                    (CONJ nzd (beal_num_prove_le ztm dztm)) in
    let th0 = init_rule [dztm; ztm; dtm] nzd in
    let common = [dztm,dzv; ztm,zv; dtm,dv] in
    let dzs = string_of_num dzn in
    let rec loop j tl tltm sl sltm th =
      if j > 0 && tl <=/ num 8 then j,tl,tltm,sl,sltm,th else
      let jdth = jd_thm j dzs dztm in
      let jdtm = rand(concl jdth) in
      let jd = num(j + 1) */ dzn in
      let mlth = beal_num_prove_mul ztm tltm in
      let mltm = rand(concl mlth) in
      let ml = zn */ tl in
      let tl' = quo_num ml jd in
      let r = ml -/ tl' */ jd in
      let tl'tm = mk_numeral tl' and rtm = mk_numeral r in
      let plth = beal_num_prove_mul tl'tm jdtm in
      let pltm = rand(concl plth) in
      let rth = beal_num_prove_add pltm rtm in
      let ltth = beal_num_prove_lt rtm jdtm in
      let slth = beal_num_prove_add sltm tl'tm in
      let sl'tm = rand(concl slth) in
      let hyp =
        CONJ side (CONJ th (CONJ jdth (CONJ mlth (CONJ plth
          (CONJ rth (CONJ ltth slth)))))) in
      let th' =
        MP (INST ([tltm,tlv; sltm,slv; jdtm,jdv; mltm,mlv; pltm,plv;
                   rtm,rv; tl'tm,tl'v; sl'tm,sl'v] @ common)
                 (step_thm j)) hyp in
      loop (j + 1) tl' tl'tm (sl +/ tl') sl'tm th' in
    let j,tl,tltm,sl,sltm,th = loop 0 dn dtm dn dtm th0 in
    let e = if j = 0 then 0 else 2 and f = 2 * j in
    let lo = if odd && beal_num_is_even sl then sl -/ num 1 else sl in
    let hi0 = sl +/ num f +/ num 2 */ (tl +/ num e) in
    let hi = if odd && beal_num_is_even hi0 then hi0 +/ num 1 else hi0 in
    let lotm = mk_numeral lo and hitm = mk_numeral hi in
    let fth = INST ([tltm,tlv; sltm,slv; lotm,sl'v; hitm,su'v] @ common)
                   (fin_thm j) in
    let h1 = beal_num_prove_le lotm sltm in
    let h2 = beal_num_ev_le (rand(rand(rand(lhand(concl fth))))) in
    MP fth (CONJ side (CONJ th (CONJ h1 h2))),lo,hi;;

(* beal_num_exp_point zn dzn pp odd, for integers zn > 0 and dzn a power of *)
(* two, returns a theorem of the same form, the numerators and the working  *)
(* denominator dn (2^pp, or larger when zn > dzn: argument halving and      *)
(* squaring).                                                                *)

let beal_num_exp_point =
  let square = beal_num_mk_rule BEAL_NUM_EXP_SQUARE in
  let two_tm = `2` in
  fun zn dzn pp odd ->
    if zn <=/ dzn then
      let dn = beal_num_pow2 pp in
      let th,lo,hi = beal_num_exp_core zn dzn dn odd in th,lo,hi,dn
    else
      let k = beal_num_bitlen(ceiling_num(zn // dzn) -/ num 1) in
      let dn = beal_num_pow2 (pp + k + 2) in
      let dtm = mk_numeral dn in
      let nzd = beal_num_prove_nz dtm in
      let ztm = mk_numeral zn in
      let th0,lo0,hi0 =
        beal_num_exp_core zn (dzn */ beal_num_pow2 k) dn false in
      let rec squares i th cl cu =
        if i = 0 then th,cl,cu else
        let dz = dzn */ beal_num_pow2 (i - 1) in
        let dztm = mk_numeral dz in
        let dz2th = beal_num_prove_mul two_tm dztm in
        let dz2tm = rand(concl dz2th) in
        let last = odd && i = 1 in
        let cl0 = quo_num (cl */ cl) dn in
        let cl' = if last && beal_num_is_even cl0 then cl0 -/ num 1
                  else cl0 in
        let cu0 = ceiling_num((cu */ cu) // dn) in
        let cu' = if last && beal_num_is_even cu0 then cu0 +/ num 1
                  else cu0 in
        let cltm = mk_numeral cl and cutm = mk_numeral cu
        and cl'tm = mk_numeral cl' and cu'tm = mk_numeral cu' in
        let h1 = beal_num_ev_le
          (beal_num_mk_binop beal_num_le_tm
            (beal_num_mk_binop beal_num_mul_tm cl'tm dtm)
            (beal_num_mk_binop beal_num_mul_tm cltm cltm))
        and h2 = beal_num_ev_le
          (beal_num_mk_binop beal_num_le_tm
            (beal_num_mk_binop beal_num_mul_tm cutm cutm)
            (beal_num_mk_binop beal_num_mul_tm cu'tm dtm)) in
        let th' = square [ztm; dztm; dz2tm; dtm; cltm; cutm; cl'tm; cu'tm]
          (CONJ (beal_num_prove_nz dztm) (CONJ nzd (CONJ dz2th
             (CONJ th (CONJ h1 h2))))) in
        squares (i - 1) th' cl' cu' in
      let th,lo,hi = squares k th0 lo0 hi0 in
      th,lo,hi,dn;;
(* ------------------------------------------------------------------------- *)
(* Part 9. Enclosures (the theorem |- l <= x /\ x <= u with the values of    *)
(* l and u) and the rules for exp and log.                                   *)
(* ------------------------------------------------------------------------- *)

(* Outward rounding of the ends for which the test holds, to dyadic numbers  *)
(* with about pw significant bits.                                           *)

let beal_num_round_rule =
  let rule = beal_num_mk_rule BEAL_NUM_IV_ROUND in
  fun pw test (th,ql,qu) ->
    let bl = test ql and bu = test qu in
    if not bl && not bu then (th,ql,qu) else
    let ql' = if bl then beal_num_round_down pw ql else ql
    and qu' = if bu then beal_num_round_up pw qu else qu in
    let l,x,u = beal_num_dest_iv th in
    let l' = if bl then term_of_rat ql' else l
    and u' = if bu then term_of_rat qu' else u in
    let h1 = if bl then beal_num_rat_le l' l else SPEC l REAL_LE_REFL
    and h2 = if bu then beal_num_rat_le u u' else SPEC u REAL_LE_REFL in
    rule [x;l;u;l';u'] (CONJ h1 (CONJ h2 th)),ql',qu';;

(* exp x from an enclosure of x. *)

let beal_num_exp_limit = ref 2048;;

let beal_num_exp_rule =
  let lower_pos = beal_num_mk_rule BEAL_NUM_EXP_LOWER_POS
  and upper_pos = beal_num_mk_rule BEAL_NUM_EXP_UPPER_POS
  and lower_neg = beal_num_mk_rule BEAL_NUM_EXP_LOWER_NEG
  and upper_neg = beal_num_mk_rule BEAL_NUM_EXP_UPPER_NEG
  and ge_1 = beal_num_mk_rule BEAL_NUM_EXP_GE_1
  and le_1 = beal_num_mk_rule BEAL_NUM_EXP_LE_1
  and widen = beal_num_mk_rule BEAL_NUM_EXP_WIDEN in
  let mk_nle = beal_num_mk_binop beal_num_le_tm
  and mk_nmul = beal_num_mk_binop beal_num_mul_tm
  and mk_nadd = beal_num_mk_binop beal_num_add_tm
  and one_tm = `1` in
  fun p (th,ql,qu) ->
    let pp = p + beal_num_guard in
    let l,x,u = beal_num_dest_iv th in
    let mag = max_num (abs_num ql) (abs_num qu) in
    if mag >/ num(!beal_num_exp_limit) then
      failwith("beal_num: exp of an argument that is too large: " ^
               string_of_term x) else
    let dz = beal_num_pow2 pp in
    let dztm = mk_numeral dz in
    let zl = floor_num(ql */ dz) and zu = ceiling_num(qu */ dz) in
    let thl = CONJUNCT1 th and thu = CONJUNCT2 th in
    (* bounds at z1 > 0 (lower) and at z1 + kk (upper) *)
    let pair z1 kk =
      let th1,el,eu,d = beal_num_exp_point z1 dz pp true in
      let z1tm = mk_numeral z1 and dtm = mk_numeral d in
      if kk =/ num 0 then
        z1tm,CONJUNCT1 th1,el,dtm,d,z1tm,CONJUNCT2 th1,eu,dtm,d
      else if kk */ kk <=/ dz then
        let z2tm = mk_numeral(z1 +/ kk) and kktm = mk_numeral kk
        and eutm = mk_numeral eu in
        let eu0 = ceiling_num((eu */ (dz +/ kk +/ num 1)) // dz) in
        let eu' = if beal_num_is_even eu0 then eu0 +/ num 1 else eu0 in
        let eu'tm = mk_numeral eu' in
        let h1 = beal_num_ev_le (mk_nle (mk_nmul kktm kktm) dztm)
        and h2 = beal_num_prove_add z1tm kktm
        and h3 = beal_num_ev_le
          (mk_nle (mk_nmul eutm (mk_nadd dztm (mk_nadd kktm one_tm)))
                  (mk_nmul eu'tm dztm)) in
        let th2 = widen [z1tm; kktm; z2tm; dztm; dtm; eutm; eu'tm]
          (CONJ (beal_num_prove_nz dztm) (CONJ (beal_num_prove_nz dtm)
            (CONJ h1 (CONJ h2 (CONJ (CONJUNCT2 th1) h3))))) in
        z1tm,CONJUNCT1 th1,el,dtm,d,z2tm,th2,eu',dtm,d
      else
        let th2,_,eu2,d2 = beal_num_exp_point (z1 +/ kk) dz pp true in
        z1tm,CONJUNCT1 th1,el,dtm,d,
        mk_numeral(z1 +/ kk),CONJUNCT2 th2,eu2,mk_numeral d2,d2 in
    let lower_at_neg z2tm thhi eu dtm d =
      (* thhi: exp(&z2 / &dz) <= &eu / &d; x >= l >= -z2/dz *)
      let h = beal_num_rat_le
        (beal_num_mk_rdiv (mk_comb(beal_num_rneg_tm,
           mk_comb(beal_num_amp_tm,z2tm))) (beal_num_mk_real dz)) l in
      lower_neg [x; l; z2tm; dztm; dtm; mk_numeral eu]
        (CONJ h (CONJ thl thhi)),d // eu
    and upper_at_neg z1tm thlo el dtm d =
      let h = beal_num_rat_le u
        (beal_num_mk_rdiv (mk_comb(beal_num_rneg_tm,
           mk_comb(beal_num_amp_tm,z1tm))) (beal_num_mk_real dz)) in
      let eltm = mk_numeral el in
      upper_neg [x; u; z1tm; dztm; dtm; eltm]
        (CONJ (beal_num_prove_pos eltm) (CONJ (beal_num_prove_nz dtm)
          (CONJ thu (CONJ h thlo)))),d // el
    and lower_at_pos z1tm thlo el dtm d =
      let h = beal_num_rat_le
        (beal_num_mk_rdiv (mk_comb(beal_num_amp_tm,z1tm))
                          (beal_num_mk_real dz)) l in
      let ltm = beal_num_mk_rdiv (beal_num_mk_real el)
                                 (mk_comb(beal_num_amp_tm,dtm)) in
      lower_pos [x; l; z1tm; dztm; ltm] (CONJ h (CONJ thl thlo)),el // d
    and upper_at_pos z2tm thhi eu dtm d =
      let h = beal_num_rat_le u
        (beal_num_mk_rdiv (mk_comb(beal_num_amp_tm,z2tm))
                          (beal_num_mk_real dz)) in
      let utm = beal_num_mk_rdiv (beal_num_mk_real eu)
                                 (mk_comb(beal_num_amp_tm,dtm)) in
      upper_pos [x; u; z2tm; dztm; utm] (CONJ thu (CONJ h thhi)),eu // d in
    let (lth,lq),(uth,uq) =
      if zl >/ num 0 then
        let z1tm,thlo,el,dtm,d,z2tm,thhi,eu,dtm2,d2 = pair zl (zu -/ zl) in
        lower_at_pos z1tm thlo el dtm d,upper_at_pos z2tm thhi eu dtm2 d2
      else if zu </ num 0 then
        let z1tm,thlo,el,dtm,d,z2tm,thhi,eu,dtm2,d2 =
          pair (minus_num zu) (zu -/ zl) in
        lower_at_neg z2tm thhi eu dtm2 d2,upper_at_neg z1tm thlo el dtm d
      else
        (if zl =/ num 0 then
           (ge_1 [x; l] (CONJ (beal_num_rat_le beal_num_rzero_tm l) thl),
            num 1)
         else
           let z1tm,_,_,_,_,z2tm,thhi,eu,dtm2,d2 =
             pair (minus_num zl) (num 0) in
           lower_at_neg z2tm thhi eu dtm2 d2),
        (if zu =/ num 0 then
           (le_1 [x; u] (CONJ thu (beal_num_rat_le u beal_num_rzero_tm)),
            num 1)
         else
           let z1tm,_,_,_,_,z2tm,thhi,eu,dtm2,d2 = pair zu (num 0) in
           upper_at_pos z2tm thhi eu dtm2 d2) in
    CONJ lth uth,lq,uq;;

(* log x from an enclosure of x with a positive lower end. The flag forces  *)
(* the scaling exponent 0 (used for the constant log 2 itself).              *)

(* Fixed-point exponential outside the logic: about exp(g / 2^pp) * 2^pp.   *)

let beal_num_exp_fix pp g =
  let d = beal_num_pow2 pp in
  let a = abs_num g in
  let rec loop j t s =
    if t =/ num 0 then s else
    let t' = quo_num (t */ a) (num j */ d) in
    loop (j + 1) t' (s +/ t') in
  let s = loop 1 d d in
  if g </ num 0 then quo_num (d */ d) s else s;;

(* For the logarithm of m > 0: the scaling exponent e, the number of extra   *)
(* bits (when m is close to 1, so that the relative precision is kept) and  *)
(* the numerator g, for the denominator 2^(pp + extra), of a guess of       *)
(* log(m / 2^e).                                                             *)

let beal_num_log_guess pp m force =
  let e0 = if force then 0 else beal_num_expo m in
  let mf = beal_num_to_float (beal_num_scale m (-e0)) in
  let e = if force then 0 else if mf > 1.41421356 then e0 + 1
          else if mf < 0.70710678 then e0 - 1 else e0 in
  let m1 = beal_num_scale m (-e) in
  let dm = m1 -/ num 1 in
  if dm =/ num 0 then e,0,num 0 else
  let k = if e <> 0 then 0 else max 0 (-(beal_num_expo dm)) in
  let extra = min k 4096 in
  let pq = pp + extra in
  if k > 500 then e,extra,beal_num_floor_scaled dm pq else
  let round x =
    let fr,ip = modf x in
    if abs_float fr >= 0.5 then (if x < 0.0 then ip -. 1.0 else ip +. 1.0)
    else ip in
  let gf = log1p(beal_num_to_float dm) in
  if pp <= 50 then e,extra,beal_num_of_float(round(ldexp gf pq))
  else
    let d = beal_num_pow2 pq in
    let g0 = beal_num_of_float(round(ldexp gf (50 + extra))) */
             beal_num_pow2 (pp - 50) in
    let rec newton i g =
      if i = 0 then g else
      let ex = beal_num_exp_fix pq g in
      newton (i - 1) (g +/ floor_num((m1 */ d */ d) // ex) -/ d) in
    let rec iters b n = if b >= pq then n else iters (2 * b) (n + 1) in
    e,extra,newton (iters (45 + extra) 0 + 1) g0;;

let beal_num_log2_table = Hashtbl.create 16;;

let rec beal_num_log_rule =
  let lemma = beal_num_mk_rule BEAL_NUM_LOG_LEMMA
  and pow2_zero = SPEC_ALL BEAL_NUM_LOG_POW2_ZERO
  and pow2_pos = beal_num_mk_rule BEAL_NUM_LOG_POW2_POS
  and pow2_neg = beal_num_mk_rule BEAL_NUM_LOG_POW2_NEG
  and exp_zero = SPEC_ALL BEAL_NUM_EXP_ZERO
  and neg_point = beal_num_mk_rule BEAL_NUM_EXP_NEG_POINT
  and split = beal_num_mk_rule BEAL_NUM_LOG_SPLIT
  and div_1 = SPEC_ALL REAL_DIV_1 in
  let dv = `d:num` and xv = `x:real` in
  let two_tm = `2` in
  let mk_nle = beal_num_mk_binop beal_num_le_tm
  and mk_nmul = beal_num_mk_binop beal_num_mul_tm
  and mk_nadd = beal_num_mk_binop beal_num_add_tm
  and exp_tm = `EXP` in
  let frac_form tm =
    (* |- tm = &a / &b for a nonnegative rational constant tm *)
    if is_comb tm && rator tm = beal_num_amp_tm
    then SYM(INST [tm,xv] div_1) else REFL tm in
  let numer_conv_lo =
    LAND_CONV(LAND_CONV(LAND_CONV
      (RAND_CONV REAL_INT_SUB_CONV THENC REAL_INT_ADD_CONV)))
  and numer_conv_hi =
    RAND_CONV(RAND_CONV(LAND_CONV
      (RAND_CONV REAL_INT_ADD_CONV THENC REAL_INT_ADD_CONV))) in
  fun p force (th,ql,qu) ->
    let l,x,u = beal_num_dest_iv th in
    if ql <=/ num 0 then
      failwith("beal_num: log of an interval that is not positive: " ^
               string_of_term x) else
    let pp = p + beal_num_guard in
    if (qu -/ ql) */ beal_num_pow2 (pp / 2) >/ ql then
      (* a wide interval: the two ends separately *)
      let pt c q = let th = SPEC c REAL_LE_REFL in CONJ th th,q,q in
      let thl,lo,_ = beal_num_log_rule p force (pt l ql)
      and thu,_,hi = beal_num_log_rule p force (pt u qu) in
      let tlo,_,_ = beal_num_dest_iv thl and _,_,thi = beal_num_dest_iv thu in
      split [x; l; u; tlo; thi]
        (CONJ (beal_num_rat_lt beal_num_rzero_tm l)
              (CONJ th (CONJ (CONJUNCT1 thl) (CONJUNCT2 thu)))),lo,hi
    else
    let e,extra,g = beal_num_log_guess pp ((ql +/ qu) // num 2) force in
    let pp = pp + extra in
    let d = beal_num_pow2 pp in
    let dtm = mk_numeral d in
    let al,bl = numdom ql and au,bu = numdom qu in
    (* the enclosure of x with fractions *)
    let thx =
      let el = frac_form l and eu = frac_form u in
      EQ_MP (MK_COMB(AP_TERM (rator(rator(concl th)))
                       (AP_THM (AP_TERM beal_num_rle_tm el) x),
                     AP_TERM (mk_comb(beal_num_rle_tm,x)) eu)) th in
    (* the exponential at the guess *)
    let the,gn,pl,qlq,pu,quq =
      if g =/ num 0 then
        INST [dtm,dv] exp_zero,beal_num_rzero_tm,num 1,num 1,num 1,num 1
      else
        let ga = abs_num g in
        let th1,el,eu = beal_num_exp_core ga d d false in
        let gtm = mk_numeral ga in
        if g >/ num 0 then
          th1,mk_comb(beal_num_amp_tm,gtm),el,d,eu,d
        else
          let eltm = mk_numeral el in
          neg_point [gtm; dtm; dtm; eltm; mk_numeral eu]
            (CONJ (beal_num_prove_pos eltm)
                  (CONJ (beal_num_prove_nz dtm) th1)),
          mk_comb(beal_num_rneg_tm,mk_comb(beal_num_amp_tm,gtm)),d,eu,d,el in
    (* the logarithm of the power of two *)
    let thk,kn,kd,cn,cn',cnq,cnq' =
      if e = 0 then
        INST [dtm,dv] pow2_zero,num 1,num 1,
        beal_num_rzero_tm,beal_num_rzero_tm,num 0,num 0
      else
        let th2,a,b = beal_num_log2 pp in
        let ea = abs e in
        let etm = mk_small_numeral ea in
        let atm = mk_numeral a and btm = mk_numeral b in
        let kth = NUM_EXP_CONV(beal_num_mk_binop exp_tm two_tm etm) in
        let ktm = rand(concl kth) in
        let eath = beal_num_prove_mul etm atm
        and ebth = beal_num_prove_mul etm btm in
        let eatm = rand(concl eath) and ebtm = rand(concl ebth) in
        let hyp = CONJ th2 (CONJ kth (CONJ eath ebth)) in
        let k = beal_num_pow2 ea in
        let qa = num ea */ a and qb = num ea */ b in
        if e > 0 then
          pow2_pos [etm; ktm; dtm; atm; btm; eatm; ebtm] hyp,k,num 1,
          mk_comb(beal_num_amp_tm,eatm),mk_comb(beal_num_amp_tm,ebtm),qa,qb
        else
          pow2_neg [etm; ktm; dtm; atm; btm; eatm; ebtm] hyp,num 1,k,
          mk_comb(beal_num_rneg_tm,mk_comb(beal_num_amp_tm,ebtm)),
          mk_comb(beal_num_rneg_tm,mk_comb(beal_num_amp_tm,eatm)),
          minus_num qb,minus_num qa in
    (* the remainders *)
    let dl0 = max_num (num 0)
      (ceiling_num((kn */ pu */ bl */ d) // (al */ kd */ quq)) -/ d)
    and du0 = max_num (num 0)
      (ceiling_num((au */ kd */ qlq */ d) // (kn */ pl */ bu)) -/ d) in
    let dl = if beal_num_is_even(cnq +/ g -/ dl0) then dl0 +/ num 1
             else dl0
    and du = if beal_num_is_even(cnq' +/ g +/ du0) then du0 +/ num 1
             else du0 in
    let altm = mk_numeral al and bltm = mk_numeral bl
    and autm = mk_numeral au and butm = mk_numeral bu
    and kntm = mk_numeral kn and kdtm = mk_numeral kd
    and pltm = mk_numeral pl and qltm = mk_numeral qlq
    and putm = mk_numeral pu and qutm = mk_numeral quq
    and dltm = mk_numeral dl and dutm = mk_numeral du in
    let hpos =
      CONJ (beal_num_prove_pos altm) (CONJ (beal_num_prove_pos bltm)
       (CONJ (beal_num_prove_pos butm) (CONJ (beal_num_prove_pos kntm)
        (CONJ (beal_num_prove_pos kdtm) (CONJ (beal_num_prove_pos qltm)
         (CONJ (beal_num_prove_pos qutm) (beal_num_prove_pos dtm))))))) in
    let h1 = beal_num_ev_le
      (mk_nle (mk_nmul kntm (mk_nmul putm (mk_nmul bltm dtm)))
              (mk_nmul altm (mk_nmul (mk_nadd dtm dltm)
                                     (mk_nmul kdtm qutm))))
    and h2 = beal_num_ev_le
      (mk_nle (mk_nmul autm (mk_nmul kdtm (mk_nmul qltm dtm)))
              (mk_nmul kntm (mk_nmul pltm (mk_nmul (mk_nadd dtm dutm)
                                                   butm)))) in
    let th3 = lemma
      [x; altm; bltm; autm; butm; kntm; kdtm; pltm; qltm; putm; qutm;
       dtm; dltm; dutm; gn; cn; cn']
      (CONJ hpos (CONJ thx (CONJ the (CONJ thk (CONJ h1 h2))))) in
    CONV_RULE(numer_conv_lo THENC numer_conv_hi) th3,
    (cnq +/ g -/ dl) // d,(cnq' +/ g +/ du) // d

(* |- &a / &d <= log(&2) /\ log(&2) <= &b / &d with a, b, for d = 2^pp     *)
(* (computed with 12 more bits and rounded, so that b - a is 1 or 2).        *)

and beal_num_log2 =
  let two_tm = `&2:real` in
  let th0 = CONJ (SPEC two_tm REAL_LE_REFL) (SPEC two_tm REAL_LE_REFL) in
  let round = beal_num_mk_rule BEAL_NUM_IV_ROUND in
  fun pp ->
    try Hashtbl.find beal_num_log2_table pp with Not_found ->
      let th,lo,hi =
        beal_num_log_rule (pp + 12 - beal_num_guard) true
                          (th0,num 2,num 2) in
      let d = beal_num_pow2 pp in
      let a = floor_num(lo */ d) and b = ceiling_num(hi */ d) in
      let l,x,u = beal_num_dest_iv th in
      let l' = beal_num_mk_frac a d and u' = beal_num_mk_frac b d in
      let th' = round [x; l; u; l'; u']
        (CONJ (beal_num_rat_le l' l) (CONJ (beal_num_rat_le u u') th)) in
      let r = th',a,b in
      Hashtbl.add beal_num_log2_table pp r; r;;
(* ------------------------------------------------------------------------- *)
(* Part 10. The arithmetic rules on enclosures.                              *)
(* ------------------------------------------------------------------------- *)

(* |- &0 <= c and |- c <= &0 for a rational constant c of that sign. *)

let beal_num_nonneg_thm,beal_num_nonpos_thm =
  let p1 = SPEC_ALL REAL_POS
  and p2 = SPEC_ALL BEAL_NUM_SIGN_FRAC_POS
  and n1 = SPEC_ALL BEAL_NUM_SIGN_INT_NEG
  and n2 = SPEC_ALL BEAL_NUM_SIGN_FRAC_NEG
  and nv = `n:num` and av = `a:num` and bv = `b:num` in
  (fun tm ->
     match tm with
       Comb(Const("real_of_num",_),n) -> INST [n,nv] p1
     | Comb(Comb(Const("real_div",_),Comb(Const("real_of_num",_),a)),
            Comb(Const("real_of_num",_),b)) -> INST [a,av; b,bv] p2
     | _ -> beal_num_rat_le beal_num_rzero_tm tm),
  (fun tm ->
     match tm with
       Comb(Const("real_neg",_),Comb(Const("real_of_num",_),a)) ->
         INST [a,av] n1
     | Comb(Comb(Const("real_div",_),
                 Comb(Const("real_neg",_),Comb(Const("real_of_num",_),a))),
            Comb(Const("real_of_num",_),b)) -> INST [a,av; b,bv] n2
     | _ -> beal_num_rat_le tm beal_num_rzero_tm);;

let beal_num_ends_conv conv =
  LAND_CONV(LAND_CONV conv) THENC RAND_CONV(RAND_CONV conv);;

let beal_num_neg_rule =
  let rule = beal_num_mk_rule BEAL_NUM_IV_NEG in
  let cnv = beal_num_ends_conv REAL_RAT_NEG_CONV in
  fun (th,l,u) ->
    let tl,x,tu = beal_num_dest_iv th in
    CONV_RULE cnv (rule [x;tl;tu] th),minus_num u,minus_num l;;

let beal_num_bin_rule lemma conv fl fu =
  let rule = beal_num_mk_rule lemma in
  let cnv = beal_num_ends_conv conv in
  fun (th1,l1,u1) (th2,l2,u2) ->
    let tl1,x,tu1 = beal_num_dest_iv th1
    and tl2,y,tu2 = beal_num_dest_iv th2 in
    CONV_RULE cnv (rule [x;y;tl1;tu1;tl2;tu2] (CONJ th1 th2)),
    fl l1 u1 l2 u2,fu l1 u1 l2 u2;;

let beal_num_add_rule =
  beal_num_bin_rule BEAL_NUM_IV_ADD REAL_RAT_ADD_CONV
    (fun l1 u1 l2 u2 -> l1 +/ l2) (fun l1 u1 l2 u2 -> u1 +/ u2);;

let beal_num_sub_rule =
  beal_num_bin_rule BEAL_NUM_IV_SUB REAL_RAT_SUB_CONV
    (fun l1 u1 l2 u2 -> l1 -/ u2) (fun l1 u1 l2 u2 -> u1 -/ l2);;

let beal_num_max_rule =
  beal_num_bin_rule BEAL_NUM_IV_MAX REAL_RAT_MAX_CONV
    (fun l1 u1 l2 u2 -> max_num l1 l2) (fun l1 u1 l2 u2 -> max_num u1 u2);;

let beal_num_min_rule =
  beal_num_bin_rule BEAL_NUM_IV_MIN REAL_RAT_MIN_CONV
    (fun l1 u1 l2 u2 -> min_num l1 l2) (fun l1 u1 l2 u2 -> min_num u1 u2);;

let beal_num_mul_rule =
  let pp = beal_num_mk_rule BEAL_NUM_IV_MUL_PP
  and pn = beal_num_mk_rule BEAL_NUM_IV_MUL_PN
  and pm = beal_num_mk_rule BEAL_NUM_IV_MUL_PM
  and np = beal_num_mk_rule BEAL_NUM_IV_MUL_NP
  and nn = beal_num_mk_rule BEAL_NUM_IV_MUL_NN
  and nm = beal_num_mk_rule BEAL_NUM_IV_MUL_NM
  and mp = beal_num_mk_rule BEAL_NUM_IV_MUL_MP
  and mn = beal_num_mk_rule BEAL_NUM_IV_MUL_MN
  and mm = beal_num_mk_rule BEAL_NUM_IV_MUL_MM in
  let cnv1 = beal_num_ends_conv REAL_RAT_MUL_CONV
  and cnv2 =
    LAND_CONV(LAND_CONV
      (BINOP_CONV REAL_RAT_MUL_CONV THENC REAL_RAT_MIN_CONV)) THENC
    RAND_CONV(RAND_CONV
      (BINOP_CONV REAL_RAT_MUL_CONV THENC REAL_RAT_MAX_CONV)) in
  let cls l u = if l >=/ num 0 then 0 else if u <=/ num 0 then 1 else 2 in
  let signs c tl tu =
    if c = 0 then [beal_num_nonneg_thm tl]
    else if c = 1 then [beal_num_nonpos_thm tu]
    else [beal_num_nonpos_thm tl; beal_num_nonneg_thm tu] in
  fun (th1,l1,u1) (th2,l2,u2) ->
    let tl1,x,tu1 = beal_num_dest_iv th1
    and tl2,y,tu2 = beal_num_dest_iv th2 in
    let c1 = cls l1 u1 and c2 = cls l2 u2 in
    let hyp = CONJ (end_itlist CONJ (signs c1 tl1 tu1 @ signs c2 tl2 tu2))
                   (CONJ th1 th2) in
    let rule,lo,hi,cnv =
      match (c1,c2) with
        (0,0) -> pp,l1 */ l2,u1 */ u2,cnv1
      | (0,1) -> pn,u1 */ l2,l1 */ u2,cnv1
      | (0,_) -> pm,u1 */ l2,u1 */ u2,cnv1
      | (1,0) -> np,l1 */ u2,u1 */ l2,cnv1
      | (1,1) -> nn,u1 */ u2,l1 */ l2,cnv1
      | (1,_) -> nm,l1 */ u2,l1 */ l2,cnv1
      | (_,0) -> mp,l1 */ u2,u1 */ u2,cnv1
      | (_,1) -> mn,u1 */ l2,l1 */ l2,cnv1
      | _ -> mm,min_num (l1 */ u2) (u1 */ l2),
                max_num (l1 */ l2) (u1 */ u2),cnv2 in
    CONV_RULE cnv (rule [x;y;tl1;tu1;tl2;tu2] hyp),lo,hi;;

let beal_num_inv_rule =
  let pos = beal_num_mk_rule BEAL_NUM_IV_INV_POS
  and neg = beal_num_mk_rule BEAL_NUM_IV_INV_NEG in
  let cnv = beal_num_ends_conv REAL_RAT_INV_CONV in
  fun (th,l,u) ->
    let tl,x,tu = beal_num_dest_iv th in
    if l >/ num 0 then
      CONV_RULE cnv
       (pos [x;tl;tu] (CONJ (beal_num_rat_lt beal_num_rzero_tm tl) th)),
      num 1 // u,num 1 // l
    else if u </ num 0 then
      CONV_RULE cnv
       (neg [x;tl;tu] (CONJ (beal_num_rat_lt tu beal_num_rzero_tm) th)),
      num 1 // u,num 1 // l
    else failwith("beal_num: cannot invert an interval that contains zero: " ^
                  string_of_term x);;

let beal_num_div_rule =
  let rule = beal_num_mk_rule BEAL_NUM_IV_DIV in
  fun x y (th,l,u) ->
    let tl,_,tu = beal_num_dest_iv th in
    rule [x;y;tl;tu] th,l,u;;

(* --m <= l for rational constants m, l *)

let beal_num_rat_neg_le =
  let cnv = LAND_CONV REAL_RAT_NEG_CONV THENC REAL_RAT_LE_CONV in
  fun m l ->
    EQT_ELIM(cnv(beal_num_mk_rle (mk_comb(beal_num_rneg_tm,m)) l));;

let beal_num_abs_rule =
  let pos = beal_num_mk_rule BEAL_NUM_IV_ABS_POS
  and neg = beal_num_mk_rule BEAL_NUM_IV_ABS_NEG
  and mix = beal_num_mk_rule BEAL_NUM_IV_ABS_MIX in
  let cnv = beal_num_ends_conv REAL_RAT_NEG_CONV in
  fun (th,l,u) ->
    let tl,x,tu = beal_num_dest_iv th in
    if l >=/ num 0 then
      pos [x;tl;tu] (CONJ (beal_num_nonneg_thm tl) th),l,u
    else if u <=/ num 0 then
      CONV_RULE cnv (neg [x;tl;tu] (CONJ (beal_num_nonpos_thm tu) th)),
      minus_num u,minus_num l
    else
      let m = max_num (minus_num l) u in
      let mtm = term_of_rat m in
      mix [x;tl;tu;mtm]
        (CONJ (CONJ (beal_num_rat_neg_le mtm tl) (beal_num_rat_le tu mtm))
              th),num 0,m;;

let beal_num_pow_rule =
  let pos = beal_num_mk_rule BEAL_NUM_IV_POW_POS
  and odd = beal_num_mk_rule BEAL_NUM_IV_POW_ODD
  and neg_even = beal_num_mk_rule BEAL_NUM_IV_POW_NEG_EVEN
  and mix_even = beal_num_mk_rule BEAL_NUM_IV_POW_MIX_EVEN in
  let cnv = beal_num_ends_conv REAL_RAT_POW_CONV
  and cnvmix = RAND_CONV(RAND_CONV REAL_RAT_POW_CONV) in
  let even_tm = `EVEN` and odd_tm = `ODD` in
  fun n ntm (th,l,u) ->
    let tl,x,tu = beal_num_dest_iv th in
    let pw q = power_num q (num n) in
    if l >=/ num 0 then
      CONV_RULE cnv
       (pos [ntm;x;tl;tu] (CONJ (beal_num_nonneg_thm tl) th)),pw l,pw u
    else if n mod 2 = 1 then
      CONV_RULE cnv
       (odd [ntm;x;tl;tu]
         (CONJ (EQT_ELIM(NUM_ODD_CONV(mk_comb(odd_tm,ntm)))) th)),pw l,pw u
    else
      let ev = EQT_ELIM(NUM_EVEN_CONV(mk_comb(even_tm,ntm))) in
      if u <=/ num 0 then
        CONV_RULE cnv
         (neg_even [ntm;x;tl;tu]
           (CONJ ev (CONJ (beal_num_nonpos_thm tu) th))),pw u,pw l
      else
        let m = max_num (minus_num l) u in
        let mtm = term_of_rat m in
        CONV_RULE cnvmix
         (mix_even [ntm;x;tl;tu;mtm]
           (CONJ ev (CONJ (CONJ (beal_num_rat_neg_le mtm tl)
                                (beal_num_rat_le tu mtm)) th))),num 0,pw m;;

(* Roots. beal_num_root_down p n q is a dyadic c >= 0 with c^n <= q (q >=   *)
(* 0), exact when q is an n-th power of a rational; _up is the mirror.      *)

let beal_num_root_scale p n q =
  let e = beal_num_expo q in
  p - (if e >= 0 then e / n else -((n - 1 - e) / n));;

let beal_num_root_exact n q =
  let a,b = numdom q in
  let ra = beal_num_iroot n a and rb = beal_num_iroot n b in
  if power_num ra (num n) =/ a && power_num rb (num n) =/ b
  then Some(ra // rb) else None;;

let beal_num_root_down p n q =
  if q =/ num 0 then q else
  match beal_num_root_exact n q with
    Some r -> r
  | None ->
      let t = beal_num_root_scale p n q in
      beal_num_scale (beal_num_iroot n (beal_num_floor_scaled q (n * t)))
                     (-t);;

let beal_num_root_up p n q =
  if q =/ num 0 then q else
  match beal_num_root_exact n q with
    Some r -> r
  | None ->
      let t = beal_num_root_scale p n q in
      let s = beal_num_ceil_scaled q (n * t) in
      let r = beal_num_iroot n s in
      let r' = if power_num r (num n) =/ s then r else r +/ num 1 in
      beal_num_scale r' (-t);;

let beal_num_pow_tm = `(pow):real->num->real`;;

(* c pow n <= l, u <= h pow n, --l <= h pow n, c pow n <= --u *)

let beal_num_pow_le,beal_num_le_pow,beal_num_neg_le_pow,beal_num_pow_le_neg =
  let mk_pow c ntm = beal_num_mk_binop beal_num_pow_tm c ntm in
  let c1 = LAND_CONV REAL_RAT_POW_CONV THENC REAL_RAT_LE_CONV
  and c2 = RAND_CONV REAL_RAT_POW_CONV THENC REAL_RAT_LE_CONV
  and c3 = LAND_CONV REAL_RAT_NEG_CONV THENC
           RAND_CONV REAL_RAT_POW_CONV THENC REAL_RAT_LE_CONV
  and c4 = LAND_CONV REAL_RAT_POW_CONV THENC
           RAND_CONV REAL_RAT_NEG_CONV THENC REAL_RAT_LE_CONV in
  (fun c ntm l -> EQT_ELIM(c1(beal_num_mk_rle (mk_pow c ntm) l))),
  (fun u h ntm -> EQT_ELIM(c2(beal_num_mk_rle u (mk_pow h ntm)))),
  (fun l h ntm -> EQT_ELIM(c3(beal_num_mk_rle
     (mk_comb(beal_num_rneg_tm,l)) (mk_pow h ntm)))),
  (fun c ntm u -> EQT_ELIM(c4(beal_num_mk_rle (mk_pow c ntm)
     (mk_comb(beal_num_rneg_tm,u)))));;

let beal_num_sqrt_rule =
  let lo_pos = beal_num_mk_rule BEAL_NUM_IV_SQRT_LO_POS
  and hi_pos = beal_num_mk_rule BEAL_NUM_IV_SQRT_HI_POS
  and lo_neg = beal_num_mk_rule BEAL_NUM_IV_SQRT_LO_NEG
  and hi_neg = beal_num_mk_rule BEAL_NUM_IV_SQRT_HI_NEG in
  let two_tm = `2` in
  fun p (th,l,u) ->
    let pw = p + beal_num_guard in
    let tl,x,tu = beal_num_dest_iv th in
    let thl = CONJUNCT1 th and thu = CONJUNCT2 th in
    let lth,lq =
      if l >=/ num 0 then
        let c = beal_num_root_down pw 2 l in
        let ctm = term_of_rat c in
        lo_pos [x;tl;ctm] (CONJ (beal_num_pow_le ctm two_tm tl) thl),c
      else
        let h = beal_num_root_up pw 2 (minus_num l) in
        let htm = term_of_rat h in
        CONV_RULE(LAND_CONV REAL_RAT_NEG_CONV)
         (lo_neg [x;tl;htm]
           (CONJ (beal_num_nonneg_thm htm)
                 (CONJ (beal_num_neg_le_pow tl htm two_tm) thl))),
        minus_num h
    and uth,uq =
      if u >=/ num 0 then
        let h = beal_num_root_up pw 2 u in
        let htm = term_of_rat h in
        hi_pos [x;tu;htm]
          (CONJ (beal_num_nonneg_thm htm)
                (CONJ (beal_num_le_pow tu htm two_tm) thu)),h
      else
        let c = beal_num_root_down pw 2 (minus_num u) in
        let ctm = term_of_rat c in
        CONV_RULE(RAND_CONV REAL_RAT_NEG_CONV)
         (hi_neg [x;tu;ctm] (CONJ (beal_num_pow_le_neg ctm two_tm tu) thu)),
        minus_num c in
    CONJ lth uth,lq,uq;;

let beal_num_root_rule =
  let lo_pos = beal_num_mk_rule BEAL_NUM_IV_ROOT_LO_POS
  and hi_pos = beal_num_mk_rule BEAL_NUM_IV_ROOT_HI_POS
  and lo_neg = beal_num_mk_rule BEAL_NUM_IV_ROOT_LO_NEG
  and hi_neg = beal_num_mk_rule BEAL_NUM_IV_ROOT_HI_NEG in
  fun p n ntm (th,l,u) ->
    let pw = p + beal_num_guard in
    let tl,x,tu = beal_num_dest_iv th in
    let thl = CONJUNCT1 th and thu = CONJUNCT2 th in
    let nz = beal_num_prove_nz ntm in
    let lth,lq =
      if l >=/ num 0 then
        let c = beal_num_root_down pw n l in
        let ctm = term_of_rat c in
        lo_pos [ntm;x;tl;ctm]
          (CONJ nz (CONJ (beal_num_nonneg_thm ctm)
                         (CONJ (beal_num_pow_le ctm ntm tl) thl))),c
      else
        let h = beal_num_root_up pw n (minus_num l) in
        let htm = term_of_rat h in
        CONV_RULE(LAND_CONV REAL_RAT_NEG_CONV)
         (lo_neg [ntm;x;tl;htm]
           (CONJ nz (CONJ (beal_num_nonneg_thm htm)
                          (CONJ (beal_num_neg_le_pow tl htm ntm) thl)))),
        minus_num h
    and uth,uq =
      if u >=/ num 0 then
        let h = beal_num_root_up pw n u in
        let htm = term_of_rat h in
        hi_pos [ntm;x;tu;htm]
          (CONJ nz (CONJ (beal_num_nonneg_thm htm)
                         (CONJ (beal_num_le_pow tu htm ntm) thu))),h
      else
        let c = beal_num_root_down pw n (minus_num u) in
        let ctm = term_of_rat c in
        CONV_RULE(RAND_CONV REAL_RAT_NEG_CONV)
         (hi_neg [ntm;x;tu;ctm]
           (CONJ nz (CONJ (beal_num_nonneg_thm ctm)
                          (CONJ (beal_num_pow_le_neg ctm ntm tu) thu)))),
        minus_num c in
    CONJ lth uth,lq,uq;;
(* ------------------------------------------------------------------------- *)
(* Part 11. Enclosure of a closed real term.                                 *)
(* ------------------------------------------------------------------------- *)

(* The result of an evaluation: an exact value |- t = c, or an enclosure     *)
(* |- l <= t /\ t <= u; with the values of the constants.                    *)

type beal_num_enc =
    Beal_num_pt of thm * num
  | Beal_num_iv of thm * num * num;;

let beal_num_iv_of =
  let rule = beal_num_mk_rule BEAL_NUM_IV_PT in
  function
    Beal_num_pt(th,q) -> let x,c = dest_eq(concl th) in rule [x;c] th,q,q
  | Beal_num_iv(th,l,u) -> th,l,u;;

let beal_num_mk_iv (th,l,u) = Beal_num_iv(th,l,u);;

(* From |- t = t' and a result for t' to a result for t. *)

let beal_num_transfer =
  let rule = beal_num_mk_rule BEAL_NUM_IV_EQ in
  fun eqth enc ->
    match enc with
      Beal_num_pt(th,q) -> Beal_num_pt(TRANS eqth th,q)
    | Beal_num_iv(th,l,u) ->
        let tl,y,tu = beal_num_dest_iv th in
        Beal_num_iv(rule [lhand(concl eqth);y;tl;tu] (CONJ eqth th),l,u);;

(* Size control: exact values stay exact up to beal_num_exact_factor times  *)
(* the working precision; the ends of an enclosure are rounded outward when *)
(* they pass twice the working precision; an enclosure with equal ends      *)
(* becomes an exact value.                                                   *)

let beal_num_exact_factor = ref 4;;

let beal_num_trim =
  let antisym = beal_num_mk_rule BEAL_NUM_IV_ANTISYM in
  fun p enc ->
    let pw = p + beal_num_guard in
    match enc with
      Beal_num_pt(th,q) ->
        if beal_num_sigbits q <= !beal_num_exact_factor * pw then enc
        else beal_num_mk_iv(beal_num_round_rule pw (fun q -> true)
                                                (beal_num_iv_of enc))
    | Beal_num_iv(th,l,u) ->
        if l =/ u then
          let tl,x,_ = beal_num_dest_iv th in
          Beal_num_pt(antisym [x;tl] th,l)
        else beal_num_mk_iv(beal_num_round_rule pw (beal_num_big_end pw)
                                                (th,l,u));;

(* The table of results for functions of small rational constants, by       *)
(* precision and term (log(&2), sqrt(&3), ...).                              *)

let beal_num_cache = Hashtbl.create 64;;

let beal_num_reset_cache() = Hashtbl.clear beal_num_cache;;

let beal_num_cached p key compute =
  try Hashtbl.find beal_num_cache (p,key) with Not_found ->
    let r = compute() in (Hashtbl.add beal_num_cache (p,key) r; r);;

let beal_num_pt_bin op conv th1 th2 =
  let th = MK_COMB(AP_TERM op th1,th2) in
  let th' = TRANS th (conv(rand(concl th))) in
  Beal_num_pt(th',rat_of_term(rand(concl th')));;

let beal_num_pt_un op conv th1 =
  let th = AP_TERM op th1 in
  let th' = TRANS th (conv(rand(concl th))) in
  Beal_num_pt(th',rat_of_term(rand(concl th')));;

let rec beal_num_enc p memo tm =
  try Hashtbl.find memo tm with Not_found ->
    let r = beal_num_trim p (beal_num_enc_raw p memo tm) in
    (Hashtbl.add memo tm r; r)

and beal_num_enc_raw =
  let inv_tm = `inv:real->real`
  and exp_tm = `exp:real->real` and log_tm = `log:real->real`
  and one_tm = `&1:real`
  and rpow_pow = SPEC_ALL RPOW_POW
  and pow_0 = SPEC_ALL(CONJUNCT1 real_pow)
  and pow_even = beal_num_mk_rule BEAL_NUM_POW_EVEN
  and pow_odd = beal_num_mk_rule BEAL_NUM_POW_ODD
  and pow_even_pos = beal_num_mk_rule BEAL_NUM_POW_EVEN_POS
  and suc_tm = `SUC`
  and rpow_rule = beal_num_mk_rule BEAL_NUM_IV_RPOW
  and root_exp_rule = beal_num_mk_rule BEAL_NUM_IV_ROOT_EXP
  and xv = `x:real` and nv = `n:num` in
  let mul_tm = `( * ):real->real->real`
  and div_tm = `( / ):real->real->real` in
  let bin p memo op x y conv rule =
    match (beal_num_enc p memo x,beal_num_enc p memo y) with
      (Beal_num_pt(th1,_),Beal_num_pt(th2,_)) ->
        beal_num_pt_bin op conv th1 th2
    | (e1,e2) -> beal_num_mk_iv(rule (beal_num_iv_of e1) (beal_num_iv_of e2))
  and fun1 p op x enc compute =
    match enc with
      Beal_num_pt(thx,q) ->
        let c = rand(concl thx) in
        let at_const() =
          compute c (beal_num_iv_of(Beal_num_pt(REFL c,q))) in
        let r = if beal_num_sigbits q <= 64
                then beal_num_cached p (mk_comb(op,c)) at_const
                else at_const() in
        if x = c then r else beal_num_transfer (AP_TERM op thx) r
    | Beal_num_iv(th,l,u) -> compute x (th,l,u)
  and numeral_of msg n =
    let nth = if is_numeral n then REFL n else NUM_REDUCE_CONV n in
    let ntm = rand(concl nth) in
    if is_numeral ntm then nth,ntm,dest_numeral ntm
    else failwith("beal_num: " ^ msg ^ ": " ^ string_of_term n) in
  fun p memo tm ->
    if is_ratconst tm then Beal_num_pt(REFL tm,rat_of_term tm) else
    match tm with
      Comb(Const("real_of_num",_),n) ->
        let nth,ntm,_ = numeral_of "not a closed natural number" n in
        let th = AP_TERM beal_num_amp_tm nth in
        Beal_num_pt(th,rat_of_term(rand(concl th)))
    | Comb(Comb(Const("DECIMAL",_),a),b) ->
        let th1 = SPECL [a;b] DECIMAL in
        let th = TRANS th1 (REAL_RAT_DIV_CONV(rand(concl th1))) in
        Beal_num_pt(th,rat_of_term(rand(concl th)))
    | Comb(Const("real_neg",_) as op,x) ->
        (match beal_num_enc p memo x with
           Beal_num_pt(th,_) -> beal_num_pt_un op REAL_RAT_NEG_CONV th
         | e -> beal_num_mk_iv(beal_num_neg_rule (beal_num_iv_of e)))
    | Comb(Const("real_abs",_) as op,x) ->
        (match beal_num_enc p memo x with
           Beal_num_pt(th,_) -> beal_num_pt_un op REAL_RAT_ABS_CONV th
         | e -> beal_num_mk_iv(beal_num_abs_rule (beal_num_iv_of e)))
    | Comb(Const("real_inv",_) as op,x) ->
        (match beal_num_enc p memo x with
           Beal_num_pt(th,_) -> beal_num_pt_un op REAL_RAT_INV_CONV th
         | e -> beal_num_mk_iv(beal_num_inv_rule (beal_num_iv_of e)))
    | Comb(Comb(Const("real_add",_) as op,x),y) ->
        bin p memo op x y REAL_RAT_ADD_CONV beal_num_add_rule
    | Comb(Comb(Const("real_sub",_) as op,x),y) ->
        bin p memo op x y REAL_RAT_SUB_CONV beal_num_sub_rule
    | Comb(Comb(Const("real_mul",_) as op,x),y) ->
        bin p memo op x y REAL_RAT_MUL_CONV beal_num_mul_rule
    | Comb(Comb(Const("real_max",_) as op,x),y) ->
        bin p memo op x y REAL_RAT_MAX_CONV beal_num_max_rule
    | Comb(Comb(Const("real_min",_) as op,x),y) ->
        bin p memo op x y REAL_RAT_MIN_CONV beal_num_min_rule
    | Comb(Comb(Const("real_div",_) as op,x),y) ->
        (match (beal_num_enc p memo x,beal_num_enc p memo y) with
           (Beal_num_pt(th1,_),Beal_num_pt(th2,_)) ->
             beal_num_pt_bin op REAL_RAT_DIV_CONV th1 th2
         | (e1,e2) ->
             let ie =
               match e2 with
                 Beal_num_pt(th2,_) ->
                   beal_num_pt_un inv_tm REAL_RAT_INV_CONV th2
               | _ -> beal_num_mk_iv(beal_num_inv_rule (beal_num_iv_of e2)) in
             beal_num_mk_iv(beal_num_div_rule x y
               (beal_num_mul_rule (beal_num_iv_of e1) (beal_num_iv_of ie))))
    | Comb(Comb(Const("real_pow",_) as op,x),n) ->
        let nth,ntm,nn = numeral_of "the exponent is not a closed number" n in
        let r =
          if nn =/ num 0 then Beal_num_pt(INST [x,xv] pow_0,num 1) else
          let ex = beal_num_enc p memo x in
          let direct =
            nn <=/ num 6 ||
            (match ex with
               Beal_num_pt(_,q) ->
                 let b = beal_num_sigbits q in
                 b <= 1 ||
                 nn */ num b <=/
                 num(!beal_num_exact_factor * (p + beal_num_guard))
             | _ -> false) in
          if direct then
            match ex with
              Beal_num_pt(th,q) ->
                if q <>/ num 0 &&
                   nn */ num(abs(beal_num_expo q) + 1) >/ num 1000000
                then failwith "beal_num: power too large" else
                let th1 = AP_THM (AP_TERM op th) ntm in
                let th2 = TRANS th1 (REAL_RAT_POW_CONV(rand(concl th1))) in
                Beal_num_pt(th2,rat_of_term(rand(concl th2)))
            | Beal_num_iv(th,l,u) ->
                beal_num_mk_iv
                 (beal_num_pow_rule (Num.int_of_num nn) ntm (th,l,u))
          else if nn >/ num 1000000 then
            failwith "beal_num: power too large"
          else
            (* repeated squaring: x pow n from x pow (n DIV 2) *)
            let m = quo_num nn (num 2) in
            let mtm = mk_numeral m in
            let mm = NUM_ADD_CONV(beal_num_mk_binop beal_num_add_tm
                                                    mtm mtm) in
            if beal_num_is_even nn then
              let eq = pow_even [x;mtm;ntm] mm in
              match beal_num_transfer eq
                      (beal_num_enc p memo (rand(concl eq))) with
                Beal_num_iv(th',l',u') when l' </ num 0 ->
                  Beal_num_iv(CONJ (pow_even_pos [x;mtm;ntm] mm)
                                   (CONJUNCT2 th'),num 0,u')
              | r -> r
            else
              let eq = pow_odd [x;mtm;ntm]
                (TRANS (AP_TERM suc_tm mm)
                       (NUM_SUC_CONV(mk_comb(suc_tm,rand(concl mm))))) in
              beal_num_transfer eq
                (beal_num_enc p memo (rand(concl eq))) in
        if n = ntm then r
        else beal_num_transfer (AP_TERM (mk_comb(op,x)) nth) r
    | Comb(Const("sqrt",_) as op,x) ->
        fun1 p op x (beal_num_enc p memo x)
          (fun _ iv -> beal_num_mk_iv(beal_num_sqrt_rule p iv))
    | Comb(Const("exp",_) as op,x) ->
        fun1 p op x (beal_num_enc p memo x)
          (fun _ iv -> beal_num_mk_iv(beal_num_exp_rule p iv))
    | Comb(Const("log",_) as op,x) ->
        fun1 p op x (beal_num_enc p memo x)
          (fun x' iv ->
             if x' = one_tm then Beal_num_pt(LOG_1,num 0)
             else beal_num_mk_iv(beal_num_log_rule p false iv))
    | Comb(Comb(Const("root",_) as op,n),x) ->
        let nth,ntm,nn =
          numeral_of "the index of root is not a closed number" n in
        if nn =/ num 0 then failwith "beal_num: root 0 is not supported" else
        let op' = mk_comb(op,ntm) in
        let r =
          fun1 p op' x (beal_num_enc p memo x)
            (fun x' (th,l,u) ->
               if nn <=/ num 12 || l <=/ num 0 then
                 if nn >/ num 4096 then failwith "beal_num: root too large"
                 else beal_num_mk_iv
                        (beal_num_root_rule p (Num.int_of_num nn) ntm (th,l,u))
               else
                 let tm' = mk_comb(exp_tm,
                   beal_num_mk_binop div_tm (mk_comb(log_tm,x'))
                                     (mk_comb(beal_num_amp_tm,ntm))) in
                 let th',a,b = beal_num_iv_of(beal_num_enc p memo tm') in
                 let tl,_,_ = beal_num_dest_iv th in
                 let ta,_,tb = beal_num_dest_iv th' in
                 Beal_num_iv(root_exp_rule [ntm;x';tl;ta;tb]
                   (CONJ (beal_num_prove_nz ntm)
                     (CONJ (beal_num_rat_lt beal_num_rzero_tm tl)
                       (CONJ (CONJUNCT1 th) th'))),a,b)) in
        if n = ntm then r
        else beal_num_transfer (AP_THM (AP_TERM op nth) x) r
    | Comb(Comb(Const("rpow",_),x),y) ->
        (match y with
           Comb(Const("real_of_num",_),n) when is_numeral n ->
             let th = INST [x,xv; n,nv] rpow_pow in
             beal_num_transfer th (beal_num_enc p memo (rand(concl th)))
         | _ ->
             let thx,l,u = beal_num_iv_of(beal_num_enc p memo x) in
             if l <=/ num 0 then
               failwith("beal_num: rpow needs a positive base: " ^
                        string_of_term x) else
             let tm' = mk_comb(exp_tm,
               beal_num_mk_binop mul_tm y (mk_comb(log_tm,x))) in
             let th',a,b = beal_num_iv_of(beal_num_enc p memo tm') in
             let tl,_,_ = beal_num_dest_iv thx in
             let ta,_,tb = beal_num_dest_iv th' in
             Beal_num_iv(rpow_rule [x;y;tl;ta;tb]
               (CONJ (beal_num_rat_lt beal_num_rzero_tm tl)
                     (CONJ (CONJUNCT1 thx) th')),a,b))
    | _ -> failwith("beal_num: unsupported term: " ^ string_of_term tm);;

