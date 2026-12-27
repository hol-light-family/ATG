(* ========================================================================= *)
(* COMPUTATION support (OCaml functions and a few lemmas).                   *)
(*                                                                           *)
(* Beal's conjecture, signature (3,4,7): the prover of the certificate       *)
(* check (Beal/beal_klein_verify.ml).                                        *)
(*                                                                           *)
(* - the straight-line programs of the pull-back of a tensor                 *)
(*   (BEAL_KLEIN_VERIFY_PULL_SLP, 92 steps, about 320 multiplications), of   *)
(*   the three charts (sequents beal_kv_chart_m10_seq, _m01_seq, _side_seq)  *)
(*   and of the determinant;                                                 *)
(* - beal_kv_prove: proof of closed formulas (side conditions);              *)
(* - the forms on ordinary integers, to find witnesses (beal_kv_m_...);      *)
(* - beal_kv_good, beal_kv_obstruction, beal_kv_box: the provers of the      *)
(*   three kinds of certificate; beal_kv_certify: one candidate;             *)
(*   beal_kv_verify: all candidates, with a report of the times.             *)
(* How a certificate is checked:                                             *)
(*   good prime: by the lemmas of Beal/beal_klein_verify_good.ml (for the    *)
(*     vector (0,0,1): the syzygy, p | m, p | D and one non-divisibility of  *)
(*     3 K, numbers of at most 60 bits; the values that depend on q and h    *)
(*     only are computed once for each pair);                                *)
(*   obstruction: the witness is not the triple (P,r) of the token but a     *)
(*     triple found here: a basis with small entries (columns (u,0,0),       *)
(*     (v1,v2,0), (w1,w2,w3)) of the lattice of the token, enlarged at the   *)
(*     primes other than p as long as a vector divided by such a prime       *)
(*     passes the test (beal_kv_saturate; the volume n then has at most 6    *)
(*     bits instead of 21). The tensor is pulled back exactly,               *)
(*     g * pull A P = r^4 * B, and by BEAL_KLEIN_VERIFY_PTEST all tests are  *)
(*     tests of B: at the unit vectors modulo 9 g^8 n^6 at most, and at the  *)
(*     p^3 - 1 residue vectors, each refuted modulo the least power of p     *)
(*     that does it (at most 7^25), with the part of q that does not depend  *)
(*     on the first coordinate shared;                                       *)
(*   box: the same with the triple of the token, B the model of the box;     *)
(*     the 36 tests of the model are proved once for each box.               *)
(* OCaml values are beal_kv_... . Priority: int.                             *)
(* ========================================================================= *)
(* Pruned for this repository: 96 of the 98 phrases of this file are kept.   *)

needs "Beal/beal_klein_verify_good.ml";;

prioritize_num();;
prioritize_int();;

(* ------------------------------------------------------------------------- *)
(* Part 4: the straight-line programs of the pull-back of a tensor and of    *)
(* the three charts.                                                         *)
(* ------------------------------------------------------------------------- *)

let BEAL_KLEIN_VERIFY_Q_EVAL = prove
 (`!A u. &2 * beal_klein_iform_q A u = beal_klein_iform_eval A u u u u`,
  BEAL_KLEIN_VERIFY_RING_TAC);;

let beal_kv_col_x = beal_kv_ivars ["x1";"x2";"x3"]
and beal_kv_col_y = beal_kv_ivars ["y1";"y2";"y3"]
and beal_kv_col_z = beal_kv_ivars ["z1";"z2";"z3"];;

let beal_kv_numbered (s:string) (n:int) =
  beal_kv_ivars (map (fun i -> s ^ string_of_int i) (1--n));;

(* instances of the stages T and M: the partial matrices at a column u, and  *)
(* the pairing of u and v                                                    *)

let beal_kv_pull_stage_t (u:term list) (ts:term list) =
  map (INST (zip (u @ ts) (beal_kv_xyz @ beal_kv_t_vars))) beal_kv_stage_t;;

let beal_kv_pull_stage_m (v:term list) (ts:term list) (ms:term list) =
  INST (zip (v @ ts @ ms) (beal_kv_xyz @ beal_kv_t_vars @ beal_kv_m_vars))
       beal_kv_stage_m;;

(* a symmetric matrix applied to a vector *)

let beal_kv_v_exprs =
 [`x * m1 + y * m2 + z * m3`;
  `x * m2 + y * m4 + z * m5`;
  `x * m3 + y * m5 + z * m6`];;

let beal_kv_v_vars = beal_kv_ivars ["v1";"v2";"v3"];;

let beal_kv_stage_v_TH_1 = prove
 (mk_eq(list_mk_comb(`beal_klein_imat_mulvec`,[beal_kv_mm_tm;beal_kv_vec_tm]),
        beal_kv_mk_tuple beal_kv_v_exprs),
  BEAL_KLEIN_VERIFY_RING_TAC);;

let beal_kv_stage_v =
  beal_kv_abstract (zip beal_kv_v_exprs beal_kv_v_vars) beal_kv_stage_v_TH_1;;

let beal_kv_pull_stage_v (w:term list) (ms:term list) (vs:term list) =
  INST (zip (w @ ms @ vs) (beal_kv_xyz @ beal_kv_m_vars @ beal_kv_v_vars))
       beal_kv_stage_v;;

let BEAL_KLEIN_VERIFY_PULL_SLP =
  let cx = beal_kv_col_x and cy = beal_kv_col_y and cz = beal_kv_col_z in
  let tx = beal_kv_numbered "tx" 10 and ty = beal_kv_numbered "ty" 10 in
  let stx = beal_kv_pull_stage_t cx tx and sty = beal_kv_pull_stage_t cy ty in
  let mxx = beal_kv_numbered "mxx" 6 and mxy = beal_kv_numbered "mxy" 6
  and mxz = beal_kv_numbered "mxz" 6 and myy = beal_kv_numbered "myy" 6
  and myz = beal_kv_numbered "myz" 6 in
  let smxx = beal_kv_pull_stage_m cx tx mxx
  and smxy = beal_kv_pull_stage_m cy tx mxy
  and smxz = beal_kv_pull_stage_m cz tx mxz
  and smyy = beal_kv_pull_stage_m cy ty myy
  and smyz = beal_kv_pull_stage_m cz ty myz in
  let vxxx = beal_kv_numbered "vxxx" 3 and vxxy = beal_kv_numbered "vxxy" 3
  and vxxz = beal_kv_numbered "vxxz" 3 and vxyy = beal_kv_numbered "vxyy" 3
  and vxyz = beal_kv_numbered "vxyz" 3 and vxzz = beal_kv_numbered "vxzz" 3
  and vyyy = beal_kv_numbered "vyyy" 3 and vyyz = beal_kv_numbered "vyyz" 3
  and vyzz = beal_kv_numbered "vyzz" 3 in
  let svs =
   [beal_kv_pull_stage_v cx mxx vxxx; beal_kv_pull_stage_v cy mxx vxxy;
    beal_kv_pull_stage_v cz mxx vxxz; beal_kv_pull_stage_v cy mxy vxyy;
    beal_kv_pull_stage_v cz mxy vxyz; beal_kv_pull_stage_v cz mxz vxzz;
    beal_kv_pull_stage_v cy myy vyyy; beal_kv_pull_stage_v cz myy vyyz;
    beal_kv_pull_stage_v cz myz vyzz] in
  let stage_thms = stx @ sty @ [smxx; smxy; smxz; smyy; smyz] in
  let eval_conv =
    PURE_REWRITE_CONV[beal_klein_iform_eval; beal_klein_iform_pair] THENC
    PURE_REWRITE_CONV (stx @ sty) THENC
    PURE_REWRITE_CONV [smxx; smxy; smxz; smyy; smyz] THENC
    PURE_REWRITE_CONV svs THENC
    PURE_REWRITE_CONV[beal_klein_ivec_dot] in
  let px = beal_kv_mk_tuple cx and py = beal_kv_mk_tuple cy
  and pz = beal_kv_mk_tuple cz in
  let ps = beal_kv_numbered "p" 15 in
  let eval_tm u v w t =
    list_mk_comb(`beal_klein_iform_eval`,[beal_kv_form_tm;u;v;w;t]) in
  (* the twelve mixed entries *)
  let mixed (u,v,w,t) p =
    let th = eval_conv (eval_tm u v w t) in
    let h = mk_eq(rand(concl th),p) in
    (TRANS th (ASSUME h),h) in
  (* the squares q A x and q A y through the full evaluation *)
  let square u p =
    let th0 = ISPECL [beal_kv_form_tm;u] BEAL_KLEIN_VERIFY_Q_EVAL in
    let th1 = TRANS th0 (eval_conv (rand(concl th0))) in
    let h = mk_eq(rand(concl th1),mk_binop beal_kv_mul_tm beal_kv_two_tm p) in
    let th2 = TRANS th1 (ASSUME h) in
    (MATCH_MP (INT_ARITH `&2 * a:int = &2 * b ==> a = b`) th2,h) in
  (* q A z directly *)
  let direct p =
    let th = INST (zip cz beal_kv_xyz) (SPEC_ALL beal_klein_iform_q) in
    let h = mk_eq(rand(concl th),p) in
    (TRANS th (ASSUME h),h) in
  let entries =
   [square px (el 0 ps);
    mixed (px,px,px,py) (el 1 ps); mixed (px,px,px,pz) (el 2 ps);
    mixed (px,px,py,py) (el 3 ps); mixed (px,px,py,pz) (el 4 ps);
    mixed (px,px,pz,pz) (el 5 ps); mixed (px,py,py,py) (el 6 ps);
    mixed (px,py,py,pz) (el 7 ps); mixed (px,py,pz,pz) (el 8 ps);
    mixed (px,pz,pz,pz) (el 9 ps);
    square py (el 10 ps);
    mixed (py,py,py,pz) (el 11 ps); mixed (py,py,pz,pz) (el 12 ps);
    mixed (py,pz,pz,pz) (el 13 ps);
    direct (el 14 ps)] in
  let th0 = PURE_REWRITE_CONV[beal_klein_iform_pull]
   (list_mk_comb(`beal_klein_iform_pull`,
      [beal_kv_form_tm;beal_kv_mk_tuple [px;py;pz]])) in
  let th1 = CONV_RULE (RAND_CONV (PURE_REWRITE_CONV (map fst entries))) th0 in
  let hs_t = map mk_eq (zip (map (vsubst (zip cx beal_kv_xyz)) beal_kv_t_exprs) tx @
                        zip (map (vsubst (zip cy beal_kv_xyz)) beal_kv_t_exprs) ty) in
  let hs_m = flat (map (fun th -> hyp th)
                    [smxx; smxy; smxz; smyy; smyz]) in
  let hs_m = filter (fun h -> not (mem h hs_t)) hs_m in
  let hs_v = setify (flat (map hyp svs)) in
  let hs_v = filter (fun h -> not (mem h hs_t) && not (mem h hs_m)) hs_v in
  let hs = hs_t @ hs_m @ hs_v @ map snd entries in
  if not (forall (fun h -> mem h hs) (hyp th1)) then
    beal_kv_fail "BEAL_KLEIN_VERIFY_PULL_SLP" else
  itlist DISCH hs th1;;

(* the three charts: the hypotheses that are not steps of the program stay   *)
(* as assumptions of the theorem                                             *)

let beal_kv_chart_vars = beal_kv_numbered "a" 15;;
let beal_kv_qhtj = beal_kv_ivars ["q";"h";"t";"j"];;

let beal_kv_pair_eq (ths:thm list) : thm =
  let rec go ths =
    match ths with
      [th] -> th
    | th::rest ->
        let r = go rest in
        let tm = mk_pair(lhand(concl th),lhand(concl r)) in
        MK_COMB(AP_TERM (rator(rator tm)) th,r)
    | [] -> beal_kv_fail "beal_kv_pair_eq" in
  go ths;;

let beal_kv_chart_slp (sel:thm) (chart:thm) (vol:term option) : thm =
  let entries = striplist dest_pair (rand(concl chart)) in
  let eqs = map2 (fun e a ->
    if e = beal_kv_zero_tm then (REFL e,[]) else
    let h = mk_eq(e,a) in (ASSUME h,[h])) entries beal_kv_chart_vars in
  let thf = TRANS chart (beal_kv_pair_eq (map fst eqs)) in
  let voltm = rand(rand(concl sel)) in
  let (thv,hv) =
    match vol with
      None -> (REFL voltm,[])
    | Some dv -> let h = mk_eq(voltm,dv) in (ASSUME h,[h]) in
  let th = TRANS sel (beal_kv_pair_eq [thf;thv]) in
  itlist DISCH (flat (map snd eqs) @ hv) th;;

let beal_kv_chart_m10_seq =
  let sel = UNDISCH(SPEC_ALL(CONJUNCT1 BEAL_KLEIN_VERIFY_SELECT)) in
  let th = beal_kv_chart_slp sel beal_kv_chart_m10 (Some `dv:int`) in
  (* replace the assumption ~(m = &0) by ~(dv = &0) *)
  let h = find (fun h -> is_neg h) (hyp th) in
  let (hs,c) = splitlist dest_imp (concl th) in
  let thu = rev_itlist (fun h th -> MP th (ASSUME h)) hs th in
  let meq = ASSUME (last hs) in
  let thn = EQ_MP (SYM (AP_TERM `(~)` (AP_THM (AP_TERM `(=):int->int->bool` meq)
                                               beal_kv_zero_tm)))
                  (ASSUME `~(dv:int = &0)`) in
  itlist DISCH hs (PROVE_HYP thn thu);;

let beal_kv_chart_m01_seq =
  let sel = UNDISCH_ALL(REWRITE_RULE[IMP_CONJ]
              (SPEC_ALL(CONJUNCT1(CONJUNCT2 BEAL_KLEIN_VERIFY_SELECT)))) in
  beal_kv_chart_slp sel beal_kv_chart_m01 None;;

let beal_kv_chart_side_seq =
  let sel = UNDISCH_ALL(REWRITE_RULE[IMP_CONJ]
              (SPEC_ALL(CONJUNCT2(CONJUNCT2 BEAL_KLEIN_VERIFY_SELECT)))) in
  beal_kv_chart_slp sel beal_kv_chart_side (Some `dv:int`);;

let beal_kv_chart_m10_slp = beal_kv_mk_slp beal_kv_qhtj beal_kv_chart_m10_seq
and beal_kv_chart_m01_slp = beal_kv_mk_slp beal_kv_qhtj beal_kv_chart_m01_seq
and beal_kv_chart_side_slp = beal_kv_mk_slp beal_kv_qhtj beal_kv_chart_side_seq;;

(* ------------------------------------------------------------------------- *)
(* Part 5: proof of closed formulas (the side conditions of the lemmas).     *)
(* ------------------------------------------------------------------------- *)

let BEAL_KLEIN_VERIFY_DIVIDES_LIT = prove
 (`(!a b k:int. a * k = b ==> a divides b) /\
   (!n r b k. &n * k + &r = b /\ 0 < r /\ r < n ==> ~(&n divides b))`,
  CONJ_TAC THENL [CONV_TAC INTEGER_RULE; ALL_TAC] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  DISCH_THEN(MP_TAC o MATCH_MP (INTEGER_RULE
   `(a:int) divides b ==> !k r. a * k + r = b ==> a divides r`)) THEN
  ASM_SMT_TAC[INT_DIVIDES_LE]);;

let beal_kv_prime_table : (int,thm) Hashtbl.t = Hashtbl.create 1000;;

let beal_kv_prime =
  let prime_tm = `prime` in
  fun (p:int) ->
    try Hashtbl.find beal_kv_prime_table p with Not_found ->
      let th = EQT_ELIM(PRIME_CONV (mk_comb(prime_tm,mk_small_numeral p))) in
      Hashtbl.add beal_kv_prime_table p th; th;;

let beal_kv_divides_tm = `int_divides`;;

(* |- a divides b, or |- ~(a divides b), for literals a > 0 and b *)

let beal_kv_divides_lit =
  let ths = CONJUNCTS BEAL_KLEIN_VERIFY_DIVIDES_LIT in
  let dv = SPEC_ALL (el 0 ths) and nd = SPEC_ALL (el 1 ths) in
  let va = `a:int` and vb = `b:int` and vk = `k:int` and vr = `r:num`
  and num0 = `0` in
  fun (a:beal_kv_val) (b:beal_kv_val) ->
    if Num.sign_num a.kv_n <= 0 then beal_kv_fail "beal_kv_divides_lit" else
    let r = mod_num b.kv_n a.kv_n in
    let k = beal_kv_val (quo_num (b.kv_n -/ r) a.kv_n) in
    let (th1,p) = beal_kv_mul a k in
    if Num.sign_num r = 0 then
      (true,MP (INST [a.kv_t,va; b.kv_t,vb; k.kv_t,vk] dv) th1)
    else
      let rv = beal_kv_val r in
      let (th2,_) = beal_kv_add p rv in
      let th3 = TRANS (AP_THM (AP_TERM beal_kv_add_tm th1) rv.kv_t) th2 in
      let nn = rand a.kv_t and rn = rand rv.kv_t in
      let th4 = EQT_ELIM(NUM_LT_CONV
                  (mk_comb(mk_comb(beal_kv_nlt_tm,num0),rn)))
      and th5 = EQT_ELIM(NUM_LT_CONV
                  (mk_comb(mk_comb(beal_kv_nlt_tm,rn),nn))) in
      (false,MP (INST [nn,beal_kv_vn; b.kv_t,vb; k.kv_t,vk; rn,vr] nd)
                (CONJ th3 (CONJ th4 th5)));;

let BEAL_KLEIN_VERIFY_NONZERO = prove
 (`(!n. 0 < n ==> ~(&n:int = &0)) /\ (!n. 0 < n ==> ~(-- &n:int = &0))`,
  REWRITE_TAC[INT_NEG_EQ_0; INT_OF_NUM_EQ] THEN ARITH_TAC);;

(* |- ~(a = &0) for a literal a <> 0 *)

let beal_kv_nonzero =
  let ths = CONJUNCTS BEAL_KLEIN_VERIFY_NONZERO in
  let pos = SPEC_ALL (el 0 ths) and neg = SPEC_ALL (el 1 ths) in
  let num0 = `0` in
  fun (a:beal_kv_val) ->
    let n = beal_kv_nat a.kv_t in
    MP (INST [n,beal_kv_vn] (if Num.sign_num a.kv_n > 0 then pos else neg))
       (EQT_ELIM(NUM_LT_CONV (mk_comb(mk_comb(beal_kv_nlt_tm,num0),n))));;

let rec beal_kv_prove (tm:term) : thm =
  match tm with
    Comb(Comb(Const("/\\",_),l),r) -> CONJ (beal_kv_prove l) (beal_kv_prove r)
  | Comb(Comb(Const("\\/",_),l),r) ->
      (try DISJ1 (beal_kv_prove l) r with Failure _ -> DISJ2 l (beal_kv_prove r))
  | Comb(Const("prime",_),p) -> beal_kv_prime (Num.int_of_num (dest_numeral p))
  | Comb(Comb(Const("int_divides",_) as op,a),b) ->
      let (tha,va) = beal_kv_eval a and (thb,vb) = beal_kv_eval b in
      let (ok,th) = beal_kv_divides_lit va vb in
      if not ok then beal_kv_fail "beal_kv_prove: divides" else
      EQ_MP (SYM (MK_COMB(AP_TERM op tha,thb))) th
  | Comb(Const("~",_) as ng,Comb(Comb(Const("int_divides",_) as op,a),b)) ->
      let (tha,va) = beal_kv_eval a and (thb,vb) = beal_kv_eval b in
      let (ok,th) = beal_kv_divides_lit va vb in
      if ok then beal_kv_fail "beal_kv_prove: not divides" else
      EQ_MP (SYM (AP_TERM ng (MK_COMB(AP_TERM op tha,thb)))) th
  | Comb(Comb(Const("=",_) as op,a),b) when type_of a = beal_kv_int_ty ->
      let (tha,va) = beal_kv_eval a and (thb,vb) = beal_kv_eval b in
      if va.kv_n =/ vb.kv_n then TRANS tha (SYM thb)
      else beal_kv_fail "beal_kv_prove: equation"
  | Comb(Const("~",_) as ng,Comb(Comb(Const("=",_) as op,a),b))
        when type_of a = beal_kv_int_ty ->
      let (tha,va) = beal_kv_eval a and (thb,vb) = beal_kv_eval b in
      let th = if Num.sign_num vb.kv_n = 0 && Num.sign_num va.kv_n <> 0
               then beal_kv_nonzero va
               else EQF_ELIM(INT_EQ_CONV (mk_eq(va.kv_t,vb.kv_t))) in
      EQ_MP (SYM (AP_TERM ng (MK_COMB(AP_TERM op tha,thb)))) th
  | Comb(Comb(Const(name,_) as op,a),b)
        when name = "int_lt" || name = "int_le" ->
      let (tha,va) = beal_kv_eval a and (thb,vb) = beal_kv_eval b in
      let th = EQT_ELIM((if name = "int_lt" then INT_LT_CONV else INT_LE_CONV)
                 (mk_comb(mk_comb(op,va.kv_t),vb.kv_t))) in
      EQ_MP (SYM (MK_COMB(AP_TERM op tha,thb))) th
  | Comb(Comb(Const("<=",_),Comb(Const("NUMERAL",_),_)),
         Comb(Const("NUMERAL",_),_)) -> EQT_ELIM(NUM_LE_CONV tm)
  | Comb(Const("~",_),Comb(Comb(Const("=",_),Comb(Const("NUMERAL",_),_)),
                           Comb(Const("NUMERAL",_),_))) ->
      EQF_ELIM(NUM_EQ_CONV (rand tm))
  | _ -> EQT_ELIM(NUM_REDUCE_CONV tm);;

(* discharge the assumptions of a theorem by beal_kv_prove *)

let beal_kv_discharge (th:thm) : thm =
  itlist (fun h th -> PROVE_HYP (beal_kv_prove h) th) (hyp th) th;;

(* ------------------------------------------------------------------------- *)
(* Part 1: the forms on ordinary integers (to find the witnesses: residues,  *)
(* cofactors, the exponents of the refutations, reduced bases).              *)
(* ------------------------------------------------------------------------- *)

let beal_kv_num (i:int) = Num.num_of_int i;;
let beal_kv_n3 = beal_kv_num 3 and beal_kv_n9 = beal_kv_num 9
and beal_kv_n12 = beal_kv_num 12;;

let beal_kv_m_tvals (f:num array) (v:num array) : num array =
  let x = v.(0) and y = v.(1) and z = v.(2) in
  let two = beal_kv_n2 in
  [| x */ (two */ f.(0)) +/ y */ f.(1) +/ z */ f.(2);
     x */ f.(1) +/ y */ f.(3) +/ z */ f.(4);
     x */ f.(2) +/ y */ f.(4) +/ z */ f.(5);
     x */ f.(3) +/ y */ f.(6) +/ z */ f.(7);
     x */ f.(4) +/ y */ f.(7) +/ z */ f.(8);
     x */ f.(5) +/ y */ f.(8) +/ z */ f.(9);
     x */ f.(6) +/ y */ (two */ f.(10)) +/ z */ f.(11);
     x */ f.(7) +/ y */ f.(11) +/ z */ f.(12);
     x */ f.(8) +/ y */ f.(12) +/ z */ f.(13);
     x */ f.(9) +/ y */ f.(13) +/ z */ (two */ f.(14)) |];;

let beal_kv_m_mvals (t:num array) (v:num array) : num array =
  let x = v.(0) and y = v.(1) and z = v.(2) in
  [| x */ t.(0) +/ y */ t.(1) +/ z */ t.(2);
     x */ t.(1) +/ y */ t.(3) +/ z */ t.(4);
     x */ t.(2) +/ y */ t.(4) +/ z */ t.(5);
     x */ t.(3) +/ y */ t.(6) +/ z */ t.(7);
     x */ t.(4) +/ y */ t.(7) +/ z */ t.(8);
     x */ t.(5) +/ y */ t.(8) +/ z */ t.(9) |];;

let beal_kv_m_avals (m:num array) : num array =
  [| m.(3) */ m.(5) -/ m.(4) */ m.(4);
     m.(2) */ m.(4) -/ m.(1) */ m.(5);
     m.(1) */ m.(4) -/ m.(2) */ m.(3);
     m.(0) */ m.(5) -/ m.(2) */ m.(2);
     m.(1) */ m.(2) -/ m.(0) */ m.(4);
     m.(0) */ m.(3) -/ m.(1) */ m.(1) |];;

let beal_kv_m_h (f:num array) (v:num array) : num =
  let t = beal_kv_m_tvals f v in
  let m = beal_kv_m_mvals t v in
  let a = beal_kv_m_avals m in
  minus_num (m.(0) */ a.(0) +/ m.(1) */ a.(1) +/ m.(2) */ a.(2));;

let beal_kv_m_t9 (f:num array) (v:num array) : num =
  let t = beal_kv_m_tvals f v in
  let m = beal_kv_m_mvals t v in
  let a = beal_kv_m_avals m in
  let two = beal_kv_n2 in
  let g1 = minus_num (a.(0) */ t.(0) +/ a.(3) */ t.(3) +/ a.(5) */ t.(5) +/
                      two */ (a.(1) */ t.(1) +/ a.(2) */ t.(2) +/ a.(4) */ t.(4)))
  and g2 = minus_num (a.(0) */ t.(1) +/ a.(3) */ t.(6) +/ a.(5) */ t.(8) +/
                      two */ (a.(1) */ t.(3) +/ a.(2) */ t.(4) +/ a.(4) */ t.(7)))
  and g3 = minus_num (a.(0) */ t.(2) +/ a.(3) */ t.(7) +/ a.(5) */ t.(9) +/
                      two */ (a.(1) */ t.(4) +/ a.(2) */ t.(5) +/ a.(4) */ t.(8))) in
  let w1 = a.(0) */ g1 +/ a.(1) */ g2 +/ a.(2) */ g3
  and w2 = a.(1) */ g1 +/ a.(3) */ g2 +/ a.(4) */ g3
  and w3 = a.(2) */ g1 +/ a.(4) */ g2 +/ a.(5) */ g3 in
  g1 */ w1 +/ g2 */ w2 +/ g3 */ w3;;

let beal_kv_m_q (f:num array) (v:num array) : num =
  let x = v.(0) and y = v.(1) and z = v.(2) in
  let two = beal_kv_n2 and three = beal_kv_n3 in
  (((f.(0) */ x +/ two */ (f.(1) */ y +/ f.(2) */ z)) */ x +/
    three */ ((f.(3) */ y +/ two */ f.(4) */ z) */ y +/ f.(5) */ z */ z)) */ x +/
   two */ (((f.(6) */ y +/ three */ f.(7) */ z) */ y +/
            three */ f.(8) */ z */ z) */ y +/ f.(9) */ z */ z */ z)) */ x +/
  ((((f.(10) */ y +/ two */ f.(11) */ z) */ y +/ three */ f.(12) */ z */ z) */ y +/
    two */ f.(13) */ z */ z */ z) */ y +/ f.(14) */ z */ z */ z */ z);;

let beal_kv_m_det (p:num array) : num =
  (* p = x1 x2 x3 y1 y2 y3 z1 z2 z3 (columns) *)
  p.(0) */ (p.(4) */ p.(8) -/ p.(5) */ p.(7)) +/
  p.(1) */ (p.(5) */ p.(6) -/ p.(3) */ p.(8)) +/
  p.(2) */ (p.(3) */ p.(7) -/ p.(4) */ p.(6));;

(* the exponent of the prime p in x (x <> 0) *)

let beal_kv_val_p (p:num) (x:num) : int =
  if x =/ beal_kv_n0 then 1000000 else
  let rec go x k = if mod_num x p =/ beal_kv_n0 then go (quo_num x p) (k + 1)
                   else k in
  go x 0;;

(* a basis with small entries of the lattice generated by three or more      *)
(* columns (of rank three): columns (u1,0,0), (v1,v2,0), (w1,w2,w3) with v1  *)
(* and w1 reduced modulo u1 and w2 modulo v2                                 *)

let beal_kv_reduce_cols (cs:num array list) : num array =
  let cols = Array.of_list (map Array.copy cs) in
  let sub b a k = Array.set cols b
     (Array.init 3 (fun t -> cols.(b).(t) -/ k */ cols.(a).(t))) in
  let rec gcd_step idxs row =
    let nz = filter (fun i -> not (cols.(i).(row) =/ beal_kv_n0)) idxs in
    if length nz <= 1 then nz else
    let nz = sort (fun i j -> abs_num cols.(i).(row) <=/ abs_num cols.(j).(row)) nz in
    let a = hd nz in
    List.iter (fun b ->
      sub b a (floor_num (cols.(b).(row) // cols.(a).(row)))) (tl nz);
    gcd_step idxs row in
  let pick idxs row =
    match gcd_step idxs row with
      [i] -> (i,filter (fun k -> k <> i) idxs)
    | _ -> beal_kv_fail "beal_kv_reduce_cols" in
  let (w,rest) = pick (0--(Array.length cols - 1)) 2 in
  let (v,rest) = pick rest 1 in
  let (u,_) = pick rest 0 in
  let fix i row = if cols.(i).(row) </ beal_kv_n0 then
                    Array.set cols i (Array.map minus_num cols.(i)) in
  fix u 0; fix v 1; fix w 2;
  sub v u (floor_num (cols.(v).(0) // cols.(u).(0)));
  sub w v (floor_num (cols.(w).(1) // cols.(v).(1)));
  sub w u (floor_num (cols.(w).(0) // cols.(u).(0)));
  Array.concat [cols.(u); cols.(v); cols.(w)];;

let beal_kv_reduce_basis (p:num array) : num array =
  beal_kv_reduce_cols [Array.sub p 0 3; Array.sub p 3 3; Array.sub p 6 3];;

(* the test of the certificates on ordinary integers *)

let beal_kv_m_divides (a:num) (b:num) : bool =
  if a =/ beal_kv_n0 then b =/ beal_kv_n0 else mod_num b a =/ beal_kv_n0;;

let beal_kv_m_test (f:num array) (dc:num) (z:num array) (r:num) (s:num) : bool =
  let pw x k = power_num x (beal_kv_num k) in
  beal_kv_m_divides (pw r 4 */ s) (beal_kv_n3 */ beal_kv_m_q f z) &&
  beal_kv_m_divides (dc */ dc */ pw r 6 */ s) (beal_kv_m_h f z) &&
  beal_kv_m_divides (beal_kv_n9 */ pw dc 6 */ pw r 14 */ s)
                    (beal_kv_n12 */ beal_kv_m_t9 f z);;

let beal_kv_m_mulvec (p:num array) (w:num array) : num array =
  Array.init 3 (fun t -> p.(t) */ w.(0) +/ p.(3 + t) */ w.(1) +/
                         p.(6 + t) */ w.(2));;

let beal_kv_small_primes = [2;3;5;7;11;13;17;19;23];;

(* The lattice of an obstruction certificate (columns of pm / r) is enlarged *)
(* at the small primes l other than p as long as some vector of the lattice  *)
(* divided by l passes the test: the volume n loses these factors, and the   *)
(* tests of the basis are then done modulo much smaller numbers.             *)

let beal_kv_saturate (f:num array) (dc:num) (d:num) (p:int) (pm:num array)
    (r:num) : num array * num =
  let rec loop pm r =
    let n = abs_num (quo_num (dc */ beal_kv_m_det pm */ d) (r */ r */ r)) in
    let ls = filter (fun l -> l <> p &&
                              mod_num n (beal_kv_num l) =/ beal_kv_n0)
                    beal_kv_small_primes in
    let rec try_primes ls =
      match ls with
        [] -> (pm,r)
      | l::rest ->
          let ln = beal_kv_num l in
          let rl = r */ ln in
          let found = ref None in
          (try
             for x = 0 to l - 1 do for y = 0 to l - 1 do for z = 0 to l - 1 do
               if x <> 0 || y <> 0 || z <> 0 then
                 let v = beal_kv_m_mulvec pm
                   [| beal_kv_num x; beal_kv_num y; beal_kv_num z |] in
                 if beal_kv_m_test f dc v rl beal_kv_n1 then
                   (found := Some v; raise Exit)
             done done done
           with Exit -> ());
          (match !found with
             None -> try_primes rest
           | Some v ->
               let sc i = Array.map (fun t -> ln */ t) (Array.sub pm i 3) in
               let pm' = beal_kv_reduce_cols [sc 0; sc 3; sc 6; v] in
               let g = Array.fold_left gcd_num rl pm' in
               loop (Array.map (fun t -> quo_num t g) pm') (quo_num rl g)) in
    try_primes ls in
  loop pm r;;

(* ------------------------------------------------------------------------- *)
(* Part 2: the data.                                                         *)
(* ------------------------------------------------------------------------- *)

let beal_kv_candidates : (term * num array) array =
  Array.of_list (map (fun tm ->
      (tm,Array.of_list (map beal_kv_dest_lit (striplist dest_pair tm))))
    (dest_list (rand(concl beal_klein_candidates))));;

let beal_kv_boxes : (term * num array * num * num) array =
  Array.of_list (map (fun tm ->
      let (f,gd) = dest_pair tm in
      let (g,d) = dest_pair gd in
      (tm,Array.of_list (map beal_kv_dest_lit (striplist dest_pair f)),
       beal_kv_dest_lit g,beal_kv_dest_lit d))
    (dest_list (rand(concl beal_klein_boxes))));;

type beal_kv_cert =
    Kv_good of int * num array
  | Kv_obs of int * num * num * num * num array     (* p, n, d, r, P *)
  | Kv_box of int * num * num array;;               (* i, r, P *)

let beal_kv_parse_token (s:string) : beal_kv_cert =
  let parts = String.split_on_char ',' s in
  let nm s =
    if String.length s > 0 && String.get s 0 = '-' then
      minus_num (num_of_string (String.sub s 1 (String.length s - 1)))
    else num_of_string s in
  match parts with
    [p] -> Kv_good(int_of_string p,
                   [| beal_kv_n0; beal_kv_n0; beal_kv_n1 |])
  | ["g";p;x;y;z] -> Kv_good(int_of_string p,[| nm x; nm y; nm z |])
  | "o"::p::n::d::r::rest when length rest = 9 ->
      Kv_obs(int_of_string p,nm n,nm d,nm r,Array.of_list (map nm rest))
  | "b"::i::r::rest when length rest = 9 ->
      Kv_box(int_of_string i,nm r,Array.of_list (map nm rest))
  | _ -> beal_kv_fail ("beal_kv_parse_token: " ^ s);;

(* ------------------------------------------------------------------------- *)
(* Part 3: the provers of the three kinds of certificate.                    *)
(* ------------------------------------------------------------------------- *)

let BEAL_KLEIN_VERIFY_SCALE_EQ = prove
 (`!g r s4 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15
    b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15.
        r pow 4 = s4 /\
        g * x1 = s4 * b1 /\ g * x2 = s4 * b2 /\ g * x3 = s4 * b3 /\
        g * x4 = s4 * b4 /\ g * x5 = s4 * b5 /\ g * x6 = s4 * b6 /\
        g * x7 = s4 * b7 /\ g * x8 = s4 * b8 /\ g * x9 = s4 * b9 /\
        g * x10 = s4 * b10 /\ g * x11 = s4 * b11 /\ g * x12 = s4 * b12 /\
        g * x13 = s4 * b13 /\ g * x14 = s4 * b14 /\ g * x15 = s4 * b15
        ==> beal_klein_iform_scale g
             (x1,x2,x3,x4,x5,x6,x7,x8,x9,x10,x11,x12,x13,x14,x15) =
            beal_klein_iform_scale (r pow 4)
             (b1,b2,b3,b4,b5,b6,b7,b8,b9,b10,b11,b12,b13,b14,b15)`,
  REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[beal_klein_iform_scale]);;

let BEAL_KLEIN_VERIFY_DET_SLP =
  let tm = `beal_klein_imat_det
             ((x1:int,x2:int,x3:int),(y1:int,y2:int,y3:int),
              (z1:int,z2:int,z3:int))` in
  let th = PURE_REWRITE_CONV[beal_klein_imat_det; beal_klein_ivec_dot;
                             beal_klein_ivec_cross] tm in
  let h = mk_eq(rand(concl th),`dt:int`) in
  DISCH h (TRANS th (ASSUME h));;

let beal_kv_pull_slp = beal_kv_mk_slp
  (beal_kv_form_vars @ beal_kv_col_x @ beal_kv_col_y @ beal_kv_col_z)
  BEAL_KLEIN_VERIFY_PULL_SLP;;

let beal_kv_det_slp = beal_kv_mk_slp
  (beal_kv_col_x @ beal_kv_col_y @ beal_kv_col_z) BEAL_KLEIN_VERIFY_DET_SLP;;

let beal_kv_var_a = `A:beal_klein_iform` and beal_kv_var_b = `B:beal_klein_iform`
and beal_kv_var_ab = `Ab:beal_klein_iform` and beal_kv_var_p = `P:beal_klein_imat`
and beal_kv_var_z = `z:beal_klein_ivec` and beal_kv_var_w = `w:beal_klein_ivec`
and beal_kv_var_pn = `p:num`;;

let beal_kv_tuple_vals (tm:term) : beal_kv_val list =
  map beal_kv_val_of_term (striplist dest_pair tm);;

let beal_kv_mk_vec (vs:beal_kv_val list) = beal_kv_mk_tuple (map (fun v -> v.kv_t) vs);;

let beal_kv_mk_mat (vs:beal_kv_val list) =
  match vs with
    [a;b;c;d;e;f;g;h;i] ->
      mk_pair(beal_kv_mk_vec [a;b;c],
              mk_pair(beal_kv_mk_vec [d;e;f],beal_kv_mk_vec [g;h;i]))
  | _ -> beal_kv_fail "beal_kv_mk_mat";;

(* timers (seconds) for the report *)

let beal_kv_timers : (string,float ref * int ref) Hashtbl.t = Hashtbl.create 20;;

let beal_kv_timed (name:string) (f:'a -> 'b) (x:'a) : 'b =
  let (t,c) = try Hashtbl.find beal_kv_timers name with Not_found ->
                let r = (ref 0.0,ref 0) in Hashtbl.add beal_kv_timers name r; r in
  let t0 = Sys.time() in
  let r = f x in
  t := !t +. (Sys.time() -. t0); incr c; r;;

let beal_kv_report_timers () =
  let l = Hashtbl.fold (fun k (t,c) acc -> (k,!t,!c)::acc) beal_kv_timers [] in
  List.iter (fun (k,t,c) -> Printf.printf "  %-24s %9.2f s  %7d calls\n%!" k t c)
            (sort (fun (a,_,_) (b,_,_) -> a <= b) l);;

(* the chart of a candidate: |- select (q,h,t,j) = (A,dc), the entries of A  *)
(* and dc                                                                    *)

let beal_kv_chart (a:num array) : thm * beal_kv_val list * beal_kv_val =
  let m = a.(1) */ a.(1) */ a.(1) +/ beal_kv_n2 */ a.(0) */ a.(2) in
  let slp = if not (m =/ beal_kv_n0) then beal_kv_chart_m10_slp
            else if not (a.(3) =/ beal_kv_n0) then beal_kv_chart_m01_slp
            else beal_kv_chart_side_slp in
  let (th,_,_) = beal_kv_run_slp slp (map beal_kv_val (Array.to_list a)) [] in
  let th' = beal_kv_discharge th in
  let (f,d) = dest_pair(rand(concl th')) in
  (th',beal_kv_tuple_vals f,beal_kv_val_of_term d);;

(* ---- good primes ---- *)

let beal_kv_good_struct =
  let vars = [`q:int`;`h:int`;`t:int`;`j:int`] and vp = `p:num` in
  fun (lemma:thm) ->
    let lem = SPEC_ALL lemma in
    fun (a:num array) (p:int) ->
      let th = INST ((mk_small_numeral p,vp) ::
                     map2 (fun x v -> (beal_kv_lit x,v)) (Array.to_list a) vars)
                    lem in
      MP th (beal_kv_prove (lhand(concl th)));;

let beal_kv_good_m10_e3 = beal_kv_good_struct BEAL_KLEIN_VERIFY_GOOD_M10_E3
and beal_kv_good_m10_e1 = beal_kv_good_struct BEAL_KLEIN_VERIFY_GOOD_M10_E1
and beal_kv_good_m01_e1 = beal_kv_good_struct BEAL_KLEIN_VERIFY_GOOD_M01_E1;;

let beal_kv_pow_num (p:num) (k:int) = power_num p (beal_kv_num k);;

(* the vector e3 in the chart m10, refutation by K: the six values that      *)
(* depend on q and h only are computed once for each pair                    *)

let beal_kv_good_m10_e3_k =
  let lem = SPEC_ALL BEAL_KLEIN_VERIFY_GOOD_M10_E3_K in
  let iv s = mk_var(s,beal_kv_int_ty) in
  let vq = iv "q" and vh = iv "h" in
  let index v = if v = vq then 0 else if v = vh then 1
                else beal_kv_fail "beal_kv_good_m10_e3_k" in
  let fs = map (beal_kv_compile index)
               (beal_kv_rhs_parts @ beal_kv_k_parts @ [beal_kv_d_tm]) in
  let names = map iv ["r0";"r1";"r2";"k1";"k0";"dd"] in
  let table : (int,(thm * beal_kv_val) list) Hashtbl.t = Hashtbl.create 500 in
  let ve = `e:num` and vmm = iv "mm" in
  let vars = map iv ["q";"h";"t";"j"] in
  fun (a:num array) (p:int) ->
    let key = (Num.int_of_num a.(0) + 1000) * 2000 + Num.int_of_num a.(1) + 1000 in
    let qh = try Hashtbl.find table key with Not_found ->
        let q = beal_kv_val a.(0) and h = beal_kv_val a.(1) in
        let env = [| (REFL q.kv_t,q); (REFL h.kv_t,h) |] in
        let r = map (fun f -> f env) fs in
        Hashtbl.add table key r; r in
    let k1 = (snd(el 3 qh)).kv_n and k0 = (snd(el 4 qh)).kv_n in
    let q = a.(0) and h = a.(1) and t = a.(2) in
    let kw = (minus_num (beal_kv_n3 */ q) */ t +/ k1) */ t +/ k0 in
    let e = beal_kv_val_p (beal_kv_num p) (beal_kv_n3 */ kw) + 1 in
    if e > 4 then beal_kv_fail "beal_kv_good_m10_e3_k: exponent" else
    let mm = h */ h */ h +/ beal_kv_n2 */ q */ t in
    let th = INST ([mk_small_numeral p,beal_kv_var_pn; mk_small_numeral e,ve;
                    beal_kv_lit mm,vmm] @
                   map2 (fun (_,v) x -> (v.kv_t,x)) qh names @
                   map2 (fun x v -> (beal_kv_lit x,v)) (Array.to_list a) vars)
                  lem in
    let rec split k tm = if k = 0 then tm else split (k - 1) (rand tm) in
    let rest = split 6 (lhand(concl th)) in
    MP th (itlist (fun (th,_) acc -> CONJ th acc) qh (beal_kv_prove rest));;

(* a refutation: the first of the three values whose exponent of p is too    *)
(* small; vals and moduli are the three pairs (value with its factor, the    *)
(* modulus of the test)                                                      *)

let beal_kv_find_refutation (p:num) (parts:(num * num) list) : int * int =
  let rec go i l =
    match l with
      [] -> beal_kv_fail "beal_kv_find_refutation"
    | (v,m)::rest ->
        let e = beal_kv_val_p p v in
        if e < beal_kv_val_p p m then (i,e + 1) else go (i + 1) rest in
  go 0 parts;;

let beal_kv_good_gen =
  let lem = SPEC_ALL BEAL_KLEIN_VERIFY_GOOD_GEN
  and pass = SPEC_ALL BEAL_KLEIN_VERIFY_TEST_PASS
  and fails = map SPEC_ALL [BEAL_KLEIN_VERIFY_TEST_FAIL_Q;
                            BEAL_KLEIN_VERIFY_TEST_FAIL_H;
                            BEAL_KLEIN_VERIFY_TEST_FAIL_T]
  and slps = [beal_kv_q_mod; beal_kv_h_mod; beal_kv_t9_mod] in
  let iv s = mk_var(s,beal_kv_int_ty) in
  fun (a:num array) (p:int) (z:num array) ->
    let (thsel,fa,dc) = beal_kv_chart a in
    let fn = Array.of_list (map (fun v -> v.kv_n) fa) in
    let pn = beal_kv_num p in
    let zv = map beal_kv_val (Array.to_list z) in
    let ftm = lhand(rand(concl thsel)) and ztm = beal_kv_mk_vec zv in
    let d2 = dc.kv_n */ dc.kv_n in
    let d6 = d2 */ d2 */ d2 in
    let qz = beal_kv_m_q fn z and hz = beal_kv_m_h fn z
    and tz = beal_kv_m_t9 fn z in
    (* the test with r = 1, s = p *)
    let n1 = pn and n2 = d2 */ pn and n3 = beal_kv_n9 */ d6 */ pn in
    let run slp n =
      let nv = beal_kv_val n in
      let (th,env,_) = beal_kv_run_slp slp (fa @ zv @ [nv]) [] in
      (th,nv,beal_kv_val_of_term (rand(rator(concl th)))) in
    let (thq,n1v,q0) = run beal_kv_q_mod n1
    and (thh,n2v,h0) = run beal_kv_h_mod n2
    and (tht,n3v,t0) = run beal_kv_t9_mod n3 in
    let one = beal_kv_one_tm and ptm = beal_kv_lit pn in
    let thp = INST [ftm,beal_kv_var_a; dc.kv_t,iv "d";
                    ztm,beal_kv_var_z; one,iv "r"; ptm,iv "s";
                    q0.kv_t,iv "q0"; h0.kv_t,iv "h0"; t0.kv_t,iv "t0";
                    n1v.kv_t,iv "n1"; n2v.kv_t,iv "n2"; n3v.kv_t,iv "n3"] pass in
    let ant = lhand(concl thp) in
    let rest = rand(rand(rand ant)) in
    let thpass = MP thp (CONJ thq (CONJ thh (CONJ tht (beal_kv_prove rest)))) in
    (* the test with r = p, s = 1 fails *)
    let p4 = beal_kv_pow_num pn 4 in
    let parts = [(beal_kv_n3 */ qz,p4);
                 (hz,d2 */ beal_kv_pow_num pn 6);
                 (beal_kv_n12 */ tz,beal_kv_n9 */ d6 */ beal_kv_pow_num pn 14)] in
    let (i,k) = beal_kv_find_refutation pn parts in
    let mv = beal_kv_val (beal_kv_pow_num pn k) in
    let (thx,_,_) = beal_kv_run_slp (el i slps) (fa @ zv @ [mv]) [] in
    let x0 = rand(rator(concl thx)) in
    let thf = INST [ftm,beal_kv_var_a; dc.kv_t,iv "d";
                    ztm,beal_kv_var_z; ptm,iv "r"; one,iv "s";
                    x0,iv (el i ["q0";"h0";"t0"]); mv.kv_t,iv "m"] (el i fails) in
    let thfail = MP thf (CONJ thx (beal_kv_prove (rand(lhand(concl thf))))) in
    let thg = INST ((ftm,beal_kv_var_a) :: (dc.kv_t,iv "d") ::
                    (ztm,beal_kv_var_z) :: (mk_small_numeral p,beal_kv_var_pn) ::
                    map2 (fun x v -> (beal_kv_lit x,iv v)) (Array.to_list a)
                         ["q";"h";"t";"j"]) lem in
    let ant = lhand(concl thg) in
    (* select /\ ~(d = 0) /\ prime /\ 5 <= p /\ ~(p = 7) /\ pass /\ fail *)
    let c2 = rand ant in
    let side = list_mk_conj (fst(chop_list 4 (conjuncts c2))) in
    let ths = beal_kv_prove side in
    let rec assemble l last =
      match l with [] -> last | th::rest -> CONJ th (assemble rest last) in
    MP thg (CONJ thsel (assemble (CONJUNCTS ths) (CONJ thpass thfail)));;

let beal_kv_good (a:num array) (p:int) (z:num array) : thm =
  let m = a.(1) */ a.(1) */ a.(1) +/ beal_kv_n2 */ a.(0) */ a.(2) in
  let zl = map Num.int_of_num (Array.to_list z) in
  if zl = [0;0;1] && not (m =/ beal_kv_n0) then
    beal_kv_timed "good e3 (chart m10)"
      (fun p -> try beal_kv_good_m10_e3_k a p
                with Failure _ -> beal_kv_good_m10_e3 a p) p
  else if zl = [1;0;0] && not (m =/ beal_kv_n0) then
    beal_kv_timed "good e1 (chart m10)" (beal_kv_good_m10_e1 a) p
  else if zl = [1;0;0] && not (a.(3) =/ beal_kv_n0) then
    beal_kv_timed "good e1 (chart m01)" (beal_kv_good_m01_e1 a) p
  else beal_kv_timed "good, by the tests" (beal_kv_good_gen a p) z;;

(* ---- tests of a pulled-back tensor ---- *)

let BEAL_KLEIN_VERIFY_COPY_DOWN = prove
 (`!x c c' nn m:int.
        (x == c) (mod nn) /\ m divides nn /\ (c == c') (mod m)
        ==> (x == c') (mod m)`,
  CONV_TAC INTEGER_RULE);;

(* the three lemmas of a failing test with the hypotheses one by one, the    *)
(* divisibility of the modulus first                                         *)

let beal_kv_fail_lemmas =
  let taut = TAUT `(a /\ b /\ c ==> d) <=> (b ==> a ==> c ==> d)` in
  map (fun th -> PURE_ONCE_REWRITE_RULE[taut] (SPEC_ALL th))
   [BEAL_KLEIN_VERIFY_PTEST_FAIL_Q; BEAL_KLEIN_VERIFY_PTEST_FAIL_H;
    BEAL_KLEIN_VERIFY_PTEST_FAIL_T];;

type beal_kv_qpart =
 { qp_thm : thm;            (* (final (x) == qv) (mod m) ==> (q B (x,y,z) == qv) (mod m) *)
   qp_env : beal_kv_env };;

type beal_kv_ctx =
 { cx_b : beal_kv_val list;                (* the entries of B *)
   cx_bn : num array;
   cx_btm : term;
   cx_g : beal_kv_val;
   cx_n : beal_kv_val;
   cx_d : beal_kv_val;
   cx_master : (beal_kv_val * (thm * beal_kv_val) list) option ref;
   cx_copy : (string,(thm * beal_kv_val) list) Hashtbl.t;
   cx_qpart : (string,beal_kv_qpart) Hashtbl.t;
   cx_side : (string,thm) Hashtbl.t };;

let beal_kv_mk_ctx (b:beal_kv_val list) (g:beal_kv_val) (n:beal_kv_val)
    (d:beal_kv_val) : beal_kv_ctx =
  { cx_b = b;
    cx_bn = Array.of_list (map (fun v -> v.kv_n) b);
    cx_btm = beal_kv_mk_vec b;
    cx_g = g; cx_n = n; cx_d = d;
    cx_master = ref None;
    cx_copy = Hashtbl.create 10;
    cx_qpart = Hashtbl.create 100;
    cx_side = Hashtbl.create 10 };;

let beal_kv_mod_slps = [| beal_kv_q_mod; beal_kv_h_mod; beal_kv_t9_mod |];;

let beal_kv_iv s = mk_var(s,beal_kv_int_ty);;

(* the residues of the entries of B modulo m (the first 15 steps of the      *)
(* three programs), from those modulo a multiple of m if there are any       *)

let beal_kv_copy_stage =
  let down = SPEC_ALL BEAL_KLEIN_VERIFY_COPY_DOWN in
  let vx = beal_kv_iv "x" and vc = beal_kv_iv "c" and vc' = beal_kv_iv "c'"
  and vnn = beal_kv_iv "nn" and vm = beal_kv_iv "m" in
  fun (cx:beal_kv_ctx) (m:beal_kv_val) ->
    let key = string_of_num m.kv_n in
    try Hashtbl.find cx.cx_copy key with Not_found ->
      let res =
        match !(cx.cx_master) with
          Some(mm,pre) when mod_num mm.kv_n m.kv_n =/ beal_kv_n0 &&
                            not (mm.kv_n =/ m.kv_n) ->
            let (_,thd) = beal_kv_divides_lit m mm in
            map2 (fun b (th,c) ->
              let (thr,c') = beal_kv_reduce c m in
              (MP (INST [b.kv_t,vx; c.kv_t,vc; c'.kv_t,vc'; mm.kv_t,vnn;
                         m.kv_t,vm] down) (CONJ th (CONJ thd thr)),c'))
              cx.cx_b pre
        | _ -> map (fun b -> beal_kv_reduce b m) cx.cx_b in
      Hashtbl.add cx.cx_copy key res; res;;

let beal_kv_set_master (cx:beal_kv_ctx) (m:beal_kv_val) : unit =
  cx.cx_master := Some(m,beal_kv_copy_stage cx m);;

(* |- (X B w == x0) (mod m) for X = q, h, t9 (i = 0, 1, 2), and x0. For q    *)
(* the steps that do not depend on the first coordinate are done once for    *)
(* each (m, second and third coordinate).                                    *)

let beal_kv_run_mod =
  let slpq = beal_kv_q_mod in
  let nq = Array.length slpq.slp_steps in
  let (_,jq,fq) = Array.get slpq.slp_steps (nq - 1) in
  let index v = let rec go i = if Array.get slpq.slp_vars i = v then i
                               else go (i + 1) in go 0 in
  let xi = index (beal_kv_iv "x") in
  let vx = beal_kv_iv "x" and vqv = Array.get slpq.slp_vars jq in
  fun (cx:beal_kv_ctx) (i:int) (w:beal_kv_val list) (m:beal_kv_val) ->
    if i <> 0 then
      let slp = Array.get beal_kv_mod_slps i in
      let (th,_,_) = beal_kv_run_slp slp (cx.cx_b @ w @ [m])
                                     (beal_kv_copy_stage cx m) in
      (th,beal_kv_val_of_term (rand(rator(concl th))))
    else
      let key = string_of_num m.kv_n ^ "," ^ string_of_num (el 1 w).kv_n ^
                "," ^ string_of_num (el 2 w).kv_n in
      try
        let qp = Hashtbl.find cx.cx_qpart key in
        let x = hd w in
        Array.set qp.qp_env xi (REFL x.kv_t,x);
        let (th,v) = fq qp.qp_env in
        let (th',r) = beal_kv_cong_eq th v m in
        (MP (INST [x.kv_t,vx; r.kv_t,vqv] qp.qp_thm) th',r)
      with Not_found ->
        let (th,env,hyp) = beal_kv_run_slp slpq (cx.cx_b @ w @ [m])
                                           (beal_kv_copy_stage cx m) in
        let inst = filter (fun (_,v) -> v <> vx && v <> vqv)
          (Array.to_list (Array.mapi (fun k v ->
             ((snd(Array.get env k)).kv_t,v)) slpq.slp_vars)) in
        let th0 = INST inst slpq.slp_thm in
        let thp = rev_itlist (fun k th -> MP th (Array.get hyp k))
                             (0--(nq - 2)) th0 in
        Hashtbl.add cx.cx_qpart key { qp_thm = thp; qp_env = Array.copy env };
        (th,beal_kv_val_of_term (rand(rator(concl th))));;

let beal_kv_ptest_inst (cx:beal_kv_ctx) (s:beal_kv_val) =
  [cx.cx_btm,beal_kv_var_b; cx.cx_g.kv_t,beal_kv_iv "g";
   cx.cx_n.kv_t,beal_kv_iv "n"; cx.cx_d.kv_t,beal_kv_iv "d";
   s.kv_t,beal_kv_iv "s"];;

(* |- beal_klein_verify_ptest B g n d s w *)

let beal_kv_ptest_pass =
  let pass = SPEC_ALL BEAL_KLEIN_VERIFY_PTEST_PASS in
  fun (cx:beal_kv_ctx) (s:beal_kv_val) (w:beal_kv_val list) ->
    let g = cx.cx_g.kv_n and n = cx.cx_n.kv_n and sn = s.kv_n in
    let pw x k = power_num x (beal_kv_num k) in
    let n1 = beal_kv_val (g */ pw sn 4)
    and n2 = beal_kv_val (pw g 3 */ pw n 2 */ pw sn 6)
    and n3 = beal_kv_val (beal_kv_n9 */ pw g 8 */ pw n 6 */ pw sn 14) in
    let (thq,q0) = beal_kv_run_mod cx 0 w n1
    and (thh,h0) = beal_kv_run_mod cx 1 w n2
    and (tht,t0) = beal_kv_run_mod cx 2 w n3 in
    let th = INST (beal_kv_ptest_inst cx s @
                   [beal_kv_mk_vec w,beal_kv_var_w;
                    q0.kv_t,beal_kv_iv "q0"; h0.kv_t,beal_kv_iv "h0";
                    t0.kv_t,beal_kv_iv "t0"; n1.kv_t,beal_kv_iv "n1";
                    n2.kv_t,beal_kv_iv "n2"; n3.kv_t,beal_kv_iv "n3"]) pass in
    let rest = rand(rand(rand(lhand(concl th)))) in
    MP th (CONJ thq (CONJ thh (CONJ tht (beal_kv_prove rest))));;

(* |- ~(beal_klein_verify_ptest B g n d s w), by the value number i modulo m *)

let beal_kv_ptest_fail =
  let names = ["q0";"h0";"t0"] in
  let vm = beal_kv_iv "m" in
  let three = beal_kv_ival 3 in
  let neg_tm = `(~)` in
  fun (cx:beal_kv_ctx) (s:beal_kv_val) (w:beal_kv_val list) (i:int)
      (m:beal_kv_val) ->
    let (thx,x0) = beal_kv_run_mod cx i w m in
    let key = string_of_int i ^ "," ^ string_of_num m.kv_n ^ "," ^
              string_of_num s.kv_n in
    let lem = try Hashtbl.find cx.cx_side key with Not_found ->
        let th = INST ((m.kv_t,vm) :: beal_kv_ptest_inst cx s)
                      (el i beal_kv_fail_lemmas) in
        let t = MP th (beal_kv_prove (lhand(concl th))) in
        Hashtbl.add cx.cx_side key t; t in
    let th1 = MP (INST [beal_kv_mk_vec w,beal_kv_var_w;
                        x0.kv_t,beal_kv_iv (el i names)] lem) thx in
    let c = lhand(concl th1) in
    let thn =
      if i = 0 then
        let (th3,v3) = beal_kv_mul three x0 in
        let (ok,thd) = beal_kv_divides_lit m v3 in
        if ok then beal_kv_fail "beal_kv_ptest_fail" else
        EQ_MP (SYM (AP_TERM neg_tm
                 (AP_TERM (mk_comb(beal_kv_divides_tm,m.kv_t)) th3))) thd
      else beal_kv_prove c in
    MP th1 thn;;

(* |- !x y z. x < p /\ y < p /\ z < p /\ ~(x = 0 /\ y = 0 /\ z = 0)          *)
(*            ==> ~(beal_klein_verify_ptest B g n d (&p) (&x,&y,&z))         *)

let beal_kv_blocked =
  let expand = [2,el 0 BEAL_KLEIN_VERIFY_EXPAND;
                3,el 1 BEAL_KLEIN_VERIFY_EXPAND;
                7,el 2 BEAL_KLEIN_VERIFY_EXPAND] in
  let ptest_tm = `beal_klein_verify_ptest` in
  fun (cx:beal_kv_ctx) (p:int) ->
    let pn = beal_kv_num p in
    let s = beal_kv_val pn in
    let g = cx.cx_g.kv_n and n = cx.cx_n.kv_n and d = cx.cx_d.kv_n in
    let pw x k = power_num x (beal_kv_num k) in
    let m1 = g */ pw pn 4
    and m2 = pw g 3 */ pw n 2 */ pw pn 6
    and m3 = beal_kv_n9 */ pw g 8 */ pw n 6 */ pw pn 14 in
    let d2 = d */ d in
    let d6 = d2 */ d2 */ d2 in
    (* classification of the vectors *)
    let ws = ref [] in
    let kmax = Array.make 3 0 in
    for y = 0 to p - 1 do for z = 0 to p - 1 do for x = 0 to p - 1 do
      if x <> 0 || y <> 0 || z <> 0 then
        let wn = [| beal_kv_num x; beal_kv_num y; beal_kv_num z |] in
        let q = beal_kv_m_q cx.cx_bn wn in
        let (i,k) =
          if beal_kv_val_p pn (beal_kv_n3 */ q) < beal_kv_val_p pn m1 then
            (0,beal_kv_val_p pn (beal_kv_n3 */ q) + 1)
          else
            let h = beal_kv_m_h cx.cx_bn wn in
            if beal_kv_val_p pn (d2 */ h) < beal_kv_val_p pn m2 then
              (1,beal_kv_val_p pn (d2 */ h) + 1)
            else
              let t = beal_kv_m_t9 cx.cx_bn wn in
              let e = beal_kv_val_p pn (beal_kv_n12 */ d6 */ t) in
              if e < beal_kv_val_p pn m3 then (2,e + 1)
              else beal_kv_fail "beal_kv_blocked: no refutation" in
        if k > Array.get kmax i then Array.set kmax i k;
        ws := ((x,y,z),(i,k)) :: !ws
    done done done;
    let top = Array.fold_left max 0 kmax in
    beal_kv_set_master cx (beal_kv_val (pw pn top));
    let mods = Array.init (top + 1) (fun k -> beal_kv_val (pw pn k)) in
    let table = Hashtbl.create 400 in
    List.iter (fun ((x,y,z),(i,k)) ->
      let w = [beal_kv_ival x; beal_kv_ival y; beal_kv_ival z] in
      Hashtbl.add table (x,y,z)
        (beal_kv_ptest_fail cx s w i (Array.get mods k))) (rev !ws);
    let rtm = list_mk_comb(ptest_tm,
       [cx.cx_btm; cx.cx_g.kv_t; cx.cx_n.kv_t; cx.cx_d.kv_t; s.kv_t]) in
    let the = SPEC rtm (assoc p expand) in
    let rec conj tm =
      match tm with
        Comb(Comb(Const("/\\",_),l),r) -> CONJ (conj l) (conj r)
      | Comb(Const("~",_),Comb(_,v)) ->
          (match map (fun t -> Num.int_of_num (beal_kv_dest_lit t))
                     (striplist dest_pair v) with
             [x;y;z] -> Hashtbl.find table (x,y,z)
           | _ -> beal_kv_fail "beal_kv_blocked")
      | _ -> beal_kv_fail "beal_kv_blocked" in
    EQ_MP (SYM the) (conj (rand(concl the)));;

(* ---- the pull-back of the chart tensor by a matrix ---- *)

(* |- scale g (pull A P) = scale (r pow 4) B, with g and the entries of B *)

let beal_kv_pull =
  let seq = SPEC_ALL BEAL_KLEIN_VERIFY_SCALE_EQ in
  let xs = beal_kv_numbered "x" 15 and bs = beal_kv_numbered "b" 15 in
  let scale_tm = `beal_klein_iform_scale` in
  fun (fa:beal_kv_val list) (pv:beal_kv_val list) (r:beal_kv_val)
      (g0:num option) ->
    let (thpull,_,_) = beal_kv_run_slp beal_kv_pull_slp (fa @ pv) [] in
    let xv = beal_kv_tuple_vals (rand(concl thpull)) in
    let r4 = power_num r.kv_n (beal_kv_num 4) in
    let g = match g0 with
        Some g -> g
      | None ->
          let gg = itlist (fun v a -> gcd_num v.kv_n a) xv beal_kv_n0 in
          quo_num r4 (gcd_num r4 gg) in
    let bv = map (fun v ->
        let y = g */ v.kv_n in
        if not (mod_num y r4 =/ beal_kv_n0) then
          beal_kv_fail "beal_kv_pull: not divisible"
        else beal_kv_val (quo_num y r4)) xv in
    let gv = beal_kv_val g in
    let th = INST ([gv.kv_t,beal_kv_iv "g"; r.kv_t,beal_kv_iv "r";
                    beal_kv_lit r4,beal_kv_iv "s4"] @
                   map2 (fun v x -> (v.kv_t,x)) xv xs @
                   map2 (fun v b -> (v.kv_t,b)) bv bs) seq in
    let th1 = MP th (beal_kv_prove (lhand(concl th))) in
    (TRANS (AP_TERM (mk_comb(scale_tm,gv.kv_t)) thpull) th1,gv,bv);;

(* |- dc * det P * d = r pow 3 * n *)

let beal_kv_volume =
  let det_tm = `beal_klein_imat_det` in
  fun (dc:beal_kv_val) (pv:beal_kv_val list) (d:beal_kv_val) (r:beal_kv_val)
      (n:beal_kv_val) ->
    let (thdet,_,_) = beal_kv_run_slp beal_kv_det_slp pv [] in
    let dt = rand(concl thdet) in
    let rhs = mk_binop beal_kv_mul_tm
               (mk_comb(mk_comb(beal_kv_pow_tm,r.kv_t),mk_small_numeral 3))
               n.kv_t in
    let thc = beal_kv_prove
      (mk_eq(mk_binop beal_kv_mul_tm dc.kv_t
               (mk_binop beal_kv_mul_tm dt d.kv_t),rhs)) in
    let thl = AP_TERM (mk_comb(beal_kv_mul_tm,dc.kv_t))
                (AP_THM (AP_TERM beal_kv_mul_tm thdet) d.kv_t) in
    TRANS thl thc;;

(* ---- obstructions ---- *)

let beal_kv_e_vecs =
  [[beal_kv_vone; beal_kv_vzero; beal_kv_vzero];
   [beal_kv_vzero; beal_kv_vone; beal_kv_vzero];
   [beal_kv_vzero; beal_kv_vzero; beal_kv_vone]];;

let beal_kv_obstruction =
  let lem = SPEC_ALL BEAL_KLEIN_VERIFY_OBSTRUCTION in
  fun (a:num array) (p:int) (d:num) (r:num) (pm:num array) ->
    let (thsel,fa,dc) = beal_kv_timed "  chart" beal_kv_chart a in
    let ftm = lhand(rand(concl thsel)) in
    let fn = Array.of_list (map (fun v -> v.kv_n) fa) in
    let (pm',r) = beal_kv_timed "  enlarging the lattice"
      (beal_kv_saturate fn dc.kv_n d p (beal_kv_reduce_basis pm)) r in
    let pv = map beal_kv_val (Array.to_list pm') in
    let rv = beal_kv_val r and dv = beal_kv_val d in
    let num = dc.kv_n */ beal_kv_m_det pm' */ d in
    let r3 = r */ r */ r in
    if not (mod_num num r3 =/ beal_kv_n0) then
      beal_kv_fail "beal_kv_obstruction: volume" else
    let nv = beal_kv_val (quo_num num r3) in
    let (thscale,gv,bv) = beal_kv_timed "  pull" (beal_kv_pull fa pv rv) None in
    let thvol = beal_kv_volume dc pv dv rv nv in
    let cx = beal_kv_mk_ctx bv gv nv dv in
    let passes = beal_kv_timed "  basis tests"
      (map (beal_kv_ptest_pass cx beal_kv_vone)) beal_kv_e_vecs in
    let thb = beal_kv_timed "  blocked" (beal_kv_blocked cx) p in
    let th = INST ([ftm,beal_kv_var_a; dc.kv_t,beal_kv_iv "dc";
                    beal_kv_mk_mat pv,beal_kv_var_p;
                    rv.kv_t,beal_kv_iv "r"; cx.cx_btm,beal_kv_var_b;
                    gv.kv_t,beal_kv_iv "g"; nv.kv_t,beal_kv_iv "n";
                    dv.kv_t,beal_kv_iv "d"; mk_small_numeral p,beal_kv_var_pn] @
                   map2 (fun x v -> (beal_kv_lit x,beal_kv_iv v))
                        (Array.to_list a) ["q";"h";"t";"j"]) lem in
    let cs = conjuncts(lhand(concl th)) in
    (* select; prime; p | n; ~(p | d); r <> 0; n <> 0; g <> 0; vol; scale;   *)
    (* three tests; blocked                                                  *)
    let side = map beal_kv_prove (fst(chop_list 6 (tl cs))) in
    MP th (end_itlist CONJ
             ([thsel] @ side @ [thvol; thscale] @ passes @ [thb]));;

(* ---- boxes ---- *)

let beal_kv_box_thms : thm option array = Array.make 21 None;;

let beal_kv_box_thm =
  let lem = SPEC_ALL BEAL_KLEIN_VERIFY_BOX in
  fun (i:int) ->
    match Array.get beal_kv_box_thms i with
      Some th -> th
    | None ->
        let (btm,fb,g,d) = Array.get beal_kv_boxes i in
        let (ftm,gd) = dest_pair btm in
        let bv = beal_kv_tuple_vals ftm in
        let gv = beal_kv_val g and dv = beal_kv_val d in
        let cx = beal_kv_mk_ctx bv gv beal_kv_vone dv in
        let passes = map (beal_kv_ptest_pass cx beal_kv_vone) beal_kv_e_vecs in
        let b2 = beal_kv_blocked cx 2 and b3 = beal_kv_blocked cx 3 in
        let th = INST [ftm,beal_kv_var_ab; gv.kv_t,beal_kv_iv "g";
                       dv.kv_t,beal_kv_iv "d"] lem in
        let cs = conjuncts(lhand(concl th)) in
        (* select; MEM; r <> 0; g <> 0; vol; scale; tests; blocked 2, 3 *)
        let thmem = prove(el 1 cs,REWRITE_TAC[beal_klein_boxes; MEM]) in
        let thg = beal_kv_prove (el 3 cs) in
        let res = MP th (end_itlist CONJ
          ([ASSUME (el 0 cs); thmem; ASSUME (el 2 cs); thg; ASSUME (el 4 cs);
            ASSUME (el 5 cs)] @ passes @ [b2; b3])) in
        Array.set beal_kv_box_thms i (Some res); res;;

let beal_kv_box (a:num array) (i:int) (r:num) (pm:num array) : thm =
  let (_,_,g,d) = Array.get beal_kv_boxes i in
  let boxth = beal_kv_timed "  box lemma" beal_kv_box_thm i in
  let (thsel,fa,dc) = beal_kv_timed "  chart" beal_kv_chart a in
  let ftm = lhand(rand(concl thsel)) in
  let pv = map beal_kv_val (Array.to_list pm) in
  let rv = beal_kv_val r and dv = beal_kv_val d in
  let (thscale,gv,bv) = beal_kv_timed "  pull" (beal_kv_pull fa pv rv) (Some g) in
  let thvol = beal_kv_volume dc pv dv rv beal_kv_vone in
  let thr = beal_kv_prove (mk_neg(mk_eq(rv.kv_t,beal_kv_zero_tm))) in
  let th = INST ([ftm,beal_kv_var_a; dc.kv_t,beal_kv_iv "dc";
                  beal_kv_mk_mat pv,beal_kv_var_p;
                  rv.kv_t,beal_kv_iv "r"] @
                 map2 (fun x v -> (beal_kv_lit x,beal_kv_iv v))
                      (Array.to_list a) ["q";"h";"t";"j"]) boxth in
  itlist PROVE_HYP [thsel; thr; thvol; thscale] th;;

(* ---- one candidate ---- *)

let beal_kv_certify (a:num array) (tok:string) : thm =
  match beal_kv_parse_token tok with
    Kv_good(p,z) -> beal_kv_good a p z
  | Kv_obs(p,n,d,r,pm) ->
      beal_kv_timed ("obstruction at " ^ string_of_int p)
        (beal_kv_obstruction a p d r) pm
  | Kv_box(i,r,pm) -> beal_kv_timed "box" (beal_kv_box a i r) pm;;

(* ---- all candidates ---- *)

let BEAL_KLEIN_VERIFY_ALL_CONS = prove
 (`(!P:A->bool. ALL P []) /\
   (!P (h:A) t. P h /\ ALL P t ==> ALL P (CONS h t))`,
  REWRITE_TAC[ALL]);;

(* the resident memory of the process (current and peak), for the report *)

let beal_kv_memory () : string =
  try
    let ic = open_in_gen [Open_rdonly; Open_text] 0 "/proc/self/status" in
    let res = ref "" in
    (try
       while true do
         let l = input_line ic in
         if String.length l > 6 &&
            (String.sub l 0 6 = "VmHWM:" || String.sub l 0 6 = "VmRSS:")
         then res := !res ^ " " ^ String.concat " "
                (filter (fun w -> w <> "")
                        (String.split_on_char ' '
                           (String.concat " " (String.split_on_char '\t' l))))
       done
     with End_of_file -> ());
    close_in ic; !res
  with Sys_error _ -> "";;

(* |- !a. MEM a beal_klein_candidates ==> beal_klein_elimination_certified a *)

let beal_kv_verify (tokens:string list) : thm =
  let n = Array.length beal_kv_candidates in
  if length tokens <> n then beal_kv_fail "beal_kv_verify: tokens" else
  let t0 = Sys.time() in
  let mem0 = beal_kv_memory() in
  let toks = Array.of_list tokens in
  let ths = Array.init n (fun i ->
    let (tm,a) = Array.get beal_kv_candidates i in
    let th = beal_kv_certify a (Array.get toks i) in
    if hyp th = [] && rand(concl th) = tm then th
    else beal_kv_fail ("beal_kv_verify: candidate " ^ string_of_int i)) in
  let t1 = Sys.time() in
  let ctm = `beal_klein_elimination_certified` in
  let ths0 = CONJUNCTS BEAL_KLEIN_VERIFY_ALL_CONS in
  let base = ISPEC ctm (el 0 ths0)
  and step = SPEC_ALL (ISPEC ctm (el 1 ths0)) in
  let vh = `h:int#int#int#int` and vt = `t:(int#int#int#int)list` in
  let all = Array.fold_right (fun th acc ->
      MP (INST [rand(concl th),vh; rand(concl acc),vt] step) (CONJ th acc))
    ths base in
  let ltm = rand(concl all) in
  let th1 = EQ_MP (SYM (ISPECL [ctm;ltm] ALL_MEM)) all in
  let res = SUBS [SYM beal_klein_candidates] th1 in
  Printf.printf
    "beal_klein_verify: %d candidates certified in %.1f s (assembly %.1f s)\n%!"
    n (t1 -. t0) (Sys.time() -. t1);
  beal_kv_report_timers();
  Printf.printf "  multiplications %d, additions %d (not counting table look-ups)\n%!"
    !beal_kv_count_mul !beal_kv_count_add;
  Printf.printf "  memory before:%s; after:%s\n%!" mem0 (beal_kv_memory());
  res;;
