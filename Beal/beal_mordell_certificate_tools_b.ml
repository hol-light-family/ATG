(* ========================================================================= *)
(* COMPUTATION support (OCaml functions; proves no theorem).                 *)
(*                                                                           *)
(* Beal's conjecture, signature (3,4,k), k >= 11: the prover of the          *)
(* exclusion by inference, part b: one form with numerals, its witness       *)
(* vectors and its chains.                                                   *)
(*                                                                           *)
(* - beal_mc_form_make: Hessian coefficients and discriminant of a form;     *)
(* - beal_mc_wit_get: F(p), H(p) for a witness p (cached per form);          *)
(* - beal_mc_pair_make: the power T = |disc|^m;                              *)
(* - beal_mc_chain: one chain of the certificate (radial witness, bands),    *)
(*   ending in a contradiction with H(t) <= 2^64. The inequalities are       *)
(*   proved from bounds by powers of two when these suffice (about 88        *)
(*   percent of the tests), otherwise from mantissas of 10, 20, 40, ...      *)
(*   bits.                                                                   *)
(* OCaml values are beal_mc_... . Priority: num.                             *)
(* ========================================================================= *)

needs "Beal/beal_mordell_certificate_tools_a.ml";;

prioritize_real();;
prioritize_num();;

(* ------------------------------------------------------------------------- *)
(* Part 3: one form with numerals: context, witnesses, chains.               *)
(* ------------------------------------------------------------------------- *)

type beal_mc_wit = {
  w_x : num; w_y : num; w_lx : term; w_ly : term; w_p : term;
  w_f : num; w_h : num; w_lf : term; w_lh : term;
  w_fv : thm; w_hv : thm;
  w_cop : thm Lazy.t;
  w_copd : thm Lazy.t;
  w_al : int; w_alth : thm Lazy.t;
  w_be : int; w_beth : thm Lazy.t;
  w_et : int; w_etth : thm Lazy.t };;

type beal_mc_triple = {
  t_a : int; t_b : int; t_c : int; t_aa : int;
  t_la : term; t_lb : term; t_lc : term; t_lA : term;
  t_fA : thm;
  t_b3 : thm Lazy.t; t_c3 : thm Lazy.t;
  t_k3 : thm Lazy.t; t_k4 : thm Lazy.t };;

type beal_mc_form = {
  f_a : int; f_b : int; f_c : int; f_d : int; f_bb : int; f_aa : int;
  f_cc : int; f_z : int; f_dd : int;
  f_tr : beal_mc_triple;
  f_tm : term; f_lits : term list;
  f_ld : term; f_lB : term; f_lB2 : term; f_lC : term; f_lz : term;
  f_dn : term;
  f_fC : thm; f_fB2 : thm; f_fAB : thm Lazy.t; f_fCB : thm Lazy.t;
  f_hA : thm; f_hC : thm; f_disc : thm; f_absd : thm;
  f_cop3 : thm Lazy.t;
  f_discneg : thm Lazy.t;
  f_dbits : (int * thm) Lazy.t;
  f_e0 : (int * thm) Lazy.t;
  f_e1 : (int * thm) Lazy.t;
  f_e2 : (int * thm) Lazy.t;
  f_wits : (int * int,beal_mc_wit) Hashtbl.t };;

type beal_mc_pair = {
  p_m : int; p_mt : term; p_t : num; p_nt : term; p_lt : term;
  p_tpow : thm;
  p_ipow : thm Lazy.t;
  p_ta : int; p_tath : thm Lazy.t };;

let beal_mc_imul_tm = `( * ):int->int->int` and beal_mc_iadd_tm = `(+):int->int->int`
and beal_mc_isub_tm = `(-):int->int->int` and beal_mc_iabs_tm = `(abs):int->int`
and beal_mc_ipow_tm = `(pow):int->num->int`;;
let beal_mc_mul s t = mk_comb(mk_comb(beal_mc_imul_tm,s),t)
and beal_mc_add s t = mk_comb(mk_comb(beal_mc_iadd_tm,s),t)
and beal_mc_sub s t = mk_comb(mk_comb(beal_mc_isub_tm,s),t);;
let beal_mc_l0 = beal_mc_ilit 0 and beal_mc_l1 = beal_mc_ilit 1 and beal_mc_l2 = beal_mc_ilit 2
and beal_mc_l3 = beal_mc_ilit 3 and beal_mc_l9 = beal_mc_ilit 9;;
let beal_mc_pow2i k = mk_comb(mk_comb(beal_mc_ipow_tm,beal_mc_l2),beal_mc_sn k);;

let beal_mc_tv = `t:int#int` and beal_mc_mv = `m:num`;;
let beal_mc_case_tm = `beal_mordell_case` and beal_mc_line_tm = `beal_mordell_line`;;
let beal_mc_case f m = list_mk_comb(beal_mc_case_tm,[f; m; beal_mc_tv]);;

let beal_mc_tuple la lb lc ld lB =
  mk_pair(la,mk_pair(lb,mk_pair(lc,mk_pair(ld,lB))));;

(* ------------------------------------------------------------------------- *)
(* Statistics.                                                               *)
(* ------------------------------------------------------------------------- *)

let beal_mc_stat : (string,int) Hashtbl.t = Hashtbl.create 50;;
let beal_mc_prof : (string,float) Hashtbl.t = Hashtbl.create 50;;
let beal_mc_time name f =
  let t0 = Sys.time() in
  let r = f() in
  let dt = Sys.time() -. t0 in
  Hashtbl.replace beal_mc_prof name
    (dt +. (try Hashtbl.find beal_mc_prof name with Not_found -> 0.0));
  r;;
let beal_mc_count s =
  Hashtbl.replace beal_mc_stat s
    (1 + (try Hashtbl.find beal_mc_stat s with Not_found -> 0));;

let beal_mc_form_make_FORM_INST = beal_mc_inst BEAL_MORDELL_CERTIFICATE_FORM
                  ["a"; "b"; "c"; "d"; "B"; "A"; "C"; "z"];;

let beal_mc_form_make_COPD3_INST = beal_mc_inst BEAL_MORDELL_CERTIFICATE_COPD3 ["D"; "dq";
                                                                                "dr"];;

let beal_mc_form_make_DISCNEG_INST = beal_mc_inst BEAL_MORDELL_CERTIFICATE_DISC_NEG ["f";
                                                                                     "D"];;

let beal_mc_form_make_MONO3 = beal_mc_inst (CONJUNCT1 BEAL_MORDELL_CERTIFICATE_MONO)
              ["c"; "D"; "e"];;

let beal_mc_form_make_MONO2 = beal_mc_inst (CONJUNCT2 BEAL_MORDELL_CERTIFICATE_MONO)
              ["c"; "D"; "e"];;

let beal_mc_form_make_DISJ1 = prove(`1 = 1 \/ 1 = 2`,REWRITE_TAC[]);;

let beal_mc_form_make_DISJ2 = prove(`2 = 1 \/ 2 = 2`,REWRITE_TAC[]);;

(* the context of a form (a,b,c,d) of a triple, with b c - a d even *)

let beal_mc_form_make =
  fun (tr:beal_mc_triple) (d:int) ->
    let a = tr.t_a and b = tr.t_b and c = tr.t_c and aa = tr.t_aa in
    let b2 = b * c - a * d in
    if b2 land 1 <> 0 then beal_mc_fail "beal_mc_form_make: odd" else
    let bb = b2 / 2 and cc = c * c - b * d in
    let z = bb * bb - aa * cc in
    let dd = abs z in
    let la = tr.t_la and lb = tr.t_lb and lc = tr.t_lc and lA = tr.t_lA in
    let ld = beal_mc_ilit d and lB = beal_mc_ilit bb in
    let fB2 = beal_mc_imul beal_mc_l2 lB in
    let lB2 = rand(concl fB2) in
    let fC = beal_mc_eval (beal_mc_sub (beal_mc_mul lc lc) (beal_mc_mul lb ld)) in
    let lC = rand(concl fC) in
    let fz = beal_mc_eval (beal_mc_sub (beal_mc_mul lB lB) (beal_mc_mul lA lC)) in
    let lz = rand(concl fz) in
    let ftm = beal_mc_tuple la lb lc ld lB in
    let th = MP (beal_mc_form_make_FORM_INST [la; lb; lc; ld; lB; lA; lC; lz])
                (CONJ tr.t_fA (CONJ fC fz)) in
    let hA = CONJUNCT1 th and th' = CONJUNCT2 th in
    let hC = CONJUNCT1 th' and disc = CONJUNCT2 th' in
    let absd = TRANS (AP_TERM beal_mc_iabs_tm disc) (beal_mc_iabs lz) in
    let dn = beal_mc_sn dd in
    let dnum = num dd in
    { f_a = a; f_b = b; f_c = c; f_d = d; f_bb = bb; f_aa = aa; f_cc = cc;
      f_z = z; f_dd = dd; f_tr = tr;
      f_tm = ftm; f_lits = [la; lb; lc; ld; lB];
      f_ld = ld; f_lB = lB; f_lB2 = lB2; f_lC = lC; f_lz = lz; f_dn = dn;
      f_fC = fC; f_fB2 = fB2;
      f_fAB = lazy (beal_mc_isub lA lB); f_fCB = lazy (beal_mc_isub lC lB);
      f_hA = hA; f_hC = hC; f_disc = disc; f_absd = absd;
      f_cop3 = lazy
       (let dq = dd / 3 and dr = dd mod 3 in
        let ith = beal_mc_form_make_COPD3_INST [dn; beal_mc_sn dq; beal_mc_sn dr] in
        beal_mc_mp ith [if dr = 1 then beal_mc_form_make_DISJ1 else beal_mc_form_make_DISJ2]);
      f_discneg = lazy
       (let ith = beal_mc_form_make_DISCNEG_INST [ftm; dn] in beal_mc_mp ith [disc]);
      f_dbits = lazy
       (let k = beal_mc_bits dnum in (k,beal_mc_lt_pow2 dn k));
      f_e0 = lazy
       (let k = beal_mc_fl2 dnum in (k,beal_mc_pow2_le k dn));
      f_e1 = lazy
       (let k = beal_mc_fl2 (power_num dnum (num 3)) in
        let (cv,ct,cth) = beal_mc_root_table 3 k in
        let ith = beal_mc_form_make_MONO3 [ct; dn; beal_mc_sn k] in
        (k,MP ith (CONJ (beal_mc_nle ct dn) cth)));
      f_e2 = lazy
       (let k = beal_mc_fl2 (power_num dnum (num 2)) in
        let (cv,ct,cth) = beal_mc_root_table 2 k in
        let ith = beal_mc_form_make_MONO2 [ct; dn; beal_mc_sn k] in
        (k,MP ith (CONJ (beal_mc_nle ct dn) cth)));
      f_wits = Hashtbl.create 7 };;

(* a witness vector of a form: values of F and H with their proofs *)

let beal_mc_wit_get =
  let fval_inst = beal_mc_inst BEAL_MORDELL_CERTIFICATE_FVAL2
                    ["a"; "b"; "c"; "d"; "B"; "x"; "y"; "b3"; "c3"; "x2"; "y2"]
  and hval_inst = beal_mc_inst BEAL_MORDELL_CERTIFICATE_HVAL2
                    ["a"; "b"; "c"; "d"; "B"; "x"; "y"; "A"; "C"; "AB"; "CB";
                     "x2"; "y2"; "s2"] in
  fun (fc:beal_mc_form) ((x,y):int * int) ->
    try Hashtbl.find fc.f_wits (x,y) with Not_found ->
      let tr = fc.f_tr in
      let xn = num x and yn = num y in
      let lx = beal_mc_lit xn and ly = beal_mc_lit yn in
      let thy2 = beal_mc_imul ly ly in
      let ly2 = rand(concl thy2) in
      let b3 = Lazy.force tr.t_b3 and c3 = Lazy.force tr.t_c3 in
      let thx2 = beal_mc_imul lx lx in
      let th1 = MP (fval_inst (fc.f_lits @
                      [lx; ly; rand(concl b3); rand(concl c3);
                       rand(concl thx2); ly2]))
                   (CONJ b3 (CONJ c3 (CONJ thx2 thy2))) in
      let fv = beal_mc_time "fval" (fun () ->
                 TRANS th1 (beal_mc_eval (rand(concl th1)))) in
      let fAB = Lazy.force fc.f_fAB and fCB = Lazy.force fc.f_fCB in
      let thxy = beal_mc_iadd lx ly in
      let lxy = rand(concl thxy) in
      let ths0 = beal_mc_imul lxy lxy in
      let ths2 = TRANS (MK_COMB(AP_TERM beal_mc_imul_tm thxy,thxy)) ths0 in
      let th2 = MP (hval_inst (fc.f_lits @
                      [lx; ly; tr.t_lA; fc.f_lC; rand(concl fAB);
                       rand(concl fCB); rand(concl thx2); ly2;
                       rand(concl ths0)]))
                   (CONJ tr.t_fA (CONJ fc.f_fC (CONJ fAB (CONJ fCB
                      (CONJ thx2 (CONJ thy2 ths2)))))) in
      let hv = beal_mc_time "hval" (fun () ->
                 TRANS th2 (beal_mc_eval (rand(concl th2)))) in
      let lf = rand(concl fv) and lh = rand(concl hv) in
      let an = num fc.f_a and bn = num fc.f_b and cn = num fc.f_c
      and dn = num fc.f_d in
      let x2 = xn */ xn and y2 = yn */ yn and xy = xn */ yn in
      let fval = an */ x2 */ xn +/ num 3 */ bn */ x2 */ yn +/
                 num 3 */ cn */ xn */ y2 +/ dn */ y2 */ yn
      and hval = num fc.f_aa */ x2 +/ num 2 */ num fc.f_bb */ xy +/
                 num fc.f_cc */ y2 in
      let al = if hval >/ num_0 then beal_mc_bits hval else 0
      and be = beal_mc_bits fval
      and et = if hval =/ num_0 then -1 else beal_mc_bits hval - 1 in
      let w =
       { w_x = xn; w_y = yn; w_lx = lx; w_ly = ly; w_p = mk_pair(lx,ly);
         w_f = fval; w_h = hval; w_lf = lf; w_lh = lh;
         w_fv = fv; w_hv = hv;
         w_cop = lazy (beal_mc_time "bezout_xy" (fun () -> beal_mc_bezout xn yn));
         w_copd = lazy (beal_mc_time "bezout_dh" (fun () ->
                          beal_mc_bezout (num fc.f_dd) hval));
         w_al = al; w_alth = lazy (beal_mc_ilt_pow2 lh al);
         w_be = be; w_beth = lazy (beal_mc_abs_lt_pow2 lf be);
         w_et = et; w_etth = lazy (beal_mc_pow2_le_abs et lh) } in
      Hashtbl.add fc.f_wits (x,y) w; w;;

(* the pair (form, exponent) *)

let beal_mc_pair_make =
  let tpow_inst = beal_mc_inst BEAL_MORDELL_CERTIFICATE_TPOW
                    ["f"; "D"; "m"; "tn"]
  and ipow_inst = beal_mc_inst BEAL_MORDELL_CERTIFICATE_IPOW ["D"; "m"; "tn"] in
  fun (fc:beal_mc_form) (m:int) ->
    let (tv,nt,pth) = beal_mc_time "pow" (fun () -> beal_mc_pow fc.f_dd m) in
    let mt = beal_mc_sn m in
    let ta = beal_mc_bits tv in
    { p_m = m; p_mt = mt; p_t = tv; p_nt = nt;
      p_lt = mk_comb(beal_mc_cast,nt);
      p_tpow = MP (tpow_inst [fc.f_tm; fc.f_dn; mt; nt]) (CONJ fc.f_absd pth);
      p_ipow = lazy (MP (ipow_inst [fc.f_dn; mt; nt]) pth);
      p_ta = ta; p_tath = lazy (beal_mc_lt_pow2 nt ta) };;

(* ------------------------------------------------------------------------- *)
(* A chain: from the certificate to a contradiction.                         *)
(* ------------------------------------------------------------------------- *)

let beal_mc_precisions = [10; 20; 40; 80; 160];;

let beal_mc_noncubes =
  [7,beal_mc_inst BEAL_MORDELL_CERTIFICATE_NONCUBE_7 ["q"; "q'"; "r"],
     [2; 3; 4; 5];
   9,beal_mc_inst BEAL_MORDELL_CERTIFICATE_NONCUBE_9 ["q"; "q'"; "r"],
     [2; 3; 4; 5; 6; 7];
   13,beal_mc_inst BEAL_MORDELL_CERTIFICATE_NONCUBE_13 ["q"; "q'"; "r"],
     [2; 3; 4; 6; 7; 9; 10; 11];
   19,beal_mc_inst BEAL_MORDELL_CERTIFICATE_NONCUBE_19 ["q"; "q'"; "r"],
     [2; 3; 4; 5; 6; 9; 10; 13; 14; 15; 16; 17]];;

let beal_mc_chain =
  let wit_n3 = beal_mc_inst BEAL_MORDELL_CERTIFICATE_WIT_N3
     ["f"; "m"; "t"; "x"; "y"; "D"; "n"; "fv"; "hv"; "tt"]
  and wit_t3a = beal_mc_inst BEAL_MORDELL_CERTIFICATE_WIT_T3A
     ["f"; "m"; "t"; "x"; "y"; "n"; "g"; "M"; "i"; "fv"; "hv"; "tt"]
  and wit_t3b = beal_mc_inst BEAL_MORDELL_CERTIFICATE_WIT_T3B
     ["f"; "m"; "t"; "x"; "y"; "n"; "g"; "M"; "i"; "fv"; "hv"; "tt"]
  and wit_t1a = beal_mc_inst BEAL_MORDELL_CERTIFICATE_WIT_T1A
     ["f"; "m"; "t"; "x"; "y"; "r"; "n"; "M"; "fv"; "hv"; "tt"]
  and wit_t1b = beal_mc_inst BEAL_MORDELL_CERTIFICATE_WIT_T1B
     ["f"; "m"; "t"; "x"; "y"; "r"; "n"; "fv"; "hv"; "tt"]
  and det3 = beal_mc_inst BEAL_MORDELL_CERTIFICATE_DET3
     ["x"; "y"; "r1"; "r2"; "q"]
  and cop_via = beal_mc_inst BEAL_MORDELL_CERTIFICATE_COP_VIA
     ["D"; "hv"; "n"; "tt"; "m"]
  and nonzero = beal_mc_inst BEAL_MORDELL_CERTIFICATE_NONZERO
     ["f"; "m"; "t"; "x"; "y"; "fv"; "tt"]
  and nonzero_cube = beal_mc_inst BEAL_MORDELL_CERTIFICATE_NONZERO_CUBE
     ["f"; "m"; "t"; "x"; "y"; "fv"; "tt"; "q"]
  and radfact_a = beal_mc_inst BEAL_MORDELL_CERTIFICATE_RADFACT_POS_A
     ["f"; "m"; "x"; "y"; "fv"; "hv"; "D"; "tn"; "mn"; "l"; "w"; "al"; "be";
      "ga"; "ta"; "dd"; "e1"; "e2"]
  and mrad = beal_mc_inst BEAL_MORDELL_CERTIFICATE_MRAD
     ["f"; "m"; "x"; "y"; "D"; "tn"; "mn"; "l"; "sm"; "s"; "tm"; "w"; "l'";
      "g"; "g'"; "e"; "mm"; "sh"]
  and radneg_a = beal_mc_inst BEAL_MORDELL_CERTIFICATE_RADNEG_A
     ["f"; "x"; "y"; "hv"; "D"; "mn"; "l"; "al"; "ga"; "e0"]
  and mradneg = beal_mc_inst BEAL_MORDELL_CERTIFICATE_MRADNEG
     ["f"; "x"; "y"; "hv"; "D"; "mn"; "l"; "hm"; "g1"; "hN"; "mm"; "e"; "sh"]
  and score_pos_a = beal_mc_inst BEAL_MORDELL_CERTIFICATE_SCORE_POS_A
     ["f"; "x"; "y"; "fv"; "hv"; "D"; "al"; "be"; "dd"; "sg"]
  and score_neg_a = beal_mc_inst BEAL_MORDELL_CERTIFICATE_SCORE_NEG_A
     ["f"; "x"; "y"; "hv"; "D"; "al"; "sg"]
  and score_pos_mp = beal_mc_inst BEAL_MORDELL_CERTIFICATE_SCORE_POS_MP
     ["f"; "x"; "y"; "fv"; "hv"; "D"; "hm"; "fm"; "g"; "sm"; "hN"; "fN"]
  and score_pos_mn = beal_mc_inst BEAL_MORDELL_CERTIFICATE_SCORE_POS_MN
     ["f"; "x"; "y"; "fv"; "hv"; "D"; "hn"; "fm"; "g"; "sm"; "hN"; "fN"]
  and score_neg_mp = beal_mc_inst BEAL_MORDELL_CERTIFICATE_SCORE_NEG_MP
     ["f"; "x"; "y"; "hv"; "D"; "hm"; "g"; "sm"; "hN"]
  and score_neg_mn = beal_mc_inst BEAL_MORDELL_CERTIFICATE_SCORE_NEG_MN
     ["f"; "x"; "y"; "hv"; "D"; "g"]
  and angfact_a = beal_mc_inst BEAL_MORDELL_CERTIFICATE_ANGFACT_A
     ["f"; "m"; "x"; "y"; "fv"; "hv"; "tn"; "mn"; "l"; "u"; "sg"; "be"; "et";
      "ta"; "ga"]
  and mang = beal_mc_inst BEAL_MORDELL_CERTIFICATE_MANG
     ["f"; "m"; "x"; "y"; "fv"; "hv"; "tn"; "mn"; "l"; "u"; "sm"; "g"; "fm";
      "fN"; "hl"; "gh"; "hN"; "tm"; "gt"; "mm"; "e"]
  and cert_radial = beal_mc_inst BEAL_MORDELL_CERT_RADIAL
     ["f"; "m"; "t"; "p"; "L"; "M"]
  and cert_radial_neg = beal_mc_inst BEAL_MORDELL_CERT_RADIAL_NEG
     ["f"; "m"; "t"; "p"; "L"; "M"]
  and band_pos = beal_mc_inst BEAL_MORDELL_CERTIFICATE_BAND_POS
     ["f"; "m"; "t"; "x"; "y"; "D"; "M"; "l"; "u"]
  and band_neg = beal_mc_inst BEAL_MORDELL_CERTIFICATE_BAND_NEG
     ["f"; "m"; "t"; "p"; "q"; "r"; "M1"; "M2"; "M3"; "l"; "u"]
  and hdot_inst = beal_mc_inst BEAL_MORDELL_CERTIFICATE_HDOT
     ["a"; "b"; "c"; "d"; "B"; "p1"; "p2"; "q1"; "q2"; "A"; "C"]
  and spread_subst = beal_mc_inst BEAL_MORDELL_CERTIFICATE_SPREAD_SUBST
     ["a"; "b"; "c"; "h1"; "h2"; "h3"]
  and spreads = map (fun th -> beal_mc_inst th ["h1"; "h2"; "h3"])
                    (CONJUNCTS BEAL_MORDELL_CERTIFICATE_SPREAD)
  and end_inst = beal_mc_inst BEAL_MORDELL_CERTIFICATE_END ["f"; "m"; "t"] in
  let nlit n = mk_comb(beal_mc_cast,mk_numeral n) in
  let mkn = mk_numeral in
  fun (fc:beal_mc_form) (pc:beal_mc_pair) (line:(int * int) option)
      ((n0,p0,bands):int * (int * int) * (int * (int * int) list) list) ->
    let f = fc.f_tm and mt = pc.p_mt and tv = beal_mc_tv in
    let m = pc.p_m and tt = pc.p_t in
    let dd = fc.f_dd and dn = fc.f_dn in
    let dnum = num dd in
    let three = (dd mod 3 = 0) in
    let pos = fc.f_z > 0 in
    let hc = ASSUME (beal_mc_case f mt) in
    let lineinfo =
      match line with
        None -> None
      | Some(r1,r2) ->
          let lr1 = beal_mc_ilit r1 and lr2 = beal_mc_ilit r2 in
          let r = mk_pair(lr1,lr2) in
          Some(r1,r2,lr1,lr2,r,
               ASSUME(mk_comb(mk_comb(beal_mc_line_tm,tv),r))) in
    (* a witness: M | det(p,t), det(p,t) <> 0, M *)
    let witness (w:beal_mc_wit) =
      let fa = abs_num w.w_f and ha = abs_num w.w_h in
      let g0 = if fa =/ num_0 then tt else gcd_num tt fa in
      let n1 = if ha =/ num_0 then num 1 else beal_mc_coprime_part g0 ha in
      let ln = beal_mc_lit n1 in
      let th_nt = beal_mc_time "div_t" (fun () -> beal_mc_divides n1 tt) in
      let (th_nf,prod) = beal_mc_time "div_f" (fun () -> beal_mc_divides2 n1 w.w_f) in
      let th_cop =
        if n1 =/ num 1 || not (gcd_num dnum ha =/ num 1) then
          beal_mc_bezout n1 w.w_h
        else
          MP (cop_via [dn; w.w_lh; ln; pc.p_lt; mt])
             (CONJ (Lazy.force w.w_copd)
                   (CONJ (Lazy.force pc.p_ipow) th_nt)) in
      let common = [w.w_fv; w.w_hv; pc.p_tpow; th_nt; th_nf; th_cop] in
      let thdiv,mnum =
        if not three then
          beal_mc_mp (wit_n3 [f; mt; tv; w.w_lx; w.w_ly; dn; ln; w.w_lf; w.w_lh;
                          pc.p_lt])
                 [hc; w.w_fv; w.w_hv; fc.f_absd; pc.p_tpow;
                  Lazy.force fc.f_cop3; th_nt; th_nf; th_cop],n1
        else
          let k1 =
            match lineinfo with
              Some(r1,r2,_,_,_,_) ->
                mod_num (w.w_x */ num r2 -/ w.w_y */ num r1) (num 3) =/ num_0
            | None -> false in
          if k1 then
            (match lineinfo with
               Some(r1,r2,lr1,lr2,r,hl) ->
                 let q = quo_num (w.w_x */ num r2 -/ w.w_y */ num r1)
                                 (num 3) in
                 let ith = det3 [w.w_lx; w.w_ly; lr1; lr2; beal_mc_lit q] in
                 let th3 = beal_mc_mp ith [] in
                 if mod_num n1 (num 3) =/ num_0 then
                   let mm = quo_num n1 (num 3) in
                   beal_mc_mp (wit_t1a [f; mt; tv; w.w_lx; w.w_ly; r; ln;
                                    beal_mc_lit mm; w.w_lf; w.w_lh; pc.p_lt])
                          (hc :: hl :: th3 :: common),mm
                 else
                   beal_mc_mp (wit_t1b [f; mt; tv; w.w_lx; w.w_ly; r; ln;
                                    w.w_lf; w.w_lh; pc.p_lt])
                          (hc :: hl :: th3 :: (common @ [beal_mc_cop3 n1])),n1
             | None -> beal_mc_fail "witness: no line")
          else
            let i0 = beal_mc_val3 n1 in
            if i0 >= m + 1 then
              let i = m + 1 in
              let pth = beal_mc_pow3 i in
              let g = power_num (num 3) (num i) in
              let mm = quo_num n1 g in
              beal_mc_mp (wit_t3a [f; mt; tv; w.w_lx; w.w_ly; ln;
                               rand(concl pth); beal_mc_lit mm; beal_mc_sn i;
                               w.w_lf; w.w_lh; pc.p_lt])
                     (hc :: (common @ [pth])),mm
            else
              let i = i0 in
              let pth = beal_mc_pow3 i in
              let g = power_num (num 3) (num i) in
              let mm = quo_num n1 g in
              beal_mc_mp (wit_t3b [f; mt; tv; w.w_lx; w.w_ly; ln;
                               rand(concl pth); beal_mc_lit mm; beal_mc_sn i;
                               w.w_lf; w.w_lh; pc.p_lt])
                     (hc :: (common @ [pth; beal_mc_cop3 mm])),mm in
      let cube =
        if not (n1 =/ tt) then None else
        match prod with
          None -> None
        | Some(pth,qv,lq) ->
            let rec try_mod l =
              match l with
                [] -> None
              | (mo,inst,res)::rest ->
                  let mn = num mo in
                  let r0 = mod_num (abs_num qv) mn in
                  let r = if qv >=/ num_0 then r0 else mod_num (mn -/ r0) mn in
                  if mem (Num.int_of_num r) res then
                    Some(beal_mc_mp (inst [lq; beal_mc_lit (quo_num (qv -/ r) mn);
                                       beal_mc_lit r]) [])
                  else try_mod rest in
            (match try_mod beal_mc_noncubes with
               None -> None
             | Some nc ->
                 Some(beal_mc_mp (nonzero_cube [f; mt; tv; w.w_lx; w.w_ly; w.w_lf;
                                            pc.p_lt; lq])
                             [hc; w.w_fv; pc.p_tpow; pth; nc])) in
      let thnz =
        match cube with
          Some th -> beal_mc_count "nonzero_cube"; th
        | None ->
            beal_mc_count "nonzero_bezout";
            beal_mc_mp (nonzero [f; mt; tv; w.w_lx; w.w_ly; w.w_lf; pc.p_lt])
                   [hc; w.w_fv; pc.p_tpow; Lazy.force w.w_cop;
                    beal_mc_ne_abs w.w_lf pc.p_nt] in
      (thdiv,thnz,mnum) in
    (* an upper bound &(sm * 2^(6g)) of the score, mantissas of k bits *)
    let score_m (w:beal_mc_wit) k =
      let ha = abs_num w.w_h and fa = abs_num w.w_f in
      let big = 1000000 in
      let gh = if ha =/ num_0 then big else max 0 ((beal_mc_bits ha - k) / 2)
      and gf = if fa =/ num_0 then big else max 0 ((beal_mc_bits fa - k) / 3) in
      let g = let g0 = min gh gf in if g0 = big then 0 else g0 in
      let fm = beal_mc_cdiv_pow2 fa (3 * g) in
      let fN = fm */ beal_mc_pow2n (3 * g) in
      let d2 = num 2 */ dnum in
      let hdn = beal_mc_fdiv_pow2 ha (2 * g) in
      if w.w_h >/ num_0 || hdn =/ num_0 then
        let hm = if w.w_h >/ num_0 then beal_mc_cdiv_pow2 ha (2 * g) else num_0 in
        let hN = hm */ beal_mc_pow2n (2 * g) in
        let h3 = hm */ hm */ hm in
        let sm = if pos then h3 +/ d2 */ fm */ fm else h3 in
        let prove () =
          if pos then
            beal_mc_mp (score_pos_mp [f; w.w_lx; w.w_ly; w.w_lf; w.w_lh; dn;
                                  mkn hm; mkn fm; beal_mc_sn g; mkn sm; mkn hN;
                                  mkn fN])
                   [w.w_fv; w.w_hv; fc.f_disc; beal_mc_abs_le w.w_lf (mkn fN)]
          else if hm =/ num_0 then
            beal_mc_mp (score_neg_mn [f; w.w_lx; w.w_ly; w.w_lh; dn; beal_mc_sn g])
                   [w.w_hv; fc.f_disc]
          else
            beal_mc_mp (score_neg_mp [f; w.w_lx; w.w_ly; w.w_lh; dn; mkn hm;
                                  beal_mc_sn g; mkn sm; mkn hN])
                   [w.w_hv; fc.f_disc] in
        (sm,g,fm,fN,prove)
      else
        let hN = hdn */ beal_mc_pow2n (2 * g) in
        if pos then
          let sm = max_num (d2 */ fm */ fm -/ hdn */ hdn */ hdn) num_0 in
          let prove () =
            beal_mc_mp (score_pos_mn [f; w.w_lx; w.w_ly; w.w_lf; w.w_lh; dn;
                                  mkn hdn; mkn fm; beal_mc_sn g; mkn sm; mkn hN;
                                  mkn fN])
                   [w.w_fv; w.w_hv; fc.f_disc; beal_mc_abs_le w.w_lf (mkn fN)] in
          (sm,g,fm,fN,prove)
        else
          let prove () =
            beal_mc_mp (score_neg_mn [f; w.w_lx; w.w_ly; w.w_lh; dn; beal_mc_sn g])
                   [w.w_hv; fc.f_disc] in
          (num_0,g,fm,fN,prove) in
    (* radial step: |- &2 pow l < H(t) *)
    let radial (w:beal_mc_wit) (thdiv,thnz,mnum) l =
      let lmn = nlit mnum and nmn = mkn mnum in
      let ga = beal_mc_fl2 mnum in
      let lt = beal_mc_sn l and ll = beal_mc_pow2i l in
      if pos then
        let (ddb,ddth) = Lazy.force fc.f_dbits in
        let e1 = beal_mc_fl2 (dnum */ dnum */ dnum)
        and e2 = beal_mc_fl2 (dnum */ dnum) in
        let wv = max (3 * l + 1) (ddb + 2 * pc.p_ta + 2) in
        let fact =
          if 3 * w.w_al + wv + 1 <= e1 + 6 * ga &&
             2 * w.w_be + wv + 2 <= e2 + 6 * ga
          then
            (beal_mc_count "radial_pos_A";
             let (_,e1th) = Lazy.force fc.f_e1
             and (_,e2th) = Lazy.force fc.f_e2 in
             let ith = radfact_a
               [f; mt; w.w_lx; w.w_ly; w.w_lf; w.w_lh; dn; pc.p_nt; nmn; lt;
                beal_mc_sn wv; beal_mc_sn w.w_al; beal_mc_sn w.w_be; beal_mc_sn ga;
                beal_mc_sn pc.p_ta; beal_mc_sn ddb; beal_mc_sn e1; beal_mc_sn e2] in
             beal_mc_time "radA" (fun () -> beal_mc_mp ith
               [w.w_fv; w.w_hv; fc.f_disc; pc.p_tpow;
                Lazy.force w.w_alth; Lazy.force w.w_beth;
                beal_mc_pow2_le ga nmn; Lazy.force pc.p_tath; ddth; e1th; e2th]))
          else
            let rec go ks =
              match ks with
                [] -> beal_mc_fail "radial: no precision suffices"
              | k::rest ->
                  let (sm,g,_,_,prove) = score_m w k in
                  let s = beal_mc_icbrt_up sm in
                  let g' = max 0 (min ((pc.p_ta - k) / 3) (l / 2)) in
                  let l' = l - 2 * g' in
                  let tm = beal_mc_cdiv_pow2 tt (3 * g') in
                  let wm = beal_mc_pow2n (3 * l') +/ num 2 */ dnum */ tm */ tm in
                  let wr = beal_mc_icbrt_up wm in
                  let e = max 0 (min (beal_mc_bits mnum - k) (g + g')) in
                  let sh = g + g' - e in
                  let mm = beal_mc_fdiv_pow2 mnum e in
                  if s */ wr */ beal_mc_pow2n (2 * sh) </ dnum */ mm */ mm then
                    (beal_mc_count ("radial_pos_M" ^ string_of_int k);
                     beal_mc_time "radM" (fun () ->
                       let sth = prove() in
                       let ith = mrad
                         [f; mt; w.w_lx; w.w_ly; dn; pc.p_nt; nmn; lt;
                          mkn sm; mkn s; mkn tm; mkn wr; beal_mc_sn l';
                          beal_mc_sn g; beal_mc_sn g'; beal_mc_sn e; mkn mm; beal_mc_sn sh] in
                       beal_mc_mp ith [sth; fc.f_disc; pc.p_tpow]))
                  else go rest in
            go beal_mc_precisions in
        beal_mc_mp (cert_radial [f; mt; tv; w.w_p; ll; lmn])
               [hc; thdiv; thnz; fact]
      else
        let e0 = beal_mc_fl2 dnum in
        let fact =
          if w.w_al + l <= e0 + 2 * ga then
            (beal_mc_count "radial_neg_A";
             let (_,e0th) = Lazy.force fc.f_e0 in
             let ith = radneg_a
               [f; w.w_lx; w.w_ly; w.w_lh; dn; nmn; lt; beal_mc_sn w.w_al;
                beal_mc_sn ga; beal_mc_sn e0] in
             beal_mc_mp ith
               [w.w_hv; fc.f_disc; Lazy.force w.w_alth;
                beal_mc_pow2_le ga nmn; e0th])
          else
            let rec go ks =
              match ks with
                [] -> beal_mc_fail "radial: no precision suffices"
              | k::rest ->
                  let hm,g1 =
                    if w.w_h >/ num_0 then
                      (let g1 = max 0 (beal_mc_bits w.w_h - k) in
                       beal_mc_cdiv_pow2 w.w_h g1,g1)
                    else num_0,0 in
                  let hN = hm */ beal_mc_pow2n g1 in
                  let e = max 0 (min (beal_mc_bits mnum - k) ((g1 + l) / 2)) in
                  let sh = g1 + l - 2 * e in
                  let mm = beal_mc_fdiv_pow2 mnum e in
                  if hm */ beal_mc_pow2n sh </ dnum */ mm */ mm then
                    (beal_mc_count ("radial_neg_M" ^ string_of_int k);
                     let ith = mradneg
                       [f; w.w_lx; w.w_ly; w.w_lh; dn; nmn; lt; mkn hm;
                        beal_mc_sn g1; mkn hN; mkn mm; beal_mc_sn e; beal_mc_sn sh] in
                     beal_mc_mp ith [w.w_hv; fc.f_disc])
                  else go rest in
            go beal_mc_precisions in
        beal_mc_mp (cert_radial_neg [f; mt; tv; w.w_p; ll; lmn])
               [hc; Lazy.force fc.f_discneg; thdiv; thnz; fact] in
    (* the angular inequality of a witness for the band from l to u *)
    let angular (w:beal_mc_wit) mnum l u =
      let nmn = mkn mnum in
      let ga = beal_mc_fl2 mnum in
      let lt = beal_mc_sn l and ut = beal_mc_sn u in
      let (ddb,ddth) = Lazy.force fc.f_dbits in
      let sg = if pos then max (3 * w.w_al + 1) (ddb + 2 * w.w_be + 2)
               else 3 * w.w_al in
      if w.w_et >= 0 &&
         u + 2 * w.w_be + 2 <= 2 * ga + 2 * w.w_et &&
         2 * pc.p_ta + sg + 2 <= 2 * ga + 2 * l + 2 * w.w_et
      then
        (beal_mc_count "angular_A";
         let sth =
           if pos then
             beal_mc_mp (score_pos_a [f; w.w_lx; w.w_ly; w.w_lf; w.w_lh; dn;
                                  beal_mc_sn w.w_al; beal_mc_sn w.w_be; beal_mc_sn ddb;
                                  beal_mc_sn sg])
                    [w.w_fv; w.w_hv; fc.f_disc; Lazy.force w.w_alth;
                     Lazy.force w.w_beth; ddth]
           else
             beal_mc_mp (score_neg_a [f; w.w_lx; w.w_ly; w.w_lh; dn;
                                  beal_mc_sn w.w_al; beal_mc_sn sg])
                    [w.w_hv; fc.f_disc; Lazy.force w.w_alth] in
         let ith = angfact_a
           [f; mt; w.w_lx; w.w_ly; w.w_lf; w.w_lh; pc.p_nt; nmn; lt; ut;
            beal_mc_sn sg; beal_mc_sn w.w_be; beal_mc_sn w.w_et; beal_mc_sn pc.p_ta;
            beal_mc_sn ga] in
         beal_mc_mp ith
           [sth; w.w_fv; w.w_hv; pc.p_tpow; Lazy.force w.w_beth;
            Lazy.force w.w_etth; Lazy.force pc.p_tath; beal_mc_pow2_le ga nmn])
      else
        let rec go ks =
          match ks with
            [] -> beal_mc_fail "angular: no precision suffices"
          | k::rest ->
              let (sm,g,fm,fN,prove) = score_m w k in
              let ha = abs_num w.w_h in
              let gh = max 0 (beal_mc_bits ha - k) in
              let hl = beal_mc_fdiv_pow2 ha gh in
              let hN = hl */ beal_mc_pow2n gh in
              let gt = max 0 (pc.p_ta - k) in
              let tm = beal_mc_cdiv_pow2 tt gt in
              let e = max 0 (beal_mc_bits mnum - k) in
              let mm = beal_mc_fdiv_pow2 mnum e in
              let lhs = num 2 */
                (fm */ fm */ beal_mc_pow2n (2 * l + u + 6 * g) +/
                 tm */ tm */ sm */ beal_mc_pow2n (2 * gt + 6 * g))
              and rhs = (mm */ hl) */ (mm */ hl) */
                        beal_mc_pow2n (2 * (e + l + gh)) in
              if lhs </ rhs then
                (beal_mc_count ("angular_M" ^ string_of_int k);
                 let sth = prove() in
                 let ith = mang
                   [f; mt; w.w_lx; w.w_ly; w.w_lf; w.w_lh; pc.p_nt; nmn;
                    lt; ut; mkn sm; beal_mc_sn g; mkn fm; mkn fN; mkn hl;
                    beal_mc_sn gh; mkn hN; mkn tm; beal_mc_sn gt; mkn mm; beal_mc_sn e] in
                 beal_mc_mp ith
                   [sth; w.w_fv; w.w_hv; pc.p_tpow;
                    beal_mc_abs_le w.w_lf (mkn fN);
                    beal_mc_le_abs (mkn hN) w.w_lh])
              else go rest in
        go beal_mc_precisions in
    (* the Hessian product of two witnesses *)
    let hdot (p:beal_mc_wit) (q:beal_mc_wit) =
      let tr = fc.f_tr in
      let th1 = MP (hdot_inst (fc.f_lits @
                      [p.w_lx; p.w_ly; q.w_lx; q.w_ly; tr.t_lA; fc.f_lC]))
                   (CONJ tr.t_fA fc.f_fC) in
      TRANS th1 (beal_mc_eval (rand(concl th1))) in
    (* a band step: from |- &2 pow l < H(t) to |- &2 pow u < H(t) *)
    let band (l,low) (u,ws) =
      let lt = beal_mc_sn l and ut = beal_mc_sn u in
      if pos then
        (match ws with
           [p] ->
             let w = beal_mc_wit_get fc p in
             let (thdiv,thnz,mnum) = witness w in
             let ang = angular w mnum l u in
             (u,beal_mc_mp (band_pos [f; mt; tv; w.w_lx; w.w_ly; dn; nlit mnum;
                                  lt; ut])
                       [hc; fc.f_disc; low; thdiv; thnz; ang])
         | _ -> beal_mc_fail "band: one witness expected")
      else
        (match ws with
           [p; q; r] ->
             let w1 = beal_mc_wit_get fc p and w2 = beal_mc_wit_get fc q
             and w3 = beal_mc_wit_get fc r in
             let (d1,z1,m1) = witness w1 and (d2,z2,m2) = witness w2
             and (d3,z3,m3) = witness w3 in
             let a1 = angular w1 m1 l u and a2 = angular w2 m2 l u
             and a3 = angular w3 m3 l u in
             let h1 = hdot w1 w2 and h2 = hdot w2 w3 and h3 = hdot w3 w1 in
             let l1 = rand(concl h1) and l2 = rand(concl h2)
             and l3 = rand(concl h3) in
             let neg t = beal_mc_is_neg t || beal_mc_is_zero t
             and nonneg t = not (beal_mc_is_neg t) in
             let k =
               if neg l1 && nonneg l2 && nonneg l3 then 0
               else if nonneg l1 && neg l2 && nonneg l3 then 1
               else if nonneg l1 && nonneg l2 && neg l3 then 2
               else if neg l1 && neg l2 && neg l3 then 3
               else beal_mc_fail "band: the spread condition fails" in
             let sth = beal_mc_mp ((el k spreads) [l1; l2; l3]) [] in
             let pth = beal_mc_mp (spread_subst
                         [lhand(concl h1); lhand(concl h2); lhand(concl h3);
                          l1; l2; l3]) [h1; h2; h3; sth] in
             (u,beal_mc_mp (band_neg [f; mt; tv; w1.w_p; w2.w_p; w3.w_p;
                                  nlit m1; nlit m2; nlit m3; lt; ut])
                       [hc; low; d1; z1; a1; d2; z2; a2; d3; z3; a3; pth])
         | _ -> beal_mc_fail "band: three witnesses expected") in
    let w0 = beal_mc_time "wit_get" (fun () -> beal_mc_wit_get fc p0) in
    let wd0 = beal_mc_time "witness" (fun () -> witness w0) in
    let low0 = beal_mc_time "radial" (fun () -> radial w0 wd0 n0) in
    let (lend,lowend) = beal_mc_time "bands" (fun () ->
      itlist (fun bd acc -> band acc bd) (rev bands) (n0,low0)) in
    if lend <> 64 then beal_mc_fail "chain: the last bound is not 2^64" else
    beal_mc_mp (end_inst [f; mt; tv]) [hc; lowend];;
