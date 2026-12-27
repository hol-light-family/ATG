(* ========================================================================= *)
(* COMPUTATION support (OCaml functions; proves no theorem).                 *)
(*                                                                           *)
(* Beal's conjecture, signature (3,4,k), k >= 11: the prover of the          *)
(* exclusion by inference, part c: the certificate data and the              *)
(* enumeration.                                                              *)
(*                                                                           *)
(* CERTIFICATE DATA. The witness vectors are read from the text file         *)
(*   Beal/beal_mordell_certificate_data.txt                                  *)
(* of the tree (found on the load path; sha256 aa91fdde...; format in the    *)
(* header of Beal/beal_mordell_certificate.ml). The data are only read as    *)
(* integers; every use is checked by inference.                              *)
(*                                                                           *)
(* - beal_mc_pair_thm: |- !t. ~case f m t for a form and an exponent (sieve  *)
(*   modulo 9, lines, chains);                                               *)
(* - beal_mc_live: all exponents of a form; beal_mc_form_thm: a form;        *)
(* - beal_mc_triple_thm: all d for a triple (a,b,c) (intervals by            *)
(*   monotonicity, parity); beal_mc_slice_thm a:                             *)
(*       |- !b c d B m t. ~beal_mordell_case (&a,b,c,d,B) m t.               *)
(* OCaml values are beal_mc_... . Priority: num.                             *)
(* ========================================================================= *)

needs "Beal/beal_mordell_certificate_tools_b.ml";;

prioritize_real();;
prioritize_num();;

(* ------------------------------------------------------------------------- *)
(* Part 4: the certificate data, pairs, forms, triples, slices.              *)
(* ------------------------------------------------------------------------- *)

let beal_mc_cert_file =
  ref (try file_on_path (!load_path) "Beal/beal_mordell_certificate_data.txt"
       with Failure _ -> "Beal/beal_mordell_certificate_data.txt");;

let beal_mc_read_cert file =
  let tbl = Hashtbl.create 100000 in
  let ic = open_in_gen [Open_rdonly; Open_text] 0 file in
  let parse l =
    let v = Array.of_list (map int_of_string
              (filter (fun s -> s <> "") (String.split_on_char ' ' l))) in
    let nb = v.(10) in
    let rec bands k pos =
      if k = 0 then [] else
      let u = v.(pos) and w = v.(pos + 1) in
      let ws = map (fun j -> (v.(pos + 2 + 2 * j),v.(pos + 3 + 2 * j)))
                   (0--(w - 1)) in
      (u,ws)::bands (k - 1) (pos + 2 + 2 * w) in
    let key = (v.(0),v.(1),v.(2),v.(3)) in
    let ch = (v.(4),(v.(5),v.(6)),(v.(7),(v.(8),v.(9)),bands nb 11)) in
    let old = try Hashtbl.find tbl key with Not_found -> [] in
    Hashtbl.replace tbl key (ch::old) in
  (try while true do parse (input_line ic) done
   with End_of_file -> close_in ic);
  tbl;;

let beal_mc_cert = lazy (beal_mc_read_cert (!beal_mc_cert_file));;

let beal_mc_chains_of key =
  try Hashtbl.find (Lazy.force beal_mc_cert) key with Not_found -> [];;

let beal_mc_lines = [(1,0); (0,1); (1,1); (1,-1)];;

(* ------------------------------------------------------------------------- *)
(* A pair (form, exponent).                                                  *)
(* ------------------------------------------------------------------------- *)

let beal_mc_sieve =
  let inst = beal_mc_inst BEAL_MORDELL_CERTIFICATE_SIEVE
     ["a"; "b"; "c"; "d"; "B"; "m"; "t"; "D"; "qd"; "rd"; "v"; "k3"; "k4";
      "q1"; "r1"; "q2"; "r2"; "q3"; "r3"; "q4"; "r4"] in
  fun (fc:beal_mc_form) (m:int) ->
    let tr = fc.f_tr in
    let a = fc.f_a and b = fc.f_b and c = fc.f_c and d = fc.f_d in
    let dd = fc.f_dd in
    let rd = dd mod 9 and qd = dd / 9 in
    let (v,pth) = beal_mc_pow9 rd m in
    let k3 = a + 3 * b + 3 * c and k4 = a - 3 * b + 3 * c in
    let res x = (beal_mc_fdiv x 9,beal_mc_fmod x 9) in
    let (q1,r1) = res a and (q2,r2) = res d
    and (q3,r3) = res (k3 + d) and (q4,r4) = res (k4 - d) in
    let il = beal_mc_ilit in
    let ith = inst (fc.f_lits @
      [beal_mc_sn m; beal_mc_tv; fc.f_dn; beal_mc_sn qd; beal_mc_sn rd; il v; il k3; il k4;
       il q1; il r1; il q2; il r2; il q3; il r3; il q4; il r4]) in
    beal_mc_mp ith
      [fc.f_absd; pth; beal_mc_res9 r1 v; beal_mc_res9 r2 v; Lazy.force tr.t_k3;
       beal_mc_res9 r3 v; Lazy.force tr.t_k4; beal_mc_res9 r4 v];;

type beal_mc_linestate = Beal_mc_dead of thm | Beal_mc_live;;

let beal_mc_pair_thm =
  let lines_inst = beal_mc_inst BEAL_MORDELL_CERTIFICATE_LINES ["f"; "m"] in
  fun (fc:beal_mc_form) (m:int) (states:beal_mc_linestate list) chains ->
    let f = fc.f_tm and mt = beal_mc_sn m in
    let hct = beal_mc_case f mt in
    beal_mc_count "pairs";
    if fc.f_dd mod 3 <> 0 then
      (match chains with
         [] -> beal_mc_count "pairs_sieve";
               GEN beal_mc_tv (beal_mc_time "sieve" (fun () -> beal_mc_sieve fc m))
       | [((0,0),ch)] ->
           beal_mc_count "chains";
           let pc = beal_mc_pair_make fc m in
           let th = beal_mc_time "chain" (fun () -> beal_mc_chain fc pc None ch) in
           GEN beal_mc_tv (NOT_INTRO (DISCH hct th))
       | _ -> beal_mc_fail "beal_mc_pair_thm: unexpected chains")
    else
      let pc = lazy (beal_mc_pair_make fc m) in
      let one (r1,r2) st =
        match st with
          Beal_mc_dead th -> GEN beal_mc_tv (INST [mt,beal_mc_mv] th)
        | Beal_mc_live ->
            let ch = try assoc (r1,r2) chains
                     with Failure _ -> beal_mc_fail "no chain for a live line" in
            beal_mc_count "chains";
            let pcv = Lazy.force pc in
            let th = beal_mc_time "chain" (fun () ->
                       beal_mc_chain fc pcv (Some(r1,r2)) ch) in
            let hl = mk_comb(mk_comb(beal_mc_line_tm,beal_mc_tv),
                             mk_pair(beal_mc_ilit r1,beal_mc_ilit r2)) in
            GEN beal_mc_tv (DISCH hct (DISCH hl th)) in
      let ths = map2 one beal_mc_lines states in
      MP (lines_inst [f; mt]) (end_itlist CONJ ths);;

(* ------------------------------------------------------------------------- *)
(* A live form: all exponents.                                               *)
(* ------------------------------------------------------------------------- *)

let beal_mc_live =
  let values = beal_mc_inst BEAL_MORDELL_CERTIFICATE_LINE_VALUES
                 ["a"; "b"; "c"; "d"; "B"]
  and dead_f = beal_mc_inst BEAL_MORDELL_CERTIFICATE_DEAD_F
                 ["f"; "m"; "t"; "r"; "D"; "k"; "v"; "q"; "rho"]
  and dead_h = beal_mc_inst BEAL_MORDELL_CERTIFICATE_DEAD_H
                 ["f"; "m"; "t"; "r"; "D"; "k"; "v"; "q"]
  and lines_all = beal_mc_inst BEAL_MORDELL_CERTIFICATE_LINES_ALL ["f"]
  and exp_start = beal_mc_inst BEAL_MORDELL_CERTIFICATE_EXP_START ["f"]
  and exp_step = beal_mc_inst BEAL_MORDELL_CERTIFICATE_EXP_STEP ["f"; "k"; "k'"]
  and exp_end = beal_mc_inst BEAL_MORDELL_CERTIFICATE_EXP_END
                  ["f"; "D"; "th"; "j"]
  and suc_tm = `SUC` in
  let exp_start_th f =
    let th = exp_start [f] in
    GEN beal_mc_mv (GEN beal_mc_tv th) in
  fun (fc:beal_mc_form) chains ->
    let f = fc.f_tm and dd = fc.f_dd and dn = fc.f_dn in
    let a = fc.f_a and b = fc.f_b and c = fc.f_c and d = fc.f_d in
    let dnum = num dd in
    beal_mc_count "forms_live";
    let states =
      if dd mod 3 <> 0 then [] else
      let vth = lazy (CONJUNCTS (values fc.f_lits)) in
      let fr = [a; d; a + 3 * b + 3 * c + d; a - 3 * b + 3 * c - d]
      and hr = [fc.f_aa; fc.f_cc; fc.f_aa + 2 * fc.f_bb + fc.f_cc;
                fc.f_aa - 2 * fc.f_bb + fc.f_cc] in
      let k = dd / 3 in
      let one i (r1,r2) =
        let r = mk_pair(beal_mc_ilit r1,beal_mc_ilit r2) in
        let fv = el i fr and hv = el i hr in
        if beal_mc_fmod fv 9 <> 0 then
          let th0 = el i (Lazy.force vth) in
          let th1 = TRANS th0 (beal_mc_eval (rand(concl th0))) in
          let ith = dead_f [f; beal_mc_mv; beal_mc_tv; r; dn; beal_mc_sn k; beal_mc_ilit fv;
                            beal_mc_ilit (beal_mc_fdiv fv 9); beal_mc_ilit (beal_mc_fmod fv 9)] in
          Beal_mc_dead (beal_mc_mp ith [fc.f_absd; th1])
        else if beal_mc_fmod hv 3 = 0 then
          let th0 = el (4 + i) (Lazy.force vth) in
          let th1 = TRANS th0 (beal_mc_eval (rand(concl th0))) in
          let ith = dead_h [f; beal_mc_mv; beal_mc_tv; r; dn; beal_mc_sn k; beal_mc_ilit hv;
                            beal_mc_ilit (beal_mc_fdiv hv 3)] in
          Beal_mc_dead (beal_mc_mp ith [fc.f_absd; th1])
        else Beal_mc_live in
      map2 one (0--3) beal_mc_lines in
    if states <> [] &&
       forall (fun s -> match s with Beal_mc_dead _ -> true | _ -> false) states
    then
      (beal_mc_count "forms_no_line";
       let ths = map (fun s -> match s with
                        Beal_mc_dead th -> GEN beal_mc_mv (GEN beal_mc_tv th)
                      | _ -> beal_mc_fail "beal_mc_live") states in
       MP (lines_all [f]) (end_itlist CONJ ths))
    else
      let rec mmax m =
        if power_num dnum (num (2 * m + 3)) <=/ beal_mc_lim167 then mmax (m + 1)
        else m in
      let mm = if power_num dnum (num 11) <=/ beal_mc_lim167 then mmax 5 else 4 in
      let rec loop k th =
        if k > mm then th else
        let chs = map (fun (_,r,ch) -> (r,ch))
                      (filter (fun (m,_,_) -> m = k) chains) in
        let thk = beal_mc_pair_thm fc k states chs in
        let kt = beal_mc_sn k in
        let sth = NUM_SUC_CONV (mk_comb(suc_tm,kt)) in
        loop (k + 1)
             (MP (exp_step [f; kt; rand(concl sth)])
                 (CONJ th (CONJ thk sth))) in
      let th = loop 5 (exp_start_th f) in
      let j = mm + 1 in
      let (thv,tht,th1,th2) = beal_mc_expo_table j in
      if thv > dd then beal_mc_fail "beal_mc_live: exponent threshold" else
      MP (exp_end [f; dn; tht; beal_mc_sn j])
         (CONJ fc.f_absd (CONJ (beal_mc_nle tht dn) (CONJ th1 (CONJ th2 th))));;

(* ------------------------------------------------------------------------- *)
(* A form (a,b,c,d) with b c - a d even and |raw| at least the bound K.      *)
(* ------------------------------------------------------------------------- *)

let rec beal_mc_gcd a b = if b = 0 then abs a else beal_mc_gcd b (a mod b);;

let beal_mc_form_thm =
  let content = beal_mc_inst BEAL_MORDELL_CERTIFICATE_CONTENT
     ["a"; "b"; "c"; "d"; "B"; "A"; "C"; "n"; "A'"; "B'"; "C'"]
  and bdet = beal_mc_inst BEAL_MORDELL_CERTIFICATE_BDET
     ["a"; "b"; "c"; "d"; "Bv"] in
  fun (tr:beal_mc_triple) (d:int) ->
    let fc = beal_mc_time "form_make" (fun () -> beal_mc_form_make tr d) in
    beal_mc_count "forms_candidate";
    let g = beal_mc_gcd (beal_mc_gcd fc.f_aa fc.f_bb) fc.f_cc in
    let th_mt =
      if g <> 1 then
        (beal_mc_count "forms_content";
         let il = beal_mc_ilit in
         let ith = content (fc.f_lits @
           [tr.t_lA; fc.f_lC; il g; il (fc.f_aa / g); il (fc.f_bb / g);
            il (fc.f_cc / g)]) in
         beal_mc_mp ith [tr.t_fA; fc.f_fC])
      else
        beal_mc_time "live" (fun () ->
          beal_mc_live fc (beal_mc_chains_of (fc.f_a,fc.f_b,fc.f_c,fc.f_d))) in
    let th2 = beal_mc_eval (beal_mc_sub (beal_mc_mul tr.t_lb tr.t_lc)
                                (beal_mc_mul tr.t_la fc.f_ld)) in
    let ith = bdet [tr.t_la; tr.t_lb; tr.t_lc; fc.f_ld; fc.f_lB] in
    MP ith (CONJ (TRANS fc.f_fB2 (SYM th2)) th_mt);;

(* ------------------------------------------------------------------------- *)
(* Enumeration of an open interval of integers.                              *)
(* ------------------------------------------------------------------------- *)

let beal_mc_beta_binder = CONV_RULE(BINDER_CONV(RAND_CONV BETA_CONV));;

let beal_mc_enum1 =
  let nil = beal_mc_inst BEAL_MORDELL_CERTIFICATE_ENUM1_NIL ["P"; "lo"; "hi"]
  and step = beal_mc_inst BEAL_MORDELL_CERTIFICATE_ENUM1_STEP
               ["P"; "lo"; "lo1"; "hi"] in
  fun (pred:term) (lo:int) (hi:int) (elem:int -> thm) ->
    let lhi = beal_mc_ilit hi in
    if hi <= lo + 1 then beal_mc_beta_binder (beal_mc_mp (nil [pred; beal_mc_ilit lo; lhi]) [])
    else
      let rec go e le th =
        (* th: !x. e < x /\ x < hi ==> P x; le the literal of e *)
        if e = lo then th else
        let le' = beal_mc_ilit (e - 1) in
        let pth = EQ_MP (SYM (BETA_CONV (mk_comb(pred,le)))) (elem e) in
        go (e - 1) le' (beal_mc_mp (step [pred; le'; le; lhi]) [pth; th]) in
      let ltop = beal_mc_ilit (hi - 1) in
      beal_mc_beta_binder (go (hi - 1) ltop (beal_mc_mp (nil [pred; ltop; lhi]) []));;

let beal_mc_enum2 =
  let nil = beal_mc_inst BEAL_MORDELL_CERTIFICATE_ENUM_NIL
              ["P"; "s"; "r"; "lo"; "hi"]
  and step = beal_mc_inst BEAL_MORDELL_CERTIFICATE_ENUM_STEP
               ["P"; "s"; "r"; "lo"; "lo1"; "hi"; "dv"] in
  fun (pred:term) (s:int) (r:int) (lo:int) (hi:int) (elem:int -> thm) ->
    let lhi = beal_mc_ilit hi and ls = beal_mc_ilit s and lr = beal_mc_ilit r in
    if hi <= lo + 1 then
      beal_mc_beta_binder (beal_mc_mp (nil [pred; ls; lr; beal_mc_ilit lo; lhi]) [])
    else
      let rec go e le th =
        if e = lo then th else
        let le' = beal_mc_ilit (e - 1) in
        let dv = s * e + r in
        let ldv = beal_mc_ilit dv in
        let pth = EQ_MP (SYM (BETA_CONV (mk_comb(pred,ldv)))) (elem dv) in
        go (e - 1) le'
           (beal_mc_mp (step [pred; ls; lr; le'; le; lhi; ldv]) [pth; th]) in
      let ltop = beal_mc_ilit (hi - 1) in
      beal_mc_beta_binder
        (go (hi - 1) ltop (beal_mc_mp (nil [pred; ls; lr; ltop; lhi]) []));;

(* ------------------------------------------------------------------------- *)
(* A triple (a,b,c).                                                         *)
(* ------------------------------------------------------------------------- *)

type beal_mc_slice = {
  s_a : int; s_la : term; s_a2 : thm; s_la2 : term };;

let beal_mc_slice_make a =
  let la = beal_mc_ilit a in
  let th = beal_mc_imul la la in
  { s_a = a; s_la = la; s_a2 = th; s_la2 = rand(concl th) };;

let beal_mc_vB = `B:int` and beal_mc_vd = `d:int` and beal_mc_vc = `c:int`
and beal_mc_vbb = `b:int`;;

let beal_mc_not_case la lb lc ld vars =
  list_mk_forall(vars,
    mk_neg(list_mk_comb(beal_mc_case_tm,
      [beal_mc_tuple la lb lc ld beal_mc_vB; beal_mc_mv; beal_mc_tv])));;

let beal_mc_triple_thm =
  let parity_dead = beal_mc_inst BEAL_MORDELL_CERTIFICATE_PARITY_DEAD
     ["a"; "b"; "c"; "a'"; "k"]
  and parity_odd = beal_mc_inst BEAL_MORDELL_CERTIFICATE_PARITY_ODD
     ["a"; "b"; "c"; "r"; "a'"; "k"]
  and poly = beal_mc_inst BEAL_MORDELL_CERTIFICATE_POLY
     ["a"; "b"; "c"; "a2"; "s0"; "r1"; "r0"]
  and bound_gen = SPEC_ALL BEAL_MORDELL_CERTIFICATE_BOUND_GEN
  and bound_axis = beal_mc_inst BEAL_MORDELL_CERTIFICATE_BOUND_AXIS
     ["b"; "c"; "K0"]
  and triple1 = beal_mc_inst BEAL_MORDELL_CERTIFICATE_TRIPLE1
     ["a"; "b"; "c"; "K0"; "e0"; "e3"; "a2"; "s0"; "r1"; "r0"]
  and triple_mid1 = beal_mc_inst BEAL_MORDELL_CERTIFICATE_TRIPLE_MID1
     ["a"; "b"; "c"; "K0"; "K"; "e0"; "e1"; "e2"; "e3"; "a2"; "s0"; "r1";
      "r0"; "A"]
  and triple2 = beal_mc_inst BEAL_MORDELL_CERTIFICATE_TRIPLE
     ["a"; "b"; "c"; "s"; "r"; "K0"; "e0"; "e3"; "d0"; "d3"; "a2"; "s0";
      "r1"; "r0"]
  and triple_mid2 = beal_mc_inst BEAL_MORDELL_CERTIFICATE_TRIPLE_MID
     ["a"; "b"; "c"; "s"; "r"; "K0"; "K"; "e0"; "e1"; "e2"; "e3"; "d0"; "d1";
      "d2"; "d3"; "a2"; "s0"; "r1"; "r0"; "A"] in
  let gen_vars = [`a:int`; `b:int`; `c:int`] in
  let bound_gen_vars = map (fun v -> find (fun x -> x = v)
                                          (frees(concl bound_gen))) gen_vars in
  fun (sl:beal_mc_slice) (b:int) (c:int) ->
    let a = sl.s_a and la = sl.s_la in
    let il = beal_mc_ilit in
    let lb = il b and lc = il c in
    beal_mc_count "triples";
    let bc = b * c in
    if a land 1 = 0 && bc land 1 <> 0 then
      beal_mc_mp (parity_dead [la; lb; lc; il (a / 2); il (beal_mc_fdiv bc 2)]) []
    else
    let fA = beal_mc_eval (beal_mc_sub (beal_mc_mul lb lb) (beal_mc_mul la lc)) in
    let aa = b * b - a * c in
    let tr =
      { t_a = a; t_b = b; t_c = c; t_aa = aa;
        t_la = la; t_lb = lb; t_lc = lc; t_lA = rand(concl fA); t_fA = fA;
        t_b3 = lazy (beal_mc_imul beal_mc_l3 lb);
        t_c3 = lazy (beal_mc_imul beal_mc_l3 lc);
        t_k3 = lazy (beal_mc_eval
                 (beal_mc_add la (beal_mc_add (beal_mc_mul beal_mc_l3 lb) (beal_mc_mul beal_mc_l3 lc))));
        t_k4 = lazy (beal_mc_eval
                 (beal_mc_add (beal_mc_sub la (beal_mc_mul beal_mc_l3 lb))
                          (beal_mc_mul beal_mc_l3 lc))) } in
    let s,r = if a land 1 = 0 then 1,0 else 2,beal_mc_fmod bc 2 in
    let a2 = a * a in
    let s0 = 2 * b * aa - a * bc
    and r1 = 4 * b * b * b - 6 * a * bc
    and r0 = 4 * a * c * c * c - 3 * b * b * c * c in
    let pth = beal_mc_mp (poly [la; lb; lc; sl.s_la2; il s0; il r1; il r0])
                     [sl.s_a2] in
    let slope_th = CONJUNCT1 pth and raw_th = CONJUNCT2 pth in
    let k0,h0 =
      if a = 0 && 816 * b * b < 148676 then
        (let k0 = 816 * b * b in
         k0,beal_mc_mp (bound_axis [lb; lc; il k0]) [])
      else
        148676,
        GENL [beal_mc_vd; beal_mc_vB; beal_mc_mv; beal_mc_tv]
             (INST (zip [la; lb; lc] bound_gen_vars) bound_gen) in
    let slope d = a2 * d + s0 and raw d = (a2 * d + r1) * d + r0 in
    let dv e = s * e + r in
    let estart =
      if a = 0 then beal_mc_cdiv (beal_mc_cdiv (-k0 - r0) r1 - r) s
      else beal_mc_cdiv (beal_mc_cdiv (-s0) a2 - r) s in
    let rec up e = if raw (dv e) > k0 then e else up (e + 1) in
    let e3 = up estart in
    let rec down e = if slope (dv e) >= 0 && raw (dv e) >= -k0
                     then down (e - 1) else e in
    let e0 = down (e3 - 1) in
    let kk = max 8 (max (3 * aa * aa) ((27 * a2 * a2 + 63) / 64)) in
    let rec first e = if e >= e3 || raw (dv e) > -kk then e
                      else first (e + 1) in
    let e1 = first (e0 + 1) in
    let rec last e = if e <= e0 || raw (dv e) < kk then e else last (e - 1) in
    let e2 = last (e3 - 1) in
    let elem d = beal_mc_time "form" (fun () -> beal_mc_form_thm tr d) in
    let pred = mk_abs(beal_mc_vd,beal_mc_not_case la lb lc beal_mc_vd
                               [beal_mc_vB; beal_mc_mv; beal_mc_tv]) in
    let lk0 = il k0 in
    let th =
      if s = 1 then
        if e1 > e2 then
          let en = beal_mc_enum1 pred e0 e3 elem in
          beal_mc_mp (triple1 [la; lb; lc; lk0; il e0; il e3; sl.s_la2; il s0;
                           il r1; il r0])
                 [h0; slope_th; raw_th; en]
        else
          let en1 = beal_mc_enum1 pred e0 e1 elem
          and en2 = beal_mc_enum1 pred e2 e3 elem in
          beal_mc_mp (triple_mid1 [la; lb; lc; lk0; il kk; il e0; il e1; il e2;
                               il e3; sl.s_la2; il s0; il r1; il r0;
                               tr.t_lA])
                 [h0; slope_th; raw_th; sl.s_a2; fA; en1; en2]
      else
        let ls = il s and lr = il r in
        let th2 =
          if e1 > e2 then
            let en = beal_mc_enum2 pred s r e0 e3 elem in
            beal_mc_mp (triple2 [la; lb; lc; ls; lr; lk0; il e0; il e3;
                             il (dv e0); il (dv e3); sl.s_la2; il s0; il r1;
                             il r0])
                   [h0; slope_th; raw_th; en]
          else
            let en1 = beal_mc_enum2 pred s r e0 e1 elem
            and en2 = beal_mc_enum2 pred s r e2 e3 elem in
            beal_mc_mp (triple_mid2 [la; lb; lc; ls; lr; lk0; il kk; il e0;
                                 il e1; il e2; il e3; il (dv e0); il (dv e1);
                                 il (dv e2); il (dv e3); sl.s_la2; il s0;
                                 il r1; il r0; tr.t_lA])
                   [h0; slope_th; raw_th; sl.s_a2; fA; en1; en2] in
        beal_mc_mp (parity_odd [la; lb; lc; lr; il (a / 2); il (beal_mc_fdiv bc 2)])
               [th2] in
    th;;

(* ------------------------------------------------------------------------- *)
(* A slice: all forms with leading coefficient a.                            *)
(* ------------------------------------------------------------------------- *)

let beal_mc_slice_thm =
  let level_b = beal_mc_inst BEAL_MORDELL_CERTIFICATE_LEVEL_B ["a"]
  and level_c = beal_mc_inst BEAL_MORDELL_CERTIFICATE_LEVEL_C
                  ["a"; "b"; "c0"; "c3"]
  and level_b0 = BEAL_MORDELL_CERTIFICATE_LEVEL_B0
  and level_c0 = beal_mc_inst BEAL_MORDELL_CERTIFICATE_LEVEL_C0 ["b"; "c3"] in
  fun (a:int) ->
    let sl = beal_mc_slice_make a in
    let la = sl.s_la and il = beal_mc_ilit in
    let predc lb = mk_abs(beal_mc_vc,beal_mc_not_case la lb beal_mc_vc beal_mc_vd
                             [beal_mc_vd; beal_mc_vB; beal_mc_mv; beal_mc_tv]) in
    let predb = mk_abs(beal_mc_vbb,beal_mc_not_case la beal_mc_vbb beal_mc_vc beal_mc_vd
                             [beal_mc_vc; beal_mc_vd; beal_mc_vB; beal_mc_mv; beal_mc_tv]) in
    if a = 0 then
      let elemb b =
        let lb = il b in
        let en = beal_mc_enum1 (predc lb) (-1) (2 * b)
                           (fun c -> beal_mc_triple_thm sl b c) in
        beal_mc_mp (level_c0 [lb; il (2 * b)]) [en] in
      let en = beal_mc_enum1 predb 0 15 elemb in
      MP level_b0 en
    else
      let elemb b =
        let lb = il b in
        let c0 = beal_mc_cdiv (b * b - 222) a - 1
        and c3 = beal_mc_fdiv (b * b + 222) a + 1 in
        let en = beal_mc_enum1 (predc lb) c0 c3
                           (fun c -> beal_mc_triple_thm sl b c) in
        beal_mc_mp (level_c [la; lb; il c0; il c3]) [en] in
      let en = beal_mc_enum1 predb (-1) a elemb in
      beal_mc_mp (level_b [la]) [en];;

(* ------------------------------------------------------------------------- *)
(* A slice with a report of its size and time.                               *)
(* ------------------------------------------------------------------------- *)

let beal_mc_slice a =
  Hashtbl.clear beal_mc_stat;
  let t0 = Sys.time() in
  let th = beal_mc_slice_thm a in
  let get s = try Hashtbl.find beal_mc_stat s with Not_found -> 0 in
  Printf.printf
    "MORDELL SLICE a = %d: triples %d, live forms %d, pairs %d, chains %d, %.1f s\n%!"
    a (get "triples") (get "forms_live")
    (get "pairs" + get "pairs_no_line") (get "chains")
    (Sys.time() -. t0);
  th;;
