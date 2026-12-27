(* ========================================================================= *)
(* Beal's conjecture, signature (3,4,5): the finite verification, part C4:   *)
(* the integral forms. A form of the list that satisfies beal_edwards_last   *)
(* is one of the 33 forms that reach the box.                                *)
(*                                                                           *)
(* BEAL_EDWARDS_SEARCH_CONTENT: if an integer d divides the thirteen         *)
(* coefficients of v and beal_edwards_last v holds, then d divides 1.        *)
(* Proof: d divides the two components of beal_edwards_eval_int v m n for    *)
(* all m, n (the first is linear and the second quadratic in the             *)
(* coefficients, with integer polynomial coefficients in m and n), and       *)
(* beal_edwards_last gives a point where the two components are coprime.     *)
(* Divisibility on int suffices for this. Stated for an arbitrary integer d  *)
(* (not only for the gcd of the coefficients).                               *)
(*                                                                           *)
(* BEAL_EDWARDS_SEARCH_CHEAP_TESTS (COMPUTATION, C4, proved here by          *)
(* inference): a form v of beal_edwards_search_forms with                    *)
(* beal_edwards_last v is in beal_edwards_search_box_forms. Size: 283 forms. *)
(* 162 have a common divisor d > 1 of the coefficients (their gcd; then      *)
(* BEAL_EDWARDS_SEARCH_CONTENT applies); 7 fail the first inequality of      *)
(* beal_edwards_last (by the values beal_edwards_eval_int v (&1) 0 and       *)
(* v (&0) 1 and their heights), 38 the second, 43 the third; the other 33    *)
(* are the box forms. The values at the four points (1,0), (0,1), (1,1),     *)
(* (-1,1) are special cases of four general identities                       *)
(* (BEAL_EDWARDS_SEARCH_LAST_EVAL10 and its companions), then numeral        *)
(* arithmetic (coefficients up to 48 bits, heights up to 250 bits). Which    *)
(* reason applies to a form is found by the evaluation itself. Time: about   *)
(* 3 seconds.                                                                *)
(*                                                                           *)
(* Needs: Beal/beal_edwards_spec.ml (beal_edwards_last),                     *)
(* Beal/beal_edwards_search.ml (the lists).                                  *)
(* Used in Beal/beal_edwards_sound.ml (BEAL_EDWARDS_SEARCH_LAST).            *)
(* Priority: num (the variables are integers and are annotated).             *)
(* ========================================================================= *)

needs "Beal/pbeal_prelude.ml";;
needs "Beal/beal_edwards_form.ml";;
needs "Beal/beal_edwards_spec.ml";;
needs "Beal/beal_edwards_search.ml";;

prioritize_real();;
prioritize_num();;

let BEAL_EDWARDS_SEARCH_CONTENT = prove
 (`!(a0:int) (a1:int) (a2:int) (a3:int) (a4:int) (a5:int) (a6:int)
    (a7:int) (a8:int) (a9:int) (a10:int) (a11:int) (a12:int) (d:int).
        d divides a0 /\ d divides a1 /\ d divides a2 /\ d divides a3 /\
        d divides a4 /\ d divides a5 /\ d divides a6 /\ d divides a7 /\
        d divides a8 /\ d divides a9 /\ d divides a10 /\ d divides a11 /\
        d divides a12 /\
        beal_edwards_last (a0,a1,a2,a3,a4,a5,a6,a7,a8,a9,a10,a11,a12)
        ==> d divides &1`,
  let rec DIV_TAC g =
   (FIRST_ASSUM ACCEPT_TAC ORELSE
    (MATCH_MP_TAC INT_DIVIDES_ADD THEN CONJ_TAC THEN DIV_TAC) ORELSE
    (MATCH_MP_TAC INT_DIVIDES_SUB THEN CONJ_TAC THEN DIV_TAC) ORELSE
    (MATCH_MP_TAC INT_DIVIDES_LMUL THEN DIV_TAC) ORELSE
    (MATCH_MP_TAC INT_DIVIDES_RMUL THEN DIV_TAC)) g in
  REPEAT GEN_TAC THEN REWRITE_TAC[beal_edwards_last] THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o CONJUNCT1 o CONJUNCT2 o CONJUNCT2 o
    GEN_REWRITE_RULE I [beal_edwards_bad]) THEN
  MATCH_MP_TAC(INTEGER_RULE
   `(d:int) divides z /\ d divides y ==> coprime(z,y) ==> d divides &1`) THEN
  REWRITE_TAC[beal_edwards_eval_int] THEN
  CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN
  REWRITE_TAC[beal_edwards_hor10_int; INT_POW_2] THEN
  CONJ_TAC THEN DIV_TAC);;

(* ------------------------------------------------------------------------- *)
(* The computation C4. The values of a form at the four points (1,0), (0,1), *)
(* (1,1), (-1,1) as expressions in its coefficients.                         *)
(* ------------------------------------------------------------------------- *)

let BEAL_EDWARDS_SEARCH_LAST_EVAL10,BEAL_EDWARDS_SEARCH_LAST_EVAL01,
    BEAL_EDWARDS_SEARCH_LAST_EVAL11,BEAL_EDWARDS_SEARCH_LAST_EVALM11 =
  let vt = `(a0:int,a1:int,a2:int,a3:int,a4:int,a5:int,a6:int,a7:int,a8:int,
             a9:int,a10:int,a11:int,a12:int)` in
  let unf m n =
    GENL (striplist dest_pair vt)
     ((REWRITE_CONV[beal_edwards_eval_int] THENC TOP_DEPTH_CONV let_CONV THENC
       REWRITE_CONV[beal_edwards_hor10_int] THENC INT_REDUCE_CONV THENC
       REWRITE_CONV[INT_MUL_LID; INT_MUL_LZERO; INT_MUL_RZERO; INT_ADD_LID;
                    INT_ADD_RID; INT_MUL_LNEG; INT_MUL_RNEG; INT_NEG_NEG])
      (list_mk_comb(`beal_edwards_eval_int`,[vt; m; n]))) in
  unf `&1:int` `0`,unf `&0:int` `1`,unf `&1:int` `1`,unf `-- &1:int` `1`;;

(* A form for which one of the three comparisons of heights fails, or whose  *)
(* coefficients have a common divisor d with ~(d divides &1), is not last.   *)

let BEAL_EDWARDS_SEARCH_LAST_NOT1 = prove
 (`!v. ~(beal_edwards_height (beal_edwards_eval_int v (&1) 0) <=
         &16 * beal_edwards_height (beal_edwards_eval_int v (&0) 1))
       ==> ~beal_edwards_last v`,
  GEN_TAC THEN REWRITE_TAC[beal_edwards_last] THEN CONV_TAC TAUT);;

let BEAL_EDWARDS_SEARCH_LAST_NOT2 = prove
 (`!v. ~(beal_edwards_height (beal_edwards_eval_int v (&0) 1) <=
         &16 * beal_edwards_height (beal_edwards_eval_int v (&1) 1))
       ==> ~beal_edwards_last v`,
  GEN_TAC THEN REWRITE_TAC[beal_edwards_last] THEN CONV_TAC TAUT);;

let BEAL_EDWARDS_SEARCH_LAST_NOT3 = prove
 (`!v. ~(beal_edwards_height (beal_edwards_eval_int v (&0) 1) <=
         &16 * beal_edwards_height (beal_edwards_eval_int v (-- &1) 1))
       ==> ~beal_edwards_last v`,
  GEN_TAC THEN REWRITE_TAC[beal_edwards_last] THEN CONV_TAC TAUT);;

let BEAL_EDWARDS_SEARCH_LAST_NOT_CONTENT = prove
 (`!(a0:int) (a1:int) (a2:int) (a3:int) (a4:int) (a5:int) (a6:int)
    (a7:int) (a8:int) (a9:int) (a10:int) (a11:int) (a12:int) (d:int).
        ~(d divides &1) /\
        d divides a0 /\ d divides a1 /\ d divides a2 /\ d divides a3 /\
        d divides a4 /\ d divides a5 /\ d divides a6 /\ d divides a7 /\
        d divides a8 /\ d divides a9 /\ d divides a10 /\ d divides a11 /\
        d divides a12
        ==> ~beal_edwards_last (a0,a1,a2,a3,a4,a5,a6,a7,a8,a9,a10,a11,a12)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN DISCH_TAC THEN
  UNDISCH_TAC `~((d:int) divides &1)` THEN REWRITE_TAC[] THEN
  MATCH_MP_TAC BEAL_EDWARDS_SEARCH_CONTENT THEN
  MAP_EVERY EXISTS_TAC
   [`a0:int`; `a1:int`; `a2:int`; `a3:int`; `a4:int`; `a5:int`; `a6:int`;
    `a7:int`; `a8:int`; `a9:int`; `a10:int`; `a11:int`; `a12:int`] THEN
  ASM_REWRITE_TAC[]);;

let BEAL_EDWARDS_SEARCH_LAST_DIVIDES = prove
 (`!d k c:int. d * k = c ==> d divides c`,
  REPEAT GEN_TAC THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  CONV_TAC INTEGER_RULE);;

(* |- MEM f beal_edwards_search_box_forms for the box forms *)
let BEAL_EDWARDS_SEARCH_LAST_ALL_HEAD_TH =
  prove(`!(h:A) t. MEM h (CONS h t)`,REWRITE_TAC[MEM]);;

let BEAL_EDWARDS_SEARCH_LAST_ALL_TAIL_TH = prove
 (`!(a:A) h t. MEM a t ==> MEM a (CONS h t)`,SIMP_TAC[MEM]);;

(* ------------------------------------------------------------------------- *)
(* The 283 forms one by one: |- beal_edwards_last f ==> MEM f (the box       *)
(* forms), then the statement. The reason for each form is found by          *)
(* evaluation: a common divisor of the coefficients, or the first of the     *)
(* three comparisons that is false; the forms that pass are in the list.     *)
(* ------------------------------------------------------------------------- *)

let BEAL_EDWARDS_SEARCH_LAST_ALL =
  let t0 = Sys.time() in
  let fdef = beal_edwards_search_forms
  and bdef = beal_edwards_search_box_forms in
  let fltm = rand(concl fdef) and bltm = rand(concl bdef) in
  let forms = dest_list fltm and box = dest_list bltm in
  let fty = type_of (hd forms) in
  let last_c = `beal_edwards_last` and imul_tm = `( * ):int->int->int`
  and idiv_tm = `int_divides` and ione_tm = `&1:int` and true_tm = `T`
  and pvar = `p:bool` and qvar = `q:bool` in
  let memb_tm = mk_icomb(`MEM:A->A list->bool`,hd forms) in
  let mem_c = rator memb_tm in
  let boxconst = lhand(concl bdef) in
  let head_i = INST_TYPE [fty,`:A`] BEAL_EDWARDS_SEARCH_LAST_ALL_HEAD_TH
  and tail_i = INST_TYPE [fty,`:A`] BEAL_EDWARDS_SEARCH_LAST_ALL_TAIL_TH in
  let rec memths l =
    match l with
      [] -> []
    | h::t ->
        let ttm = mk_list(t,fty) in
        (h,ISPECL [h; ttm] head_i) ::
        map (fun (a,th) -> (a,MP (ISPECL [a; h; ttm] tail_i) th)) (memths t) in
  let boxmem = map (fun (f,th) ->
    (f,EQ_MP (AP_TERM (mk_comb(mem_c,f)) (SYM bdef)) th)) (memths box) in
  (* the evaluation of a form at a point, and of its height *)
  let eval_at pth f =
    CONV_RULE (RAND_CONV INT_REDUCE_CONV)
              (SPECL (striplist dest_pair f) pth) in
  let height_conv ths =
    REWRITE_CONV ths THENC REWRITE_CONV[beal_edwards_height] THENC
    INT_REDUCE_CONV in
  let imp_th = TAUT `~p ==> p ==> q` in
  let not_last f th =
    (* from |- ~beal_edwards_last f *)
    MP (INST [mk_comb(last_c,f),pvar;
              mk_comb(mk_comb(mem_c,f),boxconst),qvar] imp_th) th in
  let n_content = ref 0 and n1 = ref 0 and n2 = ref 0 and n3 = ref 0
  and n_box = ref 0 in
  let one f =
    let cs = striplist dest_pair f in
    let g = itlist (fun c a -> gcd_num (abs_num (dest_intconst c)) a) cs
                   (num 0) in
    if g <>/ num 1 then
      (* a common divisor *)
      (let dtm = mk_intconst g in
       let dv c =
         let k = mk_intconst (quo_num (dest_intconst c) g) in
         MP (SPECL [dtm; k; c] BEAL_EDWARDS_SEARCH_LAST_DIVIDES)
            (INT_MUL_CONV (mk_binop imul_tm dtm k)) in
       let nd = EQF_ELIM
         ((REWRITE_CONV[INT_DIVIDES_ONE] THENC INT_REDUCE_CONV)
          (mk_binop idiv_tm dtm ione_tm)) in
       incr n_content;
       not_last f
        (MP (SPECL (cs @ [dtm]) BEAL_EDWARDS_SEARCH_LAST_NOT_CONTENT)
            (end_itlist CONJ (nd :: map dv cs))))
    else
      (let e10 = eval_at BEAL_EDWARDS_SEARCH_LAST_EVAL10 f
       and e01 = eval_at BEAL_EDWARDS_SEARCH_LAST_EVAL01 f in
       let try_not lem ths cnt =
         let th0 = SPEC f lem in
         let th1 = height_conv ths (lhand(concl th0)) in
         if rand(concl th1) = true_tm then
           (incr cnt; Some (not_last f (MP th0 (EQT_ELIM th1))))
         else None in
       match try_not BEAL_EDWARDS_SEARCH_LAST_NOT1 [e10; e01] n1 with
         Some th -> th
       | None ->
       let e11 = eval_at BEAL_EDWARDS_SEARCH_LAST_EVAL11 f in
       match try_not BEAL_EDWARDS_SEARCH_LAST_NOT2 [e01; e11] n2 with
         Some th -> th
       | None ->
       let em11 = eval_at BEAL_EDWARDS_SEARCH_LAST_EVALM11 f in
       match try_not BEAL_EDWARDS_SEARCH_LAST_NOT3 [e01; em11] n3 with
         Some th -> th
       | None ->
           (incr n_box;
            DISCH (mk_comb(last_c,f))
              (try assoc f boxmem with Failure _ ->
                 failwith "BEAL_EDWARDS_SEARCH_LAST_ALL: a form that passes \
                           the tests is not a box form"))) in
  let ths = map one forms in
  (* |- ALL (\v. last v ==> MEM v box) forms *)
  let vv = mk_var("v",fty) in
  let ptm = mk_abs(vv,mk_imp(mk_comb(last_c,vv),
                             mk_comb(mk_comb(mem_c,vv),boxconst))) in
  let allc = INST_TYPE [fty,hd(type_vars_in_term (concl ALL))] ALL in
  let nilc = CONJUNCT1 allc and consc = CONJUNCT2 allc in
  let pvar = rand(rator(lhand(concl nilc))) in
  let hvar = lhand(rand(lhand(concl consc)))
  and tvar = rand(rand(lhand(concl consc))) in
  let allth = itlist (fun (f,th) acc ->
      let t = rand(concl acc) in
      let pf = EQ_MP (SYM (BETA_CONV (mk_comb(ptm,f)))) th in
      EQ_MP (SYM (INST [ptm,pvar; f,hvar; t,tvar] consc)) (CONJ pf acc))
    (zip forms ths) (EQT_ELIM (INST [ptm,pvar] nilc)) in
  let th1 = EQ_MP (SYM (ISPECL [ptm; fltm] ALL_MEM)) allth in
  let th2 = CONV_RULE (BINDER_CONV (RAND_CONV BETA_CONV)) th1 in
  let th3 = GEN_REWRITE_RULE (BINDER_CONV o LAND_CONV o RAND_CONV)
              [SYM fdef] th2 in
  Printf.printf
    "cheap tests: %d forms, %d with a common divisor, %d %d %d fail the \
     comparisons, %d left, %.1f s\n%!"
    (length forms) (!n_content) (!n1) (!n2) (!n3) (!n_box)
    (Sys.time() -. t0);
  th3;;

let BEAL_EDWARDS_SEARCH_CHEAP_TESTS = prove
 (`!v:beal_edwards_form_int.
        MEM v beal_edwards_search_forms /\ beal_edwards_last v
        ==> MEM v beal_edwards_search_box_forms`,
  ASM_SIMP_TAC[BEAL_EDWARDS_SEARCH_LAST_ALL]);;
