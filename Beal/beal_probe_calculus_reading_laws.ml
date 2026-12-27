(* ========================================================================= *)
(* The public laws of worlds, probes and readings, and the tactics that      *)
(* apply them.                                                               *)
(*                                                                           *)
(* The laws are in four parts; this file loads them:                         *)
(*   Beal/beal_probe_calculus_reading_laws_a.ml   worlds, typing, tap        *)
(*       supply, worlds and probe logic                                      *)
(*   Beal/beal_probe_calculus_reading_laws_b.ml   length, lattice, defect,   *)
(*       pull and transfer, sector restrictions, focus, masks                *)
(*   Beal/beal_probe_calculus_reading_laws_c.ml   reading order and logic,   *)
(*       read bounds, basic costs, substitution, products, decoupling and    *)
(*       fresh variables, comparison by defect, joint convexity              *)
(*   Beal/beal_probe_calculus_reading_laws_x.ml   further laws of the public *)
(*       constants, for the files above the probe calculus                   *)
(* A file that uses the public laws needs this file. Before the four parts   *)
(* it loads Beal/beal_probe_calculus_definitions.ml (the public constants)   *)
(* and the internal files Beal/beal_probe_calculus_probe_laws.ml,            *)
(* Beal/beal_probe_calculus_read_fresh.ml and                                *)
(* Beal/beal_probe_calculus_read_tap_bounds.ml.                              *)
(*                                                                           *)
(* After the four parts the file binds a prover of typing judgements and the *)
(* tactics that apply the laws by matching and discharge their typing        *)
(* hypotheses:                                                               *)
(*   beal_pc_typing_laws          the typing laws of the operations on       *)
(*                                probes, readings and families (a list, for *)
(*                                ASM_SIMP_TAC and for the tactics below)    *)
(*   beal_pc_sees_laws            the laws of beal_pc_world_sees and         *)
(*                                beal_pc_world_has (conditional rewrites)   *)
(*   BEAL_PC_TYPING_LAWS_TAC ths  proves a typing goal (beal_pc_read,        *)
(*                                beal_pc_probe, beal_pc_envs, ..) by the    *)
(*                                typing laws, the assumptions and ths; what *)
(*                                it cannot prove is left as sub-goals       *)
(*   BEAL_PC_SIMP_TAC ths         ASM_SIMP_TAC with the laws of sees and has *)
(*                                and with the typing prover for the side    *)
(*                                conditions                                 *)
(*   BEAL_PC_CONTEXT_TAC ths      adds the typing of every probe and reading *)
(*                                that the goal names to the assumptions     *)
(*   BEAL_PC_NORMAL_TAC ths       adds, for every assumption                 *)
(*                                beal_pc_world_sees W R x (.._has W P x; or *)
(*                                the unfolded R W x, P W x), the world, the *)
(*                                typing of x and the assignment (the sector *)
(*                                typing)                                    *)
(*   BEAL_PC_SEES_TAC ths         BEAL_PC_NORMAL_TAC, then the laws of sees  *)
(*                                and has in the assumptions and the goal    *)
(*   BEAL_PC_MAP_TAC ths          typed, at, assigns and val of \i w. t from *)
(*                                the same fact for the x i w that occur in  *)
(*                                t                                          *)
(*   BEAL_PC_APPLY_TAC ths th     MATCH_MP_TAC th, where the variables that  *)
(*                                the conclusion leaves open are found from  *)
(*                                the typing of the readings and probes, and *)
(*                                the typing hypotheses are discharged       *)
(* In ths an equation is used to normalize (as the built-in equations for    *)
(* the carriers), any other theorem as a typing rule: the typing of an       *)
(* operation that beal_pc_typing_laws does not have is given there by its    *)
(* name. A file may use the tactics when its needs lines reach this file.    *)
(* (BEAL_PC_TYPING_TAC of Beal/beal_probe_calculus_support.ml is another     *)
(* tactic: the typing of the coded carriers of the internal model.)          *)
(* ========================================================================= *)

needs "Beal/pbeal_prelude.ml";;
needs "Beal/beal_prelude.ml";;
needs "Beal/beal_probe_calculus_definitions.ml";;
needs "Beal/beal_probe_calculus_probe_laws.ml";;
needs "Beal/beal_probe_calculus_read_fresh.ml";;
needs "Beal/beal_probe_calculus_read_tap_bounds.ml";;
needs "Beal/beal_probe_calculus_reading_laws_a.ml";;
needs "Beal/beal_probe_calculus_reading_laws_b.ml";;
needs "Beal/beal_probe_calculus_reading_laws_c.ml";;
needs "Beal/beal_probe_calculus_reading_laws_x.ml";;

(* ------------------------------------------------------------------------- *)
(* The typing laws (rules: the result of an operation is a probe, a reading, *)
(* a family of environments or groups), the equations that normalize the     *)
(* carriers, and the laws of beal_pc_world_sees and beal_pc_world_has. The   *)
(* typing of an operation that is not in the list (a law of a later file, a  *)
(* typing lemma of a model) is given to the tactics in their list ths.       *)
(* ------------------------------------------------------------------------- *)

let beal_pc_typing_laws =
 [BEAL_PC_PROBE_TAP; BEAL_PC_PROBE_TAP_SEQ; BEAL_PC_PROBE_SUP;
  BEAL_PC_PROBE_INF; BEAL_PC_PROBE_FSUP; BEAL_PC_PROBE_SHIFT;
  BEAL_PC_PROBE_SHIFT_SEQ; BEAL_PC_PROBE_PULL; BEAL_PC_PROBE_TRANSFER;
  BEAL_PC_PROBE_RES; BEAL_PC_PROBE_PI; BEAL_PC_PROBE_FOCUS;
  BEAL_PC_PROBE_MASK;
  BEAL_PC_READ_SUP; BEAL_PC_READ_BOT; BEAL_PC_READ_FSUP; BEAL_PC_READ_TAP;
  BEAL_PC_READ_TAP_SEQ; BEAL_PC_READ_COMAP; BEAL_PC_READ_LEFT;
  BEAL_PC_READ_RIGHT; BEAL_PC_READ_RAISE; BEAL_PC_PROBE_READ;
  BEAL_PC_ENVS_ATOM_RULE; BEAL_PC_ENVS_CONST; BEAL_PC_GROUPS_RING;
  BEAL_PC_PROBE_GROUPS; BEAL_PC_READ_ENVS; BEAL_CONE_ENV_TYPED_ATOM;
  ALWAYS_EVENTUALLY];;

let beal_pc_norm_laws =
 [RING_ADDITIVE_GROUP; CONJUNCT1(SPEC_ALL BEAL_CONE_ENV_ATOM);
  CONJUNCT1(SPEC_ALL BEAL_CONE_ENV_PROD)];;

(* eta-reduction everywhere except at the abstraction of a binder (rewriting *)
(* with ETA_AX turns !f. p f into (!) p)                                     *)
let beal_pc_eta_conv =
  let is_binder tm =
    match tm with
      Comb(Const(c,_),Abs(_,_)) -> parses_as_binder c
    | _ -> false in
  let is_eta tm =
    match tm with
      Abs(v,Comb(f,x)) -> x = v && not(vfree_in v f)
    | _ -> false in
  let rec has tm =
    match tm with
      Comb(l,r) -> if is_binder tm then has(body r) else has l || has r
    | Abs(_,b) -> is_eta tm || has b
    | _ -> false in
  let rec conv tm =
    if not(has tm) then REFL tm else
    match tm with
      Comb(l,r) ->
        if is_binder tm then AP_TERM l (ABS_CONV conv r)
        else MK_COMB(conv l,conv r)
    | Abs(_,_) -> (ABS_CONV conv THENC TRY_CONV ETA_CONV) tm
    | _ -> REFL tm in
  conv;;

let beal_pc_sees_laws =
 [BEAL_PC_WORLD_SEES_SUP; BEAL_PC_WORLD_HAS_SUP; BEAL_PC_WORLD_SEES_BOT;
  BEAL_PC_WORLD_SEES_FINSET_SUP; BEAL_PC_WORLD_SEES_TAP;
  BEAL_PC_WORLD_SEES_TAP_SEQ; BEAL_PC_WORLD_SEES_READ;
  BEAL_PC_WORLD_SEES_COMAP; BEAL_PC_WORLD_SEES_RAISE; BEAL_PC_WORLD_HAS_TAP;
  BEAL_PC_WORLD_HAS_TAP_SEQ; BEAL_PC_WORLD_HAS_SHIFT; BEAL_PC_WORLD_HAS_PULL;
  BEAL_PC_WORLD_HAS_RES; BEAL_PC_WORLD_HAS_PI];;

(* ------------------------------------------------------------------------- *)
(* The typing prover. A context is compiled from the theorems ths of the     *)
(* user and the facts (the assumptions): the conversion that normalizes, the *)
(* rules by the constant at the head of their conclusion, the facts. A rule  *)
(* is !xs. h1 /\ .. /\ hn ==> c or !xs. c; variables of a rule that its      *)
(* conclusion does not fix are found from a hypothesis beal_pc_read L A R or *)
(* beal_pc_probe L si X P (or another typing predicate) whose last argument  *)
(* is known (beal_pc_tinfer), or by matching the hypothesis against a fact.  *)
(* With lax a goal that no rule proves is assumed and noted in res (the      *)
(* tactics make it a sub-goal).                                              *)
(* ------------------------------------------------------------------------- *)

let beal_pc_true = `T`;;

let beal_pc_head tm =
  let h = repeat rator tm in
  if is_const h then fst(dest_const h) else "";;

let beal_pc_rule_head th =
  let bod = snd(strip_forall(concl th)) in
  beal_pc_head(if is_imp bod then rand bod else bod);;

(* the conjuncts of a fact, also those under universal quantifiers           *)
let rec beal_pc_split th =
  let tm = concl th in
  if is_conj tm then beal_pc_split(CONJUNCT1 th) @ beal_pc_split(CONJUNCT2 th)
  else if is_forall tm then
    let v = variant (freesl(hyp th)) (bndvar(rand tm)) in
    let ths = beal_pc_split(SPEC v th) in
    if length ths = 1 then [th] else map (GEN v) ths
  else [th];;

(* a theorem as rules  !xs. h1 /\ .. /\ hn ==> c  where c is no conjunction, *)
(* implication or quantification:  h ==> c1 /\ c2  gives two rules,          *)
(* h ==> !y. p y ==> q y  gives  !y. h /\ p y ==> q y                        *)
let beal_pc_rules =
  let rec rules th =
    let th1 = SPEC_ALL th in
    let c = concl th1 in
    if is_conj c then rules(CONJUNCT1 th1) @ rules(CONJUNCT2 th1)
    else if is_imp c &&
            (let b = rand c in is_conj b || is_imp b || is_forall b) then
      let a = lhand c in
      map (fun r ->
             let r1 = DISCH a r in
             if is_imp(concl r) then CONV_RULE(REWR_CONV IMP_IMP) r1 else r1)
          (rules(UNDISCH th1))
    else [th1] in
  fun th -> map GEN_ALL (rules th);;

(* the built-in rules, normalized with the built-in equations, by the head  *)
(* of their conclusions                                                      *)
let beal_pc_typing_table =
  let nrm =
    CONV_RULE(REWRITE_CONV beal_pc_norm_laws THENC beal_pc_eta_conv) in
  map (fun th -> beal_pc_rule_head th,th)
      (flat(map (beal_pc_rules o nrm) beal_pc_typing_laws));;

let beal_pc_compile (ths:thm list) (cx:thm list) =
  let rec split th =
    let th' = SPEC_ALL th in
    if is_conj(concl th') then split(CONJUNCT1 th') @ split(CONJUNCT2 th')
    else [th'] in
  let eqs,rls =
    itlist (fun th (e,r) ->
      let ps = split th in
      if forall (fun p -> is_eq(concl p)) ps then (ps @ e,r) else (e,th::r))
     ths ([],[]) in
  let norm = REWRITE_CONV(beal_pc_norm_laws @ eqs) THENC beal_pc_eta_conv in
  let nrm th = CONV_RULE norm th in
  let facts0 =
    itlist (fun th acc ->
      let th' = nrm th in
      let ps = beal_pc_split th' in
      (if length ps > 1 then th'::ps else ps) @ acc) cx [] in
  let pointwise th =
    if beal_pc_head(concl th) = "beal_pc_val"
    then [nrm(GEN_REWRITE_RULE I [beal_pc_val] th)] else [] in
  let facts1 = itlist (fun th acc -> pointwise th @ acc) facts0 [] in
  let local =
    filter (fun th -> let c = concl th in is_forall c || is_imp c)
           (facts1 @ facts0) in
  let tab =
    map (fun th -> beal_pc_rule_head th,th)
        (flat(map beal_pc_rules (local @ map nrm rls))) @
    beal_pc_typing_table in
  norm,tab,facts0;;

(* a hypothesis  pred .. key  with unknowns (isev) only before its last      *)
(* argument: the unknowns are read off a typing theorem for key              *)
let beal_pc_inferable isev h =
  is_comb h && exists isev (frees h) && not(exists isev (frees(rand h))) &&
  not(mem (beal_pc_head h) [""; "IN"; "="; "SUBSET"; "~"; "FINITE"]);;

(* beal_pc_typing_trace := true: the goals that the prover gives up on are  *)
(* printed (to see why BEAL_PC_SIMP_TAC did not apply a law)                 *)
let beal_pc_typing_trace = ref false;;

(* the search is bounded: beal_pc_tapply counts every rule that it tries,    *)
(* and the tactics allow 2000 of them for each call                          *)
let beal_pc_fuel = ref 0;;

let beal_pc_giveup tm s =
  (if !beal_pc_typing_trace then
     (print_string "beal_pc typing: not proved: "; print_term tm;
      print_newline())
   else ());
  failwith s;;

let beal_pc_residue res tm =
  (if exists (aconv tm) (!res) then () else res := !res @ [tm]);
  ASSUME tm;;

(* a rule that may be applied when not all of its hypotheses are proved      *)
(* (they are then left over): its conclusion is about a specific operation   *)
(* or family, not about a variable, and is no membership or equation         *)
let beal_pc_structural th =
  let bod = snd(strip_forall(concl th)) in
  let c = if is_imp bod then rand bod else bod in
  is_comb c && not(is_var(rand c)) &&
  not(mem (beal_pc_head c) ["IN"; "="; "SUBSET"; "eventually"]);;

let rec beal_pc_tprove ((norm,tab,facts) as ctx) lax res depth tm =
  let eq = norm tm in
  let tm' = rand(concl eq) in
  let th = beal_pc_tprove0 ctx lax res depth tm' in
  if tm' = tm then th else EQ_MP (SYM eq) th

and beal_pc_tprove0 ((norm,tab,facts) as ctx) lax res depth tm =
  if tm = beal_pc_true then TRUTH else
  try find (fun th -> aconv (concl th) tm) facts with Failure _ ->
  if depth <= 0 then failwith "beal_pc_tprove: too deep" else
  if is_conj tm then
    CONJ (beal_pc_tprove0 ctx lax res depth (lhand tm))
         (beal_pc_tprove0 ctx lax res depth (rand tm))
  else if is_forall tm || is_imp tm then
    (try beal_pc_tintro ctx res depth tm
     with Failure s -> if lax then beal_pc_residue res tm else failwith s)
  else
    let hd = beal_pc_head tm in
    try (if hd <> "beal_pc_val" then fail() else
         let eq = (REWR_CONV beal_pc_val THENC norm) tm in
         EQ_MP (SYM eq) (beal_pc_tprove0 ctx false res depth (rand(concl eq))))
    with Failure _ ->
    let rs = mapfilter (fun (h,th) -> if h = hd then th else fail()) tab in
    try tryfind (fun th -> beal_pc_tapply ctx false res (depth - 1) th tm) rs
    with Failure s ->
      if not lax then beal_pc_giveup tm s else
      let saved = !res in
      try tryfind (fun th ->
            try beal_pc_tapply ctx true res (depth - 1) th tm
            with Failure s' -> (res := saved; failwith s'))
          (filter beal_pc_structural rs)
      with Failure _ -> beal_pc_residue res tm

and beal_pc_tintro ((norm,tab,facts) as ctx) res depth tm =
  if is_forall tm then
    let v,bod = dest_forall tm in
    let gv = genvar(type_of v) in
    let th = GEN gv (beal_pc_tprove ctx false res depth (vsubst [gv,v] bod)) in
    EQ_MP (ALPHA (concl th) tm) th
  else
    let a,b = dest_imp tm in
    let fs = beal_pc_split(ASSUME a) in
    let loc =
      filter (fun th -> let c = concl th in is_forall c || is_imp c) fs in
    let tab' =
      map (fun th -> beal_pc_rule_head th,th) (flat(map beal_pc_rules loc)) @
      tab in
    DISCH a (beal_pc_tprove (norm,tab',fs @ facts) false res depth b)

and beal_pc_tapply ((norm,tab,facts) as ctx) lax res depth th tm =
  if !beal_pc_fuel <= 0 then failwith "beal_pc_tprove: search too long" else
  let () = beal_pc_fuel := !beal_pc_fuel - 1 in
  let vs,_ = strip_forall(concl th) in
  let gvs = map (genvar o type_of) vs in
  let th1 = SPECL gvs th in
  if not(is_imp(concl th1)) then PART_MATCH I th1 tm else
  let names = map (fst o dest_var) gvs in
  let ith = PART_MATCH rand th1 tm in
  let ith',proved = beal_pc_tresolve ctx res depth names ith [] in
  MP ith' (beal_pc_tprove (norm,tab,proved @ facts) lax res depth
                          (lhand(concl ith')))

and beal_pc_tresolve ((norm,tab,facts) as ctx) res depth names ith proved =
  let isev v = mem (fst(dest_var v)) names in
  let ith = CONV_RULE (LAND_CONV norm) ith in
  let ant = lhand(concl ith) in
  if not(exists isev (frees ant)) then ith,proved else
  let hs = conjuncts ant in
  let inferable h = beal_pc_inferable isev h in
  try
    let h = find inferable hs in
    let hth =
      CONV_RULE norm
       (beal_pc_tinfer ctx res depth (beal_pc_head h) (rand h)) in
    let i = term_match (filter (fun v -> not(isev v)) (frees h)) h
                       (concl hth) in
    beal_pc_tresolve ctx res depth names (INSTANTIATE i ith) (hth::proved)
  with Failure _ ->
    let h = find (fun h -> exists isev (frees h)) hs in
    let lcs = filter (fun v -> not(isev v)) (frees h) in
    tryfind (fun f ->
      let i = term_match lcs h (concl f) in
      beal_pc_tresolve ctx res depth names (INSTANTIATE i ith) proved) facts

and beal_pc_tinfer ((norm,tab,facts) as ctx) res depth hd key =
  try find (fun f -> let c = concl f in
                     beal_pc_head c = hd && aconv (rand c) key) facts
  with Failure _ ->
  if depth <= 0 then failwith "beal_pc_tinfer: too deep" else
  let rs = mapfilter (fun (h,th) -> if h = hd then th else fail()) tab in
  tryfind (fun th ->
    let vs,_ = strip_forall(concl th) in
    let gvs = map (genvar o type_of) vs in
    let th1 = SPECL gvs th in
    if not(is_imp(concl th1)) then PART_MATCH rand th1 key else
    let names = map (fst o dest_var) gvs in
    let ith = PART_MATCH (rand o rand) th1 key in
    let ith',proved = beal_pc_tresolve ctx res (depth - 1) names ith [] in
    MP ith' (beal_pc_tprove (norm,tab,proved @ facts) false res (depth - 1)
                            (lhand(concl ith')))) rs;;

let beal_pc_goal_ctx ths (asl:(string * thm) list) =
  beal_pc_fuel := 2000;
  beal_pc_compile ths (map snd asl);;

(* a term of the type of probes and readings (world -> value -> bool)        *)
let beal_pc_is_probe_term =
  let wty =
    let args,_ =
      splitlist dest_fun_ty (type_of(mk_const("beal_pc_probe",[]))) in
    fst(dest_type(fst(dest_fun_ty(el 3 args)))) in
  fun t ->
    try let d1,r1 = dest_fun_ty(type_of t) in
        let _,r2 = dest_fun_ty r1 in
        r2 = bool_ty && fst(dest_type d1) = wty
    with Failure _ -> false;;

(* ------------------------------------------------------------------------- *)
(* The goal from a theorem th that proves it from the assumptions and the    *)
(* terms rs, which become the sub-goals.                                     *)
(* ------------------------------------------------------------------------- *)

let (BEAL_PC_RESIDUE_TAC:thm->term list->tactic) =
  fun th rs (asl,w) ->
    let th' = if concl th = w then th else EQ_MP (ALPHA (concl th) w) th in
    null_meta,map (fun r -> asl,r) rs,
    (fun i ths -> itlist PROVE_HYP ths (INSTANTIATE_ALL i th'));;

(* ------------------------------------------------------------------------- *)
(* BEAL_PC_TYPING_LAWS_TAC.                                                  *)
(* ------------------------------------------------------------------------- *)

let (BEAL_PC_TYPING_LAWS_TAC:thm list->tactic) =
  fun ths (asl,w) ->
    let (norm,_,_) as ctx = beal_pc_goal_ctx ths asl in
    let res = ref [] in
    let th = beal_pc_tprove ctx true res 12 w in
    if !res = [rand(concl(norm w))]
    then failwith "BEAL_PC_TYPING_LAWS_TAC: no rule applies"
    else BEAL_PC_RESIDUE_TAC th (!res) (asl,w);;

(* ------------------------------------------------------------------------- *)
(* BEAL_PC_SIMP_TAC: the simplifier with the laws of sees and has, and the   *)
(* typing prover among its provers of side conditions.                       *)
(* ------------------------------------------------------------------------- *)

let beal_pc_simp_conv ths (cx:thm list) =
  let skip = ths @ beal_pc_sees_laws in
  let prover =
    mk_prover
     (fun (_,cc) tm ->
        beal_pc_fuel := 2000;
        beal_pc_tprove (Lazy.force cc) false (ref []) 10 tm)
     (fun (fs,_) thl ->
        let fs' =
          filter (fun th -> not(exists (fun s -> s == th) skip)) thl @ fs in
        fs',lazy(beal_pc_compile ths fs'))
     ([],lazy(beal_pc_compile ths [])) in
  let ss = ss_of_provers [prover] (basic_ss []) in
  let simp =
    GEN_SIMPLIFY_CONV TOP_DEPTH_SQCONV ss 4 (cx @ ths @ beal_pc_sees_laws) in
  fun tm ->
    let th1 = simp tm in
    let tm1 = rand(concl th1) in
    let th2 = beal_pc_eta_conv tm1 in
    let tm2 = rand(concl th2) in
    if tm2 = tm1 then th1 else TRANS (TRANS th1 th2) (simp tm2);;

let (BEAL_PC_SIMP_TAC:thm list->tactic) =
  fun ths (asl,w) -> CONV_TAC(beal_pc_simp_conv ths (map snd asl)) (asl,w);;

(* ------------------------------------------------------------------------- *)
(* BEAL_PC_NORMAL_TAC.                                                       *)
(* ------------------------------------------------------------------------- *)

let (BEAL_PC_NORMAL_TAC:thm list->tactic) =
  fun ths (asl,w) ->
    let (norm,_,facts) as ctx = beal_pc_goal_ctx ths asl in
    let infer hd t =
      beal_pc_fuel := 2000;
      beal_pc_tinfer ctx (ref []) 12 hd t in
    let normal th =
      let c = concl th in
      let h,args = strip_comb c in
      let nm = if is_const h then fst(dest_const h) else "" in
      let use lemma tth =
        CONJUNCTS(CONV_RULE norm (MATCH_MP lemma (CONJ tth th))) in
      if nm = "beal_pc_world_sees" && length args = 3 then
        use BEAL_PC_READ_NORMAL_SEES (infer "beal_pc_read" (el 1 args))
      else if nm = "beal_pc_world_has" && length args = 3 then
        use BEAL_PC_PROBE_NORMAL_HAS (infer "beal_pc_probe" (el 1 args))
      else if length args >= 2 && beal_pc_is_probe_term(rator(rator c)) then
        (* the unfolded forms R W x and P W x *)
        let t = rator(rator c) in
        (try use BEAL_PC_READ_NORMAL (infer "beal_pc_read" t)
         with Failure _ -> use BEAL_PC_PROBE_NORMAL (infer "beal_pc_probe" t))
      else fail() in
    let news =
      itlist (fun th acc -> (try normal th with Failure _ -> []) @ acc)
             facts [] in
    let rec fresh l seen =
      match l with
        [] -> []
      | th::t -> if exists (fun s -> aconv (concl s) (concl th)) seen
                 then fresh t seen else th::fresh t (th::seen) in
    let news' = fresh news facts in
    if news = [] then failwith "BEAL_PC_NORMAL_TAC: nothing to normalize"
    else MAP_EVERY ASSUME_TAC news' (asl,w);;

(* ------------------------------------------------------------------------- *)
(* BEAL_PC_CONTEXT_TAC: the typing of every probe and reading that the goal  *)
(* or an assumption names (a free subterm of their type), with the typing of *)
(* its environments or groups, and the typing of every family of             *)
(* environments or groups that is named, as assumptions.                     *)
(* ------------------------------------------------------------------------- *)

let (BEAL_PC_CONTEXT_TAC:thm list->tactic) =
  let is_pr = beal_pc_is_probe_term in
  let family name =
    let c = mk_const(name,[]) in
    let dom = fst(dest_fun_ty(type_of c)) in
    (fun t -> can (type_match dom (type_of t)) []),(fun t -> mk_icomb(c,t)) in
  let is_envs,mk_envs = family "beal_pc_envs"
  and is_groups,mk_groups = family "beal_pc_groups" in
  fun ths (asl,w) ->
    let (norm,_,facts) as ctx = beal_pc_goal_ctx ths asl in
    let tms = w::map (fun (_,th) -> concl th) asl in
    let fvs = itlist (fun t l -> union (frees t) l) tms [] in
    let cands =
      itlist (fun tm l ->
        itlist (fun t l -> if exists (aconv t) l then l else t::l)
               (find_terms (fun t -> is_pr t && subset (frees t) fvs) tm) l)
        tms [] in
    let infer hd t =
      beal_pc_fuel := 2000;
      CONV_RULE norm (beal_pc_tinfer ctx (ref []) 12 hd t) in
    let typing t =
      try let th = infer "beal_pc_read" t in
          [th; MATCH_MP BEAL_PC_READ_ENVS th]
      with Failure _ ->
      try let th = infer "beal_pc_probe" t in
          [th; MATCH_MP BEAL_PC_PROBE_GROUPS th]
      with Failure _ -> [] in
    (* the families of environments and of groups that are named *)
    let fams =
      itlist (fun tm l ->
        itlist (fun t l -> if exists (aconv t) l then l else t::l)
               (find_terms (fun t -> (is_envs t || is_groups t) &&
                                     subset (frees t) fvs) tm) l)
        tms [] in
    let family_typing t =
      try beal_pc_fuel := 2000;
          [CONV_RULE norm
            (beal_pc_tprove ctx false (ref []) 12
               ((if is_envs t then mk_envs else mk_groups) t))]
      with Failure _ -> [] in
    let news = itlist (fun t acc -> typing t @ acc) cands [] @
               itlist (fun t acc -> family_typing t @ acc) fams [] in
    let rec fresh l seen =
      match l with
        [] -> []
      | th::t -> if exists (fun s -> aconv (concl s) (concl th)) seen
                 then fresh t seen else th::fresh t (th::seen) in
    if news = [] then failwith "BEAL_PC_CONTEXT_TAC: no probe or reading typed"
    else MAP_EVERY ASSUME_TAC (fresh news facts) (asl,w);;

(* ------------------------------------------------------------------------- *)
(* BEAL_PC_SEES_TAC.                                                         *)
(* ------------------------------------------------------------------------- *)

let (BEAL_PC_SEES_TAC:thm list->tactic) =
  let touched th =
    can (find_term (fun t ->
      is_const t &&
      (let n = fst(dest_const t) in
       n = "beal_pc_world_sees" || n = "beal_pc_world_has"))) (concl th) in
  let simp_asms ths : tactic =
    fun (asl,w) ->
      let news =
        mapfilter (fun (_,th) ->
          if not(touched th) then fail() else
          let others = filter (fun th' -> not(th' == th)) (map snd asl) in
          let eq = beal_pc_simp_conv ths others (concl th) in
          if rand(concl eq) = concl th then fail()
          else (th,EQ_MP eq th)) asl in
      MAP_EVERY (fun (old,nw) ->
        UNDISCH_THEN (concl old) (K ALL_TAC) THEN
        REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC nw) news (asl,w) in
  fun ths ->
    TRY(BEAL_PC_NORMAL_TAC ths) THEN simp_asms ths THEN BEAL_PC_SIMP_TAC ths;;

(* ------------------------------------------------------------------------- *)
(* BEAL_PC_MAP_TAC: goals beal_pc_world_typed L W si (\i w. t),              *)
(* beal_pc_world_at L W a (\i w. t), beal_pc_world_assigns L W B (\i w. t)   *)
(* and beal_pc_val D (\i w. t).                                              *)
(* ------------------------------------------------------------------------- *)

let (BEAL_PC_MAP_TAC:thm list->tactic) =
  let beta1 = RATOR_CONV BETA_CONV THENC BETA_CONV in
  let beta2 =
    RATOR_CONV(RATOR_CONV BETA_CONV) THENC RATOR_CONV BETA_CONV THENC
    BETA_CONV in
  let reduce cnv = CONV_RULE(RAND_CONV(RAND_CONV(ABS_CONV(ABS_CONV cnv)))) in
  fun ths (asl,w0) ->
    let (norm,tab,facts) = beal_pc_goal_ctx ths asl in
    let eq = norm w0 in
    let w = rand(concl eq) in
    let hop,args = strip_comb w in
    let nm = fst(dest_const hop) in
    let pre = butlast args and v = last args in
    (* a value x that is no abstraction is taken as \i w. x i w *)
    let iv,wv,t =
      try let iv,b1 = dest_abs v in
          let wv,t = dest_abs b1 in iv,wv,t
      with Failure _ ->
          let ity,r = dest_fun_ty(type_of v) in
          let iv = genvar ity and wv = genvar(fst(dest_fun_ty r)) in
          iv,wv,list_mk_comb(v,[iv;wv]) in
    (* x i w, reduced when x is itself \i w. .. *)
    let app x =
      let tm = list_mk_comb(x,[iv;wv]) in
      try rand(concl((RATOR_CONV BETA_CONV THENC BETA_CONV) tm))
      with Failure _ -> tm in
    let occurs x = try free_in (app x) t with Failure _ -> false in
    (* the facts name p1 .. pk x whose first n arguments are those of the    *)
    (* goal and whose x i w occurs in t                                      *)
    let sources name n =
      filter (fun th ->
        let h',args' = strip_comb(concl th) in
        is_const h' && fst(dest_const h') = name &&
        length args' > n && length pre >= n &&
        forall2 aconv (fst(chop_list n args')) (fst(chop_list n pre)) &&
        occurs(last args')) facts in
    let abstract xs =
      let ys = map (fun x -> genvar(type_of(app x))) xs in
      let t' = subst (map2 (fun y x -> (y,app x)) ys xs) t in
      if vfree_in wv t' then failwith "BEAL_PC_MAP_TAC: not a map" else
      list_mk_abs(iv::ys,t') in
    let fin th = CONV_RULE(RAND_CONV norm) th in
    let map1 lemma tms x =
      fin(reduce beta1 (ISPECL (tms @ [x; abstract [x]]) lemma))
    and map2' lemma tms x y =
      fin(reduce beta2 (ISPECL (tms @ [x; y; abstract [x;y]]) lemma)) in
    let extra,rule =
      if nm = "beal_pc_world_typed" then
        (match sources nm 3 with
           [s1] -> ([],map1 BEAL_PC_WORLD_TYPED_MAP pre (rand(concl s1)))
         | s1::s2::_ ->
             ([],map2' BEAL_PC_WORLD_TYPED_MAP2 pre (rand(concl s1))
                                                   (rand(concl s2)))
         | [] ->
             let s = hd(sources "beal_pc_world_assigns" 2) in
             ([],map1 BEAL_PC_WORLD_ASSIGNS_TYPED
                      (fst(chop_list 2 pre) @ [lhand(concl s); last pre])
                      (rand(concl s))))
      else if nm = "beal_pc_world_at" then
        (match sources nm 3 with
           [s1] -> ([],map1 BEAL_PC_WORLD_AT_MAP pre (rand(concl s1)))
         | s1::s2::_ ->
             ([],map2' BEAL_PC_WORLD_AT_MAP2 pre (rand(concl s1))
                                                (rand(concl s2)))
         | [] ->
             let s = hd(sources "beal_pc_world_assigns" 2) in
             ([MATCH_MP BEAL_PC_WORLD_ASSIGNS_ZERO s],
              map1 BEAL_PC_WORLD_AT_MAP pre (rand(concl s))))
      else if nm = "beal_pc_val" then
        (let s = hd(sources nm 0) in
         ([],map1 BEAL_PC_VAL_MAP [lhand(concl s); hd pre] (rand(concl s))))
      else if nm = "beal_pc_world_assigns" then
        (let s = hd(sources nm 2) in
         ([],map1 BEAL_PC_WORLD_ASSIGNS_MAP
                  (fst(chop_list 2 pre) @ [lhand(concl s); last pre])
                  (rand(concl s))))
      else failwith "BEAL_PC_MAP_TAC" in
    let res = ref [] in
    let hth = beal_pc_tprove (norm,tab,extra @ facts) true res 12
                             (lhand(concl rule)) in
    let th =
      EQ_MP (SYM eq) (EQ_MP (ALPHA (rand(concl rule)) w) (MP rule hth)) in
    BEAL_PC_RESIDUE_TAC th (!res) (asl,w0);;

(* ------------------------------------------------------------------------- *)
(* BEAL_PC_APPLY_TAC.                                                        *)
(* ------------------------------------------------------------------------- *)

let (BEAL_PC_APPLY_TAC:thm list->thm->tactic) =
  let rec assume_conj tm =
    if is_conj tm then CONJ (assume_conj(lhand tm)) (assume_conj(rand tm))
    else ASSUME tm in
  fun ths rule (asl,w) ->
    let (norm,tab,facts) as ctx = beal_pc_goal_ctx ths asl in
    let vs,_ = strip_forall(concl rule) in
    let gvs = map (genvar o type_of) vs in
    let names = map (fst o dest_var) gvs in
    let isev v = mem (fst(dest_var v)) names in
    let inferable h = beal_pc_inferable isev h in
    let rec resolve ith proved =
      let ith = CONV_RULE (LAND_CONV norm) ith in
      let hs = conjuncts(lhand(concl ith)) in
      try
        let h,hth =
          tryfind (fun h ->
            if not(inferable h) then fail() else
            (h,CONV_RULE norm
                (beal_pc_tinfer ctx (ref []) 12 (beal_pc_head h) (rand h))))
            hs in
        let i = term_match (filter (fun v -> not(isev v)) (frees h)) h
                           (concl hth) in
        resolve (INSTANTIATE i ith) (hth::proved)
      with Failure _ -> ith,proved in
    let ith,proved = resolve (PART_MATCH rand (SPECL gvs rule) w) [] in
    let ctx' = norm,tab,proved @ facts in
    let prove_hyp h =
      if exists isev (frees h) then (assume_conj h,conjuncts h) else
      let res = ref [] in
      let th = beal_pc_tprove ctx' true res 12 h in
      (th,!res) in
    let pairs = map prove_hyp (conjuncts(lhand(concl ith))) in
    let th2 = MP ith (end_itlist CONJ (map fst pairs)) in
    let rems = itlist (fun (_,rs) acc -> union' aconv rs acc) pairs [] in
    if rems = [] then ACCEPT_TAC th2 (asl,w) else
    let c = list_mk_conj rems in
    let th3 = DISCH c (itlist PROVE_HYP (CONJUNCTS(ASSUME c)) th2) in
    let evs = filter isev (frees c) in
    let avoid = itlist (fun (_,a) l -> union (frees(concl a)) l) asl
                       (union (frees w) (frees c)) in
    let nice,_ =
      itlist (fun ev (l,av) ->
                let nm =
                  fst(dest_var(el (index (fst(dest_var ev)) names) vs)) in
                let v = variant av (mk_var(nm,type_of ev)) in
                (v::l,v::av)) evs ([],avoid) in
    let th4 = GENL nice (INST (zip nice evs) th3) in
    MATCH_MP_TAC th4 (asl,w);;
