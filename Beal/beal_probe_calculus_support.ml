(* ========================================================================= *)
(* SUPPORT FILE of the probe calculus: tactics for the internal model        *)
(* (Beal/beal_probe_calculus_*.ml).                                          *)
(*                                                                           *)
(*   BEAL_PCI_EVENTUALLY_TAC                                                 *)
(*       moves every assumption eventually p u to the goal eventually q u    *)
(*       and reduces to the pointwise implication.                           *)
(*   BEAL_PC_FACTS_TAC rules                                                 *)
(*       adds to the assumptions what the validity assumptions give: rules   *)
(*       are theorems "validity ==> conjunction of facts"                    *)
(*       (BEAL_PCI_CTX_FACTS, BEAL_PCI_RAW_FACTS, ...).                      *)
(*       Beal/beal_probe_calculus_raw_probes.ml defines BEAL_PCI_FACTS_TAC,  *)
(*       this tactic with the rules for series, families of groups, contexts *)
(*       and raw probes.                                                     *)
(*   BEAL_PC_TYPING_TAC ths                                                  *)
(*       TERMINAL. Typing side conditions by backchaining with               *)
(*       BEAL_PC_TYPING_RULES and the assumptions: t IN S (t from ixpair,    *)
(*       ixfst, ixsnd, ixapp, ixfun, ixunit, group operations, typed maps; S *)
(*       from ixprod, ixpi, {ixunit}, carriers); !y. y IN Y ==> f y IN X     *)
(*       (the bound variable is taken apart along the products of Y); FINITE *)
(*       S and ~(S = {}); beal_cone_body L X b for b from comap, add, zero,  *)
(*       shift, sum of bodies of the assumptions; agreement of maps !y. y IN *)
(*       Y ==> f y = g y; conjunctions of these.                             *)
(*   BEAL_PC_BODY_TAC ths                                                    *)
(*       TERMINAL. An equation E1 = E2 of body expressions on a coded        *)
(*       carrier, built from bodies of the assumptions by                    *)
(*       beal_cone_body_comap, _add, _zero: normal form "sum of pullbacks of *)
(*       atoms" (comap of comap, comap of add, comap of zero, comap along    *)
(*       the identity), sums compared up to associativity and commutativity, *)
(*       pullbacks compared up to agreement of the maps on the carrier;      *)
(*       every side condition by the prover of BEAL_PC_TYPING_TAC.           *)
(*                                                                           *)
(* In both, the theorems ths that are equations are rewrite rules            *)
(* (definitions of explicit maps as beal_pci_swap3; unfolding clauses), the  *)
(* others further backchaining rules.                                        *)
(* HOW TO USE. (1) Bring the validity assumptions to facts:                  *)
(* BEAL_PCI_FACTS_TAC (after STRIP_TAC). (2) Unfold constructed contexts and *)
(* raw probes with the UNFOLDING CLAUSES, never with the definitions:        *)
(* BEAL_PCI_CTX_PROD_CLAUSES, _CTX_MORE_CLAUSES, _CTX_SHIFT_CLAUSES,         *)
(* BEAL_PCI_RAW_SEED_CLAUSES, BEAL_PCI_CTX_ATT_CLAUSES,                      *)
(* BEAL_PCI_RAW_PACK_CLAUSES (Beal/beal_probe_calculus_raw_probes.ml);       *)
(* BEAL_PCI_PROJ_FRESH_CLAUSES                                               *)
(* (Beal/beal_probe_calculus_saturation_samples.ml);                         *)
(* BEAL_PCI_EDGE_TARGET_CLAUSES,                                             *)
(* BEAL_PCI_CHART_CAR_CTX (Beal/beal_probe_calculus_saturation_chart.ml);    *)
(* BEAL_PCI_RAW_OF_BODY_CLAUSES, _RAW_SHIFT_CLAUSES,                         *)
(* _RAW_PROD_CLAUSES, _RAW_PI_CLAUSES                                        *)
(* (Beal/beal_probe_calculus_constructors.ml); the projections stay          *)
(* folded (beal_pci_ctx_body G, never SND G). (3) Reduce to one index        *)
(* (BEAL_PCI_EVENTUALLY_TAC or ALWAYS_EVENTUALLY, X_GEN_TAC, REWRITE_TAC[]), *)
(* give witnesses, and close the body equations by BEAL_PC_BODY_TAC[..] and  *)
(* the typing goals by BEAL_PC_TYPING_TAC[..]. Examples: the proofs of       *)
(* BEAL_PCI_CTX_EXT_REFL, _CTX_PROD_EXT_LEFT, _CTX_PROD_EXT_RIGHT,           *)
(* _CTX_ISO_SWAP, _CTX_MORE_EXT in Beal/beal_probe_calculus_context.ml.      *)
(* LIMITS (what the tactics do not do). The body tactic knows comap, add,    *)
(* zero; a shift, a tap or a finite sum inside an expression is an atom for  *)
(* it (use BEAL_CONE_BODY_ADD_SHIFT, _COMAP_SHIFT, _COMAP_SUM, _COMAP_TAP by *)
(* hand first); it proves equations only (no SUBSET, no frame bounds). The   *)
(* prover takes variables apart along ixprod only; a variable in an ixpi     *)
(* carrier stays whole and is used through ixapp (a FINITE assumption for    *)
(* the index set is needed); maps into a product are closed under ixfst,     *)
(* ixsnd by forward reasoning on the assumptions. Carriers must be           *)
(* syntactically in normal form: the clauses above and                       *)
(* BEAL_PC_CARRIER_CLAUSES do it for products; the carriers of               *)
(* beal_ix_pi_group and beal_cone_env_pi need FINITE J and are not           *)
(* rewritten. Depth of backchaining: 14.                                     *)
(* Inputs: Beal/beal_cone_body.ml (the laws of comap, add, zero used by the  *)
(* tactics: BEAL_CONE_BODY_ADD, _ZERO, _COMAP, _COMAP_ADD, _COMAP_COMAP,     *)
(* _COMAP_ZERO, _COMAP_ID, _ADD_ASSOC, _ADD_SYM, _ADD_LZERO, _ADD_RZERO,     *)
(* _SUM, _MAP), Beal/beal_cone_support_congr.ml                              *)
(* (BEAL_CONE_BODY_COMAP_CONGR), Beal/beal_cone_environment.ml,              *)
(* Beal/beal_lib_ix.ml (carriers), Tensor/tr_basic.ml (in the prelude). No   *)
(* probe file: the tactics are below the model. Used in                      *)
(* Beal/beal_probe_calculus_raw_probes.ml and through it in every file of    *)
(* the internal model.                                                       *)
(* Lemmas of the tactics: BEAL_PC_CARRIER_CLAUSES,                           *)
(* BEAL_PC_TYPING_RULES, BEAL_PC_BODY_ADD_LCOMM. Arithmetic priority: real.  *)
(* ========================================================================= *)
type_invention_error := false;;
needs "Beal/pbeal_prelude.ml";;
needs "Beal/beal_prelude.ml";;
needs "Beal/beal_cone_body.ml";;
needs "Beal/beal_cone_support_congr.ml";;
needs "Beal/beal_cone_environment.ml";;
needs "Beal/beal_lib_ix.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* Move every assumption eventually p u to the goal eventually q u and       *)
(* reduce to the pointwise implication.                                      *)
(* ------------------------------------------------------------------------- *)

let BEAL_PCI_EVENTUALLY_TAC : tactic =
  let is_ev tm =
    try fst(dest_const(fst(strip_comb tm))) = "eventually"
    with Failure _ -> false in
  REPEAT(FIRST_X_ASSUM(MP_TAC o check (is_ev o concl))) THEN
  REWRITE_TAC[IMP_IMP; GSYM EVENTUALLY_AND] THEN
  MATCH_MP_TAC(REWRITE_RULE[IMP_CONJ] EVENTUALLY_MONO) THEN REWRITE_TAC[];;

(* ------------------------------------------------------------------------- *)
(* Lemmas of the tactics.                                                    *)
(* ------------------------------------------------------------------------- *)

(* The carriers of the groups and environments on coded products and units   *)
let BEAL_PC_CARRIER_CLAUSES = prove
 (`(!G H. group_carrier (beal_ix_prod_group G H) =
          ixprod (group_carrier G) (group_carrier H)) /\
   group_carrier beal_ix_unit_group = {ixunit} /\
   (!A B. beal_cone_env_carrier (beal_cone_env_prod A B) =
          ixprod (beal_cone_env_carrier A) (beal_cone_env_carrier B)) /\
   (!si X. beal_cone_env_carrier (beal_cone_env_atom si X) = X)`,
  REWRITE_TAC[BEAL_IX_PROD_GROUP; BEAL_IX_UNIT_GROUP; BEAL_CONE_ENV_PROD;
              BEAL_CONE_ENV_ATOM]);;

(* The typing rules: backchaining rules of BEAL_PC_TYPING_TAC *)
let BEAL_PC_TYPING_RULES = prove
 (`(!G:(idx)group. group_id G IN group_carrier G) /\
   (!(G:(idx)group) x.
        x IN group_carrier G ==> group_inv G x IN group_carrier G) /\
   (!(G:(idx)group) x y.
        x IN group_carrier G /\ y IN group_carrier G
        ==> group_mul G x y IN group_carrier G) /\
   (!X Y. FINITE X /\ FINITE Y ==> FINITE (ixprod X Y)) /\
   (!X Y. ~(X = {}) /\ ~(Y = {}) ==> ~(ixprod X Y = {})) /\
   (!(J:K->bool) A.
        FINITE J /\ (!i. i IN J ==> FINITE (A i)) ==> FINITE (ixpi J A)) /\
   (!(J:K->bool) A. (!i. i IN J ==> ~(A i = {})) ==> ~(ixpi J A = {})) /\
   (!(J:K->bool) A g.
        FINITE J /\ (!i. i IN J ==> g i IN A i) ==> ixfun J g IN ixpi J A) /\
   (!a:idx. FINITE {a}) /\ (!a:idx. ~({a} = {})) /\
   (!G:(idx)group. ~(group_carrier G = {})) /\
   (!(L:beal_pm) X. beal_cone_price_model L
                    ==> beal_cone_body L X (beal_cone_body_zero L X)) /\
   (!(L:beal_pm) X b c.
        beal_cone_price_model L /\ beal_cone_body L X b /\ beal_cone_body L X c
        ==> beal_cone_body L X (beal_cone_body_add L X b c)) /\
   (!(L:beal_pm) X Y b f.
        beal_cone_price_model L /\ beal_cone_body L X b /\
        (!y. y IN Y ==> f y IN X)
        ==> beal_cone_body L Y (beal_cone_body_comap L X Y b f)) /\
   (!(L:beal_pm) X b a.
        beal_cone_price_model L /\ beal_cone_body L X b
        ==> beal_cone_body L X (beal_cone_body_shift L X b a)) /\
   (!(L:beal_pm) X (J:K->bool) b.
        beal_cone_price_model L /\ FINITE J /\
        (!j. j IN J ==> beal_cone_body L X (b j))
        ==> beal_cone_body L X (beal_cone_body_sum L X J b))`,
  REWRITE_TAC[GROUP_ID; GROUP_INV; GROUP_MUL; TR_BASIC_FINITE_IXPROD;
              TR_BASIC_FINITE_IXPI; FINITE_SING; NOT_INSERT_EMPTY;
              GROUP_CARRIER_NONEMPTY; TR_BASIC_IXPROD_EQ_EMPTY;
              DE_MORGAN_THM; BEAL_CONE_BODY_ADD; BEAL_CONE_BODY_COMAP;
              BEAL_CONE_BODY_SUM] THEN
  ASM_SMT_TAC[TR_BASIC_IXFUN_IN_IXPI; BEAL_CONE_BODY_ZERO; beal_cone_body_shift;
    BEAL_CONE_BODY_MAP; TR_BASIC_IXPI_EQ_EMPTY]);;

(* Left commutativity of the sum of bodies *)
let BEAL_PC_BODY_ADD_LCOMM = prove
 (`!(L:beal_pm) X a b c.
        beal_cone_price_model L /\ beal_cone_body L X a /\
        beal_cone_body L X b /\ beal_cone_body L X c
        ==> beal_cone_body_add L X a (beal_cone_body_add L X b c) =
            beal_cone_body_add L X b (beal_cone_body_add L X a c)`,
  ASM_SMT_TAC[BEAL_CONE_BODY_ADD_ASSOC; BEAL_CONE_BODY_ADD_SYM]);;

(* ------------------------------------------------------------------------- *)
(* BEAL_PC_FACTS_TAC rules: for every assumption that matches the antecedent *)
(* of one of the rules (theorems "validity ==> facts", as                    *)
(* BEAL_PCI_CTX_FACTS, BEAL_PCI_RAW_FACTS), add the conjuncts of the         *)
(* consequent to the assumptions (the validity assumption stays).            *)
(* ------------------------------------------------------------------------- *)

let (BEAL_PC_FACTS_TAC : thm list -> tactic) = fun rules (asl,w as gl) ->
  let facts = flat (map (fun (_,th) -> flat (map (fun r ->
       try CONJUNCTS (MATCH_MP r th) with Failure _ -> []) rules)) asl) in
  let rec add known l =
    match l with
      [] -> []
    | th::t -> if exists (aconv (concl th)) known then add known t
               else th :: add (concl th :: known) t in
  MAP_EVERY ASSUME_TAC (add (map (concl o snd) asl) facts) gl;;

(* ------------------------------------------------------------------------- *)
(* BEAL_PC_TYPING_TAC ths: a terminal tactic for the typing side conditions  *)
(* of the context algebra, by backchaining with a fixed set of rules         *)
(* (BEAL_PC_TYPING_RULES), the assumptions and the theorems ths:             *)
(*   membership    t IN S, for t built from ixpair, ixfst, ixsnd, ixapp,     *)
(*                 ixfun, ixunit, group operations, typed maps, and S built  *)
(*                 from ixprod, ixpi, {ixunit}, carriers of groups and       *)
(*                 environments;                                             *)
(*   typing        !y. y IN Y ==> f y IN X (the bound variable is taken      *)
(*                 apart along the products of Y);                           *)
(*   carriers      FINITE S, ~(S = {}) for such S;                           *)
(*   bodies        beal_cone_body L X b for b built from comap, add, zero,   *)
(*                 shift, sum and bodies of the assumptions;                 *)
(*   agreement     !y. y IN Y ==> f y = g y for maps given by such terms;    *)
(* and conjunctions of these. The theorems ths that are equations are used   *)
(* as rewrite rules (definitions of explicit maps as beal_pci_swap3,         *)
(* unfolding clauses), the others as further backchaining rules.             *)
(* ------------------------------------------------------------------------- *)

let beal_pc_is_rewrite th =
  let rec body tm =
    if is_forall tm then body (snd(dest_forall tm))
    else if is_imp tm then body (rand tm)
    else if is_conj tm then body (lhand tm) else tm in
  is_eq (body (concl th));;

let beal_pc_is_const name tm =
  is_const tm && fst(dest_const tm) = name;;

(* Take a membership hypothesis v IN S of a VARIABLE v apart: in a product v *)
(* becomes a pair of new variables, in a singleton it becomes the element.   *)
let rec (BEAL_PC_INTRO_MEM_TAC : thm_tactic) = fun th (asl,w as gl) ->
  let tm = concl th in
  if is_conj tm then CONJUNCTS_THEN BEAL_PC_INTRO_MEM_TAC th gl else
  match tm with
    Comb(Comb(Const("IN",_),v),s) when is_var v ->
     (match strip_comb s with
        (h,[_;_]) when beal_pc_is_const "ixprod" h ->
          let avoid = itlist (union o frees o concl o snd) asl
                             (union (frees w) (frees tm)) in
          let n,ty = dest_var v in
          let v1 = variant avoid (mk_var(n^"1",ty)) in
          let v2 = variant (v1::avoid) (mk_var(n^"2",ty)) in
          let th' = GEN_REWRITE_RULE I [TR_BASIC_IN_IXPROD] th in
          X_CHOOSE_THEN v1 (X_CHOOSE_THEN v2 (fun th2 ->
            let t1 = CONJUNCT1 th2 and t2 = CONJUNCT1(CONJUNCT2 th2)
            and t3 = CONJUNCT2(CONJUNCT2 th2) in
            SUBST_ALL_TAC t3 THEN BEAL_PC_INTRO_MEM_TAC t1 THEN
            BEAL_PC_INTRO_MEM_TAC t2)) th' gl
      | (h,[_;e]) when beal_pc_is_const "INSERT" h &&
                       beal_pc_is_const "EMPTY" e ->
          SUBST_ALL_TAC (GEN_REWRITE_RULE I [IN_SING] th) gl
      | _ -> ASSUME_TAC th gl)
  | _ -> ASSUME_TAC th gl;;

(* Forward closure of a typing assumption "... ==> t IN ixprod A B" (t not a *)
(* variable) under the projections                                           *)
let beal_pc_saturate =
  let split th =
    let vs,bod = strip_forall(concl th) in
    let th0 = SPECL vs th in
    if is_imp bod then
      let h = lhand bod in
      map (fun c -> GENL vs (DISCH h c)) (CONJUNCTS (UNDISCH th0))
    else map (GENL vs) (CONJUNCTS th0) in
  let rec sat d th =
    if d = 0 then [] else
    let vs,bod = strip_forall(concl th) in
    let c = if is_imp bod then rand bod else bod in
    match c with
      Comb(Comb(Const("IN",_),t),s) when not (is_var t) ->
       (match strip_comb s with
          (h,[_;_]) when beal_pc_is_const "ixprod" h ->
            let conv = if is_imp bod then RAND_CONV else I in
            let th1 = CONV_RULE (funpow (length vs) BINDER_CONV
                        (conv
                         (GEN_REWRITE_CONV I
                          [RH_PRICE_JOINT_SPLIT_IN_IXPROD])))
                        th in
            let ths = split th1 in
            ths @ flat (map (sat (d - 1)) ths)
        | _ -> [])
    | _ -> [] in
  fun th -> try sat 3 th with Failure _ -> [];;

(* Preparation: the carriers in normal form, variables of products taken     *)
(* apart, typing assumptions closed under projections                        *)
let (BEAL_PC_PREP_TAC : thm list -> tactic) = fun rw ->
  let destructible tm =
    match tm with
      Comb(Comb(Const("IN",_),v),s) when is_var v ->
       (match strip_comb s with
          (h,[_;_]) when beal_pc_is_const "ixprod" h -> true
        | (h,[_;e]) when beal_pc_is_const "INSERT" h &&
                         beal_pc_is_const "EMPTY" e -> true
        | _ -> false)
    | _ -> false in
  RULE_ASSUM_TAC(REWRITE_RULE (BEAL_PC_CARRIER_CLAUSES :: rw)) THEN
  REWRITE_TAC (BEAL_PC_CARRIER_CLAUSES :: TR_BASIC_IXPAIR :: rw) THEN
  REPEAT(FIRST_X_ASSUM(fun th ->
    if destructible (concl th) then BEAL_PC_INTRO_MEM_TAC th
    else failwith "BEAL_PC_PREP_TAC")) THEN
  (fun (asl,w as gl) ->
     MAP_EVERY ASSUME_TAC (flat (map (beal_pc_saturate o snd) asl)) gl);;

(* The backchaining prover (no preparation; depth bound n) *)
let (BEAL_PC_SOLVE_TAC : thm list -> thm list -> tactic) = fun rw bc ->
  let rules = bc @ CONJUNCTS BEAL_PC_TYPING_RULES in
  let is_rule th = is_imp (snd(strip_forall(concl th))) in
  let mp_tacs = map MATCH_MP_TAC (filter is_rule rules)
  and acc_tacs = map MATCH_ACCEPT_TAC (filter (not o is_rule) rules) in
  let norm_ths = BEAL_PC_CARRIER_CLAUSES :: TR_BASIC_IXPAIR :: rw in
  let simp_ths = rw @ [TR_BASIC_IXPAIR; TR_BASIC_IXAPP_IXFUN;
                       BEAL_PC_CARRIER_CLAUSES] in
  let rec SOLVE n (asl,w as gl) =
    if n <= 0 then failwith "BEAL_PC_SOLVE_TAC: depth" else
    if w = `T` then ACCEPT_TAC TRUTH gl
    else if is_conj w then (CONJ_TAC THEN SOLVE n) gl
    else if is_forall w then (GEN_TAC THEN SOLVE n) gl
    else if is_imp w then
      (DISCH_THEN BEAL_PC_INTRO_MEM_TAC THEN REWRITE_TAC norm_ths THEN
       SOLVE n) gl
    else ATOM n gl
  and IXAPP n (asl,w as gl) =
    match w with
      Comb(Comb(Const("IN",_),t),s) ->
       (match strip_comb t with
          (h,[jset;x;j]) when beal_pc_is_const "ixapp" h ->
            let v = genvar (type_of j) in
            let a = mk_abs(v,subst [v,j] s) in
            let th = ISPECL [jset;a;x;j] TR_BASIC_IXAPP_IN_IXPI in
            let th' = CONV_RULE (RAND_CONV (RAND_CONV BETA_CONV)) th in
            (MATCH_MP_TAC th' THEN SOLVE (n - 1)) gl
        | _ -> failwith "IXAPP")
    | _ -> failwith "IXAPP"
  and ATOM n (asl,w as gl) =
    (FIRST_ASSUM MATCH_ACCEPT_TAC ORELSE
     (if is_eq w
      then REFL_TAC ORELSE (ASM_SIMP_TAC simp_ths THEN NO_TAC)
      else NO_TAC) ORELSE
     (GEN_REWRITE_TAC I [TR_BASIC_IXPAIR_IN_IXPROD] THEN SOLVE n) ORELSE
     (GEN_REWRITE_TAC I [IN_SING] THEN
      (REFL_TAC ORELSE (ASM_SIMP_TAC simp_ths THEN NO_TAC))) ORELSE
     IXAPP n ORELSE FIRST acc_tacs ORELSE
     FIRST (map (fun t -> t THEN BETA_TAC THEN SOLVE (n - 1)) mp_tacs) ORELSE
     FIRST_ASSUM(fun th -> MATCH_MP_TAC th THEN BETA_TAC THEN
                           SOLVE (n - 1))) gl in
  SOLVE 14;;

let (BEAL_PC_TYPING_TAC : thm list -> tactic) = fun ths ->
  let rw,bc = partition beal_pc_is_rewrite ths in
  BEAL_PC_PREP_TAC rw THEN BEAL_PC_SOLVE_TAC rw bc;;

(* ------------------------------------------------------------------------- *)
(* BEAL_PC_BODY_TAC ths: a terminal tactic for an equation E1 = E2 of body   *)
(* expressions on a coded carrier, built from bodies of the assumptions by   *)
(* beal_cone_body_comap, beal_cone_body_add, beal_cone_body_zero. Both sides *)
(* are brought to the normal form "sum of pullbacks of atoms" (comap of      *)
(* comap, comap of add, comap of zero, comap along the identity) and the     *)
(* sums are compared up to associativity and commutativity; two pullbacks of *)
(* the same atom are equal when their maps AGREE ON THE CARRIER              *)
(* (BEAL_CONE_BODY_COMAP_CONGR). Every side condition (map into the carrier, *)
(* body on the carrier, price model, agreement of maps) is proved from the   *)
(* assumptions by the prover of BEAL_PC_TYPING_TAC. The theorems ths are     *)
(* used as in BEAL_PC_TYPING_TAC.                                            *)
(* ------------------------------------------------------------------------- *)

let beal_pc_dest_op name n tm =
  let h,args = strip_comb tm in
  if beal_pc_is_const name h && length args = n then args
  else failwith "beal_pc_dest_op";;

let beal_pc_prove (asl:(string * thm) list) (tac:tactic) (tm:term) : thm =
  let (_,gls,just) =
    try tac (asl,tm)
    with Failure s ->
      failwith ("BEAL_PC: cannot prove " ^ string_of_term tm ^ " (" ^ s ^ ")") in
  if gls = [] then just null_inst []
  else failwith ("BEAL_PC: cannot prove " ^ string_of_term tm);;

let (BEAL_PC_BODY_TAC : thm list -> tactic) =
  let is_add = can (beal_pc_dest_op "beal_cone_body_add" 4)
  and is_zero = can (beal_pc_dest_op "beal_cone_body_zero" 2)
  and is_comap = can (beal_pc_dest_op "beal_cone_body_comap" 5) in
  let mk_add m y b c = list_mk_icomb "beal_cone_body_add" [m;y;b;c]
  and mk_zero m y = list_mk_icomb "beal_cone_body_zero" [m;y] in
  let rec fold m y l =
    match l with
      [] -> mk_zero m y
    | [s] -> s
    | s::t -> mk_add m y s (fold m y t) in
  let app prover lemma args =
    let th = ISPECL args lemma in
    MP th (end_itlist CONJ (map prover (conjuncts (lhand(concl th))))) in
  (* |- add (fold l1) (fold l2) = fold (l1 @ l2) *)
  let rec append_thm prover m y l1 l2 =
    match (l1,l2) with
      ([],_) -> app prover BEAL_CONE_BODY_ADD_LZERO [m;y;fold m y l2]
    | (_,[]) -> app prover BEAL_CONE_BODY_ADD_RZERO [m;y;fold m y l1]
    | ([s],_) -> REFL (mk_add m y s (fold m y l2))
    | (s::t,_) ->
        let th0 = app prover BEAL_CONE_BODY_ADD_ASSOC
                    [m;y;s;fold m y t;fold m y l2] in
        TRANS th0 (AP_TERM (rator(rand(concl th0)))
                           (append_thm prover m y t l2)) in
  (* |- fold l = add s_k (fold (l without its k-th element)), length l >= 2 *)
  let rec pull_thm prover m y l k =
    if k = 0 then REFL (fold m y l) else
    match l with
      [a;b] -> app prover BEAL_CONE_BODY_ADD_SYM [m;y;a;b]
    | a::t ->
        let th1 = pull_thm prover m y t (k - 1) in
        let sk = el (k - 1) t in
        let t' = fst(chop_list (k - 1) t) @ tl(snd(chop_list (k - 1) t)) in
        let th2 = AP_TERM (rator(fold m y l)) th1 in
        TRANS th2 (app prover BEAL_PC_BODY_ADD_LCOMM [m;y;a;sk;fold m y t'])
    | _ -> failwith "pull_thm" in
  (* two pullbacks of the same atom along maps that agree on the carrier *)
  let summand_eq prover s1 s2 =
    if aconv s1 s2 then REFL s1 else
    match (beal_pc_dest_op "beal_cone_body_comap" 5 s1,
           beal_pc_dest_op "beal_cone_body_comap" 5 s2) with
      ([m;x1;y;b1;h1],[_;x2;_;b2;h2]) when aconv x1 x2 && aconv b1 b2 ->
         app prover BEAL_CONE_BODY_COMAP_CONGR [m;x1;y;b1;h1;h2]
    | _ -> failwith "summand_eq" in
  let rec eq_lists prover m y l1 l2 =
    match (l1,l2) with
      ([],[]) -> REFL (mk_zero m y)
    | ([s],[s']) -> summand_eq prover s s'
    | (s::t,_::_::_) when not (t = []) ->
        let rec find k =
          if k >= length l2 then
            failwith ("BEAL_PC_BODY_TAC: no partner for " ^ string_of_term s)
          else try (k,summand_eq prover s (el k l2))
               with Failure _ -> find (k + 1) in
        let k,ths = find 0 in
        let l2' = fst(chop_list k l2) @ tl(snd(chop_list k l2)) in
        let thp = pull_thm prover m y l2 k in
        let tht = eq_lists prover m y t l2' in
        let th = MK_COMB(AP_TERM (rator(rator(fold m y l1))) ths,tht) in
        TRANS th (SYM thp)
    | _ -> failwith "BEAL_PC_BODY_TAC: different numbers of summands" in
  (* the normal form: a list of pullbacks comap m x y b h of atoms b *)
  let rec norm prover mapconv m y e =
    if is_add e then
      (match snd(strip_comb e) with
         [_;_;b;c] ->
           let l1,th1 = norm prover mapconv m y b
           and l2,th2 = norm prover mapconv m y c in
           let th = MK_COMB(AP_TERM (rator(rator e)) th1,th2) in
           l1 @ l2,TRANS th (append_thm prover m y l1 l2)
       | _ -> failwith "norm")
    else if is_zero e then [],REFL e
    else if is_comap e then
      (match snd(strip_comb e) with
         [_;x;_;b;f] ->
           let l,th = norm prover mapconv m x b in
           let th1 = AP_THM (AP_TERM (rator(rator e)) th) f in
           let l',th2 = push prover mapconv m x y l f in
           l',TRANS th1 th2
       | _ -> failwith "norm")
    else
      let th = app prover BEAL_CONE_BODY_COMAP_ID [m;y;e] in
      [lhand(concl th)],SYM th
  (* |- comap m x y (fold m x l) f = fold m y l' *)
  and push prover mapconv m x y l f =
    match l with
      [] -> [],app prover BEAL_CONE_BODY_COMAP_ZERO [m;x;y;f]
    | [s] -> let s',th = push1 prover mapconv m x y s f in [s'],th
    | s::t ->
        let th0 = app prover BEAL_CONE_BODY_COMAP_ADD
                    [m;x;y;s;fold m x t;f] in
        let s',th1 = push1 prover mapconv m x y s f
        and t',th2 = push prover mapconv m x y t f in
        s'::t',
        TRANS th0 (MK_COMB(AP_TERM (rator(rator(rand(concl th0)))) th1,th2))
  and push1 prover mapconv m x y s f =
    match snd(strip_comb s) with
      [_;x0;_;b;g] ->
        let th = app prover BEAL_CONE_BODY_COMAP_COMAP [m;x0;x;y;b;g;f] in
        let th' = CONV_RULE (RAND_CONV (RAND_CONV mapconv)) th in
        rand(concl th'),th'
    | _ -> failwith "push1" in
  fun ths ->
    let rw,bc = partition beal_pc_is_rewrite ths in
    REWRITE_TAC rw THEN BEAL_PC_PREP_TAC rw THEN
    (fun (asl,w as gl) ->
       let l,r = dest_eq w in
       let m,y =
         let pick tm =
           match snd(strip_comb tm) with
             [m;y;_;_] when is_add tm -> m,y
           | [m;_;y;_;_] when is_comap tm -> m,y
           | [m;y] when is_zero tm -> m,y
           | _ -> failwith "BEAL_PC_BODY_TAC: not a body expression" in
         try pick l with Failure _ -> pick r in
       let memo = ref ([]:thm list) in
       let prover tm =
         try find (fun th -> aconv (concl th) tm) (!memo)
         with Failure _ ->
           let th = beal_pc_prove asl (BEAL_PC_SOLVE_TAC rw bc) tm in
           (memo := th :: !memo; th) in
       let mapconv = REWRITE_CONV (TR_BASIC_IXPAIR :: rw) in
       let l1,th1 = norm prover mapconv m y l
       and l2,th2 = norm prover mapconv m y r in
       let th = eq_lists prover m y l1 l2 in
       ACCEPT_TAC (TRANS th1 (TRANS th (SYM th2))) gl);;

type_invention_error := false;;
