(* ========================================================================= *)
(* The public laws of the probe calculus, part C: the laws of readings on    *)
(* the reading order and logic, read bounds, basic costs, substitution,      *)
(* products, decoupling and fresh variables, the comparison of readings by   *)
(* defect and joint convexity; before them the laws of the semilattice of    *)
(* readings and the typing of the operations on readings. Parts A and B are  *)
(* Beal/beal_probe_calculus_reading_laws_a.ml and                            *)
(* Beal/beal_probe_calculus_reading_laws_b.ml;                               *)
(* Beal/beal_probe_calculus_reading_laws.ml loads them.                      *)
(*                                                                           *)
(* Inputs: Beal/beal_probe_calculus_definitions.ml (all public constants of  *)
(* the probe calculus; it loads the model) and, by the needs lines below,    *)
(* the files of the internal model whose statements the proofs cite (among   *)
(* them Beal/beal_probe_calculus_read_product.ml,                            *)
(* Beal/beal_probe_calculus_read_fresh.ml and                                *)
(* Beal/beal_probe_calculus_read_tap_bounds.ml, which the definitions file   *)
(* does not load; no file of the model needs a file of the public laws).     *)
(* The statements mention public constants only (beal_pc_...). This file     *)
(* needs neither part A nor part B.                                          *)
(*                                                                           *)
(* The sections: the semilattice of readings and the typing of the           *)
(* operations (BEAL_PC_READ_ENVS, BEAL_PC_ENVS_ATOM, the laws                *)
(* BEAL_PC_READ_LE_..., _SUP_..., _FSUP_..., the typing and the statement    *)
(* BEAL_PC_PROBE_READ_AGREE on maps); reading order and logic                *)
(* (BEAL_PC_READ_LE_IFF, BEAL_PC_READ_EXT, BEAL_PC_WORLD_SEES_...); read     *)
(* bounds (BEAL_PC_READ_BOUND_..., BEAL_PC_READ_UB_...); basic costs         *)
(* (BEAL_PC_READ_COST_..., BEAL_PC_READ_TAP_...); substitution               *)
(* (BEAL_PC_READ_COMAP_...); products, decoupling and fresh variables        *)
(* (BEAL_PC_READ_COST_PROD, _COST_PI, _COST_LEFT, _COST_RIGHT,               *)
(* _COST_DECOUPLE, _COST_DECOUPLE_P, _UB_FRESH, _BOUND_FRESH); reading       *)
(* comparison by defect (BEAL_PC_PROBE_COST_READ_ID,                         *)
(* BEAL_PC_PROBE_READ_...); joint convexity (BEAL_PC_READ_INTERP_...).       *)
(*                                                                           *)
(* Encoding.                                                                 *)
(* - The series is L:beal_series with beal_pc_series L; a reading of L on    *)
(*   the environments A is R:beal_probe with beal_pc_read L A R (it implies  *)
(*   beal_pc_envs A: BEAL_PC_READ_ENVS); that W sees R at x is               *)
(*   beal_pc_world_sees W R x, that is R W x. A reading is a NORMALIZED      *)
(*   predicate (BEAL_PC_READ_NORMAL): R W x implies beal_pc_world L W,       *)
(*   beal_pc_val (carriers of A) x and beal_pc_world_assigns L W A x. So     *)
(*   equality of readings is =, the order is beal_pc_read_le R S             *)
(*   (!W x. S W x ==> R W x), the sup is the conjunction                     *)
(*   beal_pc_read_sup R S, the bottom element is beal_pc_read_bot L A, the   *)
(*   finite sup is beal_pc_read_fsup L A d R with d:K->bool of any type K    *)
(*   and FINITE d. The left and the right reading on a product are           *)
(*   beal_pc_read_left and beal_pc_read_right of the definitions file.       *)
(* - WORLD AND TYPING AS HYPOTHESES. A law has beal_pc_world L W and the     *)
(*   typing of the value x exactly when the law does not force them: in an   *)
(*   equivalence, when one side is not normalized or can hold vacuously      *)
(*   (BEAL_PC_WORLD_SEES_BOT, _SEES_FINSET_SUP, _SEES_TAP_SEQ, _SEES_TAP:    *)
(*   beal_pc_world_assigns and beal_pc_world_at_seq are not normalized; the  *)
(*   typing of x alone in BEAL_PC_WORLD_SEES_READ, _SEES_COMAP, where both   *)
(*   sides imply the world). BEAL_PC_WORLD_SEES_RAISE needs neither. A law   *)
(*   over a finite set d has FINITE d and beal_pc_envs A: for d = {} the     *)
(*   finite sup is bot, which is a reading only on a family of environments  *)
(*   with finite nonempty carriers (BEAL_PC_READ_INTERP_FINSET_SUP is FALSE  *)
(*   without it at d = {}).                                                  *)
(* - Asymptotic values (the cost, the last argument of beal_pc_read_bound    *)
(*   and beal_pc_read_ub, the defect) are sequences I->real up to            *)
(*   beal_asym_eq (FST L): an equation is beal_asym_eq (FST L), an           *)
(*   inequality beal_asym_le (FST L); zero is \i. &0, a sum is               *)
(*   \i. d i + e i, a multiple is \i. t * d i, a finite sum is               *)
(*   \i. sum d (\j. e j i), a constant e is \i. e. beal_pc_read_bound is     *)
(*   defined from the cost and the sup; beal_pc_read_ub and                  *)
(*   beal_pc_read_interp are constants of the model.                         *)
(* - Maps. A family of maps between carriers is f:I->idx->idx with its       *)
(*   typing on the carriers at EVERY index (a reading is normalized at every *)
(*   index) and a hypothesis that holds eventually along FST L               *)
(*   (beal_cone_env_local, beal_cone_env_typed or beal_cone_env_is_iso); an  *)
(*   equivalence is a map with BIJ. A map into an arbitrary type (the f of   *)
(*   beal_pc_read_tap_seq, beal_pc_read_tap; the code lengths c of           *)
(*   BEAL_PC_READ_TAP_SEQ_BOUND) is f:I->idx->B with a type variable B and   *)
(*   no typing. Equality of maps (BEAL_PC_PROBE_READ_CONGR: eventually f i = *)
(*   g i) is agreement ON THE CARRIERS, and the second map is typed like the *)
(*   first.                                                                  *)
(* - Finite index sets: that of BEAL_PC_READ_COST_PI is a finite set         *)
(*   J:idx->bool (the product environment is beal_cone_env_pi J, the         *)
(*   projection to the component j is \i x. ixapp J x j); the index sets of  *)
(*   the finite sups are finite sets of any type.                            *)
(* - The logarithm of a cardinal is lib_rlog(&(CARD(X i))) (also at 0); the  *)
(*   cardinal of the range of f i is CARD(IMAGE (f i) (carrier)); a sum over *)
(*   all letters is the sum over the carrier; a finite set inside the range  *)
(*   of f i is a finite subset of the image.                                 *)
(* - Variables: a third reading is tt (T is the truth constant of HOL; NOTE  *)
(*   for proofs: the definition beal_pc_read_bound binds a variable named T, *)
(*   so after unfolding it use X_GEN_TAC with another name).                 *)
(*                                                                           *)
(* Notes on single laws.                                                     *)
(* - BEAL_PC_WORLD_SEES_SUP, _SEES_BOT, _SEES_FINSET_SUP,                    *)
(*   BEAL_PC_READ_LE_IFF, BEAL_PC_WORLD_SEES_MONO are the definitions of the *)
(*   operations on predicates; the typing of the results is in separate      *)
(*   statements (BEAL_PC_READ_SUP, _BOT, _FSUP). BEAL_PC_WORLD_SEES_BOT and  *)
(*   _SEES_FINSET_SUP need no hypothesis on L, A, d or R, only the world and *)
(*   the typing of x.                                                        *)
(* - Typing hypotheses are absent where the statement is proved without      *)
(*   them: BEAL_PC_READ_BOUND_REFL, _BOUND_TRANS, _BOUND_WEAKEN, _UB_REFL,   *)
(*   _UB_TRANS, _UB_WEAKEN, _UB_OF_APPROX hold for arbitrary predicates R,   *)
(*   S, tt and any L, A; BEAL_PC_READ_BOUND_SUP_RIGHT, _BOUND_SUP_LEFT need  *)
(*   only that tt is a reading, _BOUND_SUP that S and R' are;                *)
(*   BEAL_PC_WORLD_SEES_ASSIGNS and BEAL_PC_READ_EXT need no series.         *)
(* - BEAL_PC_READ_COST_PI: for a family of readings R j on A j over a finite *)
(*   set J of idx; J may be empty.                                           *)
(* - BEAL_PC_READ_INTERP_OF_APPROX: the approximating readings carry         *)
(*   beal_pc_read L A inside the existential.                                *)
(* - BEAL_PC_PROBE_COST_READ_ID, BEAL_PC_READ_COST_TAP_SEQ_ATOM,             *)
(*   _COST_TAP_ATOM: the atom environments are beal_cone_env_atom si         *)
(*   (carrier).                                                              *)
(*                                                                           *)
(* Further statements.                                                       *)
(* - BEAL_PC_READ_ENVS: beal_pc_read L A R ==> beal_pc_envs A;               *)
(*   BEAL_PC_ENVS_ATOM: the families of atoms (and of products and tuples:   *)
(*   BEAL_PCI_READ_PRODUCT_ENVS_PROD, _ENVS_PI of                            *)
(*   Beal/beal_probe_calculus_read_product.ml) are families of environments  *)
(*   with finite nonempty carriers,                                          *)
(*   needed to apply any law on beal_cone_env_prod, beal_cone_env_pi,        *)
(*   beal_cone_env_atom. BEAL_PC_ENVS_ATOM_RULE is BEAL_PC_ENVS_ATOM as an   *)
(*   implication (a typing rule).                                            *)
(* - BEAL_PC_READ_UB_MONO_RIGHT: BEAL_PC_READ_UB_MONO with the first reading *)
(*   left as it is.                                                          *)
(* - The laws of the semilattice of readings with its bottom element:        *)
(*   BEAL_PC_READ_LE_REFL, _LE_TRANS, _LE_ANTISYM, _LE_SUP_LEFT,             *)
(*   _LE_SUP_RIGHT, _SUP_LE, _BOT_LE; the algebra of the sup:                *)
(*   BEAL_PC_READ_SUP_SYM, _SUP_ASSOC, _SUP_IDEM, _SUP_EQ_LEFT,              *)
(*   _SUP_EQ_RIGHT, _SUP_BOT, _BOT_SUP, _SUP_MONO; the finite sups:          *)
(*   BEAL_PC_READ_FSUP_CLAUSES, _FSUP_SING, _LE_FSUP, _FSUP_LE (predicate    *)
(*   logic and BEAL_PC_READ_NORMAL).                                         *)
(* - The typing of the operations on readings: BEAL_PC_READ_SUP, _BOT,       *)
(*   _FSUP, _TAP_SEQ, _TAP, _COMAP, _LEFT, _RIGHT, _RAISE,                   *)
(*   BEAL_PC_PROBE_READ.                                                     *)
(* - BEAL_PC_READ_LEFT_SUP: left of a sup (BEAL_PC_READ_COMAP_SUP at the     *)
(*   projection).                                                            *)
(* - The reading of a probe depends on its map on the carriers only:         *)
(*   BEAL_PC_PROBE_READ_AGREE.                                               *)
(* - Congruence for beal_asym_eq of beal_pc_read_ub in its asymptotic        *)
(*   argument: BEAL_PC_READ_UB_CONGR.                                        *)
(*                                                                           *)
(* Proofs. 69 statements are proved from the public definitions, the         *)
(* normalization BEAL_PC_READ_NORMAL, the arithmetic of                      *)
(* Beal/beal_asymptotic.ml and earlier statements of this file; eleven of    *)
(* them unfold definitions of the model (the typing BEAL_PC_READ_ENVS,       *)
(* BEAL_PC_READ_COMAP, BEAL_PC_PROBE_READ; BEAL_PC_PROBE_READ_AGREE;         *)
(* BEAL_PC_READ_UB_CONGR, _UB_REFL, _UB_TRANS, _UB_WEAKEN, _UB_OF_APPROX,    *)
(* which need only that beal_pc_read_ub is a family of inequalities between  *)
(* asymptotic values; BEAL_PC_READ_INTERP_MONO, _INTERP_OF_APPROX, which     *)
(* need only the outer form of beal_pc_read_interp).                         *)
(* The other 44 are proved from the statements of the internal model with    *)
(* the same names (BEAL_PC_... from BEAL_PCI_...; the tactics are below).    *)
(* 21 ARE the internal statement after unfolding (BEAL_PC_RLC_CITE_TAC).     *)
(* BEAL_PC_WORLD_SEES_TAP_SEQ, _SEES_READ, _SEES_COMAP follow from it by     *)
(* rewriting with their own hypotheses (BEAL_PC_RLC_CITE_ASM_TAC). 17 have a *)
(* sup or bot of readings, beal_pc_read_bound, or a sup or defect of probes, *)
(* and go through BEAL_PC_RLC_BRIDGE_TAC with the bridges                    *)
(* BEAL_PCI_READ_SUP_PRED, BEAL_PCI_READ_BOT_PRED, BEAL_PCI_PROBE_SUP_PRED   *)
(* (the internal sup and bot of readings are the sup and bot of predicates); *)
(* so do, by hand, the typing of sup and bot (BEAL_PC_READ_SUP,              *)
(* BEAL_PC_READ_BOT), and BEAL_PC_READ_COST_PI (after the typing of the      *)
(* product environment). The internal statements are proved in the files of  *)
(* the model.                                                                *)
(* Arithmetic priority: real.                                                *)
(* ========================================================================= *)
(* Pruned for this repository: 114 of 132 theorems of this file are kept.    *)

type_invention_error := false;;
needs "Beal/pbeal_prelude.ml";;
needs "Beal/beal_prelude.ml";;
needs "Beal/beal_probe_calculus_definitions.ml";;
needs "Beal/beal_probe_calculus_raw_probes.ml";;
needs "Beal/beal_probe_calculus_saturation_world.ml";;
needs "Beal/beal_probe_calculus_read_logic.ml";;
needs "Beal/beal_probe_calculus_read_bounds.ml";;
needs "Beal/beal_probe_calculus_read_comap.ml";;
needs "Beal/beal_probe_calculus_read_realization.ml";;
needs "Beal/beal_probe_calculus_read_tap.ml";;
needs "Beal/beal_probe_calculus_read_raise.ml";;
needs "Beal/beal_probe_calculus_read_interpolation.ml";;
needs "Beal/beal_probe_calculus_probe_basic.ml";;
needs "Beal/beal_probe_calculus_probe_elementary.ml";;
needs "Beal/beal_probe_calculus_probe_linear.ml";;
needs "Beal/beal_probe_calculus_probe_lattice.ml";;
needs "Beal/beal_probe_calculus_probe_valuation.ml";;
needs "Beal/beal_probe_calculus_probe_focus.ml";;
needs "Beal/beal_probe_calculus_read_bridge.ml";;
needs "Beal/beal_probe_calculus_read_product.ml";;
needs "Beal/beal_probe_calculus_read_fresh.ml";;
needs "Beal/beal_probe_calculus_read_tap_bounds.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* Citation of the internal statements (the model of the probe calculus). A  *)
(* public constant is the internal constant at FST L, SND L                  *)
(* (Beal/beal_probe_calculus_definitions.ml). So a public law is the         *)
(* internal statement BEAL_PCI_... once the series L is split into the pair  *)
(* (u,L) and the public definitions are unfolded, together with the          *)
(* definitions of the internal constants of beal_pc_rlc_intdefs.             *)
(*   BEAL_PC_RLC_CITE_TAC th: the law IS the internal statement th.          *)
(*   BEAL_PC_RLC_CITE_ASM_TAC th: the law follows from th by rewriting with  *)
(*   its own hypotheses (th has the normalization, world and typing of the   *)
(*   value, inside an equivalence; the law has it as a hypothesis).          *)
(*   BEAL_PC_RLC_BRIDGE_TAC ths th: the law has lattice operations on        *)
(*   predicates where th has the internal operations, or its hypotheses are  *)
(*   arranged differently. The instance of th at the variables of the law    *)
(*   (by position: the series L of the law stands for the first two          *)
(*   variables u, L of th) is rewritten with the hypotheses of the law, the  *)
(*   bridge theorems BEAL_PCI_PROBE_SUP_PRED, BEAL_PCI_PROBE_INF_PRED,       *)
(*   BEAL_PCI_READ_SUP_PRED, BEAL_PCI_READ_BOT_PRED, the typing of the       *)
(*   operations (which the bridges need) and ths.                            *)
(*   BEAL_PC_RLC_BRIDGE_PRE_TAC tac ths th: the same after tac has added     *)
(*   facts to the hypotheses.                                                *)
(* A theorem with hypotheses is refused (MATCH_ACCEPT_TAC would pass them    *)
(* on).                                                                      *)
(* ------------------------------------------------------------------------- *)

(* public constants that are internal constants at FST L, SND L, or are      *)
(* defined from such constants                                               *)
let beal_pc_rlc_pubdefs =
 [beal_pc_world; beal_pc_world_typed; beal_pc_world_at_seq;
  beal_pc_world_at; beal_pc_world_assigns; beal_pc_world_has;
  beal_pc_world_shift_seq; beal_pc_world_shift; beal_pc_probe;
  beal_pc_probe_le; beal_pc_probe_fsup; beal_pc_probe_tap_seq;
  beal_pc_probe_tap; beal_pc_probe_shift_seq; beal_pc_probe_shift;
  beal_pc_probe_pull; beal_pc_probe_transfer; beal_pc_probe_pi;
  beal_pc_probe_prod; beal_pc_probe_res; beal_pc_probe_len;
  beal_pc_probe_cap; beal_pc_probe_focus; beal_pc_probe_mask;
  beal_pc_world_sees; beal_pc_probe_read; beal_pc_read; beal_pc_read_le;
  beal_pc_read_cost; beal_pc_read_tap_seq; beal_pc_read_tap;
  beal_pc_read_comap; beal_pc_read_raise; beal_pc_read_ub;
  beal_pc_read_interp; beal_pc_read_left; beal_pc_read_right];;

(* internal constants whose definitions are unfolded as well *)
let beal_pc_rlc_intdefs =
 [beal_pci_world_at; beal_pci_world_shift; beal_pci_world_has;
  beal_pci_probe_le; beal_pci_probe_fsup; beal_pci_probe_tap;
  beal_pci_probe_shift; beal_pci_probe_cap; beal_pci_probe_mask;
  beal_pci_world_sees; beal_pci_read_le; beal_pci_read_tap;
  beal_pci_read_left; beal_pci_read_right];;

let BEAL_PC_RLC_CITE_TAC th =
  if not (hyp th = []) then failwith "BEAL_PC_RLC_CITE_TAC: hypotheses"
  else
  TRY(GEN_REWRITE_TAC I [FORALL_PAIR_THM]) THEN
  REWRITE_TAC beal_pc_rlc_pubdefs THEN REWRITE_TAC beal_pc_rlc_intdefs THEN
  MATCH_ACCEPT_TAC(REWRITE_RULE beal_pc_rlc_intdefs th);;

let BEAL_PC_RLC_CITE_ASM_TAC th =
  if not (hyp th = []) then failwith "BEAL_PC_RLC_CITE_ASM_TAC: hypotheses"
  else
  TRY(GEN_REWRITE_TAC I [FORALL_PAIR_THM]) THEN
  REWRITE_TAC beal_pc_rlc_pubdefs THEN REWRITE_TAC beal_pc_rlc_intdefs THEN
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[REWRITE_RULE beal_pc_rlc_intdefs th];;

(* the lattice operations: operations on predicates (public), constants of   *)
(* the model (internal)                                                      *)
let beal_pc_rlc_publat =
 [beal_pc_probe_sup; beal_pc_probe_inf; beal_pc_probe_finf;
  beal_pc_probe_defect; beal_pc_probe_close; beal_pc_read_sup;
  beal_pc_read_bot; beal_pc_read_fsup; beal_pc_read_bound];;

let beal_pc_rlc_intlat =
 [beal_pci_probe_defect; beal_pci_probe_close; beal_pci_read_fsup;
  beal_pci_read_bound];;

let beal_pc_rlc_bridges =
 [BEAL_PCI_PROBE_SUP_PRED; BEAL_PCI_PROBE_INF_PRED; BEAL_PCI_READ_SUP_PRED;
  BEAL_PCI_READ_BOT_PRED];;

(* the typing of the operations *)
let beal_pc_rlc_typing = map (REWRITE_RULE beal_pc_rlc_intdefs)
 [BEAL_PCI_PROBE_TAP_SEQ; BEAL_PCI_PROBE_RES; BEAL_PCI_PROBE_PROD;
  BEAL_PCI_PROBE_PI; BEAL_PCI_PROBE_SHIFT_SEQ; BEAL_PCI_PROBE_FOCUS;
  BEAL_PCI_PROBE_SUP; BEAL_PCI_PROBE_INF; BEAL_PCI_PROBE_FSUP;
  BEAL_PCI_PROBE_PULL; BEAL_PCI_PROBE_TRANSFER; BEAL_PCI_PROBE_READ;
  BEAL_PCI_READ_COMAP; BEAL_PCI_READ_SUP; BEAL_PCI_READ_BOT;
  BEAL_PCI_READ_FSUP; BEAL_PCI_READ_RAISE; BEAL_PCI_READ_TAP_SEQ;
  BEAL_PCI_READ_LEFT; BEAL_PCI_READ_RIGHT];;

(* the typing of the carriers that a probe or a reading among the hypotheses *)
(* implies                                                                   *)
let beal_pc_rlc_fwd_tac : tactic = fun (asl,w) ->
  let ths =
    mapfilter (fun (_,th) -> MATCH_MP BEAL_PCI_PROBE_GROUPS th) asl @
    mapfilter (fun (_,th) -> MATCH_MP BEAL_PCI_READ_ENVS th) asl in
  let rec uniq l = match l with
      [] -> []
    | h::t -> h :: uniq (filter (fun th -> not (concl th = concl h)) t) in
  MAP_EVERY ASSUME_TAC
   (uniq (filter (fun th ->
      not (exists (fun (_,a) -> concl a = concl th) asl)) ths)) (asl,w);;

let BEAL_PC_RLC_BRIDGE_PRE_TAC pre ths th : tactic = fun (asl,w) ->
  if not (hyp th = []) then failwith "BEAL_PC_RLC_BRIDGE_TAC: hypotheses"
  else
  (* the variables of the law; its series becomes the pair (u,L) *)
  let vs,_ = strip_forall w in
  let op,tys = dest_type(type_of(hd vs)) in
  if op <> "prod" then failwith "BEAL_PC_RLC_BRIDGE_TAC: no series" else
  let u = variant vs (mk_var("u",hd tys)) in
  let l = variant (u::vs) (mk_var("L",hd(tl tys))) in
  let args = u :: l :: tl vs in
  (* the instance of th at these variables, by position *)
  let xs = fst(chop_list (length args) (fst(strip_forall(concl th)))) in
  let tyin = itlist2 (fun x v -> type_match (type_of x) (type_of v))
                     xs args [] in
  let inst =
    REWRITE_RULE beal_pc_rlc_intdefs (SPECL args (INST_TYPE tyin th)) in
  (GEN_REWRITE_TAC I [FORALL_PAIR_THM] THEN MAP_EVERY X_GEN_TAC [u; l] THEN
   REPEAT GEN_TAC THEN
   REWRITE_TAC(beal_pc_rlc_pubdefs @ beal_pc_rlc_publat) THEN
   REWRITE_TAC beal_pc_rlc_intdefs THEN
   TRY(DISCH_THEN STRIP_ASSUME_TAC) THEN beal_pc_rlc_fwd_tac THEN pre THEN
   MP_TAC inst THEN
   ASM_SIMP_TAC
    (beal_pc_rlc_intlat @ beal_pc_rlc_bridges @ beal_pc_rlc_typing @ ths))
  (asl,w);;

let BEAL_PC_RLC_BRIDGE_TAC = BEAL_PC_RLC_BRIDGE_PRE_TAC ALL_TAC;;

(* ------------------------------------------------------------------------- *)
(* The semilattice of readings with its bottom element, and the typing of    *)
(* the operations on readings. The order, the sup, the bot and the finite    *)
(* sup are those of predicates, so the laws of the semilattice are predicate *)
(* logic; that the result of an operation is again a reading is a law of the *)
(* model.                                                                    *)
(* ------------------------------------------------------------------------- *)

(* A reading is a reading on a family of environments with finite nonempty   *)
(* carriers                                                                  *)
let BEAL_PC_READ_ENVS = prove
 (`!(L:beal_series) A R. beal_pc_read L A R ==> beal_pc_envs A`,
  BEAL_PC_RLC_CITE_TAC BEAL_PCI_READ_ENVS);;

let BEAL_PC_ENVS_ATOM = prove
 (`!si (X:I->idx->bool).
        beal_pc_envs (\i. beal_cone_env_atom si (X i)) <=>
        !i. FINITE (X i) /\ ~(X i = {})`,
  REWRITE_TAC[beal_pc_envs; BEAL_CONE_ENV_ATOM]);;

(* The same as a typing rule *)
let BEAL_PC_ENVS_ATOM_RULE = prove
 (`!si (X:I->idx->bool).
        (!i. FINITE (X i)) /\ (!i. ~(X i = {}))
        ==> beal_pc_envs (\i. beal_cone_env_atom si (X i))`,
  SIMP_TAC[BEAL_PC_ENVS_ATOM]);;

(* The order of readings is a partial order *)
let BEAL_PC_READ_LE_REFL = prove
 (`!R:beal_probe. beal_pc_read_le R R`,
  REWRITE_TAC[beal_pc_read_le]);;

let BEAL_PC_READ_LE_TRANS = prove
 (`!R S U:beal_probe.
        beal_pc_read_le R S /\ beal_pc_read_le S U ==> beal_pc_read_le R U`,
  REWRITE_TAC[beal_pc_read_le] THEN MESON_TAC[]);;

let BEAL_PC_READ_LE_ANTISYM = prove
 (`!R S:beal_probe.
        beal_pc_read_le R S /\ beal_pc_read_le S R ==> R = S`,
  REWRITE_TAC[beal_pc_read_le; FUN_EQ_THM] THEN MESON_TAC[]);;

(* The sup is the least upper bound *)
let BEAL_PC_READ_LE_SUP_LEFT = prove
 (`!R S:beal_probe. beal_pc_read_le R (beal_pc_read_sup R S)`,
  REWRITE_TAC[beal_pc_read_le; beal_pc_read_sup] THEN SIMP_TAC[]);;

let BEAL_PC_READ_LE_SUP_RIGHT = prove
 (`!R S:beal_probe. beal_pc_read_le S (beal_pc_read_sup R S)`,
  REWRITE_TAC[beal_pc_read_le; beal_pc_read_sup] THEN SIMP_TAC[]);;

let BEAL_PC_READ_SUP_LE = prove
 (`!R S U:beal_probe.
        beal_pc_read_le R U /\ beal_pc_read_le S U
        ==> beal_pc_read_le (beal_pc_read_sup R S) U`,
  REWRITE_TAC[beal_pc_read_le; beal_pc_read_sup] THEN MESON_TAC[]);;

(* bot is the least reading *)
let BEAL_PC_READ_BOT_LE = prove
 (`!(L:beal_series) A R.
        beal_pc_read L A R ==> beal_pc_read_le (beal_pc_read_bot L A) R`,
  ASM_SIMP_TAC[beal_pc_read_le; beal_pc_read_bot; BEAL_PC_READ_NORMAL]);;

(* The algebra of the sup: equalities of predicates *)
let BEAL_PC_READ_SUP_SYM = prove
 (`!R S:beal_probe. beal_pc_read_sup R S = beal_pc_read_sup S R`,
  REWRITE_TAC[beal_pc_read_sup; FUN_EQ_THM] THEN MESON_TAC[]);;

let BEAL_PC_READ_SUP_ASSOC = prove
 (`!R S U:beal_probe.
        beal_pc_read_sup (beal_pc_read_sup R S) U =
        beal_pc_read_sup R (beal_pc_read_sup S U)`,
  REWRITE_TAC[beal_pc_read_sup; CONJ_ASSOC]);;

let BEAL_PC_READ_SUP_IDEM = prove
 (`!R:beal_probe. beal_pc_read_sup R R = R`,
  REWRITE_TAC[beal_pc_read_sup; FUN_EQ_THM]);;

let BEAL_PC_READ_SUP_EQ_LEFT = prove
 (`!R S:beal_probe. beal_pc_read_sup R S = R <=> beal_pc_read_le S R`,
  REWRITE_TAC[beal_pc_read_sup; beal_pc_read_le; FUN_EQ_THM] THEN
  MESON_TAC[]);;

let BEAL_PC_READ_SUP_EQ_RIGHT = prove
 (`!R S:beal_probe. beal_pc_read_sup R S = S <=> beal_pc_read_le R S`,
  REWRITE_TAC[beal_pc_read_sup; beal_pc_read_le; FUN_EQ_THM] THEN
  MESON_TAC[]);;

let BEAL_PC_READ_SUP_BOT = prove
 (`!(L:beal_series) A R.
        beal_pc_read L A R
        ==> beal_pc_read_sup R (beal_pc_read_bot L A) = R`,
  REWRITE_TAC[BEAL_PC_READ_SUP_EQ_LEFT; BEAL_PC_READ_BOT_LE]);;

let BEAL_PC_READ_BOT_SUP = prove
 (`!(L:beal_series) A R.
        beal_pc_read L A R
        ==> beal_pc_read_sup (beal_pc_read_bot L A) R = R`,
  REWRITE_TAC[BEAL_PC_READ_SUP_EQ_RIGHT; BEAL_PC_READ_BOT_LE]);;

let BEAL_PC_READ_SUP_MONO = prove
 (`!R R' S S':beal_probe.
        beal_pc_read_le R R' /\ beal_pc_read_le S S'
        ==> beal_pc_read_le (beal_pc_read_sup R S) (beal_pc_read_sup R' S')`,
  REWRITE_TAC[beal_pc_read_le; beal_pc_read_sup] THEN MESON_TAC[]);;

(* The finite sup of readings over {} and over an insertion (with            *)
(* BEAL_PC_WORLD_SEES_FINSET_SUP this is the definition of                   *)
(* beal_pc_read_fsup)                                                        *)
let BEAL_PC_READ_FSUP_CLAUSES = prove
 (`(!(L:beal_series) A (R:K->beal_probe).
        beal_pc_read_fsup L A {} R = beal_pc_read_bot L A) /\
   (!(L:beal_series) A (d:K->bool) R j.
        beal_pc_read_fsup L A (j INSERT d) R =
        beal_pc_read_sup (R j) (beal_pc_read_fsup L A d R))`,
  REWRITE_TAC[beal_pc_read_fsup; beal_pc_read_sup; FUN_EQ_THM;
              NOT_IN_EMPTY; FORALL_IN_INSERT] THEN
  REPEAT STRIP_TAC THEN CONV_TAC TAUT);;

(* The finite sup over a singleton; it is the least upper bound *)
let BEAL_PC_READ_FSUP_SING = prove
 (`!(L:beal_series) A (R:K->beal_probe) j.
        beal_pc_read L A (R j) ==> beal_pc_read_fsup L A {j} R = R j`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[beal_pc_read_fsup; beal_pc_read_bot; FUN_EQ_THM;
              IN_SING; FORALL_UNWIND_THM2] THEN
  ASM_SMT_TAC[BEAL_PC_READ_NORMAL]);;

let BEAL_PC_READ_LE_FSUP = prove
 (`!(L:beal_series) A (d:K->bool) R j.
        j IN d ==> beal_pc_read_le (R j) (beal_pc_read_fsup L A d R)`,
  REWRITE_TAC[beal_pc_read_le; beal_pc_read_fsup] THEN MESON_TAC[]);;

let BEAL_PC_READ_FSUP_LE = prove
 (`!(L:beal_series) A (d:K->bool) R U.
        beal_pc_read L A U /\ (!j. j IN d ==> beal_pc_read_le (R j) U)
        ==> beal_pc_read_le (beal_pc_read_fsup L A d R) U`,
  REWRITE_TAC[beal_pc_read_le; beal_pc_read_fsup; beal_pc_read_bot] THEN
  SMT_TAC[BEAL_PC_READ_NORMAL]);;

(* The sup of two readings is a reading *)
let BEAL_PC_READ_SUP = prove
 (`!(L:beal_series) A R S.
        beal_pc_series L /\ beal_pc_read L A R /\ beal_pc_read L A S
        ==> beal_pc_read L A (beal_pc_read_sup R S)`,
  ASM_SMT_TAC[beal_pc_read; beal_pc_read_sup;
    BEAL_PCI_READ_SUP_PRED; BEAL_PCI_READ_SUP]);;

(* bot is a reading *)
let BEAL_PC_READ_BOT = prove
 (`!(L:beal_series) A.
        beal_pc_series L /\ beal_pc_envs A
        ==> beal_pc_read L A (beal_pc_read_bot L A)`,
  REWRITE_TAC[FORALL_PAIR_THM; beal_pc_read; beal_pc_read_bot; beal_pc_world;
              beal_pc_world_assigns] THEN
  ASM_SMT_TAC[BEAL_PCI_READ_BOT_PRED; BEAL_PCI_READ_BOT]);;

(* The finite sup is a reading (for d = {} it is bot: beal_pc_envs A is a    *)
(* hypothesis)                                                               *)
let BEAL_PC_READ_FSUP = prove
 (`!(L:beal_series) A (d:K->bool) R.
        beal_pc_series L /\ beal_pc_envs A /\ FINITE d /\
        (!j. j IN d ==> beal_pc_read L A (R j))
        ==> beal_pc_read L A (beal_pc_read_fsup L A d R)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[IMP_CONJ] THEN DISCH_TAC THEN DISCH_TAC THEN
  SPEC_TAC(`d:K->bool`,`d:K->bool`) THEN
  MATCH_MP_TAC FINITE_INDUCT_STRONG THEN
  ASM_SIMP_TAC[BEAL_PC_READ_FSUP_CLAUSES; FORALL_IN_INSERT; BEAL_PC_READ_BOT;
    BEAL_PC_READ_SUP]);;

(* The tap readings are readings (f with values in any type) *)
let BEAL_PC_READ_TAP_SEQ = prove
 (`!(L:beal_series) A s (f:I->idx->B).
        beal_pc_series L /\ beal_pc_envs A
        ==> beal_pc_read L A (beal_pc_read_tap_seq L A s f)`,
  BEAL_PC_RLC_CITE_TAC BEAL_PCI_READ_TAP_SEQ);;

let BEAL_PC_READ_TAP = prove
 (`!(L:beal_series) A a (f:I->idx->B).
        beal_pc_series L /\ beal_pc_envs A
        ==> beal_pc_read L A (beal_pc_read_tap L A a f)`,
  REWRITE_TAC[beal_pc_read_tap; BEAL_PC_READ_TAP_SEQ]);;

(* The comap of a reading on A along f is a reading on B (no hypothesis on f *)
(* beyond its typing). From the model.                                       *)
let BEAL_PC_READ_COMAP = prove
 (`!(L:beal_series) A B R f.
        beal_pc_read L A R /\ beal_pc_envs B /\
        (!i y. y IN beal_cone_env_carrier (B i)
               ==> f i y IN beal_cone_env_carrier (A i))
        ==> beal_pc_read L B (beal_pc_read_comap L A B R f)`,
  BEAL_PC_RLC_CITE_TAC BEAL_PCI_READ_COMAP);;

(* The left and the right reading are readings on the product *)
let BEAL_PC_READ_LEFT = prove
 (`!(L:beal_series) A B R.
        beal_pc_read L A R /\ beal_pc_envs B
        ==> beal_pc_read L (\i. beal_cone_env_prod (A i) (B i))
                         (beal_pc_read_left L A B R)`,
  BEAL_PC_RLC_CITE_TAC BEAL_PCI_READ_LEFT);;

let BEAL_PC_READ_RIGHT = prove
 (`!(L:beal_series) A B S.
        beal_pc_envs A /\ beal_pc_read L B S
        ==> beal_pc_read L (\i. beal_cone_env_prod (A i) (B i))
                         (beal_pc_read_right L A B S)`,
  BEAL_PC_RLC_CITE_TAC BEAL_PCI_READ_RIGHT);;

(* The raise of a reading is a reading (any real t) *)
let BEAL_PC_READ_RAISE = prove
 (`!(L:beal_series) A R t.
        beal_pc_series L /\ beal_pc_read L A R
        ==> beal_pc_read L A (beal_pc_read_raise L A R t)`,
  BEAL_PC_RLC_CITE_TAC BEAL_PCI_READ_RAISE);;

(* The reading of a probe P on Y along f from the carriers of A is a reading *)
(* on A (the typing of f in the sector is not required). From the model.     *)
let BEAL_PC_PROBE_READ = prove
 (`!(L:beal_series) si Y A P f.
        beal_pc_envs A /\ beal_pc_probe L si Y P /\
        (!i x. x IN beal_cone_env_carrier (A i)
               ==> f i x IN group_carrier (Y i))
        ==> beal_pc_read L A (beal_pc_probe_read L si Y A P f)`,
  BEAL_PC_RLC_CITE_TAC BEAL_PCI_PROBE_READ);;

let BEAL_PC_PROBE_READ_AGREE = prove
 (`!(L:beal_series) si Y A P f g.
        (!i x. x IN beal_cone_env_carrier (A i) ==> f i x = g i x)
        ==> beal_pc_probe_read L si Y A P f = beal_pc_probe_read L si Y A P g`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[beal_pc_probe_read; beal_pci_probe_read; beal_pci_read_mk;
              beal_pci_request_grp; beal_pci_request_raw;
              beal_pci_request_fun; FUN_EQ_THM] THEN
  MAP_EVERY X_GEN_TAC [`W:beal_pc_world`; `x:beal_val`] THEN
  ASM_CASES_TAC `!i w. (x:beal_val) i w IN beal_cone_env_carrier (A i)` THEN
  ASM_SIMP_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Reading order and logic.                                                  *)
(* ------------------------------------------------------------------------- *)

let BEAL_PC_READ_LE_IFF = prove
 (`!R S:beal_probe.
        beal_pc_read_le R S <=>
        !W x. beal_pc_world_sees W S x ==> beal_pc_world_sees W R x`,
  REWRITE_TAC[beal_pc_read_le; beal_pc_world_sees]);;

(* With normalized predicates it is predicate logic. *)
let BEAL_PC_READ_EXT = prove
 (`!(L:beal_series) A R S.
        beal_pc_read L A R /\ beal_pc_read L A S /\
        (!W x. beal_pc_world L W /\
               beal_pc_val (\i. beal_cone_env_carrier (A i)) x /\
               beal_pc_world_assigns L W A x
               ==> (beal_pc_world_sees W R x <=> beal_pc_world_sees W S x))
        ==> R = S`,
  BEAL_PC_RLC_CITE_TAC BEAL_PCI_READ_EXT);;

let BEAL_PC_WORLD_SEES_ASSIGNS = prove
 (`!(L:beal_series) W A R x.
        beal_pc_read L A R /\ beal_pc_world_sees W R x
        ==> beal_pc_world_assigns L W A x`,
  REWRITE_TAC[beal_pc_world_sees] THEN MESON_TAC[BEAL_PC_READ_NORMAL]);;

let BEAL_PC_WORLD_SEES_MONO = prove
 (`!(W:beal_pc_world) R S x.
        beal_pc_world_sees W S x /\ beal_pc_read_le R S
        ==> beal_pc_world_sees W R x`,
  REWRITE_TAC[beal_pc_world_sees; beal_pc_read_le] THEN MESON_TAC[]);;

(* The definition of bot; the world and the typing of x are hypotheses       *)
(* because beal_pc_world_assigns is not normalized.                          *)
let BEAL_PC_WORLD_SEES_BOT = prove
 (`!(L:beal_series) W A x.
        beal_pc_world L W /\
        beal_pc_val (\i. beal_cone_env_carrier (A i)) x
        ==> (beal_pc_world_sees W (beal_pc_read_bot L A) x <=>
             beal_pc_world_assigns L W A x)`,
  SIMP_TAC[beal_pc_world_sees; beal_pc_read_bot]);;

(* The definition of the sup. *)
let BEAL_PC_WORLD_SEES_SUP = prove
 (`!(W:beal_pc_world) R S x.
        beal_pc_world_sees W (beal_pc_read_sup R S) x <=>
        beal_pc_world_sees W R x /\ beal_pc_world_sees W S x`,
  REWRITE_TAC[beal_pc_world_sees; beal_pc_read_sup]);;

(* The definition of the finite sup; for d = {} the right side is            *)
(* beal_pc_world_assigns alone, so the world and the typing of x are         *)
(* hypotheses.                                                               *)
let BEAL_PC_WORLD_SEES_FINSET_SUP = prove
 (`!(L:beal_series) W A (d:K->bool) R x.
        beal_pc_world L W /\
        beal_pc_val (\i. beal_cone_env_carrier (A i)) x
        ==> (beal_pc_world_sees W (beal_pc_read_fsup L A d R) x <=>
             beal_pc_world_assigns L W A x /\
             !j. j IN d ==> beal_pc_world_sees W (R j) x)`,
  SIMP_TAC[beal_pc_world_sees; beal_pc_read_fsup; beal_pc_read_bot]);;

let BEAL_PC_WORLD_SEES_TAP_SEQ = prove
 (`!(L:beal_series) W A s (f:I->idx->B) x.
        beal_pc_series L /\ beal_pc_world L W /\
        beal_pc_envs A /\
        beal_pc_val (\i. beal_cone_env_carrier (A i)) x
        ==> (beal_pc_world_sees W (beal_pc_read_tap_seq L A s f) x <=>
             beal_pc_world_assigns L W A x /\
             beal_pc_world_at_seq L W s (\i w. f i (x i w)))`,
  BEAL_PC_RLC_CITE_ASM_TAC BEAL_PCI_WORLD_SEES_TAP_SEQ);;

let BEAL_PC_WORLD_SEES_TAP = prove
 (`!(L:beal_series) W A a (f:I->idx->B) x.
        beal_pc_series L /\ beal_pc_world L W /\
        beal_pc_envs A /\
        beal_pc_val (\i. beal_cone_env_carrier (A i)) x
        ==> (beal_pc_world_sees W (beal_pc_read_tap L A a f) x <=>
             beal_pc_world_assigns L W A x /\
             beal_pc_world_at L W a (\i w. f i (x i w)))`,
  BEAL_PC_RLC_CITE_ASM_TAC BEAL_PCI_WORLD_SEES_TAP);;

(* P a probe on si and Y, f from the carriers of A to the groups Y *)
let BEAL_PC_WORLD_SEES_READ = prove
 (`!(L:beal_series) W A si Y P f x.
        beal_pc_series L /\ beal_pc_envs A /\
        beal_pc_probe L si Y P /\
        (!i c. c IN beal_cone_env_carrier (A i)
               ==> f i c IN group_carrier (Y i)) /\
        eventually (\i. beal_cone_env_typed (A i) si (f i)) (FST L) /\
        beal_pc_val (\i. beal_cone_env_carrier (A i)) x
        ==> (beal_pc_world_sees W (beal_pc_probe_read L si Y A P f) x <=>
             beal_pc_world_assigns L W A x /\
             beal_pc_world_has W P (\i w. f i (x i w)))`,
  BEAL_PC_RLC_CITE_ASM_TAC BEAL_PCI_WORLD_SEES_READ);;

(* tt a reading on B, f from the carriers of A to those of B *)
let BEAL_PC_WORLD_SEES_COMAP = prove
 (`!(L:beal_series) W A B tt f x.
        beal_pc_series L /\ beal_pc_envs A /\
        beal_pc_read L B tt /\
        (!i c. c IN beal_cone_env_carrier (A i)
               ==> f i c IN beal_cone_env_carrier (B i)) /\
        eventually (\i. beal_cone_env_local (A i) (B i) (f i)) (FST L) /\
        beal_pc_val (\i. beal_cone_env_carrier (A i)) x
        ==> (beal_pc_world_sees W (beal_pc_read_comap L B A tt f) x <=>
             beal_pc_world_assigns L W A x /\
             beal_pc_world_sees W tt (\i w. f i (x i w)))`,
  BEAL_PC_RLC_CITE_ASM_TAC BEAL_PCI_WORLD_SEES_COMAP);;

let BEAL_PC_WORLD_SEES_RAISE = prove
 (`!(L:beal_series) W A R t x.
        beal_pc_series L /\ beal_pc_read L A R /\ &0 <= t
        ==> (beal_pc_world_sees W (beal_pc_read_raise L A R t) x <=>
             beal_pc_world_sees
               (beal_pc_world_shift W (--(beal_cone_up t))) R x)`,
  BEAL_PC_RLC_CITE_TAC BEAL_PCI_WORLD_SEES_RAISE);;

(* ------------------------------------------------------------------------- *)
(* Read bounds.                                                              *)
(* ------------------------------------------------------------------------- *)

let BEAL_PC_READ_UB_CONGR = prove
 (`!(L:beal_series) A R S d d'.
        beal_asym_eq (FST L) d d'
        ==> (beal_pc_read_ub L A R S d <=> beal_pc_read_ub L A R S d')`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  REWRITE_TAC[beal_pc_read_ub; beal_pci_read_ub] THEN
  AP_TERM_TAC THEN ABS_TAC THEN AP_TERM_TAC THEN ABS_TAC THEN
  AP_TERM_TAC THEN EQ_TAC THEN DISCH_TAC THEN
  BEAL_ASYM_ASM_ARITH_TAC[]);;

let BEAL_PC_READ_LE_IFF_UB_ZERO = prove
 (`!(L:beal_series) A R S.
        beal_pc_series L /\ beal_pc_read L A R /\ beal_pc_read L A S
        ==> (beal_pc_read_le R S <=> beal_pc_read_ub L A R S (\i. &0))`,
  BEAL_PC_RLC_CITE_TAC BEAL_PCI_READ_LE_IFF_UB_ZERO);;

let BEAL_PC_READ_UB_BOUND = prove
 (`!(L:beal_series) A R S d.
        beal_pc_series L /\ beal_pc_read L A R /\ beal_pc_read L A S /\
        beal_pc_read_ub L A R S d
        ==> beal_pc_read_bound L A R S d`,
  BEAL_PC_RLC_BRIDGE_TAC [] BEAL_PCI_READ_UB_BOUND);;

let BEAL_PC_READ_BOUND_COST = prove
 (`!(L:beal_series) A R S d.
        beal_pc_series L /\ beal_pc_read L A R /\ beal_pc_read L A S /\
        beal_pc_read_bound L A R S d
        ==> beal_asym_le (FST L) (beal_pc_read_cost L A R)
                           (\i. beal_pc_read_cost L A S i + d i)`,
  REPEAT STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `beal_pc_read_bot (L:beal_series) A` o
    GEN_REWRITE_RULE I [beal_pc_read_bound]) THEN
  ASM_SIMP_TAC[BEAL_PC_READ_BOT; BEAL_PC_READ_ENVS; BEAL_PC_READ_SUP_BOT]);;

(* From the definition of beal_pc_read_bound, for any R. *)
let BEAL_PC_READ_BOUND_REFL = prove
 (`!(L:beal_series) A R. beal_pc_read_bound L A R R (\i. &0)`,
  REWRITE_TAC[beal_pc_read_bound; REAL_ADD_RID; ETA_AX; BEAL_ASYM_LE_REFL]);;

(* From the definition of beal_pc_read_bound (the arithmetic of asymptotic   *)
(* values), for any R, S, tt.                                                *)
let BEAL_PC_READ_BOUND_TRANS = prove
 (`!(L:beal_series) A R S tt d e.
        beal_pc_read_bound L A R S d /\ beal_pc_read_bound L A S tt e
        ==> beal_pc_read_bound L A R tt (\i. d i + e i)`,
  REWRITE_TAC[beal_pc_read_bound] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  X_GEN_TAC `U:beal_probe` THEN DISCH_TAC THEN
  REPEAT(FIRST_X_ASSUM(MP_TAC o SPEC `U:beal_probe`)) THEN
  ASM_REWRITE_TAC[] THEN REPEAT DISCH_TAC THEN
  BEAL_ASYM_ASM_ARITH_TAC[]);;

let BEAL_PC_READ_BOUND_MONO = prove
 (`!(L:beal_series) A R S R' S' d.
        beal_pc_series L /\
        beal_pc_read L A R /\ beal_pc_read L A S /\
        beal_pc_read L A R' /\ beal_pc_read L A S' /\
        beal_pc_read_bound L A R S d /\
        beal_pc_read_le R' R /\ beal_pc_read_le S S'
        ==> beal_pc_read_bound L A R' S' d`,
  BEAL_PC_RLC_BRIDGE_TAC [] BEAL_PCI_READ_BOUND_MONO);;

(* From the definition of beal_pc_read_bound. *)
let BEAL_PC_READ_BOUND_WEAKEN = prove
 (`!(L:beal_series) A R S d e.
        beal_pc_read_bound L A R S d /\ beal_asym_le (FST L) d e
        ==> beal_pc_read_bound L A R S e`,
  REWRITE_TAC[beal_pc_read_bound] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  X_GEN_TAC `U:beal_probe` THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `U:beal_probe`) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  BEAL_ASYM_ASM_ARITH_TAC[]);;

(* From the definition of beal_pc_read_bound and the typing of the sup. *)
let BEAL_PC_READ_BOUND_SUP_RIGHT = prove
 (`!(L:beal_series) A R S tt d.
        beal_pc_series L /\ beal_pc_read L A tt /\
        beal_pc_read_bound L A R S d
        ==> beal_pc_read_bound L A (beal_pc_read_sup R tt)
                                 (beal_pc_read_sup S tt) d`,
  ASM_SIMP_TAC[beal_pc_read_bound; BEAL_PC_READ_SUP_ASSOC; BEAL_PC_READ_SUP]);;

let BEAL_PC_READ_BOUND_SUP_LEFT = prove
 (`!(L:beal_series) A R S tt d.
        beal_pc_series L /\ beal_pc_read L A tt /\
        beal_pc_read_bound L A R S d
        ==> beal_pc_read_bound L A (beal_pc_read_sup tt R)
                                 (beal_pc_read_sup tt S) d`,
  ASM_SMT_TAC[BEAL_PC_READ_SUP_SYM; BEAL_PC_READ_BOUND_SUP_RIGHT]);;

let BEAL_PC_READ_BOUND_SUP = prove
 (`!(L:beal_series) A R S R' S' d e.
        beal_pc_series L /\ beal_pc_read L A S /\ beal_pc_read L A R' /\
        beal_pc_read_bound L A R S d /\ beal_pc_read_bound L A R' S' e
        ==> beal_pc_read_bound L A (beal_pc_read_sup R R')
                                 (beal_pc_read_sup S S') (\i. d i + e i)`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC BEAL_PC_READ_BOUND_TRANS THEN
  EXISTS_TAC `beal_pc_read_sup (S:beal_probe) R'` THEN
  ASM_SIMP_TAC[BEAL_PC_READ_BOUND_SUP_RIGHT; BEAL_PC_READ_BOUND_SUP_LEFT]);;

(* FINITE d; for d = {} both sups are bot, a reading only if beal_pc_envs A *)
let BEAL_PC_READ_BOUND_FINSET_SUP = prove
 (`!(L:beal_series) A (d:K->bool) R S (e:K->I->real).
        beal_pc_series L /\ beal_pc_envs A /\ FINITE d /\
        (!j. j IN d ==> beal_pc_read L A (R j) /\ beal_pc_read L A (S j)) /\
        (!j. j IN d ==> beal_pc_read_bound L A (R j) (S j) (e j))
        ==> beal_pc_read_bound L A (beal_pc_read_fsup L A d R)
                                 (beal_pc_read_fsup L A d S)
                                 (\i. sum d (\j. e j i))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[IMP_CONJ] THEN DISCH_TAC THEN DISCH_TAC THEN
  SPEC_TAC(`d:K->bool`,`d:K->bool`) THEN
  MATCH_MP_TAC FINITE_INDUCT_STRONG THEN
  ASM_SIMP_TAC[BEAL_PC_READ_FSUP_CLAUSES; SUM_CLAUSES; BEAL_PC_READ_BOUND_REFL;
    FORALL_IN_INSERT; BEAL_PC_READ_BOUND_SUP; ETA_AX; BEAL_PC_READ_FSUP]);;

let BEAL_PC_READ_UB_COST = prove
 (`!(L:beal_series) A R S d.
        beal_pc_series L /\ beal_pc_read L A R /\ beal_pc_read L A S /\
        beal_pc_read_ub L A R S d
        ==> beal_asym_le (FST L) (beal_pc_read_cost L A R)
                           (\i. beal_pc_read_cost L A S i + d i)`,
  BEAL_PC_RLC_CITE_TAC BEAL_PCI_READ_UB_COST);;

let BEAL_PC_READ_UB_ZERO = prove
 (`!(L:beal_series) A R S.
        beal_pc_series L /\ beal_pc_read L A R /\ beal_pc_read L A S /\
        beal_pc_read_le R S
        ==> beal_pc_read_ub L A R S (\i. &0)`,
  MESON_TAC[BEAL_PC_READ_LE_IFF_UB_ZERO]);;

(* From the definition of beal_pc_read_ub, for any R. *)
let BEAL_PC_READ_UB_REFL = prove
 (`!(L:beal_series) A R. beal_pc_read_ub L A R R (\i. &0)`,
  BEAL_PC_RLC_CITE_TAC BEAL_PCI_READ_UB_REFL);;

(* From the definition of beal_pc_read_ub, for any R, S, tt. *)
let BEAL_PC_READ_UB_TRANS = prove
 (`!(L:beal_series) A R S tt d e.
        beal_pc_read_ub L A R S d /\ beal_pc_read_ub L A S tt e
        ==> beal_pc_read_ub L A R tt (\i. d i + e i)`,
  BEAL_PC_RLC_CITE_TAC BEAL_PCI_READ_UB_TRANS);;

let BEAL_PC_READ_UB_MONO = prove
 (`!(L:beal_series) A R S R' S' d.
        beal_pc_series L /\
        beal_pc_read L A R /\ beal_pc_read L A S /\
        beal_pc_read L A R' /\ beal_pc_read L A S' /\
        beal_pc_read_ub L A R S d /\
        beal_pc_read_le R' R /\ beal_pc_read_le S S'
        ==> beal_pc_read_ub L A R' S' d`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`L:beal_series`; `A:I->beal_env`; `R':beal_probe`;
                 `R:beal_probe`] BEAL_PC_READ_UB_ZERO) THEN
  MP_TAC(ISPECL [`L:beal_series`; `A:I->beal_env`; `S:beal_probe`;
                 `S':beal_probe`] BEAL_PC_READ_UB_ZERO) THEN
  ASM_REWRITE_TAC[] THEN REPEAT DISCH_TAC THEN
  MP_TAC(ISPECL [`L:beal_series`; `A:I->beal_env`; `R:beal_probe`;
                 `S:beal_probe`; `S':beal_probe`; `d:I->real`;
                 `\i:I. &0`] BEAL_PC_READ_UB_TRANS) THEN
  ASM_REWRITE_TAC[REAL_ADD_RID; ETA_AX] THEN
  MP_TAC(ISPECL [`L:beal_series`; `A:I->beal_env`; `R':beal_probe`;
                 `R:beal_probe`; `S':beal_probe`; `\i:I. &0`;
                 `d:I->real`] BEAL_PC_READ_UB_TRANS) THEN
  ASM_REWRITE_TAC[REAL_ADD_LID; ETA_AX]);;

let BEAL_PC_READ_UB_MONO_RIGHT = prove
 (`!(L:beal_series) A R S S' d.
        beal_pc_series L /\
        beal_pc_read L A R /\ beal_pc_read L A S /\ beal_pc_read L A S' /\
        beal_pc_read_ub L A R S d /\ beal_pc_read_le S S'
        ==> beal_pc_read_ub L A R S' d`,
  ASM_SMT_TAC[BEAL_PC_READ_UB_MONO; BEAL_PC_READ_LE_REFL]);;

(* From the definition of beal_pc_read_ub. *)
let BEAL_PC_READ_UB_WEAKEN = prove
 (`!(L:beal_series) A R S d e.
        beal_pc_read_ub L A R S d /\ beal_asym_le (FST L) d e
        ==> beal_pc_read_ub L A R S e`,
  BEAL_PC_RLC_CITE_TAC BEAL_PCI_READ_UB_WEAKEN);;

let BEAL_PC_READ_UB_SUP_RIGHT = prove
 (`!(L:beal_series) A R S tt d.
        beal_pc_series L /\ beal_pc_read L A R /\ beal_pc_read L A S /\
        beal_pc_read L A tt /\ beal_pc_read_ub L A R S d
        ==> beal_pc_read_ub L A (beal_pc_read_sup R tt)
                              (beal_pc_read_sup S tt) d`,
  BEAL_PC_RLC_BRIDGE_TAC [] BEAL_PCI_READ_UB_SUP_RIGHT);;

let BEAL_PC_READ_UB_SUP_LEFT = prove
 (`!(L:beal_series) A R S tt d.
        beal_pc_series L /\ beal_pc_read L A R /\ beal_pc_read L A S /\
        beal_pc_read L A tt /\ beal_pc_read_ub L A R S d
        ==> beal_pc_read_ub L A (beal_pc_read_sup tt R)
                              (beal_pc_read_sup tt S) d`,
  BEAL_PC_RLC_BRIDGE_TAC [] BEAL_PCI_READ_UB_SUP_LEFT);;

let BEAL_PC_READ_UB_SUP = prove
 (`!(L:beal_series) A R S R' S' d e.
        beal_pc_series L /\
        beal_pc_read L A R /\ beal_pc_read L A S /\
        beal_pc_read L A R' /\ beal_pc_read L A S' /\
        beal_pc_read_ub L A R S d /\ beal_pc_read_ub L A R' S' e
        ==> beal_pc_read_ub L A (beal_pc_read_sup R R')
                                  (beal_pc_read_sup S S')
                                  (\i. d i + e i)`,
  BEAL_PC_RLC_BRIDGE_TAC [] BEAL_PCI_READ_UB_SUP);;

(* From the definition of beal_pc_read_ub. *)
let BEAL_PC_READ_UB_OF_APPROX = prove
 (`!(L:beal_series) A R S d.
        (!e. &0 < e ==> beal_pc_read_ub L A R S (\i. d i + e))
        ==> beal_pc_read_ub L A R S d`,
  REWRITE_TAC[beal_pc_read_ub; beal_pci_read_ub] THEN REPEAT STRIP_TAC THEN
  MATCH_MP_TAC BEAL_ASYM_LE_OF_FORALL_LE_ADD_CONST THEN
  X_GEN_TAC `e:real` THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `e:real`) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SPECL [`G:beal_pci_ctx`; `x:I->idx->idx`]) THEN
  ASM_REWRITE_TAC[REAL_ADD_ASSOC]);;

(* FINITE d; for d = {} both sups are bot, a reading only if beal_pc_envs A *)
let BEAL_PC_READ_UB_FINSET_SUP = prove
 (`!(L:beal_series) A (d:K->bool) R S (e:K->I->real).
        beal_pc_series L /\ beal_pc_envs A /\ FINITE d /\
        (!j. j IN d ==> beal_pc_read L A (R j) /\ beal_pc_read L A (S j)) /\
        (!j. j IN d ==> beal_pc_read_ub L A (R j) (S j) (e j))
        ==> beal_pc_read_ub L A (beal_pc_read_fsup L A d R)
                              (beal_pc_read_fsup L A d S)
                              (\i. sum d (\j. e j i))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[IMP_CONJ] THEN DISCH_TAC THEN DISCH_TAC THEN
  SPEC_TAC(`d:K->bool`,`d:K->bool`) THEN
  MATCH_MP_TAC FINITE_INDUCT_STRONG THEN
  REWRITE_TAC[BEAL_PC_READ_FSUP_CLAUSES; SUM_CLAUSES;
              BEAL_PC_READ_UB_REFL; FORALL_IN_INSERT] THEN
  MAP_EVERY X_GEN_TAC [`j:K`; `d:K->bool`] THEN
  ASM_SIMP_TAC[SUM_CLAUSES] THEN
  MP_TAC(ISPECL
   [`L:beal_series`; `A:I->beal_env`; `(R:K->beal_probe) j`;
    `(S:K->beal_probe) j`;
    `beal_pc_read_fsup (L:beal_series) A (d:K->bool) R`;
    `beal_pc_read_fsup (L:beal_series) A (d:K->bool) S`;
    `(e:K->I->real) j`; `\i:I. sum (d:K->bool) (\j. (e:K->I->real) j i)`]
   BEAL_PC_READ_UB_SUP) THEN
  ASM_SMT_TAC[BEAL_PC_READ_FSUP]);;

(* ------------------------------------------------------------------------- *)
(* Basic costs.                                                              *)
(* ------------------------------------------------------------------------- *)

let BEAL_PC_READ_COST_BOT = prove
 (`!(L:beal_series) A.
        beal_pc_series L /\
        beal_pc_envs A
        ==> beal_asym_eq (FST L) (beal_pc_read_cost L A (beal_pc_read_bot L A))
                           (\i. &0)`,
  BEAL_PC_RLC_BRIDGE_TAC [] BEAL_PCI_READ_COST_BOT);;

let BEAL_PC_READ_COST_MONO = prove
 (`!(L:beal_series) A R S.
        beal_pc_series L /\ beal_pc_read L A R /\ beal_pc_read L A S /\
        beal_pc_read_le R S
        ==> beal_asym_le (FST L) (beal_pc_read_cost L A R)
                           (beal_pc_read_cost L A S)`,
  BEAL_PC_RLC_CITE_TAC BEAL_PCI_READ_COST_MONO);;

let BEAL_PC_READ_COST_NONNEG = prove
 (`!(L:beal_series) A R.
        beal_pc_series L /\ beal_pc_read L A R
        ==> beal_asym_le (FST L) (\i. &0) (beal_pc_read_cost L A R)`,
  BEAL_PC_RLC_CITE_TAC BEAL_PCI_READ_COST_NONNEG);;

let BEAL_PC_READ_COST_RAISE = prove
 (`!(L:beal_series) A R t.
        beal_pc_series L /\ beal_pc_read L A R /\ &0 <= t
        ==> beal_asym_eq (FST L)
              (beal_pc_read_cost L A (beal_pc_read_raise L A R t))
              (\i. beal_pc_read_cost L A R i +
                   beal_pc_read_cost L A
                     (beal_pc_read_tap L A (beal_cone_up t)
                                       (\(i:I) (x:idx). x)) i)`,
  BEAL_PC_RLC_CITE_TAC BEAL_PCI_READ_COST_RAISE);;

(* f with values in any type *)
let BEAL_PC_READ_TAP_ZERO = prove
 (`!(L:beal_series) A (f:I->idx->B).
        beal_pc_series L /\ beal_pc_envs A
        ==> beal_pc_read_tap L A (vec 0) f = beal_pc_read_bot L A`,
  BEAL_PC_RLC_BRIDGE_TAC [] BEAL_PCI_READ_TAP_ZERO);;

let BEAL_PC_READ_COST_TAP_SEQ_ATOM = prove
 (`!(L:beal_series) si (X:I->idx->bool) a.
        beal_pc_series L /\ (!i. FINITE (X i) /\ ~(X i = {}))
        ==> beal_asym_eq (FST L)
              (beal_pc_read_cost L (\i. beal_cone_env_atom si (X i))
                 (beal_pc_read_tap_seq L (\i. beal_cone_env_atom si (X i))
                                       a (\(i:I) (x:idx). x)))
              (\i. beal_cone_sector_width si
                     (\r. max (beal_cone_temp r (a i)) (&0)) *
                   lib_rlog(&(CARD(X i))))`,
  BEAL_PC_RLC_CITE_TAC BEAL_PCI_READ_COST_TAP_SEQ_ATOM);;

(* f with values in any type; the cardinal is that of the image of the       *)
(* carrier                                                                   *)
let BEAL_PC_READ_TAP_SEQ_UB = prove
 (`!(L:beal_series) A si a b (f:I->idx->B).
        beal_pc_series L /\
        beal_pc_envs A /\
        eventually (\i. beal_cone_env_typed (A i) si (f i)) (FST L)
        ==> beal_pc_read_ub L A
              (beal_pc_read_tap_seq L A a f)
              (beal_pc_read_tap_seq L A b f)
              (\i. beal_cone_sector_width si
                     (\r. max (beal_cone_temp r (a i) -
                               beal_cone_temp r (b i)) (&0)) *
                   lib_rlog(&(CARD(IMAGE (f i)
                                         (beal_cone_env_carrier (A i))))))`,
  BEAL_PC_RLC_CITE_TAC BEAL_PCI_READ_TAP_SEQ_UB);;

(* c is a family of code lengths with the Kraft inequality on the range of   *)
(* f i, eventually                                                           *)
let BEAL_PC_READ_TAP_SEQ_BOUND = prove
 (`!(L:beal_series) A si a b (f:I->idx->B) (c:I->B->real).
        beal_pc_series L /\
        beal_pc_envs A /\
        eventually (\i. beal_cone_env_typed (A i) si (f i)) (FST L) /\
        eventually
         (\i. !s. FINITE s /\
                  s SUBSET IMAGE (f i) (beal_cone_env_carrier (A i))
                  ==> sum s (\y. exp(--(c i y))) <= &1) (FST L)
        ==> beal_pc_read_bound L A
              (beal_pc_read_tap_seq L A a f)
              (beal_pc_read_tap_seq L A b f)
              (\i. beal_cone_sector_width si
                     (\r. max (beal_cone_temp r (a i) -
                               beal_cone_temp r (b i)) (&0)) *
                   (sum (beal_cone_env_carrier (A i)) (\x. c i (f i x)) /
                    &(CARD(beal_cone_env_carrier (A i)))))`,
  BEAL_PC_RLC_BRIDGE_TAC [] BEAL_PCI_READ_TAP_SEQ_BOUND);;

let BEAL_PC_READ_COST_TAP_ATOM = prove
 (`!(L:beal_series) si (X:I->idx->bool) a.
        beal_pc_series L /\ (!i. FINITE (X i) /\ ~(X i = {}))
        ==> beal_asym_eq (FST L)
              (beal_pc_read_cost L (\i. beal_cone_env_atom si (X i))
                 (beal_pc_read_tap L (\i. beal_cone_env_atom si (X i))
                                   a (\(i:I) (x:idx). x)))
              (\i. beal_cone_sector_width si
                     (\r. max (beal_cone_temp r a) (&0)) *
                   lib_rlog(&(CARD(X i))))`,
  ASM_SIMP_TAC[beal_pc_read_tap; BEAL_PC_READ_COST_TAP_SEQ_ATOM]);;

let BEAL_PC_READ_TAP_UB = prove
 (`!(L:beal_series) A si a b (f:I->idx->B).
        beal_pc_series L /\
        beal_pc_envs A /\
        eventually (\i. beal_cone_env_typed (A i) si (f i)) (FST L)
        ==> beal_pc_read_ub L A
              (beal_pc_read_tap L A a f)
              (beal_pc_read_tap L A b f)
              (\i. beal_cone_sector_width si
                     (\r. max (beal_cone_temp r a -
                               beal_cone_temp r b) (&0)) *
                   lib_rlog(&(CARD(IMAGE (f i)
                                         (beal_cone_env_carrier (A i))))))`,
  ASM_SIMP_TAC[beal_pc_read_tap; BEAL_PC_READ_TAP_SEQ_UB]);;

let BEAL_PC_READ_TAP_BOUND = prove
 (`!(L:beal_series) A si a b (f:I->idx->B) (c:I->B->real).
        beal_pc_series L /\
        beal_pc_envs A /\
        eventually (\i. beal_cone_env_typed (A i) si (f i)) (FST L) /\
        eventually
         (\i. !s. FINITE s /\
                  s SUBSET IMAGE (f i) (beal_cone_env_carrier (A i))
                  ==> sum s (\y. exp(--(c i y))) <= &1) (FST L)
        ==> beal_pc_read_bound L A
              (beal_pc_read_tap L A a f)
              (beal_pc_read_tap L A b f)
              (\i. beal_cone_sector_width si
                     (\r. max (beal_cone_temp r a -
                               beal_cone_temp r b) (&0)) *
                   (sum (beal_cone_env_carrier (A i)) (\x. c i (f i x)) /
                    &(CARD(beal_cone_env_carrier (A i)))))`,
  ASM_SIMP_TAC[beal_pc_read_tap; BEAL_PC_READ_TAP_SEQ_BOUND]);;

(* ------------------------------------------------------------------------- *)
(* Substitution. R, S are readings on A and f is a family of maps from the   *)
(* carriers of B to the carriers of A, eventually local from B to A.         *)
(* ------------------------------------------------------------------------- *)

let BEAL_PC_READ_COMAP_BOT = prove
 (`!(L:beal_series) A B f.
        beal_pc_series L /\ beal_pc_envs A /\ beal_pc_envs B /\
        (!i y. y IN beal_cone_env_carrier (B i)
               ==> f i y IN beal_cone_env_carrier (A i)) /\
        eventually (\i. beal_cone_env_local (B i) (A i) (f i)) (FST L)
        ==> beal_pc_read_comap L A B (beal_pc_read_bot L A) f =
            beal_pc_read_bot L B`,
  BEAL_PC_RLC_BRIDGE_TAC [] BEAL_PCI_READ_COMAP_BOT);;

let BEAL_PC_READ_COMAP_SUP = prove
 (`!(L:beal_series) A B R S f.
        beal_pc_series L /\ beal_pc_read L A R /\ beal_pc_read L A S /\
        beal_pc_envs B /\
        (!i y. y IN beal_cone_env_carrier (B i)
               ==> f i y IN beal_cone_env_carrier (A i)) /\
        eventually (\i. beal_cone_env_local (B i) (A i) (f i)) (FST L)
        ==> beal_pc_read_comap L A B (beal_pc_read_sup R S) f =
            beal_pc_read_sup (beal_pc_read_comap L A B R f)
                                   (beal_pc_read_comap L A B S f)`,
  BEAL_PC_RLC_BRIDGE_TAC [] BEAL_PCI_READ_COMAP_SUP);;

(* g from the carriers of C to those of B, local from C to B *)
let BEAL_PC_READ_COMAP_COMAP = prove
 (`!(L:beal_series) A B C R f g.
        beal_pc_series L /\ beal_pc_read L A R /\
        beal_pc_envs B /\
        beal_pc_envs C /\
        (!i y. y IN beal_cone_env_carrier (B i)
               ==> f i y IN beal_cone_env_carrier (A i)) /\
        (!i z. z IN beal_cone_env_carrier (C i)
               ==> g i z IN beal_cone_env_carrier (B i)) /\
        eventually (\i. beal_cone_env_local (B i) (A i) (f i)) (FST L) /\
        eventually (\i. beal_cone_env_local (C i) (B i) (g i)) (FST L)
        ==> beal_pc_read_comap L B C (beal_pc_read_comap L A B R f) g =
            beal_pc_read_comap L A C R (\i z. f i (g i z))`,
  BEAL_PC_RLC_CITE_TAC BEAL_PCI_READ_COMAP_COMAP);;

let BEAL_PC_READ_COMAP_MONO = prove
 (`!(L:beal_series) A B R S f.
        beal_pc_series L /\ beal_pc_read L A R /\ beal_pc_read L A S /\
        beal_pc_envs B /\
        (!i y. y IN beal_cone_env_carrier (B i)
               ==> f i y IN beal_cone_env_carrier (A i)) /\
        eventually (\i. beal_cone_env_local (B i) (A i) (f i)) (FST L) /\
        beal_pc_read_le R S
        ==> beal_pc_read_le (beal_pc_read_comap L A B R f)
                            (beal_pc_read_comap L A B S f)`,
  BEAL_PC_RLC_CITE_TAC BEAL_PCI_READ_COMAP_MONO);;

let BEAL_PC_READ_UB_COMAP = prove
 (`!(L:beal_series) A B R S f d.
        beal_pc_series L /\ beal_pc_read L A R /\ beal_pc_read L A S /\
        beal_pc_envs B /\
        (!i y. y IN beal_cone_env_carrier (B i)
               ==> f i y IN beal_cone_env_carrier (A i)) /\
        eventually (\i. beal_cone_env_local (B i) (A i) (f i)) (FST L) /\
        beal_pc_read_ub L A R S d
        ==> beal_pc_read_ub L B (beal_pc_read_comap L A B R f)
                              (beal_pc_read_comap L A B S f) d`,
  BEAL_PC_RLC_CITE_TAC BEAL_PCI_READ_UB_COMAP);;

(* g with values in any type *)
let BEAL_PC_READ_COMAP_TAP_SEQ = prove
 (`!(L:beal_series) A B f s (g:I->idx->C).
        beal_pc_series L /\ beal_pc_envs A /\ beal_pc_envs B /\
        (!i y. y IN beal_cone_env_carrier (B i)
               ==> f i y IN beal_cone_env_carrier (A i)) /\
        eventually (\i. beal_cone_env_local (B i) (A i) (f i)) (FST L)
        ==> beal_pc_read_comap L A B (beal_pc_read_tap_seq L A s g) f =
            beal_pc_read_tap_seq L B s (\i y. g i (f i y))`,
  BEAL_PC_RLC_CITE_TAC BEAL_PCI_READ_COMAP_TAP_SEQ);;

let BEAL_PC_READ_COMAP_TAP = prove
 (`!(L:beal_series) A B f a (g:I->idx->C).
        beal_pc_series L /\ beal_pc_envs A /\ beal_pc_envs B /\
        (!i y. y IN beal_cone_env_carrier (B i)
               ==> f i y IN beal_cone_env_carrier (A i)) /\
        eventually (\i. beal_cone_env_local (B i) (A i) (f i)) (FST L)
        ==> beal_pc_read_comap L A B (beal_pc_read_tap L A a g) f =
            beal_pc_read_tap L B a (\i y. g i (f i y))`,
  REWRITE_TAC[beal_pc_read_tap; BEAL_PC_READ_COMAP_TAP_SEQ]);;

(* P a probe on si and Z, g from the carriers of A to the groups Z *)
let BEAL_PC_READ_COMAP_READ = prove
 (`!(L:beal_series) A B si Z P f g.
        beal_pc_series L /\ beal_pc_envs A /\ beal_pc_envs B /\
        beal_pc_probe L si Z P /\
        (!i y. y IN beal_cone_env_carrier (B i)
               ==> f i y IN beal_cone_env_carrier (A i)) /\
        eventually (\i. beal_cone_env_local (B i) (A i) (f i)) (FST L) /\
        (!i x. x IN beal_cone_env_carrier (A i)
               ==> g i x IN group_carrier (Z i)) /\
        eventually (\i. beal_cone_env_typed (A i) si (g i)) (FST L)
        ==> beal_pc_read_comap L A B (beal_pc_probe_read L si Z A P g) f =
            beal_pc_probe_read L si Z B P (\i y. g i (f i y))`,
  BEAL_PC_RLC_CITE_TAC BEAL_PCI_READ_COMAP_READ);;

(* f a family of bijections of the carriers, eventually isomorphisms *)
let BEAL_PC_READ_COST_COMAP = prove
 (`!(L:beal_series) A B R f.
        beal_pc_series L /\ beal_pc_read L A R /\
        beal_pc_envs B /\
        (!i. BIJ (f i) (beal_cone_env_carrier (B i))
                       (beal_cone_env_carrier (A i))) /\
        eventually (\i. beal_cone_env_is_iso (B i) (A i) (f i)) (FST L)
        ==> beal_asym_eq (FST L)
              (beal_pc_read_cost L B (beal_pc_read_comap L A B R f))
              (beal_pc_read_cost L A R)`,
  BEAL_PC_RLC_CITE_TAC BEAL_PCI_READ_COST_COMAP);;

(* ------------------------------------------------------------------------- *)
(* Products, decoupling and fresh variables. The left and the right reading  *)
(* on a product are the constants beal_pc_read_left, beal_pc_read_right of   *)
(* Beal/beal_probe_calculus_definitions.ml.                                  *)
(* ------------------------------------------------------------------------- *)

(* left of a sup (the instance of BEAL_PC_READ_COMAP_SUP at the projection)  *)
let BEAL_PC_READ_LEFT_SUP = prove
 (`!(L:beal_series) A B R S.
        beal_pc_series L /\ beal_pc_read L A R /\ beal_pc_read L A S /\
        beal_pc_envs B
        ==> beal_pc_read_left L A B (beal_pc_read_sup R S) =
            beal_pc_read_sup (beal_pc_read_left L A B R)
                             (beal_pc_read_left L A B S)`,
  ASM_SIMP_TAC[beal_pc_read_left; BEAL_PC_READ_COMAP_SUP; BEAL_PC_READ_ENVS;
    BEAL_PCI_READ_PRODUCT_ENVS_PROD; BEAL_CONE_ENV_LOCAL_FST; EVENTUALLY_TRUE;
    BEAL_CONE_ENV_PROD; TR_BASIC_IXPROD_FST_SND]);;

let BEAL_PC_READ_COST_PROD = prove
 (`!(L:beal_series) A B R S.
        beal_pc_series L /\ beal_pc_read L A R /\ beal_pc_read L B S
        ==> beal_asym_eq (FST L)
              (beal_pc_read_cost L (\i. beal_cone_env_prod (A i) (B i))
                 (beal_pc_read_sup
                    (beal_pc_read_left L A B R)
                    (beal_pc_read_right L A B S)))
              (\i. beal_pc_read_cost L A R i +
                   beal_pc_read_cost L B S i)`,
  BEAL_PC_RLC_BRIDGE_TAC [] BEAL_PCI_READ_COST_PROD);;

(* The index set is a finite set J of idx (J = {} gives                      *)
(* BEAL_PC_READ_COST_BOT on the one-point environment)                       *)
let BEAL_PC_READ_COST_PI = prove
 (`!(L:beal_series) J (A:idx->I->beal_env) R.
        beal_pc_series L /\ FINITE J /\
        (!j. j IN J ==> beal_pc_read L (A j) (R j))
        ==> beal_asym_eq (FST L)
              (beal_pc_read_cost L (\i. beal_cone_env_pi J (\j. A j i))
                 (beal_pc_read_fsup L (\i. beal_cone_env_pi J (\j. A j i)) J
                    (\j. beal_pc_read_comap L (A j)
                           (\i. beal_cone_env_pi J (\j. A j i)) (R j)
                           (\i x. ixapp J x j))))
              (\i. sum J (\j. beal_pc_read_cost L (A j) (R j) i))`,
  BEAL_PC_RLC_BRIDGE_PRE_TAC
   (SUBGOAL_THEN
     `beal_pc_envs (\i:I. beal_cone_env_pi J (\j. (A:idx->I->beal_env) j i))`
    ASSUME_TAC THENL
     [ASM_SMT_TAC[BEAL_PCI_READ_PRODUCT_ENVS_PI; BEAL_PCI_READ_ENVS];
      ALL_TAC])
   [] BEAL_PCI_READ_COST_PI);;

let BEAL_PC_READ_COST_LEFT = prove
 (`!(L:beal_series) A B R.
        beal_pc_series L /\ beal_pc_read L A R /\ beal_pc_envs B
        ==> beal_asym_eq (FST L)
              (beal_pc_read_cost L (\i. beal_cone_env_prod (A i) (B i))
                 (beal_pc_read_left L A B R))
              (beal_pc_read_cost L A R)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_PC_READ_ENVS) THEN
  MP_TAC(ISPECL [`L:beal_series`; `A:I->beal_env`; `B:I->beal_env`;
                 `R:beal_probe`; `beal_pc_read_bot (L:beal_series) B`]
        BEAL_PC_READ_COST_PROD) THEN
  MP_TAC(ISPECL [`L:beal_series`; `B:I->beal_env`] BEAL_PC_READ_COST_BOT) THEN
  MP_TAC(ISPECL [`L:beal_series`; `B:I->beal_env`;
                 `\i:I. beal_cone_env_prod ((A:I->beal_env) i) (B i)`;
                 `\i:I. ixsnd`] BEAL_PC_READ_COMAP_BOT) THEN
  ASM_SIMP_TAC[BEAL_PC_READ_BOT; BEAL_PCI_READ_PRODUCT_ENVS_PROD;
    BEAL_CONE_ENV_LOCAL_SND; EVENTUALLY_TRUE; BEAL_CONE_ENV_PROD;
    TR_BASIC_IXPROD_FST_SND; GSYM beal_pc_read_right; BEAL_PC_READ_SUP_BOT;
    BEAL_PC_READ_LEFT] THEN
  REPEAT DISCH_TAC THEN BEAL_ASYM_ASM_ARITH_TAC[]);;

let BEAL_PC_READ_COST_RIGHT = prove
 (`!(L:beal_series) A B S.
        beal_pc_series L /\ beal_pc_envs A /\ beal_pc_read L B S
        ==> beal_asym_eq (FST L)
              (beal_pc_read_cost L (\i. beal_cone_env_prod (A i) (B i))
                 (beal_pc_read_right L A B S))
              (beal_pc_read_cost L B S)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_PC_READ_ENVS) THEN
  MP_TAC(ISPECL [`L:beal_series`; `A:I->beal_env`; `B:I->beal_env`;
                 `beal_pc_read_bot (L:beal_series) A`; `S:beal_probe`]
        BEAL_PC_READ_COST_PROD) THEN
  MP_TAC(SPEC_ALL BEAL_PC_READ_COST_BOT) THEN
  MP_TAC(ISPECL [`L:beal_series`; `A:I->beal_env`;
                 `\i:I. beal_cone_env_prod ((A:I->beal_env) i) (B i)`;
                 `\i:I. ixfst`] BEAL_PC_READ_COMAP_BOT) THEN
  ASM_SIMP_TAC[BEAL_PC_READ_BOT; BEAL_PCI_READ_PRODUCT_ENVS_PROD;
    BEAL_CONE_ENV_LOCAL_FST; EVENTUALLY_TRUE; BEAL_CONE_ENV_PROD;
    TR_BASIC_IXPROD_FST_SND; GSYM beal_pc_read_left; BEAL_PC_READ_BOT_SUP;
    BEAL_PC_READ_RIGHT] THEN
  REPEAT DISCH_TAC THEN BEAL_ASYM_ASM_ARITH_TAC[]);;

let BEAL_PC_READ_COST_DECOUPLE = prove
 (`!(L:beal_series) A B S tt R D.
        beal_pc_series L /\ beal_pc_read L A S /\ beal_pc_read L B tt /\
        beal_pc_read L (\i. beal_cone_env_prod (A i) (B i)) R /\
        beal_pc_read L B D /\
        beal_pc_read_le (beal_pc_read_right L A B tt) R /\
        beal_pc_read_le (beal_pc_read_left L A B S)
          (beal_pc_read_sup R
             (beal_pc_read_right L A B D))
        ==> beal_asym_le (FST L)
              (\i. beal_pc_read_cost L A S i + beal_pc_read_cost L B tt i)
              (beal_pc_read_cost L (\i. beal_cone_env_prod (A i) (B i)) R)`,
  BEAL_PC_RLC_BRIDGE_TAC [] BEAL_PCI_READ_COST_DECOUPLE);;

let BEAL_PC_READ_COST_DECOUPLE_P = prove
 (`!(L:beal_series) A B S tt R D.
        beal_pc_series L /\ beal_pc_read L A S /\ beal_pc_read L B tt /\
        beal_pc_read L (\i. beal_cone_env_prod (A i) (B i)) R /\
        beal_pc_read L A D /\
        beal_pc_read_le (beal_pc_read_left L A B S) R /\
        beal_pc_read_le (beal_pc_read_right L A B tt)
          (beal_pc_read_sup R
             (beal_pc_read_left L A B D))
        ==> beal_asym_le (FST L)
              (\i. beal_pc_read_cost L A S i + beal_pc_read_cost L B tt i)
              (beal_pc_read_cost L (\i. beal_cone_env_prod (A i) (B i)) R)`,
  BEAL_PC_RLC_BRIDGE_TAC [] BEAL_PCI_READ_COST_DECOUPLE_P);;

let BEAL_PC_READ_UB_FRESH = prove
 (`!(L:beal_series) A B R S D tt E d e.
        beal_pc_series L /\ beal_pc_read L A R /\ beal_pc_read L A S /\
        beal_pc_read L A D /\ beal_pc_read L B tt /\
        beal_pc_read L (\i. beal_cone_env_prod (A i) (B i)) E /\
        beal_pc_read_ub L (\i. beal_cone_env_prod (A i) (B i)) E
          (beal_pc_read_bot L (\i. beal_cone_env_prod (A i) (B i))) e /\
        beal_pc_read_le (beal_pc_read_right L A B tt)
          (beal_pc_read_sup E
             (beal_pc_read_left L A B D)) /\
        beal_pc_read_ub L (\i. beal_cone_env_prod (A i) (B i))
          (beal_pc_read_left L A B R)
          (beal_pc_read_sup
             (beal_pc_read_left L A B S) E) d
        ==> beal_pc_read_ub L A R S
              (\i. d i + (e i - beal_pc_read_cost L B tt i))`,
  BEAL_PC_RLC_BRIDGE_TAC [] BEAL_PCI_READ_UB_FRESH);;

let BEAL_PC_READ_BOUND_FRESH = prove
 (`!(L:beal_series) A B R S D tt E d e.
        beal_pc_series L /\ beal_pc_read L A R /\ beal_pc_read L A S /\
        beal_pc_read L A D /\ beal_pc_read L B tt /\
        beal_pc_read L (\i. beal_cone_env_prod (A i) (B i)) E /\
        beal_pc_read_bound L (\i. beal_cone_env_prod (A i) (B i)) E
          (beal_pc_read_bot L (\i. beal_cone_env_prod (A i) (B i))) e /\
        beal_pc_read_le (beal_pc_read_right L A B tt)
          (beal_pc_read_sup E
             (beal_pc_read_left L A B D)) /\
        beal_pc_read_bound L (\i. beal_cone_env_prod (A i) (B i))
          (beal_pc_read_left L A B R)
          (beal_pc_read_sup
             (beal_pc_read_left L A B S) E) d
        ==> beal_pc_read_bound L A R S
              (\i. d i + (e i - beal_pc_read_cost L B tt i))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `beal_pc_envs (A:I->beal_env) /\ beal_pc_envs (B:I->beal_env)`
  STRIP_ASSUME_TAC THENL [ASM_SMT_TAC[BEAL_PC_READ_ENVS]; ALL_TAC] THEN
  SUBGOAL_THEN
   `beal_pc_read_bound (L:beal_series) (\i. beal_cone_env_prod (A i) (B i))
      (beal_pc_read_sup (beal_pc_read_left L A B R) E)
      (beal_pc_read_left L A B S) (\i. d i + e i)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC BEAL_PC_READ_BOUND_TRANS THEN
    EXISTS_TAC
     `beal_pc_read_sup (beal_pc_read_left (L:beal_series) A B S) E` THEN
    CONJ_TAC THENL
     [MP_TAC(ISPECL
       [`L:beal_series`;
        `\i:I. beal_cone_env_prod ((A:I->beal_env) i) (B i)`;
        `beal_pc_read_left (L:beal_series) A B R`;
        `beal_pc_read_sup (beal_pc_read_left (L:beal_series) A B S) E`;
        `E:beal_probe`; `d:I->real`] BEAL_PC_READ_BOUND_SUP_RIGHT) THEN
      ASM_REWRITE_TAC[BEAL_PC_READ_SUP_ASSOC; BEAL_PC_READ_SUP_IDEM];
      ASM_SMT_TAC[BEAL_PC_READ_BOUND_SUP_LEFT; BEAL_PC_READ_LEFT;
        BEAL_PC_READ_SUP_BOT]];
    ALL_TAC] THEN
  REWRITE_TAC[beal_pc_read_bound] THEN X_GEN_TAC `U:beal_probe` THEN
  DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `beal_pc_read_left (L:beal_series) A B U` o
    GEN_REWRITE_RULE I [beal_pc_read_bound]) THEN
  ASM_SIMP_TAC[BEAL_PC_READ_LEFT] THEN
  SUBGOAL_THEN
   `beal_pc_read_sup
      (beal_pc_read_sup (beal_pc_read_left (L:beal_series) A B R) E)
      (beal_pc_read_left L A B U) =
    beal_pc_read_sup (beal_pc_read_left L A B (beal_pc_read_sup R U)) E /\
    beal_pc_read_sup (beal_pc_read_left L A B S)
                     (beal_pc_read_left L A B U) =
    beal_pc_read_left L A B (beal_pc_read_sup S U)`
  (CONJUNCTS_THEN SUBST1_TAC) THENL
   [ASM_SIMP_TAC[BEAL_PC_READ_LEFT_SUP; beal_pc_read_sup; FUN_EQ_THM] THEN
    CONV_TAC TAUT;
    ALL_TAC] THEN
  DISCH_TAC THEN
  MP_TAC(ISPECL
   [`L:beal_series`; `A:I->beal_env`; `B:I->beal_env`;
    `beal_pc_read_sup (R:beal_probe) U`; `tt:beal_probe`;
    `beal_pc_read_sup
       (beal_pc_read_left (L:beal_series) A B (beal_pc_read_sup R U)) E`;
    `D:beal_probe`] BEAL_PC_READ_COST_DECOUPLE_P) THEN
  MP_TAC(ISPECL
   [`L:beal_series`; `A:I->beal_env`; `B:I->beal_env`;
    `beal_pc_read_sup (S:beal_probe) U`] BEAL_PC_READ_COST_LEFT) THEN
  ASM_SIMP_TAC[BEAL_PC_READ_SUP; BEAL_PC_READ_LEFT;
               BEAL_PC_READ_LE_SUP_LEFT] THEN
  DISCH_TAC THEN ANTS_TAC THENL
   [ASM_SMT_TAC[BEAL_PC_READ_LE_TRANS; BEAL_PC_READ_SUP_MONO;
      BEAL_PC_READ_LE_SUP_RIGHT; BEAL_PC_READ_LE_REFL];
    DISCH_TAC THEN BEAL_ASYM_ASM_ARITH_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* Reading comparison by defect. P, Q are probes on Y in the sector si and f *)
(* is a family of maps from the carriers of A to the groups Y, eventually    *)
(* typed in the sector.                                                      *)
(* ------------------------------------------------------------------------- *)

let BEAL_PC_PROBE_COST_READ_ID = prove
 (`!(L:beal_series) si Y P.
        beal_pc_series L /\ beal_pc_probe L si Y P
        ==> beal_asym_eq (FST L)
              (beal_pc_read_cost L
                 (\i. beal_cone_env_atom si (group_carrier (Y i)))
                 (beal_pc_probe_read L si Y
                    (\i. beal_cone_env_atom si (group_carrier (Y i)))
                    P (\i x. x)))
              (beal_pc_probe_defect L si Y P
                 (beal_pc_probe_tap L si Y (vec 0)))`,
  BEAL_PC_RLC_BRIDGE_TAC [] BEAL_PCI_PROBE_COST_READ_ID);;

(* The defect bound *)
let BEAL_PC_PROBE_READ_UB = prove
 (`!(L:beal_series) si Y A P Q f.
        beal_pc_series L /\
        beal_pc_envs A /\
        beal_pc_probe L si Y P /\ beal_pc_probe L si Y Q /\
        (!i c. c IN beal_cone_env_carrier (A i)
               ==> f i c IN group_carrier (Y i)) /\
        eventually (\i. beal_cone_env_typed (A i) si (f i)) (FST L)
        ==> beal_pc_read_ub L A
              (beal_pc_probe_read L si Y A P f)
              (beal_pc_probe_read L si Y A Q f)
              (beal_pc_probe_defect L si Y P Q)`,
  BEAL_PC_RLC_BRIDGE_TAC [] BEAL_PCI_PROBE_READ_UB);;

let BEAL_PC_PROBE_READ_UB_BOT = prove
 (`!(L:beal_series) si Y A P f.
        beal_pc_series L /\
        beal_pc_envs A /\
        beal_pc_probe L si Y P /\
        (!i c. c IN beal_cone_env_carrier (A i)
               ==> f i c IN group_carrier (Y i)) /\
        eventually (\i. beal_cone_env_typed (A i) si (f i)) (FST L)
        ==> beal_pc_read_ub L A
              (beal_pc_probe_read L si Y A P f)
              (beal_pc_read_bot L A)
              (beal_pc_probe_defect L si Y P
                 (beal_pc_probe_tap L si Y (vec 0)))`,
  BEAL_PC_RLC_BRIDGE_TAC [] BEAL_PCI_PROBE_READ_UB_BOT);;

let BEAL_PC_PROBE_READ_MONO = prove
 (`!(L:beal_series) si Y A P Q f.
        beal_pc_series L /\
        beal_pc_envs A /\
        beal_pc_probe L si Y P /\ beal_pc_probe L si Y Q /\
        (!i c. c IN beal_cone_env_carrier (A i)
               ==> f i c IN group_carrier (Y i)) /\
        eventually (\i. beal_cone_env_typed (A i) si (f i)) (FST L) /\
        beal_pc_probe_le P Q
        ==> beal_pc_read_le (beal_pc_probe_read L si Y A P f)
                            (beal_pc_probe_read L si Y A Q f)`,
  ASM_SMT_TAC[BEAL_PC_READ_LE_IFF; BEAL_PC_READ_NORMAL; BEAL_PC_PROBE_READ;
    beal_pc_world_sees; BEAL_PC_WORLD_SEES_READ; beal_pc_probe_le;
    beal_pc_world_has]);;

let BEAL_PC_PROBE_READ_SUP = prove
 (`!(L:beal_series) si Y A P Q f.
        beal_pc_series L /\
        beal_pc_envs A /\
        beal_pc_probe L si Y P /\ beal_pc_probe L si Y Q /\
        (!i c. c IN beal_cone_env_carrier (A i)
               ==> f i c IN group_carrier (Y i)) /\
        eventually (\i. beal_cone_env_typed (A i) si (f i)) (FST L)
        ==> beal_pc_probe_read L si Y A
              (beal_pc_probe_sup P Q) f =
            beal_pc_read_sup (beal_pc_probe_read L si Y A P f)
                                   (beal_pc_probe_read L si Y A Q f)`,
  BEAL_PC_RLC_BRIDGE_TAC [] BEAL_PCI_PROBE_READ_SUP);;

let BEAL_PC_PROBE_READ_TAP = prove
 (`!(L:beal_series) si Y A a f.
        beal_pc_series L /\
        beal_pc_envs A /\ beal_pc_groups Y /\
        (!i c. c IN beal_cone_env_carrier (A i)
               ==> f i c IN group_carrier (Y i)) /\
        eventually (\i. beal_cone_env_typed (A i) si (f i)) (FST L)
        ==> beal_pc_probe_read L si Y A (beal_pc_probe_tap L si Y a) f =
            beal_pc_read_tap L A a f`,
  BEAL_PC_RLC_CITE_TAC BEAL_PCI_PROBE_READ_TAP);;

(* The maps agree eventually, on the carriers *)
let BEAL_PC_PROBE_READ_CONGR = prove
 (`!(L:beal_series) si Y A P f g.
        beal_pc_series L /\
        beal_pc_envs A /\
        beal_pc_probe L si Y P /\
        (!i c. c IN beal_cone_env_carrier (A i)
               ==> f i c IN group_carrier (Y i)) /\
        (!i c. c IN beal_cone_env_carrier (A i)
               ==> g i c IN group_carrier (Y i)) /\
        eventually (\i. beal_cone_env_typed (A i) si (f i)) (FST L) /\
        eventually
         (\i. !c. c IN beal_cone_env_carrier (A i) ==> f i c = g i c) (FST L)
        ==> beal_pc_probe_read L si Y A P f = beal_pc_probe_read L si Y A P g`,
  BEAL_PC_RLC_CITE_TAC BEAL_PCI_PROBE_READ_CONGR);;

(* ------------------------------------------------------------------------- *)
(* Joint convexity.                                                          *)
(* ------------------------------------------------------------------------- *)

let BEAL_PC_READ_INTERP_COST = prove
 (`!(L:beal_series) A t R0 R1 Rm.
        beal_pc_series L /\ beal_pc_read L A R0 /\
        beal_pc_read L A R1 /\ beal_pc_read L A Rm /\
        beal_pc_read_interp L A t R0 R1 Rm /\ &0 <= t /\ t <= &1
        ==> beal_asym_le (FST L) (beal_pc_read_cost L A Rm)
              (\i. (&1 - t) * beal_pc_read_cost L A R0 i +
                   t * beal_pc_read_cost L A R1 i)`,
  BEAL_PC_RLC_CITE_TAC BEAL_PCI_READ_INTERP_COST);;

let BEAL_PC_READ_INTERP_MONO = prove
 (`!(L:beal_series) A t R0 R1 Rm S0 S1 Sm.
        beal_pc_series L /\
        beal_pc_read L A R0 /\ beal_pc_read L A R1 /\
        beal_pc_read L A Rm /\ beal_pc_read L A S0 /\
        beal_pc_read L A S1 /\ beal_pc_read L A Sm /\
        beal_pc_read_interp L A t R0 R1 Rm /\
        beal_pc_read_le R0 S0 /\ beal_pc_read_le R1 S1 /\
        beal_pc_read_le Sm Rm
        ==> beal_pc_read_interp L A t S0 S1 Sm`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[beal_pc_read_interp; beal_pci_read_interp; GSYM beal_pc_read;
    GSYM beal_pc_read_ub] THEN
  STRIP_TAC THEN X_GEN_TAC `e:real` THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `e:real`) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `U0:beal_probe` (X_CHOOSE_THEN `U1:beal_probe`
   (X_CHOOSE_THEN `Um:beal_probe` STRIP_ASSUME_TAC))) THEN
  MAP_EVERY EXISTS_TAC
   [`U0:beal_probe`; `U1:beal_probe`; `Um:beal_probe`] THEN
  ASM_SMT_TAC[BEAL_PC_READ_UB_MONO; BEAL_PC_READ_LE_REFL]);;

let BEAL_PC_READ_INTERP_LE_SUP = prove
 (`!(L:beal_series) A t R0 R1 Rm.
        beal_pc_series L /\ beal_pc_read L A R0 /\
        beal_pc_read L A R1 /\ beal_pc_read L A Rm /\
        beal_pc_read_interp L A t R0 R1 Rm /\ &0 <= t /\ t <= &1
        ==> beal_pc_read_le Rm (beal_pc_read_sup R0 R1)`,
  BEAL_PC_RLC_BRIDGE_TAC [] BEAL_PCI_READ_INTERP_LE_SUP);;

(* Any real t *)
let BEAL_PC_READ_INTERP_REFL = prove
 (`!(L:beal_series) A t R.
        beal_pc_series L /\ beal_pc_read L A R
        ==> beal_pc_read_interp L A t R R R`,
  BEAL_PC_RLC_CITE_TAC BEAL_PCI_READ_INTERP_REFL);;

let BEAL_PC_READ_INTERP_SUP = prove
 (`!(L:beal_series) A t R0 R1 Rm S0 S1 Sm.
        beal_pc_series L /\
        beal_pc_read L A R0 /\ beal_pc_read L A R1 /\
        beal_pc_read L A Rm /\ beal_pc_read L A S0 /\
        beal_pc_read L A S1 /\ beal_pc_read L A Sm /\
        beal_pc_read_interp L A t R0 R1 Rm /\
        beal_pc_read_interp L A t S0 S1 Sm
        ==> beal_pc_read_interp L A t
              (beal_pc_read_sup R0 S0) (beal_pc_read_sup R1 S1)
              (beal_pc_read_sup Rm Sm)`,
  BEAL_PC_RLC_BRIDGE_TAC [] BEAL_PCI_READ_INTERP_SUP);;

(* FINITE d; for d = {} it is BEAL_PC_READ_INTERP_REFL at bot, which holds   *)
(* only if beal_pc_envs A                                                    *)
let BEAL_PC_READ_INTERP_FINSET_SUP = prove
 (`!(L:beal_series) A t (d:K->bool) R0 R1 Rm.
        beal_pc_series L /\ beal_pc_envs A /\ FINITE d /\
        (!j. j IN d ==> beal_pc_read L A (R0 j) /\ beal_pc_read L A (R1 j) /\
                        beal_pc_read L A (Rm j)) /\
        (!j. j IN d ==> beal_pc_read_interp L A t (R0 j) (R1 j) (Rm j))
        ==> beal_pc_read_interp L A t
              (beal_pc_read_fsup L A d R0) (beal_pc_read_fsup L A d R1)
              (beal_pc_read_fsup L A d Rm)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[IMP_CONJ] THEN DISCH_TAC THEN DISCH_TAC THEN
  SPEC_TAC(`d:K->bool`,`d:K->bool`) THEN
  MATCH_MP_TAC FINITE_INDUCT_STRONG THEN
  REWRITE_TAC[BEAL_PC_READ_FSUP_CLAUSES; FORALL_IN_INSERT; NOT_IN_EMPTY] THEN
  ASM_SMT_TAC[BEAL_PC_READ_INTERP_REFL; BEAL_PC_READ_BOT;
    BEAL_PC_READ_INTERP_SUP; BEAL_PC_READ_FSUP]);;

(* The approximating readings are readings on A *)
let BEAL_PC_READ_INTERP_OF_APPROX = prove
 (`!(L:beal_series) A t R0 R1 Rm.
        beal_pc_series L /\
        beal_pc_read L A R0 /\ beal_pc_read L A R1 /\
        beal_pc_read L A Rm /\
        (!e. &0 < e
             ==> ?S0 S1 Sm.
                    beal_pc_read L A S0 /\ beal_pc_read L A S1 /\
                    beal_pc_read L A Sm /\
                    beal_pc_read_interp L A t S0 S1 Sm /\
                    beal_pc_read_ub L A S0 R0 (\i. e) /\
                    beal_pc_read_ub L A S1 R1 (\i. e) /\
                    beal_pc_read_ub L A Rm Sm (\i. e))
        ==> beal_pc_read_interp L A t R0 R1 Rm`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[beal_pc_read_interp; beal_pci_read_interp; GSYM beal_pc_read;
    GSYM beal_pc_read_ub] THEN
  STRIP_TAC THEN X_GEN_TAC `e:real` THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `e / &2`) THEN ASM_REWRITE_TAC[REAL_HALF] THEN
  DISCH_THEN(X_CHOOSE_THEN `S0:beal_probe` (X_CHOOSE_THEN `S1:beal_probe`
   (X_CHOOSE_THEN `Sm:beal_probe` STRIP_ASSUME_TAC))) THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `e / &2`) THEN ASM_REWRITE_TAC[REAL_HALF] THEN
  DISCH_THEN(X_CHOOSE_THEN `U0:beal_probe` (X_CHOOSE_THEN `U1:beal_probe`
   (X_CHOOSE_THEN `Um:beal_probe` STRIP_ASSUME_TAC))) THEN
  MAP_EVERY EXISTS_TAC
   [`U0:beal_probe`; `U1:beal_probe`; `Um:beal_probe`] THEN
  ASM_REWRITE_TAC[] THEN
  CONJ_TAC THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [MP_TAC(ISPECL [`L:beal_series`; `A:I->beal_env`; `U0:beal_probe`;
                   `S0:beal_probe`; `R0:beal_probe`; `\i:I. e / &2`;
                   `\i:I. e / &2`] BEAL_PC_READ_UB_TRANS);
    MP_TAC(ISPECL [`L:beal_series`; `A:I->beal_env`; `U1:beal_probe`;
                   `S1:beal_probe`; `R1:beal_probe`; `\i:I. e / &2`;
                   `\i:I. e / &2`] BEAL_PC_READ_UB_TRANS);
    MP_TAC(ISPECL [`L:beal_series`; `A:I->beal_env`; `Rm:beal_probe`;
                   `Sm:beal_probe`; `Um:beal_probe`; `\i:I. e / &2`;
                   `\i:I. e / &2`] BEAL_PC_READ_UB_TRANS)] THEN
  ASM_REWRITE_TAC[REAL_HALF]);;

(* f with values in any type; any real t *)
let BEAL_PC_READ_INTERP_TAP = prove
 (`!(L:beal_series) A t a b c (f:I->idx->B).
        beal_pc_series L /\
        beal_pc_envs A /\
        c = (&1 - t) % a + t % b
        ==> beal_pc_read_interp L A t
              (beal_pc_read_tap L A a f) (beal_pc_read_tap L A b f)
              (beal_pc_read_tap L A c f)`,
  BEAL_PC_RLC_CITE_TAC BEAL_PCI_READ_INTERP_TAP);;

let BEAL_PC_READ_INTERP_READ_SHIFT = prove
 (`!(L:beal_series) A si Y P t a b c f.
        beal_pc_series L /\
        beal_pc_envs A /\
        beal_pc_probe L si Y P /\
        (!i x. x IN beal_cone_env_carrier (A i)
               ==> f i x IN group_carrier (Y i)) /\
        eventually (\i. beal_cone_env_typed (A i) si (f i)) (FST L) /\
        c = (&1 - t) % a + t % b
        ==> beal_pc_read_interp L A t
              (beal_pc_probe_read L si Y A
                 (beal_pc_probe_shift L si Y P a) f)
              (beal_pc_probe_read L si Y A
                 (beal_pc_probe_shift L si Y P b) f)
              (beal_pc_probe_read L si Y A
                 (beal_pc_probe_shift L si Y P c) f)`,
  BEAL_PC_RLC_CITE_TAC BEAL_PCI_READ_INTERP_READ_SHIFT);;

type_invention_error := false;;
