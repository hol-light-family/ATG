(* ========================================================================= *)
(* The public laws of the probe calculus: the probe of a body                *)
(* (beal_pc_probe_of_body) and the readings that are realized by a body      *)
(* (beal_pc_read_realizes), the tensor interface of the reading calculus.    *)
(*                                                                           *)
(* Inputs: Beal/beal_probe_calculus_definitions.ml (all public constants;    *)
(* beal_pc_probe_of_body and beal_pc_read_realizes are defined there);       *)
(* Beal/beal_probe_calculus_validity.ml (beal_pc_valid). No statement or     *)
(* proof here uses a law of Beal/beal_probe_calculus_reading_laws.ml. By the *)
(* needs lines below the file loads the files of the internal model whose    *)
(* statements the proofs cite (the definitions file loads them already; no   *)
(* file of the model needs a file of the public laws).                       *)
(*                                                                           *)
(* The theorems. On the probe of a body: BEAL_PC_PROBE_OF_BODY,              *)
(* BEAL_PC_PROBE_LEN_OF_BODY, _RES_OF_BODY, _SHIFT_SEQ_OF_BODY,              *)
(* _REALIZES_READ_OF_BODY. On readings realized by bodies:                   *)
(* BEAL_PC_READ_REALIZES_BOT, _TAP, _SUP, _FINSET_SUP, _COST, _COMAP,        *)
(* _ADD_TAP_ZERO, _CONGR, _OF_FRAME, _UB, _LE.                               *)
(*                                                                           *)
(* Encoding.                                                                 *)
(* - The series is L:beal_series with beal_pc_series L; its net is FST L and *)
(*   its price model at i is SND L i; eventually along the net is            *)
(*   eventually p (FST L).                                                   *)
(* - A family of finite abelian groups is X:I->(idx)group with               *)
(*   beal_pc_groups X; its carriers are group_carrier (X i). A family of     *)
(*   environments with finite nonempty carriers is A:I->beal_env with        *)
(*   beal_pc_envs A; its carriers are beal_cone_env_carrier (A i).           *)
(* - A family of bodies is b:I->beal_body with !i. beal_cone_body (SND L i)  *)
(*   (carrier i) (b i), for ALL i. The zero body, the sum of two bodies, the *)
(*   sum over a finite set d, the comap along f, the shift by a and the tap  *)
(*   body are beal_cone_body_zero M C, beal_cone_body_add M C b c,           *)
(*   beal_cone_body_sum M C d b, beal_cone_body_comap M C D b f (b on C, the *)
(*   result on D), beal_cone_body_shift M C b a, beal_cone_body_tap M C a f  *)
(*   (M the price model, C the carrier); equality and order of bodies are =  *)
(*   and SUBSET; further beal_cone_body_frame_le M C b c d,                  *)
(*   beal_cone_body_cost M C b A.                                            *)
(* - A probe and a reading are normalized predicates: equality of probes is  *)
(*   =; the order, the sup, the bottom element and the finite sup of         *)
(*   readings are beal_pc_read_le R S, beal_pc_read_sup R S,                 *)
(*   beal_pc_read_bot L A, beal_pc_read_fsup L A d R.                        *)
(* - Asymptotic quantities are representatives: an equation for a length or  *)
(*   a cost is beal_asym_eq (FST L) .. f; an upper bound is                  *)
(*   beal_pc_read_ub L A R S d with d:I->real.                               *)
(* - A family of maps into ARBITRARY types (BEAL_PC_READ_REALIZES_TAP,       *)
(*   _ADD_TAP_ZERO) is f:I->idx->B with a type variable B and no typing; a   *)
(*   family of maps between carriers (BEAL_PC_PROBE_REALIZES_READ_OF_BODY,   *)
(*   BEAL_PC_READ_REALIZES_COMAP) is f:I->idx->idx with !i y. y IN .. ==> f  *)
(*   i y IN .. .                                                             *)
(* - No statement of this file mentions a world or a value of a world.       *)
(*   beal_pc_read_realizes, beal_pc_read_ub, beal_pc_read_cost,              *)
(*   beal_pc_probe_len are NOT normalized: every law about them has the      *)
(*   typing of its probes, readings and bodies as hypotheses (they speak of  *)
(*   a chosen representative, which is unspecified for a predicate that is   *)
(*   not a probe or a reading).                                              *)
(* - beal_pc_probe_of_body L si X b is defined for every family b (it is     *)
(*   the tap at 0 when b is not valid); the laws about it have the           *)
(*   hypothesis beal_pc_valid L X b. The typing BEAL_PC_PROBE_OF_BODY holds  *)
(*   without it.                                                             *)
(* - BEAL_PC_READ_REALIZES_FINSET_SUP: the index set is d:B->bool with       *)
(*   FINITE d, for any type B; the hypothesis beal_pc_envs A is explicit     *)
(*   because for d = {} no reading R j carries it (the sup is then bot). The *)
(*   readings and bodies are typed for j IN d only.                          *)
(* - BEAL_PC_READ_REALIZES_CONGR, _OF_FRAME, _UB, _LE: the second family c   *)
(*   is typed for all i like b.                                              *)
(* - The typing of the operations on readings that occur here                *)
(*   (beal_pc_read_sup, beal_pc_read_bot, beal_pc_read_fsup,                 *)
(*   beal_pc_read_tap_seq, beal_pc_read_tap, beal_pc_read_comap,             *)
(*   beal_pc_probe_read) is in the files of                                  *)
(*   Beal/beal_probe_calculus_reading_laws.ml.                               *)
(*                                                                           *)
(* Proofs. The 16 laws are proved from the statements of the internal model  *)
(* with the same names (BEAL_PC_... from BEAL_PCI_...; the tactics are       *)
(* below). 13 ARE the internal statement after unfolding                     *)
(* (BEAL_PC_TA_CITE_TAC).                                                    *)
(* BEAL_PC_READ_REALIZES_BOT, _SUP, _FINSET_SUP have a bot, a sup or a       *)
(* finite sup of readings and go through BEAL_PC_TA_BRIDGE_TAC with the      *)
(* bridges BEAL_PCI_READ_SUP_PRED, BEAL_PCI_READ_BOT_PRED (the internal sup  *)
(* and bot of readings are the sup and bot of predicates). The internal      *)
(* statements are proved in the files of the model.                          *)
(* Arithmetic priority: real.                                                *)
(* ========================================================================= *)
(* Pruned for this repository: 16 of the 20 theorems of this file are kept.  *)

type_invention_error := false;;
needs "Beal/pbeal_prelude.ml";;
needs "Beal/beal_prelude.ml";;
needs "Beal/beal_probe_calculus_definitions.ml";;
needs "Beal/beal_probe_calculus_saturation_world.ml";;
needs "Beal/beal_probe_calculus_constructors.ml";;
needs "Beal/beal_probe_calculus_read_logic.ml";;
needs "Beal/beal_probe_calculus_read_realization.ml";;
needs "Beal/beal_probe_calculus_read_tap.ml";;
needs "Beal/beal_probe_calculus_probe_basic.ml";;
needs "Beal/beal_probe_calculus_probe_elementary.ml";;
needs "Beal/beal_probe_calculus_probe_tap.ml";;
needs "Beal/beal_probe_calculus_read_bridge.ml";;
needs "Beal/beal_probe_calculus_validity.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* Citation of the internal statements (the model of the probe calculus). A  *)
(* public constant is the internal constant at FST L, SND L                  *)
(* (Beal/beal_probe_calculus_definitions.ml). So a public law is the         *)
(* internal statement BEAL_PCI_... once the series L is split into the pair  *)
(* (u,L) and the public definitions are unfolded, together with the          *)
(* definitions of the internal constants of beal_pc_ta_intdefs.              *)
(*   BEAL_PC_TA_CITE_TAC th: the law IS the internal statement th.           *)
(*   BEAL_PC_TA_BRIDGE_TAC ths th: the law has lattice operations on         *)
(*   predicates where th has the internal operations, or its hypotheses are  *)
(*   arranged differently. The instance of th at the variables of the law    *)
(*   (by position: the series L of the law stands for the first two          *)
(*   variables u, L of th) is rewritten with the hypotheses of the law, the  *)
(*   bridge theorems BEAL_PCI_READ_SUP_PRED, BEAL_PCI_READ_BOT_PRED, the     *)
(*   typing of the operations (which the bridges need) and ths.              *)
(*   BEAL_PC_TA_BRIDGE_PRE_TAC tac ths th: the same after tac has added      *)
(*   facts to the hypotheses.                                                *)
(* A theorem with hypotheses is refused (MATCH_ACCEPT_TAC would pass them    *)
(* on).                                                                      *)
(* ------------------------------------------------------------------------- *)

(* public constants that are internal constants at FST L, SND L, or are      *)
(* defined from such constants                                               *)
let beal_pc_ta_pubdefs =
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
  beal_pc_read_interp; beal_pc_probe_of_body; beal_pc_read_realizes];;

(* internal constants whose definitions are unfolded as well *)
let beal_pc_ta_intdefs =
 [beal_pci_world_at; beal_pci_world_shift; beal_pci_world_has;
  beal_pci_world_sees; beal_pci_probe_le; beal_pci_probe_tap;
  beal_pci_probe_shift; beal_pci_read_le; beal_pci_read_tap];;

let BEAL_PC_TA_CITE_TAC th =
  if not (hyp th = []) then failwith "BEAL_PC_TA_CITE_TAC: hypotheses"
  else
  TRY(GEN_REWRITE_TAC I [FORALL_PAIR_THM]) THEN
  REWRITE_TAC beal_pc_ta_pubdefs THEN REWRITE_TAC beal_pc_ta_intdefs THEN
  MATCH_ACCEPT_TAC(REWRITE_RULE beal_pc_ta_intdefs th);;

(* the lattice operations: operations on predicates (public), constants of   *)
(* the model (internal)                                                      *)
let beal_pc_ta_publat =
 [beal_pc_read_sup; beal_pc_read_bot; beal_pc_read_fsup];;

let beal_pc_ta_intlat =
 [beal_pci_read_fsup];;

let beal_pc_ta_bridges =
 [BEAL_PCI_READ_SUP_PRED; BEAL_PCI_READ_BOT_PRED];;

(* the typing of the operations *)
let beal_pc_ta_typing = map (REWRITE_RULE beal_pc_ta_intdefs)
 [BEAL_PCI_READ_SUP; BEAL_PCI_READ_BOT; BEAL_PCI_READ_FSUP];;

(* the typing of the carriers that a reading among the hypotheses implies    *)
let beal_pc_ta_fwd_tac : tactic = fun (asl,w) ->
  let ths =
    mapfilter (fun (_,th) -> MATCH_MP BEAL_PCI_READ_ENVS th) asl in
  let rec uniq l = match l with
      [] -> []
    | h::t -> h :: uniq (filter (fun th -> not (concl th = concl h)) t) in
  MAP_EVERY ASSUME_TAC
   (uniq (filter (fun th ->
      not (exists (fun (_,a) -> concl a = concl th) asl)) ths)) (asl,w);;

let BEAL_PC_TA_BRIDGE_PRE_TAC pre ths th : tactic = fun (asl,w) ->
  if not (hyp th = []) then failwith "BEAL_PC_TA_BRIDGE_TAC: hypotheses"
  else
  (* the variables of the law; its series becomes the pair (u,L) *)
  let vs,_ = strip_forall w in
  let op,tys = dest_type(type_of(hd vs)) in
  if op <> "prod" then failwith "BEAL_PC_TA_BRIDGE_TAC: no series" else
  let u = variant vs (mk_var("u",hd tys)) in
  let l = variant (u::vs) (mk_var("L",hd(tl tys))) in
  let args = u :: l :: tl vs in
  (* the instance of th at these variables, by position *)
  let xs = fst(chop_list (length args) (fst(strip_forall(concl th)))) in
  let tyin = itlist2 (fun x v -> type_match (type_of x) (type_of v))
                     xs args [] in
  let inst =
    REWRITE_RULE beal_pc_ta_intdefs (SPECL args (INST_TYPE tyin th)) in
  (GEN_REWRITE_TAC I [FORALL_PAIR_THM] THEN MAP_EVERY X_GEN_TAC [u; l] THEN
   REPEAT GEN_TAC THEN
   REWRITE_TAC(beal_pc_ta_pubdefs @ beal_pc_ta_publat) THEN
   REWRITE_TAC beal_pc_ta_intdefs THEN
   TRY(DISCH_THEN STRIP_ASSUME_TAC) THEN beal_pc_ta_fwd_tac THEN pre THEN
   MP_TAC inst THEN
   ASM_SIMP_TAC
    (beal_pc_ta_intlat @ beal_pc_ta_bridges @ beal_pc_ta_typing @ ths))
  (asl,w);;

let BEAL_PC_TA_BRIDGE_TAC = BEAL_PC_TA_BRIDGE_PRE_TAC ALL_TAC;;

(* ------------------------------------------------------------------------- *)
(* The probe of a valid body.                                                *)
(* ------------------------------------------------------------------------- *)

(* The probe of a body is a probe (no hypothesis beal_pc_valid: the probe of *)
(* a family that is not valid is the tap at 0)                               *)
let BEAL_PC_PROBE_OF_BODY = prove
 (`!(L:beal_series) si X b.
        beal_pc_series L /\ beal_pc_groups X /\
        (!i. beal_cone_body (SND L i) (group_carrier (X i)) (b i))
        ==> beal_pc_probe L si X (beal_pc_probe_of_body L si X b)`,
  BEAL_PC_TA_CITE_TAC BEAL_PCI_PROBE_OF_BODY);;

let BEAL_PC_PROBE_LEN_OF_BODY = prove
 (`!(L:beal_series) si X b.
        beal_pc_series L /\ beal_pc_groups X /\
        (!i. beal_cone_body (SND L i) (group_carrier (X i)) (b i)) /\
        beal_pc_valid L X b
        ==> beal_asym_eq (FST L)
              (beal_pc_probe_len L si X (beal_pc_probe_of_body L si X b))
              (\i. beal_cone_body_cost (SND L i) (group_carrier (X i)) (b i)
                     (beal_cone_env_atom si (group_carrier (X i))))`,
  BEAL_PC_TA_CITE_TAC BEAL_PCI_PROBE_LEN_OF_BODY);;

let BEAL_PC_PROBE_RES_OF_BODY = prove
 (`!(L:beal_series) si sj X b.
        beal_pc_series L /\ beal_pc_groups X /\
        (!i. beal_cone_body (SND L i) (group_carrier (X i)) (b i)) /\
        beal_pc_valid L X b /\ beal_cone_sector_le sj si
        ==> beal_pc_probe_res L si X (beal_pc_probe_of_body L si X b) sj =
            beal_pc_probe_of_body L sj X b`,
  BEAL_PC_TA_CITE_TAC BEAL_PCI_PROBE_RES_OF_BODY);;

let BEAL_PC_PROBE_SHIFT_SEQ_OF_BODY = prove
 (`!(L:beal_series) si X b s.
        beal_pc_series L /\ beal_pc_groups X /\
        (!i. beal_cone_body (SND L i) (group_carrier (X i)) (b i)) /\
        beal_pc_valid L X b
        ==> beal_pc_probe_shift_seq L si X
              (beal_pc_probe_of_body L si X b) s =
            beal_pc_probe_of_body L si X
              (\i. beal_cone_body_shift (SND L i) (group_carrier (X i))
                     (b i) (s i))`,
  BEAL_PC_TA_CITE_TAC BEAL_PCI_PROBE_SHIFT_SEQ_OF_BODY);;

(* The reading of the probe of a body (b on the groups X, the reading on the *)
(* environments B, f from the carriers of B to those of X)                   *)
let BEAL_PC_PROBE_REALIZES_READ_OF_BODY = prove
 (`!(L:beal_series) si X B b f.
        beal_pc_series L /\ beal_pc_groups X /\
        beal_pc_envs B /\
        (!i. beal_cone_body (SND L i) (group_carrier (X i)) (b i)) /\
        beal_pc_valid L X b /\
        (!i y. y IN beal_cone_env_carrier (B i)
               ==> f i y IN group_carrier (X i)) /\
        eventually (\i. beal_cone_env_typed (B i) si (f i)) (FST L)
        ==> beal_pc_read_realizes L B
              (beal_pc_probe_read L si X B
                 (beal_pc_probe_of_body L si X b) f)
              (\i. beal_cone_body_comap (SND L i) (group_carrier (X i))
                     (beal_cone_env_carrier (B i)) (b i) (f i))`,
  BEAL_PC_TA_CITE_TAC BEAL_PCI_PROBE_REALIZES_READ_OF_BODY);;

(* ------------------------------------------------------------------------- *)
(* Readings realized by bodies.                                              *)
(* ------------------------------------------------------------------------- *)

let BEAL_PC_READ_REALIZES_BOT = prove
 (`!(L:beal_series) A.
        beal_pc_series L /\ beal_pc_envs A
        ==> beal_pc_read_realizes L A (beal_pc_read_bot L A)
              (\i. beal_cone_body_zero (SND L i)
                     (beal_cone_env_carrier (A i)))`,
  BEAL_PC_TA_BRIDGE_TAC [] BEAL_PCI_READ_REALIZES_BOT);;

let BEAL_PC_READ_REALIZES_TAP = prove
 (`!(L:beal_series) A a (f:I->idx->B).
        beal_pc_series L /\ beal_pc_envs A
        ==> beal_pc_read_realizes L A (beal_pc_read_tap L A a f)
              (\i. beal_cone_body_tap (SND L i)
                     (beal_cone_env_carrier (A i)) a (f i))`,
  BEAL_PC_TA_CITE_TAC BEAL_PCI_READ_REALIZES_TAP);;

let BEAL_PC_READ_REALIZES_SUP = prove
 (`!(L:beal_series) A R S b c.
        beal_pc_series L /\ beal_pc_read L A R /\ beal_pc_read L A S /\
        (!i. beal_cone_body (SND L i) (beal_cone_env_carrier (A i)) (b i)) /\
        (!i. beal_cone_body (SND L i) (beal_cone_env_carrier (A i)) (c i)) /\
        beal_pc_read_realizes L A R b /\ beal_pc_read_realizes L A S c
        ==> beal_pc_read_realizes L A (beal_pc_read_sup R S)
              (\i. beal_cone_body_add (SND L i) (beal_cone_env_carrier (A i))
                     (b i) (c i))`,
  BEAL_PC_TA_BRIDGE_TAC [] BEAL_PCI_READ_REALIZES_SUP);;

(* A finite sup (d is a finite set of any type; for d = {} the sup is bot,   *)
(* the sum is zero: beal_pc_envs A is needed)                                *)
let BEAL_PC_READ_REALIZES_FINSET_SUP = prove
 (`!(L:beal_series) A (d:B->bool) R b.
        beal_pc_series L /\ beal_pc_envs A /\ FINITE d /\
        (!j. j IN d ==> beal_pc_read L A (R j)) /\
        (!j i. j IN d
               ==> beal_cone_body (SND L i) (beal_cone_env_carrier (A i))
                                  (b j i)) /\
        (!j. j IN d ==> beal_pc_read_realizes L A (R j) (b j))
        ==> beal_pc_read_realizes L A (beal_pc_read_fsup L A d R)
              (\i. beal_cone_body_sum (SND L i) (beal_cone_env_carrier (A i))
                     d (\j. b j i))`,
  BEAL_PC_TA_BRIDGE_TAC [] BEAL_PCI_READ_REALIZES_FINSET_SUP);;

let BEAL_PC_READ_REALIZES_COST = prove
 (`!(L:beal_series) A R b.
        beal_pc_series L /\ beal_pc_read L A R /\
        (!i. beal_cone_body (SND L i) (beal_cone_env_carrier (A i)) (b i)) /\
        beal_pc_read_realizes L A R b
        ==> beal_asym_eq (FST L) (beal_pc_read_cost L A R)
              (\i. beal_cone_body_cost (SND L i) (beal_cone_env_carrier (A i))
                     (beal_cone_body_add (SND L i) (beal_cone_env_carrier (A i))
                        (beal_cone_body_tap (SND L i)
                           (beal_cone_env_carrier (A i)) (vec 0) (\x:idx. x))
                        (b i))
                     (A i))`,
  BEAL_PC_TA_CITE_TAC BEAL_PCI_READ_REALIZES_COST);;

(* The comap (R on A, f from the carriers of B to those of A, the result on  *)
(* B)                                                                        *)
let BEAL_PC_READ_REALIZES_COMAP = prove
 (`!(L:beal_series) A B R b f.
        beal_pc_series L /\ beal_pc_read L A R /\ beal_pc_envs B /\
        (!i. beal_cone_body (SND L i) (beal_cone_env_carrier (A i)) (b i)) /\
        (!i y. y IN beal_cone_env_carrier (B i)
               ==> f i y IN beal_cone_env_carrier (A i)) /\
        beal_pc_read_realizes L A R b /\
        eventually (\i. beal_cone_env_local (B i) (A i) (f i)) (FST L)
        ==> beal_pc_read_realizes L B (beal_pc_read_comap L A B R f)
              (\i. beal_cone_body_comap (SND L i)
                     (beal_cone_env_carrier (A i))
                     (beal_cone_env_carrier (B i)) (b i) (f i))`,
  BEAL_PC_TA_CITE_TAC BEAL_PCI_READ_REALIZES_COMAP);;

(* Adding the tap of f at 0 (f into any types) *)
let BEAL_PC_READ_REALIZES_ADD_TAP_ZERO = prove
 (`!(L:beal_series) A R b (f:I->idx->B).
        beal_pc_series L /\ beal_pc_read L A R /\
        (!i. beal_cone_body (SND L i) (beal_cone_env_carrier (A i)) (b i)) /\
        beal_pc_read_realizes L A R b
        ==> beal_pc_read_realizes L A R
              (\i. beal_cone_body_add (SND L i) (beal_cone_env_carrier (A i))
                     (beal_cone_body_tap (SND L i)
                        (beal_cone_env_carrier (A i)) (vec 0) (f i))
                     (b i))`,
  BEAL_PC_TA_CITE_TAC BEAL_PCI_READ_REALIZES_ADD_TAP_ZERO);;

let BEAL_PC_READ_REALIZES_CONGR = prove
 (`!(L:beal_series) A R b c.
        beal_pc_series L /\ beal_pc_read L A R /\
        (!i. beal_cone_body (SND L i) (beal_cone_env_carrier (A i)) (b i)) /\
        (!i. beal_cone_body (SND L i) (beal_cone_env_carrier (A i)) (c i)) /\
        beal_pc_read_realizes L A R b /\
        eventually (\i. b i = c i) (FST L)
        ==> beal_pc_read_realizes L A R c`,
  BEAL_PC_TA_CITE_TAC BEAL_PCI_READ_REALIZES_CONGR);;

let BEAL_PC_READ_REALIZES_OF_FRAME = prove
 (`!(L:beal_series) A R b c.
        beal_pc_series L /\ beal_pc_read L A R /\
        (!i. beal_cone_body (SND L i) (beal_cone_env_carrier (A i)) (b i)) /\
        (!i. beal_cone_body (SND L i) (beal_cone_env_carrier (A i)) (c i)) /\
        beal_pc_read_realizes L A R b /\
        (!e. &0 < e
             ==> eventually
                  (\i. beal_cone_body_frame_le (SND L i)
                         (beal_cone_env_carrier (A i)) (b i) (c i) e /\
                       beal_cone_body_frame_le (SND L i)
                         (beal_cone_env_carrier (A i)) (c i) (b i) e)
                  (FST L))
        ==> beal_pc_read_realizes L A R c`,
  BEAL_PC_TA_CITE_TAC BEAL_PCI_READ_REALIZES_OF_FRAME);;

let BEAL_PC_READ_REALIZES_UB = prove
 (`!(L:beal_series) A R S b c d.
        beal_pc_series L /\ beal_pc_read L A R /\ beal_pc_read L A S /\
        (!i. beal_cone_body (SND L i) (beal_cone_env_carrier (A i)) (b i)) /\
        (!i. beal_cone_body (SND L i) (beal_cone_env_carrier (A i)) (c i)) /\
        beal_pc_read_realizes L A R b /\ beal_pc_read_realizes L A S c /\
        eventually
         (\i. beal_cone_body_frame_le (SND L i) (beal_cone_env_carrier (A i))
                                      (b i) (c i) (d i)) (FST L)
        ==> beal_pc_read_ub L A R S d`,
  BEAL_PC_TA_CITE_TAC BEAL_PCI_READ_REALIZES_UB);;

(* The order (the order of bodies is SUBSET) *)
let BEAL_PC_READ_REALIZES_LE = prove
 (`!(L:beal_series) A R S b c.
        beal_pc_series L /\ beal_pc_read L A R /\ beal_pc_read L A S /\
        (!i. beal_cone_body (SND L i) (beal_cone_env_carrier (A i)) (b i)) /\
        (!i. beal_cone_body (SND L i) (beal_cone_env_carrier (A i)) (c i)) /\
        beal_pc_read_realizes L A R b /\ beal_pc_read_realizes L A S c /\
        eventually (\i. b i SUBSET c i) (FST L)
        ==> beal_pc_read_le R S`,
  BEAL_PC_TA_CITE_TAC BEAL_PCI_READ_REALIZES_LE);;

type_invention_error := false;;
