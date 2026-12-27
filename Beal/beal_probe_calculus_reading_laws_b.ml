(* ========================================================================= *)
(* The public laws of the probe calculus, part B: the laws of probes on      *)
(* length, lattice and defect, on pull and transfer, on sector restrictions, *)
(* on focus and on masks, and the laws of worlds on masks. Parts A and C are *)
(* Beal/beal_probe_calculus_reading_laws_a.ml and                            *)
(* Beal/beal_probe_calculus_reading_laws_c.ml;                               *)
(* Beal/beal_probe_calculus_reading_laws.ml loads them.                      *)
(*                                                                           *)
(* Inputs: Beal/beal_probe_calculus_definitions.ml (all public constants of  *)
(* the probe calculus; it loads the model) and, by the needs lines below,    *)
(* the files of the internal model whose statements the proofs cite (among   *)
(* them Beal/beal_probe_calculus_probe_complete.ml and                       *)
(* Beal/beal_probe_calculus_probe_masks.ml, which the definitions file does  *)
(* not load; no file of the model needs a file of the public laws). No       *)
(* statement of this file mentions an internal constant, and part A is NOT   *)
(* loaded.                                                                   *)
(*                                                                           *)
(* The sections: the algebra of the sup and of the finite sups of probes     *)
(* (BEAL_PC_PROBE_SUP_..., _FSUP_...); length, lattice, defect               *)
(* (BEAL_PC_PROBE_LEN_..., _DEFECT_..., _CAP_..., the laws of tap and shift  *)
(* along a sequence of sites and at a constant site); pull and transfer;     *)
(* sector restrictions (BEAL_PC_PROBE_RES_...); focus; masks; the laws of    *)
(* worlds on the supply of masks (BEAL_PC_WORLD_HAS_MASK_MAP,                *)
(* _HAS_MASK_OF_INJECTIVE, _HAS_MASK_PI).                                    *)
(*                                                                           *)
(* Encoding (the table of the constants is in the head of the definitions    *)
(* file).                                                                    *)
(* - A probe of the series L on the sector si and the groups X is            *)
(*   P:beal_probe with beal_pc_probe L si X P, a NORMALIZED predicate on     *)
(*   worlds and values (BEAL_PC_PROBE_NORMAL), so equality of probes is =.   *)
(*   The series is L:beal_series with beal_pc_series L; eventually along its *)
(*   net is eventually p (FST L).                                            *)
(* - The lattice of probes: the order is beal_pc_probe_le P Q                *)
(*   (!W x. Q W x ==> P W x); the sup, the inf, the finite sup and the       *)
(*   finite inf are beal_pc_probe_sup P Q, beal_pc_probe_inf X P Q,          *)
(*   beal_pc_probe_fsup d P, beal_pc_probe_finf X d P, operations on         *)
(*   predicates. P < Q is written beal_pc_probe_le P Q /\ ~(P = Q).          *)
(* - Sectors are si, sj, sk; the order is beal_cone_sector_le sj si;         *)
(*   membership is r IN beal_cone_sector_set si; that sj and sk split si,    *)
(*   that sj and sk are apart and that p is a partition of si are            *)
(*   beal_cone_sector_split si sj sk, beal_cone_sector_apart sj sk,          *)
(*   beal_cone_sector_partition si p (p a set of sectors; FINITE p is a      *)
(*   conjunct of the predicate).                                             *)
(* - The restriction of P to sj is beal_pc_probe_res L si X P sj; the focus  *)
(*   on si at a of a probe P on sj is beal_pc_probe_focus L sj X P si a (the *)
(*   sector of P first); the mask on si is beal_pc_probe_mask L si X sj a b; *)
(*   the pull of a probe F' on Y along f from X to Y is                      *)
(*   beal_pc_probe_pull L si X Y F' a f; the transfer is                     *)
(*   beal_pc_probe_transfer L si X Y F' f P.                                 *)
(* - beal_pc_probe_len, beal_pc_probe_defect, beal_pc_probe_cap are          *)
(*   sequences I->real, defined up to beal_asym_eq: an equation or an        *)
(*   inequality between them is beal_asym_eq (FST L) or                      *)
(*   beal_asym_le (FST L); sums and differences are taken at the indices; a  *)
(*   constant e is \i. e, zero is \i. &0; a < b is                           *)
(*   ~(beal_asym_le (FST L) b a).                                            *)
(* - Sites are a, b, c:real^2 with a + b and vec 0; sequences of sites are   *)
(*   I->real^2 with \i. a i + b i and \i. vec 0; further beal_cone_up t and  *)
(*   beal_cone_temp r a.                                                     *)
(* - A family of homomorphisms is f:I->idx->idx with                         *)
(*   !i. group_homomorphism (X i,Y i) (f i). Injective and surjective are    *)
(*   relative to the carriers (BEAL_PC_WORLD_HAS_MASK_OF_INJECTIVE is        *)
(*   applied to subgroup inclusions).                                        *)
(* - That W has P at x is beal_pc_world_has W P x (it is P W x).             *)
(* - The logarithm of the order of X i is                                    *)
(*   lib_rlog(&(CARD(group_carrier (X i)))).                                 *)
(* - A finite index set (BEAL_PC_PROBE_LEN_PI, BEAL_PC_WORLD_HAS_MASK_PI) is *)
(*   a finite set J of idx: the product group is                             *)
(*   beal_ix_pi_group J (\j. Y j i), a value has its values in ixpi J        *)
(*   (carriers), the component j of x i w is ixapp J (x i w) j, the sum over *)
(*   the index set is sum J.                                                 *)
(* - The probe variables of the section on pull and transfer and the         *)
(*   sequence of BEAL_PC_PROBE_EXISTS_LIMIT are F', G (F is a HOL constant). *)
(*                                                                           *)
(* Side hypotheses. Every law has the typing of its variables:               *)
(* beal_pc_series L; beal_pc_probe L si X P for every probe variable;        *)
(* beal_pc_groups X where no probe on X is given (laws on taps, masks, the   *)
(* source of a pull); the typing of the maps. beal_pc_world L W and the      *)
(* typing of a value x are hypotheses only where a hypothesis                *)
(* beal_pc_world_has W P x does not give them.                               *)
(*                                                                           *)
(* Notes on single laws.                                                     *)
(* - BEAL_PC_WORLD_HAS_MASK_PI: beal_pc_world L W and the typing of x are    *)
(*   hypotheses. J may be EMPTY: then the right side is vacuously true, and  *)
(*   the left side, a normalized probe, is false at a W that is not a world  *)
(*   of the series and at an x outside the carriers. For J nonempty the      *)
(*   typing of x is still needed from right to left (the components of a     *)
(*   value that is not a code of a tuple say nothing about it). FINITE J.    *)
(* - BEAL_PC_WORLD_HAS_MASK_OF_INJECTIVE: the typing of x is a hypothesis    *)
(*   (the other hypothesis types f o x only). BEAL_PC_WORLD_HAS_MASK_MAP     *)
(*   needs neither world nor typing: the hypothesis beal_pc_world_has W (..) *)
(*   x gives both, and the conclusion is beal_pc_world_has of a typed value. *)
(* - BEAL_PC_PROBE_CAP_PULL_OF_SURJECTIVE,                                   *)
(*   BEAL_PC_WORLD_HAS_MASK_OF_INJECTIVE: surjective onto the carrier of     *)
(*   Y i, injective on the carrier of X i.                                   *)
(* - BEAL_PC_PROBE_LEN_STRICT_MONO, _LEN_MONO: strictly monotone and         *)
(*   monotone are written out.                                               *)
(* - BEAL_PC_PROBE_EXISTS_LIMIT: that n tends to infinity along the net is   *)
(*   !m. eventually (\i. m <= n i) (FST L); eventually in n is               *)
(*   ?N. !n. N <= n ==> ..; the limit probe has its typing inside the        *)
(*   existential (so has the probe of BEAL_PC_PROBE_EXISTS_PULL_INTERVAL).   *)
(* - BEAL_PC_PROBE_DEFECT_SELF, _DEFECT_OF_GE, _DEFECT_TAP_RIGHT have NO     *)
(*   typing hypothesis and BEAL_PC_PROBE_CAP_ZERO has beal_pc_groups X in    *)
(*   place of the typing of P (they hold for all predicates).                *)
(* - BEAL_PC_PROBE_LEN_PI: at J = {} both sides are zero.                    *)
(*                                                                           *)
(* Further statements.                                                       *)
(* - Typing: BEAL_PC_PROBE_FOCUS (for every pair of sectors),                *)
(*   BEAL_PC_PROBE_MASK (the typing of the other probe operations is in      *)
(*   part A). BEAL_PC_PROBE_RES_FOCUS is the equation alone.                 *)
(* - Maps: BEAL_PC_PROBE_PULL_AGREE (the pull depends on the map on the      *)
(*   carriers only; the name follows part C).                                *)
(* - The lattice of probes, continued (the laws of the order are in part A): *)
(*   BEAL_PC_PROBE_SUP_SYM, _SUP_ASSOC, _SUP_IDEM, _SUP_EQ_LEFT,             *)
(*   _SUP_EQ_RIGHT, _SUP_MONO; BEAL_PC_PROBE_FSUP_SING, _FSUP_INSERT,        *)
(*   _FSUP_LE. The three of the finite sup hold for every d, also d = {}.    *)
(*                                                                           *)
(* Proofs. 33 of the 108 statements are proved from the public definitions   *)
(* and the statements of this file only: the algebra of the sup and of the   *)
(* finite sups (9); BEAL_PC_PROBE_LEN_MONO, _EQ_OF_LEN, _EQ_OF_LEN_LE (from  *)
(* BEAL_PC_PROBE_LEN_STRICT_MONO); BEAL_PC_PROBE_DEFECT_LE_ZERO,             *)
(* _DEFECT_SELF, _DEFECT_OF_GE, _DEFECT_EQ_SUB_INF, _DEFECT_TAP_RIGHT; the   *)
(* 12 laws of tap and shift at a constant site and BEAL_PC_PROBE_RES_TAP     *)
(* (from the laws along a sequence of sites); BEAL_PC_PROBE_LEN_TAP_ZERO,    *)
(* _CAP_ZERO; BEAL_PC_PROBE_FOCUS_MONO (from BEAL_PC_PROBE_DEFECT_FOCUS).    *)
(*                                                                           *)
(* The other 75 are proved from the statements of the internal model with    *)
(* the same names (BEAL_PC_... from BEAL_PCI_...; the tactics are below). 46 *)
(* ARE the internal statement after unfolding (BEAL_PC_RLB_CITE_TAC).        *)
(* BEAL_PC_PROBE_RES_SELF, _RES_RES and BEAL_PC_WORLD_HAS_MASK_PI follow     *)
(* from it by rewriting with their own hypotheses                            *)
(* (BEAL_PC_RLB_CITE_ASM_TAC). 25 go through BEAL_PC_RLB_BRIDGE_TAC: 23 have *)
(* a sup, an inf or a defect of probes and need the bridges                  *)
(* BEAL_PCI_PROBE_SUP_PRED, BEAL_PCI_PROBE_INF_PRED (the internal sup and    *)
(* inf of probes are the sup and inf of predicates);                         *)
(* BEAL_PC_PROBE_PULL_AGREE and _RES_MONO only have more hypotheses than     *)
(* their internal statements. Cited by hand: BEAL_PC_PROBE_EXISTS_LIMIT (the *)
(* typing of the limit probe is inside the existential). The internal        *)
(* statements are proved in the files of the model.                          *)
(* Arithmetic priority: real.                                                *)
(* ========================================================================= *)
(* Pruned for this repository: 106 of 137 theorems of this file are kept.    *)

type_invention_error := false;;
needs "Beal/pbeal_prelude.ml";;
needs "Beal/beal_prelude.ml";;
needs "Beal/beal_probe_calculus_definitions.ml";;
needs "Beal/beal_probe_calculus_saturation_world.ml";;
needs "Beal/beal_probe_calculus_probe_basic.ml";;
needs "Beal/beal_probe_calculus_probe_elementary.ml";;
needs "Beal/beal_probe_calculus_probe_linear.ml";;
needs "Beal/beal_probe_calculus_probe_lattice.ml";;
needs "Beal/beal_probe_calculus_probe_port.ml";;
needs "Beal/beal_probe_calculus_probe_valuation.ml";;
needs "Beal/beal_probe_calculus_probe_defect.ml";;
needs "Beal/beal_probe_calculus_probe_tap.ml";;
needs "Beal/beal_probe_calculus_probe_shift.ml";;
needs "Beal/beal_probe_calculus_probe_displacement.ml";;
needs "Beal/beal_probe_calculus_probe_restriction.ml";;
needs "Beal/beal_probe_calculus_probe_angular.ml";;
needs "Beal/beal_probe_calculus_probe_splice.ml";;
needs "Beal/beal_probe_calculus_probe_pull.ml";;
needs "Beal/beal_probe_calculus_probe_focus.ml";;
needs "Beal/beal_probe_calculus_probe_products.ml";;
needs "Beal/beal_probe_calculus_probe_complete.ml";;
needs "Beal/beal_probe_calculus_probe_masks.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* Citation of the internal statements (the model of the probe calculus). A  *)
(* public constant is the internal constant at FST L, SND L                  *)
(* (Beal/beal_probe_calculus_definitions.ml). So a public law is the         *)
(* internal statement BEAL_PCI_... once the series L is split into the pair  *)
(* (u,L) and the public definitions are unfolded, together with the          *)
(* definitions of the internal constants of beal_pc_rlb_intdefs.             *)
(*   BEAL_PC_RLB_CITE_TAC th: the law IS the internal statement th.          *)
(*   BEAL_PC_RLB_CITE_ASM_TAC th: the law follows from th by rewriting with  *)
(*   its own hypotheses (th has the normalization, world and typing of the   *)
(*   value, inside an equivalence; the law has it as a hypothesis).          *)
(*   BEAL_PC_RLB_BRIDGE_TAC ths th: the law has lattice operations on        *)
(*   predicates where th has the internal operations, or its hypotheses are  *)
(*   arranged differently. The instance of th at the variables of the law    *)
(*   (by position: the series L of the law stands for the first two          *)
(*   variables u, L of th) is rewritten with the hypotheses of the law, the  *)
(*   bridge theorems BEAL_PCI_PROBE_SUP_PRED, BEAL_PCI_PROBE_INF_PRED, the   *)
(*   typing of the operations (which the bridges need) and ths.              *)
(*   BEAL_PC_RLB_BRIDGE_PRE_TAC tac ths th: the same after tac has added     *)
(*   facts to the hypotheses.                                                *)
(* A theorem with hypotheses is refused (MATCH_ACCEPT_TAC would pass them    *)
(* on).                                                                      *)
(* ------------------------------------------------------------------------- *)

(* public constants that are internal constants at FST L, SND L, or are      *)
(* defined from such constants                                               *)
let beal_pc_rlb_pubdefs =
 [beal_pc_world; beal_pc_world_typed; beal_pc_world_at_seq;
  beal_pc_world_at; beal_pc_world_assigns; beal_pc_world_has;
  beal_pc_world_shift_seq; beal_pc_world_shift; beal_pc_probe;
  beal_pc_probe_le; beal_pc_probe_fsup; beal_pc_probe_tap_seq;
  beal_pc_probe_tap; beal_pc_probe_shift_seq; beal_pc_probe_shift;
  beal_pc_probe_pull; beal_pc_probe_transfer; beal_pc_probe_pi;
  beal_pc_probe_prod; beal_pc_probe_res; beal_pc_probe_len;
  beal_pc_probe_cap; beal_pc_probe_focus; beal_pc_probe_mask];;

(* internal constants whose definitions are unfolded as well *)
let beal_pc_rlb_intdefs =
 [beal_pci_world_at; beal_pci_world_shift; beal_pci_world_has;
  beal_pci_probe_le; beal_pci_probe_fsup; beal_pci_probe_tap;
  beal_pci_probe_shift; beal_pci_probe_cap; beal_pci_probe_mask];;

let BEAL_PC_RLB_CITE_TAC th =
  if not (hyp th = []) then failwith "BEAL_PC_RLB_CITE_TAC: hypotheses"
  else
  TRY(GEN_REWRITE_TAC I [FORALL_PAIR_THM]) THEN
  REWRITE_TAC beal_pc_rlb_pubdefs THEN REWRITE_TAC beal_pc_rlb_intdefs THEN
  MATCH_ACCEPT_TAC(REWRITE_RULE beal_pc_rlb_intdefs th);;

let BEAL_PC_RLB_CITE_ASM_TAC th =
  if not (hyp th = []) then failwith "BEAL_PC_RLB_CITE_ASM_TAC: hypotheses"
  else
  TRY(GEN_REWRITE_TAC I [FORALL_PAIR_THM]) THEN
  REWRITE_TAC beal_pc_rlb_pubdefs THEN REWRITE_TAC beal_pc_rlb_intdefs THEN
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[REWRITE_RULE beal_pc_rlb_intdefs th];;

(* the lattice operations: operations on predicates (public), constants of   *)
(* the model (internal)                                                      *)
let beal_pc_rlb_publat =
 [beal_pc_probe_sup; beal_pc_probe_inf; beal_pc_probe_finf;
  beal_pc_probe_defect; beal_pc_probe_close];;

let beal_pc_rlb_intlat =
 [beal_pci_probe_defect; beal_pci_probe_close];;

let beal_pc_rlb_bridges =
 [BEAL_PCI_PROBE_SUP_PRED; BEAL_PCI_PROBE_INF_PRED];;

(* the typing of the operations *)
let beal_pc_rlb_typing = map (REWRITE_RULE beal_pc_rlb_intdefs)
 [BEAL_PCI_PROBE_TAP_SEQ; BEAL_PCI_PROBE_RES; BEAL_PCI_PROBE_PROD;
  BEAL_PCI_PROBE_PI; BEAL_PCI_PROBE_SHIFT_SEQ; BEAL_PCI_PROBE_FOCUS;
  BEAL_PCI_PROBE_SUP; BEAL_PCI_PROBE_INF; BEAL_PCI_PROBE_FSUP;
  BEAL_PCI_PROBE_PULL; BEAL_PCI_PROBE_TRANSFER];;

(* the typing of the groups that a probe among the hypotheses implies        *)
let beal_pc_rlb_fwd_tac : tactic = fun (asl,w) ->
  let ths =
    mapfilter (fun (_,th) -> MATCH_MP BEAL_PCI_PROBE_GROUPS th) asl in
  let rec uniq l = match l with
      [] -> []
    | h::t -> h :: uniq (filter (fun th -> not (concl th = concl h)) t) in
  MAP_EVERY ASSUME_TAC
   (uniq (filter (fun th ->
      not (exists (fun (_,a) -> concl a = concl th) asl)) ths)) (asl,w);;

let BEAL_PC_RLB_BRIDGE_PRE_TAC pre ths th : tactic = fun (asl,w) ->
  if not (hyp th = []) then failwith "BEAL_PC_RLB_BRIDGE_TAC: hypotheses"
  else
  (* the variables of the law; its series becomes the pair (u,L) *)
  let vs,_ = strip_forall w in
  let op,tys = dest_type(type_of(hd vs)) in
  if op <> "prod" then failwith "BEAL_PC_RLB_BRIDGE_TAC: no series" else
  let u = variant vs (mk_var("u",hd tys)) in
  let l = variant (u::vs) (mk_var("L",hd(tl tys))) in
  let args = u :: l :: tl vs in
  (* the instance of th at these variables, by position *)
  let xs = fst(chop_list (length args) (fst(strip_forall(concl th)))) in
  let tyin = itlist2 (fun x v -> type_match (type_of x) (type_of v))
                     xs args [] in
  let inst =
    REWRITE_RULE beal_pc_rlb_intdefs (SPECL args (INST_TYPE tyin th)) in
  (GEN_REWRITE_TAC I [FORALL_PAIR_THM] THEN MAP_EVERY X_GEN_TAC [u; l] THEN
   REPEAT GEN_TAC THEN
   REWRITE_TAC(beal_pc_rlb_pubdefs @ beal_pc_rlb_publat) THEN
   REWRITE_TAC beal_pc_rlb_intdefs THEN
   TRY(DISCH_THEN STRIP_ASSUME_TAC) THEN beal_pc_rlb_fwd_tac THEN pre THEN
   MP_TAC inst THEN
   ASM_SIMP_TAC
    (beal_pc_rlb_intlat @ beal_pc_rlb_bridges @ beal_pc_rlb_typing @ ths))
  (asl,w);;

let BEAL_PC_RLB_BRIDGE_TAC = BEAL_PC_RLB_BRIDGE_PRE_TAC ALL_TAC;;

(* ------------------------------------------------------------------------- *)
(* Lemmas for the proofs that are not a single citation (lower-case names,   *)
(* not laws): beal_pci_probe_defect and beal_pci_probe_close are the public  *)
(* constants on probes.                                                      *)
(* ------------------------------------------------------------------------- *)

let beal_pc_rlb_defect = prove
 (`!u (L:I->beal_pm) si X P Q.
        beal_pc_series (u,L) /\ beal_pci_probe u L si X P /\
        beal_pci_probe u L si X Q
        ==> beal_pci_probe_defect u L si X P Q =
            beal_pc_probe_defect (u,L) si X P Q`,
  ASM_SIMP_TAC[BEAL_PCI_PROBE_SUP_PRED; beal_pci_probe_defect;
    beal_pc_probe_defect; beal_pc_probe_len; beal_pc_probe_sup]);;

let beal_pc_rlb_close = prove
 (`!u (L:I->beal_pm) si X P Q d.
        beal_pc_series (u,L) /\ beal_pci_probe u L si X P /\
        beal_pci_probe u L si X Q
        ==> (beal_pci_probe_close u L si X P Q d <=>
             beal_pc_probe_close (u,L) si X P Q d)`,
  SIMP_TAC[beal_pci_probe_close; beal_pc_probe_close; beal_pc_rlb_defect]);;

(* ------------------------------------------------------------------------- *)
(* The lattice of probes, continued (the laws of the order and the typing of *)
(* sup, inf, fsup are in part A): the algebra of the sup (equalities of      *)
(* predicates), and the finite sups.                                         *)
(* ------------------------------------------------------------------------- *)

let BEAL_PC_PROBE_SUP_SYM = prove
 (`!P Q:beal_probe. beal_pc_probe_sup P Q = beal_pc_probe_sup Q P`,
  REWRITE_TAC[beal_pc_probe_sup; FUN_EQ_THM] THEN MESON_TAC[]);;

let BEAL_PC_PROBE_SUP_ASSOC = prove
 (`!P Q R:beal_probe.
        beal_pc_probe_sup (beal_pc_probe_sup P Q) R =
        beal_pc_probe_sup P (beal_pc_probe_sup Q R)`,
  REWRITE_TAC[beal_pc_probe_sup; CONJ_ASSOC]);;

let BEAL_PC_PROBE_SUP_IDEM = prove
 (`!P:beal_probe. beal_pc_probe_sup P P = P`,
  REWRITE_TAC[beal_pc_probe_sup; FUN_EQ_THM]);;

let BEAL_PC_PROBE_SUP_EQ_LEFT = prove
 (`!P Q:beal_probe. beal_pc_probe_sup P Q = P <=> beal_pc_probe_le Q P`,
  REWRITE_TAC[beal_pc_probe_sup; beal_pc_probe_le; FUN_EQ_THM] THEN
  MESON_TAC[]);;

let BEAL_PC_PROBE_SUP_EQ_RIGHT = prove
 (`!P Q:beal_probe. beal_pc_probe_sup P Q = Q <=> beal_pc_probe_le P Q`,
  REWRITE_TAC[beal_pc_probe_sup; beal_pc_probe_le; FUN_EQ_THM] THEN
  MESON_TAC[]);;

let BEAL_PC_PROBE_SUP_MONO = prove
 (`!P P' Q Q':beal_probe.
        beal_pc_probe_le P P' /\ beal_pc_probe_le Q Q'
        ==> beal_pc_probe_le (beal_pc_probe_sup P Q)
                             (beal_pc_probe_sup P' Q')`,
  REWRITE_TAC[beal_pc_probe_le; beal_pc_probe_sup] THEN MESON_TAC[]);;

let BEAL_PC_PROBE_FSUP_SING = prove
 (`!(P:B->beal_probe) j. beal_pc_probe_fsup {j} P = P j`,
  REWRITE_TAC[beal_pc_probe_fsup; FUN_EQ_THM; IN_SING] THEN MESON_TAC[]);;

let BEAL_PC_PROBE_FSUP_INSERT = prove
 (`!(d:B->bool) (P:B->beal_probe) j.
        beal_pc_probe_fsup (j INSERT d) P =
        beal_pc_probe_sup (P j) (beal_pc_probe_fsup d P)`,
  REWRITE_TAC[beal_pc_probe_fsup; beal_pc_probe_sup; FUN_EQ_THM;
              IN_INSERT] THEN
  MESON_TAC[]);;

let BEAL_PC_PROBE_FSUP_LE = prove
 (`!(d:B->bool) (P:B->beal_probe) Q.
        beal_pc_probe_le (beal_pc_probe_fsup d P) Q <=>
        !j. j IN d ==> beal_pc_probe_le (P j) Q`,
  REWRITE_TAC[beal_pc_probe_fsup; beal_pc_probe_le] THEN MESON_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Length, lattice, defect (P, Q, R are probes on si and X).                 *)
(* ------------------------------------------------------------------------- *)

(* The length is strictly monotone: P < Q is P <= Q and P <> Q; a < b on     *)
(* asymptotic quantities is ~(b <= a)                                        *)
let BEAL_PC_PROBE_LEN_STRICT_MONO = prove
 (`!(L:beal_series) si X P Q.
        beal_pc_series L /\
        beal_pc_probe L si X P /\ beal_pc_probe L si X Q /\
        beal_pc_probe_le P Q /\ ~(P = Q)
        ==> ~(beal_asym_le (FST L) (beal_pc_probe_len L si X Q)
                             (beal_pc_probe_len L si X P))`,
  BEAL_PC_RLB_CITE_TAC BEAL_PCI_PROBE_LEN_STRICT_MONO);;

(* From BEAL_PC_PROBE_LEN_STRICT_MONO *)
let BEAL_PC_PROBE_LEN_MONO = prove
 (`!(L:beal_series) si X P Q.
        beal_pc_series L /\
        beal_pc_probe L si X P /\ beal_pc_probe L si X Q /\
        beal_pc_probe_le P Q
        ==> beal_asym_le (FST L) (beal_pc_probe_len L si X P)
                           (beal_pc_probe_len L si X Q)`,
  BEAL_PC_RLB_CITE_TAC BEAL_PCI_PROBE_LEN_MONO);;

(* From BEAL_PC_PROBE_LEN_STRICT_MONO *)
let BEAL_PC_PROBE_EQ_OF_LEN = prove
 (`!(L:beal_series) si X P Q.
        beal_pc_series L /\
        beal_pc_probe L si X P /\ beal_pc_probe L si X Q /\
        beal_pc_probe_le P Q /\
        beal_asym_eq (FST L) (beal_pc_probe_len L si X P)
                       (beal_pc_probe_len L si X Q)
        ==> P = Q`,
  REWRITE_TAC[beal_asym_eq] THEN MESON_TAC[BEAL_PC_PROBE_LEN_STRICT_MONO]);;

(* From BEAL_PC_PROBE_LEN_STRICT_MONO *)
let BEAL_PC_PROBE_EQ_OF_LEN_LE = prove
 (`!(L:beal_series) si X P Q.
        beal_pc_series L /\
        beal_pc_probe L si X P /\ beal_pc_probe L si X Q /\
        beal_pc_probe_le P Q /\
        beal_asym_le (FST L) (beal_pc_probe_len L si X Q)
                       (beal_pc_probe_len L si X P)
        ==> P = Q`,
  MESON_TAC[BEAL_PC_PROBE_LEN_STRICT_MONO]);;

let BEAL_PC_PROBE_LEN_SUP_ADD_LEN_INF = prove
 (`!(L:beal_series) si X P Q.
        beal_pc_series L /\
        beal_pc_probe L si X P /\ beal_pc_probe L si X Q
        ==> beal_asym_eq (FST L)
              (\i. beal_pc_probe_len L si X
                     (beal_pc_probe_sup P Q) i +
                   beal_pc_probe_len L si X
                     (beal_pc_probe_inf X P Q) i)
              (\i. beal_pc_probe_len L si X P i +
                   beal_pc_probe_len L si X Q i)`,
  BEAL_PC_RLB_BRIDGE_TAC [] BEAL_PCI_PROBE_LEN_SUP_ADD_LEN_INF);;

let BEAL_PC_PROBE_MODULAR = prove
 (`!(L:beal_series) si X P Q R.
        beal_pc_series L /\
        beal_pc_probe L si X P /\ beal_pc_probe L si X Q /\
        beal_pc_probe L si X R /\ beal_pc_probe_le P R
        ==> beal_pc_probe_sup P (beal_pc_probe_inf X Q R) =
            beal_pc_probe_inf X (beal_pc_probe_sup P Q) R`,
  BEAL_PC_RLB_BRIDGE_TAC [] BEAL_PCI_PROBE_MODULAR);;

let BEAL_PC_PROBE_DEFECT_NONNEG = prove
 (`!(L:beal_series) si X P Q.
        beal_pc_series L /\
        beal_pc_probe L si X P /\ beal_pc_probe L si X Q
        ==> beal_asym_le (FST L) (\i. &0)
                         (beal_pc_probe_defect L si X P Q)`,
  BEAL_PC_RLB_BRIDGE_TAC [] BEAL_PCI_PROBE_DEFECT_NONNEG);;

let BEAL_PC_PROBE_DEFECT_EQ_ZERO = prove
 (`!(L:beal_series) si X P Q.
        beal_pc_series L /\
        beal_pc_probe L si X P /\ beal_pc_probe L si X Q
        ==> (beal_asym_eq (FST L) (beal_pc_probe_defect L si X P Q)
                          (\i. &0) <=>
             beal_pc_probe_le P Q)`,
  BEAL_PC_RLB_BRIDGE_TAC [] BEAL_PCI_PROBE_DEFECT_EQ_ZERO);;

(* From BEAL_PC_PROBE_DEFECT_EQ_ZERO and BEAL_PC_PROBE_DEFECT_NONNEG *)
let BEAL_PC_PROBE_DEFECT_LE_ZERO = prove
 (`!(L:beal_series) si X P Q.
        beal_pc_series L /\
        beal_pc_probe L si X P /\ beal_pc_probe L si X Q
        ==> (beal_asym_le (FST L) (beal_pc_probe_defect L si X P Q)
                          (\i. &0) <=>
             beal_pc_probe_le P Q)`,
  ASM_SMT_TAC[BEAL_PC_PROBE_DEFECT_EQ_ZERO; BEAL_PC_PROBE_DEFECT_NONNEG;
    beal_asym_eq]);;

(* By the definitions, for every predicate *)
let BEAL_PC_PROBE_DEFECT_SELF = prove
 (`!(L:beal_series) si X P.
        beal_asym_eq (FST L) (beal_pc_probe_defect L si X P P) (\i. &0)`,
  REWRITE_TAC[beal_pc_probe_defect; BEAL_PC_PROBE_SUP_IDEM; REAL_SUB_REFL;
              BEAL_ASYM_EQ_REFL]);;

(* By the definitions (sup P Q = P) *)
let BEAL_PC_PROBE_DEFECT_OF_GE = prove
 (`!(L:beal_series) si X P Q.
        beal_pc_probe_le Q P
        ==> beal_asym_eq (FST L) (beal_pc_probe_defect L si X P Q)
              (\i. beal_pc_probe_len L si X P i -
                   beal_pc_probe_len L si X Q i)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[GSYM BEAL_PC_PROBE_SUP_EQ_LEFT] THEN
  DISCH_TAC THEN ASM_REWRITE_TAC[beal_pc_probe_defect; BEAL_ASYM_EQ_REFL]);;

(* From BEAL_PC_PROBE_LEN_SUP_ADD_LEN_INF *)
let BEAL_PC_PROBE_DEFECT_EQ_SUB_INF = prove
 (`!(L:beal_series) si X P Q.
        beal_pc_series L /\
        beal_pc_probe L si X P /\ beal_pc_probe L si X Q
        ==> beal_asym_eq (FST L) (beal_pc_probe_defect L si X P Q)
              (\i. beal_pc_probe_len L si X P i -
                   beal_pc_probe_len L si X (beal_pc_probe_inf X P Q) i)`,
  BEAL_PC_RLB_BRIDGE_TAC [] BEAL_PCI_PROBE_DEFECT_EQ_SUB_INF);;

let BEAL_PC_PROBE_LEN_SUB_LE_DEFECT = prove
 (`!(L:beal_series) si X P Q.
        beal_pc_series L /\
        beal_pc_probe L si X P /\ beal_pc_probe L si X Q
        ==> beal_asym_le (FST L)
              (\i. beal_pc_probe_len L si X P i -
                   beal_pc_probe_len L si X Q i)
              (beal_pc_probe_defect L si X P Q)`,
  BEAL_PC_RLB_BRIDGE_TAC [] BEAL_PCI_PROBE_LEN_SUB_LE_DEFECT);;

let BEAL_PC_PROBE_DEFECT_TRIANGLE = prove
 (`!(L:beal_series) si X P Q R.
        beal_pc_series L /\
        beal_pc_probe L si X P /\ beal_pc_probe L si X Q /\
        beal_pc_probe L si X R
        ==> beal_asym_le (FST L) (beal_pc_probe_defect L si X P R)
              (\i. beal_pc_probe_defect L si X P Q i +
                   beal_pc_probe_defect L si X Q R i)`,
  BEAL_PC_RLB_BRIDGE_TAC [] BEAL_PCI_PROBE_DEFECT_TRIANGLE);;

let BEAL_PC_PROBE_DEFECT_MONO = prove
 (`!(L:beal_series) si X P Q P' Q'.
        beal_pc_series L /\
        beal_pc_probe L si X P /\ beal_pc_probe L si X Q /\
        beal_pc_probe L si X P' /\ beal_pc_probe L si X Q' /\
        beal_pc_probe_le P P' /\ beal_pc_probe_le Q' Q
        ==> beal_asym_le (FST L) (beal_pc_probe_defect L si X P Q)
                           (beal_pc_probe_defect L si X P' Q')`,
  BEAL_PC_RLB_BRIDGE_TAC [] BEAL_PCI_PROBE_DEFECT_MONO);;

let BEAL_PC_PROBE_DEFECT_SUP_RIGHT = prove
 (`!(L:beal_series) si X P Q R.
        beal_pc_series L /\
        beal_pc_probe L si X P /\ beal_pc_probe L si X Q /\
        beal_pc_probe L si X R
        ==> beal_asym_le (FST L)
              (beal_pc_probe_defect L si X (beal_pc_probe_sup P R)
                                           (beal_pc_probe_sup Q R))
              (beal_pc_probe_defect L si X P Q)`,
  BEAL_PC_RLB_BRIDGE_TAC [] BEAL_PCI_PROBE_DEFECT_SUP_RIGHT);;

let BEAL_PC_PROBE_CAP_NONNEG = prove
 (`!(L:beal_series) si X P a.
        beal_pc_series L /\ beal_pc_probe L si X P /\
        beal_pc_probe_le (beal_pc_probe_tap L si X a) P
        ==> beal_asym_le (FST L) (\i. &0) (beal_pc_probe_cap L si X P a)`,
  BEAL_PC_RLB_CITE_TAC BEAL_PCI_PROBE_CAP_NONNEG);;

(* From BEAL_PC_PROBE_DEFECT_OF_GE and the definition of the cap *)
let BEAL_PC_PROBE_DEFECT_TAP_RIGHT = prove
 (`!(L:beal_series) si X P a.
        beal_pc_probe_le (beal_pc_probe_tap L si X a) P
        ==> beal_asym_eq (FST L)
              (beal_pc_probe_defect L si X P (beal_pc_probe_tap L si X a))
              (beal_pc_probe_cap L si X P a)`,
  REWRITE_TAC[beal_pc_probe_cap; BEAL_PC_PROBE_DEFECT_OF_GE]);;

(* J a finite set of idx; at J = {} both sides are zero *)
let BEAL_PC_PROBE_LEN_PI = prove
 (`!(L:beal_series) si J (Y:idx->I->(idx)group) Q.
        beal_pc_series L /\ FINITE J /\
        (!j. j IN J ==> beal_pc_probe L si (Y j) (Q j))
        ==> beal_asym_eq (FST L)
              (beal_pc_probe_len L si (\i. beal_ix_pi_group J (\j. Y j i))
                 (beal_pc_probe_pi L si J Y Q))
              (\i. sum J (\j. beal_pc_probe_len L si (Y j) (Q j) i))`,
  BEAL_PC_RLB_CITE_TAC BEAL_PCI_PROBE_LEN_PI);;

(* Completeness of the defect metric (for a countably incomplete             *)
(* ultrafilter)                                                              *)
let BEAL_PC_PROBE_EXISTS_LIMIT = prove
 (`!(L:beal_series) si X (F':num->beal_probe).
        beal_pc_series L /\ beal_pc_groups X /\
        (?n:I->num. !m. eventually (\i. m <= n i) (FST L)) /\
        (!k. beal_pc_probe L si X (F' k)) /\
        (!e. &0 < e
             ==> ?N. !m n. N <= m /\ N <= n
                           ==> beal_asym_le (FST L)
                                 (beal_pc_probe_defect L si X (F' m) (F' n))
                                 (\i. e))
        ==> ?P. beal_pc_probe L si X P /\
                !e. &0 < e
                    ==> ?N. !n. N <= n
                                ==> beal_pc_probe_close L si X (F' n) P
                                                        (\i. e)`,
  GEN_REWRITE_TAC I [FORALL_PAIR_THM] THEN
  MAP_EVERY X_GEN_TAC [`u:(I)net`; `L:I->beal_pm`] THEN
  REWRITE_TAC[beal_pc_probe] THEN REPEAT STRIP_TAC THEN
  MP_TAC(SPEC_ALL BEAL_PCI_PROBE_EXISTS_LIMIT) THEN
  ANTS_TAC THENL
   [ASM_SMT_TAC[beal_pc_rlb_defect];
    MATCH_MP_TAC MONO_EXISTS THEN ASM_SMT_TAC[beal_pc_rlb_close]]);;

let BEAL_PC_PROBE_DEFECT_TAP_SEQ = prove
 (`!(L:beal_series) si X a b.
        beal_pc_series L /\ beal_pc_groups X
        ==> beal_asym_eq (FST L)
              (beal_pc_probe_defect L si X
                 (beal_pc_probe_tap_seq L si X a)
                 (beal_pc_probe_tap_seq L si X b))
              (\i. beal_cone_sector_width si
                     (\r. max (beal_cone_temp r (a i) -
                               beal_cone_temp r (b i)) (&0)) *
                   lib_rlog(&(CARD(group_carrier (X i)))))`,
  BEAL_PC_RLB_BRIDGE_TAC [] BEAL_PCI_PROBE_DEFECT_TAP_SEQ);;

let BEAL_PC_PROBE_SHIFT_SEQ_ZERO = prove
 (`!(L:beal_series) si X P.
        beal_pc_series L /\ beal_pc_probe L si X P
        ==> beal_pc_probe_shift_seq L si X P (\i. vec 0) = P`,
  BEAL_PC_RLB_CITE_TAC BEAL_PCI_PROBE_SHIFT_SEQ_ZERO);;

let BEAL_PC_PROBE_SHIFT_SEQ_SHIFT_SEQ = prove
 (`!(L:beal_series) si X P a b.
        beal_pc_series L /\ beal_pc_probe L si X P
        ==> beal_pc_probe_shift_seq L si X
              (beal_pc_probe_shift_seq L si X P a) b =
            beal_pc_probe_shift_seq L si X P (\i. a i + b i)`,
  BEAL_PC_RLB_CITE_TAC BEAL_PCI_PROBE_SHIFT_SEQ_SHIFT_SEQ);;

let BEAL_PC_PROBE_LEN_SHIFT_SEQ = prove
 (`!(L:beal_series) si X P a.
        beal_pc_series L /\ beal_pc_probe L si X P
        ==> beal_asym_eq (FST L)
              (beal_pc_probe_len L si X
                 (beal_pc_probe_shift_seq L si X P a))
              (\i. beal_pc_probe_len L si X P i +
                   beal_pc_probe_len L si X
                     (beal_pc_probe_tap_seq L si X a) i)`,
  BEAL_PC_RLB_CITE_TAC BEAL_PCI_PROBE_LEN_SHIFT_SEQ);;

let BEAL_PC_PROBE_DEFECT_SHIFT_SEQ = prove
 (`!(L:beal_series) si X P Q a.
        beal_pc_series L /\
        beal_pc_probe L si X P /\ beal_pc_probe L si X Q
        ==> beal_asym_eq (FST L)
              (beal_pc_probe_defect L si X
                 (beal_pc_probe_shift_seq L si X P a)
                 (beal_pc_probe_shift_seq L si X Q a))
              (beal_pc_probe_defect L si X P Q)`,
  BEAL_PC_RLB_BRIDGE_TAC [] BEAL_PCI_PROBE_DEFECT_SHIFT_SEQ);;

let BEAL_PC_PROBE_SHIFT_SEQ_LE_SHIFT_SEQ_IFF = prove
 (`!(L:beal_series) si X P Q a.
        beal_pc_series L /\
        beal_pc_probe L si X P /\ beal_pc_probe L si X Q
        ==> (beal_pc_probe_le (beal_pc_probe_shift_seq L si X P a)
                              (beal_pc_probe_shift_seq L si X Q a) <=>
             beal_pc_probe_le P Q)`,
  BEAL_PC_RLB_CITE_TAC BEAL_PCI_PROBE_SHIFT_SEQ_LE_SHIFT_SEQ_IFF);;

let BEAL_PC_PROBE_SHIFT_SEQ_SUP = prove
 (`!(L:beal_series) si X P Q a.
        beal_pc_series L /\
        beal_pc_probe L si X P /\ beal_pc_probe L si X Q
        ==> beal_pc_probe_shift_seq L si X (beal_pc_probe_sup P Q) a =
            beal_pc_probe_sup (beal_pc_probe_shift_seq L si X P a)
                              (beal_pc_probe_shift_seq L si X Q a)`,
  BEAL_PC_RLB_BRIDGE_TAC [] BEAL_PCI_PROBE_SHIFT_SEQ_SUP);;

let BEAL_PC_PROBE_SHIFT_SEQ_INF = prove
 (`!(L:beal_series) si X P Q a.
        beal_pc_series L /\
        beal_pc_probe L si X P /\ beal_pc_probe L si X Q
        ==> beal_pc_probe_shift_seq L si X (beal_pc_probe_inf X P Q) a =
            beal_pc_probe_inf X (beal_pc_probe_shift_seq L si X P a)
                                (beal_pc_probe_shift_seq L si X Q a)`,
  BEAL_PC_RLB_BRIDGE_TAC [] BEAL_PCI_PROBE_SHIFT_SEQ_INF);;

let BEAL_PC_PROBE_SHIFT_SEQ_MONO = prove
 (`!(L:beal_series) si X P a b.
        beal_pc_series L /\ beal_pc_probe L si X P /\
        eventually
         (\i. !r. r IN beal_cone_sector_set si
                  ==> beal_cone_temp r (a i) <= beal_cone_temp r (b i)) (FST L)
        ==> beal_pc_probe_le (beal_pc_probe_shift_seq L si X P a)
                             (beal_pc_probe_shift_seq L si X P b)`,
  BEAL_PC_RLB_CITE_TAC BEAL_PCI_PROBE_SHIFT_SEQ_MONO);;

(* The laws of tap and shift at a constant site, from the laws along a       *)
(* sequence of sites above (the tap at a is the tap along \i. a, the shift   *)
(* by a is the shift along \i. a, by the definitions).                       *)

let BEAL_PC_PROBE_LEN_TAP = prove
 (`!(L:beal_series) si X a.
        beal_pc_series L /\ beal_pc_groups X
        ==> beal_asym_eq (FST L)
              (beal_pc_probe_len L si X (beal_pc_probe_tap L si X a))
              (\i. beal_cone_sector_dot si a *
                   lib_rlog(&(CARD(group_carrier (X i)))))`,
  BEAL_PC_RLB_CITE_TAC BEAL_PCI_PROBE_LEN_TAP);;

let BEAL_PC_PROBE_DEFECT_TAP = prove
 (`!(L:beal_series) si X a b.
        beal_pc_series L /\ beal_pc_groups X
        ==> beal_asym_eq (FST L)
              (beal_pc_probe_defect L si X
                 (beal_pc_probe_tap L si X a) (beal_pc_probe_tap L si X b))
              (\i. beal_cone_sector_width si
                     (\r. max (beal_cone_temp r a - beal_cone_temp r b) (&0)) *
                   lib_rlog(&(CARD(group_carrier (X i)))))`,
  ASM_SMT_TAC[beal_pc_probe_tap; BEAL_PC_PROBE_DEFECT_TAP_SEQ]);;

let BEAL_PC_PROBE_TAP_MONO = prove
 (`!(L:beal_series) si X a b.
        beal_pc_series L /\ beal_pc_groups X /\
        (!r. r IN beal_cone_sector_set si
             ==> beal_cone_temp r a <= beal_cone_temp r b)
        ==> beal_pc_probe_le (beal_pc_probe_tap L si X a)
                             (beal_pc_probe_tap L si X b)`,
  BEAL_PC_RLB_CITE_TAC BEAL_PCI_PROBE_TAP_MONO);;

let BEAL_PC_PROBE_SHIFT_ZERO = prove
 (`!(L:beal_series) si X P.
        beal_pc_series L /\ beal_pc_probe L si X P
        ==> beal_pc_probe_shift L si X P (vec 0) = P`,
  ASM_SMT_TAC[beal_pc_probe_shift; BEAL_PC_PROBE_SHIFT_SEQ_ZERO]);;

let BEAL_PC_PROBE_SHIFT_SHIFT = prove
 (`!(L:beal_series) si X P a b.
        beal_pc_series L /\ beal_pc_probe L si X P
        ==> beal_pc_probe_shift L si X (beal_pc_probe_shift L si X P a) b =
            beal_pc_probe_shift L si X P (a + b)`,
  ASM_SMT_TAC[beal_pc_probe_shift; BEAL_PC_PROBE_SHIFT_SEQ_SHIFT_SEQ]);;

let BEAL_PC_PROBE_SHIFT_TAP = prove
 (`!(L:beal_series) si X a b.
        beal_pc_series L /\ beal_pc_groups X
        ==> beal_pc_probe_shift L si X (beal_pc_probe_tap L si X a) b =
            beal_pc_probe_tap L si X (a + b)`,
  BEAL_PC_RLB_CITE_TAC BEAL_PCI_PROBE_SHIFT_TAP);;

let BEAL_PC_PROBE_LEN_SHIFT = prove
 (`!(L:beal_series) si X P a.
        beal_pc_series L /\ beal_pc_probe L si X P
        ==> beal_asym_eq (FST L)
              (beal_pc_probe_len L si X (beal_pc_probe_shift L si X P a))
              (\i. beal_pc_probe_len L si X P i +
                   beal_pc_probe_len L si X (beal_pc_probe_tap L si X a) i)`,
  ASM_SIMP_TAC[beal_pc_probe_shift; beal_pc_probe_tap;
    BEAL_PC_PROBE_LEN_SHIFT_SEQ]);;

let BEAL_PC_PROBE_DEFECT_SHIFT = prove
 (`!(L:beal_series) si X P Q a.
        beal_pc_series L /\
        beal_pc_probe L si X P /\ beal_pc_probe L si X Q
        ==> beal_asym_eq (FST L)
              (beal_pc_probe_defect L si X
                 (beal_pc_probe_shift L si X P a)
                 (beal_pc_probe_shift L si X Q a))
              (beal_pc_probe_defect L si X P Q)`,
  ASM_SIMP_TAC[beal_pc_probe_shift; BEAL_PC_PROBE_DEFECT_SHIFT_SEQ]);;

let BEAL_PC_PROBE_SHIFT_LE_SHIFT_IFF = prove
 (`!(L:beal_series) si X P Q a.
        beal_pc_series L /\
        beal_pc_probe L si X P /\ beal_pc_probe L si X Q
        ==> (beal_pc_probe_le (beal_pc_probe_shift L si X P a)
                              (beal_pc_probe_shift L si X Q a) <=>
             beal_pc_probe_le P Q)`,
  ASM_SMT_TAC[beal_pc_probe_shift; BEAL_PC_PROBE_SHIFT_SEQ_LE_SHIFT_SEQ_IFF]);;

let BEAL_PC_PROBE_SHIFT_SUP = prove
 (`!(L:beal_series) si X P Q a.
        beal_pc_series L /\
        beal_pc_probe L si X P /\ beal_pc_probe L si X Q
        ==> beal_pc_probe_shift L si X (beal_pc_probe_sup P Q) a =
            beal_pc_probe_sup (beal_pc_probe_shift L si X P a)
                              (beal_pc_probe_shift L si X Q a)`,
  ASM_SIMP_TAC[beal_pc_probe_shift; BEAL_PC_PROBE_SHIFT_SEQ_SUP]);;

let BEAL_PC_PROBE_SHIFT_INF = prove
 (`!(L:beal_series) si X P Q a.
        beal_pc_series L /\
        beal_pc_probe L si X P /\ beal_pc_probe L si X Q
        ==> beal_pc_probe_shift L si X (beal_pc_probe_inf X P Q) a =
            beal_pc_probe_inf X (beal_pc_probe_shift L si X P a)
                                (beal_pc_probe_shift L si X Q a)`,
  ASM_SIMP_TAC[beal_pc_probe_shift; BEAL_PC_PROBE_SHIFT_SEQ_INF]);;

let BEAL_PC_PROBE_SHIFT_MONO = prove
 (`!(L:beal_series) si X P a b.
        beal_pc_series L /\ beal_pc_probe L si X P /\
        (!r. r IN beal_cone_sector_set si
             ==> beal_cone_temp r a <= beal_cone_temp r b)
        ==> beal_pc_probe_le (beal_pc_probe_shift L si X P a)
                             (beal_pc_probe_shift L si X P b)`,
  ASM_SMT_TAC[beal_pc_probe_shift; BEAL_PC_PROBE_SHIFT_SEQ_MONO;
    ALWAYS_EVENTUALLY]);;

(* From BEAL_PC_PROBE_LEN_TAP: the dot of the zero site is the integral of   *)
(* zero                                                                      *)
let BEAL_PC_PROBE_LEN_TAP_ZERO = prove
 (`!(L:beal_series) si X.
        beal_pc_series L /\ beal_pc_groups X
        ==> beal_asym_eq (FST L)
              (beal_pc_probe_len L si X (beal_pc_probe_tap L si X (vec 0)))
              (\i. &0)`,
  BEAL_PC_RLB_CITE_TAC BEAL_PCI_PROBE_LEN_TAP_ZERO);;

(* From BEAL_PC_PROBE_LEN_TAP_ZERO (no hypothesis on P) *)
let BEAL_PC_PROBE_CAP_ZERO = prove
 (`!(L:beal_series) si X P.
        beal_pc_series L /\ beal_pc_groups X
        ==> beal_asym_eq (FST L) (beal_pc_probe_cap L si X P (vec 0))
                           (beal_pc_probe_len L si X P)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPEC_ALL BEAL_PC_PROBE_LEN_TAP_ZERO) THEN
  ASM_REWRITE_TAC[beal_pc_probe_cap] THEN
  DISCH_THEN(fun th -> BEAL_ASYM_LINARITH_TAC[th]));;

let BEAL_PC_PROBE_EXISTS_LE_TAP_SEQ = prove
 (`!(L:beal_series) si X P.
        beal_pc_series L /\ beal_pc_probe L si X P
        ==> ?t:I->real.
              beal_pc_probe_le P
                (beal_pc_probe_tap_seq L si X (\i. beal_cone_up (t i)))`,
  BEAL_PC_RLB_CITE_TAC BEAL_PCI_PROBE_EXISTS_LE_TAP_SEQ);;

(* ------------------------------------------------------------------------- *)
(* Pull and transfer (f a family of homomorphisms from X to Y; F', G, U, V   *)
(* probes on si and Y; P a probe on si and X).                               *)
(* ------------------------------------------------------------------------- *)

(* The pull depends on the map on the carriers only (named as the            *)
(* statement BEAL_PC_PROBE_READ_AGREE of part C)                             *)
let BEAL_PC_PROBE_PULL_AGREE = prove
 (`!(L:beal_series) si X Y P a f g.
        beal_pc_series L /\ beal_pc_groups X /\ beal_pc_probe L si Y P /\
        (!i. group_homomorphism (X i,Y i) (f i)) /\
        (!i x. x IN group_carrier (X i) ==> f i x = g i x)
        ==> beal_pc_probe_pull L si X Y P a f =
            beal_pc_probe_pull L si X Y P a g`,
  BEAL_PC_RLB_BRIDGE_TAC [] BEAL_PCI_PROBE_PULL_AGREE);;

let BEAL_PC_PROBE_TAP_LE_PULL = prove
 (`!(L:beal_series) si X Y F' f a.
        beal_pc_series L /\ beal_pc_groups X /\ beal_pc_probe L si Y F' /\
        (!i. group_homomorphism (X i,Y i) (f i))
        ==> beal_pc_probe_le (beal_pc_probe_tap L si X a)
                             (beal_pc_probe_pull L si X Y F' a f)`,
  BEAL_PC_RLB_CITE_TAC BEAL_PCI_PROBE_TAP_LE_PULL);;

let BEAL_PC_PROBE_PULL_TAP = prove
 (`!(L:beal_series) si X Y f a.
        beal_pc_series L /\ beal_pc_groups X /\ beal_pc_groups Y /\
        (!i. group_homomorphism (X i,Y i) (f i))
        ==> beal_pc_probe_pull L si X Y (beal_pc_probe_tap L si Y a) a f =
            beal_pc_probe_tap L si X a`,
  BEAL_PC_RLB_CITE_TAC BEAL_PCI_PROBE_PULL_TAP);;

let BEAL_PC_PROBE_PULL_SUP = prove
 (`!(L:beal_series) si X Y F' G f a.
        beal_pc_series L /\ beal_pc_groups X /\
        beal_pc_probe L si Y F' /\ beal_pc_probe L si Y G /\
        (!i. group_homomorphism (X i,Y i) (f i))
        ==> beal_pc_probe_pull L si X Y (beal_pc_probe_sup F' G) a f =
            beal_pc_probe_sup (beal_pc_probe_pull L si X Y F' a f)
                              (beal_pc_probe_pull L si X Y G a f)`,
  BEAL_PC_RLB_BRIDGE_TAC [] BEAL_PCI_PROBE_PULL_SUP);;

let BEAL_PC_PROBE_PULL_MONO = prove
 (`!(L:beal_series) si X Y F' G f a.
        beal_pc_series L /\ beal_pc_groups X /\
        beal_pc_probe L si Y F' /\ beal_pc_probe L si Y G /\
        (!i. group_homomorphism (X i,Y i) (f i)) /\
        beal_pc_probe_le F' G
        ==> beal_pc_probe_le (beal_pc_probe_pull L si X Y F' a f)
                             (beal_pc_probe_pull L si X Y G a f)`,
  BEAL_PC_RLB_CITE_TAC BEAL_PCI_PROBE_PULL_MONO);;

let BEAL_PC_PROBE_SHIFT_PULL = prove
 (`!(L:beal_series) si X Y F' f a b.
        beal_pc_series L /\ beal_pc_groups X /\ beal_pc_probe L si Y F' /\
        (!i. group_homomorphism (X i,Y i) (f i))
        ==> beal_pc_probe_shift L si X
              (beal_pc_probe_pull L si X Y F' a f) b =
            beal_pc_probe_pull L si X Y
              (beal_pc_probe_shift L si Y F' b) (a + b) f`,
  BEAL_PC_RLB_CITE_TAC BEAL_PCI_PROBE_SHIFT_PULL);;

let BEAL_PC_PROBE_PULL_RAISE = prove
 (`!(L:beal_series) si X Y F' f a b.
        beal_pc_series L /\ beal_pc_groups X /\ beal_pc_probe L si Y F' /\
        (!i. group_homomorphism (X i,Y i) (f i)) /\
        (!r. r IN beal_cone_sector_set si
             ==> beal_cone_temp r a <= beal_cone_temp r b)
        ==> beal_pc_probe_pull L si X Y F' b f =
            beal_pc_probe_sup (beal_pc_probe_pull L si X Y F' a f)
                              (beal_pc_probe_tap L si X b)`,
  BEAL_PC_RLB_BRIDGE_TAC [] BEAL_PCI_PROBE_PULL_RAISE);;

let BEAL_PC_PROBE_DEFECT_PULL_LE = prove
 (`!(L:beal_series) si X Y F' G f a.
        beal_pc_series L /\ beal_pc_groups X /\
        beal_pc_probe L si Y F' /\ beal_pc_probe L si Y G /\
        (!i. group_homomorphism (X i,Y i) (f i))
        ==> beal_asym_le (FST L)
              (beal_pc_probe_defect L si X
                 (beal_pc_probe_pull L si X Y F' a f)
                 (beal_pc_probe_pull L si X Y G a f))
              (beal_pc_probe_defect L si Y F' G)`,
  BEAL_PC_RLB_BRIDGE_TAC [] BEAL_PCI_PROBE_DEFECT_PULL_LE);;

(* The hypothesis is tap a <= F' on Y *)
let BEAL_PC_PROBE_CAP_PULL_LE = prove
 (`!(L:beal_series) si X Y F' f a.
        beal_pc_series L /\ beal_pc_groups X /\ beal_pc_probe L si Y F' /\
        (!i. group_homomorphism (X i,Y i) (f i)) /\
        beal_pc_probe_le (beal_pc_probe_tap L si Y a) F'
        ==> beal_asym_le (FST L)
              (beal_pc_probe_cap L si X
                 (beal_pc_probe_pull L si X Y F' a f) a)
              (beal_pc_probe_cap L si Y F' a)`,
  BEAL_PC_RLB_CITE_TAC BEAL_PCI_PROBE_CAP_PULL_LE);;

(* Surjective onto the carrier *)
let BEAL_PC_PROBE_CAP_PULL_OF_SURJECTIVE = prove
 (`!(L:beal_series) si X Y F' f a.
        beal_pc_series L /\ beal_pc_groups X /\ beal_pc_probe L si Y F' /\
        (!i. group_homomorphism (X i,Y i) (f i)) /\
        beal_pc_probe_le (beal_pc_probe_tap L si Y a) F' /\
        eventually
         (\i. !y. y IN group_carrier (Y i)
                  ==> ?x. x IN group_carrier (X i) /\ f i x = y) (FST L)
        ==> beal_asym_eq (FST L)
              (beal_pc_probe_cap L si X
                 (beal_pc_probe_pull L si X Y F' a f) a)
              (beal_pc_probe_cap L si Y F' a)`,
  BEAL_PC_RLB_CITE_TAC BEAL_PCI_PROBE_CAP_PULL_OF_SURJECTIVE);;

let BEAL_PC_PROBE_TRANSFER_LE = prove
 (`!(L:beal_series) si X Y F' P f.
        beal_pc_series L /\
        beal_pc_probe L si Y F' /\ beal_pc_probe L si X P /\
        (!i. group_homomorphism (X i,Y i) (f i))
        ==> beal_pc_probe_le (beal_pc_probe_transfer L si X Y F' f P) F'`,
  BEAL_PC_RLB_CITE_TAC BEAL_PCI_PROBE_TRANSFER_LE);;

let BEAL_PC_PROBE_LEN_TRANSFER = prove
 (`!(L:beal_series) si X Y F' P f a.
        beal_pc_series L /\
        beal_pc_probe L si Y F' /\ beal_pc_probe L si X P /\
        (!i. group_homomorphism (X i,Y i) (f i)) /\
        beal_pc_probe_le (beal_pc_probe_tap L si X a) P
        ==> beal_asym_eq (FST L)
              (beal_pc_probe_len L si Y
                 (beal_pc_probe_transfer L si X Y F' f P))
              (\i. beal_pc_probe_len L si Y F' i -
                   beal_pc_probe_defect L si X
                     (beal_pc_probe_pull L si X Y F' a f) P i)`,
  BEAL_PC_RLB_BRIDGE_TAC [] BEAL_PCI_PROBE_LEN_TRANSFER);;

let BEAL_PC_PROBE_LE_TRANSFER_IFF = prove
 (`!(L:beal_series) si X Y F' G P f a.
        beal_pc_series L /\
        beal_pc_probe L si Y F' /\ beal_pc_probe L si Y G /\
        beal_pc_probe L si X P /\
        (!i. group_homomorphism (X i,Y i) (f i)) /\
        beal_pc_probe_le (beal_pc_probe_tap L si X a) P
        ==> (beal_pc_probe_le G (beal_pc_probe_transfer L si X Y F' f P) <=>
             beal_pc_probe_le G F' /\
             beal_pc_probe_le (beal_pc_probe_pull L si X Y G a f) P)`,
  BEAL_PC_RLB_CITE_TAC BEAL_PCI_PROBE_LE_TRANSFER_IFF);;

let BEAL_PC_PROBE_EXISTS_PULL_INTERVAL = prove
 (`!(L:beal_series) si X Y F' G P f a.
        beal_pc_series L /\
        beal_pc_probe L si Y F' /\ beal_pc_probe L si Y G /\
        beal_pc_probe L si X P /\
        (!i. group_homomorphism (X i,Y i) (f i)) /\
        beal_pc_probe_le F' G /\
        beal_pc_probe_le (beal_pc_probe_pull L si X Y F' a f) P /\
        beal_pc_probe_le P (beal_pc_probe_pull L si X Y G a f)
        ==> ?H. beal_pc_probe L si Y H /\
                beal_pc_probe_le F' H /\ beal_pc_probe_le H G /\
                beal_pc_probe_pull L si X Y H a f = P`,
  BEAL_PC_RLB_CITE_TAC BEAL_PCI_PROBE_EXISTS_PULL_INTERVAL);;

let BEAL_PC_PROBE_DEFECT_PULL_INTERVAL = prove
 (`!(L:beal_series) si X Y F' G U V f a.
        beal_pc_series L /\ beal_pc_groups X /\
        beal_pc_probe L si Y F' /\ beal_pc_probe L si Y G /\
        beal_pc_probe L si Y U /\ beal_pc_probe L si Y V /\
        (!i. group_homomorphism (X i,Y i) (f i)) /\
        beal_asym_eq (FST L)
          (\i. beal_pc_probe_len L si X
                 (beal_pc_probe_pull L si X Y G a f) i -
               beal_pc_probe_len L si X
                 (beal_pc_probe_pull L si X Y F' a f) i)
          (\i. beal_pc_probe_len L si Y G i -
               beal_pc_probe_len L si Y F' i) /\
        beal_pc_probe_le F' U /\ beal_pc_probe_le U G /\
        beal_pc_probe_le F' V /\ beal_pc_probe_le V G
        ==> beal_asym_eq (FST L)
              (beal_pc_probe_defect L si X
                 (beal_pc_probe_pull L si X Y U a f)
                 (beal_pc_probe_pull L si X Y V a f))
              (beal_pc_probe_defect L si Y U V)`,
  BEAL_PC_RLB_BRIDGE_TAC [] BEAL_PCI_PROBE_DEFECT_PULL_INTERVAL);;

(* ------------------------------------------------------------------------- *)
(* Sector restrictions (P, Q are probes on si and X).                        *)
(* ------------------------------------------------------------------------- *)

let BEAL_PC_PROBE_RES_SELF = prove
 (`!(L:beal_series) si X P.
        beal_pc_series L /\ beal_pc_probe L si X P
        ==> beal_pc_probe_res L si X P si = P`,
  BEAL_PC_RLB_CITE_ASM_TAC BEAL_PCI_PROBE_RES_SELF);;

let BEAL_PC_PROBE_RES_RES = prove
 (`!(L:beal_series) si sj sk X P.
        beal_pc_series L /\ beal_pc_probe L si X P /\
        beal_cone_sector_le sj si /\ beal_cone_sector_le sk sj
        ==> beal_pc_probe_res L sj X (beal_pc_probe_res L si X P sj) sk =
            beal_pc_probe_res L si X P sk`,
  BEAL_PC_RLB_CITE_ASM_TAC BEAL_PCI_PROBE_RES_RES);;

let BEAL_PC_PROBE_DEFECT_RES_LE = prove
 (`!(L:beal_series) si sj X P Q.
        beal_pc_series L /\
        beal_pc_probe L si X P /\ beal_pc_probe L si X Q /\
        beal_cone_sector_le sj si
        ==> beal_asym_le (FST L)
              (beal_pc_probe_defect L sj X
                 (beal_pc_probe_res L si X P sj)
                 (beal_pc_probe_res L si X Q sj))
              (beal_pc_probe_defect L si X P Q)`,
  BEAL_PC_RLB_BRIDGE_TAC [] BEAL_PCI_PROBE_DEFECT_RES_LE);;

let BEAL_PC_PROBE_RES_MONO = prove
 (`!(L:beal_series) si sj X P Q.
        beal_pc_series L /\
        beal_pc_probe L si X P /\ beal_pc_probe L si X Q /\
        beal_cone_sector_le sj si /\ beal_pc_probe_le P Q
        ==> beal_pc_probe_le (beal_pc_probe_res L si X P sj)
                             (beal_pc_probe_res L si X Q sj)`,
  BEAL_PC_RLB_BRIDGE_TAC [] BEAL_PCI_PROBE_RES_MONO);;

let BEAL_PC_PROBE_RES_SUP = prove
 (`!(L:beal_series) si sj X P Q.
        beal_pc_series L /\
        beal_pc_probe L si X P /\ beal_pc_probe L si X Q /\
        beal_cone_sector_le sj si
        ==> beal_pc_probe_res L si X (beal_pc_probe_sup P Q) sj =
            beal_pc_probe_sup (beal_pc_probe_res L si X P sj)
                              (beal_pc_probe_res L si X Q sj)`,
  BEAL_PC_RLB_BRIDGE_TAC [] BEAL_PCI_PROBE_RES_SUP);;

let BEAL_PC_PROBE_RES_INF = prove
 (`!(L:beal_series) si sj X P Q.
        beal_pc_series L /\
        beal_pc_probe L si X P /\ beal_pc_probe L si X Q /\
        beal_cone_sector_le sj si
        ==> beal_pc_probe_res L si X (beal_pc_probe_inf X P Q) sj =
            beal_pc_probe_inf X (beal_pc_probe_res L si X P sj)
                                (beal_pc_probe_res L si X Q sj)`,
  BEAL_PC_RLB_BRIDGE_TAC [] BEAL_PCI_PROBE_RES_INF);;

let BEAL_PC_PROBE_RES_TAP = prove
 (`!(L:beal_series) si sj X a.
        beal_pc_series L /\ beal_pc_groups X /\ beal_cone_sector_le sj si
        ==> beal_pc_probe_res L si X (beal_pc_probe_tap L si X a) sj =
            beal_pc_probe_tap L sj X a`,
  BEAL_PC_RLB_CITE_TAC BEAL_PCI_PROBE_RES_TAP);;

(* Q a probe on si and Y *)
let BEAL_PC_PROBE_RES_PULL = prove
 (`!(L:beal_series) si sj X Y Q a f.
        beal_pc_series L /\ beal_pc_groups X /\ beal_pc_probe L si Y Q /\
        (!i. group_homomorphism (X i,Y i) (f i)) /\
        beal_cone_sector_le sj si
        ==> beal_pc_probe_res L si X
              (beal_pc_probe_pull L si X Y Q a f) sj =
            beal_pc_probe_pull L sj X Y
              (beal_pc_probe_res L si Y Q sj) a f`,
  BEAL_PC_RLB_CITE_TAC BEAL_PCI_PROBE_RES_PULL);;

let BEAL_PC_PROBE_LEN_SPLIT = prove
 (`!(L:beal_series) si sj sk X P.
        beal_pc_series L /\ beal_pc_probe L si X P /\
        beal_cone_sector_split si sj sk
        ==> beal_asym_eq (FST L) (beal_pc_probe_len L si X P)
              (\i. beal_pc_probe_len L sj X
                     (beal_pc_probe_res L si X P sj) i +
                   beal_pc_probe_len L sk X
                     (beal_pc_probe_res L si X P sk) i)`,
  BEAL_PC_RLB_CITE_TAC BEAL_PCI_PROBE_LEN_SPLIT);;

let BEAL_PC_PROBE_LE_SPLIT = prove
 (`!(L:beal_series) si sj sk X P Q.
        beal_pc_series L /\
        beal_pc_probe L si X P /\ beal_pc_probe L si X Q /\
        beal_cone_sector_split si sj sk
        ==> (beal_pc_probe_le P Q <=>
             beal_pc_probe_le (beal_pc_probe_res L si X P sj)
                              (beal_pc_probe_res L si X Q sj) /\
             beal_pc_probe_le (beal_pc_probe_res L si X P sk)
                              (beal_pc_probe_res L si X Q sk))`,
  BEAL_PC_RLB_CITE_TAC BEAL_PCI_PROBE_LE_SPLIT);;

let BEAL_PC_PROBE_LE_PARTITION = prove
 (`!(L:beal_series) si X P Q p.
        beal_pc_series L /\
        beal_pc_probe L si X P /\ beal_pc_probe L si X Q /\
        beal_cone_sector_partition si p
        ==> (beal_pc_probe_le P Q <=>
             !sj. sj IN p
                  ==> beal_pc_probe_le (beal_pc_probe_res L si X P sj)
                                       (beal_pc_probe_res L si X Q sj))`,
  BEAL_PC_RLB_CITE_TAC BEAL_PCI_PROBE_LE_PARTITION);;

(* ------------------------------------------------------------------------- *)
(* Focus. The focus on si at a of a probe P on sj is                         *)
(* beal_pc_probe_focus L sj X P si a: the probe on si that restricts to P on *)
(* sj and to the tap at a on the subsectors of si apart from sj.             *)
(* ------------------------------------------------------------------------- *)

(* The typing of focus, for every sector si (when beal_cone_sector_le sj si  *)
(* fails it is the tap at a)                                                 *)
let BEAL_PC_PROBE_FOCUS = prove
 (`!(L:beal_series) si sj X P a.
        beal_pc_series L /\ beal_pc_probe L sj X P
        ==> beal_pc_probe L si X (beal_pc_probe_focus L sj X P si a)`,
  BEAL_PC_RLB_CITE_TAC BEAL_PCI_PROBE_FOCUS);;

let BEAL_PC_PROBE_FOCUS_SELF = prove
 (`!(L:beal_series) si X P a.
        beal_pc_series L /\ beal_pc_probe L si X P
        ==> beal_pc_probe_focus L si X P si a = P`,
  BEAL_PC_RLB_CITE_TAC BEAL_PCI_PROBE_FOCUS_SELF);;

let BEAL_PC_PROBE_RES_FOCUS = prove
 (`!(L:beal_series) si sj X P a.
        beal_pc_series L /\ beal_pc_probe L sj X P /\
        beal_cone_sector_le sj si
        ==> beal_pc_probe_res L si X
              (beal_pc_probe_focus L sj X P si a) sj = P`,
  BEAL_PC_RLB_CITE_TAC BEAL_PCI_PROBE_RES_FOCUS);;

let BEAL_PC_PROBE_RES_FOCUS_APART = prove
 (`!(L:beal_series) si sj sk X P a.
        beal_pc_series L /\ beal_pc_probe L sj X P /\
        beal_cone_sector_le sj si /\ beal_cone_sector_le sk si /\
        beal_cone_sector_apart sj sk
        ==> beal_pc_probe_res L si X
              (beal_pc_probe_focus L sj X P si a) sk =
            beal_pc_probe_tap L sk X a`,
  BEAL_PC_RLB_CITE_TAC BEAL_PCI_PROBE_RES_FOCUS_APART);;

(* P a probe on sk, sk <= sj <= si *)
let BEAL_PC_PROBE_FOCUS_FOCUS = prove
 (`!(L:beal_series) si sj sk X P a.
        beal_pc_series L /\ beal_pc_probe L sk X P /\
        beal_cone_sector_le sk sj /\ beal_cone_sector_le sj si
        ==> beal_pc_probe_focus L sj X
              (beal_pc_probe_focus L sk X P sj a) si a =
            beal_pc_probe_focus L sk X P si a`,
  BEAL_PC_RLB_CITE_TAC BEAL_PCI_PROBE_FOCUS_FOCUS);;

let BEAL_PC_PROBE_CAP_FOCUS = prove
 (`!(L:beal_series) si sj X P a.
        beal_pc_series L /\ beal_pc_probe L sj X P /\
        beal_cone_sector_le sj si
        ==> beal_asym_eq (FST L)
              (beal_pc_probe_cap L si X
                 (beal_pc_probe_focus L sj X P si a) a)
              (beal_pc_probe_cap L sj X P a)`,
  BEAL_PC_RLB_CITE_TAC BEAL_PCI_PROBE_CAP_FOCUS);;

let BEAL_PC_PROBE_DEFECT_FOCUS = prove
 (`!(L:beal_series) si sj X P Q a.
        beal_pc_series L /\
        beal_pc_probe L sj X P /\ beal_pc_probe L sj X Q /\
        beal_cone_sector_le sj si
        ==> beal_asym_eq (FST L)
              (beal_pc_probe_defect L si X
                 (beal_pc_probe_focus L sj X P si a)
                 (beal_pc_probe_focus L sj X Q si a))
              (beal_pc_probe_defect L sj X P Q)`,
  BEAL_PC_RLB_BRIDGE_TAC [] BEAL_PCI_PROBE_DEFECT_FOCUS);;

(* From BEAL_PC_PROBE_DEFECT_FOCUS, BEAL_PC_PROBE_DEFECT_EQ_ZERO and the     *)
(* typing of the focus                                                       *)
let BEAL_PC_PROBE_FOCUS_MONO = prove
 (`!(L:beal_series) si sj X P Q a.
        beal_pc_series L /\
        beal_pc_probe L sj X P /\ beal_pc_probe L sj X Q /\
        beal_cone_sector_le sj si /\ beal_pc_probe_le P Q
        ==> beal_pc_probe_le (beal_pc_probe_focus L sj X P si a)
                             (beal_pc_probe_focus L sj X Q si a)`,
  BEAL_PC_RLB_CITE_TAC BEAL_PCI_PROBE_FOCUS_MONO);;

(* P a probe on sj, Q a probe on si *)
let BEAL_PC_PROBE_FOCUS_LE_IFF = prove
 (`!(L:beal_series) si sj X P Q a.
        beal_pc_series L /\
        beal_pc_probe L sj X P /\ beal_pc_probe L si X Q /\
        beal_cone_sector_le sj si /\
        beal_pc_probe_le (beal_pc_probe_tap L si X a) Q
        ==> (beal_pc_probe_le (beal_pc_probe_focus L sj X P si a) Q <=>
             beal_pc_probe_le P (beal_pc_probe_res L si X Q sj))`,
  BEAL_PC_RLB_CITE_TAC BEAL_PCI_PROBE_FOCUS_LE_IFF);;

let BEAL_PC_PROBE_FOCUS_TAP = prove
 (`!(L:beal_series) si sj X a.
        beal_pc_series L /\ beal_pc_groups X /\ beal_cone_sector_le sj si
        ==> beal_pc_probe_focus L sj X (beal_pc_probe_tap L sj X a) si a =
            beal_pc_probe_tap L si X a`,
  BEAL_PC_RLB_CITE_TAC BEAL_PCI_PROBE_FOCUS_TAP);;

let BEAL_PC_PROBE_FOCUS_SUP = prove
 (`!(L:beal_series) si sj X P Q a.
        beal_pc_series L /\
        beal_pc_probe L sj X P /\ beal_pc_probe L sj X Q /\
        beal_cone_sector_le sj si
        ==> beal_pc_probe_focus L sj X (beal_pc_probe_sup P Q) si a =
            beal_pc_probe_sup (beal_pc_probe_focus L sj X P si a)
                              (beal_pc_probe_focus L sj X Q si a)`,
  BEAL_PC_RLB_BRIDGE_TAC [] BEAL_PCI_PROBE_FOCUS_SUP);;

let BEAL_PC_PROBE_SHIFT_FOCUS = prove
 (`!(L:beal_series) si sj X P a b.
        beal_pc_series L /\ beal_pc_probe L sj X P /\
        beal_cone_sector_le sj si
        ==> beal_pc_probe_shift L si X
              (beal_pc_probe_focus L sj X P si a) b =
            beal_pc_probe_focus L sj X
              (beal_pc_probe_shift L sj X P b) si (a + b)`,
  BEAL_PC_RLB_CITE_TAC BEAL_PCI_PROBE_SHIFT_FOCUS);;

(* Q a probe on sj and Y *)
let BEAL_PC_PROBE_PULL_FOCUS = prove
 (`!(L:beal_series) si sj X Y Q a f.
        beal_pc_series L /\ beal_pc_groups X /\ beal_pc_probe L sj Y Q /\
        (!i. group_homomorphism (X i,Y i) (f i)) /\
        beal_cone_sector_le sj si
        ==> beal_pc_probe_pull L si X Y
              (beal_pc_probe_focus L sj Y Q si a) a f =
            beal_pc_probe_focus L sj X
              (beal_pc_probe_pull L sj X Y Q a f) si a`,
  BEAL_PC_RLB_CITE_TAC BEAL_PCI_PROBE_PULL_FOCUS);;

(* The tap on the left is on si, on the right on sj *)
let BEAL_PC_PROBE_FOCUS_RAISE = prove
 (`!(L:beal_series) si sj X P a b.
        beal_pc_series L /\ beal_pc_probe L sj X P /\
        beal_cone_sector_le sj si /\
        (!r. r IN beal_cone_sector_set si
             ==> beal_cone_temp r a <= beal_cone_temp r b)
        ==> beal_pc_probe_sup (beal_pc_probe_focus L sj X P si a)
                              (beal_pc_probe_tap L si X b) =
            beal_pc_probe_focus L sj X
              (beal_pc_probe_sup P (beal_pc_probe_tap L sj X b)) si b`,
  BEAL_PC_RLB_BRIDGE_TAC [] BEAL_PCI_PROBE_FOCUS_RAISE);;

(* ------------------------------------------------------------------------- *)
(* Masks. The mask on si is beal_pc_probe_mask L si X sj a b = the focus on  *)
(* si of the tap at b on sj with the tap at a outside.                       *)
(* ------------------------------------------------------------------------- *)

(* The typing of mask (from the typing of focus and of the tap,              *)
(* BEAL_PC_PROBE_TAP of part A)                                              *)
let BEAL_PC_PROBE_MASK = prove
 (`!(L:beal_series) si sj X a b.
        beal_pc_series L /\ beal_pc_groups X
        ==> beal_pc_probe L si X (beal_pc_probe_mask L si X sj a b)`,
  BEAL_PC_RLB_CITE_TAC BEAL_PCI_PROBE_MASK);;

let BEAL_PC_PROBE_MASK_SELF = prove
 (`!(L:beal_series) si X a b.
        beal_pc_series L /\ beal_pc_groups X
        ==> beal_pc_probe_mask L si X si a b = beal_pc_probe_tap L si X b`,
  BEAL_PC_RLB_CITE_TAC BEAL_PCI_PROBE_MASK_SELF);;

let BEAL_PC_PROBE_RES_MASK = prove
 (`!(L:beal_series) si sj X a b.
        beal_pc_series L /\ beal_pc_groups X /\ beal_cone_sector_le sj si
        ==> beal_pc_probe_res L si X (beal_pc_probe_mask L si X sj a b) sj =
            beal_pc_probe_tap L sj X b`,
  BEAL_PC_RLB_CITE_TAC BEAL_PCI_PROBE_RES_MASK);;

let BEAL_PC_PROBE_RES_MASK_APART = prove
 (`!(L:beal_series) si sj sk X a b.
        beal_pc_series L /\ beal_pc_groups X /\
        beal_cone_sector_le sj si /\ beal_cone_sector_le sk si /\
        beal_cone_sector_apart sj sk
        ==> beal_pc_probe_res L si X (beal_pc_probe_mask L si X sj a b) sk =
            beal_pc_probe_tap L sk X a`,
  BEAL_PC_RLB_CITE_TAC BEAL_PCI_PROBE_RES_MASK_APART);;

let BEAL_PC_PROBE_MASK_MONO = prove
 (`!(L:beal_series) si sj X a b c.
        beal_pc_series L /\ beal_pc_groups X /\ beal_cone_sector_le sj si /\
        (!r. r IN beal_cone_sector_set sj
             ==> beal_cone_temp r b <= beal_cone_temp r c)
        ==> beal_pc_probe_le (beal_pc_probe_mask L si X sj a b)
                             (beal_pc_probe_mask L si X sj a c)`,
  BEAL_PC_RLB_CITE_TAC BEAL_PCI_PROBE_MASK_MONO);;

let BEAL_PC_PROBE_TAP_LE_MASK = prove
 (`!(L:beal_series) si sj X a b.
        beal_pc_series L /\ beal_pc_groups X /\ beal_cone_sector_le sj si /\
        (!r. r IN beal_cone_sector_set sj
             ==> beal_cone_temp r a <= beal_cone_temp r b)
        ==> beal_pc_probe_le (beal_pc_probe_tap L si X a)
                             (beal_pc_probe_mask L si X sj a b)`,
  BEAL_PC_RLB_CITE_TAC BEAL_PCI_PROBE_TAP_LE_MASK);;

let BEAL_PC_PROBE_MASK_LE_TAP = prove
 (`!(L:beal_series) si sj X a b.
        beal_pc_series L /\ beal_pc_groups X /\ beal_cone_sector_le sj si /\
        (!r. r IN beal_cone_sector_set si
             ==> beal_cone_temp r a <= beal_cone_temp r b)
        ==> beal_pc_probe_le (beal_pc_probe_mask L si X sj a b)
                             (beal_pc_probe_tap L si X b)`,
  BEAL_PC_RLB_CITE_TAC BEAL_PCI_PROBE_MASK_LE_TAP);;

let BEAL_PC_PROBE_SHIFT_MASK = prove
 (`!(L:beal_series) si sj X a b c.
        beal_pc_series L /\ beal_pc_groups X /\ beal_cone_sector_le sj si
        ==> beal_pc_probe_shift L si X
              (beal_pc_probe_mask L si X sj a b) c =
            beal_pc_probe_mask L si X sj (a + c) (b + c)`,
  BEAL_PC_RLB_CITE_TAC BEAL_PCI_PROBE_SHIFT_MASK);;

(* ------------------------------------------------------------------------- *)
(* Worlds: supply of masks.                                                  *)
(* ------------------------------------------------------------------------- *)

(* The hypothesis makes W a world and types x *)
let BEAL_PC_WORLD_HAS_MASK_MAP = prove
 (`!(L:beal_series) W si sj X Y a b f x.
        beal_pc_series L /\ beal_pc_groups X /\ beal_pc_groups Y /\
        beal_cone_sector_le sj si /\
        (!i. group_homomorphism (X i,Y i) (f i)) /\
        beal_pc_world_has W (beal_pc_probe_mask L si X sj a b) x
        ==> beal_pc_world_has W (beal_pc_probe_mask L si Y sj a b)
                              (\i w. f i (x i w))`,
  BEAL_PC_RLB_CITE_TAC BEAL_PCI_WORLD_HAS_MASK_MAP);;

(* Injective on the carriers; the typing of x is a hypothesis: the           *)
(* hypothesis on f o x types f o x only                                      *)
let BEAL_PC_WORLD_HAS_MASK_OF_INJECTIVE = prove
 (`!(L:beal_series) W si sj X Y a b f x.
        beal_pc_series L /\ beal_pc_groups X /\ beal_pc_groups Y /\
        beal_cone_sector_le sj si /\
        (!i. group_homomorphism (X i,Y i) (f i)) /\
        eventually
         (\i. !u v. u IN group_carrier (X i) /\ v IN group_carrier (X i) /\
                    f i u = f i v ==> u = v) (FST L) /\
        beal_pc_val (\i. group_carrier (X i)) x /\
        beal_pc_world_has W (beal_pc_probe_mask L si Y sj a b)
                          (\i w. f i (x i w))
        ==> beal_pc_world_has W (beal_pc_probe_mask L si X sj a b) x`,
  BEAL_PC_RLB_CITE_TAC BEAL_PCI_WORLD_HAS_MASK_OF_INJECTIVE);;

(* J a finite set of idx, possibly EMPTY: then the right side is vacuous, so *)
(* beal_pc_world L W and the typing of x are hypotheses                      *)
let BEAL_PC_WORLD_HAS_MASK_PI = prove
 (`!(L:beal_series) W si sj J (Y:idx->I->(idx)group) a b x.
        beal_pc_series L /\ beal_pc_world L W /\ FINITE J /\
        (!j. j IN J ==> beal_pc_groups (Y j)) /\
        beal_cone_sector_le sj si /\
        beal_pc_val (\i. ixpi J (\j. group_carrier (Y j i))) x
        ==> (beal_pc_world_has W
               (beal_pc_probe_mask L si (\i. beal_ix_pi_group J (\j. Y j i))
                                   sj a b) x <=>
             !j. j IN J
                 ==> beal_pc_world_has W
                       (beal_pc_probe_mask L si (Y j) sj a b)
                       (\i w. ixapp J (x i w) j))`,
  BEAL_PC_RLB_CITE_ASM_TAC BEAL_PCI_WORLD_HAS_MASK_PI);;

type_invention_error := false;;
