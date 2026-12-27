(* ========================================================================= *)
(* Tags, charts (a context with a projection of the sample space), edges (a  *)
(* supplied raw probe at a fresh address), isomorphisms and steps of charts, *)
(* the free-attachment preorder (part of the internal model of the probe     *)
(* calculus).                                                                *)
(*                                                                           *)
(*   c:beal_pci_chart = (ctx,proj)     the type of charts (an abbreviation)  *)
(*   beal_pci_tag u L t                t is a tag                            *)
(*   beal_pci_chart_ctx c, beal_pci_chart_proj c, beal_pci_chart_car c       *)
(*                                     the context, the projection and the   *)
(*                                     family of carriers of c               *)
(*   beal_pci_chart u L c              c is a chart                          *)
(*   beal_pci_chart_root G             the root chart of the context G       *)
(*   beal_pci_edge u L c t x a         (t, x, a) is an edge of c             *)
(*   beal_pci_edge_target L c t x a    the target of the edge                *)
(*   beal_pci_chart_iso u L c d e      e is an isomorphism of c and d        *)
(*   beal_pci_chart_step u L c d       a step: an isomorphism or an edge     *)
(*   beal_pci_chart_le u L             the preorder of charts                *)
(* Theorems:                                                                 *)
(*   BEAL_PCI_EDGE_ADDR_INJECTIVE      an edge of a chart is determined by   *)
(*                                     its address                           *)
(*   BEAL_PCI_EDGE_TARGET_CHART        the target of an edge is a chart      *)
(*   BEAL_PCI_EDGE_TARGET_CONG         congruence on the carrier             *)
(*   BEAL_PCI_EDGE_TARGET_CLAUSES, BEAL_PCI_CHART_CAR_CTX                    *)
(*                                     unfolding                             *)
(*   BEAL_PCI_CHART_STEP_CHART         a step ends in a chart                *)
(*   BEAL_PCI_CHART_LE_CHART           the same for the preorder             *)
(*   BEAL_PCI_CHART_LE_TRANS           the preorder is transitive            *)
(*   BEAL_PCI_CHART_STEP_LE            a step is an instance of the preorder *)
(*   BEAL_PCI_EXISTS_ATT               attach a supplied probe using a fresh *)
(*                                     address of the sample space           *)
(*                                                                           *)
(* Encoding: the general rules (finite types are finite sets of idx; the     *)
(* series is the two arguments u:(I)net, L:I->beal_pm; maps between          *)
(* families are x:I->idx->idx, meaningful on the carriers; equivalences are  *)
(* maps with BIJ; asymptotic quantities are representatives I->real with     *)
(* beal_asym_eq u, beal_asym_le u) are in the header of                      *)
(* Beal/beal_probe_calculus_raw_probes.ml.                                   *)
(* - A tag (a family X of finite abelian groups and a raw probe on it) is    *)
(*   the pair t = (X,P):beal_pci_tag (the type abbreviation is in            *)
(*   Beal/beal_probe_calculus_saturation_samples.ml, as is the type          *)
(*   (A,I)beal_pc_samples of the samples) with beal_pci_tag u L t.           *)
(* - A chart is the pair c = (ctx,proj) with beal_pci_chart u L c; its       *)
(*   family of carriers is beal_pci_chart_car c. The elements of the type    *)
(*   beal_pci_chart are the charts on subsets of idx.                        *)
(* - beal_pci_edge and beal_pci_chart_iso are predicates on the data         *)
(*   (t, x, a), respectively e. The condition on the request in              *)
(*   beal_pci_edge is an equation between pairs. beal_pci_chart_step is the  *)
(*   existence of the data; in the case of an isomorphism the validity of d  *)
(*   is a conjunct, in the case of an edge it is the theorem                 *)
(*   BEAL_PCI_EDGE_TARGET_CHART. The preorder is RTC of the steps            *)
(*   (Library/rstc.ml).                                                      *)
(* - Statements about the order of charts carry beal_pci_chart u L c for the *)
(*   lower chart; BEAL_PCI_CHART_LE_CHART gives it for the upper one.        *)
(* - BEAL_PCI_EXISTS_ATT: the upper chart is the pair                        *)
(*   (beal_pci_ctx_att L X (beal_pci_chart_ctx c) P x, p), and that p is a   *)
(*   projection is the conjunct beal_pci_projection ..; that the pair is a   *)
(*   chart follows (BEAL_PCI_CTX_ATT, or BEAL_PCI_CHART_LE_CHART). The       *)
(*   statement needs no hypothesis on the series.                            *)
(* Inputs: Beal/beal_probe_calculus_saturation_samples.ml,                   *)
(* Beal/beal_probe_calculus_raw_probes.ml; Library/rstc.ml (RTC, for the     *)
(* preorder of charts).                                                      *)
(* Arithmetic priority: real.                                                *)
(* ========================================================================= *)
(* Pruned for this repository: 21 of the 24 theorems of this file are kept.  *)

type_invention_error := false;;
needs "Beal/pbeal_prelude.ml";;
needs "Beal/beal_prelude.ml";;
needs "Beal/beal_probe_calculus_saturation_samples.ml";;
needs "Beal/beal_probe_calculus_raw_probes.ml";;
needs "Library/rstc.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* Tags, charts, edges, isomorphisms, steps.                                 *)
(* ------------------------------------------------------------------------- *)

new_type_abbrev("beal_pci_chart", `:beal_pci_ctx#beal_pci_proj`);;

(* A tag: a family X of finite abelian groups and a raw probe on it *)
let beal_pci_tag = new_definition
 `beal_pci_tag (u:(I)net) (L:I->beal_pm) (t:beal_pci_tag) <=>
    beal_pci_raw u L (FST t) (SND t)`;;

let beal_pci_chart_ctx = new_definition
 `beal_pci_chart_ctx (c:beal_pci_chart) = FST c`;;

let beal_pci_chart_proj = new_definition
 `beal_pci_chart_proj (c:beal_pci_chart) = SND c`;;

let beal_pci_chart_car = new_definition
 `beal_pci_chart_car (c:beal_pci_chart) = beal_pci_ctx_car (FST c)`;;

(* A chart: a context with a projection of the sample space *)
let beal_pci_chart = new_definition
 `beal_pci_chart (u:(I)net) (L:I->beal_pm) (c:beal_pci_chart) <=>
    beal_pci_ctx u L (beal_pci_chart_ctx c) /\
    beal_pci_projection (beal_pci_chart_car c) (beal_pci_chart_proj c)`;;

(* The root chart of a context *)
let beal_pci_chart_root = new_definition
 `(beal_pci_chart_root:beal_pci_ctx->beal_pci_chart) G =
    (G,beal_pci_proj_root (beal_pci_ctx_car G))`;;

(* An edge of c: the data (t, x, a) and the conditions (the probe is         *)
(* supplied, the address is fresh, the request of the address)               *)
let beal_pci_edge = new_definition
 `beal_pci_edge (u:(I)net) (L:I->beal_pm) (c:beal_pci_chart)
               (t:beal_pci_tag) (x:I->idx->idx) (a:beal_pci_addr) <=>
    beal_pci_tag u L t /\
    (!i d. d IN beal_pci_chart_car c i ==> x i d IN group_carrier (FST t i)) /\
    beal_pci_ctx_supplies u L (FST t) (beal_pci_chart_ctx c) (SND t) x /\
    ~(a IN beal_pci_proj_supp (beal_pci_chart_proj c)) /\
    beal_pci_address_request a =
    SOME(t,(\i w. x i (beal_pci_proj_map (beal_pci_chart_proj c) i w)))`;;

let beal_pci_edge_target = new_definition
 `beal_pci_edge_target (L:I->beal_pm) (c:beal_pci_chart)
                      (t:beal_pci_tag) (x:I->idx->idx) (a:beal_pci_addr) =
    (beal_pci_ctx_att L (FST t) (beal_pci_chart_ctx c) (SND t) x,
     beal_pci_proj_fresh (beal_pci_chart_proj c) (beal_pci_raw_car (SND t)) a)`;;

(* An isomorphism of the charts c and d: the data e and the conditions on    *)
(* the contexts, on the maps and on the supports                             *)
let beal_pci_chart_iso = new_definition
 `beal_pci_chart_iso (u:(I)net) (L:I->beal_pm) (c:beal_pci_chart)
                    (d:beal_pci_chart) (e:I->idx->idx) <=>
    beal_pci_ctx_iso u L (beal_pci_chart_ctx c) (beal_pci_chart_ctx d) e /\
    (!i w. e i (beal_pci_proj_map (beal_pci_chart_proj d) i w) =
           beal_pci_proj_map (beal_pci_chart_proj c) i w) /\
    beal_pci_proj_supp (beal_pci_chart_proj c) =
    beal_pci_proj_supp (beal_pci_chart_proj d)`;;

(* A step from c to d: an isomorphism or an edge *)
let beal_pci_chart_step = new_definition
 `beal_pci_chart_step (u:(I)net) (L:I->beal_pm) (c:beal_pci_chart)
                     (d:beal_pci_chart) <=>
    (beal_pci_chart u L d /\ ?e. beal_pci_chart_iso u L c d e) \/
    (?t x a. beal_pci_edge u L c t x a /\
             d = beal_pci_edge_target L c t x a)`;;

(* The preorder of charts: the reflexive transitive closure of the steps *)
let beal_pci_chart_le = new_definition
 `beal_pci_chart_le (u:(I)net) (L:I->beal_pm) =
    RTC (beal_pci_chart_step u L)`;;

(* ------------------------------------------------------------------------- *)
(* An edge of a chart is determined by its address. (The maps agree on the   *)
(* carriers; outside they are arbitrary. By BEAL_PCI_EDGE_TARGET_CONG below  *)
(* the targets of the two edges are then the same chart.)                    *)
(* ------------------------------------------------------------------------- *)

let BEAL_PCI_EDGE_ADDR_INJECTIVE = prove
 (`!(u:(I)net) (L:I->beal_pm) c t x a t' x'.
        beal_pci_chart u L c /\
        beal_pci_edge u L c t x a /\ beal_pci_edge u L c t' x' a
        ==> t = t' /\
            !i d. d IN beal_pci_chart_car c i ==> x i d = x' i d`,
  ASM_SMT_TAC[beal_pci_chart; beal_pci_edge; beal_pci_projection]);;

(* ------------------------------------------------------------------------- *)
(* The target of an edge is a chart (from BEAL_PCI_CTX_ATT and               *)
(* BEAL_PCI_PROJ_FRESH).                                                     *)
(* ------------------------------------------------------------------------- *)

let BEAL_PCI_EDGE_TARGET_CHART = prove
 (`!(u:(I)net) (L:I->beal_pm) c t x a.
        beal_pc_series (u,L) /\ beal_pci_chart u L c /\ beal_pci_edge u L c t x a
        ==> beal_pci_chart u L (beal_pci_edge_target L c t x a) /\
            beal_pci_chart_car (beal_pci_edge_target L c t x a) =
            (\i. ixprod (beal_pci_chart_car c i) (beal_pci_raw_car (SND t) i))`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[beal_pci_chart; beal_pci_edge; beal_pci_edge_target;
              beal_pci_chart_ctx; beal_pci_chart_proj; beal_pci_chart_car;
              beal_pci_tag] THEN
  ASM_SMT_TAC[BEAL_PCI_CTX_ATT; BEAL_PCI_PROJ_FRESH; beal_pci_raw; beal_pc_groups;
    beal_pci_raw_car; beal_pci_raw_grp; GROUP_CARRIER_NONEMPTY]);;

(* The target depends on the map only on the carrier. *)
let BEAL_PCI_EDGE_TARGET_CONG = prove
 (`!(L:I->beal_pm) c t x x' a.
        (!i d. d IN beal_pci_chart_car c i ==> x i d = x' i d)
        ==> beal_pci_edge_target L c t x a = beal_pci_edge_target L c t x' a`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[beal_pci_chart_car; beal_pci_edge_target; beal_pci_chart_ctx] THEN
  DISCH_TAC THEN REWRITE_TAC[PAIR_EQ; beal_pci_ctx_att] THEN
  ABS_TAC THEN AP_TERM_TAC THEN
  MATCH_MP_TAC BEAL_CONE_BODY_COMAP_CONGR THEN
  ASM_SIMP_TAC[TR_BASIC_FORALL_IN_IXPROD; TR_BASIC_IXPAIR]);;

let BEAL_PCI_EDGE_TARGET_CLAUSES = prove
 (`!(L:I->beal_pm) c t x a.
        beal_pci_chart_ctx (beal_pci_edge_target L c t x a) =
        beal_pci_ctx_att L (FST t) (beal_pci_chart_ctx c) (SND t) x /\
        beal_pci_chart_proj (beal_pci_edge_target L c t x a) =
        beal_pci_proj_fresh (beal_pci_chart_proj c) (beal_pci_raw_car (SND t)) a`,
  REWRITE_TAC[beal_pci_edge_target; beal_pci_chart_ctx; beal_pci_chart_proj]);;

let BEAL_PCI_CHART_CAR_CTX = prove
 (`!c:beal_pci_chart.
        beal_pci_ctx_car (beal_pci_chart_ctx c) = beal_pci_chart_car c`,
  REWRITE_TAC[beal_pci_chart_car; beal_pci_chart_ctx]);;

(* ------------------------------------------------------------------------- *)
(* Steps stay inside the charts.                                             *)
(* ------------------------------------------------------------------------- *)

let BEAL_PCI_CHART_STEP_CHART = prove
 (`!(u:(I)net) (L:I->beal_pm) c d.
        beal_pc_series (u,L) /\ beal_pci_chart u L c /\
        beal_pci_chart_step u L c d
        ==> beal_pci_chart u L d`,
  ASM_SMT_TAC[beal_pci_chart_step; BEAL_PCI_EDGE_TARGET_CHART]);;

let BEAL_PCI_CHART_LE_CHART = prove
 (`!(u:(I)net) (L:I->beal_pm) c d.
        beal_pc_series (u,L) /\ beal_pci_chart u L c /\ beal_pci_chart_le u L c d
        ==> beal_pci_chart u L d`,
  REPEAT GEN_TAC THEN REWRITE_TAC[beal_pci_chart_le] THEN
  ASM_CASES_TAC `beal_pc_series ((u:(I)net),(L:I->beal_pm))` THEN
  ASM_REWRITE_TAC[] THEN ONCE_REWRITE_TAC[CONJ_SYM] THEN
  REWRITE_TAC[IMP_CONJ] THEN
  SPEC_TAC(`d:beal_pci_chart`,`d:beal_pci_chart`) THEN
  SPEC_TAC(`c:beal_pci_chart`,`c:beal_pci_chart`) THEN
  MATCH_MP_TAC RTC_INDUCT_L THEN
  ASM_MESON_TAC[BEAL_PCI_CHART_STEP_CHART]);;

(* ------------------------------------------------------------------------- *)
(* The transitivity of the preorder of charts, BEAL_PCI_CHART_STEP_LE and    *)
(* BEAL_PCI_EXISTS_ATT.                                                      *)
(* ------------------------------------------------------------------------- *)

let BEAL_PCI_CHART_LE_TRANS = prove
 (`!(u:(I)net) (L:I->beal_pm) c d e.
        beal_pci_chart_le u L c d /\ beal_pci_chart_le u L d e
        ==> beal_pci_chart_le u L c e`,
  REWRITE_TAC[beal_pci_chart_le; RTC_TRANS]);;

let BEAL_PCI_CHART_STEP_LE = prove
 (`!(u:(I)net) (L:I->beal_pm) c d.
        beal_pci_chart_step u L c d ==> beal_pci_chart_le u L c d`,
  REWRITE_TAC[beal_pci_chart_le; RTC_INC]);;

(* Attach a supplied probe using a fresh address of the sample space. The    *)
(* upper chart is the pair (beal_pci_ctx_att .., p); that p is a projection  *)
(* is the first conjunct.                                                    *)
let BEAL_PCI_EXISTS_ATT = prove
 (`!(u:(I)net) (L:I->beal_pm) c X P x.
        beal_pci_chart u L c /\ beal_pci_raw u L X P /\
        (!i d. d IN beal_pci_chart_car c i ==> x i d IN group_carrier (X i)) /\
        beal_pci_ctx_supplies u L X (beal_pci_chart_ctx c) P x
        ==> ?p. beal_pci_projection
                  (\i. ixprod (beal_pci_chart_car c i) (beal_pci_raw_car P i))
                  p /\
                beal_pci_chart_le u L c
                  (beal_pci_ctx_att L X (beal_pci_chart_ctx c) P x,p) /\
                !i w. ixfst (beal_pci_proj_map p i w) =
                      beal_pci_proj_map (beal_pci_chart_proj c) i w`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [beal_pci_chart]) THEN
  FIRST_ASSUM(MP_TAC o ISPECL [`(X:I->(idx)group),(P:beal_pci_raw)`;
    `x:I->idx->idx`] o MATCH_MP BEAL_PCI_PROJECTION_EXISTS_ADDRESS) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_THEN `a:beal_pci_addr`
    STRIP_ASSUME_TAC) THEN
  EXISTS_TAC
   `beal_pci_proj_fresh (beal_pci_chart_proj (c:beal_pci_chart))
                        (beal_pci_raw_car (P:beal_pci_raw)) a` THEN
  REWRITE_TAC[BEAL_PCI_PROJ_FRESH_CLAUSES; TR_BASIC_IXPAIR] THEN
  ASM_SMT_TAC[BEAL_PCI_PROJ_FRESH; BEAL_PCI_RAW_FACTS; BEAL_PCI_CHART_STEP_LE;
    beal_pci_chart_step; beal_pci_edge_target; beal_pci_edge; beal_pci_tag]);;

type_invention_error := false;;
