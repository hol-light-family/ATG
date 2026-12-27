(* ========================================================================= *)
(* The free-attachment preorder of charts is confluent                       *)
(* (BEAL_PCI_CHART_DIAMOND): the charts above a chart are directed and the   *)
(* charts of a world form a filter.                                          *)
(*                                                                           *)
(*   BEAL_PCI_CHART_ISO_SYMM           an isomorphism of charts has an       *)
(*                                     inverse (the data: beal_pci_inv of e) *)
(*   BEAL_PCI_EDGE_TRANSPORT           an edge follows an isomorphism (the   *)
(*                                     same tag and address, the value       *)
(*                                     x o e)                                *)
(*   BEAL_PCI_EDGE_ISO_TRANSPORT       the targets of the two edges are      *)
(*                                     isomorphic (the map e on the first    *)
(*                                     component)                            *)
(*   BEAL_PCI_EDGE_AFTER               an edge follows a distinct edge (the  *)
(*                                     value x o ixfst)                      *)
(*   BEAL_PCI_EDGE_SWAP                the two orders of attaching give      *)
(*                                     isomorphic charts (the map            *)
(*                                     beal_pci_swap3)                       *)
(*   BEAL_PCI_RTC_CHURCH_ROSSER        the Church-Rosser lemma, with an      *)
(*                                     invariant                             *)
(*   BEAL_PCI_CHART_STEP_CONFLUENT     the local form of the next            *)
(*   BEAL_PCI_CHART_DIAMOND            the diamond: the charts above a chart *)
(*                                     are directed                          *)
(*   BEAL_PCI_WORLD_CHARTS_MONO, _TRUE, _AND                                 *)
(*                                     the filter properties of              *)
(*                                     beal_pci_world_charts: upward closed, *)
(*                                     T holds, closed under conjunction     *)
(*   BEAL_PCI_WORLD_EVENTUALLY_GE, _EVENTUALLY_ROOT_LE                       *)
(*                                     eventually the charts are above a     *)
(*                                     chart above the root, and above the   *)
(*                                     root                                  *)
(*   BEAL_PCI_WORLD_CHARTS_FORALL      a finite conjunction of eventual      *)
(*                                     properties                            *)
(*   BEAL_PCI_WORLD_CHARTS_EXISTS      a chart above the root with an        *)
(*                                     eventual property                     *)
(*                                                                           *)
(* Encoding: the general rules (finite types are finite sets of idx; the     *)
(* series is the two arguments u:(I)net, L:I->beal_pm; maps between families *)
(* are x:I->idx->idx, meaningful on the carriers; equivalences are maps with *)
(* BIJ; asymptotic quantities are representatives I->real with beal_asym_eq  *)
(* u, beal_asym_le u) are in the head of                                     *)
(* Beal/beal_probe_calculus_raw_probes.ml.                                   *)
(* - Edges and isomorphisms of charts are predicates on data                 *)
(*   (beal_pci_edge u L c t x a, beal_pci_chart_iso u L c d e), so each of   *)
(*   the first five statements is a THEOREM that names the data of the new   *)
(*   edge or isomorphism.                                                    *)
(* - From BEAL_PCI_CHART_DIAMOND the filter properties of                    *)
(*   beal_pci_world_charts are proved here.                                  *)
(* - BEAL_PCI_WORLD_EVENTUALLY_GE and BEAL_PCI_WORLD_EVENTUALLY_ROOT_LE have *)
(*   no hypothesis on the series and the world (they are the definition of   *)
(*   beal_pci_world_charts and the reflexivity of the order).                *)
(* - BEAL_PCI_WORLD_CHARTS_FORALL is over a finite set J of any type; it     *)
(*   needs beal_pc_series and beal_pci_world, like                           *)
(*   BEAL_PCI_WORLD_CHARTS_AND.                                              *)
(* Inputs: Beal/beal_probe_calculus_saturation_world.ml,                     *)
(* Beal/beal_probe_calculus_attachment.ml.                                   *)
(* The filter properties are used in                                         *)
(* Beal/beal_probe_calculus_saturation_typing.ml and the files above it.     *)
(* Arithmetic priority: real.                                                *)
(* ========================================================================= *)
(* Pruned for this repository: 15 of the 17 theorems of this file are kept.  *)

type_invention_error := false;;
needs "Beal/pbeal_prelude.ml";;
needs "Beal/beal_prelude.ml";;
needs "Beal/beal_probe_calculus_saturation_world.ml";;
needs "Beal/beal_probe_calculus_attachment.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* The inverse of an isomorphism of charts.                                  *)
(* ------------------------------------------------------------------------- *)

let BEAL_PCI_CHART_ISO_SYMM = prove
 (`!(u:(I)net) (L:I->beal_pm) c d e.
        beal_pc_series (u,L) /\ beal_pci_chart u L c /\ beal_pci_chart u L d /\
        beal_pci_chart_iso u L c d e
        ==> ?e'. beal_pci_chart_iso u L d c e'`,
  ASM_SMT_TAC[beal_pci_chart; beal_pci_chart_iso; BEAL_PCI_CTX_ISO_SYMM;
    BEAL_PCI_CHART_CAR_CTX; BEAL_PCI_INV; beal_pci_ctx_iso;
    beal_pci_projection]);;

(* ------------------------------------------------------------------------- *)
(* An edge follows an isomorphism.                                           *)
(* ------------------------------------------------------------------------- *)

let BEAL_PCI_EDGE_TRANSPORT = prove
 (`!(u:(I)net) (L:I->beal_pm) c d h t x a.
        beal_pc_series (u,L) /\ beal_pci_chart u L c /\ beal_pci_chart u L d /\
        beal_pci_chart_iso u L c d h /\ beal_pci_edge u L c t x a
        ==> beal_pci_edge u L d t (\i z. x i (h i z)) a`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[beal_pci_chart; beal_pci_chart_iso; beal_pci_edge] THEN
  STRIP_TAC THEN
  MP_TAC(ISPECL
   [`u:(I)net`; `L:I->beal_pm`; `beal_pci_chart_ctx (c:beal_pci_chart)`;
    `beal_pci_chart_ctx (d:beal_pci_chart)`; `h:I->idx->idx`]
   BEAL_PCI_CTX_ISO_EXT) THEN
  ASM_REWRITE_TAC[] THEN ASM_SMT_TAC[beal_pci_ctx_ext; BEAL_PCI_CHART_CAR_CTX;
    BEAL_PCI_CTX_SUPPLIES_EXT]);;

(* ------------------------------------------------------------------------- *)
(* The targets of an edge and of its transport are isomorphic.               *)
(* ------------------------------------------------------------------------- *)

let BEAL_PCI_EDGE_ISO_TRANSPORT = prove
 (`!(u:(I)net) (L:I->beal_pm) c d h t x a.
        beal_pc_series (u,L) /\ beal_pci_chart u L c /\ beal_pci_chart u L d /\
        beal_pci_chart_iso u L c d h /\ beal_pci_edge u L c t x a
        ==> beal_pci_chart_iso u L
              (beal_pci_edge_target L c t x a)
              (beal_pci_edge_target L d t (\i z. x i (h i z)) a)
              (\i p. ixpair (h i (ixfst p)) (ixsnd p))`,
  ASM_SIMP_TAC[beal_pci_chart; beal_pci_chart_iso; beal_pci_edge; beal_pci_tag;
    BEAL_PCI_EDGE_TARGET_CLAUSES; BEAL_PCI_PROJ_FRESH_CLAUSES; TR_BASIC_IXPAIR;
    BEAL_PCI_CTX_ISO_ATT; BEAL_PCI_CHART_CAR_CTX]);;

(* ------------------------------------------------------------------------- *)
(* An edge follows a distinct edge.                                          *)
(* ------------------------------------------------------------------------- *)

let BEAL_PCI_EDGE_AFTER = prove
 (`!(u:(I)net) (L:I->beal_pm) c t x a t' x' a'.
        beal_pc_series (u,L) /\ beal_pci_chart u L c /\
        beal_pci_edge u L c t x a /\ beal_pci_edge u L c t' x' a' /\
        ~(a = a')
        ==> beal_pci_edge u L (beal_pci_edge_target L c t' x' a')
                         t (\i p. x i (ixfst p)) a`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  UNDISCH_TAC `beal_pci_edge (u:(I)net) (L:I->beal_pm) c t x a` THEN
  UNDISCH_TAC `beal_pci_edge (u:(I)net) (L:I->beal_pm) c t' x' a'` THEN
  UNDISCH_TAC `beal_pci_chart (u:(I)net) (L:I->beal_pm) c` THEN
  ASM_SIMP_TAC[beal_pci_edge; BEAL_PCI_EDGE_TARGET_CLAUSES;
    BEAL_PCI_PROJ_FRESH_CLAUSES; beal_pci_chart; beal_pci_tag;
      BEAL_PCI_EDGE_TARGET_CHART] THEN
  STRIP_TAC THEN STRIP_TAC THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[IN_INSERT; TR_BASIC_IXPAIR] THEN CONJ_TAC THENL
   [ASM_SIMP_TAC[TR_BASIC_FORALL_IN_IXPROD; TR_BASIC_IXPAIR];
    ALL_TAC] THEN
  MATCH_MP_TAC BEAL_PCI_CTX_SUPPLIES_EXT THEN
  EXISTS_TAC `beal_pci_chart_ctx (c:beal_pci_chart)` THEN
  REWRITE_TAC[ETA_AX] THEN ASM_SMT_TAC[BEAL_PCI_CTX_ATT;
    BEAL_PCI_CTX_ATT_EXT; BEAL_PCI_CHART_CAR_CTX]);;

(* ------------------------------------------------------------------------- *)
(* Two distinct edges attached in either order give isomorphic charts.       *)
(* ------------------------------------------------------------------------- *)

let BEAL_PCI_EDGE_SWAP = prove
 (`!(u:(I)net) (L:I->beal_pm) c t x a t' x' a'.
        beal_pc_series (u,L) /\ beal_pci_chart u L c /\
        beal_pci_edge u L c t x a /\ beal_pci_edge u L c t' x' a' /\
        ~(a = a')
        ==> beal_pci_chart_iso u L
              (beal_pci_edge_target L (beal_pci_edge_target L c t x a)
                 t' (\i p. x' i (ixfst p)) a')
              (beal_pci_edge_target L (beal_pci_edge_target L c t' x' a')
                 t (\i p. x i (ixfst p)) a)
              (\i. beal_pci_swap3)`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[beal_pci_chart; beal_pci_chart_iso; beal_pci_edge; beal_pci_tag;
              BEAL_PCI_EDGE_TARGET_CLAUSES; BEAL_PCI_PROJ_FRESH_CLAUSES] THEN
  STRIP_TAC THEN
  REWRITE_TAC[beal_pci_swap3; TR_BASIC_IXPAIR] THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC BEAL_PCI_CTX_ATT_SWAP THEN
    ASM_REWRITE_TAC[BEAL_PCI_CHART_CAR_CTX];
    SET_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* The Church-Rosser lemma, with an invariant P of the relation (here:       *)
(* being a chart).                                                           *)
(* ------------------------------------------------------------------------- *)

let BEAL_PCI_RTC_CHURCH_ROSSER = prove
 (`!(R:A->A->bool) P.
        (!a b. P a /\ R a b ==> P b) /\
        (!a b c. P a /\ R a b /\ R a c
                 ==> ?d. (b = d \/ R b d) /\ RTC R c d)
        ==> !a b c. P a /\ RTC R a b /\ RTC R a c
                    ==> ?d. RTC R b d /\ RTC R c d`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `!a b:A. RTC R a b ==> P a ==> P b` ASSUME_TAC THENL
   [MATCH_MP_TAC RTC_INDUCT_L THEN ASM_MESON_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!d b:A. RTC R d b
            ==> RTC R d b /\
                !e. P d /\ R d e ==> ?a. RTC R e a /\ (b = a \/ R b a)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC RTC_INDUCT_L THEN ASM_SMT_TAC[RTC_REFL; RTC_TRANS_L;
      RTC_TRANS];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!a b:A. RTC R a b
            ==> RTC R a b /\
                !c. P a /\ RTC R a c ==> ?d. RTC R b d /\ RTC R c d`
   (fun th -> MESON_TAC[th]) THEN
  MATCH_MP_TAC RTC_INDUCT_L THEN ASM_SMT_TAC[RTC_REFL; RTC_TRANS_L]);;

(* ------------------------------------------------------------------------- *)
(* The diamond: amalgamation, the free-attachment preorder is confluent.     *)
(* ------------------------------------------------------------------------- *)

(* The local form (the hypothesis of BEAL_PCI_RTC_CHURCH_ROSSER) *)
let BEAL_PCI_CHART_STEP_CONFLUENT = prove
 (`!(u:(I)net) (L:I->beal_pm) c d e.
        beal_pc_series (u,L) /\ beal_pci_chart u L c /\
        beal_pci_chart_step u L c d /\ beal_pci_chart_step u L c e
        ==> ?k. (d = k \/ beal_pci_chart_step u L d k) /\
                RTC (beal_pci_chart_step u L) e k`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  UNDISCH_TAC `beal_pci_chart_step (u:(I)net) (L:I->beal_pm) c e` THEN
  GEN_REWRITE_TAC LAND_CONV [beal_pci_chart_step] THEN
  DISCH_THEN(DISJ_CASES_THEN2
   (CONJUNCTS_THEN2 ASSUME_TAC (X_CHOOSE_TAC `h:I->idx->idx`))
   (X_CHOOSE_THEN `t:beal_pci_tag` (X_CHOOSE_THEN `x:I->idx->idx`
     (X_CHOOSE_THEN `a:beal_pci_addr`
       (CONJUNCTS_THEN2 ASSUME_TAC SUBST_ALL_TAC))))) THENL
   [(* the step to e is an isomorphism: e steps back to c *)
    ASM_SMT_TAC[RTC_TRANS_R; RTC_INC; beal_pci_chart_step;
      BEAL_PCI_CHART_ISO_SYMM];
    ALL_TAC] THEN
  UNDISCH_TAC `beal_pci_chart_step (u:(I)net) (L:I->beal_pm) c d` THEN
  GEN_REWRITE_TAC LAND_CONV [beal_pci_chart_step] THEN
  DISCH_THEN(DISJ_CASES_THEN2
   (CONJUNCTS_THEN2 ASSUME_TAC (X_CHOOSE_TAC `h:I->idx->idx`))
   (X_CHOOSE_THEN `t':beal_pci_tag` (X_CHOOSE_THEN `x':I->idx->idx`
     (X_CHOOSE_THEN `a':beal_pci_addr`
       (CONJUNCTS_THEN2 ASSUME_TAC SUBST_ALL_TAC))))) THENL
   [(* the step to d is an isomorphism h: transport the edge along it *)
    EXISTS_TAC
     `beal_pci_edge_target (L:I->beal_pm) d t
        (\i z. (x:I->idx->idx) i ((h:I->idx->idx) i z)) a` THEN
    MP_TAC(SPEC_ALL BEAL_PCI_EDGE_TRANSPORT) THEN
    MP_TAC(SPEC_ALL BEAL_PCI_EDGE_ISO_TRANSPORT) THEN
    ASM_SMT_TAC[beal_pci_chart_step; RTC_INC; BEAL_PCI_EDGE_TARGET_CHART];
    ALL_TAC] THEN
  ASM_CASES_TAC `a':beal_pci_addr = a` THENL
   [(* the same address: the same edge *)
    ASM_SMT_TAC[BEAL_PCI_EDGE_ADDR_INJECTIVE; RTC_REFL;
      BEAL_PCI_EDGE_TARGET_CONG];
    ALL_TAC] THEN
  (* distinct addresses: attach each edge after the other and swap *)
  EXISTS_TAC
   `beal_pci_edge_target (L:I->beal_pm) (beal_pci_edge_target L c t' x' a')
      t (\i p. (x:I->idx->idx) i (ixfst p)) a` THEN
  MP_TAC(SPEC_ALL BEAL_PCI_EDGE_AFTER) THEN
  MP_TAC(ISPECL
   [`u:(I)net`; `L:I->beal_pm`; `c:beal_pci_chart`; `t':beal_pci_tag`;
    `x':I->idx->idx`; `a':beal_pci_addr`; `t:beal_pci_tag`; `x:I->idx->idx`;
    `a:beal_pci_addr`] BEAL_PCI_EDGE_AFTER) THEN
  MP_TAC(SPEC_ALL BEAL_PCI_EDGE_SWAP) THEN
  ASM_REWRITE_TAC[] THEN REPEAT DISCH_TAC THEN
  CONJ_TAC THENL
   [ASM_SMT_TAC[beal_pci_chart_step];
    ALL_TAC] THEN
  TRANS_TAC RTC_TRANS_R `beal_pci_edge_target (L:I->beal_pm)
    (beal_pci_edge_target L c t x a) t' (\i p. (x':I->idx->idx) i (ixfst p)) a'`
    THEN
  ASM_SMT_TAC[beal_pci_chart_step; RTC_INC; BEAL_PCI_EDGE_TARGET_CHART]);;

let BEAL_PCI_CHART_DIAMOND = prove
 (`!(u:(I)net) (L:I->beal_pm) c d e.
        beal_pc_series (u,L) /\ beal_pci_chart u L c /\
        beal_pci_chart_le u L c d /\ beal_pci_chart_le u L c e
        ==> ?k. beal_pci_chart_le u L d k /\ beal_pci_chart_le u L e k`,
  REPEAT GEN_TAC THEN REWRITE_TAC[beal_pci_chart_le] THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`beal_pci_chart_step (u:(I)net) (L:I->beal_pm)`;
    `beal_pci_chart (u:(I)net) (L:I->beal_pm)`] BEAL_PCI_RTC_CHURCH_ROSSER) THEN
  ASM_SIMP_TAC[BEAL_PCI_CHART_STEP_CHART; BEAL_PCI_CHART_STEP_CONFLUENT]);;

(* ------------------------------------------------------------------------- *)
(* The filter of large charts of a world (beal_pci_world_charts): the        *)
(* properties that hold eventually along it are closed under implication     *)
(* and, by the diamond, under conjunction.                                   *)
(* ------------------------------------------------------------------------- *)

let BEAL_PCI_WORLD_CHARTS_MONO = prove
 (`!(u:(I)net) (L:I->beal_pm) W p q.
        (!c. p c ==> q c) /\ beal_pci_world_charts u L W p
        ==> beal_pci_world_charts u L W q`,
  REWRITE_TAC[beal_pci_world_charts] THEN MESON_TAC[]);;

let BEAL_PCI_WORLD_CHARTS_TRUE = prove
 (`!(u:(I)net) (L:I->beal_pm) W. beal_pci_world_charts u L W (\c. T)`,
  REWRITE_TAC[beal_pci_world_charts; beal_pci_chart_le] THEN
  MESON_TAC[RTC_REFL]);;

let BEAL_PCI_WORLD_CHARTS_AND = prove
 (`!(u:(I)net) (L:I->beal_pm) W p q.
        beal_pc_series (u,L) /\ beal_pci_world u L W /\
        beal_pci_world_charts u L W p /\ beal_pci_world_charts u L W q
        ==> beal_pci_world_charts u L W (\c. p c /\ q c)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[beal_pci_world_charts; beal_pci_world] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2
     (X_CHOOSE_THEN `c1:beal_pci_chart` STRIP_ASSUME_TAC)
     (X_CHOOSE_THEN `c2:beal_pci_chart` STRIP_ASSUME_TAC)))) THEN
  MP_TAC(ISPECL
   [`u:(I)net`; `L:I->beal_pm`; `beal_pci_world_root (W:beal_pc_world)`;
    `c1:beal_pci_chart`; `c2:beal_pci_chart`] BEAL_PCI_CHART_DIAMOND) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `k:beal_pci_chart` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `k:beal_pci_chart` THEN
  RULE_ASSUM_TAC(REWRITE_RULE[beal_pci_chart_le]) THEN
  REWRITE_TAC[beal_pci_chart_le] THEN ASM_MESON_TAC[RTC_TRANS]);;

(* ------------------------------------------------------------------------- *)
(* Eventually the charts are above a chart above the root, and above the     *)
(* root (from the definition of beal_pci_world_charts).                      *)
(* ------------------------------------------------------------------------- *)

let BEAL_PCI_WORLD_EVENTUALLY_GE = prove
 (`!(u:(I)net) (L:I->beal_pm) W c.
        beal_pci_chart_le u L (beal_pci_world_root W) c
        ==> beal_pci_world_charts u L W (\d. beal_pci_chart_le u L c d)`,
  REWRITE_TAC[beal_pci_world_charts] THEN MESON_TAC[]);;

let BEAL_PCI_WORLD_EVENTUALLY_ROOT_LE = prove
 (`!(u:(I)net) (L:I->beal_pm) W.
        beal_pci_world_charts u L W
          (\c. beal_pci_chart_le u L (beal_pci_world_root W) c)`,
  ASM_SIMP_TAC[BEAL_PCI_WORLD_EVENTUALLY_GE; beal_pci_chart_le; RTC_REFL]);;

(* ------------------------------------------------------------------------- *)
(* More filter properties, used in the later files: a finite conjunction of  *)
(* eventual properties (it needs the diamond, like                           *)
(* BEAL_PCI_WORLD_CHARTS_AND) and a chart above the root with an eventual    *)
(* property.                                                                 *)
(* ------------------------------------------------------------------------- *)

let BEAL_PCI_WORLD_CHARTS_FORALL = prove
 (`!(u:(I)net) (L:I->beal_pm) W (J:K->bool) p.
        beal_pc_series (u,L) /\ beal_pci_world u L W /\ FINITE J /\
        (!j. j IN J ==> beal_pci_world_charts u L W (p j))
        ==> beal_pci_world_charts u L W (\c. !j. j IN J ==> p j c)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC)) THEN
  REWRITE_TAC[IMP_CONJ] THEN SPEC_TAC(`J:K->bool`,`J:K->bool`) THEN
  MATCH_MP_TAC FINITE_INDUCT_STRONG THEN
  REWRITE_TAC[NOT_IN_EMPTY; FORALL_IN_INSERT;
              BEAL_PCI_WORLD_CHARTS_TRUE] THEN
  ASM_SMT_TAC[BEAL_PCI_WORLD_CHARTS_AND]);;

let BEAL_PCI_WORLD_CHARTS_EXISTS = prove
 (`!(u:(I)net) (L:I->beal_pm) W p.
        beal_pci_world_charts u L W p
        ==> ?c. beal_pci_chart_le u L (beal_pci_world_root W) c /\ p c`,
  REWRITE_TAC[beal_pci_world_charts; beal_pci_chart_le] THEN
  MESON_TAC[RTC_REFL]);;

type_invention_error := false;;
