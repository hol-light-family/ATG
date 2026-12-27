(* ========================================================================= *)
(* Transitions between comparable charts; the context predicates lifted to   *)
(* worlds; the generic world value of a context.                             *)
(*                                                                           *)
(*   beal_pci_transition u L c d f     f is a transition between the charts  *)
(*                                     c and d: a supply-reflecting context  *)
(*                                     map                                   *)
(*   BEAL_PCI_WORLD_CTX                the context of a world in a chart is  *)
(*                                     a context on the carriers of the      *)
(*                                     chart                                 *)
(*   BEAL_PCI_WORLD_CHARTS_MONO_CHART  beal_pci_world_charts is monotone     *)
(*                                     along implications that hold at the   *)
(*                                     charts of the series above the root   *)
(*                                     (the form in which every world-level  *)
(*                                     law is derived from its context-level *)
(*                                     law)                                  *)
(*   BEAL_PCI_WORLD_CHARTS_MONO_CHART_OF                                     *)
(*                                     the same with the statement at the    *)
(*                                     charts as the first hypothesis        *)
(*   BEAL_PCI_WORLD_TRANSITION_REFL, _TRANSITION_ISO, _TRANSITION_EDGE,      *)
(*   _TRANSITION_TRANS                 the transitions that the induction    *)
(*                                     composes, with their explicit maps:   *)
(*                                     \i t. t, the map of the isomorphism,  *)
(*                                     \i. ixfst, \i t. g i (k i t)          *)
(*   BEAL_PCI_WORLD_TRANSITION         comparable charts have a transition   *)
(*   BEAL_PCI_WORLD_TRANSITION_EVAL_LIFT, _TRANSITION_EXT_CTX                *)
(*                                     a transition and the lift of a chart  *)
(*                                     value; it is an extension of the      *)
(*                                     contexts of a world                   *)
(*   BEAL_PCI_WORLD_LIFT_ADM, _LIFT_TYPED, _LIFT_LOCAL, _LIFT_AT,            *)
(*   _LIFT_ASSIGNS, _LIFT_FREE, _LIFT_SUPPLIES                               *)
(*                                     the context predicates lifted from a  *)
(*                                     chart to the world                    *)
(*   BEAL_PCI_WORLD_LIFT_CHARTS        what their proofs share: the charts   *)
(*                                     above a chart, each with a transition *)
(*   BEAL_PCI_WORLD_CTX_SUPPLIES       supply in the context of a world, by  *)
(*                                     the shifted raw probe                 *)
(*   BEAL_PCI_WORLD_LIFT_SUPPLIES_AT   BEAL_PCI_WORLD_LIFT_SUPPLIES at one   *)
(*                                     chart                                 *)
(*   BEAL_PCI_WORLD_OF_CTX_WORLD       the world of a context is a world of  *)
(*                                     the series                            *)
(*   BEAL_PCI_WORLD_GENERIC            the generic value has its values in   *)
(*                                     the carriers of the context           *)
(*   BEAL_PCI_WORLD_CTX_OF_CTX         the context of the world of G in its  *)
(*                                     root chart is G                       *)
(*   BEAL_PCI_WORLD_GENERIC_TYPED,                                           *)
(*   _GENERIC_ASSIGNS, _GENERIC_SUPPLIES                                     *)
(*                                     the context predicates at the generic *)
(*                                     value                                 *)
(*   BEAL_PCI_WORLD_SUPPLIES_IFF_CTX   an implication between supplies of    *)
(*                                     two raw probes holds in all worlds    *)
(*                                     iff it holds in all contexts          *)
(*                                                                           *)
(* Proofs. BEAL_PCI_WORLD_TRANSITION is the induction along the steps of     *)
(* the order of charts, with its four cases as lemmas: the identity          *)
(* (BEAL_PCI_CTX_EXT_REFL), an isomorphism by BEAL_PCI_CTX_ISO_EXT and       *)
(* BEAL_PCI_CTX_ISO_SUPPLIES, an edge by BEAL_PCI_CTX_ATT_EXT and            *)
(* BEAL_PCI_CTX_SUPPLIES_ATT, the composition by BEAL_PCI_CTX_EXT_TRANS.     *)
(* BEAL_PCI_WORLD_LIFT_FREE uses BEAL_PCI_CTX_FREE_EXT (the comap of a       *)
(* comap). BEAL_PCI_WORLD_LIFT_SUPPLIES: at one chart above c first          *)
(* (BEAL_PCI_WORLD_TRANSITION_EVAL_LIFT, BEAL_PCI_WORLD_CTX_SUPPLIES twice,  *)
(* the last condition of the transition at the shifted raw probe), then the  *)
(* two directions through the charts. BEAL_PCI_WORLD_SUPPLIES_IFF_CTX: the   *)
(* generic world one way, the charts the other. The others follow from       *)
(* BEAL_PCI_WORLD_TRANSITION: BEAL_PCI_WORLD_LIFT_CHARTS, and by it          *)
(* BEAL_PCI_WORLD_LIFT_ADM, _LIFT_TYPED,                                     *)
(* _LIFT_LOCAL, _LIFT_AT, _LIFT_ASSIGNS (the laws BEAL_PCI_CTX_TYPED_EXT,    *)
(* _CTX_LOCAL_EXT, _CTX_AT_EXT, _CTX_ASSIGNS_EXT along the transition, and   *)
(* BEAL_PCI_WORLD_TRANSITION_EVAL_LIFT), BEAL_PCI_WORLD_TRANSITION_EXT_CTX   *)
(* (BEAL_PCI_CTX_EXT_SHIFT), BEAL_PCI_WORLD_CTX_SUPPLIES                     *)
(* (BEAL_PCI_CTX_SUPPLIES_SHIFT, _CTX_SHIFT_SHIFT, _CTX_SHIFT_ZERO), and     *)
(* the five theorems BEAL_PCI_WORLD_GENERIC_... from                         *)
(* BEAL_PCI_WORLD_LIFT_... (so the forms of the families fit).               *)
(*                                                                           *)
(* Encoding: the general rules (finite types are finite sets of idx; the     *)
(* series is the two arguments u:(I)net, L:I->beal_pm; maps between families *)
(* are x:I->idx->idx, meaningful on the carriers; equivalences are maps with *)
(* BIJ; asymptotic quantities are representatives I->real with beal_asym_eq  *)
(* u, beal_asym_le u) are in the head of                                     *)
(* Beal/beal_probe_calculus_raw_probes.ml. In this file:                     *)
(* - A transition is a predicate on the data f: f maps the carriers of d     *)
(*   into those of c, f o map d = map c, the context of d is an extension of *)
(*   that of c along f, and supply is reflected (for all raw probes and      *)
(*   typed values). That a transition exists is                              *)
(*   ?f. beal_pci_transition u L c d f.                                      *)
(* - A world is W with beal_pci_world u L W; a chart is c with               *)
(*   beal_pci_chart u L c, which for a chart above the root of a world of a  *)
(*   series is a theorem (BEAL_PCI_CHART_LE_CHART) and not a hypothesis;     *)
(*   that c is above the root is                                             *)
(*   beal_pci_chart_le u L (beal_pci_world_root W) c.                        *)
(* - A chart value is x:I->idx->B for BEAL_PCI_WORLD_LIFT_ADM, _LIFT_TYPED,  *)
(*   _LIFT_AT (values in any type), and x:I->idx->idx, typed on              *)
(*   beal_pci_chart_car c where the statement needs it, for _LIFT_LOCAL,     *)
(*   _LIFT_ASSIGNS, _LIFT_FREE, _LIFT_SUPPLIES.                              *)
(* - BEAL_PCI_WORLD_TRANSITION_EVAL_LIFT is stated on the carrier of d.      *)
(* - The generic value of a context enters as                                *)
(*   \i w. x i (beal_pci_world_generic G i w), which is beal_pci_chart_lift  *)
(*   of the root chart of the world.                                         *)
(* - BEAL_PCI_WORLD_SUPPLIES_IFF_CTX: the world side is written with the     *)
(*   conjuncts of beal_pci_read_mk (Beal/beal_probe_calculus_read_logic.ml:  *)
(*   the world is a world of the series, the value is in the carriers of     *)
(*   A), where the theorem is used; the quantifier over all contexts is over *)
(*   the contexts on subsets of idx.                                         *)
(* - The raw probe shifted against the offset of the world is                *)
(*   beal_pci_raw_shift L X P s for the sequence                             *)
(*   s = \i. --(beal_pci_world_offset W i).                                  *)
(* - BEAL_PCI_WORLD_LIFT_FREE: b is a family of bodies on an arbitrary       *)
(*   family of sets X:I->idx->bool (as beal_pci_world_free), with the typing *)
(*   of b and x.                                                             *)
(* - BEAL_PCI_WORLD_CTX_SUPPLIES: the chart is valid and the world arbitrary *)
(*   (only its offset enters).                                               *)
(* - BEAL_PCI_WORLD_CTX_OF_CTX is an equation between contexts; it needs the *)
(*   bodies of G to be bodies (shift by zero of a junk body is not the       *)
(*   body).                                                                  *)
(* The cost laws (Beal/beal_cone.ml): no STATEMENT of this file mentions     *)
(* them. The proofs do not use a law directly; they use the theorems of      *)
(* Beal/beal_probe_calculus_context.ml,                                      *)
(* Beal/beal_probe_calculus_free_probes.ml and                               *)
(* Beal/beal_probe_calculus_attachment.ml (BEAL_PCI_CTX_ISO_SUPPLIES,        *)
(* BEAL_PCI_CTX_SUPPLIES_ATT, BEAL_PCI_CTX_SUPPLIES_SHIFT,                   *)
(* BEAL_PCI_CTX_AT_EXT, ..), which need Beal/beal_cone.ml: no needs line     *)
(* for it here.                                                              *)
(* Inputs: Beal/beal_probe_calculus_saturation_diamond.ml,                   *)
(* Beal/beal_probe_calculus_saturation_typing.ml.                            *)
(* Used in Beal/beal_probe_calculus_saturation_assignments.ml                *)
(* (BEAL_PCI_WORLD_LIFT_AT), Beal/beal_probe_calculus_saturation_supplies.ml *)
(* (BEAL_PCI_WORLD_LIFT_LOCAL, _LIFT_FREE, _CTX_SUPPLIES, _LIFT_SUPPLIES),   *)
(* Beal/beal_probe_calculus_probe_basic.ml (BEAL_PCI_WORLD_GENERIC_TYPED,    *)
(* _GENERIC_SUPPLIES), Beal/beal_probe_calculus_read_evaluation.ml           *)
(* (BEAL_PCI_WORLD_SUPPLIES_IFF_CTX).                                        *)
(* Arithmetic priority: real.                                                *)
(* ========================================================================= *)
(* Pruned for this repository: 28 of the 30 theorems of this file are kept.  *)

type_invention_error := false;;
needs "Beal/pbeal_prelude.ml";;
needs "Beal/beal_prelude.ml";;
needs "Beal/beal_probe_calculus_saturation_diamond.ml";;
needs "Beal/beal_probe_calculus_saturation_typing.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* For comparable charts, a supply-reflecting context map: the transitions   *)
(* (a predicate on the data f).                                              *)
(* ------------------------------------------------------------------------- *)

let beal_pci_transition = new_definition
 `beal_pci_transition (u:(I)net) (L:I->beal_pm) (c:beal_pci_chart)
                     (d:beal_pci_chart) (f:I->idx->idx) <=>
    (!i t. t IN beal_pci_chart_car d i ==> f i t IN beal_pci_chart_car c i) /\
    (!i w. f i (beal_pci_proj_map (beal_pci_chart_proj d) i w) =
           beal_pci_proj_map (beal_pci_chart_proj c) i w) /\
    beal_pci_ctx_ext u L (beal_pci_chart_ctx c) (beal_pci_chart_ctx d) f /\
    (!X P x. beal_pci_raw u L X P /\
             (!i t. t IN beal_pci_chart_car c i
                    ==> x i t IN group_carrier (X i))
             ==> (beal_pci_ctx_supplies u L X (beal_pci_chart_ctx d) P
                    (\i t. x i (f i t)) <=>
                  beal_pci_ctx_supplies u L X (beal_pci_chart_ctx c) P x))`;;

(* ------------------------------------------------------------------------- *)
(* For the proofs of the world-level laws: the context of a world in a       *)
(* chart is a context on the carriers of the chart; and that a property      *)
(* holds for all large charts of W is monotone along implications that hold  *)
(* at the CHARTS of the series above the root (the charts above the root of  *)
(* a world of a series are charts by BEAL_PCI_CHART_LE_CHART).               *)
(* ------------------------------------------------------------------------- *)

let BEAL_PCI_WORLD_CTX = prove
 (`!(u:(I)net) (L:I->beal_pm) W c.
        beal_pc_series (u,L) /\ beal_pci_chart u L c
        ==> beal_pci_ctx u L (beal_pci_world_ctx L W c) /\
            beal_pci_ctx_car (beal_pci_world_ctx L W c) =
            beal_pci_chart_car c`,
  ASM_SMT_TAC[beal_pci_chart; beal_pci_world_ctx; BEAL_PCI_CTX_SHIFT_CLAUSES;
    BEAL_PCI_CHART_CAR_CTX; BEAL_PCI_CTX_SHIFT]);;

let BEAL_PCI_WORLD_CHARTS_MONO_CHART = prove
 (`!(u:(I)net) (L:I->beal_pm) W p q.
        beal_pc_series (u,L) /\ beal_pci_world u L W /\
        (!c. beal_pci_chart u L c /\
             beal_pci_chart_le u L (beal_pci_world_root W) c /\ p c
             ==> q c) /\
        beal_pci_world_charts u L W p
        ==> beal_pci_world_charts u L W q`,
  REPEAT GEN_TAC THEN REWRITE_TAC[beal_pci_world_charts; beal_pci_world] THEN
  STRIP_TAC THEN EXISTS_TAC `c:beal_pci_chart` THEN ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `d:beal_pci_chart` THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `beal_pci_chart_le (u:(I)net) (L:I->beal_pm)
                      (beal_pci_world_root (W:beal_pc_world)) d`
  ASSUME_TAC THENL
   [UNDISCH_TAC
     `beal_pci_chart_le (u:(I)net) (L:I->beal_pm) c (d:beal_pci_chart)` THEN
    UNDISCH_TAC
     `beal_pci_chart_le (u:(I)net) (L:I->beal_pm)
        (beal_pci_world_root (W:beal_pc_world)) c` THEN
    REWRITE_TAC[beal_pci_chart_le] THEN MESON_TAC[RTC_TRANS];
    ALL_TAC] THEN
  ASM_SMT_TAC[BEAL_PCI_CHART_LE_CHART]);;

(* BEAL_PCI_WORLD_CHARTS_MONO_CHART with the statement at the charts as the  *)
(* first hypothesis: p is read off a statement at hand by MATCH_MP           *)
let BEAL_PCI_WORLD_CHARTS_MONO_CHART_OF = prove
 (`!(u:(I)net) (L:I->beal_pm) W p q.
        beal_pci_world_charts u L W p
        ==> beal_pc_series (u,L) /\ beal_pci_world u L W /\
            (!c. beal_pci_chart u L c /\
                 beal_pci_chart_le u L (beal_pci_world_root W) c /\ p c
                 ==> q c)
            ==> beal_pci_world_charts u L W q`,
  ASM_SMT_TAC[BEAL_PCI_WORLD_CHARTS_MONO_CHART]);;

(* ------------------------------------------------------------------------- *)
(* Transitions between comparable charts.                                    *)
(* ------------------------------------------------------------------------- *)

(* The four cases of the induction of BEAL_PCI_WORLD_TRANSITION: the         *)
(* identity, an isomorphism of charts, an edge, and the composition.         *)
let BEAL_PCI_WORLD_TRANSITION_REFL = prove
 (`!(u:(I)net) (L:I->beal_pm) c.
        beal_pc_series (u,L) /\ beal_pci_chart u L c
        ==> beal_pci_transition u L c c (\i t. t)`,
  ASM_SIMP_TAC[beal_pci_chart; beal_pci_transition; ETA_AX;
    BEAL_PCI_CTX_EXT_REFL]);;

let BEAL_PCI_WORLD_TRANSITION_ISO = prove
 (`!(u:(I)net) (L:I->beal_pm) c d e.
        beal_pc_series (u,L) /\ beal_pci_chart u L c /\
        beal_pci_chart u L d /\ beal_pci_chart_iso u L c d e
        ==> beal_pci_transition u L c d e`,
  REPEAT GEN_TAC THEN REWRITE_TAC[beal_pci_chart; beal_pci_chart_iso] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[beal_pci_transition] THEN
  REPEAT CONJ_TAC THENL
   [ASM_SMT_TAC[beal_pci_ctx_iso; BIJ; INJ; BEAL_PCI_CHART_CAR_CTX];
    MATCH_MP_TAC BEAL_PCI_CTX_ISO_EXT THEN ASM_REWRITE_TAC[];
    ASM_SMT_TAC[BEAL_PCI_CTX_ISO_SUPPLIES; BEAL_PCI_CHART_CAR_CTX]]);;

let BEAL_PCI_WORLD_TRANSITION_EDGE = prove
 (`!(u:(I)net) (L:I->beal_pm) c t x a.
        beal_pc_series (u,L) /\ beal_pci_chart u L c /\
        beal_pci_edge u L c t x a
        ==> beal_pci_transition u L c (beal_pci_edge_target L c t x a)
              (\i. ixfst)`,
  ASM_SIMP_TAC[BEAL_PCI_EDGE_TARGET_CHART; beal_pci_edge; beal_pci_tag;
    beal_pci_chart; beal_pci_transition; BEAL_PCI_EDGE_TARGET_CLAUSES;
    BEAL_PCI_PROJ_FRESH_CLAUSES; TR_BASIC_IXPAIR; RH_PRICE_JOINT_SPLIT_IN_IXPROD;
    BEAL_PCI_CTX_ATT_EXT; BEAL_PCI_CHART_CAR_CTX; BEAL_PCI_CTX_SUPPLIES_ATT]);;

let BEAL_PCI_WORLD_TRANSITION_TRANS = prove
 (`!(u:(I)net) (L:I->beal_pm) c d e g k.
        beal_pc_series (u,L) /\ beal_pci_chart u L c /\
        beal_pci_chart u L d /\ beal_pci_chart u L e /\
        beal_pci_transition u L c d g /\ beal_pci_transition u L d e k
        ==> beal_pci_transition u L c e (\i t. g i (k i t))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[beal_pci_chart; beal_pci_transition] THEN
  STRIP_TAC THEN REPEAT CONJ_TAC THENL
   [ASM_SIMP_TAC[];
    ASM_REWRITE_TAC[];
    ASM_SMT_TAC[BEAL_PCI_CTX_EXT_TRANS];
    REPEAT GEN_TAC THEN
    STRIP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPECL
     [`X:I->(idx)group`; `P:beal_pci_raw`;
      `\(i:I) (t:idx). (x:I->idx->idx) i (g i t)`]) THEN
    ASM_SMT_TAC[]]);;

(* Comparable charts have a transition *)
let BEAL_PCI_WORLD_TRANSITION = prove
 (`!(u:(I)net) (L:I->beal_pm) c d.
        beal_pc_series (u,L) /\ beal_pci_chart u L c /\
        beal_pci_chart_le u L c d
        ==> ?f. beal_pci_transition u L c d f`,
  REPEAT GEN_TAC THEN REWRITE_TAC[beal_pci_chart_le] THEN
  ASM_CASES_TAC `beal_pc_series ((u:(I)net),(L:I->beal_pm))` THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `!c d. RTC (beal_pci_chart_step (u:(I)net) (L:I->beal_pm)) c d
          ==> beal_pci_chart u L c
              ==> beal_pci_chart u L d /\ ?f. beal_pci_transition u L c d f`
   (fun th -> MESON_TAC[th]) THEN
  MATCH_MP_TAC RTC_INDUCT_L THEN CONJ_TAC THENL
   [ASM_SMT_TAC[BEAL_PCI_WORLD_TRANSITION_REFL];
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC
   [`c:beal_pci_chart`; `d:beal_pci_chart`; `e:beal_pci_chart`] THEN
  DISCH_THEN(CONJUNCTS_THEN2 MP_TAC ASSUME_TAC) THEN
  DISCH_THEN(fun th -> DISCH_TAC THEN MP_TAC th) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (X_CHOOSE_TAC `g:I->idx->idx`)) THEN
  SUBGOAL_THEN `beal_pci_chart (u:(I)net) (L:I->beal_pm) e` ASSUME_TAC THENL
   [ASM_SIMP_TAC[BEAL_PCI_CHART_STEP_CHART];
    ASM_REWRITE_TAC[]] THEN
  SUBGOAL_THEN
   `?k. beal_pci_transition (u:(I)net) (L:I->beal_pm) d e k`
  (X_CHOOSE_TAC `k:I->idx->idx`) THENL
   [ASM_SMT_TAC[beal_pci_chart_step; BEAL_PCI_WORLD_TRANSITION_ISO;
      BEAL_PCI_WORLD_TRANSITION_EDGE];
    ASM_SMT_TAC[BEAL_PCI_WORLD_TRANSITION_TRANS]]);;

(* An equation between maps on the carrier of d; values in any type *)
let BEAL_PCI_WORLD_TRANSITION_EVAL_LIFT = prove
 (`!(u:(I)net) (L:I->beal_pm) c d f (x:I->idx->B).
        beal_pci_chart u L d /\ beal_pci_transition u L c d f
        ==> !i t. t IN beal_pci_chart_car d i
                  ==> beal_pci_chart_eval d (beal_pci_chart_lift c x) i t =
                      x i (f i t)`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[beal_pci_chart; beal_pci_projection; beal_pci_transition] THEN
  STRIP_TAC THEN REPEAT GEN_TAC THEN DISCH_TAC THEN
  REWRITE_TAC[beal_pci_chart_eval; beal_pci_chart_lift;
              beal_pci_chart_section] THEN
  ASM_SMT_TAC[]);;

(* From the extension of the contexts and BEAL_PCI_CTX_EXT_SHIFT *)
let BEAL_PCI_WORLD_TRANSITION_EXT_CTX = prove
 (`!(u:(I)net) (L:I->beal_pm) c d f W.
        beal_pc_series (u,L) /\ beal_pci_chart u L c /\
        beal_pci_chart u L d /\ beal_pci_transition u L c d f
        ==> beal_pci_ctx_ext u L (beal_pci_world_ctx L W c)
                                 (beal_pci_world_ctx L W d) f`,
  ASM_SMT_TAC[beal_pci_transition; beal_pci_chart; beal_pci_world_ctx;
    BEAL_PCI_CTX_EXT_SHIFT]);;

(* ------------------------------------------------------------------------- *)
(* The context predicates lifted from a chart to the world.                  *)
(* ------------------------------------------------------------------------- *)

(* What the proofs of the lifted predicates share: a statement at the charts *)
(* of W holds if it holds at every chart d above c, given the transition f   *)
(* from c to d, the extension of the contexts along f and the evaluation of  *)
(* the lift of x at d                                                        *)
let BEAL_PCI_WORLD_LIFT_CHARTS = prove
 (`!c (x:I->idx->B) (u:(I)net) (L:I->beal_pm) W q.
        beal_pc_series (u,L) /\ beal_pci_world u L W /\
        beal_pci_chart_le u L (beal_pci_world_root W) c /\
        (!d f. beal_pci_chart u L d /\
               beal_pci_chart_le u L (beal_pci_world_root W) d /\
               beal_pci_chart_le u L c d /\ beal_pci_chart u L c /\
               beal_pci_transition u L c d f /\
               beal_pci_ctx_ext u L (beal_pci_world_ctx L W c)
                                    (beal_pci_world_ctx L W d) f /\
               (!i t. t IN beal_pci_chart_car d i
                      ==> beal_pci_chart_eval d (beal_pci_chart_lift c x) i t =
                          x i (f i t))
               ==> q d)
        ==> beal_pci_world_charts u L W q`,
  ASM_SMT_TAC[BEAL_PCI_WORLD_CHARTS_MONO_CHART; BEAL_PCI_WORLD_EVENTUALLY_GE;
    BEAL_PCI_CHART_LE_CHART; beal_pci_world; BEAL_PCI_WORLD_TRANSITION;
    BEAL_PCI_WORLD_TRANSITION_EXT_CTX; BEAL_PCI_WORLD_TRANSITION_EVAL_LIFT]);;

(* From BEAL_PCI_WORLD_LIFT_CHARTS *)
let BEAL_PCI_WORLD_LIFT_ADM = prove
 (`!(u:(I)net) (L:I->beal_pm) W c (x:I->idx->B).
        beal_pc_series (u,L) /\ beal_pci_world u L W /\
        beal_pci_chart_le u L (beal_pci_world_root W) c
        ==> beal_pci_world_adm u L W (beal_pci_chart_lift c x)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[beal_pci_world_adm] THEN
  MATCH_MP_TAC(ISPECL [`c:beal_pci_chart`; `x:I->idx->B`]
    BEAL_PCI_WORLD_LIFT_CHARTS) THEN ASM_SIMP_TAC[beal_pci_chart_recovers;
      ALWAYS_EVENTUALLY; beal_pci_chart; beal_pci_projection; beal_pci_chart_lift;
      beal_pci_transition]);;

(* From BEAL_PCI_WORLD_TRANSITION: BEAL_PCI_CTX_TYPED_EXT along the          *)
(* transition (BEAL_PCI_WORLD_LIFT_CHARTS)                                   *)
let BEAL_PCI_WORLD_LIFT_TYPED = prove
 (`!(u:(I)net) (L:I->beal_pm) W c si (x:I->idx->B).
        beal_pc_series (u,L) /\ beal_pci_world u L W /\
        beal_pci_chart_le u L (beal_pci_world_root W) c /\
        beal_pci_ctx_typed u (beal_pci_world_ctx L W c) si x
        ==> beal_pci_world_typed u L W si (beal_pci_chart_lift c x)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[beal_pci_world_typed] THEN CONJ_TAC THENL
   [MATCH_MP_TAC BEAL_PCI_WORLD_LIFT_ADM THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  MATCH_MP_TAC(ISPECL [`c:beal_pci_chart`; `x:I->idx->B`]
    BEAL_PCI_WORLD_LIFT_CHARTS) THEN ASM_REWRITE_TAC[] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`u:(I)net`; `L:I->beal_pm`; `beal_pci_world_ctx (L:I->beal_pm) W c`;
    `beal_pci_world_ctx (L:I->beal_pm) W d`; `si:beal_sector`;
    `x:I->idx->B`; `f:I->idx->idx`] BEAL_PCI_CTX_TYPED_EXT) THEN
  ASM_SMT_TAC[beal_pci_ctx_typed; EVENTUALLY_MONO; beal_cone_env_typed;
    BEAL_PCI_WORLD_CTX; BEAL_PCI_CTX_FACTS; BEAL_CONE_ENV_REL_IN]);;

(* From BEAL_PCI_WORLD_TRANSITION: BEAL_PCI_CTX_LOCAL_EXT along the          *)
(* transition (BEAL_PCI_WORLD_LIFT_CHARTS)                                   *)
let BEAL_PCI_WORLD_LIFT_LOCAL = prove
 (`!(u:(I)net) (L:I->beal_pm) W c A x.
        beal_pc_series (u,L) /\ beal_pci_world u L W /\
        beal_pci_chart_le u L (beal_pci_world_root W) c /\
        beal_pci_ctx_local u (beal_pci_world_ctx L W c) A x
        ==> beal_pci_world_local u L W A (beal_pci_chart_lift c x)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[beal_pci_world_local] THEN
  ASM_SMT_TAC[BEAL_PCI_WORLD_LIFT_ADM; BEAL_PCI_WORLD_LIFT_CHARTS;
    BEAL_PCI_CTX_LOCAL_CONGR; BEAL_PCI_CTX_LOCAL_EXT; BEAL_PCI_WORLD_CTX;
    ALWAYS_EVENTUALLY]);;

(* From BEAL_PCI_WORLD_TRANSITION: BEAL_PCI_CTX_AT_EXT along the             *)
(* transition (BEAL_PCI_WORLD_LIFT_CHARTS)                                   *)
let BEAL_PCI_WORLD_LIFT_AT = prove
 (`!(u:(I)net) (L:I->beal_pm) W c s (x:I->idx->B).
        beal_pc_series (u,L) /\ beal_pci_world u L W /\
        beal_pci_chart_le u L (beal_pci_world_root W) c /\
        beal_pci_ctx_at u L (beal_pci_world_ctx L W c) s x
        ==> beal_pci_world_at_seq u L W s (beal_pci_chart_lift c x)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[beal_pci_world_at_seq] THEN CONJ_TAC THENL
   [MATCH_MP_TAC BEAL_PCI_WORLD_LIFT_ADM THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  MATCH_MP_TAC(ISPECL [`c:beal_pci_chart`; `x:I->idx->B`]
    BEAL_PCI_WORLD_LIFT_CHARTS) THEN ASM_SMT_TAC[BEAL_PCI_CTX_AT_CONGR;
      BEAL_PCI_CTX_AT_EXT; BEAL_PCI_WORLD_CTX; ALWAYS_EVENTUALLY]);;

(* From BEAL_PCI_WORLD_TRANSITION: BEAL_PCI_CTX_ASSIGNS_EXT along the        *)
(* transition (BEAL_PCI_WORLD_LIFT_CHARTS)                                   *)
let BEAL_PCI_WORLD_LIFT_ASSIGNS = prove
 (`!(u:(I)net) (L:I->beal_pm) W c A x.
        beal_pc_series (u,L) /\ beal_pci_world u L W /\
        beal_pci_chart_le u L (beal_pci_world_root W) c /\
        beal_pci_ctx_assigns u L (beal_pci_world_ctx L W c) A x
        ==> beal_pci_world_assigns u L W A (beal_pci_chart_lift c x)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[beal_pci_world_assigns] THEN CONJ_TAC THENL
   [MATCH_MP_TAC BEAL_PCI_WORLD_LIFT_ADM THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  MATCH_MP_TAC(ISPECL [`c:beal_pci_chart`; `x:I->idx->idx`]
    BEAL_PCI_WORLD_LIFT_CHARTS) THEN ASM_REWRITE_TAC[] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MATCH_MP_TAC BEAL_PCI_CTX_ASSIGNS_CONGR THEN
  ASM_SMT_TAC[BEAL_PCI_CTX_ASSIGNS_EXT; BEAL_PCI_WORLD_CTX; ALWAYS_EVENTUALLY]);;

(* b is a family of bodies on the family X of sets, x has its values in X *)
let BEAL_PCI_WORLD_LIFT_FREE = prove
 (`!(u:(I)net) (L:I->beal_pm) W c X b x.
        beal_pc_series (u,L) /\ beal_pci_world u L W /\
        beal_pci_chart_le u L (beal_pci_world_root W) c /\
        (!i. beal_cone_body (L i) (X i) (b i)) /\
        (!i t. t IN beal_pci_chart_car c i ==> x i t IN X i) /\
        beal_pci_ctx_free u L (beal_pci_world_ctx L W c)
          (\i. beal_cone_body_comap (L i) (X i) (beal_pci_chart_car c i)
                 (b i) (x i))
        ==> beal_pci_world_free u L W X b (beal_pci_chart_lift c x)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[beal_pci_world_free] THEN CONJ_TAC THENL
   [MATCH_MP_TAC BEAL_PCI_WORLD_LIFT_ADM THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  MATCH_MP_TAC(ISPECL [`c:beal_pci_chart`; `x:I->idx->idx`]
    BEAL_PCI_WORLD_LIFT_CHARTS) THEN ASM_REWRITE_TAC[] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP BEAL_PCI_SERIES_FACTS) THEN
  MP_TAC(ISPECL
   [`u:(I)net`; `L:I->beal_pm`; `beal_pci_world_ctx (L:I->beal_pm) W c`;
    `beal_pci_world_ctx (L:I->beal_pm) W d`;
    `\i. beal_cone_body_comap ((L:I->beal_pm) i) (X i)
           (beal_pci_chart_car (c:beal_pci_chart) i) (b i)
           ((x:I->idx->idx) i)`;
    `f:I->idx->idx`] BEAL_PCI_CTX_FREE_EXT) THEN
  ASM_SIMP_TAC[BEAL_PCI_WORLD_CTX] THEN ANTS_TAC THENL
   [ASM_SIMP_TAC[BEAL_CONE_BODY_COMAP];
    ALL_TAC] THEN
  MATCH_MP_TAC EQ_IMP THEN AP_TERM_TAC THEN ASM_SMT_TAC[BEAL_CONE_BODY_COMAP_COMAP;
    BEAL_CONE_BODY_COMAP_CONGR; beal_pci_transition]);;

(* From BEAL_PCI_CTX_SUPPLIES_SHIFT, BEAL_PCI_CTX_SHIFT_SHIFT and            *)
(* BEAL_PCI_CTX_SHIFT_ZERO                                                   *)
let BEAL_PCI_WORLD_CTX_SUPPLIES = prove
 (`!(u:(I)net) (L:I->beal_pm) W c X P x.
        beal_pc_series (u,L) /\ beal_pci_chart u L c /\
        beal_pci_raw u L X P /\
        (!i t. t IN beal_pci_chart_car c i ==> x i t IN group_carrier (X i))
        ==> (beal_pci_ctx_supplies u L X (beal_pci_world_ctx L W c) P x <=>
             beal_pci_ctx_supplies u L X (beal_pci_chart_ctx c)
               (beal_pci_raw_shift L X P
                  (\i. --(beal_pci_world_offset W i))) x)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`u:(I)net`; `L:I->beal_pm`; `X:I->(idx)group`;
    `beal_pci_world_ctx (L:I->beal_pm) W c`; `P:beal_pci_raw`;
    `x:I->idx->idx`;
    `(\i. --(beal_pci_world_offset (W:beal_pc_world) i)):I->real^2`]
   BEAL_PCI_CTX_SUPPLIES_SHIFT) THEN
  ASM_SIMP_TAC[BEAL_PCI_WORLD_CTX] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  SUBGOAL_THEN
   `beal_pci_ctx_shift (L:I->beal_pm) (beal_pci_world_ctx L W c)
      (\i. --(beal_pci_world_offset W i)) = beal_pci_chart_ctx c`
   (fun th -> REWRITE_TAC[th]) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [beal_pci_chart]) THEN
  ASM_SIMP_TAC[beal_pci_world_ctx; BEAL_PCI_CTX_SHIFT_SHIFT; VECTOR_ADD_RINV;
    BEAL_PCI_CTX_SHIFT_ZERO]);;

(* BEAL_PCI_WORLD_LIFT_SUPPLIES at one chart d above c *)
let BEAL_PCI_WORLD_LIFT_SUPPLIES_AT = prove
 (`!(u:(I)net) (L:I->beal_pm) W c d X P x.
        beal_pc_series (u,L) /\ beal_pci_chart u L c /\
        beal_pci_chart u L d /\ beal_pci_chart_le u L c d /\
        beal_pci_raw u L X P /\
        (!i t. t IN beal_pci_chart_car c i ==> x i t IN group_carrier (X i))
        ==> (beal_pci_ctx_supplies u L X (beal_pci_world_ctx L W d) P
               (beal_pci_chart_eval d (beal_pci_chart_lift c x)) <=>
             beal_pci_ctx_supplies u L X (beal_pci_world_ctx L W c) P x)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPEC_ALL BEAL_PCI_WORLD_TRANSITION) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_TAC `f:I->idx->idx`) THEN
  MP_TAC(ISPECL
   [`u:(I)net`; `L:I->beal_pm`; `c:beal_pci_chart`; `d:beal_pci_chart`;
    `f:I->idx->idx`; `x:I->idx->idx`] BEAL_PCI_WORLD_TRANSITION_EVAL_LIFT) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  FIRST_X_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [beal_pci_transition]) THEN
  TRANS_TAC EQ_TRANS `beal_pci_ctx_supplies (u:(I)net) (L:I->beal_pm) X
    (beal_pci_world_ctx L (W:beal_pc_world) (d:beal_pci_chart)) (P:beal_pci_raw)
    (\i t. (x:I->idx->idx) i (f i t))` THEN
  CONJ_TAC THENL
   [EQ_TAC THEN
    MATCH_MP_TAC(REWRITE_RULE[IMP_CONJ_ALT] BEAL_PCI_CTX_SUPPLIES_CONGR) THEN
    ASM_SIMP_TAC[ALWAYS_EVENTUALLY; BEAL_PCI_WORLD_CTX];
    ALL_TAC] THEN
  ASM_SIMP_TAC[BEAL_PCI_WORLD_CTX_SUPPLIES; BEAL_PCI_RAW_SHIFT]);;

let BEAL_PCI_WORLD_LIFT_SUPPLIES = prove
 (`!(u:(I)net) (L:I->beal_pm) W c X P x.
        beal_pc_series (u,L) /\ beal_pci_world u L W /\
        beal_pci_chart_le u L (beal_pci_world_root W) c /\
        beal_pci_raw u L X P /\
        (!i t. t IN beal_pci_chart_car c i ==> x i t IN group_carrier (X i))
        ==> (beal_pci_world_supplies u L W X P (beal_pci_chart_lift c x) <=>
             beal_pci_ctx_supplies u L X (beal_pci_world_ctx L W c) P x)`,
  REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[beal_pci_world_supplies; BEAL_PCI_WORLD_LIFT_ADM] THEN
  EQ_TAC THENL
   [ASM_SMT_TAC[BEAL_PCI_WORLD_CHARTS_AND; BEAL_PCI_WORLD_EVENTUALLY_GE;
     BEAL_PCI_WORLD_CHARTS_EXISTS; BEAL_PCI_WORLD_LIFT_SUPPLIES_AT;
     BEAL_PCI_CHART_LE_CHART; beal_pci_world];
    ASM_SMT_TAC[BEAL_PCI_WORLD_CHARTS_MONO_CHART; BEAL_PCI_WORLD_EVENTUALLY_GE;
      BEAL_PCI_WORLD_LIFT_SUPPLIES_AT; BEAL_PCI_CHART_LE_CHART; beal_pci_world]]);;

(* ------------------------------------------------------------------------- *)
(* The world of a context and its generic value.                             *)
(* ------------------------------------------------------------------------- *)

(* The world of a context is a world of the series *)
let BEAL_PCI_WORLD_OF_CTX_WORLD = prove
 (`!(u:(I)net) (L:I->beal_pm) G.
        beal_pci_ctx u L G
        ==> beal_pci_world u L (beal_pci_world_of_ctx G)`,
  ASM_SMT_TAC[beal_pci_world; beal_pci_world_of_ctx; BEAL_PCI_WORLD_MK;
    beal_pci_chart; beal_pci_chart_root; beal_pci_chart_ctx; beal_pci_chart_proj;
    beal_pci_chart_car; BEAL_PCI_PROJ_ROOT; beal_pci_ctx]);;

(* The generic value has its values in the carriers of the context *)
let BEAL_PCI_WORLD_GENERIC = prove
 (`!(u:(I)net) (L:I->beal_pm) G.
        beal_pci_ctx u L G
        ==> beal_pc_val (beal_pci_ctx_car G) (beal_pci_world_generic G)`,
  ASM_SMT_TAC[BEAL_PCI_WORLD_OF_CTX_WORLD; beal_pci_world; beal_pci_chart;
    beal_pci_projection; beal_pc_val; beal_pci_world_generic;
    beal_pci_world_of_ctx; BEAL_PCI_WORLD_MK; beal_pci_chart_root;
    beal_pci_chart_car]);;

(* The context of the world of G in its root chart is G *)
let BEAL_PCI_WORLD_CTX_OF_CTX = prove
 (`!(u:(I)net) (L:I->beal_pm) G.
        beal_pc_series (u,L) /\ beal_pci_ctx u L G
        ==> beal_pci_world_ctx L (beal_pci_world_of_ctx G)
              (beal_pci_world_root (beal_pci_world_of_ctx G)) = G`,
  ASM_SIMP_TAC[BEAL_PC_SERIES_PAIR; beal_pci_ctx; beal_pci_world_ctx;
    beal_pci_world_of_ctx; BEAL_PCI_WORLD_MK; beal_pci_chart_root;
    beal_pci_chart_ctx; beal_pci_ctx_shift; BEAL_CONE_BODY_SHIFT_ZERO;
    beal_pci_ctx_env; beal_pci_ctx_body; ETA_AX]);;

(* From BEAL_PCI_WORLD_LIFT_TYPED *)
let BEAL_PCI_WORLD_GENERIC_TYPED = prove
 (`!(u:(I)net) (L:I->beal_pm) G si (x:I->idx->B).
        beal_pc_series (u,L) /\ beal_pci_ctx u L G /\
        beal_pci_ctx_typed u G si x
        ==> beal_pci_world_typed u L (beal_pci_world_of_ctx G) si
              (\i w. x i (beal_pci_world_generic G i w))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`u:(I)net`; `L:I->beal_pm`; `beal_pci_world_of_ctx (G:beal_pci_ctx)`;
    `beal_pci_world_root (beal_pci_world_of_ctx (G:beal_pci_ctx))`;
    `si:beal_sector`; `x:I->idx->B`] BEAL_PCI_WORLD_LIFT_TYPED) THEN
  ASM_SIMP_TAC[BEAL_PCI_WORLD_OF_CTX_WORLD; BEAL_PCI_WORLD_CTX_OF_CTX;
    beal_pci_chart_le; RTC_REFL; beal_pci_chart_lift; beal_pci_world_generic]);;

(* From BEAL_PCI_WORLD_LIFT_ASSIGNS *)
let BEAL_PCI_WORLD_GENERIC_ASSIGNS = prove
 (`!(u:(I)net) (L:I->beal_pm) G A x.
        beal_pc_series (u,L) /\ beal_pci_ctx u L G /\
        beal_pci_ctx_assigns u L G A x
        ==> beal_pci_world_assigns u L (beal_pci_world_of_ctx G) A
              (\i w. x i (beal_pci_world_generic G i w))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`u:(I)net`; `L:I->beal_pm`; `beal_pci_world_of_ctx (G:beal_pci_ctx)`;
    `beal_pci_world_root (beal_pci_world_of_ctx (G:beal_pci_ctx))`;
    `A:I->beal_env`; `x:I->idx->idx`] BEAL_PCI_WORLD_LIFT_ASSIGNS) THEN
  ASM_SIMP_TAC[BEAL_PCI_WORLD_OF_CTX_WORLD; BEAL_PCI_WORLD_CTX_OF_CTX;
    beal_pci_chart_le; RTC_REFL; beal_pci_chart_lift; beal_pci_world_generic]);;

(* From BEAL_PCI_WORLD_LIFT_SUPPLIES *)
let BEAL_PCI_WORLD_GENERIC_SUPPLIES = prove
 (`!(u:(I)net) (L:I->beal_pm) G X P x.
        beal_pc_series (u,L) /\ beal_pci_ctx u L G /\ beal_pci_raw u L X P /\
        (!i c. c IN beal_pci_ctx_car G i ==> x i c IN group_carrier (X i))
        ==> (beal_pci_world_supplies u L (beal_pci_world_of_ctx G) X P
               (\i w. x i (beal_pci_world_generic G i w)) <=>
             beal_pci_ctx_supplies u L X G P x)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`u:(I)net`; `L:I->beal_pm`; `beal_pci_world_of_ctx (G:beal_pci_ctx)`;
    `beal_pci_world_root (beal_pci_world_of_ctx (G:beal_pci_ctx))`;
    `X:I->(idx)group`; `P:beal_pci_raw`; `x:I->idx->idx`]
   BEAL_PCI_WORLD_LIFT_SUPPLIES) THEN
  ASM_SIMP_TAC[BEAL_PCI_WORLD_OF_CTX_WORLD; BEAL_PCI_WORLD_CTX_OF_CTX;
    beal_pci_chart_le; RTC_REFL; beal_pci_chart_lift; beal_pci_world_generic;
    beal_pci_world_of_ctx; BEAL_PCI_WORLD_MK; beal_pci_chart_root;
    beal_pci_chart_car]);;

(* An implication between supplies of two raw probes holds in all worlds     *)
(* iff it holds in all contexts. The world side is written with the          *)
(* conjuncts of beal_pci_read_mk (Beal/beal_probe_calculus_read_logic.ml),   *)
(* where it is used; the quantifier over all contexts is over the contexts   *)
(* on subsets of idx.                                                        *)
let BEAL_PCI_WORLD_SUPPLIES_IFF_CTX = prove
 (`!(u:(I)net) (L:I->beal_pm) A Y Z P Q f g.
        beal_pc_series (u,L) /\
        beal_pci_raw u L Y P /\ beal_pci_raw u L Z Q /\
        (!i a. a IN beal_cone_env_carrier (A i)
               ==> f i a IN group_carrier (Y i)) /\
        (!i a. a IN beal_cone_env_carrier (A i)
               ==> g i a IN group_carrier (Z i))
        ==> ((!W x. beal_pci_world u L W /\
                    (!i w. x i w IN beal_cone_env_carrier (A i)) /\
                    beal_pci_world_assigns u L W A x /\
                    beal_pci_world_supplies u L W Y P (\i w. f i (x i w))
                    ==> beal_pci_world_supplies u L W Z Q
                          (\i w. g i (x i w))) <=>
             (!G x. beal_pci_ctx u L G /\
                    (!i c. c IN beal_pci_ctx_car G i
                           ==> x i c IN beal_cone_env_carrier (A i)) /\
                    beal_pci_ctx_assigns u L G A x /\
                    beal_pci_ctx_supplies u L Y G P (\i c. f i (x i c))
                    ==> beal_pci_ctx_supplies u L Z G Q
                          (\i c. g i (x i c))))`,
  REPEAT STRIP_TAC THEN EQ_TAC THENL
   [ASM_SMT_TAC[BEAL_PCI_WORLD_GENERIC; beal_pc_val;
     BEAL_PCI_WORLD_GENERIC_SUPPLIES; BEAL_PCI_WORLD_OF_CTX_WORLD;
     BEAL_PCI_WORLD_GENERIC_ASSIGNS];
    DISCH_TAC THEN
    REPEAT GEN_TAC THEN
    REWRITE_TAC[beal_pci_world_assigns; beal_pci_world_supplies] THEN
    STRIP_TAC THEN CONJ_TAC THENL
     [ASM_SMT_TAC[BEAL_PCI_WORLD_ADM_MAP];
      ALL_TAC] THEN
    MATCH_MP_TAC BEAL_PCI_WORLD_CHARTS_MONO_CHART THEN
    EXISTS_TAC
     `\c. beal_pci_ctx_assigns (u:(I)net) (L:I->beal_pm)
            (beal_pci_world_ctx L (W:beal_pc_world) c) A
            (beal_pci_chart_eval c (x:beal_val)) /\
          beal_pci_ctx_supplies u L Y (beal_pci_world_ctx L W c)
            (P:beal_pci_raw)
            (beal_pci_chart_eval c (\i w. (f:I->idx->idx) i (x i w)))` THEN
    ASM_SMT_TAC[BEAL_PCI_WORLD_CTX; beal_pci_chart_eval;
      BEAL_PCI_WORLD_CHARTS_AND]]);;

type_invention_error := false;;
