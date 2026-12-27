(* ========================================================================= *)
(* Probes: the normalized predicate of a raw probe, the type of probes,      *)
(* representatives, the order; that a world has a probe at a value, and its  *)
(* group laws; the order of two probes decided in the contexts.              *)
(*                                                                           *)
(*   beal_pci_probe_mk u L si X p   the predicate of a raw probe, normalized *)
(*   beal_pci_probe u L si X P      P is a probe on X at the sector si       *)
(*   beal_pci_world_has W P x       W has P at x (it is P W x)               *)
(*   beal_pci_probe_rep u L si X P  a raw probe whose predicate is P         *)
(*   beal_pci_probe_le P Q          the order of probes                      *)
(*                                                                           *)
(* The theorems: BEAL_PCI_PROBE_MK (the predicate of a raw probe is a        *)
(* probe), BEAL_PCI_PROBE_GROUPS, BEAL_PCI_PROBE_NORMAL (the normalization;  *)
(* the public BEAL_PC_PROBE_NORMAL and BEAL_PC_PROBE_GROUPS are these two at *)
(* u = FST L, L = SND L); BEAL_PCI_PROBE_EXT, BEAL_PCI_PROBE_LE_REFL,        *)
(* _LE_TRANS, _LE_ANTISYM (the order is a partial order), BEAL_PCI_PROBE_REP *)
(* (the representative is a raw probe), BEAL_PCI_PROBE_MK_REP,               *)
(* _MK_SURJECTIVE, _LE_IFF; BEAL_PCI_WORLD_HAS_MONO, _HAS_MK, _HAS_IFF,      *)
(* _HAS_TYPED, _HAS_CONGR, _HAS_CONST, _HAS_ZERO, _HAS_ADD, _HAS_NEG,        *)
(* _HAS_SUB, _HAS_SUM; BEAL_PCI_PROBE_MK_LE_MK.                              *)
(* BEAL_PCI_WORLD_HAS_CONGR, _HAS_CONST, _HAS_ADD, _HAS_NEG are proved from  *)
(* BEAL_PCI_WORLD_HAS_IFF, the typing laws BEAL_PCI_WORLD_TYPED_... of       *)
(* Beal/beal_probe_calculus_saturation_typing.ml and                         *)
(* BEAL_PCI_WORLD_SUPPLIES_CONGR, _SUPPLIES_CONST, _SUPPLIES_ADD,            *)
(* _SUPPLIES_NEG of Beal/beal_probe_calculus_saturation_supplies.ml;         *)
(* BEAL_PCI_WORLD_HAS_ZERO, _HAS_SUB, _HAS_SUM from them.                    *)
(* BEAL_PCI_PROBE_MK_LE_MK is proved from BEAL_PCI_WORLD_GENERIC_TYPED,      *)
(* BEAL_PCI_WORLD_GENERIC_SUPPLIES                                           *)
(* (Beal/beal_probe_calculus_saturation_transport.ml) and the charts of the  *)
(* world.                                                                    *)
(*                                                                           *)
(* THE STATEMENTS ABOUT beal_pci_world_has ARE THE INTERNAL FORMS OF THE     *)
(* PUBLIC LAWS of Beal/beal_probe_calculus_reading_laws_a.ml: the same text  *)
(* with the series as u, L and the internal constants, so that               *)
(* BEAL_PC_WORLD_HAS_... follows from BEAL_PCI_WORLD_HAS_... by unfolding    *)
(* the public definitions (beal_pc_probe, beal_pc_world, beal_pc_world_has,  *)
(* beal_pc_probe_le).                                                        *)
(*                                                                           *)
(* Encoding: the general rules (finite types are finite sets of idx; the     *)
(* series is the two arguments u:(I)net, L:I->beal_pm; maps between families *)
(* are x:I->idx->idx, meaningful on the carriers; equivalences are maps with *)
(* BIJ; asymptotic quantities are representatives I->real with beal_asym_eq  *)
(* u, beal_asym_le u) are in the head of                                     *)
(* Beal/beal_probe_calculus_raw_probes.ml.                                   *)
(* - A probe is a predicate on pairs (W,x) of a world and a world value: for *)
(*   some raw probe p, the predicate that x is typed at the sector and W     *)
(*   supplies p on x. A probe IS its predicate P:beal_probe, NORMALIZED: P W *)
(*   x is false unless W is a world of the series (beal_pci_world u L W) and *)
(*   x takes its values in the carriers of X. With this, equality of probes  *)
(*   is HOL equality (BEAL_PCI_PROBE_EXT is predicate logic), the order of   *)
(*   probes is beal_pci_probe_le P Q (reverse inclusion of the predicates),  *)
(*   and no congruence lemma is needed. beal_pci_probe u L si X P is the     *)
(*   typing of P.                                                            *)
(* - The parameters u, L, the sector and the family X are explicit arguments *)
(*   of every operation (the representative beal_pci_probe_rep of a probe is *)
(*   a choice relative to them).                                             *)
(* - A law with a hypothesis beal_pci_world_has W P x needs neither          *)
(*   beal_pci_world u L W nor the typing of x (BEAL_PCI_PROBE_NORMAL gives   *)
(*   them); a law that concludes beal_pci_world_has W P x has them unless    *)
(*   the hypotheses imply them (BEAL_PCI_WORLD_HAS_CONST, _HAS_ZERO,         *)
(*   _HAS_SUM: the world; _HAS_CONGR: the typing of x').                     *)
(* - 0, -x, x + x', x - x' and the sums over a finite set d of world values  *)
(*   are beal_pc_val_zero X, beal_pc_val_neg X x, beal_pc_val_add X x x',    *)
(*   beal_pc_val_sub X x x', beal_pc_val_sum X d x (d:B->bool, FINITE d).    *)
(* - BEAL_PCI_PROBE_MK_LE_MK: the quantifier over all contexts is over the   *)
(*   contexts on subsets of idx.                                             *)
(* - BEAL_PCI_WORLD_HAS_MK is an unconditional equivalence, with the two     *)
(*   normalization conjuncts of beal_pci_probe_mk on its right side;         *)
(*   BEAL_PCI_WORLD_HAS_IFF has them too.                                    *)
(* - BEAL_PCI_PROBE_EXT: the hypothesis is required only at the worlds of    *)
(*   the series and the typed values in the carriers (the form of the public *)
(*   BEAL_PC_READ_EXT).                                                      *)
(* - BEAL_PCI_PROBE_LE_IFF and BEAL_PCI_WORLD_HAS_MONO have no hypothesis on *)
(*   P and Q (the definition of the order).                                  *)
(*                                                                           *)
(* Inputs: Beal/beal_probe_calculus_saturation_supplies.ml.                  *)
(* Arithmetic priority: real.                                                *)
(* ========================================================================= *)

type_invention_error := false;;
needs "Beal/pbeal_prelude.ml";;
needs "Beal/beal_prelude.ml";;
needs "Beal/beal_probe_calculus_saturation_supplies.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* Probes: the definitions.                                                  *)
(* ------------------------------------------------------------------------- *)

(* The predicate of a raw probe, normalized *)
let beal_pci_probe_mk = new_definition
 `beal_pci_probe_mk (u:(I)net) (L:I->beal_pm) (si:beal_sector)
                   (X:I->(idx)group) (p:beal_pci_raw) =
    \(W:beal_pc_world) (x:beal_val).
        beal_pci_world u L W /\
        (!i w. x i w IN group_carrier (X i)) /\
        beal_pci_world_typed u L W si x /\
        beal_pci_world_supplies u L W X p x`;;

(* The probes: the predicates of the raw probes *)
let beal_pci_probe = new_definition
 `beal_pci_probe (u:(I)net) (L:I->beal_pm) (si:beal_sector)
                (X:I->(idx)group) (P:beal_probe) <=>
    ?p. beal_pci_raw u L X p /\ P = beal_pci_probe_mk u L si X p`;;

let beal_pci_world_has = new_definition
 `beal_pci_world_has (W:beal_pc_world) (P:beal_probe) (x:beal_val) <=>
    P W x`;;

let beal_pci_probe_rep = new_definition
 `beal_pci_probe_rep (u:(I)net) (L:I->beal_pm) (si:beal_sector)
                    (X:I->(idx)group) (P:beal_probe) =
    @p. beal_pci_raw u L X p /\ P = beal_pci_probe_mk u L si X p`;;

(* The order of probes: reverse inclusion of the predicates *)
let beal_pci_probe_le = new_definition
 `beal_pci_probe_le (P:beal_probe) (Q:beal_probe) <=>
    !W x. Q W x ==> P W x`;;

(* ------------------------------------------------------------------------- *)
(* The type of probes: the predicate of a raw probe is a probe, the groups   *)
(* of a probe, and the normalization.                                        *)
(* ------------------------------------------------------------------------- *)

(* The predicate of a raw probe is a probe *)
let BEAL_PCI_PROBE_MK = prove
 (`!(u:(I)net) (L:I->beal_pm) si X p.
        beal_pci_raw u L X p
        ==> beal_pci_probe u L si X (beal_pci_probe_mk u L si X p)`,
  REWRITE_TAC[beal_pci_probe] THEN MESON_TAC[]);;

(* A probe is a probe on a family of finite abelian groups *)
let BEAL_PCI_PROBE_GROUPS = prove
 (`!(u:(I)net) (L:I->beal_pm) si X P.
        beal_pci_probe u L si X P ==> beal_pc_groups X`,
  ASM_SMT_TAC[beal_pci_probe; beal_pci_raw]);;

(* A probe holds only at worlds of the series and at typed values in the     *)
(* carriers                                                                  *)
let BEAL_PCI_PROBE_NORMAL = prove
 (`!(u:(I)net) (L:I->beal_pm) si X P W x.
        beal_pci_probe u L si X P /\ P W x
        ==> beal_pci_world u L W /\
            beal_pc_val (\i. group_carrier (X i)) x /\
            beal_pci_world_typed u L W si x`,
  ASM_SMT_TAC[beal_pci_probe; beal_pc_val; beal_pci_probe_mk]);;

(* ------------------------------------------------------------------------- *)
(* Extensionality, the order, representatives.                               *)
(* ------------------------------------------------------------------------- *)

(* Extensionality (the hypothesis is needed only at the worlds of the series *)
(* and the typed values in the carriers: elsewhere probes are false)         *)
let BEAL_PCI_PROBE_EXT = prove
 (`!(u:(I)net) (L:I->beal_pm) si X P Q.
        beal_pci_probe u L si X P /\ beal_pci_probe u L si X Q /\
        (!W x. beal_pci_world u L W /\
               beal_pc_val (\i. group_carrier (X i)) x /\
               beal_pci_world_typed u L W si x
               ==> (beal_pci_world_has W P x <=> beal_pci_world_has W Q x))
        ==> P = Q`,
  ASM_SMT_TAC[beal_pci_world_has; FUN_EQ_THM; BEAL_PCI_PROBE_NORMAL]);;

(* The order of probes is a partial order: the laws (predicate logic) *)
let BEAL_PCI_PROBE_LE_REFL = prove
 (`!P:beal_probe. beal_pci_probe_le P P`,
  REWRITE_TAC[beal_pci_probe_le]);;

let BEAL_PCI_PROBE_LE_TRANS = prove
 (`!P Q R:beal_probe.
        beal_pci_probe_le P Q /\ beal_pci_probe_le Q R
        ==> beal_pci_probe_le P R`,
  REWRITE_TAC[beal_pci_probe_le] THEN MESON_TAC[]);;

let BEAL_PCI_PROBE_LE_ANTISYM = prove
 (`!P Q:beal_probe.
        beal_pci_probe_le P Q /\ beal_pci_probe_le Q P ==> P = Q`,
  REWRITE_TAC[beal_pci_probe_le; FUN_EQ_THM] THEN MESON_TAC[]);;

(* The representative of a probe is a raw probe *)
let BEAL_PCI_PROBE_REP = prove
 (`!(u:(I)net) (L:I->beal_pm) si X P.
        beal_pci_probe u L si X P
        ==> beal_pci_raw u L X (beal_pci_probe_rep u L si X P)`,
  ASM_SMT_TAC[beal_pci_probe; beal_pci_probe_rep]);;

let BEAL_PCI_PROBE_MK_REP = prove
 (`!(u:(I)net) (L:I->beal_pm) si X P.
        beal_pci_probe u L si X P
        ==> beal_pci_probe_mk u L si X (beal_pci_probe_rep u L si X P) = P`,
  ASM_SMT_TAC[beal_pci_probe; beal_pci_probe_rep]);;

(* Every probe is the predicate of a raw probe (the definition of the type) *)
let BEAL_PCI_PROBE_MK_SURJECTIVE = prove
 (`!(u:(I)net) (L:I->beal_pm) si X P.
        beal_pci_probe u L si X P
        ==> ?p. beal_pci_raw u L X p /\ beal_pci_probe_mk u L si X p = P`,
  REWRITE_TAC[beal_pci_probe] THEN MESON_TAC[]);;

let BEAL_PCI_PROBE_LE_IFF = prove
 (`!P Q:beal_probe.
        beal_pci_probe_le P Q <=>
        !W x. beal_pci_world_has W Q x ==> beal_pci_world_has W P x`,
  REWRITE_TAC[beal_pci_probe_le; beal_pci_world_has]);;

let BEAL_PCI_WORLD_HAS_MONO = prove
 (`!(W:beal_pc_world) P Q x.
        beal_pci_world_has W Q x /\ beal_pci_probe_le P Q
        ==> beal_pci_world_has W P x`,
  REWRITE_TAC[beal_pci_probe_le; beal_pci_world_has] THEN MESON_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* beal_pci_world_has and its group laws.                                    *)
(* ------------------------------------------------------------------------- *)

(* beal_pci_world_has at the predicate of a raw probe (with the two          *)
(* normalization conjuncts of beal_pci_probe_mk, unconditionally)            *)
let BEAL_PCI_WORLD_HAS_MK = prove
 (`!(u:(I)net) (L:I->beal_pm) si X p W x.
        beal_pci_world_has W (beal_pci_probe_mk u L si X p) x <=>
        beal_pci_world u L W /\
        beal_pc_val (\i. group_carrier (X i)) x /\
        beal_pci_world_typed u L W si x /\
        beal_pci_world_supplies u L W X p x`,
  REWRITE_TAC[beal_pci_world_has; beal_pci_probe_mk; beal_pc_val]);;

let BEAL_PCI_WORLD_HAS_IFF = prove
 (`!(u:(I)net) (L:I->beal_pm) si X P W x.
        beal_pci_probe u L si X P
        ==> (beal_pci_world_has W P x <=>
             beal_pci_world u L W /\
             beal_pc_val (\i. group_carrier (X i)) x /\
             beal_pci_world_typed u L W si x /\
             beal_pci_world_supplies u L W X
               (beal_pci_probe_rep u L si X P) x)`,
  ASM_SMT_TAC[BEAL_PCI_PROBE_MK_REP; BEAL_PCI_WORLD_HAS_MK]);;

let BEAL_PCI_WORLD_HAS_TYPED = prove
 (`!(u:(I)net) (L:I->beal_pm) W si X P x.
        beal_pci_probe u L si X P /\ beal_pci_world_has W P x
        ==> beal_pci_world_typed u L W si x`,
  REWRITE_TAC[beal_pci_world_has] THEN MESON_TAC[BEAL_PCI_PROBE_NORMAL]);;

(* From BEAL_PCI_WORLD_HAS_IFF, BEAL_PCI_WORLD_TYPED_CONGR and               *)
(* BEAL_PCI_WORLD_SUPPLIES_CONGR                                             *)
let BEAL_PCI_WORLD_HAS_CONGR = prove
 (`!(u:(I)net) (L:I->beal_pm) W si X P x x'.
        beal_pc_series (u,L) /\ beal_pci_probe u L si X P /\
        beal_pci_world_has W P x /\
        beal_pc_val (\i. group_carrier (X i)) x' /\
        eventually (\i. x i = x' i) u
        ==> beal_pci_world_has W P x'`,
  ASM_SMT_TAC[BEAL_PCI_WORLD_HAS_IFF; BEAL_PCI_WORLD_TYPED_CONGR;
    BEAL_PCI_WORLD_SUPPLIES_CONGR]);;

(* From BEAL_PCI_WORLD_HAS_IFF, BEAL_PCI_WORLD_TYPED_CONST and               *)
(* BEAL_PCI_WORLD_SUPPLIES_CONST                                             *)
let BEAL_PCI_WORLD_HAS_CONST = prove
 (`!(u:(I)net) (L:I->beal_pm) W si X P (f:I->idx).
        beal_pc_series (u,L) /\ beal_pci_world u L W /\
        beal_pci_probe u L si X P /\ (!i. f i IN group_carrier (X i))
        ==> beal_pci_world_has W P (\i w. f i)`,
  ASM_SMT_TAC[BEAL_PCI_WORLD_HAS_IFF; beal_pc_val; BEAL_PCI_WORLD_TYPED_CONST;
    BEAL_PCI_WORLD_SUPPLIES_CONST; BEAL_PCI_PROBE_REP]);;

let BEAL_PCI_WORLD_HAS_ZERO = prove
 (`!(u:(I)net) (L:I->beal_pm) W si X P.
        beal_pc_series (u,L) /\ beal_pci_world u L W /\ beal_pci_probe u L si X P
        ==> beal_pci_world_has W P (beal_pc_val_zero X)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[beal_pc_val_zero] THEN
  MP_TAC(ISPECL
   [`u:(I)net`; `L:I->beal_pm`; `W:beal_pc_world`; `si:beal_sector`;
    `X:I->(idx)group`; `P:beal_probe`;
    `\i:I. group_id ((X:I->(idx)group) i)`]
   BEAL_PCI_WORLD_HAS_CONST) THEN
  ASM_REWRITE_TAC[GROUP_ID]);;

(* From BEAL_PCI_WORLD_HAS_IFF, BEAL_PCI_WORLD_TYPED_ADD and                 *)
(* BEAL_PCI_WORLD_SUPPLIES_ADD                                               *)
let BEAL_PCI_WORLD_HAS_ADD = prove
 (`!(u:(I)net) (L:I->beal_pm) W si X P x x'.
        beal_pc_series (u,L) /\ beal_pci_probe u L si X P /\
        beal_pci_world_has W P x /\ beal_pci_world_has W P x'
        ==> beal_pci_world_has W P (beal_pc_val_add X x x')`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC)) THEN
  FIRST_ASSUM(fun th -> REWRITE_TAC[MATCH_MP BEAL_PCI_WORLD_HAS_IFF th]) THEN
  ASM_SMT_TAC[BEAL_PCI_PROBE_REP; beal_pc_val; beal_pc_val_add; GROUP_MUL;
    BEAL_PCI_WORLD_TYPED_ADD; BEAL_PCI_WORLD_SUPPLIES_ADD]);;

(* From BEAL_PCI_WORLD_HAS_IFF, BEAL_PCI_WORLD_TYPED_NEG and                 *)
(* BEAL_PCI_WORLD_SUPPLIES_NEG                                               *)
let BEAL_PCI_WORLD_HAS_NEG = prove
 (`!(u:(I)net) (L:I->beal_pm) W si X P x.
        beal_pc_series (u,L) /\ beal_pci_probe u L si X P /\
        beal_pci_world_has W P x
        ==> beal_pci_world_has W P (beal_pc_val_neg X x)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC)) THEN
  FIRST_ASSUM(fun th -> REWRITE_TAC[MATCH_MP BEAL_PCI_WORLD_HAS_IFF th]) THEN
  ASM_SMT_TAC[BEAL_PCI_PROBE_REP; beal_pc_val; beal_pc_val_neg; GROUP_INV;
    BEAL_PCI_WORLD_TYPED_NEG; BEAL_PCI_WORLD_SUPPLIES_NEG]);;

let BEAL_PCI_WORLD_HAS_SUB = prove
 (`!(u:(I)net) (L:I->beal_pm) W si X P x x'.
        beal_pc_series (u,L) /\ beal_pci_probe u L si X P /\
        beal_pci_world_has W P x /\ beal_pci_world_has W P x'
        ==> beal_pci_world_has W P (beal_pc_val_sub X x x')`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `beal_pc_val_sub X (x:beal_val) x' =
    beal_pc_val_add X x (beal_pc_val_neg X x')`
  SUBST1_TAC THENL
   [REWRITE_TAC[beal_pc_val_sub; beal_pc_val_add; beal_pc_val_neg];
    ASM_MESON_TAC[BEAL_PCI_WORLD_HAS_ADD; BEAL_PCI_WORLD_HAS_NEG]]);;

(* d = {} gives BEAL_PCI_WORLD_HAS_ZERO: the world is a hypothesis *)
let BEAL_PCI_WORLD_HAS_SUM = prove
 (`!(u:(I)net) (L:I->beal_pm) W si X P (d:B->bool) x.
        beal_pc_series (u,L) /\ beal_pci_world u L W /\ beal_pci_probe u L si X P /\
        FINITE d /\ (!j. j IN d ==> beal_pci_world_has W P (x j))
        ==> beal_pci_world_has W P (beal_pc_val_sum X d x)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC))) THEN
  REWRITE_TAC[IMP_CONJ] THEN SPEC_TAC(`d:B->bool`,`d:B->bool`) THEN
  MATCH_MP_TAC FINITE_INDUCT_STRONG THEN CONJ_TAC THENL
   [DISCH_TAC THEN
    SUBGOAL_THEN
     `beal_pc_val_sum X ({}:B->bool) (x:B->beal_val) = beal_pc_val_zero X`
    SUBST1_TAC THENL
     [REWRITE_TAC[beal_pc_val_sum; beal_pc_val_zero;
                  GROUP_SUM_CLAUSES_EXISTS];
      ASM_MESON_TAC[BEAL_PCI_WORLD_HAS_ZERO]];
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`j:B`; `d:B->bool`] THEN
  REWRITE_TAC[FORALL_IN_INSERT] THEN STRIP_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `beal_pc_val_sum X (j INSERT d) (x:B->beal_val) =
    beal_pc_val_add X (x j) (beal_pc_val_sum X d x)`
  SUBST1_TAC THENL
   [REWRITE_TAC[beal_pc_val_sum; beal_pc_val_add; FUN_EQ_THM] THEN
    MAP_EVERY X_GEN_TAC [`i:I`; `w:beal_pc_samples`] THEN
    RULE_ASSUM_TAC(REWRITE_RULE[beal_pci_world_has]) THEN
    MP_TAC(SPEC_ALL BEAL_PCI_PROBE_GROUPS) THEN
    ASM_REWRITE_TAC[beal_pc_groups] THEN
    DISCH_THEN(STRIP_ASSUME_TAC o SPEC `i:I`) THEN
    MP_TAC(ISPECL
     [`u:(I)net`; `L:I->beal_pm`; `si:beal_sector`; `X:I->(idx)group`; `P:beal_probe`;
      `W:beal_pc_world`; `(x:B->beal_val) j`] BEAL_PCI_PROBE_NORMAL) THEN
    ASM_REWRITE_TAC[beal_pc_val] THEN
    DISCH_THEN(MP_TAC o SPECL [`i:I`; `w:beal_pc_samples`] o CONJUNCT1) THEN
    DISCH_TAC THEN
    W(MP_TAC o PART_MATCH (lhand o rand) ABELIAN_GROUP_SUM_CLAUSES o
      lhand o snd) THEN
    ASM_SMT_TAC[FINITE_SUBSET];
    ASM_SIMP_TAC[BEAL_PCI_WORLD_HAS_ADD]]);;

(* The order of the probes of two raw probes is decided in the contexts (the *)
(* quantifier over all contexts is over the contexts on subsets of idx).     *)
(* From left to right at the generic value of the world of a context         *)
(* (BEAL_PCI_WORLD_GENERIC_TYPED, BEAL_PCI_WORLD_GENERIC_SUPPLIES), from     *)
(* right to left at the charts of the world.                                 *)
let BEAL_PCI_PROBE_MK_LE_MK = prove
 (`!(u:(I)net) (L:I->beal_pm) si X P Q.
        beal_pc_series (u,L) /\ beal_pci_raw u L X P /\ beal_pci_raw u L X Q
        ==> (beal_pci_probe_le (beal_pci_probe_mk u L si X P)
                               (beal_pci_probe_mk u L si X Q) <=>
             !G x. beal_pci_ctx u L G /\
                   (!i c. c IN beal_pci_ctx_car G i
                          ==> x i c IN group_carrier (X i)) /\
                   beal_pci_ctx_typed u G si x /\
                   beal_pci_ctx_supplies u L X G Q x
                   ==> beal_pci_ctx_supplies u L X G P x)`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[beal_pci_probe_le; beal_pci_probe_mk] THEN EQ_TAC THENL
   [ASM_SMT_TAC[BEAL_PCI_WORLD_OF_CTX_WORLD; BEAL_PCI_WORLD_GENERIC_TYPED;
     BEAL_PCI_WORLD_GENERIC_SUPPLIES; BEAL_PCI_WORLD_GENERIC; beal_pc_val];
    DISCH_TAC THEN
    REPEAT GEN_TAC THEN
    STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC
     `beal_pci_world_supplies (u:(I)net) L W X Q (x:beal_val)` THEN
    UNDISCH_TAC
     `beal_pci_world_typed (u:(I)net) (L:I->beal_pm) W si (x:beal_val)` THEN
    REWRITE_TAC[beal_pci_world_typed; beal_pci_world_supplies] THEN
    STRIP_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC BEAL_PCI_WORLD_CHARTS_MONO_CHART THEN
    EXISTS_TAC
     `\c. beal_pci_ctx_typed (u:(I)net) (beal_pci_world_ctx L W c) si
            (beal_pci_chart_eval c (x:beal_val)) /\
          beal_pci_ctx_supplies u (L:I->beal_pm) X (beal_pci_world_ctx L W c)
            Q (beal_pci_chart_eval c x)` THEN
    ASM_SMT_TAC[BEAL_PCI_WORLD_CTX; beal_pci_chart_eval;
      BEAL_PCI_WORLD_CHARTS_AND]]);;

type_invention_error := false;;
