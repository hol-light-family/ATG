(* ========================================================================= *)
(* The valuation identity of the length (len of ask plus len of tr); cap,    *)
(* defect and closeness of probes (in the internal model of the probe        *)
(* calculus).                                                                *)
(*                                                                           *)
(*   beal_pci_tr_equiv Y f z              the map of coded products          *)
(*                                        Y x (X x (PY x QY)) ->             *)
(*                                        (X x PY) x (Y x QY)                *)
(*   beal_pci_probe_cap u L si X P a      the cap: the len of P minus the    *)
(*                                        len of the tap at a                *)
(*   beal_pci_probe_defect u L si X P Q   the defect: the len of the sup of  *)
(*                                        P and Q minus the len of Q         *)
(*   beal_pci_probe_close u L si X P Q d  both defects of P and Q are at     *)
(*                                        most d                             *)
(*                                                                           *)
(* The theorems: BEAL_PCI_RAW_SEED_ASK, _RAW_SEED_TR, _RAW_PORT_ASK,         *)
(* _RAW_PORT_TR, _RAW_LEN_ASK, _RAW_LEN_ASK_ADD_TR;                          *)
(* BEAL_PCI_PROBE_LEN_ASK_ADD_TR and                                         *)
(* _LEN_SUP_ADD_LEN_INF (each from the one before it),                       *)
(* BEAL_PCI_PROBE_DEFECT_MK (from BEAL_PCI_RAW_LEN_ASK),                     *)
(* BEAL_PCI_CTX_INC_LE_DEFECT (from BEAL_PCI_CTX_INC_LE_PORT).               *)
(* Further: BEAL_PCI_BIJ_TR_EQUIV (beal_pci_tr_equiv is a bijection of the   *)
(* coded products). A lemma with a lower-case name serves it:                *)
(* beal_pci_probe_valuation_group_lemma.                                     *)
(*                                                                           *)
(* Encoding: the general rules (finite sets are sets of idx; the series is   *)
(* the two arguments u:(I)net, L:I->beal_pm; maps between families are       *)
(* x:I->idx->idx, meaningful on the carriers; equivalences are maps with     *)
(* BIJ; asymptotic quantities are representatives I->real with               *)
(* beal_asym_eq u, beal_asym_le u) are in the head comment of                *)
(* Beal/beal_probe_calculus_raw_probes.ml. beal_pci_tr_equiv is a map on     *)
(* codes. beal_pci_probe_cap and beal_pci_probe_defect are representatives   *)
(* I->real; beal_pci_probe_close is stated with beal_asym_le u.              *)
(* - Typing in the statements: beal_pc_series (u,L); beal_pci_raw u L X p    *)
(*   for every raw probe (raw probes are p, q; probes P, Q with              *)
(*   beal_pci_probe u L si X P); !i. group_homomorphism (X i,Y i) (f i);     *)
(*   beal_pci_ctx u L G and the typing of x on its carriers.                 *)
(* - The sup and inf of probes are the INTERNAL ones of                      *)
(*   Beal/beal_probe_calculus_probe_lattice.ml, and beal_pci_probe_defect is *)
(*   defined with the internal sup: beal_pc_probe_defect (with the sup of    *)
(*   predicates) is the same sequence for probes by                          *)
(*   BEAL_PCI_PROBE_SUP_PRED.                                                *)
(* - The products: pairs and their components are written with ixpair,       *)
(*   ixfst, ixsnd, and the sum in Y i with group_mul (Y i).                  *)
(* - BEAL_PCI_RAW_SEED_ASK, _RAW_SEED_TR are EQUATIONS of contexts (pairs of *)
(*   an environment family and a body family): the environments are the      *)
(*   same terms and the bodies are equal as saturated sets at every index,   *)
(*   which needs the typing at every index (raw probes, additive maps) and   *)
(*   beal_cone_price_model at every index (from beal_pc_series).             *)
(* - BEAL_PCI_RAW_PORT_ASK, _RAW_PORT_TR: the isomorphisms are the predicate *)
(*   beal_pci_ctx_iso on the data; the maps are the reassociation of a       *)
(*   product, \i z. ixpair (ixfst (ixfst z)) (ixpair (ixsnd (ixfst z))       *)
(*   (ixsnd z)), and \i. beal_pci_tr_equiv (Y i) (f i).                      *)
(* - BEAL_PCI_RAW_LEN_ASK, _RAW_LEN_ASK_ADD_TR,                              *)
(*   BEAL_PCI_PROBE_LEN_SUP_ADD_LEN_INF, _DEFECT_MK: equations of asymptotic *)
(*   values are beal_asym_eq u, sums and differences at the indices.         *)
(*                                                                           *)
(* Inputs: Beal/beal_probe_calculus_probe_lattice.ml,                        *)
(* Beal/beal_probe_calculus_probe_port.ml.                                   *)
(* Proofs. BEAL_PCI_RAW_SEED_ASK, _RAW_SEED_TR and the conditions on the     *)
(* bodies in _RAW_PORT_ASK and _RAW_PORT_TR are ONE call of BEAL_PC_BODY_TAC *)
(* each after the unfolding clauses (the two equations of contexts hold as   *)
(* stated: BEAL_PCI_CTX_EQ, then equality of the bodies at every index).     *)
(* The proofs use BEAL_PCI_LINEAR_RAW_PROD_FACTS, BEAL_PCI_RAW_ASK,          *)
(* BEAL_PCI_RAW_TR (Beal/beal_probe_calculus_probe_linear.ml),               *)
(* BEAL_PCI_BIJ_PROD_ASSOC and BEAL_PCI_ENV_IS_ISO_PROD_ASSOC                *)
(* (Beal/beal_probe_calculus_attachment.ml), BEAL_PCI_CTX_ISO_PRICE,         *)
(* BEAL_PCI_CTX_PRICE_PROD (Beal/beal_probe_calculus_context.ml),            *)
(* BEAL_PCI_RAW_SEED_PRICE_PROD (Beal/beal_probe_calculus_raw_products.ml),  *)
(* BEAL_PCI_RAW_PORT (Beal/beal_probe_calculus_probe_port.ml).               *)
(* Lemma: BEAL_PCI_VALUATION_IS_ISO_TR_EQUIV (the condition on the           *)
(* environments in BEAL_PCI_RAW_PORT_TR at one index). The linear arithmetic *)
(* of BEAL_PCI_RAW_LEN_ASK and _RAW_LEN_ASK_ADD_TR is by                     *)
(* BEAL_ASYM_ASM_ARITH_TAC.                                                  *)
(* Arithmetic priority: real.                                                *)
(* ========================================================================= *)
(* Pruned for this repository: 17 of the 23 theorems of this file are kept.  *)

type_invention_error := false;;
needs "Beal/pbeal_prelude.ml";;
needs "Beal/beal_prelude.ml";;
needs "Beal/beal_probe_calculus_probe_lattice.ml";;
needs "Beal/beal_probe_calculus_probe_port.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* Y x X x (PY x QY) = (X x PY) x (Y x QY),                                  *)
(* (y,(x,(p,q))) |-> ((x,p),(y + f x,q))                                     *)
let beal_pci_tr_equiv = new_definition
 `beal_pci_tr_equiv (Y:(idx)group) (f:idx->idx) (z:idx) =
    ixpair
      (ixpair (ixfst (ixsnd z)) (ixfst (ixsnd (ixsnd z))))
      (ixpair (group_mul Y (ixfst z) (f (ixfst (ixsnd z))))
              (ixsnd (ixsnd (ixsnd z))))`;;

(* ------------------------------------------------------------------------- *)
(* Cap, defect, closeness.                                                   *)
(* ------------------------------------------------------------------------- *)

let beal_pci_probe_cap = new_definition
 `beal_pci_probe_cap (u:(I)net) (L:I->beal_pm) (si:beal_sector)
                    (X:I->(idx)group) (P:beal_probe) (a:real^2) =
    \i. beal_pci_probe_len u L si X P i -
        beal_pci_probe_len u L si X (beal_pci_probe_tap u L si X a) i`;;

let beal_pci_probe_defect = new_definition
 `beal_pci_probe_defect (u:(I)net) (L:I->beal_pm) (si:beal_sector)
                       (X:I->(idx)group) (P:beal_probe) (Q:beal_probe) =
    \i. beal_pci_probe_len u L si X (beal_pci_probe_sup u L si X P Q) i -
        beal_pci_probe_len u L si X Q i`;;

let beal_pci_probe_close = new_definition
 `beal_pci_probe_close (u:(I)net) (L:I->beal_pm) (si:beal_sector)
                      (X:I->(idx)group) (P:beal_probe) (Q:beal_probe)
                      (d:I->real) <=>
    beal_asym_le u (beal_pci_probe_defect u L si X P Q) d /\
    beal_asym_le u (beal_pci_probe_defect u L si X Q P) d`;;

(* ------------------------------------------------------------------------- *)
(* beal_pci_tr_equiv is a bijection of the coded products.                   *)
(* ------------------------------------------------------------------------- *)

let beal_pci_probe_valuation_group_lemma = prove
 (`!(G:A group) a h.
        a IN group_carrier G /\ h IN group_carrier G
        ==> group_mul G h (group_inv G a) IN group_carrier G /\
            group_mul G (group_mul G h (group_inv G a)) a = h`,
  SIMP_TAC[GROUP_MUL; GROUP_INV; GSYM GROUP_MUL_ASSOC; GROUP_MUL_LINV;
           GROUP_MUL_RID]);;

(* beal_pci_tr_equiv: Y x (X x (PY x QY)) = (X x PY) x (Y x QY) *)
let BEAL_PCI_BIJ_TR_EQUIV = prove
 (`!(Y:(idx)group) f X P Q.
        (!x. x IN X ==> f x IN group_carrier Y)
        ==> BIJ (beal_pci_tr_equiv Y f)
                (ixprod (group_carrier Y) (ixprod X (ixprod P Q)))
                (ixprod (ixprod X P) (ixprod (group_carrier Y) Q))`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  REWRITE_TAC[BIJ; INJ; SURJ; beal_pci_tr_equiv] THEN
  REPEAT(CHANGED_TAC(
    REWRITE_TAC[IMP_CONJ; RIGHT_FORALL_IMP_THM; RIGHT_EXISTS_AND_THM] THEN
    REWRITE_TAC[TR_BASIC_FORALL_IN_IXPROD; TR_BASIC_EXISTS_IN_IXPROD;
                TR_BASIC_IXPAIR; TR_BASIC_IXPAIR_IN_IXPROD])) THEN
  REPEAT CONJ_TAC THEN REPEAT(FIRST [GEN_TAC; DISCH_TAC]) THEN
  ASM_SIMP_TAC[GROUP_MUL] THEN
  ASM_MESON_TAC[GROUP_MUL_RCANCEL; beal_pci_probe_valuation_group_lemma]);;

(* ------------------------------------------------------------------------- *)
(* The theorems.                                                             *)
(* ------------------------------------------------------------------------- *)

(* An equation of contexts: the same environments, and the bodies are equal  *)
(* as saturated sets at every index                                          *)
let BEAL_PCI_RAW_SEED_ASK = prove
 (`!(u:(I)net) (L:I->beal_pm) X Y p q f.
        beal_pc_series (u,L) /\
        beal_pci_raw u L X p /\ beal_pci_raw u L Y q /\
        (!i. group_homomorphism (X i,Y i) (f i))
        ==> beal_pci_raw_seed L X (beal_pci_raw_ask L X Y p q f) =
            beal_pci_raw_seed L (\i. beal_ix_prod_group (X i) (Y i))
                              (beal_pci_raw_prod L X Y p q)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPEC_ALL BEAL_PCI_LINEAR_RAW_PROD_FACTS) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP BEAL_PCI_HOM_FACTS) THEN
  BEAL_PCI_FACTS_TAC THEN
  REWRITE_TAC[BEAL_PCI_CTX_EQ; BEAL_PCI_RAW_SEED_CLAUSES;
              BEAL_PCI_RAW_ASK_CLAUSES; BEAL_IX_PROD_GROUP;
              CONJUNCT1 (CONJUNCT2 (SPEC_ALL BEAL_PCI_RAW_PROD_CLAUSES));
              last (CONJUNCTS (SPEC_ALL BEAL_PCI_RAW_PROD_CLAUSES))] THEN
  ABS_TAC THEN BEAL_PC_BODY_TAC[]);;

let BEAL_PCI_RAW_SEED_TR = prove
 (`!(u:(I)net) (L:I->beal_pm) X Y p si q f.
        beal_pc_series (u,L) /\
        beal_pci_raw u L X p /\ beal_pci_raw u L Y q /\
        (!i. group_homomorphism (X i,Y i) (f i))
        ==> beal_pci_raw_seed L Y (beal_pci_raw_tr L X Y p si q f) =
            beal_pci_raw_port X (beal_pci_raw_ask L X Y p q f) si`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPEC_ALL BEAL_PCI_LINEAR_RAW_PROD_FACTS) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o MATCH_MP BEAL_PCI_HOM_FACTS) THEN
  BEAL_PCI_FACTS_TAC THEN
  REWRITE_TAC[BEAL_PCI_CTX_EQ; BEAL_PCI_RAW_SEED_CLAUSES;
              BEAL_PCI_RAW_PORT_CLAUSES; BEAL_PCI_RAW_TR_CLAUSES;
              BEAL_PCI_RAW_ASK_CLAUSES] THEN
  ABS_TAC THEN BEAL_PC_BODY_TAC[GROUP_MUL_LID]);;

(* The map is the reassociation from (X x PY) x QY to X x (PY x QY) *)
let BEAL_PCI_RAW_PORT_ASK = prove
 (`!(u:(I)net) (L:I->beal_pm) X Y p q f si.
        beal_pc_series (u,L) /\
        beal_pci_raw u L X p /\ beal_pci_raw u L Y q /\
        (!i. group_homomorphism (X i,Y i) (f i))
        ==> beal_pci_ctx_iso u L
              (beal_pci_raw_port X (beal_pci_raw_ask L X Y p q f) si)
              (beal_pci_ctx_att L Y (beal_pci_raw_port X p si) q
                 (\i z. f i (ixfst z)))
              (\i z. ixpair (ixfst (ixfst z))
                            (ixpair (ixsnd (ixfst z)) (ixsnd z)))`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o MATCH_MP BEAL_PCI_HOM_FACTS) THEN
  MP_TAC(ISPECL [`u:(I)net`; `L:I->beal_pm`; `X:I->(idx)group`;
                 `beal_pci_raw_ask (L:I->beal_pm) X Y p q f`; `si:beal_sector`]
    BEAL_PCI_RAW_PORT) THEN
  MP_TAC(SPEC_ALL BEAL_PCI_RAW_PORT) THEN
  ASM_SIMP_TAC[BEAL_PCI_RAW_ASK_CLAUSES; BEAL_PCI_RAW_ASK] THEN STRIP_TAC THEN
  STRIP_TAC THEN
  MP_TAC(ISPECL
   [`u:(I)net`; `L:I->beal_pm`; `Y:I->(idx)group`;
    `beal_pci_raw_port (X:I->(idx)group) (p:beal_pci_raw) si`;
    `q:beal_pci_raw`; `\(i:I) (z:idx). (f:I->idx->idx) i (ixfst z)`]
   BEAL_PCI_CTX_ATT) THEN
  ASM_SIMP_TAC[] THEN
  ANTS_TAC THENL [BEAL_PC_TYPING_TAC[]; STRIP_TAC] THEN
  BEAL_PCI_FACTS_TAC THEN
  ASM_SIMP_TAC[beal_pci_ctx_iso; BEAL_PCI_CTX_ATT_CLAUSES;
    BEAL_PCI_RAW_PORT_CLAUSES; BEAL_PCI_RAW_ASK_CLAUSES;
    BEAL_PCI_RAW_PROD_CLAUSES; BEAL_PCI_BIJ_PROD_ASSOC] THEN CONJ_TAC THEN
  MATCH_MP_TAC ALWAYS_EVENTUALLY THEN X_GEN_TAC `i:I` THEN
  REWRITE_TAC[BEAL_PCI_ENV_IS_ISO_PROD_ASSOC] THEN
  BEAL_PC_BODY_TAC[]);;

(* The condition on the environments in BEAL_PCI_RAW_PORT_TR at one index:   *)
(* beal_pci_tr_equiv is an isomorphism of the two product environments       *)
(* (for beal_cone_sector_le si sj)                                           *)
let BEAL_PCI_VALUATION_IS_ISO_TR_EQUIV = prove
 (`!(G:(idx)group) (H:(idx)group) Pe Qe si sj f.
        group_homomorphism (G,H) f /\ beal_cone_sector_le si sj
        ==> beal_cone_env_is_iso
              (beal_cone_env_prod (beal_cone_env_atom sj (group_carrier H))
                 (beal_cone_env_prod (beal_cone_env_atom si (group_carrier G))
                    (beal_cone_env_prod Pe Qe)))
              (beal_cone_env_prod
                 (beal_cone_env_prod (beal_cone_env_atom si (group_carrier G))
                                     Pe)
                 (beal_cone_env_prod (beal_cone_env_atom sj (group_carrier H))
                                     Qe))
              (beal_pci_tr_equiv H f)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP (REWRITE_RULE
   [IMP_CONJ; RIGHT_FORALL_IMP_THM] GROUP_HOMOMORPHISM_IN_CARRIER)) THEN
  ASM_SIMP_TAC[beal_cone_env_is_iso; BEAL_PC_CARRIER_CLAUSES;
    BEAL_PCI_BIJ_TR_EQUIV] THEN
  X_GEN_TAC `sk:beal_sector` THEN
  REPEAT(CHANGED_TAC(
    REWRITE_TAC[IMP_CONJ; RIGHT_FORALL_IMP_THM] THEN
    REWRITE_TAC[TR_BASIC_FORALL_IN_IXPROD])) THEN
  REWRITE_TAC[beal_pci_tr_equiv; TR_BASIC_IXPAIR; BEAL_CONE_ENV_PROD;
              BEAL_CONE_ENV_ATOM] THEN
  ASM_SMT_TAC[GROUP_MUL; BEAL_CONE_SECTOR_LE_TRANS; GROUP_MUL_RCANCEL]);;

(* The map is beal_pci_tr_equiv, from Y x (X x (PY x QY)) to                 *)
(* (X x PY) x (Y x QY); the sectors satisfy beal_cone_sector_le si sj        *)
let BEAL_PCI_RAW_PORT_TR = prove
 (`!(u:(I)net) (L:I->beal_pm) X Y p q f si sj.
        beal_pc_series (u,L) /\
        beal_pci_raw u L X p /\ beal_pci_raw u L Y q /\
        (!i. group_homomorphism (X i,Y i) (f i)) /\
        beal_cone_sector_le si sj
        ==> beal_pci_ctx_iso u L
              (beal_pci_ctx_prod L (beal_pci_raw_port X p si)
                                   (beal_pci_raw_port Y q sj))
              (beal_pci_raw_port Y (beal_pci_raw_tr L X Y p si q f) sj)
              (\i. beal_pci_tr_equiv (Y i) (f i))`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o MATCH_MP BEAL_PCI_HOM_FACTS) THEN
  MP_TAC(ISPECL [`u:(I)net`; `L:I->beal_pm`; `Y:I->(idx)group`;
                 `beal_pci_raw_tr (L:I->beal_pm) X Y p si q f`;
                 `sj:beal_sector`] BEAL_PCI_RAW_PORT) THEN
  STRIP_TAC THEN
  BEAL_PCI_FACTS_TAC THEN
  ASM_SIMP_TAC[beal_pci_ctx_iso; BEAL_PCI_CTX_PROD_CLAUSES;
    BEAL_PCI_RAW_PORT_CLAUSES; BEAL_PCI_RAW_TR_CLAUSES;
    BEAL_PCI_RAW_PROD_CLAUSES; BEAL_PCI_RAW_PORT; BEAL_PCI_RAW_TR] THEN
  REPEAT CONJ_TAC THENL
   [ASM_SMT_TAC[BEAL_PCI_BIJ_TR_EQUIV];
    ASM_SMT_TAC[ALWAYS_EVENTUALLY; BEAL_PCI_VALUATION_IS_ISO_TR_EQUIV];
    MATCH_MP_TAC ALWAYS_EVENTUALLY THEN X_GEN_TAC `i:I` THEN
    REWRITE_TAC[] THEN BEAL_PC_BODY_TAC[beal_pci_tr_equiv]]);;

let BEAL_PCI_RAW_LEN_ASK = prove
 (`!(u:(I)net) (L:I->beal_pm) X Y p q f si.
        beal_pc_series (u,L) /\
        beal_pci_raw u L X p /\ beal_pci_raw u L Y q /\
        (!i. group_homomorphism (X i,Y i) (f i))
        ==> beal_asym_eq u
              (beal_pci_raw_len L X (beal_pci_raw_ask L X Y p q f) si)
              (\i. beal_pci_raw_len L X p si i +
                   beal_pci_ctx_inc L Y (beal_pci_raw_port X p si) q
                     (\i z. f i (ixfst z)) i)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o MATCH_MP BEAL_PCI_HOM_FACTS) THEN
  MP_TAC(SPEC_ALL BEAL_PCI_RAW_ASK) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`u:(I)net`; `L:I->beal_pm`; `X:I->(idx)group`;
                 `beal_pci_raw_ask (L:I->beal_pm) X Y p q f`; `si:beal_sector`]
    BEAL_PCI_RAW_PORT) THEN
  MP_TAC(SPEC_ALL BEAL_PCI_RAW_PORT) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  MP_TAC(ISPECL
   [`u:(I)net`; `L:I->beal_pm`; `Y:I->(idx)group`;
    `beal_pci_raw_port (X:I->(idx)group) (p:beal_pci_raw) si`;
    `q:beal_pci_raw`; `\(i:I) (z:idx). (f:I->idx->idx) i (ixfst z)`]
   BEAL_PCI_CTX_ATT) THEN
  ASM_REWRITE_TAC[] THEN
  ANTS_TAC THENL
   [BEAL_PC_TYPING_TAC[]; DISCH_THEN(ASSUME_TAC o CONJUNCT1)] THEN
  (* the price along the isomorphism BEAL_PCI_RAW_PORT_ASK *)
  MP_TAC(SPEC_ALL BEAL_PCI_RAW_PORT_ASK) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o MATCH_MP BEAL_PCI_CTX_ISO_PRICE_OF) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL
   [`u:(I)net`; `L:I->beal_pm`; `X:I->(idx)group`; `Y:I->(idx)group`;
    `p:beal_pci_raw`; `q:beal_pci_raw`] BEAL_PCI_RAW_SEED_PRICE_PROD) THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(SPEC_ALL BEAL_PCI_RAW_SEED_ASK) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN DISCH_TAC THEN
  REWRITE_TAC[beal_pci_raw_len; beal_pci_ctx_inc] THEN
  BEAL_ASYM_ASM_ARITH_TAC[]);;

let BEAL_PCI_RAW_LEN_ASK_ADD_TR = prove
 (`!(u:(I)net) (L:I->beal_pm) si sj X Y p q f.
        beal_pc_series (u,L) /\
        beal_pci_raw u L X p /\ beal_pci_raw u L Y q /\
        (!i. group_homomorphism (X i,Y i) (f i)) /\
        beal_cone_sector_le si sj
        ==> beal_asym_eq u
              (\i. beal_pci_raw_len L X (beal_pci_raw_ask L X Y p q f) si i +
                   beal_pci_raw_len L Y (beal_pci_raw_tr L X Y p si q f) sj i)
              (\i. beal_pci_raw_len L X p si i +
                   beal_pci_raw_len L Y q sj i)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPEC_ALL BEAL_PCI_RAW_TR) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`u:(I)net`; `L:I->beal_pm`; `Y:I->(idx)group`;
                 `beal_pci_raw_tr (L:I->beal_pm) X Y p si q f`;
                 `sj:beal_sector`] BEAL_PCI_RAW_PORT) THEN
  MP_TAC(SPEC_ALL BEAL_PCI_RAW_PORT) THEN
  MP_TAC(ISPECL [`u:(I)net`; `L:I->beal_pm`; `Y:I->(idx)group`;
                 `q:beal_pci_raw`; `sj:beal_sector`] BEAL_PCI_RAW_PORT) THEN
  ASM_REWRITE_TAC[] THEN
  REPEAT(DISCH_THEN(ASSUME_TAC o CONJUNCT1)) THEN
  SUBGOAL_THEN
   `beal_pci_ctx (u:(I)net) (L:I->beal_pm)
      (beal_pci_ctx_prod L (beal_pci_raw_port X p si)
                           (beal_pci_raw_port Y q sj))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC BEAL_PCI_CTX_PROD THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  (* the price along BEAL_PCI_RAW_PORT_TR, BEAL_PCI_CTX_PRICE_PROD *)
  MP_TAC(SPEC_ALL BEAL_PCI_RAW_PORT_TR) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o MATCH_MP BEAL_PCI_CTX_ISO_PRICE_OF) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL
   [`u:(I)net`; `L:I->beal_pm`;
    `beal_pci_raw_port (X:I->(idx)group) (p:beal_pci_raw) si`;
    `beal_pci_raw_port (Y:I->(idx)group) (q:beal_pci_raw) sj`]
   BEAL_PCI_CTX_PRICE_PROD) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL
   [`u:(I)net`; `L:I->beal_pm`; `X:I->(idx)group`; `Y:I->(idx)group`;
    `p:beal_pci_raw`; `q:beal_pci_raw`] BEAL_PCI_RAW_SEED_PRICE_PROD) THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(SPEC_ALL BEAL_PCI_RAW_SEED_ASK) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN DISCH_TAC THEN
  ASM_SIMP_TAC[beal_pci_raw_len; BEAL_PCI_RAW_SEED_TR] THEN
  BEAL_ASYM_ASM_ARITH_TAC[]);;

let BEAL_PCI_PROBE_LEN_ASK_ADD_TR = prove
 (`!(u:(I)net) (L:I->beal_pm) si sj X Y P Q f.
        beal_pc_series (u,L) /\
        beal_pci_probe u L si X P /\ beal_pci_probe u L sj Y Q /\
        (!i. group_homomorphism (X i,Y i) (f i)) /\
        beal_cone_sector_le si sj
        ==> beal_asym_eq u
              (\i. beal_pci_probe_len u L si X
                     (beal_pci_probe_ask u L si sj X Y P Q f) i +
                   beal_pci_probe_len u L sj Y
                     (beal_pci_probe_tr u L si sj X Y P Q f) i)
              (\i. beal_pci_probe_len u L si X P i +
                   beal_pci_probe_len u L sj Y Q i)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`u:(I)net`; `L:I->beal_pm`; `si:beal_sector`;
                 `X:I->(idx)group`; `P:beal_probe`]
        beal_pci_probe_elementary_rep) THEN
  MP_TAC(ISPECL [`u:(I)net`; `L:I->beal_pm`; `sj:beal_sector`;
                 `Y:I->(idx)group`; `Q:beal_probe`]
        beal_pci_probe_elementary_rep) THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `beal_pci_probe_len (u:(I)net) (L:I->beal_pm) si X P =
    beal_pci_raw_len L X (beal_pci_probe_rep u L si X P) si /\
    beal_pci_probe_len u L sj Y Q =
    beal_pci_raw_len L Y (beal_pci_probe_rep u L sj Y Q) sj`
   (CONJUNCTS_THEN SUBST1_TAC)
  THENL [REWRITE_TAC[beal_pci_probe_len]; ALL_TAC] THEN
  REWRITE_TAC[beal_pci_probe_ask; beal_pci_probe_tr] THEN
  ABBREV_TAC `p = beal_pci_probe_rep (u:(I)net) (L:I->beal_pm) si X P` THEN
  ABBREV_TAC `q = beal_pci_probe_rep (u:(I)net) (L:I->beal_pm) sj Y Q` THEN
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`u:(I)net`; `L:I->beal_pm`; `si:beal_sector`; `X:I->(idx)group`;
    `beal_pci_raw_ask (L:I->beal_pm) X Y p q f`] BEAL_PCI_PROBE_LEN_MK) THEN
  MP_TAC(ISPECL
   [`u:(I)net`; `L:I->beal_pm`; `sj:beal_sector`; `Y:I->(idx)group`;
    `beal_pci_raw_tr (L:I->beal_pm) X Y p si q f`] BEAL_PCI_PROBE_LEN_MK) THEN
  MP_TAC(SPEC_ALL BEAL_PCI_RAW_LEN_ASK_ADD_TR) THEN
  ASM_SIMP_TAC[BEAL_PCI_RAW_ASK; BEAL_PCI_RAW_TR] THEN
  REPEAT DISCH_TAC THEN BEAL_ASYM_ASM_ARITH_TAC[]);;

let BEAL_PCI_PROBE_LEN_SUP_ADD_LEN_INF = prove
 (`!(u:(I)net) (L:I->beal_pm) si X P Q.
        beal_pc_series (u,L) /\
        beal_pci_probe u L si X P /\ beal_pci_probe u L si X Q
        ==> beal_asym_eq u
              (\i. beal_pci_probe_len u L si X
                     (beal_pci_probe_sup u L si X P Q) i +
                   beal_pci_probe_len u L si X
                     (beal_pci_probe_inf u L si X P Q) i)
              (\i. beal_pci_probe_len u L si X P i +
                   beal_pci_probe_len u L si X Q i)`,
  ASM_SIMP_TAC[beal_pci_probe_sup; beal_pci_probe_inf; beal_pci_probe_patch;
    BEAL_PCI_PROBE_LEN_ASK_ADD_TR; GROUP_HOMOMORPHISM_ID;
    BEAL_CONE_SECTOR_LE_REFL]);;

let BEAL_PCI_PROBE_DEFECT_MK = prove
 (`!(u:(I)net) (L:I->beal_pm) si X p q.
        beal_pc_series (u,L) /\
        beal_pci_raw u L X p /\ beal_pci_raw u L X q
        ==> beal_asym_eq u
              (beal_pci_probe_defect u L si X (beal_pci_probe_mk u L si X p)
                                              (beal_pci_probe_mk u L si X q))
              (beal_pci_ctx_inc L X (beal_pci_raw_port X q si) p
                 (\i. ixfst))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[beal_pci_probe_defect] THEN
  SUBGOAL_THEN
   `beal_pci_probe_sup (u:(I)net) (L:I->beal_pm) si X
      (beal_pci_probe_mk u L si X p) (beal_pci_probe_mk u L si X q) =
    beal_pci_probe_mk u L si X (beal_pci_raw_ask L X X q p (\i x. x))`
  SUBST1_TAC THENL
   [ASM_SMT_TAC[BEAL_PCI_PROBE_SUP_SYM; beal_pci_probe_sup;
     BEAL_PCI_PROBE_MK_ASK; GROUP_HOMOMORPHISM_ID; BEAL_CONE_SECTOR_LE_REFL;
       beal_pci_probe];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`u:(I)net`; `L:I->beal_pm`; `si:beal_sector`; `X:I->(idx)group`;
    `beal_pci_raw_ask (L:I->beal_pm) X X q p (\i x. x)`]
   BEAL_PCI_PROBE_LEN_MK) THEN
  MP_TAC(ISPECL
   [`u:(I)net`; `L:I->beal_pm`; `si:beal_sector`; `X:I->(idx)group`;
    `q:beal_pci_raw`] BEAL_PCI_PROBE_LEN_MK) THEN
  MP_TAC(ISPECL
   [`u:(I)net`; `L:I->beal_pm`; `X:I->(idx)group`; `X:I->(idx)group`;
    `q:beal_pci_raw`; `p:beal_pci_raw`; `\i:I. \x:idx. x`; `si:beal_sector`]
   BEAL_PCI_RAW_LEN_ASK) THEN
  ASM_SIMP_TAC[BEAL_PCI_RAW_ASK; GROUP_HOMOMORPHISM_ID; ETA_AX] THEN
  REPEAT DISCH_TAC THEN
  BEAL_ASYM_ASM_ARITH_TAC[]);;

let BEAL_PCI_CTX_INC_LE_DEFECT = prove
 (`!(u:(I)net) (L:I->beal_pm) si X G p q x.
        beal_pc_series (u,L) /\ beal_pci_ctx u L G /\
        beal_pci_raw u L X p /\ beal_pci_raw u L X q /\
        (!i c. c IN beal_pci_ctx_car G i ==> x i c IN group_carrier (X i)) /\
        beal_pci_ctx_typed u G si x /\ beal_pci_ctx_supplies u L X G q x
        ==> beal_asym_le u
              (beal_pci_ctx_inc L X G p x)
              (beal_pci_probe_defect u L si X (beal_pci_probe_mk u L si X p)
                                              (beal_pci_probe_mk u L si X q))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPEC_ALL BEAL_PCI_PROBE_DEFECT_MK) THEN
  MP_TAC(SPEC_ALL BEAL_PCI_CTX_INC_LE_PORT) THEN
  ASM_REWRITE_TAC[] THEN REPEAT DISCH_TAC THEN BEAL_ASYM_ASM_ARITH_TAC[]);;

type_invention_error := false;;
