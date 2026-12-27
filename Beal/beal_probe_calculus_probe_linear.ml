(* ========================================================================= *)
(* Probe calculus: ask and transfer of probes along additive maps; pull and  *)
(* transfer; the map on world values.                                        *)
(*                                                                           *)
(*   beal_pci_raw_ask L X Y P Q f        the raw probe on X that asks for P  *)
(*                                       on x and Q on f x                   *)
(*   beal_pci_raw_tr L X Y P si Q f      the raw probe on Y: on y, for some  *)
(*                                       si-typed x, P on x and Q on y + f x *)
(*   beal_pci_probe_ask u L si sj X Y P Q f                                  *)
(*                                       ask of P on (si, X) and Q on        *)
(*                                       (sj, Y): a probe on (si, X)         *)
(*   beal_pci_probe_tr u L si sj X Y P Q f                                   *)
(*                                       tr of them: a probe on (sj, Y)      *)
(*   beal_pci_probe_pull u L si X Y P a f                                    *)
(*                                       ask of the tap at a on X and P      *)
(*   beal_pci_probe_transfer u L si X Y Q f P                                *)
(*                                       tr of P and Q at si = sj            *)
(*   beal_pci_world_send f x             \i w. f i (x i w)                   *)
(*                                                                           *)
(* The theorems:                                                             *)
(* - the unfolding clauses BEAL_PCI_RAW_ASK_CLAUSES, BEAL_PCI_RAW_TR_CLAUSES *)
(*   (the components of the two raw probes, projections folded);             *)
(* - typing: BEAL_PCI_RAW_ASK, BEAL_PCI_RAW_TR (by BEAL_PCI_VALID_COMAP of   *)
(*   Beal/beal_probe_calculus_constructors.ml), BEAL_PCI_PROBE_ASK,          *)
(*   _PROBE_TR, _PROBE_PULL, _PROBE_TRANSFER (from them);                    *)
(* - the operations depend on the map on the carriers only:                  *)
(*   BEAL_PCI_RAW_ASK_AGREE, _PROBE_ASK_AGREE, _PROBE_PULL_AGREE (from       *)
(*   BEAL_CONE_BODY_COMAP_CONGR; no hypothesis but the agreement);           *)
(* - BEAL_PCI_WORLD_TYPED_SEND: beal_pci_world_send keeps                    *)
(*   beal_pci_world_typed;                                                   *)
(* - the predicates of the operations: BEAL_PCI_WORLD_HAS_MK_ASK,            *)
(*   _WORLD_HAS_MK_TR (for raw probes), _WORLD_HAS_ASK (from                 *)
(*   _WORLD_HAS_MK_ASK), _WORLD_HAS_TR_ADD (from _WORLD_HAS_MK_TR),          *)
(*   _WORLD_HAS_TR, _WORLD_HAS_PULL (from _WORLD_HAS_ASK),                   *)
(*   _WORLD_HAS_TRANSFER (from _WORLD_HAS_TR);                               *)
(* - BEAL_PCI_PROBE_MK_ASK, _PROBE_MK_TR: beal_pci_probe_mk of ask and tr of *)
(*   raw probes is ask and tr of the probes (each from the two laws of ask,  *)
(*   of tr above).                                                           *)
(*                                                                           *)
(* Encoding: the general rules (finite types are finite sets of idx; the     *)
(* series is the two arguments u:(I)net, L:I->beal_pm; maps between families *)
(* are x:I->idx->idx, meaningful on the carriers; equivalences are maps with *)
(* BIJ; asymptotic quantities are representatives I->real with               *)
(* beal_asym_eq u, beal_asym_le u) are in the header of                      *)
(* Beal/beal_probe_calculus_raw_probes.ml. Additive maps from X i to Y i are *)
(* f:I->idx->idx; their typing and additivity (group_homomorphism) are       *)
(* hypotheses of the theorems. The map on world values is                    *)
(* beal_pci_world_send f x = \i w. f i (x i w).                              *)
(* - Typing in the statements: beal_pc_series (u,L); beal_pci_raw u L X p    *)
(*   for every raw probe (raw probes are p, q; probes P, Q with              *)
(*   beal_pci_probe u L si X P); !i. group_homomorphism (X i,Y i) (f i);     *)
(*   beal_pc_groups X where no probe on X is given                           *)
(*   (BEAL_PCI_WORLD_HAS_PULL: for the tap on X).                            *)
(* - The order of sectors is beal_cone_sector_le si sj. World values: x + y  *)
(*   and x - y are beal_pc_val_add Y x y, beal_pc_val_sub Y x y.             *)
(* - BEAL_PCI_WORLD_HAS_MK_TR, _WORLD_HAS_TR_ADD, _WORLD_HAS_TR,             *)
(*   _WORLD_HAS_TRANSFER: the right side types only y + f x (or y - f x),    *)
(*   not y, so the typing beal_pc_val (carriers of Y) y is a conjunct of the *)
(*   right side; for a y that is not typed both sides are false.             *)
(*   BEAL_PCI_WORLD_HAS_MK_ASK, _WORLD_HAS_ASK, _WORLD_HAS_PULL need nothing *)
(*   (the first conjunct of the right side is a probe at W and x).           *)
(* - BEAL_PCI_WORLD_TYPED_SEND is stated for every family of maps and every  *)
(*   type of values, without hypothesis on the maps.                         *)
(*                                                                           *)
(* Inputs: Beal/beal_probe_calculus_probe_elementary.ml.                     *)
(* Lemmas:                                                                   *)
(* BEAL_PCI_LINEAR_HOM_ASK, _LINEAR_HOM_TR with _LINEAR_MUL4 (the maps of    *)
(* beal_pci_raw_ask and beal_pci_raw_tr are additive, for                    *)
(* BEAL_PCI_VALID_COMAP), BEAL_PCI_LINEAR_RAW_PROD_FACTS (the body of the    *)
(* product of two raw probes on the carriers in normal form),                *)
(* BEAL_PCI_LINEAR_EXISTS_VAL_IXPROD (a world value in a product is a pair   *)
(* of world values). The proofs of BEAL_PCI_WORLD_HAS_MK_ASK and             *)
(* _WORLD_HAS_MK_TR use BEAL_PCI_WORLD_SUPPLIES_IFF, _WORLD_SUPPLIES_PROD,   *)
(* _WORLD_FREE_COMAP (Beal/beal_probe_calculus_saturation_supplies.ml),      *)
(* BEAL_PCI_LINEAR_ADM_IXPAIR (BEAL_PCI_WORLD_ADM_PAIR on codes of pairs)    *)
(* and, the second, BEAL_PCI_WORLD_LOCAL_PROD, _WORLD_LOCAL_ATOM             *)
(* (all three in Beal/beal_probe_calculus_saturation_typing.ml).             *)
(* Arithmetic priority: real.                                                *)
(* ========================================================================= *)
(* Pruned for this repository: 33 of the 36 theorems of this file are kept.  *)

type_invention_error := false;;
needs "Beal/pbeal_prelude.ml";;
needs "Beal/beal_prelude.ml";;
needs "Beal/beal_probe_calculus_probe_elementary.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* Ask and transfer for raw probes.                                          *)
(* ------------------------------------------------------------------------- *)

(* The raw probe on X that asks for P on x and Q on f x *)
let beal_pci_raw_ask = new_definition
 `beal_pci_raw_ask (L:I->beal_pm) (X:I->(idx)group) (Y:I->(idx)group)
                  (P:beal_pci_raw) (Q:beal_pci_raw) (f:I->idx->idx) =
    (beal_pci_raw_grp (beal_pci_raw_prod L X Y P Q),
     beal_pci_raw_env (beal_pci_raw_prod L X Y P Q),
     (\i. beal_cone_body_comap (L i)
            (ixprod (ixprod (group_carrier (X i)) (group_carrier (Y i)))
                    (ixprod (beal_pci_raw_car P i) (beal_pci_raw_car Q i)))
            (ixprod (group_carrier (X i))
                    (ixprod (beal_pci_raw_car P i) (beal_pci_raw_car Q i)))
            (beal_pci_raw_body (beal_pci_raw_prod L X Y P Q) i)
            (\a. ixpair (ixpair (ixfst a) (f i (ixfst a))) (ixsnd a))))`;;

(* The raw probe on Y: on y, for some si-typed x, P on x and Q on y + f x *)
let beal_pci_raw_tr = new_definition
 `beal_pci_raw_tr (L:I->beal_pm) (X:I->(idx)group) (Y:I->(idx)group)
                 (P:beal_pci_raw) (si:beal_sector) (Q:beal_pci_raw)
                 (f:I->idx->idx) =
    ((\i. beal_ix_prod_group (X i)
            (beal_pci_raw_grp (beal_pci_raw_prod L X Y P Q) i)),
     (\i. beal_cone_env_prod
            (beal_cone_env_atom si (group_carrier (X i)))
            (beal_pci_raw_env (beal_pci_raw_prod L X Y P Q) i)),
     (\i. beal_cone_body_comap (L i)
            (ixprod (ixprod (group_carrier (X i)) (group_carrier (Y i)))
                    (ixprod (beal_pci_raw_car P i) (beal_pci_raw_car Q i)))
            (ixprod (group_carrier (Y i))
                    (ixprod (group_carrier (X i))
                       (ixprod (beal_pci_raw_car P i) (beal_pci_raw_car Q i))))
            (beal_pci_raw_body (beal_pci_raw_prod L X Y P Q) i)
            (\a. ixpair
                   (ixpair (ixfst (ixsnd a))
                           (group_mul (Y i) (ixfst a)
                                      (f i (ixfst (ixsnd a)))))
                   (ixsnd (ixsnd a)))))`;;

(* ------------------------------------------------------------------------- *)
(* Ask, transfer and pull for probes; the map on world values.               *)
(* ------------------------------------------------------------------------- *)

(* ask of P on (si, X) and Q on (sj, Y): a probe on (si, X) *)
let beal_pci_probe_ask = new_definition
 `beal_pci_probe_ask (u:(I)net) (L:I->beal_pm) (si:beal_sector)
                    (sj:beal_sector) (X:I->(idx)group) (Y:I->(idx)group)
                    (P:beal_probe) (Q:beal_probe) (f:I->idx->idx) =
    beal_pci_probe_mk u L si X
      (beal_pci_raw_ask L X Y (beal_pci_probe_rep u L si X P)
                             (beal_pci_probe_rep u L sj Y Q) f)`;;

(* tr of P and Q: a probe on (sj, Y) *)
let beal_pci_probe_tr = new_definition
 `beal_pci_probe_tr (u:(I)net) (L:I->beal_pm) (si:beal_sector)
                   (sj:beal_sector) (X:I->(idx)group) (Y:I->(idx)group)
                   (P:beal_probe) (Q:beal_probe) (f:I->idx->idx) =
    beal_pci_probe_mk u L sj Y
      (beal_pci_raw_tr L X Y (beal_pci_probe_rep u L si X P) si
                            (beal_pci_probe_rep u L sj Y Q) f)`;;

(* The pull of P on (si, Y) along f: a probe on (si, X) *)
let beal_pci_probe_pull = new_definition
 `beal_pci_probe_pull (u:(I)net) (L:I->beal_pm) (si:beal_sector)
                     (X:I->(idx)group) (Y:I->(idx)group)
                     (P:beal_probe) (a:real^2) (f:I->idx->idx) =
    beal_pci_probe_ask u L si si X Y (beal_pci_probe_tap u L si X a) P f`;;

(* The transfer: Q on (si, Y), P on (si, X) *)
let beal_pci_probe_transfer = new_definition
 `beal_pci_probe_transfer (u:(I)net) (L:I->beal_pm) (si:beal_sector)
                         (X:I->(idx)group) (Y:I->(idx)group)
                         (Q:beal_probe) (f:I->idx->idx) (P:beal_probe) =
    beal_pci_probe_tr u L si si X Y P Q f`;;

(* The map on world values *)
let beal_pci_world_send = new_definition
 `beal_pci_world_send (f:I->B->C) (x:I->S->B) = \i w. f i (x i w)`;;

(* ------------------------------------------------------------------------- *)
(* Typing: beal_pci_raw_ask and beal_pci_raw_tr are raw probes (by           *)
(* BEAL_PCI_VALID_COMAP of Beal/beal_probe_calculus_constructors.ml), and    *)
(* the typing of the four operations on probes.                              *)
(* ------------------------------------------------------------------------- *)

(* The components of the raw probes beal_pci_raw_ask and beal_pci_raw_tr     *)
(* (unfolding clauses, as the clauses of                                     *)
(* Beal/beal_probe_calculus_constructors.ml: rewrite with these, not with    *)
(* the definitions)                                                          *)
let BEAL_PCI_RAW_ASK_CLAUSES = prove
 (`!(L:I->beal_pm) X Y P Q f.
        beal_pci_raw_grp (beal_pci_raw_ask L X Y P Q f) =
        (\i. beal_ix_prod_group (beal_pci_raw_grp P i) (beal_pci_raw_grp Q i)) /\
        beal_pci_raw_env (beal_pci_raw_ask L X Y P Q f) =
        (\i. beal_cone_env_prod (beal_pci_raw_env P i) (beal_pci_raw_env Q i)) /\
        beal_pci_raw_body (beal_pci_raw_ask L X Y P Q f) =
        (\i. beal_cone_body_comap (L i)
               (ixprod (ixprod (group_carrier (X i)) (group_carrier (Y i)))
                       (ixprod (beal_pci_raw_car P i) (beal_pci_raw_car Q i)))
               (ixprod (group_carrier (X i))
                       (ixprod (beal_pci_raw_car P i) (beal_pci_raw_car Q i)))
               (beal_pci_raw_body (beal_pci_raw_prod L X Y P Q) i)
               (\a. ixpair (ixpair (ixfst a) (f i (ixfst a))) (ixsnd a))) /\
        beal_pci_raw_car (beal_pci_raw_ask L X Y P Q f) =
        (\i. ixprod (beal_pci_raw_car P i) (beal_pci_raw_car Q i))`,
  REWRITE_TAC[beal_pci_raw_ask; beal_pci_raw_prod; beal_pci_raw_grp;
              beal_pci_raw_env; beal_pci_raw_body; beal_pci_raw_car;
              BEAL_IX_PROD_GROUP]);;

let BEAL_PCI_RAW_TR_CLAUSES = prove
 (`!(L:I->beal_pm) X Y P si Q f.
        beal_pci_raw_grp (beal_pci_raw_tr L X Y P si Q f) =
        (\i. beal_ix_prod_group (X i)
               (beal_ix_prod_group (beal_pci_raw_grp P i)
                                   (beal_pci_raw_grp Q i))) /\
        beal_pci_raw_env (beal_pci_raw_tr L X Y P si Q f) =
        (\i. beal_cone_env_prod
               (beal_cone_env_atom si (group_carrier (X i)))
               (beal_cone_env_prod (beal_pci_raw_env P i)
                                   (beal_pci_raw_env Q i))) /\
        beal_pci_raw_body (beal_pci_raw_tr L X Y P si Q f) =
        (\i. beal_cone_body_comap (L i)
               (ixprod (ixprod (group_carrier (X i)) (group_carrier (Y i)))
                       (ixprod (beal_pci_raw_car P i) (beal_pci_raw_car Q i)))
               (ixprod (group_carrier (Y i))
                       (ixprod (group_carrier (X i))
                          (ixprod (beal_pci_raw_car P i)
                                  (beal_pci_raw_car Q i))))
               (beal_pci_raw_body (beal_pci_raw_prod L X Y P Q) i)
               (\a. ixpair
                      (ixpair (ixfst (ixsnd a))
                              (group_mul (Y i) (ixfst a)
                                         (f i (ixfst (ixsnd a)))))
                      (ixsnd (ixsnd a)))) /\
        beal_pci_raw_car (beal_pci_raw_tr L X Y P si Q f) =
        (\i. ixprod (group_carrier (X i))
                    (ixprod (beal_pci_raw_car P i) (beal_pci_raw_car Q i)))`,
  REWRITE_TAC[beal_pci_raw_tr; beal_pci_raw_prod; beal_pci_raw_grp;
              beal_pci_raw_env; beal_pci_raw_body; beal_pci_raw_car;
              BEAL_IX_PROD_GROUP]);;

(* The map of beal_pci_raw_ask is additive (for BEAL_PCI_VALID_COMAP) *)
let BEAL_PCI_LINEAR_HOM_ASK = prove
 (`!(G:(idx)group) (H:(idx)group) (K:(idx)group) f.
        group_homomorphism (G,H) f
        ==> group_homomorphism
              (beal_ix_prod_group G K,
               beal_ix_prod_group (beal_ix_prod_group G H) K)
              (\a. ixpair (ixpair (ixfst a) (f (ixfst a))) (ixsnd a))`,
  ASM_SIMP_TAC[GROUP_HOMOMORPHISM; BEAL_IX_PROD_GROUP_COMPONENTS; TR_BASIC_IXPAIR;
    SUBSET; FORALL_IN_IMAGE; TR_BASIC_IXPAIR_IN_IXPROD;
    TR_BASIC_IXPROD_FST_SND]);;

(* (y y')(a b) = (y a)(y' b) in an abelian group                             *)
let BEAL_PCI_LINEAR_MUL4 = prove
 (`!(H:(idx)group) y y' a b.
        abelian_group H /\
        y IN group_carrier H /\ y' IN group_carrier H /\
        a IN group_carrier H /\ b IN group_carrier H
        ==> group_mul H (group_mul H y y') (group_mul H a b) =
            group_mul H (group_mul H y a) (group_mul H y' b)`,
  ASM_SMT_TAC[abelian_group; GROUP_MUL_ASSOC; GROUP_MUL]);;

(* The map of beal_pci_raw_tr is additive (for BEAL_PCI_VALID_COMAP) *)
let BEAL_PCI_LINEAR_HOM_TR = prove
 (`!(G:(idx)group) (H:(idx)group) (K:(idx)group) f.
        abelian_group H /\ group_homomorphism (G,H) f
        ==> group_homomorphism
              (beal_ix_prod_group H (beal_ix_prod_group G K),
               beal_ix_prod_group (beal_ix_prod_group G H) K)
              (\a. ixpair (ixpair (ixfst (ixsnd a))
                                  (group_mul H (ixfst a) (f (ixfst (ixsnd a)))))
                          (ixsnd (ixsnd a)))`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[GROUP_HOMOMORPHISM; BEAL_IX_PROD_GROUP_COMPONENTS;
              TR_BASIC_IXPAIR; SUBSET; FORALL_IN_IMAGE;
              TR_BASIC_IXPAIR_IN_IXPROD] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN
   `!a. a IN ixprod (group_carrier (H:(idx)group))
                    (ixprod (group_carrier (G:(idx)group))
                            (group_carrier (K:(idx)group)))
        ==> ixfst a IN group_carrier H /\
            ixfst (ixsnd a) IN group_carrier G /\
            ixsnd (ixsnd a) IN group_carrier K /\
            (f:idx->idx) (ixfst (ixsnd a)) IN group_carrier H`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[TR_BASIC_IXPROD_FST_SND];
    ALL_TAC] THEN
  ASM_SIMP_TAC[GROUP_MUL; BEAL_PCI_LINEAR_MUL4]);;

(* What BEAL_PCI_RAW_PROD says of the body of the product of two raw probes, *)
(* with the carriers and the seed group in normal form                       *)
let BEAL_PCI_LINEAR_RAW_PROD_FACTS = prove
 (`!(u:(I)net) (L:I->beal_pm) X Y p q.
        beal_pc_series (u,L) /\ beal_pci_raw u L X p /\ beal_pci_raw u L Y q
        ==> (!i. beal_cone_body (L i)
                   (ixprod (ixprod (group_carrier (X i)) (group_carrier (Y i)))
                           (ixprod (beal_pci_raw_car p i) (beal_pci_raw_car q i)))
                   (beal_pci_raw_body (beal_pci_raw_prod L X Y p q) i)) /\
            beal_pc_valid (u,L)
              (\i. beal_ix_prod_group (beal_ix_prod_group (X i) (Y i))
                     (beal_ix_prod_group (beal_pci_raw_grp p i)
                                         (beal_pci_raw_grp q i)))
              (beal_pci_raw_body (beal_pci_raw_prod L X Y p q))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(MP_TAC o MATCH_MP BEAL_PCI_RAW_PROD) THEN
  ASM_SIMP_TAC[beal_pci_raw; BEAL_PC_CARRIER_CLAUSES;
    BEAL_PCI_RAW_PROD_CLAUSES]);;

(* beal_pci_raw_ask gives a raw probe on X *)
let BEAL_PCI_RAW_ASK = prove
 (`!(u:(I)net) (L:I->beal_pm) X Y p q f.
        beal_pc_series (u,L) /\
        beal_pci_raw u L X p /\ beal_pci_raw u L Y q /\
        (!i. group_homomorphism (X i,Y i) (f i))
        ==> beal_pci_raw u L X (beal_pci_raw_ask L X Y p q f)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPEC_ALL BEAL_PCI_LINEAR_RAW_PROD_FACTS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `beal_pc_groups (X:I->(idx)group) /\ beal_pc_groups (Y:I->(idx)group) /\
    beal_pc_groups (beal_pci_raw_grp (p:beal_pci_raw)) /\
    beal_pc_groups (beal_pci_raw_grp (q:beal_pci_raw))`
  STRIP_ASSUME_TAC THENL
   [REPEAT(FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [beal_pci_raw])) THEN
    SIMP_TAC[];
    ALL_TAC] THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o MATCH_MP BEAL_PCI_HOM_FACTS) THEN
  BEAL_PCI_FACTS_TAC THEN
  ASM_REWRITE_TAC[beal_pci_raw; BEAL_PCI_RAW_ASK_CLAUSES] THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC BEAL_PCI_GROUPS_PROD THEN ASM_REWRITE_TAC[ETA_AX];
    ASM_SMT_TAC[BEAL_PCI_ADDITIVE_ENV_PROD];
    GEN_TAC THEN BEAL_PC_TYPING_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`u:(I)net`; `L:I->beal_pm`;
    `\i:I. beal_ix_prod_group
             (beal_ix_prod_group ((X:I->(idx)group) i) (Y i))
             (beal_ix_prod_group (beal_pci_raw_grp (p:beal_pci_raw) i)
                                 (beal_pci_raw_grp (q:beal_pci_raw) i))`;
    `\i:I. beal_ix_prod_group ((X:I->(idx)group) i)
             (beal_ix_prod_group (beal_pci_raw_grp (p:beal_pci_raw) i)
                                 (beal_pci_raw_grp (q:beal_pci_raw) i))`;
    `beal_pci_raw_body (beal_pci_raw_prod (L:I->beal_pm) X Y p q)`;
    `\(i:I) (a:idx). ixpair (ixpair (ixfst a) ((f:I->idx->idx) i (ixfst a)))
                            (ixsnd a)`]
   BEAL_PCI_VALID_COMAP) THEN
  ASM_REWRITE_TAC[BEAL_PC_CARRIER_CLAUSES] THEN
  DISCH_THEN MATCH_MP_TAC THEN REPEAT CONJ_TAC THENL
   [ASM_SIMP_TAC[BEAL_PCI_GROUPS_PROD; ETA_AX];
    ASM_SIMP_TAC[BEAL_PCI_GROUPS_PROD; ETA_AX];
    ASM_SIMP_TAC[BEAL_PCI_LINEAR_HOM_ASK; ETA_AX];
    REPEAT GEN_TAC THEN REWRITE_TAC[IMP_CONJ] THEN
    DISCH_THEN BEAL_PC_INTRO_MEM_TAC THEN
    DISCH_THEN BEAL_PC_INTRO_MEM_TAC THEN
    SIMP_TAC[TR_BASIC_IXPAIR]]);;

(* beal_pci_raw_tr gives a raw probe on Y *)
let BEAL_PCI_RAW_TR = prove
 (`!(u:(I)net) (L:I->beal_pm) X Y p si q f.
        beal_pc_series (u,L) /\
        beal_pci_raw u L X p /\ beal_pci_raw u L Y q /\
        (!i. group_homomorphism (X i,Y i) (f i))
        ==> beal_pci_raw u L Y (beal_pci_raw_tr L X Y p si q f)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPEC_ALL BEAL_PCI_LINEAR_RAW_PROD_FACTS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `beal_pc_groups (X:I->(idx)group) /\ beal_pc_groups (Y:I->(idx)group) /\
    beal_pc_groups (beal_pci_raw_grp (p:beal_pci_raw)) /\
    beal_pc_groups (beal_pci_raw_grp (q:beal_pci_raw))`
  STRIP_ASSUME_TAC THENL
   [REPEAT(FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [beal_pci_raw])) THEN
    SIMP_TAC[];
    ALL_TAC] THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o MATCH_MP BEAL_PCI_HOM_FACTS) THEN
  BEAL_PCI_FACTS_TAC THEN
  ASM_SIMP_TAC[beal_pci_raw; BEAL_PCI_RAW_TR_CLAUSES] THEN
  REPEAT CONJ_TAC THENL
   [ASM_SIMP_TAC[BEAL_PCI_GROUPS_PROD; ETA_AX];
    ASM_SMT_TAC[BEAL_PCI_ADDITIVE_ENV_PROD; BEAL_PCI_ADDITIVE_ENV_ATOM];
    GEN_TAC THEN BEAL_PC_TYPING_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`u:(I)net`; `L:I->beal_pm`;
    `\i:I. beal_ix_prod_group
             (beal_ix_prod_group ((X:I->(idx)group) i) (Y i))
             (beal_ix_prod_group (beal_pci_raw_grp (p:beal_pci_raw) i)
                                 (beal_pci_raw_grp (q:beal_pci_raw) i))`;
    `\i:I. beal_ix_prod_group ((Y:I->(idx)group) i)
            (beal_ix_prod_group (X i)
             (beal_ix_prod_group (beal_pci_raw_grp (p:beal_pci_raw) i)
                                 (beal_pci_raw_grp (q:beal_pci_raw) i)))`;
    `beal_pci_raw_body (beal_pci_raw_prod (L:I->beal_pm) X Y p q)`;
    `\(i:I) (a:idx).
        ixpair (ixpair (ixfst (ixsnd a))
                       (group_mul ((Y:I->(idx)group) i) (ixfst a)
                                  ((f:I->idx->idx) i (ixfst (ixsnd a)))))
               (ixsnd (ixsnd a))`]
   BEAL_PCI_VALID_COMAP) THEN
  ASM_REWRITE_TAC[BEAL_PC_CARRIER_CLAUSES] THEN
  DISCH_THEN MATCH_MP_TAC THEN REPEAT CONJ_TAC THENL
   [ASM_SIMP_TAC[BEAL_PCI_GROUPS_PROD; ETA_AX];
    ASM_SIMP_TAC[BEAL_PCI_GROUPS_PROD; ETA_AX];
    ASM_SIMP_TAC[BEAL_PCI_LINEAR_HOM_TR; ETA_AX];
    REPEAT GEN_TAC THEN REWRITE_TAC[IMP_CONJ] THEN
    DISCH_THEN BEAL_PC_INTRO_MEM_TAC THEN
    DISCH_THEN BEAL_PC_INTRO_MEM_TAC THEN
    ASM_SMT_TAC[TR_BASIC_IXPAIR; GROUP_MUL_RCANCEL]]);;

(* P on (si, X), Q on (sj, Y): ask is a probe on (si, X) *)
let BEAL_PCI_PROBE_ASK = prove
 (`!(u:(I)net) (L:I->beal_pm) si sj X Y P Q f.
        beal_pc_series (u,L) /\
        beal_pci_probe u L si X P /\ beal_pci_probe u L sj Y Q /\
        (!i. group_homomorphism (X i,Y i) (f i))
        ==> beal_pci_probe u L si X (beal_pci_probe_ask u L si sj X Y P Q f)`,
  ASM_SMT_TAC[beal_pci_probe_ask; beal_pci_probe; BEAL_PCI_RAW_ASK;
    beal_pci_probe_elementary_rep]);;

(* tr is a probe on (sj, Y) *)
let BEAL_PCI_PROBE_TR = prove
 (`!(u:(I)net) (L:I->beal_pm) si sj X Y P Q f.
        beal_pc_series (u,L) /\
        beal_pci_probe u L si X P /\ beal_pci_probe u L sj Y Q /\
        (!i. group_homomorphism (X i,Y i) (f i))
        ==> beal_pci_probe u L sj Y (beal_pci_probe_tr u L si sj X Y P Q f)`,
  ASM_SMT_TAC[beal_pci_probe_tr; beal_pci_probe; BEAL_PCI_RAW_TR;
    beal_pci_probe_elementary_rep]);;

(* P on (si, Y): the pull is a probe on (si, X) *)
let BEAL_PCI_PROBE_PULL = prove
 (`!(u:(I)net) (L:I->beal_pm) si X Y P a f.
        beal_pc_series (u,L) /\ beal_pc_groups X /\
        beal_pci_probe u L si Y P /\
        (!i. group_homomorphism (X i,Y i) (f i))
        ==> beal_pci_probe u L si X (beal_pci_probe_pull u L si X Y P a f)`,
  ASM_SMT_TAC[beal_pci_probe_pull; BEAL_PCI_PROBE_ASK; BEAL_PCI_PROBE_TAP]);;

(* Q on (si, Y), P on (si, X): the transfer is a probe on (si, Y) *)
let BEAL_PCI_PROBE_TRANSFER = prove
 (`!(u:(I)net) (L:I->beal_pm) si X Y P Q f.
        beal_pc_series (u,L) /\
        beal_pci_probe u L si X P /\ beal_pci_probe u L si Y Q /\
        (!i. group_homomorphism (X i,Y i) (f i))
        ==> beal_pci_probe u L si Y
              (beal_pci_probe_transfer u L si X Y Q f P)`,
  ASM_SMT_TAC[beal_pci_probe_transfer; BEAL_PCI_PROBE_TR]);;

(* ------------------------------------------------------------------------- *)
(* The operations depend on the map on the carriers only.                    *)
(* ------------------------------------------------------------------------- *)

let BEAL_PCI_RAW_ASK_AGREE = prove
 (`!(L:I->beal_pm) X Y p q f g.
        (!i x. x IN group_carrier (X i) ==> f i x = g i x)
        ==> beal_pci_raw_ask L X Y p q f = beal_pci_raw_ask L X Y p q g`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[beal_pci_raw_ask; PAIR_EQ] THEN
  ABS_TAC THEN MATCH_MP_TAC BEAL_CONE_BODY_COMAP_CONGR THEN
  ASM_SIMP_TAC[TR_BASIC_FORALL_IN_IXPROD; TR_BASIC_IXPAIR]);;

let BEAL_PCI_PROBE_ASK_AGREE = prove
 (`!(u:(I)net) (L:I->beal_pm) si sj X Y P Q f g.
        (!i x. x IN group_carrier (X i) ==> f i x = g i x)
        ==> beal_pci_probe_ask u L si sj X Y P Q f =
            beal_pci_probe_ask u L si sj X Y P Q g`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[beal_pci_probe_ask] THEN AP_TERM_TAC THEN
  MATCH_MP_TAC BEAL_PCI_RAW_ASK_AGREE THEN ASM_REWRITE_TAC[]);;

let BEAL_PCI_PROBE_PULL_AGREE = prove
 (`!(u:(I)net) (L:I->beal_pm) si X Y P a f g.
        (!i x. x IN group_carrier (X i) ==> f i x = g i x)
        ==> beal_pci_probe_pull u L si X Y P a f =
            beal_pci_probe_pull u L si X Y P a g`,
  REWRITE_TAC[beal_pci_probe_pull; BEAL_PCI_PROBE_ASK_AGREE]);;

(* ------------------------------------------------------------------------- *)
(* The theorems.                                                             *)
(* ------------------------------------------------------------------------- *)

(* For every W, every family of maps and every type of values *)
let BEAL_PCI_WORLD_TYPED_SEND = prove
 (`!(u:(I)net) (L:I->beal_pm) W si (x:I->beal_pc_samples->B) (f:I->B->C).
        beal_pci_world_typed u L W si x
        ==> beal_pci_world_typed u L W si (beal_pci_world_send f x)`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[beal_pci_world_typed; beal_pci_world_send] THEN STRIP_TAC THEN
  CONJ_TAC THENL
   [ASM_SMT_TAC[BEAL_PCI_WORLD_ADM_OF_FACTORS; ALWAYS_EVENTUALLY];
    ASM_SMT_TAC[BEAL_PCI_WORLD_CHARTS_MONO;
      beal_pci_ctx_typed; beal_pci_chart_eval; EVENTUALLY_MONO;
      beal_cone_env_typed]]);;

(* Both sides are false unless W is a world and x is in the carriers of X *)
let BEAL_PCI_WORLD_HAS_MK_ASK = prove
 (`!(u:(I)net) (L:I->beal_pm) W si sj X Y p q f x.
        beal_pc_series (u,L) /\
        beal_pci_raw u L X p /\ beal_pci_raw u L Y q /\
        (!i. group_homomorphism (X i,Y i) (f i)) /\
        beal_cone_sector_le si sj
        ==> (beal_pci_world_has W
               (beal_pci_probe_mk u L si X (beal_pci_raw_ask L X Y p q f))
               x <=>
             beal_pci_world_has W (beal_pci_probe_mk u L si X p) x /\
             beal_pci_world_has W (beal_pci_probe_mk u L sj Y q)
               (beal_pci_world_send f x))`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[BEAL_PCI_WORLD_HAS_MK] THEN
  ASM_CASES_TAC `beal_pci_world (u:(I)net) (L:I->beal_pm) W` THEN
  ASM_REWRITE_TAC[] THEN
  ASM_CASES_TAC
   `beal_pc_val (\i. group_carrier ((X:I->(idx)group) i)) (x:beal_val)` THEN
  ASM_REWRITE_TAC[] THEN
  ASM_CASES_TAC
   `beal_pci_world_typed (u:(I)net) (L:I->beal_pm) W si (x:beal_val)` THEN
  ASM_REWRITE_TAC[] THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o MATCH_MP BEAL_PCI_HOM_FACTS) THEN
  SUBGOAL_THEN
   `beal_pc_val (\i. group_carrier ((Y:I->(idx)group) i))
                (beal_pci_world_send (f:I->idx->idx) (x:beal_val)) /\
    beal_pci_world_typed (u:(I)net) (L:I->beal_pm) W sj
                (beal_pci_world_send (f:I->idx->idx) (x:beal_val))`
  (fun th -> REWRITE_TAC[th]) THENL
   [ASM_SMT_TAC[beal_pc_val; beal_pci_world_send; BEAL_PCI_WORLD_TYPED_SEND;
      beal_pci_probe_elementary_typed_mono];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`u:(I)net`; `L:I->beal_pm`; `W:beal_pc_world`; `X:I->(idx)group`;
    `Y:I->(idx)group`; `p:beal_pci_raw`; `q:beal_pci_raw`;
    `x:beal_val`; `beal_pci_world_send (f:I->idx->idx) (x:beal_val)`]
   BEAL_PCI_WORLD_SUPPLIES_PROD) THEN
  ANTS_TAC THENL
   [ASM_SMT_TAC[beal_pc_val; beal_pci_world_send];
    DISCH_THEN(SUBST1_TAC o SYM)] THEN
  REWRITE_TAC[beal_pci_world_send] THEN
  MP_TAC(ISPECL
   [`u:(I)net`; `L:I->beal_pm`; `W:beal_pc_world`;
    `\i:I. beal_ix_prod_group ((X:I->(idx)group) i) (Y i)`;
    `beal_pci_raw_prod (L:I->beal_pm) X Y p q`;
    `\(i:I) (w:beal_pc_samples).
        ixpair ((x:beal_val) i w) ((f:I->idx->idx) i (x i w))`]
   BEAL_PCI_WORLD_SUPPLIES_IFF) THEN
  ANTS_TAC THENL
   [ASM_SMT_TAC[BEAL_PCI_RAW_PROD; beal_pc_val; BEAL_PC_CARRIER_CLAUSES;
     TR_BASIC_IXPAIR_IN_IXPROD];
    DISCH_THEN SUBST1_TAC] THEN
  MP_TAC(ISPECL
   [`u:(I)net`; `L:I->beal_pm`; `W:beal_pc_world`; `X:I->(idx)group`;
    `beal_pci_raw_ask (L:I->beal_pm) X Y p q f`; `x:beal_val`]
   BEAL_PCI_WORLD_SUPPLIES_IFF) THEN
  ANTS_TAC THENL
   [ASM_SMT_TAC[BEAL_PCI_RAW_ASK];
    DISCH_THEN SUBST1_TAC] THEN
  REWRITE_TAC[BEAL_PCI_RAW_ASK_CLAUSES; BEAL_PC_CARRIER_CLAUSES;
              CONJUNCT1 (CONJUNCT2 (SPEC_ALL BEAL_PCI_RAW_PROD_CLAUSES));
              last (CONJUNCTS (SPEC_ALL BEAL_PCI_RAW_PROD_CLAUSES))] THEN
  MATCH_MP_TAC(MESON[]
   `(!y:beal_val. A y /\ B y ==> (C y <=> D y))
    ==> ((?y. A y /\ B y /\ C y) <=> (?y. A y /\ B y /\ D y))`) THEN
  X_GEN_TAC `z:beal_val` THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`u:(I)net`; `L:I->beal_pm`; `W:beal_pc_world`;
    `\i:I. ixprod (ixprod (group_carrier ((X:I->(idx)group) i))
                          (group_carrier ((Y:I->(idx)group) i)))
                  (ixprod (beal_pci_raw_car (p:beal_pci_raw) i)
                          (beal_pci_raw_car (q:beal_pci_raw) i))`;
    `\i:I. ixprod (group_carrier ((X:I->(idx)group) i))
                  (ixprod (beal_pci_raw_car (p:beal_pci_raw) i)
                          (beal_pci_raw_car (q:beal_pci_raw) i))`;
    `beal_pci_raw_body (beal_pci_raw_prod (L:I->beal_pm) X Y p q)`;
    `\(i:I) (a:idx). ixpair (ixpair (ixfst a) ((f:I->idx->idx) i (ixfst a)))
                            (ixsnd a)`;
    `\(i:I) (w:beal_pc_samples). ixpair ((x:beal_val) i w) ((z:beal_val) i w)`]
   BEAL_PCI_WORLD_FREE_COMAP) THEN
  ASM_SIMP_TAC[TR_BASIC_IXPAIR; BEAL_PCI_LINEAR_RAW_PROD_FACTS] THEN
  ANTS_TAC THENL
   [CONJ_TAC THENL
     [GEN_TAC THEN BEAL_PC_TYPING_TAC[];
      ASM_SMT_TAC[beal_pc_val; TR_BASIC_IXPAIR_IN_IXPROD]];
    DISCH_THEN SUBST1_TAC] THEN
  ASM_SMT_TAC[BEAL_PCI_LINEAR_ADM_IXPAIR; beal_pci_world_typed;
    beal_pci_world_local]);;

(* A world value in a product is a pair of values                            *)
let BEAL_PCI_LINEAR_EXISTS_VAL_IXPROD = prove
 (`!(A:I->idx->bool) B (P:beal_val->bool).
        (?xz. beal_pc_val (\i. ixprod (A i) (B i)) xz /\ P xz) <=>
        (?x z. beal_pc_val A x /\ beal_pc_val B z /\
               P (\i w. ixpair (x i w) (z i w)))`,
  REPEAT GEN_TAC THEN EQ_TAC THENL
   [DISCH_THEN(X_CHOOSE_THEN `xz:beal_val` STRIP_ASSUME_TAC) THEN
    MAP_EVERY EXISTS_TAC
     [`\i w. ixfst ((xz:beal_val) i w)`; `\i w. ixsnd ((xz:beal_val) i w)`] THEN
    REWRITE_TAC[] THEN
    SUBGOAL_THEN
     `beal_pc_val (A:I->idx->bool) (\i w. ixfst ((xz:beal_val) i w)) /\
      beal_pc_val (B:I->idx->bool) (\i w. ixsnd ((xz:beal_val) i w)) /\
      (\i w. ixpair (ixfst ((xz:beal_val) i w)) (ixsnd (xz i w))) = xz`
    STRIP_ASSUME_TAC THENL
     [ASM_SMT_TAC[beal_pc_val; RH_PRICE_JOINT_SPLIT_IN_IXPROD];
      ASM_REWRITE_TAC[]];
    ASM_SMT_TAC[beal_pc_val; TR_BASIC_IXPAIR_IN_IXPROD]]);;

(* The typing of y is a conjunct of the right side, which otherwise types    *)
(* only y + f x                                                              *)
let BEAL_PCI_WORLD_HAS_MK_TR = prove
 (`!(u:(I)net) (L:I->beal_pm) W si sj X Y p q f y.
        beal_pc_series (u,L) /\
        beal_pci_raw u L X p /\ beal_pci_raw u L Y q /\
        (!i. group_homomorphism (X i,Y i) (f i)) /\
        beal_cone_sector_le si sj
        ==> (beal_pci_world_has W
               (beal_pci_probe_mk u L sj Y (beal_pci_raw_tr L X Y p si q f))
               y <=>
             beal_pc_val (\i. group_carrier (Y i)) y /\
             ?x. beal_pci_world_has W (beal_pci_probe_mk u L si X p) x /\
                 beal_pci_world_has W (beal_pci_probe_mk u L sj Y q)
                   (beal_pc_val_add Y y (beal_pci_world_send f x)))`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[BEAL_PCI_WORLD_HAS_MK] THEN
  ASM_CASES_TAC `beal_pci_world (u:(I)net) (L:I->beal_pm) W` THEN
  ASM_REWRITE_TAC[] THEN
  ASM_CASES_TAC
   `beal_pc_val (\i. group_carrier ((Y:I->(idx)group) i)) (y:beal_val)` THEN
  ASM_REWRITE_TAC[] THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o MATCH_MP BEAL_PCI_HOM_FACTS) THEN
  SUBGOAL_THEN
   `!i a b. a IN group_carrier ((Y:I->(idx)group) i) /\
            b IN group_carrier (Y i)
            ==> group_mul (Y i) a b IN group_carrier (Y i)`
  ASSUME_TAC THENL [SIMP_TAC[GROUP_MUL]; ALL_TAC] THEN
  ASM_SIMP_TAC[BEAL_PCI_WORLD_SUPPLIES_IFF; BEAL_PCI_RAW_TR;
    BEAL_PCI_RAW_TR_CLAUSES; BEAL_PCI_LINEAR_EXISTS_VAL_IXPROD] THEN
  BEAL_PCI_FACTS_TAC THEN
  (* C1: BEAL_PCI_WORLD_LOCAL_PROD, BEAL_PCI_WORLD_LOCAL_ATOM *)
  SUBGOAL_THEN
   `!x z. beal_pc_val (\i. group_carrier ((X:I->(idx)group) i)) x /\
          beal_pc_val (\i. ixprod (beal_pci_raw_car (p:beal_pci_raw) i)
                                  (beal_pci_raw_car (q:beal_pci_raw) i)) z
          ==> (beal_pci_world_local (u:(I)net) (L:I->beal_pm) W
                 (\i. beal_cone_env_prod
                        (beal_cone_env_atom si (group_carrier (X i)))
                        (beal_cone_env_prod (beal_pci_raw_env p i)
                                            (beal_pci_raw_env q i)))
                 (\i w. ixpair (x i w) (z i w)) <=>
               beal_pci_world_typed u L W si x /\
               beal_pci_world_local u L W
                 (\i. beal_cone_env_prod (beal_pci_raw_env p i)
                                         (beal_pci_raw_env q i)) z)`
  (LABEL_TAC "C1") THENL
   [ASM_SIMP_TAC[BEAL_PCI_WORLD_LOCAL_PROD; BEAL_PC_CARRIER_CLAUSES;
      TR_BASIC_IXPAIR; ETA_AX; beal_pc_val; TR_BASIC_IXPAIR_IN_IXPROD;
      BEAL_PCI_WORLD_LOCAL_ATOM];
    ALL_TAC] THEN
  MP_TAC(SPEC_ALL BEAL_PCI_LINEAR_RAW_PROD_FACTS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  (* C2: BEAL_PCI_WORLD_FREE_COMAP *)
  SUBGOAL_THEN
   `!x z. beal_pc_val (\i. group_carrier ((X:I->(idx)group) i)) x /\
          beal_pc_val (\i. ixprod (beal_pci_raw_car (p:beal_pci_raw) i)
                                  (beal_pci_raw_car (q:beal_pci_raw) i)) z
          ==> (beal_pci_world_free (u:(I)net) (L:I->beal_pm) W
                 (\i. ixprod (group_carrier ((Y:I->(idx)group) i))
                        (ixprod (group_carrier (X i))
                           (ixprod (beal_pci_raw_car p i)
                                   (beal_pci_raw_car q i))))
                 (\i. beal_cone_body_comap (L i)
                        (ixprod (ixprod (group_carrier (X i))
                                        (group_carrier (Y i)))
                           (ixprod (beal_pci_raw_car p i)
                                   (beal_pci_raw_car q i)))
                        (ixprod (group_carrier (Y i))
                           (ixprod (group_carrier (X i))
                              (ixprod (beal_pci_raw_car p i)
                                      (beal_pci_raw_car q i))))
                        (beal_pci_raw_body (beal_pci_raw_prod L X Y p q) i)
                        (\a. ixpair
                               (ixpair (ixfst (ixsnd a))
                                  (group_mul (Y i) (ixfst a)
                                     ((f:I->idx->idx) i (ixfst (ixsnd a)))))
                               (ixsnd (ixsnd a))))
                 (\i w. ixpair ((y:beal_val) i w)
                               (ixpair (x i w) (z i w))) <=>
               beal_pci_world_adm u L W
                 (\i w. ixpair (y i w) (ixpair (x i w) (z i w))) /\
               beal_pci_world_free u L W
                 (\i. ixprod (ixprod (group_carrier (X i))
                                     (group_carrier (Y i)))
                        (ixprod (beal_pci_raw_car p i)
                                (beal_pci_raw_car q i)))
                 (beal_pci_raw_body (beal_pci_raw_prod L X Y p q))
                 (\i w. ixpair (ixpair (x i w)
                                  (group_mul (Y i) (y i w) (f i (x i w))))
                               (z i w)))`
  (LABEL_TAC "C2") THENL
   [REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL
     [`u:(I)net`; `L:I->beal_pm`; `W:beal_pc_world`;
      `\i:I. ixprod (ixprod (group_carrier ((X:I->(idx)group) i))
                            (group_carrier ((Y:I->(idx)group) i)))
                    (ixprod (beal_pci_raw_car (p:beal_pci_raw) i)
                            (beal_pci_raw_car (q:beal_pci_raw) i))`;
      `\i:I. ixprod (group_carrier ((Y:I->(idx)group) i))
               (ixprod (group_carrier ((X:I->(idx)group) i))
                    (ixprod (beal_pci_raw_car (p:beal_pci_raw) i)
                            (beal_pci_raw_car (q:beal_pci_raw) i)))`;
      `beal_pci_raw_body (beal_pci_raw_prod (L:I->beal_pm) X Y p q)`;
      `\(i:I) (a:idx).
          ixpair (ixpair (ixfst (ixsnd a))
                         (group_mul ((Y:I->(idx)group) i) (ixfst a)
                                    ((f:I->idx->idx) i (ixfst (ixsnd a)))))
                 (ixsnd (ixsnd a))`;
      `\(i:I) (w:beal_pc_samples).
          ixpair ((y:beal_val) i w)
                 (ixpair ((x:beal_val) i w) ((z:beal_val) i w))`]
     BEAL_PCI_WORLD_FREE_COMAP) THEN
    ASM_REWRITE_TAC[TR_BASIC_IXPAIR] THEN DISCH_THEN MATCH_MP_TAC THEN
    CONJ_TAC THENL
     [GEN_TAC THEN BEAL_PC_TYPING_TAC[];
      ASM_SMT_TAC[beal_pc_val; TR_BASIC_IXPAIR_IN_IXPROD]];
    ALL_TAC] THEN
  REWRITE_TAC[beal_pc_val_add; beal_pci_world_send] THEN
  (* C3: the typing of y + f x *)
  SUBGOAL_THEN
   `!x. beal_pc_val (\i. group_carrier ((X:I->(idx)group) i)) x
        ==> beal_pc_val (\i. group_carrier ((Y:I->(idx)group) i))
              (\i w. group_mul (Y i) ((y:beal_val) i w)
                               ((f:I->idx->idx) i (x i w)))`
  (LABEL_TAC "C3") THENL
   [ASM_SMT_TAC[beal_pc_val];
    ALL_TAC] THEN
  (* C4: BEAL_PCI_WORLD_SUPPLIES_PROD, BEAL_PCI_WORLD_SUPPLIES_IFF for the *)
  (* product of p and q *)
  SUBGOAL_THEN
   `!x. beal_pc_val (\i. group_carrier ((X:I->(idx)group) i)) x
        ==> (beal_pci_world_supplies (u:(I)net) (L:I->beal_pm) W X p x /\
             beal_pci_world_supplies u L W Y q
               (\i w. group_mul (Y i) ((y:beal_val) i w)
                                ((f:I->idx->idx) i (x i w))) <=>
             ?z. beal_pc_val (\i. ixprod (beal_pci_raw_car (p:beal_pci_raw) i)
                                    (beal_pci_raw_car (q:beal_pci_raw) i)) z /\
                 beal_pci_world_local u L W
                   (\i. beal_cone_env_prod (beal_pci_raw_env p i)
                                           (beal_pci_raw_env q i)) z /\
                 beal_pci_world_free u L W
                   (\i. ixprod (ixprod (group_carrier (X i))
                                       (group_carrier (Y i)))
                          (ixprod (beal_pci_raw_car p i)
                                  (beal_pci_raw_car q i)))
                   (beal_pci_raw_body (beal_pci_raw_prod L X Y p q))
                   (\i w. ixpair (ixpair (x i w)
                                    (group_mul (Y i) (y i w) (f i (x i w))))
                                 (z i w)))`
  (LABEL_TAC "C4") THENL
   [REPEAT STRIP_TAC THEN
    ASM_SIMP_TAC[GSYM BEAL_PCI_WORLD_SUPPLIES_PROD] THEN
    MP_TAC(ISPECL
     [`u:(I)net`; `L:I->beal_pm`; `W:beal_pc_world`;
      `\i:I. beal_ix_prod_group ((X:I->(idx)group) i) (Y i)`;
      `beal_pci_raw_prod (L:I->beal_pm) X Y p q`;
      `\(i:I) (w:beal_pc_samples).
          ixpair ((x:beal_val) i w)
                 (group_mul ((Y:I->(idx)group) i) ((y:beal_val) i w)
                            ((f:I->idx->idx) i (x i w)))`]
     BEAL_PCI_WORLD_SUPPLIES_IFF) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[BEAL_PCI_RAW_PROD] THEN
      ASM_SMT_TAC[beal_pc_val; BEAL_PC_CARRIER_CLAUSES;
        TR_BASIC_IXPAIR_IN_IXPROD];
      DISCH_THEN SUBST1_TAC] THEN
    REWRITE_TAC[BEAL_PC_CARRIER_CLAUSES;
              CONJUNCT1 (CONJUNCT2 (SPEC_ALL BEAL_PCI_RAW_PROD_CLAUSES));
              last (CONJUNCTS (SPEC_ALL BEAL_PCI_RAW_PROD_CLAUSES))];
    ALL_TAC] THEN
  (* C5: BEAL_PCI_WORLD_TYPED_ADD, BEAL_PCI_WORLD_TYPED_SUB, *)
  (* BEAL_PCI_WORLD_TYPED_SEND, BEAL_PCI_LINEAR_ADM_IXPAIR *)
  SUBGOAL_THEN
   `!x z. beal_pc_val (\i. group_carrier ((X:I->(idx)group) i)) x /\
          beal_pci_world_typed (u:(I)net) (L:I->beal_pm) W si x /\
          beal_pci_world_local u L W
            (\i. beal_cone_env_prod (beal_pci_raw_env (p:beal_pci_raw) i)
                                    (beal_pci_raw_env (q:beal_pci_raw) i)) z
          ==> (beal_pci_world_typed u L W sj (y:beal_val) /\
               beal_pci_world_adm u L W
                 (\i w. ixpair (y i w) (ixpair (x i w) (z i w))) <=>
               beal_pci_world_typed u L W sj
                 (\i w. group_mul ((Y:I->(idx)group) i) (y i w)
                                  ((f:I->idx->idx) i (x i w))))`
  (LABEL_TAC "C5") THENL
   [REPEAT STRIP_TAC THEN
    SUBGOAL_THEN
     `beal_pci_world_typed (u:(I)net) (L:I->beal_pm) W sj
        (\i w. (f:I->idx->idx) i ((x:beal_val) i w))`
    ASSUME_TAC THENL
     [MATCH_MP_TAC(REWRITE_RULE[beal_pci_world_send]
        BEAL_PCI_WORLD_TYPED_SEND) THEN
      ASM_SIMP_TAC[beal_pci_probe_elementary_typed_mono];
      ALL_TAC] THEN
    EQ_TAC THENL
     [STRIP_TAC THEN
      MP_TAC(ISPECL
       [`u:(I)net`; `L:I->beal_pm`; `W:beal_pc_world`; `sj:beal_sector`;
        `Y:I->(idx)group`; `y:beal_val`;
        `\(i:I) (w:beal_pc_samples). (f:I->idx->idx) i ((x:beal_val) i w)`]
       BEAL_PCI_WORLD_TYPED_ADD) THEN
      ASM_REWRITE_TAC[beal_pc_val_add];
      DISCH_TAC THEN
      SUBGOAL_THEN
       `beal_pci_world_typed (u:(I)net) (L:I->beal_pm) W sj (y:beal_val)`
      ASSUME_TAC THENL
       [MP_TAC(ISPECL
         [`u:(I)net`; `L:I->beal_pm`; `W:beal_pc_world`; `sj:beal_sector`;
          `Y:I->(idx)group`;
          `\(i:I) (w:beal_pc_samples).
              group_mul ((Y:I->(idx)group) i) ((y:beal_val) i w)
                        ((f:I->idx->idx) i ((x:beal_val) i w))`;
          `\(i:I) (w:beal_pc_samples). (f:I->idx->idx) i ((x:beal_val) i w)`]
         BEAL_PCI_WORLD_TYPED_SUB) THEN
        ASM_REWRITE_TAC[beal_pc_val_sub] THEN
        MATCH_MP_TAC EQ_IMP THEN AP_TERM_TAC THEN
        ASM_SMT_TAC[beal_pc_val; GROUP_MUL_ASSOC; GROUP_INV;
          GROUP_MUL_RINV; GROUP_MUL_RID];
        ALL_TAC] THEN
      ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC BEAL_PCI_LINEAR_ADM_IXPAIR THEN
      ASM_SMT_TAC[beal_pci_world_typed; BEAL_PCI_LINEAR_ADM_IXPAIR;
        beal_pci_world_local]];
    ALL_TAC] THEN
  EQ_TAC THENL
   [ASM_SMT_TAC[];
    DISCH_THEN(X_CHOOSE_THEN `x:beal_val` STRIP_ASSUME_TAC) THEN
    REMOVE_THEN "C4" (MP_TAC o SPEC `x:beal_val`) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `z:beal_val` STRIP_ASSUME_TAC) THEN
    REMOVE_THEN "C5" (MP_TAC o SPECL [`x:beal_val`; `z:beal_val`]) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    MAP_EVERY EXISTS_TAC [`x:beal_val`; `z:beal_val`] THEN
    REMOVE_THEN "C1" (fun th -> ASM_SIMP_TAC[th]) THEN
    REMOVE_THEN "C2" (fun th -> ASM_SIMP_TAC[th])]);;

let BEAL_PCI_WORLD_HAS_ASK = prove
 (`!(u:(I)net) (L:I->beal_pm) W si sj X Y P Q f x.
        beal_pc_series (u,L) /\
        beal_pci_probe u L si X P /\ beal_pci_probe u L sj Y Q /\
        (!i. group_homomorphism (X i,Y i) (f i)) /\
        beal_cone_sector_le si sj
        ==> (beal_pci_world_has W
               (beal_pci_probe_ask u L si sj X Y P Q f) x <=>
             beal_pci_world_has W P x /\
             beal_pci_world_has W Q (beal_pci_world_send f x))`,
  ASM_SMT_TAC[beal_pci_probe_ask; beal_pci_probe_elementary_rep;
    BEAL_PCI_WORLD_HAS_MK_ASK]);;

let BEAL_PCI_WORLD_HAS_TR_ADD = prove
 (`!(u:(I)net) (L:I->beal_pm) W si sj X Y P Q f y.
        beal_pc_series (u,L) /\
        beal_pci_probe u L si X P /\ beal_pci_probe u L sj Y Q /\
        (!i. group_homomorphism (X i,Y i) (f i)) /\
        beal_cone_sector_le si sj
        ==> (beal_pci_world_has W
               (beal_pci_probe_tr u L si sj X Y P Q f) y <=>
             beal_pc_val (\i. group_carrier (Y i)) y /\
             ?x. beal_pci_world_has W P x /\
                 beal_pci_world_has W Q
                   (beal_pc_val_add Y y (beal_pci_world_send f x)))`,
  ASM_SMT_TAC[beal_pci_probe_tr; beal_pci_probe_elementary_rep;
    BEAL_PCI_WORLD_HAS_MK_TR]);;

let BEAL_PCI_WORLD_HAS_TR = prove
 (`!(u:(I)net) (L:I->beal_pm) W si sj X Y P Q f y.
        beal_pc_series (u,L) /\
        beal_pci_probe u L si X P /\ beal_pci_probe u L sj Y Q /\
        (!i. group_homomorphism (X i,Y i) (f i)) /\
        beal_cone_sector_le si sj
        ==> (beal_pci_world_has W
               (beal_pci_probe_tr u L si sj X Y P Q f) y <=>
             beal_pc_val (\i. group_carrier (Y i)) y /\
             ?x. beal_pci_world_has W P x /\
                 beal_pci_world_has W Q
                   (beal_pc_val_sub Y y (beal_pci_world_send f x)))`,
  REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[BEAL_PCI_WORLD_HAS_TR_ADD] THEN
  AP_TERM_TAC THEN
  SUBGOAL_THEN
   `!x. beal_pci_world_has W P x
        ==> beal_pci_world_has W P (beal_pc_val_neg (X:I->(idx)group) x) /\
            beal_pc_val_sub Y (y:beal_val)
              (beal_pci_world_send (f:I->idx->idx) (beal_pc_val_neg X x)) =
            beal_pc_val_add (Y:I->(idx)group) y (beal_pci_world_send f x) /\
            beal_pc_val_add Y y
              (beal_pci_world_send f (beal_pc_val_neg X x)) =
            beal_pc_val_sub Y y (beal_pci_world_send f x)`
  ASSUME_TAC THENL
   [X_GEN_TAC `x:beal_val` THEN DISCH_TAC THEN CONJ_TAC THENL
     [ASM_SIMP_TAC[BEAL_PCI_WORLD_HAS_NEG];
      ALL_TAC] THEN
    MP_TAC(SPEC_ALL BEAL_PCI_PROBE_NORMAL) THEN
    ASM_REWRITE_TAC[GSYM beal_pci_world_has] THEN
    DISCH_THEN(MP_TAC o CONJUNCT1 o CONJUNCT2) THEN
    REWRITE_TAC[beal_pc_val; beal_pc_val_sub; beal_pc_val_add;
                beal_pc_val_neg; beal_pci_world_send; FUN_EQ_THM] THEN
    DISCH_TAC THEN
    RULE_ASSUM_TAC(REWRITE_RULE[group_homomorphism; SUBSET;
                                FORALL_IN_IMAGE]) THEN
    ASM_SIMP_TAC[GROUP_INV_INV];
    ALL_TAC] THEN
  ASM_SMT_TAC[]);;

(* P on (si, Y); the f i are group homomorphisms from X i to Y i *)
let BEAL_PCI_WORLD_HAS_PULL = prove
 (`!(u:(I)net) (L:I->beal_pm) W si X Y P a f x.
        beal_pc_series (u,L) /\ beal_pc_groups X /\
        beal_pci_probe u L si Y P /\
        (!i. group_homomorphism (X i,Y i) (f i))
        ==> (beal_pci_world_has W (beal_pci_probe_pull u L si X Y P a f) x <=>
             beal_pci_world_has W (beal_pci_probe_tap u L si X a) x /\
             beal_pci_world_has W P (\i w. f i (x i w)))`,
  ASM_SMT_TAC[beal_pci_probe_pull; BEAL_PCI_WORLD_HAS_ASK; BEAL_PCI_PROBE_TAP;
    BEAL_CONE_SECTOR_LE_REFL; beal_pci_world_send]);;

(* Q on (si, Y), P on (si, X) *)
let BEAL_PCI_WORLD_HAS_TRANSFER = prove
 (`!(u:(I)net) (L:I->beal_pm) W si X Y P Q f y.
        beal_pc_series (u,L) /\
        beal_pci_probe u L si X P /\ beal_pci_probe u L si Y Q /\
        (!i. group_homomorphism (X i,Y i) (f i))
        ==> (beal_pci_world_has W
               (beal_pci_probe_transfer u L si X Y Q f P) y <=>
             beal_pc_val (\i. group_carrier (Y i)) y /\
             ?x. beal_pci_world_has W P x /\
                 beal_pci_world_has W Q
                   (beal_pc_val_sub Y y (\i w. f i (x i w))))`,
  ASM_SMT_TAC[beal_pci_probe_transfer; BEAL_PCI_WORLD_HAS_TR;
    BEAL_CONE_SECTOR_LE_REFL; beal_pci_world_send]);;

let BEAL_PCI_PROBE_MK_ASK = prove
 (`!(u:(I)net) (L:I->beal_pm) si sj X Y p q f.
        beal_pc_series (u,L) /\
        beal_pci_raw u L X p /\ beal_pci_raw u L Y q /\
        (!i. group_homomorphism (X i,Y i) (f i)) /\
        beal_cone_sector_le si sj
        ==> beal_pci_probe_mk u L si X (beal_pci_raw_ask L X Y p q f) =
            beal_pci_probe_ask u L si sj X Y (beal_pci_probe_mk u L si X p)
                                             (beal_pci_probe_mk u L sj Y q) f`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[FUN_EQ_THM] THEN
  MAP_EVERY X_GEN_TAC [`W:beal_pc_world`; `x:beal_val`] THEN
  MP_TAC(ISPECL
   [`u:(I)net`; `L:I->beal_pm`; `W:beal_pc_world`; `si:beal_sector`;
    `sj:beal_sector`; `X:I->(idx)group`; `Y:I->(idx)group`;
    `beal_pci_probe_mk (u:(I)net) (L:I->beal_pm) si X p`;
    `beal_pci_probe_mk (u:(I)net) (L:I->beal_pm) sj Y q`;
    `f:I->idx->idx`; `x:beal_val`] BEAL_PCI_WORLD_HAS_ASK) THEN
  MP_TAC(SPEC_ALL BEAL_PCI_WORLD_HAS_MK_ASK) THEN
  ASM_REWRITE_TAC[beal_pci_probe; beal_pci_world_has] THEN
  DISCH_THEN SUBST1_TAC THEN
  ANTS_TAC THENL [ASM_MESON_TAC[]; DISCH_THEN SUBST1_TAC THEN REFL_TAC]);;

let BEAL_PCI_PROBE_MK_TR = prove
 (`!(u:(I)net) (L:I->beal_pm) si sj X Y p q f.
        beal_pc_series (u,L) /\
        beal_pci_raw u L X p /\ beal_pci_raw u L Y q /\
        (!i. group_homomorphism (X i,Y i) (f i)) /\
        beal_cone_sector_le si sj
        ==> beal_pci_probe_mk u L sj Y (beal_pci_raw_tr L X Y p si q f) =
            beal_pci_probe_tr u L si sj X Y (beal_pci_probe_mk u L si X p)
                                            (beal_pci_probe_mk u L sj Y q) f`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[FUN_EQ_THM] THEN
  MAP_EVERY X_GEN_TAC [`W:beal_pc_world`; `y:beal_val`] THEN
  MP_TAC(ISPECL
   [`u:(I)net`; `L:I->beal_pm`; `W:beal_pc_world`; `si:beal_sector`;
    `sj:beal_sector`; `X:I->(idx)group`; `Y:I->(idx)group`;
    `beal_pci_probe_mk (u:(I)net) (L:I->beal_pm) si X p`;
    `beal_pci_probe_mk (u:(I)net) (L:I->beal_pm) sj Y q`;
    `f:I->idx->idx`; `y:beal_val`] BEAL_PCI_WORLD_HAS_TR_ADD) THEN
  MP_TAC(SPEC_ALL BEAL_PCI_WORLD_HAS_MK_TR) THEN
  ASM_REWRITE_TAC[beal_pci_probe; beal_pci_world_has] THEN
  DISCH_THEN SUBST1_TAC THEN
  ANTS_TAC THENL [ASM_MESON_TAC[]; DISCH_THEN SUBST1_TAC THEN REFL_TAC]);;

type_invention_error := false;;
