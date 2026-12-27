(* ========================================================================= *)
(* Attachment of raw probes to contexts: extension, isomorphism, exchange    *)
(* of two attachments, increments, universal supply (part of the internal    *)
(* model of the probe calculus).                                             *)
(*                                                                           *)
(* Definition: beal_pci_swap3 p, the forward map on codes of the             *)
(* equivalence (A x B) x C = (A x C) x B.                                    *)
(* Theorems:                                                                 *)
(*   BEAL_PCI_CTX_SUPPLIES_EXT; BEAL_PCI_CTX_ATT_EXT (the attached context   *)
(*     extends the context); BEAL_PCI_BIJ_PROD_LEFT, BEAL_PCI_BIJ_SWAP3,     *)
(*     BEAL_PCI_ENV_IS_ISO_PROD_LEFT, BEAL_PCI_ENV_IS_ISO_SWAP3 (bijections  *)
(*     and isomorphisms of environments on coded products);                  *)
(*     BEAL_PCI_CTX_ISO_ATT; BEAL_PCI_CTX_ATT_BODY (unfolding);              *)
(*     BEAL_PCI_ATT_SWAP_BODY (the identity of bodies in the next);          *)
(*     BEAL_PCI_CTX_ATT_SWAP (attaching two probes in either order gives     *)
(*     isomorphic contexts);                                                 *)
(*   shifts of raw probes: BEAL_PCI_RAW_SHIFT_ZERO, _RAW_SHIFT_SHIFT,        *)
(*     _RAW_SEED_SHIFT;                                                      *)
(*   extension, congruence and isomorphism of attachments:                   *)
(*     BEAL_PCI_CTX_EXT_ATT, _CTX_INC_CONGR, _CTX_SUPPLIES_INC,              *)
(*     _CTX_SUPPLIES_CONGR, _CTX_OCCURS_EXT,                                 *)
(*     _CTX_ISO_SUPPLIES, _CTX_PROD_ATT_LEFT, _CTX_PROD_ATT_RIGHT,           *)
(*     _CTX_ATT_ZERO;                                                        *)
(*   shifts and increments: BEAL_PCI_CTX_SHIFT_ATT, _CTX_INC_SHIFT,          *)
(*     _CTX_SUPPLIES_SHIFT, _CTX_OCCURS_SHIFT, _CTX_ISO_INC,                 *)
(*     _CTX_INC_PROD_LEFT, _CTX_INC_PROD_RIGHT, _CTX_INC_ZERO,               *)
(*     _CTX_INC_SWAP, _CTX_SUPPLIES_INC_ATT, _CTX_SUPPLIES_ATT (not          *)
(*     BEAL_PCI_CTX_SUPPLIES_ATT_SELF of                                     *)
(*     Beal/beal_probe_calculus_occurrence.ml).                              *)
(* Lemmas: BEAL_PCI_ENV_LOCAL_PROD_LEFT (the product of a local map with     *)
(* the identity is local), BEAL_PCI_BIJ_PROD_ASSOC and                       *)
(* BEAL_PCI_ENV_IS_ISO_PROD_ASSOC (the reassociation on codes is a           *)
(* bijection and an isomorphism of the product environments).                *)
(*                                                                           *)
(* Encoding: the general rules (finite types are finite sets of idx; the     *)
(* series is the two arguments u:(I)net, L:I->beal_pm; maps between          *)
(* families are x:I->idx->idx, meaningful on the carriers; equivalences are  *)
(* maps with BIJ; asymptotic quantities are representatives I->real with     *)
(* beal_asym_eq u, beal_asym_le u) are in the header of                      *)
(* Beal/beal_probe_calculus_raw_probes.ml.                                   *)
(* - beal_pci_swap3 comes with BEAL_PCI_BIJ_SWAP3 and                        *)
(*   BEAL_PCI_ENV_IS_ISO_SWAP3; the product of an equivalence with the       *)
(*   identity, in BEAL_PCI_CTX_ISO_ATT, with BEAL_PCI_BIJ_PROD_LEFT,         *)
(*   BEAL_PCI_ENV_IS_ISO_PROD_LEFT.                                          *)
(* - A raw probe for X is P:beal_pci_raw with beal_pci_raw u L X P; a map    *)
(*   from the carriers of a context G into X is x:I->idx->idx with           *)
(*   !i c. c IN beal_pci_ctx_car G i ==> x i c IN group_carrier (X i); the   *)
(*   zero map into X is \i c. group_id (X i); increments are sequences and   *)
(*   their equations are beal_asym_eq u (the sum of two increments is the    *)
(*   pointwise sum); the reassociation of BEAL_PCI_CTX_PROD_ATT_RIGHT is     *)
(*   the explicit map on codes \p. ixpair (ixfst (ixfst p)) (ixpair (ixsnd   *)
(*   (ixfst p)) (ixsnd p)).                                                  *)
(* - In BEAL_PCI_CTX_INC_CONGR and _CTX_SUPPLIES_CONGR the                   *)
(*   hypothesis that the maps are eventually equal is agreement ON THE       *)
(*   CARRIER of the context: a weaker hypothesis than equality of the        *)
(*   functions, and the form in which BEAL_PCI_CTX_ISO_SUPPLIES needs it     *)
(*   (x o e o e^-1 agrees with x on the carrier only). These three           *)
(*   statements have no typing hypothesis.                                   *)
(* Proofs. The body identities on coded products are proved by               *)
(* BEAL_PC_BODY_TAC of Beal/beal_probe_calculus_support.ml. The cost laws    *)
(* are used through theorems of other files only: BEAL_PCI_CTX_INC_SHIFT     *)
(* through BEAL_PCI_CTX_PRICE_SHIFT and BEAL_PCI_DRIFT_PROD of               *)
(* Beal/beal_probe_calculus_context.ml; BEAL_PCI_CTX_OCCURS_SHIFT through    *)
(* BEAL_PCI_CTX_FREE_SHIFT of Beal/beal_probe_calculus_free_probes.ml;       *)
(* BEAL_PCI_CTX_ISO_INC, _CTX_INC_PROD_LEFT, _CTX_INC_PROD_RIGHT,            *)
(* _CTX_INC_ZERO, _CTX_INC_SWAP through BEAL_PCI_CTX_ISO_PRICE and           *)
(* BEAL_PCI_CTX_PRICE_PROD of Beal/beal_probe_calculus_context.ml;           *)
(* BEAL_PCI_CTX_SUPPLIES_SHIFT, _CTX_SUPPLIES_INC_ATT, _CTX_SUPPLIES_ATT     *)
(* through these. BEAL_PCI_RAW_SHIFT_ZERO, _RAW_SHIFT_SHIFT,                 *)
(* _RAW_SEED_SHIFT and BEAL_PCI_CTX_SHIFT_ATT use no cost law. The file has  *)
(* the needs line of Beal/beal_cone.ml, which                                *)
(* Beal/beal_probe_calculus_free_probes.ml loads anyway; no load cycle       *)
(* arises (the cone files do not load probe files).                          *)
(* Inputs: Beal/beal_probe_calculus_free_probes.ml,                          *)
(* Beal/beal_probe_calculus_constructors.ml and the cost laws                *)
(* (Beal/beal_cone.ml).                                                      *)
(* Arithmetic priority: real.                                                *)
(* ========================================================================= *)
(* Pruned for this repository: 37 of the 38 theorems of this file are kept.  *)

type_invention_error := false;;
needs "Beal/pbeal_prelude.ml";;
needs "Beal/beal_prelude.ml";;
needs "Beal/beal_probe_calculus_free_probes.ml";;
needs "Beal/beal_probe_calculus_constructors.ml";;
needs "Beal/beal_cone.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* The explicit equivalence beal_pci_swap3 (the forward map).                *)
(* ------------------------------------------------------------------------- *)

(* (A x B) x C = (A x C) x B *)
let beal_pci_swap3 = new_definition
 `beal_pci_swap3 (p:idx) =
    ixpair (ixpair (ixfst (ixfst p)) (ixsnd p)) (ixsnd (ixfst p))`;;

(* ------------------------------------------------------------------------- *)
(* Supplies and extension of the context.                                    *)
(* ------------------------------------------------------------------------- *)

let BEAL_PCI_CTX_SUPPLIES_EXT = prove
 (`!(u:(I)net) (L:I->beal_pm) X G H P x f.
        beal_pc_series (u,L) /\ beal_pci_ctx u L G /\ beal_pci_ctx u L H /\
        beal_pci_ctx_supplies u L X G P x /\ beal_pci_ctx_ext u L G H f
        ==> beal_pci_ctx_supplies u L X H P (\i d. x i (f i d))`,
  ASM_SMT_TAC[beal_pci_ctx_supplies; BEAL_PCI_CTX_EXT_TRANS]);;

(* ------------------------------------------------------------------------- *)
(* The attached context extends the context (uses BEAL_CONE_ENV_LOCAL_FST,   *)
(* BEAL_CONE_BODY_COMAP).                                                    *)
(* ------------------------------------------------------------------------- *)

let BEAL_PCI_CTX_ATT_EXT = prove
 (`!(u:(I)net) (L:I->beal_pm) X G P x.
        beal_pc_series (u,L) /\ beal_pci_ctx u L G /\ beal_pci_raw u L X P /\
        (!i c. c IN beal_pci_ctx_car G i ==> x i c IN group_carrier (X i))
        ==> beal_pci_ctx_ext u L G (beal_pci_ctx_att L X G P x) (\i. ixfst)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ASM_SIMP_TAC[beal_pci_ctx_ext; beal_pci_ctx_local; BEAL_PCI_CTX_ATT] THEN
  REPEAT CONJ_TAC THENL
   [SIMP_TAC[TR_BASIC_FORALL_IN_IXPROD; TR_BASIC_IXPAIR];
    MATCH_MP_TAC ALWAYS_EVENTUALLY THEN
    REWRITE_TAC[beal_pci_ctx_att; beal_pci_ctx_env; BEAL_CONE_ENV_LOCAL_FST];
    MATCH_MP_TAC ALWAYS_EVENTUALLY THEN X_GEN_TAC `i:I` THEN
    REWRITE_TAC[] THEN
    EXISTS_TAC
     `beal_cone_body_comap ((L:I->beal_pm) i)
        (ixprod (group_carrier ((X:I->(idx)group) i)) (beal_pci_raw_car (P:beal_pci_raw) i))
        (ixprod (beal_pci_ctx_car (G:beal_pci_ctx) i) (beal_pci_raw_car P i))
        (beal_pci_raw_body P i)
        (\p. ixpair ((x:I->idx->idx) i (ixfst p)) (ixsnd p))` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC BEAL_CONE_BODY_COMAP THEN
      RULE_ASSUM_TAC(REWRITE_RULE[BEAL_PC_SERIES_PAIR; beal_pci_raw]) THEN
      ASM_SIMP_TAC[TR_BASIC_FORALL_IN_IXPROD; TR_BASIC_IXPAIR; TR_BASIC_IXPAIR_IN_IXPROD];
      REWRITE_TAC[beal_pci_ctx_att; beal_pci_ctx_body]]]);;

(* ------------------------------------------------------------------------- *)
(* Bijections and isomorphisms of environments on coded products, for        *)
(* BEAL_PCI_CTX_ISO_ATT and BEAL_PCI_CTX_ATT_SWAP (from                      *)
(* BEAL_CONE_ENV_PROD).                                                      *)
(* ------------------------------------------------------------------------- *)

let BEAL_PCI_BIJ_PROD_LEFT = prove
 (`!e D C Y. BIJ e D C
             ==> BIJ (\p. ixpair (e (ixfst p)) (ixsnd p))
                     (ixprod D Y) (ixprod C Y)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[BIJ; INJ; SURJ] THEN STRIP_TAC THEN
  REWRITE_TAC[IMP_CONJ; RIGHT_FORALL_IMP_THM] THEN
  REWRITE_TAC[TR_BASIC_FORALL_IN_IXPROD; TR_BASIC_EXISTS_IN_IXPROD;
              TR_BASIC_IXPAIR; TR_BASIC_IXPAIR_IN_IXPROD] THEN
  ASM_MESON_TAC[]);;

let BEAL_PCI_BIJ_SWAP3 = prove
 (`!A P Q. BIJ beal_pci_swap3 (ixprod (ixprod A Q) P) (ixprod (ixprod A P) Q)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[BIJ; INJ; SURJ; beal_pci_swap3; IMP_CONJ;
    RIGHT_FORALL_IMP_THM] THEN
  REWRITE_TAC[TR_BASIC_FORALL_IN_IXPROD; TR_BASIC_EXISTS_IN_IXPROD;
              TR_BASIC_IXPAIR; TR_BASIC_IXPAIR_IN_IXPROD] THEN
  REWRITE_TAC[IMP_CONJ; RIGHT_FORALL_IMP_THM; RIGHT_EXISTS_AND_THM] THEN
  REWRITE_TAC[TR_BASIC_FORALL_IN_IXPROD; TR_BASIC_EXISTS_IN_IXPROD;
              TR_BASIC_IXPAIR] THEN
  SMT_TAC[]);;

let BEAL_PCI_ENV_IS_ISO_PROD_LEFT = prove
 (`!A' A B e.
        beal_cone_env_is_iso A' A e
        ==> beal_cone_env_is_iso (beal_cone_env_prod A' B)
                                 (beal_cone_env_prod A B)
                                 (\p. ixpair (e (ixfst p)) (ixsnd p))`,
  ASM_SIMP_TAC[beal_cone_env_is_iso; BEAL_CONE_ENV_PROD; BEAL_PCI_BIJ_PROD_LEFT; IMP_CONJ;
    RIGHT_FORALL_IMP_THM; TR_BASIC_FORALL_IN_IXPROD; TR_BASIC_IXPAIR]);;

let BEAL_PCI_ENV_IS_ISO_SWAP3 = prove
 (`!A P Q.
        beal_cone_env_is_iso
          (beal_cone_env_prod (beal_cone_env_prod A Q) P)
          (beal_cone_env_prod (beal_cone_env_prod A P) Q) beal_pci_swap3`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[beal_cone_env_is_iso; BEAL_CONE_ENV_PROD; BEAL_PCI_BIJ_SWAP3; IMP_CONJ;
    RIGHT_FORALL_IMP_THM] THEN
  REWRITE_TAC[TR_BASIC_FORALL_IN_IXPROD] THEN
  REWRITE_TAC[IMP_CONJ; RIGHT_FORALL_IMP_THM] THEN
  REWRITE_TAC[TR_BASIC_FORALL_IN_IXPROD; TR_BASIC_IXPAIR; beal_pci_swap3;
              BEAL_CONE_ENV_PROD] THEN
  MESON_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* An isomorphism of contexts gives one of the attached contexts (uses       *)
(* BEAL_CONE_BODY_COMAP_ADD, _COMAP_COMAP, _COMAP).                          *)
(* ------------------------------------------------------------------------- *)

let BEAL_PCI_CTX_ISO_ATT = prove
 (`!(u:(I)net) (L:I->beal_pm) X G H P x e.
        beal_pc_series (u,L) /\ beal_pci_ctx u L G /\ beal_pci_ctx u L H /\
        beal_pci_raw u L X P /\
        (!i c. c IN beal_pci_ctx_car G i ==> x i c IN group_carrier (X i)) /\
        beal_pci_ctx_iso u L G H e
        ==> beal_pci_ctx_iso u L (beal_pci_ctx_att L X G P x)
              (beal_pci_ctx_att L X H P (\i d. x i (e i d)))
              (\i p. ixpair (e i (ixfst p)) (ixsnd p))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_X_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [beal_pci_ctx_iso]) THEN
  SUBGOAL_THEN
   `!i d. d IN beal_pci_ctx_car (H:beal_pci_ctx) i
          ==> (e:I->idx->idx) i d IN beal_pci_ctx_car (G:beal_pci_ctx) i`
  ASSUME_TAC THENL
   [RULE_ASSUM_TAC(REWRITE_RULE[BIJ; INJ]) THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  MP_TAC(SPEC_ALL BEAL_PCI_CTX_ATT) THEN
  STRIP_TAC THEN
  ASM_SIMP_TAC[beal_pci_ctx_iso; BEAL_PCI_CTX_ATT] THEN REPEAT CONJ_TAC THENL
   [ASM_SIMP_TAC[BEAL_PCI_BIJ_PROD_LEFT; ETA_AX];
    BEAL_PCI_EVENTUALLY_TAC THEN ASM_SIMP_TAC[beal_pci_ctx_att; beal_pci_ctx_env;
      BEAL_PCI_ENV_IS_ISO_PROD_LEFT; ETA_AX];
    BEAL_PCI_EVENTUALLY_TAC THEN X_GEN_TAC `i:I` THEN STRIP_TAC THEN
    REWRITE_TAC[beal_pci_ctx_att; beal_pci_ctx_body] THEN
    REWRITE_TAC[GSYM beal_pci_ctx_body] THEN ASM_REWRITE_TAC[] THEN
    RULE_ASSUM_TAC(REWRITE_RULE[BEAL_PC_SERIES_PAIR; beal_pci_ctx; beal_pci_raw]) THEN
    ASM_SIMP_TAC[TR_BASIC_FORALL_IN_IXPROD; TR_BASIC_IXPAIR; TR_BASIC_IXPAIR_IN_IXPROD;
      BEAL_CONE_BODY_COMAP_ADD; BEAL_CONE_BODY_COMAP_COMAP; BEAL_CONE_BODY_COMAP]]);;

(* ------------------------------------------------------------------------- *)
(* Attaching two probes in either order gives isomorphic contexts; the       *)
(* identity of bodies at one index is BEAL_PCI_ATT_SWAP_BODY (uses           *)
(* BEAL_CONE_BODY_COMAP_ADD, _COMAP_COMAP, _COMAP, _ADD, _ADD_ASSOC,         *)
(* _ADD_SYM).                                                                *)
(* ------------------------------------------------------------------------- *)

let BEAL_PCI_CTX_ATT_BODY = prove
 (`!(L:I->beal_pm) X K P w i.
        beal_pci_ctx_body (beal_pci_ctx_att L X K P w) i =
        beal_cone_body_add (L i)
          (ixprod (beal_pci_ctx_car K i) (beal_pci_raw_car P i))
          (beal_cone_body_comap (L i) (beal_pci_ctx_car K i)
             (ixprod (beal_pci_ctx_car K i) (beal_pci_raw_car P i))
             (beal_pci_ctx_body K i) ixfst)
          (beal_cone_body_comap (L i)
             (ixprod (group_carrier (X i)) (beal_pci_raw_car P i))
             (ixprod (beal_pci_ctx_car K i) (beal_pci_raw_car P i))
             (beal_pci_raw_body P i)
             (\p. ixpair (w i (ixfst p)) (ixsnd p)))`,
  REWRITE_TAC[beal_pci_ctx_att; beal_pci_ctx_body]);;

let BEAL_PCI_ATT_SWAP_BODY = prove
 (`!(M:beal_pm) C PY QY XX YY bG bP bQ (x:idx->idx) (z:idx->idx).
     beal_cone_price_model M /\ beal_cone_body M C bG /\
     beal_cone_body M (ixprod XX PY) bP /\
     beal_cone_body M (ixprod YY QY) bQ /\
     (!c. c IN C ==> x c IN XX) /\ (!c. c IN C ==> z c IN YY)
     ==> beal_cone_body_add M (ixprod (ixprod C QY) PY)
           (beal_cone_body_comap M (ixprod C QY) (ixprod (ixprod C QY) PY)
              (beal_cone_body_add M (ixprod C QY)
                 (beal_cone_body_comap M C (ixprod C QY) bG ixfst)
                 (beal_cone_body_comap M (ixprod YY QY) (ixprod C QY) bQ
                    (\p. ixpair (z (ixfst p)) (ixsnd p))))
              ixfst)
           (beal_cone_body_comap M (ixprod XX PY) (ixprod (ixprod C QY) PY) bP
              (\p. ixpair (x (ixfst (ixfst p))) (ixsnd p))) =
         beal_cone_body_comap M (ixprod (ixprod C PY) QY)
           (ixprod (ixprod C QY) PY)
           (beal_cone_body_add M (ixprod (ixprod C PY) QY)
              (beal_cone_body_comap M (ixprod C PY) (ixprod (ixprod C PY) QY)
                 (beal_cone_body_add M (ixprod C PY)
                    (beal_cone_body_comap M C (ixprod C PY) bG ixfst)
                    (beal_cone_body_comap M (ixprod XX PY) (ixprod C PY) bP
                       (\p. ixpair (x (ixfst p)) (ixsnd p))))
                 ixfst)
              (beal_cone_body_comap M (ixprod YY QY) (ixprod (ixprod C PY) QY)
                 bQ (\p. ixpair (z (ixfst (ixfst p))) (ixsnd p))))
           beal_pci_swap3`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `(!y. y IN ixprod (ixprod C PY) QY ==> ixfst y IN ixprod C PY) /\
    (!y. y IN ixprod C PY ==> ixfst y IN C) /\
    (!y. y IN ixprod C PY
         ==> ixpair ((x:idx->idx) (ixfst y)) (ixsnd y) IN ixprod XX PY) /\
    (!y. y IN ixprod (ixprod C PY) QY
         ==> ixpair ((z:idx->idx) (ixfst (ixfst y))) (ixsnd y) IN
             ixprod YY QY) /\
    (!y. y IN ixprod (ixprod C QY) PY
         ==> beal_pci_swap3 y IN ixprod (ixprod C PY) QY) /\
    (!y. y IN ixprod (ixprod C QY) PY ==> ixfst y IN ixprod C QY) /\
    (!y. y IN ixprod C QY ==> ixfst y IN C) /\
    (!y. y IN ixprod C QY
         ==> ixpair (z (ixfst y)) (ixsnd y) IN ixprod YY QY) /\
    (!y. y IN ixprod (ixprod C QY) PY
         ==> ixpair (x (ixfst (ixfst y))) (ixsnd y) IN ixprod XX PY)`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[beal_pci_swap3; TR_BASIC_FORALL_IN_IXPROD; IMP_CONJ; RIGHT_FORALL_IMP_THM;
      TR_BASIC_IXPAIR; TR_BASIC_IXPAIR_IN_IXPROD];
    ALL_TAC] THEN
  ASM_SIMP_TAC[BEAL_CONE_BODY_COMAP_ADD; BEAL_CONE_BODY_COMAP_COMAP;
               BEAL_CONE_BODY_COMAP] THEN
  SUBGOAL_THEN
   `beal_cone_body (M:beal_pm) (ixprod (ixprod C PY) QY)
      (beal_cone_body_comap M C (ixprod (ixprod C PY) QY) bG
         (\z. ixfst (ixfst z))) /\
    beal_cone_body M (ixprod (ixprod C PY) QY)
      (beal_cone_body_comap M (ixprod XX PY) (ixprod (ixprod C PY) QY) bP
         (\w. ixpair ((x:idx->idx) (ixfst (ixfst w))) (ixsnd (ixfst w)))) /\
    beal_cone_body M (ixprod (ixprod C PY) QY)
      (beal_cone_body_comap M (ixprod YY QY) (ixprod (ixprod C PY) QY) bQ
         (\p. ixpair ((z:idx->idx) (ixfst (ixfst p))) (ixsnd p))) /\
    beal_cone_body M (ixprod (ixprod C QY) PY)
      (beal_cone_body_comap M C (ixprod (ixprod C QY) PY) bG
         (\z. ixfst (ixfst z))) /\
    beal_cone_body M (ixprod (ixprod C QY) PY)
      (beal_cone_body_comap M (ixprod YY QY) (ixprod (ixprod C QY) PY) bQ
         (\w. ixpair (z (ixfst (ixfst w))) (ixsnd (ixfst w)))) /\
    beal_cone_body M (ixprod (ixprod C QY) PY)
      (beal_cone_body_comap M (ixprod XX PY) (ixprod (ixprod C QY) PY) bP
         (\p. ixpair (x (ixfst (ixfst p))) (ixsnd p)))`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[BEAL_CONE_BODY_COMAP];
    ALL_TAC] THEN
  ASM_SIMP_TAC[BEAL_CONE_BODY_COMAP_ADD; BEAL_CONE_BODY_COMAP_COMAP; BEAL_CONE_BODY_ADD;
    beal_pci_swap3; TR_BASIC_IXPAIR] THEN
  ASM_SMT_TAC[BEAL_CONE_BODY_ADD_ASSOC; BEAL_CONE_BODY_ADD_SYM]);;

let BEAL_PCI_CTX_ATT_SWAP = prove
 (`!(u:(I)net) (L:I->beal_pm) X Y G P Q x z.
        beal_pc_series (u,L) /\ beal_pci_ctx u L G /\
        beal_pci_raw u L X P /\ beal_pci_raw u L Y Q /\
        (!i c. c IN beal_pci_ctx_car G i ==> x i c IN group_carrier (X i)) /\
        (!i c. c IN beal_pci_ctx_car G i ==> z i c IN group_carrier (Y i))
        ==> beal_pci_ctx_iso u L
              (beal_pci_ctx_att L Y (beal_pci_ctx_att L X G P x) Q
                 (\i p. z i (ixfst p)))
              (beal_pci_ctx_att L X (beal_pci_ctx_att L Y G Q z) P
                 (\i p. x i (ixfst p)))
              (\i. beal_pci_swap3)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPEC_ALL BEAL_PCI_CTX_ATT) THEN
  MP_TAC(ISPECL
   [`u:(I)net`; `L:I->beal_pm`; `Y:I->(idx)group`; `G:beal_pci_ctx`;
    `Q:beal_pci_raw`; `z:I->idx->idx`] BEAL_PCI_CTX_ATT) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`u:(I)net`; `L:I->beal_pm`; `Y:I->(idx)group`;
    `beal_pci_ctx_att (L:I->beal_pm) X G P x`;
    `Q:beal_pci_raw`; `\i p. (z:I->idx->idx) i (ixfst p)`] BEAL_PCI_CTX_ATT) THEN
  STRIP_TAC THEN
  ASM_SIMP_TAC[beal_pci_ctx_iso; BEAL_PCI_BIJ_SWAP3; BEAL_PCI_CTX_ATT;
    TR_BASIC_FORALL_IN_IXPROD; TR_BASIC_IXPAIR] THEN CONJ_TAC THENL
   [MATCH_MP_TAC ALWAYS_EVENTUALLY THEN
    REWRITE_TAC[beal_pci_ctx_att; beal_pci_ctx_env; BEAL_PCI_ENV_IS_ISO_SWAP3];
    ALL_TAC] THEN
  MATCH_MP_TAC ALWAYS_EVENTUALLY THEN X_GEN_TAC `i:I` THEN
  ASM_REWRITE_TAC[BEAL_PCI_CTX_ATT_BODY] THEN
  MATCH_MP_TAC BEAL_PCI_ATT_SWAP_BODY THEN
  RULE_ASSUM_TAC(REWRITE_RULE[BEAL_PC_SERIES_PAIR; beal_pci_ctx; beal_pci_raw]) THEN
  ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Shifts of raw probes; extension, congruence and isomorphism of            *)
(* attachments; shifts and increments.                                       *)
(* ------------------------------------------------------------------------- *)

let BEAL_PCI_RAW_SHIFT_ZERO = prove
 (`!(u:(I)net) (L:I->beal_pm) X P.
        beal_pc_series (u,L) /\ beal_pci_raw u L X P
        ==> beal_pci_raw_shift L X P (\i. vec 0) = P`,
  ASM_SIMP_TAC[BEAL_PC_SERIES_PAIR; beal_pci_raw; beal_pci_raw_shift;
    BEAL_CONE_BODY_SHIFT_ZERO; ETA_AX; beal_pci_raw_grp; beal_pci_raw_env;
    beal_pci_raw_body]);;

let BEAL_PCI_RAW_SHIFT_SHIFT = prove
 (`!(u:(I)net) (L:I->beal_pm) X P s t.
        beal_pc_series (u,L) /\ beal_pci_raw u L X P
        ==> beal_pci_raw_shift L X (beal_pci_raw_shift L X P s) t =
            beal_pci_raw_shift L X P (\i. s i + t i)`,
  ASM_SIMP_TAC[BEAL_PC_SERIES_PAIR; beal_pci_raw; beal_pci_raw_shift; beal_pci_raw_grp;
    beal_pci_raw_env; beal_pci_raw_body; beal_pci_raw_car; BEAL_CONE_BODY_SHIFT_SHIFT]);;

let BEAL_PCI_RAW_SEED_SHIFT = prove
 (`!(u:(I)net) (L:I->beal_pm) X P s.
        beal_pc_series (u,L) /\ beal_pci_raw u L X P
        ==> beal_pci_raw_seed L X (beal_pci_raw_shift L X P s) =
            beal_pci_ctx_shift L (beal_pci_raw_seed L X P) s`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN BEAL_PCI_FACTS_TAC THEN
  ASM_SIMP_TAC[BEAL_PCI_CTX_EQ; BEAL_PCI_RAW_SEED_CLAUSES;
                  BEAL_PCI_CTX_SHIFT_CLAUSES; BEAL_PCI_RAW_SHIFT_CLAUSES;
                    BEAL_PCI_RAW_SEED] THEN
  ABS_TAC THEN MATCH_MP_TAC BEAL_CONE_BODY_COMAP_SHIFT THEN
  ASM_SIMP_TAC[] THEN BEAL_PC_TYPING_TAC[]);;

(* The product of a local map with the identity is local (for                *)
(* BEAL_PCI_CTX_EXT_ATT)                                                     *)
let BEAL_PCI_ENV_LOCAL_PROD_LEFT = prove
 (`!A' A B e.
        beal_cone_env_local A' A e
        ==> beal_cone_env_local (beal_cone_env_prod A' B)
                                (beal_cone_env_prod A B)
                                (\p. ixpair (e (ixfst p)) (ixsnd p))`,
  ASM_SMT_TAC[beal_cone_env_local; BEAL_CONE_ENV_REL_IN; BEAL_CONE_ENV_PROD;
    TR_BASIC_IN_IXPROD; TR_BASIC_IXPAIR]);;

let BEAL_PCI_CTX_EXT_ATT = prove
 (`!(u:(I)net) (L:I->beal_pm) X G H P x f.
        beal_pc_series (u,L) /\ beal_pci_ctx u L G /\ beal_pci_ctx u L H /\
        beal_pci_raw u L X P /\
        (!i c. c IN beal_pci_ctx_car G i ==> x i c IN group_carrier (X i)) /\
        beal_pci_ctx_ext u L G H f
        ==> beal_pci_ctx_ext u L (beal_pci_ctx_att L X G P x)
              (beal_pci_ctx_att L X H P (\i d. x i (f i d)))
              (\i p. ixpair (f i (ixfst p)) (ixsnd p))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN BEAL_PCI_FACTS_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [beal_pci_ctx_ext]) THEN
  MP_TAC(SPEC_ALL BEAL_PCI_CTX_ATT) THEN
  STRIP_TAC THEN
  ASM_SIMP_TAC[beal_pci_ctx_ext; beal_pci_ctx_local;
                  BEAL_PCI_CTX_ATT_CLAUSES; BEAL_PCI_CTX_ATT] THEN
  REPEAT CONJ_TAC THENL
   [BEAL_PC_TYPING_TAC[];
    RULE_ASSUM_TAC(REWRITE_RULE[beal_pci_ctx_local]) THEN
    BEAL_PCI_EVENTUALLY_TAC THEN ASM_SMT_TAC[BEAL_PCI_ENV_LOCAL_PROD_LEFT];
    BEAL_PCI_EVENTUALLY_TAC THEN X_GEN_TAC `i:I` THEN
    DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
    FIRST_X_ASSUM(X_CHOOSE_THEN `b':beal_body` STRIP_ASSUME_TAC) THEN
    EXISTS_TAC
     `beal_cone_body_comap ((L:I->beal_pm) i)
        (beal_pci_ctx_car (H:beal_pci_ctx) i)
        (ixprod (beal_pci_ctx_car H i) (beal_pci_raw_car (P:beal_pci_raw) i))
        b' ixfst` THEN
    CONJ_TAC THENL [BEAL_PC_TYPING_TAC[]; ALL_TAC] THEN
    FIRST_X_ASSUM SUBST1_TAC THEN
    BEAL_PC_BODY_TAC[]]);;

(* Congruence (equality of maps is agreement on the carrier) *)
let BEAL_PCI_CTX_INC_CONGR = prove
 (`!(u:(I)net) (L:I->beal_pm) X G P x x'.
        eventually (\i. !c. c IN beal_pci_ctx_car G i ==> x i c = x' i c) u
        ==> beal_asym_eq u (beal_pci_ctx_inc L X G P x)
                           (beal_pci_ctx_inc L X G P x')`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `beal_asym_eq (u:(I)net)
      (beal_pci_ctx_price (L:I->beal_pm)
         (beal_pci_ctx_att L X (G:beal_pci_ctx) (P:beal_pci_raw) x))
      (beal_pci_ctx_price L (beal_pci_ctx_att L X G P x'))`
  MP_TAC THENL
   [MATCH_MP_TAC BEAL_PCI_CTX_PRICE_CONGR THEN CONJ_TAC THENL
     [REWRITE_TAC[beal_pci_ctx_att; beal_pci_ctx_env]; ALL_TAC] THEN
    BEAL_PCI_EVENTUALLY_TAC THEN X_GEN_TAC `i:I` THEN DISCH_TAC THEN
    REWRITE_TAC[beal_pci_ctx_att; beal_pci_ctx_body] THEN AP_TERM_TAC THEN
    MATCH_MP_TAC BEAL_CONE_BODY_COMAP_CONGR THEN
    ASM_SIMP_TAC[TR_BASIC_FORALL_IN_IXPROD; TR_BASIC_IXPAIR];
    REWRITE_TAC[beal_pci_ctx_inc] THEN
    DISCH_THEN(fun th -> BEAL_ASYM_ARITH_TAC[th])]);;

let BEAL_PCI_CTX_SUPPLIES_INC = prove
 (`!(u:(I)net) (L:I->beal_pm) X G P x.
        beal_pc_series (u,L) /\ beal_pci_ctx u L G /\ beal_pci_raw u L X P /\
        (!i c. c IN beal_pci_ctx_car G i ==> x i c IN group_carrier (X i)) /\
        beal_pci_ctx_supplies u L X G P x
        ==> beal_asym_eq u (beal_pci_ctx_inc L X G P x) (\i. &0)`,
  REPEAT STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`G:beal_pci_ctx`; `\(i:I) (x:idx). x`] o
    GEN_REWRITE_RULE I [beal_pci_ctx_supplies]) THEN
  ASM_SIMP_TAC[BEAL_PCI_CTX_EXT_REFL; ETA_AX]);;

(* Congruence (equality of maps is agreement on the carrier) *)
let BEAL_PCI_CTX_SUPPLIES_CONGR = prove
 (`!(u:(I)net) (L:I->beal_pm) X G P x x'.
        beal_pci_ctx_supplies u L X G P x /\
        eventually (\i. !c. c IN beal_pci_ctx_car G i ==> x i c = x' i c) u
        ==> beal_pci_ctx_supplies u L X G P x'`,
  REPEAT GEN_TAC THEN REWRITE_TAC[beal_pci_ctx_supplies] THEN STRIP_TAC THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`H:beal_pci_ctx`; `f:I->idx->idx`]) THEN
  ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC(REWRITE_RULE[IMP_CONJ] BEAL_ASYM_EQ_TRANS) THEN
  MATCH_MP_TAC BEAL_PCI_CTX_INC_CONGR THEN
  FIRST_X_ASSUM(ASSUME_TAC o CONJUNCT1 o
    GEN_REWRITE_RULE I [beal_pci_ctx_ext]) THEN
  BEAL_PCI_EVENTUALLY_TAC THEN ASM_MESON_TAC[]);;

let BEAL_PCI_CTX_OCCURS_EXT = prove
 (`!(u:(I)net) (L:I->beal_pm) X G H P x f.
        beal_pc_series (u,L) /\ beal_pci_ctx u L G /\ beal_pci_ctx u L H /\
        beal_pci_raw u L X P /\
        (!i c. c IN beal_pci_ctx_car G i ==> x i c IN group_carrier (X i)) /\
        beal_pci_ctx_occurs u L X G P x /\ beal_pci_ctx_ext u L G H f
        ==> beal_pci_ctx_occurs u L X H P (\i d. x i (f i d))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN BEAL_PCI_FACTS_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [beal_pci_ctx_ext]) THEN
  FIRST_X_ASSUM(X_CHOOSE_THEN `y:I->idx->idx` STRIP_ASSUME_TAC o
    GEN_REWRITE_RULE I [beal_pci_ctx_occurs]) THEN
  REWRITE_TAC[beal_pci_ctx_occurs] THEN
  EXISTS_TAC `\(i:I) (d:idx). (y:I->idx->idx) i ((f:I->idx->idx) i d)` THEN
  REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [ASM_SIMP_TAC[];
    ASM_SMT_TAC[BEAL_PCI_CTX_LOCAL_EXT];
    MP_TAC(ISPECL
     [`u:(I)net`; `L:I->beal_pm`; `G:beal_pci_ctx`; `H:beal_pci_ctx`;
      `\i. beal_cone_body_comap ((L:I->beal_pm) i)
             (ixprod (group_carrier ((X:I->(idx)group) i))
                     (beal_pci_raw_car (P:beal_pci_raw) i))
             (beal_pci_ctx_car (G:beal_pci_ctx) i) (beal_pci_raw_body P i)
             (\c. ixpair ((x:I->idx->idx) i c) ((y:I->idx->idx) i c))`;
      `f:I->idx->idx`] BEAL_PCI_CTX_FREE_EXT) THEN
    ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
     [GEN_TAC THEN BEAL_PC_TYPING_TAC[]; ALL_TAC] THEN
    MATCH_MP_TAC EQ_IMP THEN AP_TERM_TAC THEN ABS_TAC THEN
    BEAL_PC_BODY_TAC[]]);;

let BEAL_PCI_CTX_ISO_SUPPLIES = prove
 (`!(u:(I)net) (L:I->beal_pm) X G H P x e.
        beal_pc_series (u,L) /\ beal_pci_ctx u L G /\ beal_pci_ctx u L H /\
        beal_pci_raw u L X P /\
        (!i c. c IN beal_pci_ctx_car G i ==> x i c IN group_carrier (X i)) /\
        beal_pci_ctx_iso u L G H e
        ==> (beal_pci_ctx_supplies u L X H P (\i d. x i (e i d)) <=>
             beal_pci_ctx_supplies u L X G P x)`,
  REPEAT STRIP_TAC THEN EQ_TAC THEN DISCH_TAC THENL
   [MP_TAC(ISPECL
     [`u:(I)net`; `L:I->beal_pm`; `X:I->(idx)group`; `H:beal_pci_ctx`;
      `G:beal_pci_ctx`; `P:beal_pci_raw`;
      `\(i:I) (d:idx). (x:I->idx->idx) i ((e:I->idx->idx) i d)`;
      `\i. beal_pci_inv (beal_pci_ctx_car (H:beal_pci_ctx) i)
                        ((e:I->idx->idx) i)`] BEAL_PCI_CTX_SUPPLIES_EXT) THEN
    ASM_SMT_TAC[BEAL_PCI_CTX_SUPPLIES_CONGR; ALWAYS_EVENTUALLY; BEAL_PCI_INV;
      beal_pci_ctx_iso; BEAL_PCI_CTX_ISO_EXT; BEAL_PCI_CTX_ISO_SYMM];
    ASM_SMT_TAC[BEAL_PCI_CTX_ISO_EXT; BEAL_PCI_CTX_SUPPLIES_EXT]]);;

let BEAL_PCI_CTX_PROD_ATT_LEFT = prove
 (`!(u:(I)net) (L:I->beal_pm) X G H P x.
        beal_pc_series (u,L) /\ beal_pci_ctx u L G /\ beal_pci_ctx u L H /\
        beal_pci_raw u L X P /\
        (!i c. c IN beal_pci_ctx_car G i ==> x i c IN group_carrier (X i))
        ==> beal_pci_ctx_iso u L
              (beal_pci_ctx_prod L (beal_pci_ctx_att L X G P x) H)
              (beal_pci_ctx_att L X (beal_pci_ctx_prod L G H) P
                 (\i p. x i (ixfst p)))
              (\i. beal_pci_swap3)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN BEAL_PCI_FACTS_TAC THEN
  MP_TAC(ISPECL
   [`u:(I)net`; `L:I->beal_pm`; `X:I->(idx)group`;
    `beal_pci_ctx_prod (L:I->beal_pm) G H`; `P:beal_pci_raw`;
    `\(i:I) p. (x:I->idx->idx) i (ixfst p)`] BEAL_PCI_CTX_ATT) THEN
  ASM_SIMP_TAC[BEAL_PCI_CTX_PROD_CLAUSES; BEAL_PCI_CTX_PROD; BEAL_PCI_CTX_ATT] THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[TR_BASIC_FORALL_IN_IXPROD; TR_BASIC_IXPAIR];
    STRIP_TAC] THEN
  ASM_SIMP_TAC[beal_pci_ctx_iso; BEAL_PCI_CTX_PROD_CLAUSES;
                  BEAL_PCI_CTX_ATT_CLAUSES; BEAL_PCI_BIJ_SWAP3;
                  BEAL_PCI_ENV_IS_ISO_SWAP3; EVENTUALLY_TRUE; BEAL_PCI_CTX_ATT] THEN
  MATCH_MP_TAC ALWAYS_EVENTUALLY THEN X_GEN_TAC `i:I` THEN REWRITE_TAC[] THEN
  BEAL_PC_BODY_TAC[beal_pci_swap3]);;

(* The reassociation on codes is a bijection and an isomorphism of the       *)
(* product environments (for BEAL_PCI_CTX_PROD_ATT_RIGHT)                    *)
let BEAL_PCI_BIJ_PROD_ASSOC = prove
 (`!A B C. BIJ (\p. ixpair (ixfst (ixfst p))
                           (ixpair (ixsnd (ixfst p)) (ixsnd p)))
               (ixprod (ixprod A B) C) (ixprod A (ixprod B C))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[BIJ; INJ; SURJ; IMP_CONJ; RIGHT_FORALL_IMP_THM] THEN
  REWRITE_TAC[TR_BASIC_FORALL_IN_IXPROD; TR_BASIC_EXISTS_IN_IXPROD;
              TR_BASIC_IXPAIR; TR_BASIC_IXPAIR_IN_IXPROD] THEN
  REWRITE_TAC[IMP_CONJ; RIGHT_FORALL_IMP_THM; RIGHT_EXISTS_AND_THM] THEN
  REWRITE_TAC[TR_BASIC_FORALL_IN_IXPROD; TR_BASIC_EXISTS_IN_IXPROD;
              TR_BASIC_IXPAIR] THEN
  SMT_TAC[]);;

let BEAL_PCI_ENV_IS_ISO_PROD_ASSOC = prove
 (`!A B C.
        beal_cone_env_is_iso
          (beal_cone_env_prod (beal_cone_env_prod A B) C)
          (beal_cone_env_prod A (beal_cone_env_prod B C))
          (\p. ixpair (ixfst (ixfst p)) (ixpair (ixsnd (ixfst p)) (ixsnd p)))`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[beal_cone_env_is_iso; BEAL_CONE_ENV_PROD; BEAL_PCI_BIJ_PROD_ASSOC; IMP_CONJ;
    RIGHT_FORALL_IMP_THM] THEN
  REWRITE_TAC[TR_BASIC_FORALL_IN_IXPROD] THEN
  REWRITE_TAC[IMP_CONJ; RIGHT_FORALL_IMP_THM] THEN
  REWRITE_TAC[TR_BASIC_FORALL_IN_IXPROD; TR_BASIC_IXPAIR;
              BEAL_CONE_ENV_PROD] THEN
  MESON_TAC[]);;

(* The reassociation is the map on codes below *)
let BEAL_PCI_CTX_PROD_ATT_RIGHT = prove
 (`!(u:(I)net) (L:I->beal_pm) X G H P x.
        beal_pc_series (u,L) /\ beal_pci_ctx u L G /\ beal_pci_ctx u L H /\
        beal_pci_raw u L X P /\
        (!i d. d IN beal_pci_ctx_car H i ==> x i d IN group_carrier (X i))
        ==> beal_pci_ctx_iso u L
              (beal_pci_ctx_prod L G (beal_pci_ctx_att L X H P x))
              (beal_pci_ctx_att L X (beal_pci_ctx_prod L G H) P
                 (\i p. x i (ixsnd p)))
              (\i p. ixpair (ixfst (ixfst p))
                            (ixpair (ixsnd (ixfst p)) (ixsnd p)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN BEAL_PCI_FACTS_TAC THEN
  MP_TAC(ISPECL
   [`u:(I)net`; `L:I->beal_pm`; `X:I->(idx)group`;
    `beal_pci_ctx_prod (L:I->beal_pm) G H`; `P:beal_pci_raw`;
    `\(i:I) p. (x:I->idx->idx) i (ixsnd p)`] BEAL_PCI_CTX_ATT) THEN
  ASM_SIMP_TAC[BEAL_PCI_CTX_PROD_CLAUSES; BEAL_PCI_CTX_PROD; BEAL_PCI_CTX_ATT] THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[TR_BASIC_FORALL_IN_IXPROD; TR_BASIC_IXPAIR];
    STRIP_TAC] THEN
  ASM_SIMP_TAC[beal_pci_ctx_iso; BEAL_PCI_CTX_PROD_CLAUSES;
                  BEAL_PCI_CTX_ATT_CLAUSES; BEAL_PCI_BIJ_PROD_ASSOC;
                  BEAL_PCI_ENV_IS_ISO_PROD_ASSOC; EVENTUALLY_TRUE; BEAL_PCI_CTX_ATT] THEN
  MATCH_MP_TAC ALWAYS_EVENTUALLY THEN X_GEN_TAC `i:I` THEN REWRITE_TAC[] THEN
  BEAL_PC_BODY_TAC[]);;

let BEAL_PCI_CTX_ATT_ZERO = prove
 (`!(u:(I)net) (L:I->beal_pm) X G P.
        beal_pc_series (u,L) /\ beal_pci_ctx u L G /\ beal_pci_raw u L X P
        ==> beal_pci_ctx_att L X G P (\i c. group_id (X i)) =
            beal_pci_ctx_prod L G (beal_pci_raw_seed L X P)`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[BEAL_PC_SERIES_PAIR; beal_pci_raw; beal_pci_additive_env] THEN
  STRIP_TAC THEN
  RULE_ASSUM_TAC(REWRITE_RULE[beal_pci_raw_car; beal_pci_raw_grp]) THEN
  ASM_SIMP_TAC[beal_pci_ctx_att; beal_pci_ctx_prod; beal_pci_raw_seed; beal_pci_ctx_env;
    beal_pci_ctx_body; beal_pci_ctx_car; beal_pci_raw_car; BEAL_CONE_BODY_COMAP_COMAP;
      TR_BASIC_FORALL_IN_IXPROD; TR_BASIC_IXPAIR;
    TR_BASIC_IXPAIR_IN_IXPROD; GROUP_ID]);;

let BEAL_PCI_CTX_SHIFT_ATT = prove
 (`!(u:(I)net) (L:I->beal_pm) X G P x s.
        beal_pc_series (u,L) /\ beal_pci_ctx u L G /\ beal_pci_raw u L X P /\
        (!i c. c IN beal_pci_ctx_car G i ==> x i c IN group_carrier (X i))
        ==> beal_pci_ctx_shift L (beal_pci_ctx_att L X G P x) s =
            beal_pci_ctx_att L X (beal_pci_ctx_shift L G s)
              (beal_pci_raw_shift L X P s) x`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN BEAL_PCI_FACTS_TAC THEN
  ASM_SIMP_TAC[BEAL_PCI_CTX_EQ; BEAL_PCI_CTX_SHIFT_CLAUSES;
                  BEAL_PCI_CTX_ATT_CLAUSES; BEAL_PCI_RAW_SHIFT_CLAUSES;
                    BEAL_PCI_CTX_ATT] THEN
  ABS_TAC THEN
  SUBGOAL_THEN
   `(!y. y IN ixprod (beal_pci_ctx_car (G:beal_pci_ctx) (i:I))
                     (beal_pci_raw_car (P:beal_pci_raw) i)
         ==> ixfst y IN beal_pci_ctx_car G i) /\
    (!y. y IN ixprod (beal_pci_ctx_car G i) (beal_pci_raw_car P i)
         ==> ixpair ((x:I->idx->idx) i (ixfst y)) (ixsnd y) IN
             ixprod (group_carrier ((X:I->(idx)group) i))
                    (beal_pci_raw_car P i))`
  STRIP_ASSUME_TAC THENL [BEAL_PC_TYPING_TAC[]; ALL_TAC] THEN
  ASM_SIMP_TAC[BEAL_CONE_BODY_COMAP_SHIFT; BEAL_CONE_BODY_ADD_SHIFT;
               BEAL_CONE_BODY_COMAP]);;

let BEAL_PCI_CTX_INC_SHIFT = prove
 (`!(u:(I)net) (L:I->beal_pm) X G P x s.
        beal_pc_series (u,L) /\ beal_pci_ctx u L G /\ beal_pci_raw u L X P /\
        (!i c. c IN beal_pci_ctx_car G i ==> x i c IN group_carrier (X i))
        ==> beal_asym_eq u
              (beal_pci_ctx_inc L X (beal_pci_ctx_shift L G s)
                 (beal_pci_raw_shift L X P s) x)
              (beal_pci_ctx_inc L X G P x)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN BEAL_PCI_FACTS_TAC THEN
  ASM_SIMP_TAC[beal_pci_ctx_inc; GSYM BEAL_PCI_CTX_SHIFT_ATT; BEAL_PCI_RAW_SEED_SHIFT] THEN
  MP_TAC(SPEC_ALL BEAL_PCI_CTX_ATT) THEN
  STRIP_TAC THEN
  MP_TAC(ISPECL
   [`u:(I)net`; `L:I->beal_pm`; `beal_pci_ctx_att (L:I->beal_pm) X G P x`;
    `s:I->real^2`] BEAL_PCI_CTX_PRICE_SHIFT) THEN
  MP_TAC(SPEC_ALL BEAL_PCI_CTX_PRICE_SHIFT) THEN
  MP_TAC(ISPECL
   [`u:(I)net`; `L:I->beal_pm`; `beal_pci_raw_seed (L:I->beal_pm) X P`;
    `s:I->real^2`] BEAL_PCI_CTX_PRICE_SHIFT) THEN
  ASM_SIMP_TAC[BEAL_PCI_CTX_ATT_CLAUSES; BEAL_PCI_RAW_SEED_CLAUSES; BEAL_PCI_RAW_SEED] THEN
  SUBGOAL_THEN
   `!i. beal_cone_env_drift
          (beal_cone_env_prod (beal_pci_ctx_env (G:beal_pci_ctx) (i:I))
                              (beal_pci_raw_env (P:beal_pci_raw) i))
          ((s:I->real^2) i) =
        beal_cone_env_drift (beal_pci_ctx_env G i) (s i) +
        beal_cone_env_drift (beal_pci_raw_env P i) (s i)`
   (fun th -> REWRITE_TAC[th]) THENL
   [GEN_TAC THEN ASM_SIMP_TAC[BEAL_PCI_DRIFT_PROD];
    ALL_TAC] THEN
  REPEAT DISCH_TAC THEN
  BEAL_ASYM_ASM_ARITH_TAC[]);;

let BEAL_PCI_CTX_SUPPLIES_SHIFT = prove
 (`!(u:(I)net) (L:I->beal_pm) X G P x s.
        beal_pc_series (u,L) /\ beal_pci_ctx u L G /\ beal_pci_raw u L X P /\
        (!i c. c IN beal_pci_ctx_car G i ==> x i c IN group_carrier (X i))
        ==> (beal_pci_ctx_supplies u L X (beal_pci_ctx_shift L G s)
               (beal_pci_raw_shift L X P s) x <=>
             beal_pci_ctx_supplies u L X G P x)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[beal_pci_ctx_supplies] THEN
  EQ_TAC THEN DISCH_TAC THEN
  REPEAT GEN_TAC THEN STRIP_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o SPECL
     [`beal_pci_ctx_shift (L:I->beal_pm) H s`; `f:I->idx->idx`]) THEN
    ASM_SIMP_TAC[BEAL_PCI_CTX_SHIFT; BEAL_PCI_CTX_EXT_SHIFT] THEN
    MP_TAC(ISPECL
     [`u:(I)net`; `L:I->beal_pm`; `X:I->(idx)group`; `H:beal_pci_ctx`;
      `P:beal_pci_raw`;
      `\(i:I) (d:idx). (x:I->idx->idx) i ((f:I->idx->idx) i d)`;
      `s:I->real^2`] BEAL_PCI_CTX_INC_SHIFT) THEN
    ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
     [ASM_SMT_TAC[beal_pci_ctx_ext];
      REPEAT DISCH_TAC THEN
      BEAL_ASYM_ASM_ARITH_TAC[]];
    ALL_TAC] THEN
  ABBREV_TAC `ms = \i. --((s:I->real^2) i)` THEN
  SUBGOAL_THEN
   `beal_pci_ctx_shift (L:I->beal_pm) (beal_pci_ctx_shift L G s) ms = G /\
    beal_pci_ctx_shift L (beal_pci_ctx_shift L H ms) s = H`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "ms" THEN
    ASM_SIMP_TAC[BEAL_PCI_CTX_SHIFT_SHIFT; VECTOR_ADD_RINV; VECTOR_ADD_LINV;
                 BEAL_PCI_CTX_SHIFT_ZERO];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`u:(I)net`; `L:I->beal_pm`; `beal_pci_ctx_shift (L:I->beal_pm) G s`;
    `H:beal_pci_ctx`; `f:I->idx->idx`; `ms:I->real^2`]
   BEAL_PCI_CTX_EXT_SHIFT) THEN
  ASM_SIMP_TAC[BEAL_PCI_CTX_SHIFT] THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPECL
   [`beal_pci_ctx_shift (L:I->beal_pm) H ms`; `f:I->idx->idx`]) THEN
  ASM_SIMP_TAC[BEAL_PCI_CTX_SHIFT] THEN
  MP_TAC(ISPECL
   [`u:(I)net`; `L:I->beal_pm`; `X:I->(idx)group`;
    `beal_pci_ctx_shift (L:I->beal_pm) H ms`; `P:beal_pci_raw`;
    `\(i:I) (d:idx). (x:I->idx->idx) i ((f:I->idx->idx) i d)`;
    `s:I->real^2`] BEAL_PCI_CTX_INC_SHIFT) THEN
  ASM_SIMP_TAC[BEAL_PCI_CTX_SHIFT; BEAL_PCI_CTX_SHIFT_CLAUSES] THEN
  ANTS_TAC THENL
   [ASM_SMT_TAC[beal_pci_ctx_ext; BEAL_PCI_CTX_SHIFT_CLAUSES];
    REPEAT DISCH_TAC THEN
    BEAL_ASYM_ASM_ARITH_TAC[]]);;

let BEAL_PCI_CTX_OCCURS_SHIFT = prove
 (`!(u:(I)net) (L:I->beal_pm) X G P x s.
        beal_pc_series (u,L) /\ beal_pci_ctx u L G /\ beal_pci_raw u L X P /\
        (!i c. c IN beal_pci_ctx_car G i ==> x i c IN group_carrier (X i))
        ==> (beal_pci_ctx_occurs u L X (beal_pci_ctx_shift L G s)
               (beal_pci_raw_shift L X P s) x <=>
             beal_pci_ctx_occurs u L X G P x)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN BEAL_PCI_FACTS_TAC THEN
  REWRITE_TAC[beal_pci_ctx_occurs; beal_pci_ctx_local;
              BEAL_PCI_CTX_SHIFT_CLAUSES; BEAL_PCI_RAW_SHIFT_CLAUSES] THEN
  AP_TERM_TAC THEN ABS_TAC THEN
  MATCH_MP_TAC(TAUT
   `(a ==> (c <=> c')) ==> (a /\ b /\ c <=> a /\ b /\ c')`) THEN
  DISCH_TAC THEN
  SUBGOAL_THEN
   `!i. beal_cone_body_comap ((L:I->beal_pm) i)
          (ixprod (group_carrier ((X:I->(idx)group) i))
                  (beal_pci_raw_car (P:beal_pci_raw) i))
          (beal_pci_ctx_car (G:beal_pci_ctx) i)
          (beal_cone_body_shift (L i)
             (ixprod (group_carrier (X i)) (beal_pci_raw_car P i))
             (beal_pci_raw_body P i) (s i))
          (\c. ixpair ((x:I->idx->idx) i c) ((y:I->idx->idx) i c)) =
        beal_cone_body_shift (L i) (beal_pci_ctx_car G i)
          (beal_cone_body_comap (L i)
             (ixprod (group_carrier (X i)) (beal_pci_raw_car P i))
             (beal_pci_ctx_car G i) (beal_pci_raw_body P i)
             (\c. ixpair (x i c) (y i c)))
          (s i)`
   (fun th -> REWRITE_TAC[th]) THENL
   [GEN_TAC THEN MATCH_MP_TAC BEAL_CONE_BODY_COMAP_SHIFT THEN
    ASM_REWRITE_TAC[] THEN BEAL_PC_TYPING_TAC[];
    ALL_TAC] THEN
  MATCH_MP_TAC BEAL_PCI_CTX_FREE_SHIFT THEN ASM_REWRITE_TAC[] THEN
  GEN_TAC THEN BEAL_PC_TYPING_TAC[]);;

let BEAL_PCI_CTX_ISO_INC = prove
 (`!(u:(I)net) (L:I->beal_pm) X G H P x e.
        beal_pc_series (u,L) /\ beal_pci_ctx u L G /\ beal_pci_ctx u L H /\
        beal_pci_raw u L X P /\
        (!i c. c IN beal_pci_ctx_car G i ==> x i c IN group_carrier (X i)) /\
        beal_pci_ctx_iso u L G H e
        ==> beal_asym_eq u (beal_pci_ctx_inc L X H P (\i d. x i (e i d)))
                           (beal_pci_ctx_inc L X G P x)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `!i d. d IN beal_pci_ctx_car (H:beal_pci_ctx) i
          ==> (e:I->idx->idx) i d IN beal_pci_ctx_car (G:beal_pci_ctx) i`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[beal_pci_ctx_iso; BIJ; INJ];
    ALL_TAC] THEN
  MP_TAC(SPEC_ALL BEAL_PCI_CTX_ISO_ATT) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o MATCH_MP BEAL_PCI_CTX_ISO_PRICE_OF) THEN
  MP_TAC(SPEC_ALL BEAL_PCI_CTX_ISO_PRICE) THEN
  ASM_SIMP_TAC[BEAL_PCI_CTX_ATT] THEN
  REPEAT DISCH_TAC THEN REWRITE_TAC[beal_pci_ctx_inc] THEN
  BEAL_ASYM_ASM_ARITH_TAC[]);;

let BEAL_PCI_CTX_INC_PROD_LEFT = prove
 (`!(u:(I)net) (L:I->beal_pm) X G H P x.
        beal_pc_series (u,L) /\ beal_pci_ctx u L G /\ beal_pci_ctx u L H /\
        beal_pci_raw u L X P /\
        (!i c. c IN beal_pci_ctx_car G i ==> x i c IN group_carrier (X i))
        ==> beal_asym_eq u
              (beal_pci_ctx_inc L X (beal_pci_ctx_prod L G H) P
                 (\i p. x i (ixfst p)))
              (beal_pci_ctx_inc L X G P x)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPEC_ALL BEAL_PCI_CTX_PROD_ATT_LEFT) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(SPEC_ALL BEAL_PCI_CTX_ATT) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`u:(I)net`; `L:I->beal_pm`; `X:I->(idx)group`;
    `beal_pci_ctx_prod (L:I->beal_pm) G H`; `P:beal_pci_raw`;
    `\(i:I) p. (x:I->idx->idx) i (ixfst p)`] BEAL_PCI_CTX_ATT) THEN
  ASM_SIMP_TAC[BEAL_PCI_CTX_PROD_CLAUSES; BEAL_PCI_CTX_PROD] THEN ANTS_TAC THENL
   [ASM_SIMP_TAC[TR_BASIC_FORALL_IN_IXPROD; TR_BASIC_IXPAIR];
    STRIP_TAC] THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP BEAL_PCI_CTX_ISO_PRICE_OF) THEN
  MP_TAC(ISPECL
   [`u:(I)net`; `L:I->beal_pm`; `beal_pci_ctx_att (L:I->beal_pm) X G P x`;
    `H:beal_pci_ctx`] BEAL_PCI_CTX_PRICE_PROD) THEN
  MP_TAC(SPEC_ALL BEAL_PCI_CTX_PRICE_PROD) THEN
  ASM_SIMP_TAC[BEAL_PCI_CTX_PROD] THEN
  REPEAT DISCH_TAC THEN REWRITE_TAC[beal_pci_ctx_inc] THEN
  BEAL_ASYM_ASM_ARITH_TAC[]);;

let BEAL_PCI_CTX_INC_PROD_RIGHT = prove
 (`!(u:(I)net) (L:I->beal_pm) X G H P x.
        beal_pc_series (u,L) /\ beal_pci_ctx u L G /\ beal_pci_ctx u L H /\
        beal_pci_raw u L X P /\
        (!i d. d IN beal_pci_ctx_car H i ==> x i d IN group_carrier (X i))
        ==> beal_asym_eq u
              (beal_pci_ctx_inc L X (beal_pci_ctx_prod L G H) P
                 (\i p. x i (ixsnd p)))
              (beal_pci_ctx_inc L X H P x)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPEC_ALL BEAL_PCI_CTX_PROD_ATT_RIGHT) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL
   [`u:(I)net`; `L:I->beal_pm`; `X:I->(idx)group`; `H:beal_pci_ctx`;
    `P:beal_pci_raw`; `x:I->idx->idx`] BEAL_PCI_CTX_ATT) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`u:(I)net`; `L:I->beal_pm`; `X:I->(idx)group`;
    `beal_pci_ctx_prod (L:I->beal_pm) G H`; `P:beal_pci_raw`;
    `\(i:I) p. (x:I->idx->idx) i (ixsnd p)`] BEAL_PCI_CTX_ATT) THEN
  ASM_SIMP_TAC[BEAL_PCI_CTX_PROD_CLAUSES; BEAL_PCI_CTX_PROD] THEN ANTS_TAC THENL
   [ASM_SIMP_TAC[TR_BASIC_FORALL_IN_IXPROD; TR_BASIC_IXPAIR];
    STRIP_TAC] THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP BEAL_PCI_CTX_ISO_PRICE_OF) THEN
  MP_TAC(ISPECL
   [`u:(I)net`; `L:I->beal_pm`; `G:beal_pci_ctx`;
    `beal_pci_ctx_att (L:I->beal_pm) X H P x`] BEAL_PCI_CTX_PRICE_PROD) THEN
  MP_TAC(SPEC_ALL BEAL_PCI_CTX_PRICE_PROD) THEN
  ASM_SIMP_TAC[BEAL_PCI_CTX_PROD] THEN
  REPEAT DISCH_TAC THEN REWRITE_TAC[beal_pci_ctx_inc] THEN
  BEAL_ASYM_ASM_ARITH_TAC[]);;

let BEAL_PCI_CTX_INC_ZERO = prove
 (`!(u:(I)net) (L:I->beal_pm) X G P.
        beal_pc_series (u,L) /\ beal_pci_ctx u L G /\ beal_pci_raw u L X P
        ==> beal_asym_eq u
              (beal_pci_ctx_inc L X G P (\i c. group_id (X i))) (\i. &0)`,
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[beal_pci_ctx_inc; BEAL_PCI_CTX_ATT_ZERO] THEN
  MP_TAC(ISPECL
   [`u:(I)net`; `L:I->beal_pm`; `G:beal_pci_ctx`;
    `beal_pci_raw_seed (L:I->beal_pm) X P`] BEAL_PCI_CTX_PRICE_PROD) THEN
  ASM_SIMP_TAC[BEAL_PCI_RAW_SEED] THEN
  DISCH_THEN(fun th -> BEAL_ASYM_ARITH_TAC[th]));;

let BEAL_PCI_CTX_INC_SWAP = prove
 (`!(u:(I)net) (L:I->beal_pm) X Y G P Q x y.
        beal_pc_series (u,L) /\ beal_pci_ctx u L G /\
        beal_pci_raw u L X P /\ beal_pci_raw u L Y Q /\
        (!i c. c IN beal_pci_ctx_car G i ==> x i c IN group_carrier (X i)) /\
        (!i c. c IN beal_pci_ctx_car G i ==> y i c IN group_carrier (Y i))
        ==> beal_asym_eq u
              (\i. beal_pci_ctx_inc L X G P x i +
                   beal_pci_ctx_inc L Y (beal_pci_ctx_att L X G P x) Q
                     (\i p. y i (ixfst p)) i)
              (\i. beal_pci_ctx_inc L Y G Q y i +
                   beal_pci_ctx_inc L X (beal_pci_ctx_att L Y G Q y) P
                     (\i p. x i (ixfst p)) i)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`u:(I)net`; `L:I->beal_pm`; `X:I->(idx)group`; `Y:I->(idx)group`;
    `G:beal_pci_ctx`; `P:beal_pci_raw`; `Q:beal_pci_raw`; `x:I->idx->idx`;
    `y:I->idx->idx`] BEAL_PCI_CTX_ATT_SWAP) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(SPEC_ALL BEAL_PCI_CTX_ATT) THEN
  MP_TAC(ISPECL
   [`u:(I)net`; `L:I->beal_pm`; `Y:I->(idx)group`; `G:beal_pci_ctx`;
    `Q:beal_pci_raw`; `y:I->idx->idx`] BEAL_PCI_CTX_ATT) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`u:(I)net`; `L:I->beal_pm`; `Y:I->(idx)group`;
    `beal_pci_ctx_att (L:I->beal_pm) X G P x`;
    `Q:beal_pci_raw`; `\i p. (y:I->idx->idx) i (ixfst p)`]
   BEAL_PCI_CTX_ATT) THEN
  STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP BEAL_PCI_CTX_ISO_PRICE_OF) THEN
  ASM_SIMP_TAC[beal_pci_ctx_inc; BEAL_PCI_CTX_ATT; TR_BASIC_FORALL_IN_IXPROD;
    TR_BASIC_IXPAIR] THEN
  DISCH_THEN(fun th -> BEAL_ASYM_ARITH_TAC[th]));;

let BEAL_PCI_CTX_SUPPLIES_INC_ATT = prove
 (`!(u:(I)net) (L:I->beal_pm) X Y G P Q x y.
        beal_pc_series (u,L) /\ beal_pci_ctx u L G /\
        beal_pci_raw u L X P /\ beal_pci_raw u L Y Q /\
        (!i c. c IN beal_pci_ctx_car G i ==> x i c IN group_carrier (X i)) /\
        (!i c. c IN beal_pci_ctx_car G i ==> y i c IN group_carrier (Y i)) /\
        beal_pci_ctx_supplies u L X G P x
        ==> beal_asym_eq u
              (beal_pci_ctx_inc L Y (beal_pci_ctx_att L X G P x) Q
                 (\i p. y i (ixfst p)))
              (beal_pci_ctx_inc L Y G Q y)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPEC_ALL BEAL_PCI_CTX_INC_SWAP) THEN
  MP_TAC(SPEC_ALL BEAL_PCI_CTX_SUPPLIES_INC) THEN
  MP_TAC(ISPECL
   [`u:(I)net`; `L:I->beal_pm`; `Y:I->(idx)group`; `G:beal_pci_ctx`;
    `Q:beal_pci_raw`; `y:I->idx->idx`] BEAL_PCI_CTX_ATT) THEN
  STRIP_TAC THEN
  MP_TAC(ISPECL
   [`u:(I)net`; `L:I->beal_pm`; `X:I->(idx)group`; `G:beal_pci_ctx`;
    `beal_pci_ctx_att (L:I->beal_pm) Y G Q y`; `P:beal_pci_raw`;
    `x:I->idx->idx`; `(\i. ixfst):I->idx->idx`]
   BEAL_PCI_CTX_SUPPLIES_EXT) THEN
  ASM_SIMP_TAC[BEAL_PCI_CTX_ATT_EXT] THEN DISCH_TAC THEN
  MP_TAC(ISPECL
   [`u:(I)net`; `L:I->beal_pm`; `X:I->(idx)group`;
    `beal_pci_ctx_att (L:I->beal_pm) Y G Q y`; `P:beal_pci_raw`;
    `\(i:I) p. (x:I->idx->idx) i (ixfst p)`] BEAL_PCI_CTX_SUPPLIES_INC) THEN
  ASM_SIMP_TAC[TR_BASIC_FORALL_IN_IXPROD; TR_BASIC_IXPAIR] THEN
  REPEAT DISCH_TAC THEN
  BEAL_ASYM_ASM_ARITH_TAC[]);;

let BEAL_PCI_CTX_SUPPLIES_ATT = prove
 (`!(u:(I)net) (L:I->beal_pm) X Y G P Q x y.
        beal_pc_series (u,L) /\ beal_pci_ctx u L G /\
        beal_pci_raw u L X P /\ beal_pci_raw u L Y Q /\
        (!i c. c IN beal_pci_ctx_car G i ==> x i c IN group_carrier (X i)) /\
        (!i c. c IN beal_pci_ctx_car G i ==> y i c IN group_carrier (Y i)) /\
        beal_pci_ctx_supplies u L X G P x
        ==> (beal_pci_ctx_supplies u L Y (beal_pci_ctx_att L X G P x) Q
               (\i p. y i (ixfst p)) <=>
             beal_pci_ctx_supplies u L Y G Q y)`,
  REPEAT STRIP_TAC THEN
  EQ_TAC THEN DISCH_TAC THENL
   [ALL_TAC;
    MP_TAC(ISPECL
     [`u:(I)net`; `L:I->beal_pm`; `Y:I->(idx)group`; `G:beal_pci_ctx`;
      `beal_pci_ctx_att (L:I->beal_pm) X G P x`; `Q:beal_pci_raw`;
      `y:I->idx->idx`; `(\i. ixfst):I->idx->idx`]
     BEAL_PCI_CTX_SUPPLIES_EXT) THEN
    ASM_SIMP_TAC[BEAL_PCI_CTX_ATT_EXT; BEAL_PCI_CTX_ATT]] THEN
  REWRITE_TAC[beal_pci_ctx_supplies] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!i d. d IN beal_pci_ctx_car (H:beal_pci_ctx) i
          ==> (f:I->idx->idx) i d IN beal_pci_ctx_car (G:beal_pci_ctx) i`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[beal_pci_ctx_ext];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `beal_asym_eq (u:(I)net)
      (beal_pci_ctx_inc (L:I->beal_pm) Y
         (beal_pci_ctx_att L X H P (\i d. (x:I->idx->idx) i (f i d))) Q
         (\i p. (y:I->idx->idx) i ((f:I->idx->idx) i (ixfst p))))
      (\i. &0)`
  ASSUME_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o SPECL
     [`beal_pci_ctx_att (L:I->beal_pm) X H P
         (\i d. (x:I->idx->idx) i ((f:I->idx->idx) i d))`;
      `\(i:I) p. ixpair ((f:I->idx->idx) i (ixfst p)) (ixsnd p)`] o
      GEN_REWRITE_RULE I [beal_pci_ctx_supplies] o
      check (free_in `Q:beal_pci_raw` o concl)) THEN
    ASM_SIMP_TAC[TR_BASIC_IXPAIR; BEAL_PCI_CTX_EXT_ATT; BEAL_PCI_CTX_ATT];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `beal_asym_eq (u:(I)net)
      (beal_pci_ctx_inc (L:I->beal_pm) Y
         (beal_pci_ctx_att L X H P (\i d. (x:I->idx->idx) i (f i d))) Q
         (\i p. (y:I->idx->idx) i ((f:I->idx->idx) i (ixfst p))))
      (beal_pci_ctx_inc L Y H Q (\i d. y i (f i d)))`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[BEAL_PCI_CTX_SUPPLIES_INC_ATT; BEAL_PCI_CTX_SUPPLIES_EXT];
    ALL_TAC] THEN
  BEAL_ASYM_ASM_ARITH_TAC[]);;

type_invention_error := false;;
