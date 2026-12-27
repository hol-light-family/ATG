(* ========================================================================= *)
(* The probe calculus: the port context and the length of a raw probe and    *)
(* of a probe; reciprocity of ports; the length is strictly monotone.        *)
(*                                                                           *)
(*   beal_pci_port_swap G x z          the swap of two ports (the forward    *)
(*                                     map, on codes)                        *)
(*   beal_pci_raw_port X P si          the port context of a raw probe       *)
(*   beal_pci_raw_len L X P si         the length of a raw probe             *)
(*   beal_pci_probe_len u L si X P     the length of a probe                 *)
(*                                                                           *)
(* The 12 theorems: BEAL_PCI_RAW_TYPED_PORT, _RAW_SUPPLIES_PORT,             *)
(* BEAL_PCI_CTX_PORT_SWAP, _CTX_PORT_MIXED, _CTX_PORT_RECIPROCITY,           *)
(* _CTX_INC_LE_PORT, BEAL_PCI_PROBE_PORT_INC_EQ_ZERO,                        *)
(* _PROBE_LEN_MONO_MK, _PROBE_LEN_MK (from the last),                        *)
(* _PROBE_LEN_STRICT_MONO, and from it _PROBE_LEN_MONO, _PROBE_EQ_OF_LEN.    *)
(*                                                                           *)
(* Typing (3 statements): BEAL_PCI_RAW_PORT_CLAUSES (the components of the   *)
(* port context, an unfolding clause); BEAL_PCI_RAW_PORT: the port of a raw  *)
(* probe is a context, on the products of the carriers of X i and of the     *)
(* raw probe; BEAL_PCI_BIJ_PORT_SWAP: beal_pci_port_swap is a bijection      *)
(* between the coded products. Two lemmas with lower-case names serve the    *)
(* proofs: beal_pci_probe_port_rep (the representative of a probe, with its  *)
(* typing) and beal_pci_probe_port_group_lemma.                              *)
(*                                                                           *)
(* Encoding: the general rules (finite types are finite sets of idx; the     *)
(* series is the two arguments u:(I)net, L:I->beal_pm; maps between          *)
(* families are x:I->idx->idx, meaningful on the carriers; equivalences are  *)
(* maps with BIJ; asymptotic quantities are representatives I->real with     *)
(* beal_asym_eq u, beal_asym_le u) are in the header of                      *)
(* Beal/beal_probe_calculus_raw_probes.ml. The length is a representative    *)
(* I->real: the price of the port context minus the price of the seed.       *)
(* - Typing in the statements: beal_pc_series (u,L); beal_pci_ctx u L G for  *)
(*   the context G; beal_pci_raw u L X p for every raw probe (raw probes are *)
(*   p, q; probes P, Q with beal_pci_probe u L si X P); the map x from the   *)
(*   carriers of G to those of X is typed on the carriers of G at every      *)
(*   index.                                                                  *)
(* - Equations and inequalities between asymptotic values are                *)
(*   beal_asym_eq u, beal_asym_le u; a sum of two such values is taken at    *)
(*   the indices; 0 is \i. &0.                                               *)
(* - The projection of a product to its first factor is \i. ixfst; -x a + b  *)
(*   and x a + b for the components a = ixfst z, b = ixfst (ixsnd z) are     *)
(*   written with group_mul, group_inv of X i.                               *)
(* - BEAL_PCI_RAW_TYPED_PORT has no hypothesis (it holds for every family X  *)
(*   and every triple p: the first factor of the port environment is the     *)
(*   atom of the sector).                                                    *)
(* - BEAL_PCI_CTX_PORT_SWAP: the isomorphism is the predicate                *)
(*   beal_pci_ctx_iso on the two attached contexts with the map              *)
(*   \i. beal_pci_port_swap (X i) (x i); its first conjunct is the           *)
(*   bijection, from BEAL_PCI_BIJ_PORT_SWAP. The map goes from the carriers  *)
(*   of the second context to those of the first.                            *)
(* - BEAL_PCI_PROBE_LEN_STRICT_MONO: P < Q is beal_pci_probe_le P Q /\       *)
(*   ~(P = Q) (the order of probes is antisymmetric); the strict order of    *)
(*   asymptotic values is the negation of beal_asym_le u.                    *)
(*   BEAL_PCI_PROBE_LEN_MONO: monotone is written out.                       *)
(*                                                                           *)
(* Inputs: Beal/beal_probe_calculus_probe_basic.ml. The proofs use           *)
(* BEAL_PCI_CTX_OCCURS_SUPPLIES, BEAL_PCI_CTX_FREE_VALID,                    *)
(* BEAL_PCI_CTX_SUPPLIES_INC_ADD, BEAL_PCI_CTX_INC_PROD_RIGHT,               *)
(* BEAL_PCI_CTX_PRICE_PROD, BEAL_PCI_CTX_INC_LE_INC_ADD,                     *)
(* BEAL_PCI_CTX_INC_NONNEG, BEAL_PCI_PROBE_MK_LE_MK.                         *)
(* Lemmas (5):                                                               *)
(* BEAL_PCI_PORT_GROUP_LEMMA (-a + (a + h) = h on the carrier: the rewrite   *)
(* rule that lets BEAL_PC_BODY_TAC prove the conjunct on the bodies of       *)
(* BEAL_PCI_CTX_PORT_SWAP in one call), BEAL_PCI_PORT_IS_ISO_SWAP (the       *)
(* conjunct on the environments of BEAL_PCI_CTX_PORT_SWAP at one index),     *)
(* BEAL_PCI_PORT_ARITH4 to _ARITH6 (the linear arithmetic of                 *)
(* BEAL_PCI_PROBE_PORT_INC_EQ_ZERO, _PROBE_LEN_MONO_MK,                      *)
(* _PROBE_LEN_STRICT_MONO on variables; alpha-equivalent sequences are       *)
(* different atoms for the arithmetic, so these theorems take their          *)
(* instances with ISPECL or MATCH_MP_TAC; BEAL_PCI_CTX_PORT_MIXED,           *)
(* _CTX_PORT_RECIPROCITY and _CTX_INC_LE_PORT have the step by               *)
(* BEAL_ASYM_CANON_ARITH_TAC, which makes such atoms equal).                 *)
(* Arithmetic priority: real.                                                *)
(* ========================================================================= *)
(* Pruned for this repository: 26 of the 31 theorems of this file are kept.  *)

type_invention_error := false;;
needs "Beal/pbeal_prelude.ml";;
needs "Beal/beal_prelude.ml";;
needs "Beal/beal_probe_calculus_probe_basic.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* (A x (G x V)) x U = (A x (G x U)) x V,                                    *)
(* ((a,(g,v)),w) |-> ((a,(x a + g,w)),v)                                     *)
let beal_pci_port_swap = new_definition
 `beal_pci_port_swap (G:(idx)group) (x:idx->idx) (z:idx) =
    ixpair
      (ixpair (ixfst (ixfst z))
              (ixpair (group_mul G (x (ixfst (ixfst z)))
                                   (ixfst (ixsnd (ixfst z))))
                      (ixsnd z)))
      (ixsnd (ixsnd (ixfst z)))`;;

(* ------------------------------------------------------------------------- *)
(* The port context and the length of a raw probe.                           *)
(* ------------------------------------------------------------------------- *)

(* The port context of the raw probe P at the sector si *)
let beal_pci_raw_port = new_definition
 `beal_pci_raw_port (X:I->(idx)group) (P:beal_pci_raw) (si:beal_sector) =
    ((\i. beal_cone_env_prod
            (beal_cone_env_atom si (group_carrier (X i)))
            (beal_pci_raw_env P i)),
     beal_pci_raw_body P)`;;

(* The length of the raw probe P at the sector si *)
let beal_pci_raw_len = new_definition
 `beal_pci_raw_len (L:I->beal_pm) (X:I->(idx)group) (P:beal_pci_raw)
                  (si:beal_sector) =
    \i. beal_pci_ctx_price L (beal_pci_raw_port X P si) i -
        beal_pci_ctx_price L (beal_pci_raw_seed L X P) i`;;

(* ------------------------------------------------------------------------- *)
(* The length of a probe (port cost above seed cost).                        *)
(* ------------------------------------------------------------------------- *)

let beal_pci_probe_len = new_definition
 `beal_pci_probe_len (u:(I)net) (L:I->beal_pm) (si:beal_sector)
                    (X:I->(idx)group) (P:beal_probe) =
    beal_pci_raw_len L X (beal_pci_probe_rep u L si X P) si`;;

(* ------------------------------------------------------------------------- *)
(* A lemma for the proofs of this file (lower-case name): the                *)
(* representative of a probe, with its typing.                               *)
(* ------------------------------------------------------------------------- *)

let beal_pci_probe_port_rep = prove
 (`!(u:(I)net) (L:I->beal_pm) si X P.
        beal_pci_probe u L si X P
        ==> beal_pci_raw u L X (beal_pci_probe_rep u L si X P) /\
            beal_pci_probe_mk u L si X (beal_pci_probe_rep u L si X P) = P`,
  ASM_SMT_TAC[beal_pci_probe; beal_pci_probe_rep]);;

(* ------------------------------------------------------------------------- *)
(* Typing: the port of a raw probe is a context, and beal_pci_port_swap is   *)
(* a bijection.                                                              *)
(* ------------------------------------------------------------------------- *)

(* The components of the port context (unfolding clauses, as the clauses of  *)
(* Beal/beal_probe_calculus_raw_probes.ml: rewrite with these, not with the  *)
(* definition)                                                               *)
let BEAL_PCI_RAW_PORT_CLAUSES = prove
 (`!X (P:beal_pci_raw) si.
        beal_pci_ctx_env (beal_pci_raw_port X P si) =
        (\i. beal_cone_env_prod
               (beal_cone_env_atom si (group_carrier (X i)))
               (beal_pci_raw_env P i)) /\
        beal_pci_ctx_body (beal_pci_raw_port X P si) = beal_pci_raw_body P`,
  REWRITE_TAC[beal_pci_raw_port; beal_pci_ctx_env; beal_pci_ctx_body]);;

(* The port of a raw probe is a context, on the products of the carriers *)
let BEAL_PCI_RAW_PORT = prove
 (`!(u:(I)net) (L:I->beal_pm) X p si.
        beal_pci_raw u L X p
        ==> beal_pci_ctx u L (beal_pci_raw_port X p si) /\
            beal_pci_ctx_car (beal_pci_raw_port X p si) =
            (\i. ixprod (group_carrier (X i)) (beal_pci_raw_car p i))`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `beal_pci_ctx_car (beal_pci_raw_port X (p:beal_pci_raw) si) =
    (\i:I. ixprod (group_carrier (X i)) (beal_pci_raw_car p i))`
  ASSUME_TAC THENL
   [RULE_ASSUM_TAC(REWRITE_RULE[beal_pci_raw; beal_pci_additive_env]) THEN
    ASM_REWRITE_TAC[beal_pci_ctx_car; beal_pci_raw_port; BEAL_CONE_ENV_PROD;
      BEAL_CONE_ENV_ATOM; beal_pci_raw_car;
      GSYM beal_pci_raw_grp];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[beal_pci_ctx] THEN
  FIRST_X_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [beal_pci_raw]) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[beal_pc_groups; beal_pci_raw_grp]) THEN
  REWRITE_TAC[beal_pci_raw_port; beal_pci_ctx_body; beal_pci_raw_car] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[beal_pci_raw_car]) THEN
  ASM_SMT_TAC[TR_BASIC_FINITE_IXPROD; GROUP_CARRIER_NONEMPTY;
    BEAL_PC_VALID_PAIR; REAL_LT_01; EVENTUALLY_MONO; beal_pc_good;
    BEAL_IX_PROD_GROUP]);;

(* beal_pci_port_swap G x is a bijection of (A x (G x V)) x U onto *)
(* (A x (G x U)) x V *)
let beal_pci_probe_port_group_lemma = prove
 (`!(G:A group) a h.
        a IN group_carrier G /\ h IN group_carrier G
        ==> group_mul G (group_inv G a) h IN group_carrier G /\
            group_mul G a (group_mul G (group_inv G a) h) = h`,
  SIMP_TAC[GROUP_MUL; GROUP_INV; GROUP_MUL_ASSOC; GROUP_MUL_RINV;
           GROUP_MUL_LID]);;

let BEAL_PCI_BIJ_PORT_SWAP = prove
 (`!(G:(idx)group) x A V U.
        (!a. a IN A ==> x a IN group_carrier G)
        ==> BIJ (beal_pci_port_swap G x)
                (ixprod (ixprod A (ixprod (group_carrier G) V)) U)
                (ixprod (ixprod A (ixprod (group_carrier G) U)) V)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  REWRITE_TAC[BIJ; INJ; SURJ; beal_pci_port_swap] THEN
  REPEAT(CHANGED_TAC(
    REWRITE_TAC[IMP_CONJ; RIGHT_FORALL_IMP_THM; RIGHT_EXISTS_AND_THM] THEN
    REWRITE_TAC[TR_BASIC_FORALL_IN_IXPROD; TR_BASIC_EXISTS_IN_IXPROD;
                TR_BASIC_IXPAIR; TR_BASIC_IXPAIR_IN_IXPROD])) THEN
  REPEAT CONJ_TAC THEN REPEAT(FIRST [GEN_TAC; DISCH_TAC]) THEN
  ASM_SIMP_TAC[GROUP_MUL] THEN
  ASM_MESON_TAC[GROUP_MUL_LCANCEL; beal_pci_probe_port_group_lemma]);;

(* ------------------------------------------------------------------------- *)
(* The theorems.                                                             *)
(* ------------------------------------------------------------------------- *)

(* The first projection is typed on the port context (for every X and p) *)
let BEAL_PCI_RAW_TYPED_PORT = prove
 (`!(u:(I)net) X (p:beal_pci_raw) si.
        beal_pci_ctx_typed u (beal_pci_raw_port X p si) si (\i:I. ixfst)`,
  ASM_SMT_TAC[beal_pci_ctx_typed; ALWAYS_EVENTUALLY; beal_pci_raw_port;
    beal_pci_ctx_env; BEAL_CONE_ENV_LOCAL_ATOM; BEAL_CONE_ENV_PROD;
    BEAL_CONE_ENV_ATOM; TR_BASIC_IXPROD_FST_SND; BEAL_CONE_ENV_LOCAL_FST]);;

let BEAL_PCI_RAW_SUPPLIES_PORT = prove
 (`!(u:(I)net) (L:I->beal_pm) X p si.
        beal_pc_series (u,L) /\ beal_pci_raw u L X p
        ==> beal_pci_ctx_supplies u L X (beal_pci_raw_port X p si) p
              (\i. ixfst)`,
  REPEAT STRIP_TAC THEN
  MATCH_MP_TAC BEAL_PCI_CTX_OCCURS_SUPPLIES THEN
  ASM_SIMP_TAC[BEAL_PCI_RAW_PORT] THEN
  CONJ_TAC THENL
   [ASM_SMT_TAC[TR_BASIC_IXPROD_FST_SND];
    ALL_TAC] THEN
  REWRITE_TAC[beal_pci_ctx_occurs] THEN EXISTS_TAC `\i:I. ixsnd` THEN
  ASM_SIMP_TAC[BEAL_PCI_RAW_PORT] THEN REPEAT CONJ_TAC THENL
   [ASM_SMT_TAC[TR_BASIC_IXPROD_FST_SND];
    ASM_SMT_TAC[beal_pci_ctx_local; BEAL_PCI_RAW_PORT_CLAUSES;
      ALWAYS_EVENTUALLY; BEAL_CONE_ENV_LOCAL_SND];
    ALL_TAC] THEN
  BEAL_PCI_FACTS_TAC THEN
  MP_TAC(ISPECL
   [`u:(I)net`; `L:I->beal_pm`;
    `\i:I. beal_ix_prod_group ((X:I->(idx)group) i)
                              (beal_pci_raw_grp (p:beal_pci_raw) i)`;
    `beal_pci_raw_port (X:I->(idx)group) (p:beal_pci_raw) si`;
    `beal_pci_raw_body (p:beal_pci_raw)`;
    `\(i:I) (c:idx). ixpair (ixfst c) (ixsnd c)`]
   BEAL_PCI_CTX_FREE_VALID) THEN
  ASM_SIMP_TAC[BEAL_PC_CARRIER_CLAUSES; BEAL_PCI_RAW_PORT] THEN
  DISCH_THEN MATCH_MP_TAC THEN REPEAT CONJ_TAC THENL
   [ASM_SMT_TAC[BEAL_PCI_GROUPS_PROD; beal_pci_raw];
    SIMP_TAC[RH_PRICE_JOINT_SPLIT_IN_IXPROD];
    MATCH_MP_TAC ALWAYS_EVENTUALLY THEN X_GEN_TAC `i:I` THEN
    REWRITE_TAC[BEAL_PCI_RAW_PORT_CLAUSES] THEN
    EXISTS_TAC
     `beal_cone_body_zero ((L:I->beal_pm) i)
        (ixprod (group_carrier ((X:I->(idx)group) i))
                (beal_pci_raw_car (p:beal_pci_raw) i))` THEN
    CONJ_TAC THENL [BEAL_PC_TYPING_TAC[]; BEAL_PC_BODY_TAC[]]]);;

(* -a + (a + h) = h on the carrier (a rewrite rule for the body tactic in    *)
(* BEAL_PCI_CTX_PORT_SWAP)                                                   *)
let BEAL_PCI_PORT_GROUP_LEMMA = prove
 (`!(G:(idx)group) a h.
        a IN group_carrier G /\ h IN group_carrier G
        ==> group_mul G (group_inv G a) (group_mul G a h) = h`,
  SIMP_TAC[GROUP_MUL_ASSOC; GROUP_INV; GROUP_MUL_LINV; GROUP_MUL_LID]);;

(* The conjunct on the environments of BEAL_PCI_CTX_PORT_SWAP at one index:  *)
(* beal_pci_port_swap is an isomorphism of the two product environments      *)
(* when x is typed in the sector of the atom                                 *)
let BEAL_PCI_PORT_IS_ISO_SWAP = prove
 (`!(G:(idx)group) Ge Pe Qe si x.
        (!a. a IN beal_cone_env_carrier Ge ==> x a IN group_carrier G) /\
        beal_cone_env_typed Ge si x
        ==> beal_cone_env_is_iso
              (beal_cone_env_prod
                 (beal_cone_env_prod Ge
                    (beal_cone_env_prod
                       (beal_cone_env_atom si (group_carrier G)) Qe)) Pe)
              (beal_cone_env_prod
                 (beal_cone_env_prod Ge
                    (beal_cone_env_prod
                       (beal_cone_env_atom si (group_carrier G)) Pe)) Qe)
              (beal_pci_port_swap G x)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ASM_SIMP_TAC[beal_cone_env_is_iso; BEAL_PC_CARRIER_CLAUSES;
    BEAL_PCI_BIJ_PORT_SWAP] THEN
  X_GEN_TAC `sj:beal_sector` THEN
  REPEAT(CHANGED_TAC(
    REWRITE_TAC[IMP_CONJ; RIGHT_FORALL_IMP_THM] THEN
    REWRITE_TAC[TR_BASIC_FORALL_IN_IXPROD])) THEN
  ASM_SMT_TAC[beal_pci_port_swap; TR_BASIC_IXPAIR; BEAL_CONE_ENV_PROD;
    BEAL_CONE_ENV_ATOM; GROUP_MUL; beal_cone_env_typed; BEAL_CONE_ENV_REL_ANTI;
    GROUP_MUL_LCANCEL]);;

(* The swap of ports (raw probes p, q on X, a context G with carriers C;     *)
(* the two contexts live on (C x (X x Yp)) x Yq and (C x (X x Yq)) x Yp,     *)
(* with Yp, Yq the carriers of p, q)                                         *)
let BEAL_PCI_CTX_PORT_SWAP = prove
 (`!(u:(I)net) (L:I->beal_pm) si X G p q x.
        beal_pc_series (u,L) /\ beal_pci_ctx u L G /\
        beal_pci_raw u L X p /\ beal_pci_raw u L X q /\
        (!i c. c IN beal_pci_ctx_car G i ==> x i c IN group_carrier (X i)) /\
        beal_pci_ctx_typed u G si x
        ==> beal_pci_ctx_iso u L
              (beal_pci_ctx_att L X
                 (beal_pci_ctx_prod L G (beal_pci_raw_port X p si)) q
                 (\i z. group_mul (X i) (group_inv (X i) (x i (ixfst z)))
                                        (ixfst (ixsnd z))))
              (beal_pci_ctx_att L X
                 (beal_pci_ctx_prod L G (beal_pci_raw_port X q si)) p
                 (\i z. group_mul (X i) (x i (ixfst z)) (ixfst (ixsnd z))))
              (\i. beal_pci_port_swap (X i) (x i))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPEC_ALL BEAL_PCI_RAW_PORT) THEN
  MP_TAC(ISPECL [`u:(I)net`; `L:I->beal_pm`; `X:I->(idx)group`;
                 `q:beal_pci_raw`; `si:beal_sector`] BEAL_PCI_RAW_PORT) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`u:(I)net`; `L:I->beal_pm`; `X:I->(idx)group`;
    `beal_pci_ctx_prod (L:I->beal_pm) G (beal_pci_raw_port X p si)`;
    `q:beal_pci_raw`;
    `\(i:I) (z:idx). group_mul ((X:I->(idx)group) i)
                       (group_inv (X i) ((x:I->idx->idx) i (ixfst z)))
                       (ixfst (ixsnd z))`] BEAL_PCI_CTX_ATT) THEN
  MP_TAC(ISPECL
   [`u:(I)net`; `L:I->beal_pm`; `X:I->(idx)group`;
    `beal_pci_ctx_prod (L:I->beal_pm) G (beal_pci_raw_port X q si)`;
    `p:beal_pci_raw`;
    `\(i:I) (z:idx). group_mul ((X:I->(idx)group) i)
                       ((x:I->idx->idx) i (ixfst z))
                       (ixfst (ixsnd z))`] BEAL_PCI_CTX_ATT) THEN
  ASM_SIMP_TAC[BEAL_PCI_CTX_PROD_CLAUSES; BEAL_PCI_CTX_PROD] THEN
  ANTS_TAC THENL [BEAL_PC_TYPING_TAC[]; STRIP_TAC] THEN
  ANTS_TAC THENL [BEAL_PC_TYPING_TAC[]; STRIP_TAC] THEN
  BEAL_PCI_FACTS_TAC THEN
  ASM_SIMP_TAC[beal_pci_ctx_iso; BEAL_PCI_CTX_ATT_CLAUSES;
    BEAL_PCI_CTX_PROD_CLAUSES; BEAL_PCI_RAW_PORT_CLAUSES] THEN
  REPEAT CONJ_TAC THENL
   [X_GEN_TAC `i:I` THEN MATCH_MP_TAC BEAL_PCI_BIJ_PORT_SWAP THEN
    ASM_SIMP_TAC[];
    UNDISCH_TAC `beal_pci_ctx_typed (u:(I)net) (G:beal_pci_ctx) si
                   (x:I->idx->idx)` THEN
    REWRITE_TAC[beal_pci_ctx_typed] THEN
    MATCH_MP_TAC(REWRITE_RULE[IMP_CONJ] EVENTUALLY_MONO) THEN
    ASM_SMT_TAC[BEAL_PCI_PORT_IS_ISO_SWAP];
    MATCH_MP_TAC ALWAYS_EVENTUALLY THEN X_GEN_TAC `i:I` THEN
    REWRITE_TAC[] THEN
    BEAL_PC_BODY_TAC[beal_pci_port_swap; BEAL_PCI_PORT_GROUP_LEMMA]]);;

let BEAL_PCI_CTX_PORT_MIXED = prove
 (`!(u:(I)net) (L:I->beal_pm) si X G p q x.
        beal_pc_series (u,L) /\ beal_pci_ctx u L G /\
        beal_pci_raw u L X p /\ beal_pci_raw u L X q /\
        (!i c. c IN beal_pci_ctx_car G i ==> x i c IN group_carrier (X i)) /\
        beal_pci_ctx_typed u G si x /\ beal_pci_ctx_supplies u L X G q x
        ==> beal_asym_eq u
              (\i. beal_pci_ctx_inc L X
                     (beal_pci_ctx_prod L G (beal_pci_raw_port X q si)) p
                     (\i z. group_mul (X i) (x i (ixfst z))
                                            (ixfst (ixsnd z))) i +
                   beal_pci_raw_len L X q si i)
              (\i. beal_pci_ctx_inc L X (beal_pci_raw_port X p si) q
                     (\i. ixfst) i +
                   beal_pci_raw_len L X p si i)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPEC_ALL BEAL_PCI_RAW_PORT) THEN
  MP_TAC(ISPECL [`u:(I)net`; `L:I->beal_pm`; `X:I->(idx)group`;
                 `q:beal_pci_raw`; `si:beal_sector`] BEAL_PCI_RAW_PORT) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `beal_pci_ctx_supplies (u:(I)net) (L:I->beal_pm) X
      (beal_pci_ctx_prod L G (beal_pci_raw_port X p si)) q
      (\i d. group_inv (X i) ((x:I->idx->idx) i (ixfst d)))`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL
     [`u:(I)net`; `L:I->beal_pm`; `X:I->(idx)group`; `G:beal_pci_ctx`;
      `beal_pci_ctx_prod (L:I->beal_pm) G (beal_pci_raw_port X p si)`;
      `q:beal_pci_raw`;
      `\(i:I) (c:idx). group_inv ((X:I->(idx)group) i)
                                 ((x:I->idx->idx) i c)`;
      `\i:I. ixfst`] BEAL_PCI_CTX_SUPPLIES_EXT) THEN
    ASM_SIMP_TAC[BEAL_PCI_CTX_SUPPLIES_NEG; BEAL_PCI_CTX_PROD_EXT_LEFT;
      BEAL_PCI_CTX_PROD];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`u:(I)net`; `L:I->beal_pm`; `X:I->(idx)group`;
    `beal_pci_ctx_prod (L:I->beal_pm) G (beal_pci_raw_port X p si)`;
    `q:beal_pci_raw`;
    `\(i:I) (d:idx). group_inv ((X:I->(idx)group) i)
                               ((x:I->idx->idx) i (ixfst d))`;
    `\(i:I) (d:idx). ixfst (ixsnd d)`] BEAL_PCI_CTX_SUPPLIES_INC_ADD) THEN
  ASM_SIMP_TAC[BEAL_PCI_CTX_PROD_CLAUSES; BEAL_PCI_CTX_PROD] THEN
  ANTS_TAC THENL [BEAL_PC_TYPING_TAC[]; DISCH_TAC] THEN
  MP_TAC(ISPECL
   [`u:(I)net`; `L:I->beal_pm`; `X:I->(idx)group`; `G:beal_pci_ctx`;
    `beal_pci_raw_port (X:I->(idx)group) (p:beal_pci_raw) si`; `q:beal_pci_raw`;
    `\i:I. ixfst`] BEAL_PCI_CTX_INC_PROD_RIGHT) THEN
  ASM_SIMP_TAC[] THEN
  ANTS_TAC THENL [BEAL_PC_TYPING_TAC[]; DISCH_TAC] THEN
  MP_TAC(ISPECL
   [`u:(I)net`; `L:I->beal_pm`; `X:I->(idx)group`;
    `beal_pci_ctx_prod (L:I->beal_pm) G (beal_pci_raw_port X p si)`;
    `q:beal_pci_raw`;
    `\(i:I) (z:idx). group_mul ((X:I->(idx)group) i)
                       (group_inv (X i) ((x:I->idx->idx) i (ixfst z)))
                       (ixfst (ixsnd z))`] BEAL_PCI_CTX_ATT) THEN
  MP_TAC(ISPECL
   [`u:(I)net`; `L:I->beal_pm`; `X:I->(idx)group`;
    `beal_pci_ctx_prod (L:I->beal_pm) G (beal_pci_raw_port X q si)`;
    `p:beal_pci_raw`;
    `\(i:I) (z:idx). group_mul ((X:I->(idx)group) i)
                       ((x:I->idx->idx) i (ixfst z))
                       (ixfst (ixsnd z))`] BEAL_PCI_CTX_ATT) THEN
  ASM_SIMP_TAC[BEAL_PCI_CTX_PROD_CLAUSES; BEAL_PCI_CTX_PROD] THEN
  ANTS_TAC THENL
   [BEAL_PC_TYPING_TAC[]; DISCH_THEN(ASSUME_TAC o CONJUNCT1)] THEN
  ANTS_TAC THENL
   [BEAL_PC_TYPING_TAC[]; DISCH_THEN(ASSUME_TAC o CONJUNCT1)] THEN
  MP_TAC(SPEC_ALL BEAL_PCI_CTX_PORT_SWAP) THEN
  ASM_SIMP_TAC[] THEN
  DISCH_THEN(MP_TAC o MATCH_MP BEAL_PCI_CTX_ISO_PRICE_OF) THEN
  ASM_SIMP_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`u:(I)net`; `L:I->beal_pm`; `G:beal_pci_ctx`;
                 `beal_pci_raw_port (X:I->(idx)group) (p:beal_pci_raw) si`]
    BEAL_PCI_CTX_PRICE_PROD) THEN
  MP_TAC(ISPECL [`u:(I)net`; `L:I->beal_pm`; `G:beal_pci_ctx`;
                 `beal_pci_raw_port (X:I->(idx)group) (q:beal_pci_raw) si`]
    BEAL_PCI_CTX_PRICE_PROD) THEN
  ASM_SIMP_TAC[] THEN DISCH_TAC THEN DISCH_TAC THEN
  BEAL_ASYM_CANON_ARITH_TAC [beal_pci_ctx_inc; beal_pci_raw_len] []);;

let BEAL_PCI_CTX_PORT_RECIPROCITY = prove
 (`!(u:(I)net) (L:I->beal_pm) si X p q.
        beal_pc_series (u,L) /\
        beal_pci_raw u L X p /\ beal_pci_raw u L X q
        ==> beal_asym_eq u
              (\i. beal_pci_ctx_inc L X (beal_pci_raw_port X q si) p
                     (\i. ixfst) i +
                   beal_pci_raw_len L X q si i)
              (\i. beal_pci_ctx_inc L X (beal_pci_raw_port X p si) q
                     (\i. ixfst) i +
                   beal_pci_raw_len L X p si i)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`u:(I)net`; `L:I->beal_pm`; `X:I->(idx)group`;
                 `p:beal_pci_raw`] BEAL_PCI_RAW_SEED) THEN
  STRIP_TAC THEN
  BEAL_PCI_FACTS_TAC THEN
  MP_TAC(ISPECL
   [`u:(I)net`; `L:I->beal_pm`; `si:beal_sector`; `X:I->(idx)group`;
    `beal_pci_raw_seed (L:I->beal_pm) X p`; `p:beal_pci_raw`;
    `q:beal_pci_raw`; `\(i:I) (c:idx). group_id ((X:I->(idx)group) i)`]
   BEAL_PCI_CTX_PORT_MIXED) THEN
  ASM_SIMP_TAC[GROUP_ID] THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[beal_pci_ctx_typed; beal_cone_env_typed; ALWAYS_EVENTUALLY;
      BEAL_PCI_CTX_SUPPLIES_CONST; GROUP_ID];
    DISCH_TAC] THEN
  MP_TAC(ISPECL
   [`u:(I)net`; `L:I->beal_pm`; `X:I->(idx)group`;
    `beal_pci_raw_seed (L:I->beal_pm) X p`;
    `beal_pci_raw_port (X:I->(idx)group) (q:beal_pci_raw) si`;
    `p:beal_pci_raw`; `\i:I. ixfst`] BEAL_PCI_CTX_INC_PROD_RIGHT) THEN
  ASM_SIMP_TAC[BEAL_PCI_RAW_PORT] THEN
  ANTS_TAC THENL [BEAL_PC_TYPING_TAC[]; DISCH_TAC] THEN
  MP_TAC(ISPECL
   [`u:(I)net`; `L:I->beal_pm`; `X:I->(idx)group`;
    `beal_pci_ctx_prod (L:I->beal_pm) (beal_pci_raw_seed L X p)
                       (beal_pci_raw_port X q si)`;
    `p:beal_pci_raw`;
    `\(i:I) (z:idx). group_mul ((X:I->(idx)group) i) (group_id (X i))
                               (ixfst (ixsnd z))`;
    `\(i:I) (z:idx). ixfst (ixsnd z)`] BEAL_PCI_CTX_INC_CONGR) THEN
  ANTS_TAC THENL
   [ASM_SMT_TAC[ALWAYS_EVENTUALLY; BEAL_PCI_CTX_PROD_CLAUSES;
     TR_BASIC_IXPROD_FST_SND; GROUP_MUL_LID; BEAL_PCI_RAW_PORT];
    DISCH_TAC] THEN
  BEAL_ASYM_CANON_ARITH_TAC [] []);;

(* The universal increment bound *)
let BEAL_PCI_CTX_INC_LE_PORT = prove
 (`!(u:(I)net) (L:I->beal_pm) si X G p q x.
        beal_pc_series (u,L) /\ beal_pci_ctx u L G /\
        beal_pci_raw u L X p /\ beal_pci_raw u L X q /\
        (!i c. c IN beal_pci_ctx_car G i ==> x i c IN group_carrier (X i)) /\
        beal_pci_ctx_typed u G si x /\ beal_pci_ctx_supplies u L X G q x
        ==> beal_asym_le u
              (beal_pci_ctx_inc L X G p x)
              (beal_pci_ctx_inc L X (beal_pci_raw_port X q si) p
                 (\i. ixfst))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`u:(I)net`; `L:I->beal_pm`; `X:I->(idx)group`; `G:beal_pci_ctx`;
    `beal_pci_raw_port (X:I->(idx)group) (q:beal_pci_raw) si`;
    `p:beal_pci_raw`; `x:I->idx->idx`; `\i:I. ixfst`]
   BEAL_PCI_CTX_INC_LE_INC_ADD) THEN
  ASM_SIMP_TAC[BEAL_PCI_RAW_PORT] THEN
  ANTS_TAC THENL [BEAL_PC_TYPING_TAC[]; DISCH_TAC] THEN
  MP_TAC(SPEC_ALL BEAL_PCI_CTX_PORT_MIXED) THEN
  ASM_SIMP_TAC[] THEN DISCH_TAC THEN
  MP_TAC(SPEC_ALL BEAL_PCI_CTX_PORT_RECIPROCITY) THEN
  ASM_SIMP_TAC[] THEN DISCH_TAC THEN
  BEAL_ASYM_CANON_ARITH_TAC [] []);;

(* Antisymmetry of the order at zero, on variables *)
let BEAL_PCI_PORT_ARITH4 = prove
 (`!(u:(I)net) a b.
        beal_asym_le u a b /\ beal_asym_eq u b (\i. &0) /\
        beal_asym_le u (\i. &0) a
        ==> beal_asym_eq u a (\i. &0)`,
  REPEAT STRIP_TAC THEN BEAL_ASYM_ASM_ARITH_TAC[]);;

let BEAL_PCI_PROBE_PORT_INC_EQ_ZERO = prove
 (`!(u:(I)net) (L:I->beal_pm) si X p q.
        beal_pc_series (u,L) /\
        beal_pci_raw u L X p /\ beal_pci_raw u L X q
        ==> (beal_asym_eq u
               (beal_pci_ctx_inc L X (beal_pci_raw_port X q si) p
                  (\i. ixfst))
               (\i. &0) <=>
             beal_pci_probe_le (beal_pci_probe_mk u L si X p)
                               (beal_pci_probe_mk u L si X q))`,
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[BEAL_PCI_PROBE_MK_LE_MK] THEN
  EQ_TAC THENL
   [DISCH_TAC THEN
    REPEAT GEN_TAC THEN
    STRIP_TAC THEN GEN_REWRITE_TAC I [beal_pci_ctx_supplies] THEN
    REPEAT GEN_TAC THEN
    STRIP_TAC THEN
    SUBGOAL_THEN
     `!i d. d IN beal_pci_ctx_car (H:beal_pci_ctx) i
            ==> (x:I->idx->idx) i ((f:I->idx->idx) i d) IN
                group_carrier ((X:I->(idx)group) i)`
    ASSUME_TAC THENL
     [ASM_SMT_TAC[beal_pci_ctx_ext];
      ALL_TAC] THEN
    MATCH_MP_TAC BEAL_PCI_PORT_ARITH4 THEN
    EXISTS_TAC
     `beal_pci_ctx_inc (L:I->beal_pm) X (beal_pci_raw_port X q si) p
        (\i. ixfst)` THEN
    ASM_SIMP_TAC[BEAL_PCI_CTX_INC_LE_PORT; BEAL_PCI_CTX_TYPED_EXT;
      BEAL_PCI_CTX_SUPPLIES_EXT; BEAL_PCI_CTX_INC_NONNEG];
    DISCH_THEN(MP_TAC o SPECL
     [`beal_pci_raw_port (X:I->(idx)group) (q:beal_pci_raw) si`;
      `\i:I. ixfst`]) THEN
    ASM_SIMP_TAC[BEAL_PCI_RAW_TYPED_PORT; BEAL_PCI_RAW_PORT] THEN
    ANTS_TAC THENL
     [CONJ_TAC THENL
       [BEAL_PC_TYPING_TAC[];
        ASM_SIMP_TAC[BEAL_PCI_RAW_SUPPLIES_PORT]];
      DISCH_TAC THEN MATCH_MP_TAC BEAL_PCI_CTX_SUPPLIES_INC THEN
      ASM_SIMP_TAC[BEAL_PCI_RAW_PORT] THEN BEAL_PC_TYPING_TAC[]]]);;

(* The linear arithmetic of BEAL_PCI_PROBE_LEN_MONO_MK *)
let BEAL_PCI_PORT_ARITH5 = prove
 (`!(u:(I)net) a b lp lq.
        beal_asym_eq u (\i. a i + lp i) (\i. b i + lq i) /\
        beal_asym_eq u b (\i. &0) /\ beal_asym_le u (\i. &0) a
        ==> beal_asym_le u lp lq`,
  REPEAT STRIP_TAC THEN BEAL_ASYM_ASM_ARITH_TAC[]);;

let BEAL_PCI_PROBE_LEN_MONO_MK = prove
 (`!(u:(I)net) (L:I->beal_pm) si X p q.
        beal_pc_series (u,L) /\
        beal_pci_raw u L X p /\ beal_pci_raw u L X q /\
        beal_pci_probe_le (beal_pci_probe_mk u L si X p)
                          (beal_pci_probe_mk u L si X q)
        ==> beal_asym_le u (beal_pci_raw_len L X p si)
                           (beal_pci_raw_len L X q si)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPEC_ALL BEAL_PCI_RAW_PORT) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MATCH_MP_TAC BEAL_PCI_PORT_ARITH5 THEN
  MAP_EVERY EXISTS_TAC [`beal_pci_ctx_inc (L:I->beal_pm) X (beal_pci_raw_port X
    p si) q (\i. ixfst)`; `beal_pci_ctx_inc (L:I->beal_pm) X (beal_pci_raw_port
    X q si) p (\i. ixfst)`] THEN REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC BEAL_PCI_CTX_PORT_RECIPROCITY THEN ASM_REWRITE_TAC[];
    ASM_SIMP_TAC[BEAL_PCI_PROBE_PORT_INC_EQ_ZERO];
    MATCH_MP_TAC BEAL_PCI_CTX_INC_NONNEG THEN ASM_REWRITE_TAC[] THEN
    BEAL_PC_TYPING_TAC[]]);;

let BEAL_PCI_PROBE_LEN_MK = prove
 (`!(u:(I)net) (L:I->beal_pm) si X p.
        beal_pc_series (u,L) /\ beal_pci_raw u L X p
        ==> beal_asym_eq u
              (beal_pci_probe_len u L si X (beal_pci_probe_mk u L si X p))
              (beal_pci_raw_len L X p si)`,
  ASM_SMT_TAC[beal_pci_probe_len; beal_pci_probe_port_rep; beal_pci_probe;
    beal_asym_eq; BEAL_PCI_PROBE_LEN_MONO_MK; beal_pci_probe_le]);;

(* The linear arithmetic of BEAL_PCI_PROBE_LEN_STRICT_MONO *)
let BEAL_PCI_PORT_ARITH6 = prove
 (`!(u:(I)net) a b lp lq plp plq.
        beal_asym_le u plq plp /\
        beal_asym_eq u plp lp /\ beal_asym_eq u plq lq /\
        beal_asym_eq u (\i. a i + lp i) (\i. b i + lq i) /\
        beal_asym_eq u b (\i. &0) /\ beal_asym_le u (\i. &0) a
        ==> beal_asym_eq u a (\i. &0)`,
  REPEAT STRIP_TAC THEN BEAL_ASYM_ASM_ARITH_TAC[]);;

(* The length is strictly monotone: P < Q is P <= Q and P <> Q; a < b for    *)
(* asymptotic values is ~(b <= a)                                            *)
let BEAL_PCI_PROBE_LEN_STRICT_MONO = prove
 (`!(u:(I)net) (L:I->beal_pm) si X P Q.
        beal_pc_series (u,L) /\
        beal_pci_probe u L si X P /\ beal_pci_probe u L si X Q /\
        beal_pci_probe_le P Q /\ ~(P = Q)
        ==> ~(beal_asym_le u (beal_pci_probe_len u L si X Q)
                             (beal_pci_probe_len u L si X P))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[beal_pci_probe] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2
    (X_CHOOSE_THEN `p:beal_pci_raw` STRIP_ASSUME_TAC)
    (CONJUNCTS_THEN2
      (X_CHOOSE_THEN `q:beal_pci_raw` STRIP_ASSUME_TAC)
      STRIP_ASSUME_TAC))) THEN
  REPEAT(FIRST_X_ASSUM SUBST_ALL_TAC) THEN
  DISCH_TAC THEN
  MP_TAC(SPEC_ALL BEAL_PCI_RAW_PORT) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `beal_pci_probe_le (beal_pci_probe_mk (u:(I)net) (L:I->beal_pm) si X q)
                      (beal_pci_probe_mk u L si X p)`
  MP_TAC THENL
   [ALL_TAC; ASM_SMT_TAC[BEAL_PCI_PROBE_LE_ANTISYM]] THEN
  ASM_SIMP_TAC[GSYM BEAL_PCI_PROBE_PORT_INC_EQ_ZERO] THEN
  MATCH_MP_TAC BEAL_PCI_PORT_ARITH6 THEN
  MAP_EVERY EXISTS_TAC [`beal_pci_ctx_inc (L:I->beal_pm) X (beal_pci_raw_port X
    q si) p (\i. ixfst)`; `beal_pci_raw_len (L:I->beal_pm) X p si`;
    `beal_pci_raw_len (L:I->beal_pm) X q si`;
    `beal_pci_probe_len (u:(I)net) (L:I->beal_pm) si X (beal_pci_probe_mk u L si
    X p)`; `beal_pci_probe_len (u:(I)net) (L:I->beal_pm) si X (beal_pci_probe_mk
    u L si X q)`] THEN
  ASM_SIMP_TAC[BEAL_PCI_PROBE_LEN_MK] THEN REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC BEAL_PCI_CTX_PORT_RECIPROCITY THEN ASM_REWRITE_TAC[];
    ASM_SIMP_TAC[BEAL_PCI_PROBE_PORT_INC_EQ_ZERO];
    MATCH_MP_TAC BEAL_PCI_CTX_INC_NONNEG THEN ASM_REWRITE_TAC[] THEN
    BEAL_PC_TYPING_TAC[]]);;

let BEAL_PCI_PROBE_LEN_MONO = prove
 (`!(u:(I)net) (L:I->beal_pm) si X P Q.
        beal_pc_series (u,L) /\
        beal_pci_probe u L si X P /\ beal_pci_probe u L si X Q /\
        beal_pci_probe_le P Q
        ==> beal_asym_le u (beal_pci_probe_len u L si X P)
                           (beal_pci_probe_len u L si X Q)`,
  ASM_SMT_TAC[BEAL_PCI_PROBE_LEN_STRICT_MONO;
    BEAL_ASYM_LE_TOTAL; BEAL_PC_SERIES_PAIR]);;

let BEAL_PCI_PROBE_EQ_OF_LEN = prove
 (`!(u:(I)net) (L:I->beal_pm) si X P Q.
        beal_pc_series (u,L) /\
        beal_pci_probe u L si X P /\ beal_pci_probe u L si X Q /\
        beal_pci_probe_le P Q /\
        beal_asym_eq u (beal_pci_probe_len u L si X P)
                       (beal_pci_probe_len u L si X Q)
        ==> P = Q`,
  REWRITE_TAC[beal_asym_eq] THEN MESON_TAC[BEAL_PCI_PROBE_LEN_STRICT_MONO]);;

type_invention_error := false;;
