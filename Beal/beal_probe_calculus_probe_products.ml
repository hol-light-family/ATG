(* ========================================================================= *)
(* The probe calculus: ports of products and of finite products of probes,   *)
(* and the length of a finite product.                                       *)
(*                                                                           *)
(* This file defines nothing.                                                *)
(*                                                                           *)
(* The 3 theorems:                                                           *)
(*   BEAL_PCI_RAW_PORT_PROD     the product of the ports is the port of the  *)
(*                              product, along                               *)
(*                              ((x,y),(p,q)) |-> ((x,p),(y,q))              *)
(*   BEAL_PCI_RAW_PORT_PI       the same for a finite product, along         *)
(*                              (f,g) |-> \j. (f j,g j)                      *)
(*   BEAL_PCI_PROBE_LEN_PI      the length of a finite product is the sum    *)
(*                              of the lengths (sum J, beal_asym_eq u)       *)
(*                                                                           *)
(* Encoding: the general rules (finite types are finite sets of idx; the     *)
(* series is the two arguments u:(I)net, L:I->beal_pm; maps between          *)
(* families are x:I->idx->idx, meaningful on the carriers; equivalences are  *)
(* maps with BIJ; asymptotic quantities are representatives I->real with     *)
(* beal_asym_eq u, beal_asym_le u) are in the header of                      *)
(* Beal/beal_probe_calculus_raw_probes.ml.                                   *)
(* - An isomorphism of contexts is the predicate beal_pci_ctx_iso u L G H e  *)
(*   on the data e: e maps the carriers of H (the second context)            *)
(*   bijectively to those of G. The two maps of this file are explicit on    *)
(*   codes: ((a,b),(c,d)) |-> ((a,c),(b,d)) and                              *)
(*   (f,g) |-> ixfun J (\j. (f j,g j)); that they are bijections between     *)
(*   the carriers is part of beal_pci_ctx_iso.                               *)
(* - The index set of a finite product is a finite set J of idx; the         *)
(*   families are X:idx->I->(idx)group, P:idx->beal_pci_raw, used on J only; *)
(*   the product groups are beal_ix_prod_group, beal_ix_pi_group of          *)
(*   Beal/beal_lib_ix.ml; the sum is sum J.                                  *)
(* - Typing in the statements: beal_pc_series (u,L); beal_pci_raw u L X P    *)
(*   for every raw probe; beal_pci_probe u L si X P for every probe. The     *)
(*   letters of BEAL_PCI_PROBE_LEN_PI are Y, Q as in the public law          *)
(*   (Beal/beal_probe_calculus_reading_laws_b.ml).                           *)
(* - At J = {} both contexts of BEAL_PCI_RAW_PORT_PI are on one-point        *)
(*   carriers and BEAL_PCI_PROBE_LEN_PI says that the length of the probe on *)
(*   the one-point group is 0 (sum over the empty set).                      *)
(*                                                                           *)
(* Inputs: Beal/beal_probe_calculus_probe_valuation.ml.                      *)
(*                                                                           *)
(* Proofs. BEAL_PCI_RAW_PORT_PROD, BEAL_PCI_RAW_PORT_PI: the bijection is    *)
(* the first conjunct of the isomorphism of the environments; the identity   *)
(* of the bodies of BEAL_PCI_RAW_PORT_PROD is one call of BEAL_PC_BODY_TAC;  *)
(* that of BEAL_PCI_RAW_PORT_PI is BEAL_CONE_BODY_COMAP_SUM and then         *)
(* BEAL_PC_BODY_TAC in each summand (BEAL_CONE_PRICE_SUM_CONGR of            *)
(* Beal/beal_cone_price.ml), after the carriers of the product port are      *)
(* brought to the form of the carriers of beal_pci_raw_pi (TR_BASIC_IXPI_EQ  *)
(* on J). J = {} needs no case distinction. The length law is                *)
(* BEAL_PCI_PROBE_LEN_MK, the price of the isomorphic ports                  *)
(* (BEAL_PCI_CTX_ISO_PRICE), BEAL_PCI_CTX_PRICE_PI and                       *)
(* BEAL_PCI_RAW_SEED_PRICE_PI, and asymptotic arithmetic with SUM_SUB.       *)
(* Lemmas: BEAL_PCI_PROBE_PRODUCTS_BIJ_COMM, _ENV_IS_ISO_COMM                *)
(* (((a,b),(c,d)) |-> ((a,c),(b,d)) on codes: a bijection of the coded       *)
(* products and an isomorphism of the environments of the two ports),        *)
(* BEAL_PCI_PROBE_PRODUCTS_BIJ_ARROW, _ENV_IS_ISO_ARROW (the                 *)
(* same for (f,g) |-> \j. (f j,g j) over a finite index set), and an OCaml   *)
(* helper: beal_pci_probe_products_asym_tac (BEAL_ASYM_LINARITH_TAC on the   *)
(* asymptotic assumptions after unfolding and renaming the bound variables   *)
(* by the height of their abstraction, so that alpha-equivalent terms are    *)
(* identical).                                                               *)
(* Arithmetic priority: real.                                                *)
(* ========================================================================= *)
(* Pruned for this repository: 7 of the 9 theorems of this file are kept.    *)

type_invention_error := false;;
needs "Beal/pbeal_prelude.ml";;
needs "Beal/beal_prelude.ml";;
needs "Beal/beal_probe_calculus_probe_valuation.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* Ports and lengths of products.                                            *)
(* ------------------------------------------------------------------------- *)

(* On codes, ((a,b),(c,d)) |-> ((a,c),(b,d)) is a bijection of the coded     *)
(* products, and an isomorphism of the environments of the two ports         *)
let BEAL_PCI_PROBE_PRODUCTS_BIJ_COMM = prove
 (`!A B C D.
        BIJ (\z. ixpair (ixpair (ixfst (ixfst z)) (ixfst (ixsnd z)))
                        (ixpair (ixsnd (ixfst z)) (ixsnd (ixsnd z))))
            (ixprod (ixprod A B) (ixprod C D))
            (ixprod (ixprod A C) (ixprod B D))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[BIJ; INJ; SURJ; IMP_CONJ; RIGHT_FORALL_IMP_THM] THEN
  REWRITE_TAC[TR_BASIC_FORALL_IN_IXPROD; TR_BASIC_EXISTS_IN_IXPROD;
              TR_BASIC_IXPAIR; TR_BASIC_IXPAIR_IN_IXPROD] THEN
  REWRITE_TAC[IMP_CONJ; RIGHT_FORALL_IMP_THM; RIGHT_EXISTS_AND_THM] THEN
  REWRITE_TAC[TR_BASIC_FORALL_IN_IXPROD; TR_BASIC_EXISTS_IN_IXPROD;
              TR_BASIC_IXPAIR] THEN
  ASM_SMT_TAC[]);;

let BEAL_PCI_PROBE_PRODUCTS_ENV_IS_ISO_COMM = prove
 (`!si X Y E F.
        beal_cone_env_is_iso
          (beal_cone_env_prod (beal_cone_env_atom si (ixprod X Y))
                              (beal_cone_env_prod E F))
          (beal_cone_env_prod
             (beal_cone_env_prod (beal_cone_env_atom si X) E)
             (beal_cone_env_prod (beal_cone_env_atom si Y) F))
          (\z. ixpair (ixpair (ixfst (ixfst z)) (ixfst (ixsnd z)))
                      (ixpair (ixsnd (ixfst z)) (ixsnd (ixsnd z))))`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[beal_cone_env_is_iso; BEAL_CONE_ENV_PROD; BEAL_CONE_ENV_ATOM;
    BEAL_PCI_PROBE_PRODUCTS_BIJ_COMM; IMP_CONJ; RIGHT_FORALL_IMP_THM] THEN
  REWRITE_TAC[TR_BASIC_FORALL_IN_IXPROD] THEN
  REWRITE_TAC[IMP_CONJ; RIGHT_FORALL_IMP_THM] THEN
  REWRITE_TAC[TR_BASIC_FORALL_IN_IXPROD] THEN
  ASM_SMT_TAC[TR_BASIC_IXPAIR; BEAL_CONE_ENV_PROD; BEAL_CONE_ENV_ATOM;
    TR_BASIC_IXPAIR_IN_IXPROD]);;

(* The product of the ports is the port of the product, along                *)
(* ((x,y),(p,q)) |-> ((x,p),(y,q))                                           *)
let BEAL_PCI_RAW_PORT_PROD = prove
 (`!(u:(I)net) (L:I->beal_pm) si X Y P Q.
        beal_pc_series (u,L) /\ beal_pci_raw u L X P /\ beal_pci_raw u L Y Q
        ==> beal_pci_ctx_iso u L
              (beal_pci_ctx_prod L (beal_pci_raw_port X P si)
                                   (beal_pci_raw_port Y Q si))
              (beal_pci_raw_port (\i. beal_ix_prod_group (X i) (Y i))
                                 (beal_pci_raw_prod L X Y P Q) si)
              (\i z. ixpair (ixpair (ixfst (ixfst z)) (ixfst (ixsnd z)))
                            (ixpair (ixsnd (ixfst z)) (ixsnd (ixsnd z))))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`u:(I)net`; `L:I->beal_pm`;
    `\i:I. beal_ix_prod_group ((X:I->(idx)group) i) ((Y:I->(idx)group) i)`;
    `beal_pci_raw_prod (L:I->beal_pm) X Y P Q`; `si:beal_sector`]
   BEAL_PCI_RAW_PORT) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[BEAL_PCI_RAW_PROD]; ALL_TAC] THEN
  REWRITE_TAC[BEAL_PC_CARRIER_CLAUSES; BEAL_PCI_RAW_PROD_CLAUSES] THEN
  STRIP_TAC THEN BEAL_PCI_FACTS_TAC THEN
  ASM_SIMP_TAC[beal_pci_ctx_iso; BEAL_PCI_CTX_PROD_CLAUSES; BEAL_PCI_RAW_PORT_CLAUSES;
    BEAL_PCI_RAW_PROD_CLAUSES; BEAL_PCI_RAW_PORT] THEN
  REPEAT CONJ_TAC THENL
   [GEN_TAC THEN REWRITE_TAC[BEAL_PCI_PROBE_PRODUCTS_BIJ_COMM];
    ASM_SMT_TAC[ALWAYS_EVENTUALLY; BEAL_PC_CARRIER_CLAUSES;
      BEAL_PCI_PROBE_PRODUCTS_ENV_IS_ISO_COMM];
    MATCH_MP_TAC ALWAYS_EVENTUALLY THEN X_GEN_TAC `i:I` THEN
    REWRITE_TAC[] THEN BEAL_PC_BODY_TAC[]]);;

let BEAL_PCI_PROBE_PRODUCTS_BIJ_ARROW = prove
 (`!(J:idx->bool) A B.
        FINITE J
        ==> BIJ (\z. ixfun J (\j. ixpair (ixapp J (ixfst z) j)
                                         (ixapp J (ixsnd z) j)))
                (ixprod (ixpi J A) (ixpi J B))
                (ixpi J (\j. ixprod (A j) (B j)))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[BIJ; INJ; SURJ; IMP_CONJ; RIGHT_FORALL_IMP_THM;
    TR_BASIC_FORALL_IN_IXPROD; TR_BASIC_EXISTS_IN_IXPROD; RIGHT_EXISTS_AND_THM;
    TR_BASIC_FORALL_IN_IXPI; TR_BASIC_EXISTS_IN_IXPI] THEN
  ASM_SIMP_TAC[TR_BASIC_IXFUN_IN_IXPI; TR_BASIC_IXFUN_EQ; TR_BASIC_IXPAIR;
               TR_BASIC_IXPAIR_IN_IXPROD; TR_BASIC_IXAPP_IXFUN] THEN
  X_GEN_TAC `h:idx->idx` THEN DISCH_TAC THEN
  EXISTS_TAC `\i:idx. ixfst ((h:idx->idx) i)` THEN REWRITE_TAC[] THEN
  CONJ_TAC THENL [ASM_MESON_TAC[TR_BASIC_IXPROD_FST_SND]; ALL_TAC] THEN
  EXISTS_TAC `\i:idx. ixsnd ((h:idx->idx) i)` THEN
  ASM_MESON_TAC[TR_BASIC_IXPROD_FST_SND]);;

let BEAL_PCI_PROBE_PRODUCTS_ENV_IS_ISO_ARROW = prove
 (`!si (J:idx->bool) X (E:idx->beal_env).
        FINITE J
        ==> beal_cone_env_is_iso
              (beal_cone_env_prod (beal_cone_env_atom si (ixpi J X))
                                  (beal_cone_env_pi J E))
              (beal_cone_env_pi J
                 (\j. beal_cone_env_prod (beal_cone_env_atom si (X j)) (E j)))
              (\z. ixfun J (\j. ixpair (ixapp J (ixfst z) j)
                                       (ixapp J (ixsnd z) j)))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[beal_cone_env_is_iso] THEN
  FIRST_ASSUM(fun th ->
    REWRITE_TAC[BEAL_CONE_ENV_PROD; BEAL_CONE_ENV_ATOM;
                MATCH_MP BEAL_CONE_ENV_PI th]) THEN
  ASM_SIMP_TAC[BEAL_PCI_PROBE_PRODUCTS_BIJ_ARROW; IMP_CONJ; RIGHT_FORALL_IMP_THM] THEN
  REWRITE_TAC[TR_BASIC_FORALL_IN_IXPROD] THEN
  REWRITE_TAC[IMP_CONJ; RIGHT_FORALL_IMP_THM] THEN
  REWRITE_TAC[TR_BASIC_FORALL_IN_IXPI] THEN
  X_GEN_TAC `sj:beal_sector` THEN
  X_GEN_TAC `f:idx->idx` THEN DISCH_TAC THEN
  FIRST_ASSUM(fun th ->
    REWRITE_TAC[BEAL_CONE_ENV_PROD; BEAL_CONE_ENV_ATOM; TR_BASIC_IXPAIR;
                MATCH_MP BEAL_CONE_ENV_PI th;
                MATCH_MP TR_BASIC_IXFUN_IN_IXPI th;
                MATCH_MP TR_BASIC_IXFUN_EQ th]) THEN
  ASM_SMT_TAC[TR_BASIC_IXAPP_IXFUN; BEAL_CONE_ENV_PROD; BEAL_CONE_ENV_ATOM;
    TR_BASIC_IXPAIR_IN_IXPROD]);;

(* The same for a finite product, along (f,g) |-> \j. (f j,g j) *)
let BEAL_PCI_RAW_PORT_PI = prove
 (`!(u:(I)net) (L:I->beal_pm) si J (X:idx->I->(idx)group) P.
        beal_pc_series (u,L) /\ FINITE J /\
        (!j. j IN J ==> beal_pci_raw u L (X j) (P j))
        ==> beal_pci_ctx_iso u L
              (beal_pci_ctx_pi L J (\j. beal_pci_raw_port (X j) (P j) si))
              (beal_pci_raw_port (\i. beal_ix_pi_group J (\j. X j i))
                                 (beal_pci_raw_pi L J X P) si)
              (\i z. ixfun J (\j. ixpair (ixapp J (ixfst z) j)
                                         (ixapp J (ixsnd z) j)))`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP BEAL_PCI_SERIES_FACTS) THEN
  (* the facts of the factors *)
  SUBGOAL_THEN
   `!j. j IN J
        ==> (!i:I. FINITE (group_carrier ((X:idx->I->(idx)group) j i))) /\
            (!i. FINITE (beal_pci_raw_car ((P:idx->beal_pci_raw) j) i)) /\
            (!i. beal_cone_env_carrier (beal_pci_raw_env (P j) i) =
                 beal_pci_raw_car (P j) i) /\
            (!i. beal_cone_body ((L:I->beal_pm) i)
                   (ixprod (group_carrier (X j i)) (beal_pci_raw_car (P j) i))
                   (beal_pci_raw_body (P j) i))`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[BEAL_PCI_RAW_FACTS];
    ALL_TAC] THEN
  REWRITE_TAC[beal_pci_ctx_iso] THEN
  (* the environments *)
  SUBGOAL_THEN
   `!i:I. beal_cone_env_is_iso
            (beal_pci_ctx_env
               (beal_pci_raw_port (\i. beal_ix_pi_group J (\j. X j i))
                                  (beal_pci_raw_pi (L:I->beal_pm) J X P) si) i)
            (beal_pci_ctx_env
               (beal_pci_ctx_pi L J (\j. beal_pci_raw_port (X j) (P j) si)) i)
            (\z. ixfun J (\j. ixpair (ixapp J (ixfst z) j)
                                     (ixapp J (ixsnd z) j)))`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[beal_pci_ctx_pi; beal_pci_ctx_env; beal_pci_raw_port;
      BEAL_PCI_RAW_PI_CLAUSES; BEAL_IX_PI_GROUP; BEAL_PCI_PROBE_PRODUCTS_ENV_IS_ISO_ARROW];
    ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [ASM_SMT_TAC[beal_cone_env_is_iso; beal_pci_ctx_car; beal_pci_ctx_env];
    MATCH_MP_TAC ALWAYS_EVENTUALLY THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MATCH_MP_TAC ALWAYS_EVENTUALLY THEN X_GEN_TAC `i:I` THEN REWRITE_TAC[beal_pci_ctx_car;
    beal_pci_ctx_body; beal_pci_ctx_env; beal_pci_ctx_pi; beal_pci_raw_port;
    BEAL_PCI_RAW_PI_CLAUSES; BEAL_PC_CARRIER_CLAUSES] THEN
  FIRST_ASSUM(fun th ->
    REWRITE_TAC[MATCH_MP BEAL_IX_PI_GROUP th; MATCH_MP BEAL_CONE_ENV_PI th;
                BEAL_PC_CARRIER_CLAUSES]) THEN
  SUBGOAL_THEN
   `ixpi J (\k:idx. beal_cone_env_carrier
                     (beal_pci_raw_env ((P:idx->beal_pci_raw) k) (i:I))) =
    ixpi J (\k. beal_pci_raw_car (P k) i) /\
    ixpi J (\k:idx. ixprod (group_carrier ((X:idx->I->(idx)group) k i))
                           (beal_cone_env_carrier (beal_pci_raw_env (P k) i))) =
    ixpi J (\k. ixprod (group_carrier (X k i)) (beal_pci_raw_car (P k) i))`
   (CONJUNCTS_THEN SUBST1_TAC) THENL
   [CONJ_TAC THEN MATCH_MP_TAC TR_BASIC_IXPI_EQ THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `beal_cone_body_sum ((L:I->beal_pm) i)
      (ixpi J (\k. ixprod (group_carrier ((X:idx->I->(idx)group) k i))
                          (beal_pci_raw_car ((P:idx->beal_pci_raw) k) i))) J
      (\j. beal_cone_body_comap (L i)
             (ixprod (group_carrier (X j i))
                     (beal_cone_env_carrier (beal_pci_raw_env (P j) i)))
             (ixpi J (\k. ixprod (group_carrier (X k i))
                                 (beal_pci_raw_car (P k) i)))
             (beal_pci_raw_body (P j) i) (\z. ixapp J z j)) =
    beal_cone_body_sum (L i)
      (ixpi J (\k. ixprod (group_carrier (X k i)) (beal_pci_raw_car (P k) i))) J
      (\j. beal_cone_body_comap (L i)
             (ixprod (group_carrier (X j i)) (beal_pci_raw_car (P j) i))
             (ixpi J (\k. ixprod (group_carrier (X k i))
                                 (beal_pci_raw_car (P k) i)))
             (beal_pci_raw_body (P j) i) (\z. ixapp J z j))`
  SUBST1_TAC THENL
   [MATCH_MP_TAC BEAL_CONE_PRICE_SUM_CONGR THEN ASM_SIMP_TAC[]; ALL_TAC] THEN
  MP_TAC(ISPECL
   [`(L:I->beal_pm) i`;
    `ixpi J (\k:idx. ixprod (group_carrier ((X:idx->I->(idx)group) k i))
                            (beal_pci_raw_car ((P:idx->beal_pci_raw) k) i))`;
    `ixprod (ixpi J (\j:idx. group_carrier ((X:idx->I->(idx)group) j i)))
            (ixpi J (\k:idx. beal_pci_raw_car ((P:idx->beal_pci_raw) k) (i:I)))`;
    `J:idx->bool`;
    `\j:idx. beal_cone_body_comap ((L:I->beal_pm) i)
               (ixprod (group_carrier ((X:idx->I->(idx)group) j i))
                       (beal_pci_raw_car ((P:idx->beal_pci_raw) j) i))
               (ixpi J (\k. ixprod (group_carrier (X k i))
                                   (beal_pci_raw_car (P k) i)))
               (beal_pci_raw_body (P j) i) (\z. ixapp J z j)`;
    `\z:idx. ixfun J (\j:idx. ixpair (ixapp J (ixfst z) j)
                                     (ixapp J (ixsnd z) j))`]
   BEAL_CONE_BODY_COMAP_SUM) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [X_GEN_TAC `j:idx` THEN DISCH_TAC THEN
      FIRST_X_ASSUM(STRIP_ASSUME_TAC o C MATCH_MP (ASSUME `(j:idx) IN J`)) THEN
      BEAL_PC_TYPING_TAC[];
      BEAL_PC_TYPING_TAC[]];
    REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC] THEN
  MATCH_MP_TAC BEAL_CONE_PRICE_SUM_CONGR THEN ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `j:idx` THEN DISCH_TAC THEN
  FIRST_X_ASSUM(STRIP_ASSUME_TAC o C MATCH_MP (ASSUME `(j:idx) IN J`)) THEN
  BEAL_PC_BODY_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Proof tools of this file (OCaml helpers).                                 *)
(* ------------------------------------------------------------------------- *)

(* Asymptotic linear arithmetic from the asymptotic relations among the      *)
(* assumptions, after rewriting them and the goal with rw and making bound   *)
(* variables canonical                                                       *)
let beal_pci_probe_products_asym_tac (rw:thm list) : tactic =
  BEAL_ASYM_CANON_ARITH_TAC rw [];;

let BEAL_PCI_PROBE_LEN_PI = prove
 (`!(u:(I)net) (L:I->beal_pm) si J (Y:idx->I->(idx)group) Q.
        beal_pc_series (u,L) /\ FINITE J /\
        (!j. j IN J ==> beal_pci_probe u L si (Y j) (Q j))
        ==> beal_asym_eq u
              (beal_pci_probe_len u L si (\i. beal_ix_pi_group J (\j. Y j i))
                 (beal_pci_probe_pi u L si J Y Q))
              (\i. sum J (\j. beal_pci_probe_len u L si (Y j) (Q j) i))`,
  let ps = vsubst
   [`\j:idx. beal_pci_probe_rep (u:(I)net) (L:I->beal_pm) si
               ((Y:idx->I->(idx)group) j) (Q j)`,`p:idx->beal_pci_raw`] in
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN (ps
   `!j:idx. j IN J
            ==> beal_pci_raw (u:(I)net) (L:I->beal_pm)
                  ((Y:idx->I->(idx)group) j) ((p:idx->beal_pci_raw) j)`)
  ASSUME_TAC THENL
   [ASM_SMT_TAC[BEAL_PCI_PROBE_REP];
    RULE_ASSUM_TAC BETA_RULE] THEN
  MP_TAC(ISPECL (map ps
   [`u:(I)net`; `L:I->beal_pm`; `J:idx->bool`; `Y:idx->I->(idx)group`;
    `p:idx->beal_pci_raw`]) BEAL_PCI_RAW_PI) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
  MP_TAC(ISPECL (map ps
   [`u:(I)net`; `L:I->beal_pm`; `si:beal_sector`;
    `\i:I. beal_ix_pi_group J (\j:idx. (Y:idx->I->(idx)group) j i)`;
    `beal_pci_raw_pi (L:I->beal_pm) J Y (p:idx->beal_pci_raw)`])
   BEAL_PCI_PROBE_LEN_MK) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
  SUBGOAL_THEN (ps
   `!j:idx. j IN J
            ==> beal_pci_ctx (u:(I)net) (L:I->beal_pm)
                  (beal_pci_raw_port ((Y:idx->I->(idx)group) j)
                                     ((p:idx->beal_pci_raw) j) si)`)
  ASSUME_TAC THENL
   [ASM_SMT_TAC[BEAL_PCI_RAW_PORT];
    RULE_ASSUM_TAC BETA_RULE] THEN
  MP_TAC(ISPECL (map ps
   [`u:(I)net`; `L:I->beal_pm`;
    `\i:I. beal_ix_pi_group J (\j:idx. (Y:idx->I->(idx)group) j i)`;
    `beal_pci_raw_pi (L:I->beal_pm) J Y (p:idx->beal_pci_raw)`;
    `si:beal_sector`]) BEAL_PCI_RAW_PORT) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  MP_TAC(ISPECL (map ps
   [`u:(I)net`; `L:I->beal_pm`; `si:beal_sector`; `J:idx->bool`;
    `Y:idx->I->(idx)group`; `p:idx->beal_pci_raw`]) BEAL_PCI_RAW_PORT_PI) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
  MP_TAC(ISPECL (map ps
   [`u:(I)net`; `L:I->beal_pm`; `J:idx->bool`;
    `\j:idx. beal_pci_raw_port ((Y:idx->I->(idx)group) j)
                               ((p:idx->beal_pci_raw) j) si`])
   BEAL_PCI_CTX_PI) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  MP_TAC(ISPECL (map ps
   [`u:(I)net`; `L:I->beal_pm`;
    `beal_pci_ctx_pi (L:I->beal_pm) J
       (\j:idx. beal_pci_raw_port ((Y:idx->I->(idx)group) j)
                                  ((p:idx->beal_pci_raw) j) si)`;
    `beal_pci_raw_port
       (\i:I. beal_ix_pi_group J (\j:idx. (Y:idx->I->(idx)group) j i))
       (beal_pci_raw_pi (L:I->beal_pm) J Y (p:idx->beal_pci_raw)) si`;
    `\(i:I) (z:idx). ixfun J (\j:idx. ixpair (ixapp J (ixfst z) j)
                                            (ixapp J (ixsnd z) j))`])
   BEAL_PCI_CTX_ISO_PRICE) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
  MP_TAC(ISPECL (map ps
   [`u:(I)net`; `L:I->beal_pm`; `J:idx->bool`;
    `\j:idx. beal_pci_raw_port ((Y:idx->I->(idx)group) j)
                               ((p:idx->beal_pci_raw) j) si`])
   BEAL_PCI_CTX_PRICE_PI) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
  MP_TAC(ISPECL (map ps
   [`u:(I)net`; `L:I->beal_pm`; `J:idx->bool`; `Y:idx->I->(idx)group`;
    `p:idx->beal_pci_raw`]) BEAL_PCI_RAW_SEED_PRICE_PI) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
  FIRST_ASSUM(fun fin ->
    if fst(dest_const(fst(strip_comb(concl fin)))) = "FINITE"
    then beal_pci_probe_products_asym_tac
          [beal_pci_probe_pi; beal_pci_probe_len; beal_pci_raw_len;
           MATCH_MP SUM_SUB fin]
    else failwith "fin"));;

type_invention_error := false;;
