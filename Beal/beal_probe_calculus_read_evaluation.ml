(* ========================================================================= *)
(* The charge of a request in a context and the evaluation of a reading in   *)
(* a context.                                                                *)
(*                                                                           *)
(*   beal_pci_ctx_request L G p x          the request context: the raw      *)
(*                                         probe of p attached to G          *)
(*   beal_pci_ctx_charge L G p x           the charge of the request p in G  *)
(*   beal_pci_ctx_fills u L G p x          G supplies the request p          *)
(*   beal_pci_ctx_eval u L G A R x         the evaluation of the reading R:  *)
(*                                         the charge of its request         *)
(*                                                                           *)
(* The laws: BEAL_PCI_CTX_REQUEST_EXT, BEAL_PCI_CTX_FILLS_REQUEST,           *)
(* BEAL_PCI_READ_MK_LE_IFF, BEAL_PCI_CTX_CHARGE_LE_ADD, _CHARGE_MONO,        *)
(* _EVAL_MK, _EVAL_MONO, _EVAL_NONNEG, _EVAL_BOT, _EVAL_MK_SUP, _EVAL_SUP,   *)
(* BEAL_PCI_READ_LE_OF_EVAL, BEAL_PCI_CTX_ISO_EVAL; and                      *)
(* BEAL_PCI_CTX_REQUEST: the request context is a context, on the products   *)
(* of the carriers of G and of the raw probe of p (from BEAL_PCI_CTX_ATT of  *)
(* Beal/beal_probe_calculus_raw_probes.ml).                                  *)
(*                                                                           *)
(* Encoding: the general rules (finite types are finite sets of idx; the     *)
(* series is the two arguments u:(I)net, L:I->beal_pm; maps between          *)
(* families are x:I->idx->idx, meaningful on the carriers; equivalences are  *)
(* maps with BIJ; asymptotic quantities are representatives I->real with     *)
(* beal_asym_eq u, beal_asym_le u) are in the header of                      *)
(* Beal/beal_probe_calculus_raw_probes.ml. beal_pci_ctx_charge and           *)
(* beal_pci_ctx_eval are representatives I->real: every equation or          *)
(* inequality between them is beal_asym_eq u, beal_asym_le u; sums are       *)
(* taken at the indices and 0 is \i. &0.                                     *)
(* - Typing in the statements: beal_pc_series (u,L); beal_pci_ctx u L G for  *)
(*   every context; beal_pci_request u L (carriers of A) p for every         *)
(*   request; beal_pci_read u L A R for every reading; beal_pc_envs A (the   *)
(*   letters are finite and nonempty) where no reading gives it; the map x   *)
(*   is typed on the carriers of G at every index.                           *)
(* - THE UNIVERSE. BEAL_PCI_READ_MK_LE_IFF, BEAL_PCI_CTX_CHARGE_LE_ADD and   *)
(*   BEAL_PCI_READ_LE_OF_EVAL quantify over the contexts on subsets of idx   *)
(*   (beal_pci_ctx u L H), with the typing of the map as a hypothesis. In    *)
(*   BEAL_PCI_CTX_CHARGE_LE_ADD and BEAL_PCI_READ_LE_OF_EVAL the quantifier  *)
(*   stands in a HYPOTHESIS; the proofs use the hypothesis only at contexts  *)
(*   built from the given ones by beal_pci_ctx_att                           *)
(*   (beal_pci_ctx_request L G q x) or given by the quantifier of            *)
(*   beal_pci_ctx_supplies.                                                  *)
(* - BEAL_PCI_CTX_REQUEST_EXT, BEAL_PCI_CTX_FILLS_REQUEST: X is any family   *)
(*   of sets.                                                                *)
(* - BEAL_PCI_CTX_CHARGE_LE_ADD: no beal_pc_envs A.                          *)
(* - BEAL_PCI_CTX_ISO_EVAL: the isomorphism is the predicate                 *)
(*   beal_pci_ctx_iso u L G H f; f maps the carriers of H to those of G.     *)
(* - The context of the second term on the right side of                     *)
(*   BEAL_PCI_CTX_EVAL_MK_SUP and BEAL_PCI_CTX_EVAL_SUP is the request       *)
(*   context beal_pci_ctx_request L G p x, with the map                      *)
(*   \i z. x i (ixfst z).                                                    *)
(*                                                                           *)
(* The cost laws: no statement of this file mentions them and no proof of    *)
(* the file cites one; they enter through the theorems of the files below.   *)
(* The file has no needs line for Beal/beal_cone.ml (it is loaded by the     *)
(* files below: Beal/beal_probe_calculus_free_probes.ml).                    *)
(* Inputs: Beal/beal_probe_calculus_read_logic.ml.                           *)
(* Proofs. BEAL_PCI_CTX_FILLS_REQUEST is proved from                         *)
(* BEAL_PCI_CTX_SUPPLIES_ATT_SELF; BEAL_PCI_CTX_CHARGE_MONO from             *)
(* BEAL_PCI_READ_MK_LE_IFF and BEAL_PCI_CTX_CHARGE_LE_ADD;                   *)
(* BEAL_PCI_CTX_EVAL_MK and _EVAL_MONO from BEAL_PCI_CTX_CHARGE_MONO;        *)
(* _EVAL_NONNEG from BEAL_PCI_CTX_INC_NONNEG; _EVAL_BOT from                 *)
(* BEAL_PCI_CTX_EVAL_MK; _EVAL_SUP from BEAL_PCI_CTX_EVAL_MK_SUP;            *)
(* BEAL_PCI_CTX_ISO_EVAL from BEAL_PCI_CTX_ISO_INC. The proofs use           *)
(* BEAL_PCI_CTX_ATT (Beal/beal_probe_calculus_raw_probes.ml),                *)
(* BEAL_PCI_CTX_ATT_EXT, _CTX_SUPPLIES_INC, _CTX_ISO_INC, _CTX_INC_SWAP,     *)
(* _CTX_SUPPLIES_EXT (Beal/beal_probe_calculus_attachment.ml),               *)
(* BEAL_PCI_CTX_SUPPLIES_ATT_SELF, _CTX_SUPPLIES_CONST                       *)
(* (Beal/beal_probe_calculus_occurrence.ml), BEAL_PCI_CTX_INC_NONNEG         *)
(* (Beal/beal_probe_calculus_decoupling.ml), BEAL_PCI_RAW_TAP                *)
(* (Beal/beal_probe_calculus_constructors.ml),                               *)
(* BEAL_PCI_WORLD_SUPPLIES_IFF_CTX                                           *)
(* (Beal/beal_probe_calculus_saturation_transport.ml),                       *)
(* BEAL_PCI_CTX_INC_PROD (Beal/beal_probe_calculus_raw_products.ml),         *)
(* BEAL_PCI_CTX_ASSIGNS_EXT (Beal/beal_probe_calculus_free_probes.ml),       *)
(* BEAL_PCI_READ_MK_JOIN, _READ_MK_REP                                       *)
(* (Beal/beal_probe_calculus_read_logic.ml).                                 *)
(* Lemmas: BEAL_PCI_EVALUATION_REQUEST_FACTS (the request context with the   *)
(* pulled-back assignment: from BEAL_PCI_CTX_REQUEST_EXT and                 *)
(* BEAL_PCI_CTX_FILLS_REQUEST), BEAL_PCI_EVALUATION_ARITH2 (the linear       *)
(* arithmetic of BEAL_PCI_CTX_EVAL_MK_SUP on variables: BEAL_ASYM_ARITH_TAC  *)
(* does not identify alpha-equivalent sequences; BEAL_PCI_CTX_EVAL_MK_SUP    *)
(* applies it by MATCH_MP_TAC, BEAL_PCI_CTX_CHARGE_LE_ADD has its step by    *)
(* BEAL_ASYM_CANON_ARITH_TAC, which makes them equal).                       *)
(* Arithmetic priority: real.                                                *)
(* ========================================================================= *)
(* Pruned for this repository: 20 of the 21 theorems of this file are kept.  *)

type_invention_error := false;;
needs "Beal/pbeal_prelude.ml";;
needs "Beal/beal_prelude.ml";;
needs "Beal/beal_probe_calculus_read_logic.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* The definitions.                                                          *)
(* ------------------------------------------------------------------------- *)

let beal_pci_ctx_request = new_definition
 `beal_pci_ctx_request (L:I->beal_pm) (G:beal_pci_ctx) (p:beal_pci_request)
                      (x:I->idx->idx) =
    beal_pci_ctx_att L (beal_pci_request_grp p) G (beal_pci_request_raw p)
      (\i z. beal_pci_request_fun p i (x i z))`;;

let beal_pci_ctx_charge = new_definition
 `beal_pci_ctx_charge (L:I->beal_pm) (G:beal_pci_ctx) (p:beal_pci_request)
                     (x:I->idx->idx) =
    beal_pci_ctx_inc L (beal_pci_request_grp p) G (beal_pci_request_raw p)
      (\i z. beal_pci_request_fun p i (x i z))`;;

let beal_pci_ctx_fills = new_definition
 `beal_pci_ctx_fills (u:(I)net) (L:I->beal_pm) (G:beal_pci_ctx)
                    (p:beal_pci_request) (x:I->idx->idx) <=>
    beal_pci_ctx_supplies u L (beal_pci_request_grp p) G (beal_pci_request_raw p)
      (\i z. beal_pci_request_fun p i (x i z))`;;

(* The evaluation of a reading R on A in the context G *)
let beal_pci_ctx_eval = new_definition
 `beal_pci_ctx_eval (u:(I)net) (L:I->beal_pm) (G:beal_pci_ctx) (A:I->beal_env)
                   (R:beal_probe) (x:I->idx->idx) =
    beal_pci_ctx_charge L G (beal_pci_read_rep u L A R) x`;;

(* ------------------------------------------------------------------------- *)
(* Typing: beal_pci_ctx_request L G p x is a context, on the products of     *)
(* the carriers of G and of the raw probe of p (the request context is       *)
(* beal_pci_ctx_att of the raw probe of p; BEAL_PCI_CTX_ATT).                *)
(* ------------------------------------------------------------------------- *)

let BEAL_PCI_CTX_REQUEST = prove
 (`!(u:(I)net) (L:I->beal_pm) X G p x.
        beal_pc_series (u,L) /\ beal_pci_ctx u L G /\
        beal_pci_request u L X p /\
        (!i c. c IN beal_pci_ctx_car G i ==> x i c IN X i)
        ==> beal_pci_ctx u L (beal_pci_ctx_request L G p x) /\
            beal_pci_ctx_car (beal_pci_ctx_request L G p x) =
            (\i. ixprod (beal_pci_ctx_car G i)
                        (beal_pci_raw_car (beal_pci_request_raw p) i))`,
  ASM_SMT_TAC[beal_pci_request; beal_pci_ctx_request; BEAL_PCI_CTX_ATT]);;

(* ------------------------------------------------------------------------- *)
(* The laws.                                                                 *)
(* ------------------------------------------------------------------------- *)

(* X is the family of the letters; no finiteness *)
let BEAL_PCI_CTX_REQUEST_EXT = prove
 (`!(u:(I)net) (L:I->beal_pm) X G p x.
        beal_pc_series (u,L) /\ beal_pci_ctx u L G /\
        beal_pci_request u L X p /\
        (!i c. c IN beal_pci_ctx_car G i ==> x i c IN X i)
        ==> beal_pci_ctx_ext u L G (beal_pci_ctx_request L G p x) (\i. ixfst)`,
  ASM_SMT_TAC[beal_pci_request; beal_pci_ctx_request; BEAL_PCI_CTX_ATT_EXT]);;

let BEAL_PCI_CTX_FILLS_REQUEST = prove
 (`!(u:(I)net) (L:I->beal_pm) X G p x.
        beal_pc_series (u,L) /\ beal_pci_ctx u L G /\
        beal_pci_request u L X p /\
        (!i c. c IN beal_pci_ctx_car G i ==> x i c IN X i)
        ==> beal_pci_ctx_fills u L (beal_pci_ctx_request L G p x) p
              (\i z. x i (ixfst z))`,
  ASM_SIMP_TAC[beal_pci_request; beal_pci_ctx_fills; beal_pci_ctx_request;
    BEAL_PCI_CTX_SUPPLIES_ATT_SELF]);;

(* The quantifier is over the contexts on subsets of idx *)
let BEAL_PCI_READ_MK_LE_IFF = prove
 (`!(u:(I)net) (L:I->beal_pm) A p q.
        beal_pc_series (u,L) /\ beal_pc_envs A /\
        beal_pci_request u L (\i. beal_cone_env_carrier (A i)) p /\
        beal_pci_request u L (\i. beal_cone_env_carrier (A i)) q
        ==> (beal_pci_read_le (beal_pci_read_mk u L A p)
                              (beal_pci_read_mk u L A q) <=>
             !G x. beal_pci_ctx u L G /\
                   (!i c. c IN beal_pci_ctx_car G i
                          ==> x i c IN beal_cone_env_carrier (A i)) /\
                   beal_pci_ctx_assigns u L G A x /\
                   beal_pci_ctx_fills u L G q x
                   ==> beal_pci_ctx_fills u L G p x)`,
  ASM_SIMP_TAC[beal_pci_read_le; beal_pci_read_mk; beal_pci_ctx_fills;
    BEAL_PCI_WORLD_SUPPLIES_IFF_CTX; beal_pci_request]);;

(* The request context with the pulled-back assignment (used in              *)
(* BEAL_PCI_CTX_CHARGE_LE_ADD and BEAL_PCI_CTX_EVAL_MK_SUP)                  *)
let BEAL_PCI_EVALUATION_REQUEST_FACTS = prove
 (`!(u:(I)net) (L:I->beal_pm) A G p x.
        beal_pc_series (u,L) /\ beal_pci_ctx u L G /\
        beal_pci_request u L (\i. beal_cone_env_carrier (A i)) p /\
        (!i c. c IN beal_pci_ctx_car G i
               ==> x i c IN beal_cone_env_carrier (A i)) /\
        beal_pci_ctx_assigns u L G A x
        ==> beal_pci_ctx u L (beal_pci_ctx_request L G p x) /\
            (!i c. c IN beal_pci_ctx_car (beal_pci_ctx_request L G p x) i
                   ==> x i (ixfst c) IN beal_cone_env_carrier (A i)) /\
            beal_pci_ctx_assigns u L (beal_pci_ctx_request L G p x) A
              (\i z. x i (ixfst z)) /\
            beal_pci_ctx_fills u L (beal_pci_ctx_request L G p x) p
              (\i z. x i (ixfst z))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`u:(I)net`; `L:I->beal_pm`; `\i:I. beal_cone_env_carrier (A i)`;
    `G:beal_pci_ctx`; `p:beal_pci_request`; `x:I->idx->idx`]
   BEAL_PCI_CTX_REQUEST) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  REPEAT CONJ_TAC THENL
   [ASM_SMT_TAC[TR_BASIC_IXPROD_FST_SND];
    ASM_SMT_TAC[BEAL_PCI_CTX_ASSIGNS_EXT; BEAL_PCI_CTX_REQUEST_EXT];
    ASM_SMT_TAC[BEAL_PCI_CTX_FILLS_REQUEST]]);;

(* No beal_pc_envs A; the inner quantifier is over the contexts H and maps   *)
(* y                                                                         *)
let BEAL_PCI_CTX_CHARGE_LE_ADD = prove
 (`!(u:(I)net) (L:I->beal_pm) A G p q x d.
        beal_pc_series (u,L) /\ beal_pci_ctx u L G /\
        beal_pci_request u L (\i. beal_cone_env_carrier (A i)) p /\
        beal_pci_request u L (\i. beal_cone_env_carrier (A i)) q /\
        (!i c. c IN beal_pci_ctx_car G i
               ==> x i c IN beal_cone_env_carrier (A i)) /\
        beal_pci_ctx_assigns u L G A x /\
        (!H y. beal_pci_ctx u L H /\
               (!i c. c IN beal_pci_ctx_car H i
                      ==> y i c IN beal_cone_env_carrier (A i)) /\
               beal_pci_ctx_assigns u L H A y /\
               beal_pci_ctx_fills u L H q y
               ==> beal_asym_le u (beal_pci_ctx_charge L H p y) d)
        ==> beal_asym_le u (beal_pci_ctx_charge L G p x)
                           (\i. beal_pci_ctx_charge L G q x i + d i)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `beal_pci_raw (u:(I)net) (L:I->beal_pm) (beal_pci_request_grp p)
                 (beal_pci_request_raw (p:beal_pci_request)) /\
    beal_pci_raw u L (beal_pci_request_grp q)
                 (beal_pci_request_raw (q:beal_pci_request)) /\
    (!i c. c IN beal_pci_ctx_car (G:beal_pci_ctx) i
           ==> beal_pci_request_fun p i ((x:I->idx->idx) i c) IN
               group_carrier (beal_pci_request_grp p i)) /\
    (!i c. c IN beal_pci_ctx_car (G:beal_pci_ctx) i
           ==> beal_pci_request_fun q i ((x:I->idx->idx) i c) IN
               group_carrier (beal_pci_request_grp q i))`
  STRIP_ASSUME_TAC THENL
   [RULE_ASSUM_TAC(REWRITE_RULE[beal_pci_request]) THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPECL
   [`beal_pci_ctx_request (L:I->beal_pm) G q x`;
    `\(i:I) (z:idx). (x:I->idx->idx) i (ixfst z)`]) THEN
  ANTS_TAC THENL
   [ASM_SMT_TAC[BEAL_PCI_EVALUATION_REQUEST_FACTS];
    DISCH_TAC] THEN
  MP_TAC(ISPECL
   [`u:(I)net`; `L:I->beal_pm`;
    `beal_pci_request_grp (q:beal_pci_request)`;
    `beal_pci_request_grp (p:beal_pci_request)`; `G:beal_pci_ctx`;
    `beal_pci_request_raw (q:beal_pci_request)`;
    `beal_pci_request_raw (p:beal_pci_request)`;
    `\(i:I) (z:idx). beal_pci_request_fun (q:beal_pci_request) i
                       ((x:I->idx->idx) i z)`;
    `\(i:I) (z:idx). beal_pci_request_fun (p:beal_pci_request) i
                       ((x:I->idx->idx) i z)`]
   BEAL_PCI_CTX_INC_SWAP) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL
   [`u:(I)net`; `L:I->beal_pm`;
    `beal_pci_request_grp (q:beal_pci_request)`;
    `beal_pci_ctx_att (L:I->beal_pm) (beal_pci_request_grp p) G
       (beal_pci_request_raw (p:beal_pci_request))
       (\i z. beal_pci_request_fun p i ((x:I->idx->idx) i z))`;
    `beal_pci_request_raw (q:beal_pci_request)`;
    `\(i:I) (z:idx). beal_pci_request_fun (q:beal_pci_request) i
                       ((x:I->idx->idx) i (ixfst z))`]
   BEAL_PCI_CTX_INC_NONNEG) THEN
  ANTS_TAC THENL
   [ASM_SMT_TAC[BEAL_PCI_CTX_ATT; TR_BASIC_IXPROD_FST_SND];
    DISCH_TAC] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[beal_pci_ctx_charge; beal_pci_ctx_request]) THEN
  REWRITE_TAC[beal_pci_ctx_charge] THEN
  BEAL_ASYM_CANON_ARITH_TAC [] []);;

let BEAL_PCI_CTX_CHARGE_MONO = prove
 (`!(u:(I)net) (L:I->beal_pm) A G p q x.
        beal_pc_series (u,L) /\ beal_pc_envs A /\ beal_pci_ctx u L G /\
        beal_pci_request u L (\i. beal_cone_env_carrier (A i)) p /\
        beal_pci_request u L (\i. beal_cone_env_carrier (A i)) q /\
        (!i c. c IN beal_pci_ctx_car G i
               ==> x i c IN beal_cone_env_carrier (A i)) /\
        beal_pci_ctx_assigns u L G A x /\
        beal_pci_read_le (beal_pci_read_mk u L A p) (beal_pci_read_mk u L A q)
        ==> beal_asym_le u (beal_pci_ctx_charge L G p x)
                           (beal_pci_ctx_charge L G q x)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`u:(I)net`; `L:I->beal_pm`; `A:I->beal_env`; `G:beal_pci_ctx`;
    `p:beal_pci_request`; `q:beal_pci_request`; `x:I->idx->idx`;
    `\i:I. &0`] BEAL_PCI_CTX_CHARGE_LE_ADD) THEN
  ASM_REWRITE_TAC[REAL_ADD_RID; ETA_AX] THEN ASM_SMT_TAC[BEAL_PCI_READ_MK_LE_IFF;
    beal_pci_ctx_fills; beal_pci_ctx_charge; BEAL_PCI_CTX_SUPPLIES_INC;
    beal_pci_request; beal_asym_eq]);;

let BEAL_PCI_CTX_EVAL_MK = prove
 (`!(u:(I)net) (L:I->beal_pm) A G p x.
        beal_pc_series (u,L) /\ beal_pc_envs A /\ beal_pci_ctx u L G /\
        beal_pci_request u L (\i. beal_cone_env_carrier (A i)) p /\
        (!i c. c IN beal_pci_ctx_car G i
               ==> x i c IN beal_cone_env_carrier (A i)) /\
        beal_pci_ctx_assigns u L G A x
        ==> beal_asym_eq u
              (beal_pci_ctx_eval u L G A (beal_pci_read_mk u L A p) x)
              (beal_pci_ctx_charge L G p x)`,
  ASM_SMT_TAC[beal_pci_ctx_eval; BEAL_PCI_READ_REP; BEAL_PCI_READ_MK_REP;
    BEAL_PCI_READ_MK; beal_asym_eq; BEAL_PCI_CTX_CHARGE_MONO;
    BEAL_PCI_READ_LE_REFL]);;

let BEAL_PCI_CTX_EVAL_MONO = prove
 (`!(u:(I)net) (L:I->beal_pm) A G R S x.
        beal_pc_series (u,L) /\ beal_pci_ctx u L G /\
        beal_pci_read u L A R /\ beal_pci_read u L A S /\
        (!i c. c IN beal_pci_ctx_car G i
               ==> x i c IN beal_cone_env_carrier (A i)) /\
        beal_pci_ctx_assigns u L G A x /\ beal_pci_read_le R S
        ==> beal_asym_le u (beal_pci_ctx_eval u L G A R x)
                           (beal_pci_ctx_eval u L G A S x)`,
  ASM_SMT_TAC[beal_pci_ctx_eval; BEAL_PCI_CTX_CHARGE_MONO; BEAL_PCI_READ_REP;
    BEAL_PCI_READ_MK_REP; BEAL_PCI_READ_ENVS]);;

let BEAL_PCI_CTX_EVAL_NONNEG = prove
 (`!(u:(I)net) (L:I->beal_pm) A G R x.
        beal_pc_series (u,L) /\ beal_pci_ctx u L G /\
        beal_pci_read u L A R /\
        (!i c. c IN beal_pci_ctx_car G i
               ==> x i c IN beal_cone_env_carrier (A i))
        ==> beal_asym_le u (\i. &0) (beal_pci_ctx_eval u L G A R x)`,
  ASM_SMT_TAC[beal_pci_ctx_eval; beal_pci_ctx_charge; BEAL_PCI_READ_REP;
    beal_pci_request; BEAL_PCI_CTX_INC_NONNEG]);;

let BEAL_PCI_CTX_EVAL_BOT = prove
 (`!(u:(I)net) (L:I->beal_pm) A G x.
        beal_pc_series (u,L) /\ beal_pc_envs A /\ beal_pci_ctx u L G /\
        (!i c. c IN beal_pci_ctx_car G i
               ==> x i c IN beal_cone_env_carrier (A i)) /\
        beal_pci_ctx_assigns u L G A x
        ==> beal_asym_eq u
              (beal_pci_ctx_eval u L G A (beal_pci_read_bot u L A) x)
              (\i. &0)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[beal_pci_read_bot] THEN
  TRANS_TAC BEAL_ASYM_EQ_TRANS `beal_pci_ctx_charge (L:I->beal_pm) G
    (beal_pci_request_empty L) x` THEN
  ASM_SIMP_TAC[beal_pci_ctx_charge; BEAL_PCI_REQUEST_EMPTY_CLAUSES;
    BEAL_PCI_RAW_TAP; beal_pc_groups; BEAL_IX_UNIT_GROUP; FINITE_SING;
    BEAL_PCI_CTX_SUPPLIES_INC; IN_SING; BEAL_PCI_CTX_SUPPLIES_CONST;
      BEAL_PCI_CTX_EVAL_MK; BEAL_PCI_REQUEST_EMPTY]);;

(* The linear arithmetic of BEAL_PCI_CTX_EVAL_MK_SUP                         *)
let BEAL_PCI_EVALUATION_ARITH2 = prove
 (`!(u:(I)net) e j e2 c1 c2.
        beal_asym_eq u e j /\ beal_asym_eq u e2 c2 /\
        beal_asym_eq u j (\i. c1 i + c2 i)
        ==> beal_asym_eq u e (\i. c1 i + e2 i)`,
  REPEAT STRIP_TAC THEN BEAL_ASYM_ASM_ARITH_TAC[]);;

(* Evaluate the sup by requesting the first ticket *)
let BEAL_PCI_CTX_EVAL_MK_SUP = prove
 (`!(u:(I)net) (L:I->beal_pm) A G p S x.
        beal_pc_series (u,L) /\ beal_pc_envs A /\ beal_pci_ctx u L G /\
        beal_pci_request u L (\i. beal_cone_env_carrier (A i)) p /\
        beal_pci_read u L A S /\
        (!i c. c IN beal_pci_ctx_car G i
               ==> x i c IN beal_cone_env_carrier (A i)) /\
        beal_pci_ctx_assigns u L G A x
        ==> beal_asym_eq u
              (beal_pci_ctx_eval u L G A
                 (beal_pci_read_sup u L A (beal_pci_read_mk u L A p) S) x)
              (\i. beal_pci_ctx_charge L G p x i +
                   beal_pci_ctx_eval u L (beal_pci_ctx_request L G p x) A S
                     (\i z. x i (ixfst z)) i)`,
  REPEAT STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [beal_pci_read]) THEN
  DISCH_THEN(X_CHOOSE_THEN `q:beal_pci_request`
    (CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC) o CONJUNCT2) THEN
  ASM_SIMP_TAC[GSYM BEAL_PCI_READ_MK_JOIN] THEN
  MP_TAC(SPEC_ALL BEAL_PCI_EVALUATION_REQUEST_FACTS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MATCH_MP_TAC BEAL_PCI_EVALUATION_ARITH2 THEN
  MAP_EVERY EXISTS_TAC
   [`beal_pci_ctx_charge (L:I->beal_pm) G (beal_pci_request_join L p q) x`;
    `beal_pci_ctx_charge (L:I->beal_pm) (beal_pci_ctx_request L G p x) q
       (\i z. (x:I->idx->idx) i (ixfst z))`] THEN
  REWRITE_TAC[ETA_AX] THEN REPEAT CONJ_TAC THENL
   [ASM_SMT_TAC[BEAL_PCI_CTX_EVAL_MK; BEAL_PCI_REQUEST_JOIN];
    MATCH_MP_TAC BEAL_PCI_CTX_EVAL_MK THEN ASM_REWRITE_TAC[];
    REWRITE_TAC[beal_pci_ctx_charge; beal_pci_ctx_request;
                BEAL_PCI_REQUEST_JOIN_CLAUSES] THEN
    MP_TAC(ISPECL
     [`u:(I)net`; `L:I->beal_pm`;
      `beal_pci_request_grp (p:beal_pci_request)`;
      `beal_pci_request_grp (q:beal_pci_request)`; `G:beal_pci_ctx`;
      `beal_pci_request_raw (p:beal_pci_request)`;
      `beal_pci_request_raw (q:beal_pci_request)`;
      `\(i:I) (z:idx). beal_pci_request_fun (p:beal_pci_request) i
                         ((x:I->idx->idx) i z)`;
      `\(i:I) (z:idx). beal_pci_request_fun (q:beal_pci_request) i
                         ((x:I->idx->idx) i z)`]
     BEAL_PCI_CTX_INC_PROD) THEN
    REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
    RULE_ASSUM_TAC(REWRITE_RULE[beal_pci_request]) THEN ASM_SIMP_TAC[]]);;

let BEAL_PCI_CTX_EVAL_SUP = prove
 (`!(u:(I)net) (L:I->beal_pm) A G R S x.
        beal_pc_series (u,L) /\ beal_pci_ctx u L G /\
        beal_pci_read u L A R /\ beal_pci_read u L A S /\
        (!i c. c IN beal_pci_ctx_car G i
               ==> x i c IN beal_cone_env_carrier (A i)) /\
        beal_pci_ctx_assigns u L G A x
        ==> beal_asym_eq u
              (beal_pci_ctx_eval u L G A (beal_pci_read_sup u L A R S) x)
              (\i. beal_pci_ctx_eval u L G A R x i +
                   beal_pci_ctx_eval u L
                     (beal_pci_ctx_request L G (beal_pci_read_rep u L A R) x)
                     A S (\i z. x i (ixfst z)) i)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_PCI_READ_ENVS) THEN
  MP_TAC(ISPECL
   [`u:(I)net`; `L:I->beal_pm`; `A:I->beal_env`; `G:beal_pci_ctx`;
    `beal_pci_read_rep (u:(I)net) (L:I->beal_pm) A R`; `S:beal_probe`;
    `x:I->idx->idx`] BEAL_PCI_CTX_EVAL_MK_SUP) THEN
  ASM_SIMP_TAC[BEAL_PCI_READ_REP; BEAL_PCI_READ_MK_REP; beal_pci_ctx_eval]);;

(* The hypothesis is over the contexts on subsets of idx *)
let BEAL_PCI_READ_LE_OF_EVAL = prove
 (`!(u:(I)net) (L:I->beal_pm) A R S.
        beal_pc_series (u,L) /\
        beal_pci_read u L A R /\ beal_pci_read u L A S /\
        (!G x. beal_pci_ctx u L G /\
               (!i c. c IN beal_pci_ctx_car G i
                      ==> x i c IN beal_cone_env_carrier (A i)) /\
               beal_pci_ctx_assigns u L G A x /\
               beal_asym_eq u (beal_pci_ctx_eval u L G A S x) (\i. &0)
               ==> beal_asym_le u (beal_pci_ctx_eval u L G A R x) (\i. &0))
        ==> beal_pci_read_le R S`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_PCI_READ_ENVS) THEN
  MP_TAC(SPEC_ALL BEAL_PCI_READ_MK_REP) THEN
  MP_TAC(ISPECL [`u:(I)net`; `L:I->beal_pm`; `A:I->beal_env`; `S:beal_probe`]
    BEAL_PCI_READ_MK_REP) THEN
  MP_TAC(SPEC_ALL BEAL_PCI_READ_REP) THEN
  MP_TAC(ISPECL [`u:(I)net`; `L:I->beal_pm`; `A:I->beal_env`; `S:beal_probe`]
    BEAL_PCI_READ_REP) THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC `rs = beal_pci_read_rep (u:(I)net) (L:I->beal_pm) A S` THEN
  ABBREV_TAC `rr = beal_pci_read_rep (u:(I)net) (L:I->beal_pm) A R` THEN
  DISCH_TAC THEN DISCH_TAC THEN
  DISCH_THEN(LABEL_TAC "S") THEN DISCH_THEN(LABEL_TAC "R") THEN
  SUBGOAL_THEN
   `beal_pci_read_le (beal_pci_read_mk (u:(I)net) (L:I->beal_pm) A rr)
                     (beal_pci_read_mk u L A rs)`
  MP_TAC THENL [ALL_TAC; ASM_REWRITE_TAC[]] THEN
  REMOVE_THEN "S" (K ALL_TAC) THEN REMOVE_THEN "R" (K ALL_TAC) THEN
  ASM_SIMP_TAC[BEAL_PCI_READ_MK_LE_IFF] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[beal_pci_ctx_fills] THEN
  GEN_REWRITE_TAC I [beal_pci_ctx_supplies] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[] THEN
  FIRST_X_ASSUM(MP_TAC o SPECL
   [`H:beal_pci_ctx`; `\(i:I) (d:idx). (x:I->idx->idx) i (f i d)`]) THEN
  ASM_SMT_TAC[BEAL_PCI_CTX_EVAL_NONNEG; beal_pci_ctx_eval; beal_pci_ctx_charge;
    beal_asym_eq; BEAL_PCI_CTX_ASSIGNS_EXT; BEAL_PCI_CTX_SUPPLIES_INC;
    beal_pci_request; BEAL_PCI_CTX_SUPPLIES_EXT; beal_pci_ctx_fills;
      beal_pci_ctx_ext]);;

(* f is the map of the predicate beal_pci_ctx_iso, from the carriers of H    *)
(* to those of G                                                             *)
let BEAL_PCI_CTX_ISO_EVAL = prove
 (`!(u:(I)net) (L:I->beal_pm) A G H f R x.
        beal_pc_series (u,L) /\ beal_pci_ctx u L G /\ beal_pci_ctx u L H /\
        beal_pci_ctx_iso u L G H f /\ beal_pci_read u L A R /\
        (!i c. c IN beal_pci_ctx_car G i
               ==> x i c IN beal_cone_env_carrier (A i))
        ==> beal_asym_eq u
              (beal_pci_ctx_eval u L H A R (\i z. x i (f i z)))
              (beal_pci_ctx_eval u L G A R x)`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[beal_pci_ctx_eval; beal_pci_ctx_charge] THEN
  ASM_SMT_TAC[BEAL_PCI_READ_REP; beal_pci_request; BEAL_PCI_CTX_ISO_INC]);;

type_invention_error := false;;
