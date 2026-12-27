(* ========================================================================= *)
(* Extension and isomorphism of contexts (part of the internal model of the  *)
(* probe calculus): reflexivity, transitivity, symmetry, products, shifts,   *)
(* prices.                                                                   *)
(*                                                                           *)
(* Definition: beal_pci_inv D e, the inverse of a bijection e on the         *)
(* carrier D (\c. @d. d IN D /\ e d = c), with BEAL_PCI_INV: a two-sided     *)
(* inverse on the carriers.                                                  *)
(* Theorems:                                                                 *)
(*   BEAL_PCI_CTX_EXT_TRANS, BEAL_PCI_CTX_ISO_EXT, BEAL_PCI_CTX_ISO_SYMM;    *)
(*   helpers: BEAL_PCI_CTX_EQ, BEAL_PCI_BIJ_SWAP, BEAL_PCI_ENV_IS_ISO_SWAP;  *)
(*   extension and isomorphism: BEAL_PCI_CTX_EXT_REFL, _ISO_REFL,            *)
(*     _ISO_TRANS, _PROD_EXT_LEFT, _PROD_EXT_RIGHT, _ISO_SWAP, _MORE_EXT;    *)
(*   shifting: BEAL_PCI_CTX_SHIFT_ZERO, _SHIFT_SHIFT, _EXT_SHIFT;            *)
(*   typing: BEAL_PCI_CTX_TYPED_EXT, _LOCAL_EXT, _LOCAL_CONGR, _LOCAL_CONST; *)
(*   price: BEAL_PCI_CTX_PRICE_ISO_OF_EVENTUALLY, _ISO_PRICE,                *)
(*     _ISO_PRICE_OF, _PRICE_PROD, _PRICE_SHIFT;                             *)
(*   drift: BEAL_PCI_DRIFT_PROD, BEAL_PCI_DRIFT_ATOM.                        *)
(*                                                                           *)
(* Encoding: the general rules (finite types are finite sets of idx; the     *)
(* series is the two arguments u:(I)net, L:I->beal_pm; maps between          *)
(* families are x:I->idx->idx, meaningful on the carriers; equivalences are  *)
(* maps with BIJ; asymptotic quantities are representatives I->real with     *)
(* beal_asym_eq u, beal_asym_le u) are in the header of                      *)
(* Beal/beal_probe_calculus_raw_probes.ml.                                   *)
(* - BEAL_PCI_CTX_LOCAL_CONGR: the hypothesis that the maps are eventually   *)
(*   equal is agreement on the carrier.                                      *)
(* - BEAL_PCI_CTX_ISO_TRANS, _ISO_SWAP: the composite and the swap are the   *)
(*   maps \i c. e i (d i c) and \i p. ixpair (ixsnd p) (ixfst p).            *)
(* - BEAL_PCI_CTX_SHIFT_ZERO, _SHIFT_SHIFT are equations of contexts, that   *)
(*   is of pairs. They hold because a context has a body at                  *)
(*   EVERY index (the conjunct of beal_pci_ctx), so the body equations hold  *)
(*   at every index and not only eventually.                                 *)
(* - BEAL_PCI_CTX_LOCAL_CONST: the typing of x is the hypothesis !i. x i IN  *)
(*   beal_cone_env_carrier (A i) (needed: beal_cone_env_rel is false         *)
(*   outside the carrier).                                                   *)
(* - BEAL_PCI_CTX_PRICE_ISO_OF_EVENTUALLY: the isomorphism of the            *)
(*   environments is ?e. beal_cone_env_is_iso .. e (it contains BIJ).        *)
(* - BEAL_PCI_DRIFT_PROD, BEAL_PCI_DRIFT_ATOM: a price model is given by     *)
(*   the hypothesis beal_cone_price_model M for a variable M:beal_pm that    *)
(*   the conclusion does not mention, as in BEAL_CONE_COSTS_DRIFT. The       *)
(*   logarithm of the number of elements of X is lib_rlog(&(CARD X)) (X      *)
(*   finite nonempty).                                                       *)
(* - BEAL_PCI_CTX_TYPED_EXT, _LOCAL_EXT, _LOCAL_CONGR, _LOCAL_CONST are      *)
(*   proved without validity hypotheses.                                     *)
(* Proofs. From BEAL_PCI_CTX_EXT_REFL on they use the tactics of             *)
(* Beal/beal_probe_calculus_support.ml (BEAL_PCI_FACTS_TAC,                  *)
(* BEAL_PC_TYPING_TAC, BEAL_PC_BODY_TAC) and are examples of their use.      *)
(* The proofs of the statements on price and drift use the cost laws         *)
(* BEAL_CONE_COSTS_COST_ISO, _COST_PROD, _COST_SHIFT, _DRIFT of              *)
(* Beal/beal_cone.ml (no load cycle: the cone files do not load probe        *)
(* files). The two drift statements rest on BEAL_CONE_COSTS_DRIFT (the       *)
(* drift of an environment does not depend on the rows that present it), on  *)
(* BEAL_CONE_ROWS_ENV_PROD, _ATOM and on the chosen rows of an environment   *)
(* (BEAL_CONE_ENV_ROWS_ENV, BEAL_CONE_ENVIRONMENT_ROWS).                     *)
(* Inputs: Beal/beal_probe_calculus_raw_probes.ml and the cost laws          *)
(* (Beal/beal_cone.ml).                                                      *)
(* Arithmetic priority: real.                                                *)
(* ========================================================================= *)
(* Pruned for this repository: 29 of the 32 theorems of this file are kept.  *)

type_invention_error := false;;
needs "Beal/pbeal_prelude.ml";;
needs "Beal/beal_prelude.ml";;
needs "Beal/beal_probe_calculus_raw_probes.ml";;
needs "Beal/beal_cone.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* Extension is transitive.                                                  *)
(* ------------------------------------------------------------------------- *)

let BEAL_PCI_CTX_EXT_TRANS = prove
 (`!(u:(I)net) (L:I->beal_pm) G H K f g.
        beal_pc_series (u,L) /\ beal_pci_ctx u L G /\ beal_pci_ctx u L H /\
        beal_pci_ctx u L K /\
        beal_pci_ctx_ext u L G H f /\ beal_pci_ctx_ext u L H K g
        ==> beal_pci_ctx_ext u L G K (\i c. f i (g i c))`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[BEAL_PC_SERIES_PAIR; beal_pci_ctx; beal_pci_ctx_ext;
              beal_pci_ctx_local] THEN
  STRIP_TAC THEN REPEAT CONJ_TAC THENL
   [ASM_SIMP_TAC[];
    BEAL_PCI_EVENTUALLY_TAC THEN ASM_SIMP_TAC[BEAL_CONE_ENV_LOCAL_COMP; ETA_AX];
    BEAL_PCI_EVENTUALLY_TAC THEN ASM_SMT_TAC[BEAL_CONE_BODY_ADD;
      BEAL_CONE_BODY_COMAP; BEAL_CONE_BODY_COMAP_ADD; BEAL_CONE_BODY_COMAP_COMAP;
      BEAL_CONE_BODY_ADD_ASSOC]]);;

(* ------------------------------------------------------------------------- *)
(* An isomorphism of contexts is an extension (uses                          *)
(* BEAL_CONE_ENV_IS_ISO_LOCAL, BEAL_CONE_BODY_ZERO, _ADD_RZERO, _COMAP).     *)
(* ------------------------------------------------------------------------- *)

let BEAL_PCI_CTX_ISO_EXT = prove
 (`!(u:(I)net) (L:I->beal_pm) G H e.
        beal_pc_series (u,L) /\ beal_pci_ctx u L G /\ beal_pci_ctx u L H /\
        beal_pci_ctx_iso u L G H e
        ==> beal_pci_ctx_ext u L G H e`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[BEAL_PC_SERIES_PAIR; beal_pci_ctx; beal_pci_ctx_iso; beal_pci_ctx_ext;
              beal_pci_ctx_local] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN
   `!i d. d IN beal_pci_ctx_car (H:beal_pci_ctx) i
          ==> (e:I->idx->idx) i d IN beal_pci_ctx_car (G:beal_pci_ctx) i`
  ASSUME_TAC THENL
   [RULE_ASSUM_TAC(REWRITE_RULE[BIJ; INJ]) THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [BEAL_PCI_EVENTUALLY_TAC THEN ASM_SMT_TAC[BEAL_CONE_ENV_IS_ISO_LOCAL];
    BEAL_PCI_EVENTUALLY_TAC THEN ASM_SMT_TAC[BEAL_CONE_BODY_ZERO;
      BEAL_CONE_BODY_ADD_RZERO]]);;

(* ------------------------------------------------------------------------- *)
(* Isomorphism is symmetric. The inverse of a bijection on a carrier is      *)
(* beal_pci_inv (uses BEAL_CONE_ENV_IS_ISO_SYMM,                             *)
(* BEAL_CONE_BODY_COMAP_COMAP, _COMAP_ID and the congruence                  *)
(* BEAL_CONE_BODY_COMAP_CONGR of Beal/beal_cone_support_congr.ml).           *)
(* ------------------------------------------------------------------------- *)

let beal_pci_inv = new_definition
 `beal_pci_inv (D:idx->bool) (e:idx->idx) = \c. @d. d IN D /\ e d = c`;;

let BEAL_PCI_INV = prove
 (`!D C e. BIJ e D C
           ==> (!c. c IN C
                    ==> beal_pci_inv D e c IN D /\ e (beal_pci_inv D e c) = c) /\
               (!d. d IN D ==> beal_pci_inv D e (e d) = d) /\
               BIJ (beal_pci_inv D e) C D`,
  REPEAT GEN_TAC THEN REWRITE_TAC[BIJ; INJ; SURJ] THEN ASM_SMT_TAC[beal_pci_inv]);;

let BEAL_PCI_CTX_ISO_SYMM = prove
 (`!(u:(I)net) (L:I->beal_pm) G H e.
        beal_pc_series (u,L) /\ beal_pci_ctx u L G /\ beal_pci_ctx u L H /\
        beal_pci_ctx_iso u L G H e
        ==> beal_pci_ctx_iso u L H G
              (\i. beal_pci_inv (beal_pci_ctx_car H i) (e i))`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[BEAL_PC_SERIES_PAIR; beal_pci_ctx; beal_pci_ctx_iso] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN
   `!i. (!c. c IN beal_pci_ctx_car (G:beal_pci_ctx) i
             ==> beal_pci_inv (beal_pci_ctx_car (H:beal_pci_ctx) i)
                             ((e:I->idx->idx) i) c IN beal_pci_ctx_car H i /\
                 e i (beal_pci_inv (beal_pci_ctx_car H i) (e i) c) = c) /\
        (!d. d IN beal_pci_ctx_car H i
             ==> beal_pci_inv (beal_pci_ctx_car H i) (e i) (e i d) = d) /\
        BIJ (beal_pci_inv (beal_pci_ctx_car H i) (e i))
            (beal_pci_ctx_car G i) (beal_pci_ctx_car H i) /\
        (!d. d IN beal_pci_ctx_car H i ==> e i d IN beal_pci_ctx_car G i)`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[BEAL_PCI_INV];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [BEAL_PCI_EVENTUALLY_TAC THEN ASM_SMT_TAC[BEAL_CONE_ENV_IS_ISO_SYMM;
      beal_pci_ctx_car; beal_pci_ctx_env];
    BEAL_PCI_EVENTUALLY_TAC THEN ASM_SMT_TAC[BEAL_CONE_BODY_COMAP_COMAP;
      BEAL_CONE_BODY_COMAP_ID; BEAL_CONE_BODY_COMAP_CONGR]]);;

(* ------------------------------------------------------------------------- *)
(* Helpers.                                                                  *)
(* ------------------------------------------------------------------------- *)

(* Extensionality of contexts *)
let BEAL_PCI_CTX_EQ = prove
 (`!G H:beal_pci_ctx.
        G = H <=>
        beal_pci_ctx_env G = beal_pci_ctx_env H /\
        beal_pci_ctx_body G = beal_pci_ctx_body H`,
  REWRITE_TAC[beal_pci_ctx_env; beal_pci_ctx_body; GSYM PAIR_EQ]);;

(* The swap on codes: a bijection and an isomorphism of environments *)
let BEAL_PCI_BIJ_SWAP = prove
 (`!A B. BIJ (\p. ixpair (ixsnd p) (ixfst p)) (ixprod B A) (ixprod A B)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[BIJ; INJ; SURJ; IMP_CONJ;
    RIGHT_FORALL_IMP_THM] THEN
  REWRITE_TAC[TR_BASIC_FORALL_IN_IXPROD; TR_BASIC_EXISTS_IN_IXPROD;
              TR_BASIC_IXPAIR; TR_BASIC_IXPAIR_IN_IXPROD] THEN
  ASM_SMT_TAC[]);;

let BEAL_PCI_ENV_IS_ISO_SWAP = prove
 (`!A B. beal_cone_env_is_iso (beal_cone_env_prod B A)
                              (beal_cone_env_prod A B)
                              (\p. ixpair (ixsnd p) (ixfst p))`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[beal_cone_env_is_iso; BEAL_CONE_ENV_PROD; BEAL_PCI_BIJ_SWAP; IMP_CONJ;
    RIGHT_FORALL_IMP_THM] THEN
  REWRITE_TAC[TR_BASIC_FORALL_IN_IXPROD] THEN
  ASM_SMT_TAC[TR_BASIC_IXPAIR; BEAL_CONE_ENV_PROD]);;

(* ------------------------------------------------------------------------- *)
(* The remaining theorems on extension and isomorphism.                      *)
(* ------------------------------------------------------------------------- *)

let BEAL_PCI_CTX_EXT_REFL = prove
 (`!(u:(I)net) (L:I->beal_pm) G.
        beal_pc_series (u,L) /\ beal_pci_ctx u L G
        ==> beal_pci_ctx_ext u L G G (\i x. x)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN BEAL_PCI_FACTS_TAC THEN
  REWRITE_TAC[beal_pci_ctx_ext; beal_pci_ctx_local] THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC ALWAYS_EVENTUALLY THEN REWRITE_TAC[BEAL_CONE_ENV_LOCAL_ID];
    MATCH_MP_TAC ALWAYS_EVENTUALLY THEN X_GEN_TAC `i:I` THEN REWRITE_TAC[] THEN
    EXISTS_TAC `beal_cone_body_zero ((L:I->beal_pm) i)
                  (beal_pci_ctx_car (G:beal_pci_ctx) i)` THEN
    CONJ_TAC THENL [BEAL_PC_TYPING_TAC[]; BEAL_PC_BODY_TAC[]]]);;

let BEAL_PCI_CTX_ISO_REFL = prove
 (`!(u:(I)net) (L:I->beal_pm) G.
        beal_pc_series (u,L) /\ beal_pci_ctx u L G
        ==> beal_pci_ctx_iso u L G G (\i x. x)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN BEAL_PCI_FACTS_TAC THEN
  REWRITE_TAC[beal_pci_ctx_iso] THEN REPEAT CONJ_TAC THENL
   [REWRITE_TAC[BIJ; INJ; SURJ] THEN MESON_TAC[];
    ASM_SMT_TAC[ALWAYS_EVENTUALLY; beal_cone_env_is_iso; BIJ; INJ; SURJ];
    MATCH_MP_TAC ALWAYS_EVENTUALLY THEN X_GEN_TAC `i:I` THEN REWRITE_TAC[] THEN
    BEAL_PC_BODY_TAC[]]);;

(* Isomorphism is transitive: the composite is c |-> e i (d i c) *)
let BEAL_PCI_CTX_ISO_TRANS = prove
 (`!(u:(I)net) (L:I->beal_pm) G H K e d.
        beal_pc_series (u,L) /\ beal_pci_ctx u L G /\ beal_pci_ctx u L H /\
        beal_pci_ctx u L K /\
        beal_pci_ctx_iso u L G H e /\ beal_pci_ctx_iso u L H K d
        ==> beal_pci_ctx_iso u L G K (\i c. e i (d i c))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN BEAL_PCI_FACTS_TAC THEN
  REPEAT(FIRST_X_ASSUM(STRIP_ASSUME_TAC o
    GEN_REWRITE_RULE I [beal_pci_ctx_iso])) THEN
  SUBGOAL_THEN
   `(!i c. c IN beal_pci_ctx_car (H:beal_pci_ctx) i
           ==> (e:I->idx->idx) i c IN beal_pci_ctx_car (G:beal_pci_ctx) i) /\
    (!i c. c IN beal_pci_ctx_car (K:beal_pci_ctx) i
           ==> (d:I->idx->idx) i c IN beal_pci_ctx_car H i)`
  STRIP_ASSUME_TAC THENL
   [RULE_ASSUM_TAC(REWRITE_RULE[BIJ; INJ]) THEN ASM_SIMP_TAC[]; ALL_TAC] THEN
  REWRITE_TAC[beal_pci_ctx_iso] THEN REPEAT CONJ_TAC THENL
   [X_GEN_TAC `i:I` THEN
    REPEAT(FIRST_X_ASSUM(MP_TAC o SPEC `i:I` o
      check (fun th -> can (find_term (fun t -> is_const t &&
               fst(dest_const t) = "BIJ")) (concl th)))) THEN
    REWRITE_TAC[BIJ; INJ; SURJ] THEN SMT_TAC[];
    BEAL_PCI_EVENTUALLY_TAC THEN X_GEN_TAC `i:I` THEN
    ASM_SMT_TAC[BEAL_CONE_ENV_IS_ISO_TRANS];
    BEAL_PCI_EVENTUALLY_TAC THEN X_GEN_TAC `i:I` THEN STRIP_TAC THEN
    ASM_REWRITE_TAC[] THEN BEAL_PC_BODY_TAC[]]);;

let BEAL_PCI_CTX_PROD_EXT_LEFT = prove
 (`!(u:(I)net) (L:I->beal_pm) G H.
        beal_pc_series (u,L) /\ beal_pci_ctx u L G /\ beal_pci_ctx u L H
        ==> beal_pci_ctx_ext u L G (beal_pci_ctx_prod L G H) (\i. ixfst)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN BEAL_PCI_FACTS_TAC THEN
  REWRITE_TAC[beal_pci_ctx_ext; beal_pci_ctx_local;
              BEAL_PCI_CTX_PROD_CLAUSES] THEN
  REPEAT CONJ_TAC THENL
   [BEAL_PC_TYPING_TAC[];
    MATCH_MP_TAC ALWAYS_EVENTUALLY THEN REWRITE_TAC[BEAL_CONE_ENV_LOCAL_FST];
    MATCH_MP_TAC ALWAYS_EVENTUALLY THEN X_GEN_TAC `i:I` THEN REWRITE_TAC[] THEN
    EXISTS_TAC
     `beal_cone_body_comap ((L:I->beal_pm) i) (beal_pci_ctx_car H i)
        (ixprod (beal_pci_ctx_car (G:beal_pci_ctx) i)
                (beal_pci_ctx_car (H:beal_pci_ctx) i))
        (beal_pci_ctx_body (H:beal_pci_ctx) i) ixsnd` THEN
    CONJ_TAC THENL [BEAL_PC_TYPING_TAC[]; BEAL_PC_BODY_TAC[]]]);;

let BEAL_PCI_CTX_PROD_EXT_RIGHT = prove
 (`!(u:(I)net) (L:I->beal_pm) G H.
        beal_pc_series (u,L) /\ beal_pci_ctx u L G /\ beal_pci_ctx u L H
        ==> beal_pci_ctx_ext u L H (beal_pci_ctx_prod L G H) (\i. ixsnd)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN BEAL_PCI_FACTS_TAC THEN
  REWRITE_TAC[beal_pci_ctx_ext; beal_pci_ctx_local;
              BEAL_PCI_CTX_PROD_CLAUSES] THEN
  REPEAT CONJ_TAC THENL
   [BEAL_PC_TYPING_TAC[];
    MATCH_MP_TAC ALWAYS_EVENTUALLY THEN REWRITE_TAC[BEAL_CONE_ENV_LOCAL_SND];
    MATCH_MP_TAC ALWAYS_EVENTUALLY THEN X_GEN_TAC `i:I` THEN REWRITE_TAC[] THEN
    EXISTS_TAC
     `beal_cone_body_comap ((L:I->beal_pm) i) (beal_pci_ctx_car G i)
        (ixprod (beal_pci_ctx_car (G:beal_pci_ctx) i)
                (beal_pci_ctx_car (H:beal_pci_ctx) i))
        (beal_pci_ctx_body (G:beal_pci_ctx) i) ixfst` THEN
    CONJ_TAC THENL [BEAL_PC_TYPING_TAC[]; BEAL_PC_BODY_TAC[]]]);;

(* The swap is an isomorphism between the two products of G and H *)
let BEAL_PCI_CTX_ISO_SWAP = prove
 (`!(u:(I)net) (L:I->beal_pm) G H.
        beal_pc_series (u,L) /\ beal_pci_ctx u L G /\ beal_pci_ctx u L H
        ==> beal_pci_ctx_iso u L (beal_pci_ctx_prod L G H)
              (beal_pci_ctx_prod L H G) (\i p. ixpair (ixsnd p) (ixfst p))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN BEAL_PCI_FACTS_TAC THEN
  REWRITE_TAC[beal_pci_ctx_iso; BEAL_PCI_CTX_PROD_CLAUSES;
              BEAL_PCI_BIJ_SWAP] THEN
  CONJ_TAC THEN MATCH_MP_TAC ALWAYS_EVENTUALLY THEN
  REWRITE_TAC[BEAL_PCI_ENV_IS_ISO_SWAP] THEN
  X_GEN_TAC `i:I` THEN BEAL_PC_BODY_TAC[]);;

let BEAL_PCI_CTX_MORE_EXT = prove
 (`!(u:(I)net) (L:I->beal_pm) G b.
        beal_pc_series (u,L) /\ beal_pci_ctx u L G /\
        (!i. beal_cone_body (L i) (beal_pci_ctx_car G i) (b i))
        ==> beal_pci_ctx_ext u L G (beal_pci_ctx_more L G b) (\i x. x)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN BEAL_PCI_FACTS_TAC THEN
  REWRITE_TAC[beal_pci_ctx_ext; beal_pci_ctx_local;
              BEAL_PCI_CTX_MORE_CLAUSES] THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC ALWAYS_EVENTUALLY THEN REWRITE_TAC[BEAL_CONE_ENV_LOCAL_ID];
    MATCH_MP_TAC ALWAYS_EVENTUALLY THEN X_GEN_TAC `i:I` THEN REWRITE_TAC[] THEN
    EXISTS_TAC `(b:I->beal_body) i` THEN
    CONJ_TAC THENL [BEAL_PC_TYPING_TAC[]; BEAL_PC_BODY_TAC[]]]);;

(* ------------------------------------------------------------------------- *)
(* Shifting. The two equations are equations of pairs (the environments      *)
(* are the same terms and the bodies are equal at every index, because a     *)
(* context has bodies at every index).                                       *)
(* ------------------------------------------------------------------------- *)

let BEAL_PCI_CTX_SHIFT_ZERO = prove
 (`!(u:(I)net) (L:I->beal_pm) G.
        beal_pc_series (u,L) /\ beal_pci_ctx u L G
        ==> beal_pci_ctx_shift L G (\i. vec 0) = G`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN BEAL_PCI_FACTS_TAC THEN
  ASM_SIMP_TAC[BEAL_PCI_CTX_EQ; BEAL_PCI_CTX_SHIFT_CLAUSES; FUN_EQ_THM;
    BEAL_CONE_BODY_SHIFT_ZERO]);;

let BEAL_PCI_CTX_SHIFT_SHIFT = prove
 (`!(u:(I)net) (L:I->beal_pm) G s t.
        beal_pc_series (u,L) /\ beal_pci_ctx u L G
        ==> beal_pci_ctx_shift L (beal_pci_ctx_shift L G s) t =
            beal_pci_ctx_shift L G (\i. s i + t i)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN BEAL_PCI_FACTS_TAC THEN
  ASM_SIMP_TAC[BEAL_PCI_CTX_EQ; BEAL_PCI_CTX_SHIFT_CLAUSES;
    BEAL_CONE_BODY_SHIFT_SHIFT]);;

let BEAL_PCI_CTX_EXT_SHIFT = prove
 (`!(u:(I)net) (L:I->beal_pm) G H f s.
        beal_pc_series (u,L) /\ beal_pci_ctx u L G /\ beal_pci_ctx u L H /\
        beal_pci_ctx_ext u L G H f
        ==> beal_pci_ctx_ext u L (beal_pci_ctx_shift L G s)
                                 (beal_pci_ctx_shift L H s) f`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN BEAL_PCI_FACTS_TAC THEN
  FIRST_X_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [beal_pci_ctx_ext]) THEN
  ASM_REWRITE_TAC[beal_pci_ctx_ext; BEAL_PCI_CTX_SHIFT_CLAUSES] THEN
  CONJ_TAC THENL
   [RULE_ASSUM_TAC(REWRITE_RULE[beal_pci_ctx_local]) THEN
    ASM_REWRITE_TAC[beal_pci_ctx_local; BEAL_PCI_CTX_SHIFT_CLAUSES];
    ALL_TAC] THEN
  BEAL_PCI_EVENTUALLY_TAC THEN X_GEN_TAC `i:I` THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o SPEC `i:I` o
    check (free_in `f:I->idx->idx` o concl)) THEN
  SUBGOAL_THEN
   `beal_cone_body ((L:I->beal_pm) i) (beal_pci_ctx_car (H:beal_pci_ctx) i)
      (beal_cone_body_comap (L i) (beal_pci_ctx_car (G:beal_pci_ctx) i)
         (beal_pci_ctx_car H i) (beal_pci_ctx_body G i)
         ((f:I->idx->idx) i))`
  ASSUME_TAC THENL [BEAL_PC_TYPING_TAC[]; ALL_TAC] THEN
  EXISTS_TAC `beal_cone_body_shift ((L:I->beal_pm) i)
                (beal_pci_ctx_car (H:beal_pci_ctx) i) b' (s i)` THEN
  CONJ_TAC THENL [BEAL_PC_TYPING_TAC[]; ALL_TAC] THEN
  ASM_SIMP_TAC[BEAL_CONE_BODY_ADD_SHIFT; BEAL_CONE_BODY_COMAP_SHIFT]);;

(* ------------------------------------------------------------------------- *)
(* Typing.                                                                   *)
(* ------------------------------------------------------------------------- *)

let BEAL_PCI_CTX_TYPED_EXT = prove
 (`!(u:(I)net) (L:I->beal_pm) G H si (x:I->idx->B) f.
        beal_pci_ctx_typed u G si x /\ beal_pci_ctx_ext u L G H f
        ==> beal_pci_ctx_typed u H si (\i d. x i (f i d))`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[beal_pci_ctx_typed; beal_pci_ctx_ext; beal_pci_ctx_local] THEN
  STRIP_TAC THEN BEAL_PCI_EVENTUALLY_TAC THEN X_GEN_TAC `i:I` THEN
  STRIP_TAC THEN ASM_SIMP_TAC[BEAL_CONE_ENV_TYPED_COMP; ETA_AX]);;

let BEAL_PCI_CTX_LOCAL_EXT = prove
 (`!(u:(I)net) (L:I->beal_pm) G H A x f.
        beal_pci_ctx_local u G A x /\ beal_pci_ctx_ext u L G H f
        ==> beal_pci_ctx_local u H A (\i d. x i (f i d))`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[beal_pci_ctx_ext; beal_pci_ctx_local] THEN
  STRIP_TAC THEN BEAL_PCI_EVENTUALLY_TAC THEN X_GEN_TAC `i:I` THEN
  STRIP_TAC THEN ASM_SIMP_TAC[BEAL_CONE_ENV_LOCAL_COMP; ETA_AX]);;

(* Congruence (equality of maps is agreement on the carrier) *)
let BEAL_PCI_CTX_LOCAL_CONGR = prove
 (`!(u:(I)net) (G:beal_pci_ctx) A x x'.
        beal_pci_ctx_local u G A x /\
        eventually (\i. !c. c IN beal_pci_ctx_car G i ==> x i c = x' i c) u
        ==> beal_pci_ctx_local u G A x'`,
  REPEAT GEN_TAC THEN REWRITE_TAC[beal_pci_ctx_local] THEN
  STRIP_TAC THEN BEAL_PCI_EVENTUALLY_TAC THEN X_GEN_TAC `i:I` THEN
  REWRITE_TAC[beal_cone_env_local; beal_pci_ctx_car; beal_pci_ctx_env] THEN
  ASM_SMT_TAC[BEAL_CONE_ENV_REL_IN]);;

(* A constant family is local (the typing of x is the membership hypothesis) *)
let BEAL_PCI_CTX_LOCAL_CONST = prove
 (`!(u:(I)net) (G:beal_pci_ctx) A x.
        (!i. x i IN beal_cone_env_carrier (A i))
        ==> beal_pci_ctx_local u G A (\i c. x i)`,
  ASM_SMT_TAC[beal_pci_ctx_local; ALWAYS_EVENTUALLY; beal_cone_env_local;
    BEAL_CONE_ENV_REL_REFL]);;

(* ------------------------------------------------------------------------- *)
(* Price (the proofs use the cost laws BEAL_CONE_COSTS_COST_ISO,             *)
(* _COST_PROD, _COST_SHIFT, _DRIFT of Beal/beal_cone.ml). Equations of       *)
(* asymptotic quantities are beal_asym_eq u.                                 *)
(* ------------------------------------------------------------------------- *)

(* The isomorphism of the environments is a map with beal_cone_env_is_iso,   *)
(* which contains BIJ                                                        *)
let BEAL_PCI_CTX_PRICE_ISO_OF_EVENTUALLY = prove
 (`!(u:(I)net) (L:I->beal_pm) G H.
        beal_pc_series (u,L) /\ beal_pci_ctx u L G /\ beal_pci_ctx u L H /\
        eventually
         (\i. ?e. beal_cone_env_is_iso (beal_pci_ctx_env H i)
                                       (beal_pci_ctx_env G i) e /\
                  beal_pci_ctx_body H i =
                  beal_cone_body_comap (L i) (beal_pci_ctx_car G i)
                    (beal_pci_ctx_car H i) (beal_pci_ctx_body G i) e) u
        ==> beal_asym_eq u (beal_pci_ctx_price L H) (beal_pci_ctx_price L G)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN BEAL_PCI_FACTS_TAC THEN
  MATCH_MP_TAC BEAL_ASYM_MK_CONGR THEN BEAL_PCI_EVENTUALLY_TAC THEN
  X_GEN_TAC `i:I` THEN ASM_SMT_TAC[beal_pci_ctx_price; BEAL_CONE_COSTS_COST_ISO]);;

let BEAL_PCI_CTX_ISO_PRICE = prove
 (`!(u:(I)net) (L:I->beal_pm) G H e.
        beal_pc_series (u,L) /\ beal_pci_ctx u L G /\ beal_pci_ctx u L H /\
        beal_pci_ctx_iso u L G H e
        ==> beal_asym_eq u (beal_pci_ctx_price L H) (beal_pci_ctx_price L G)`,
  REPEAT STRIP_TAC THEN
  MATCH_MP_TAC BEAL_PCI_CTX_PRICE_ISO_OF_EVENTUALLY THEN ASM_REWRITE_TAC[] THEN
  FIRST_X_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [beal_pci_ctx_iso]) THEN
  BEAL_PCI_EVENTUALLY_TAC THEN ASM_SMT_TAC[]);;

(* BEAL_PCI_CTX_ISO_PRICE with the isomorphism as the first hypothesis: the  *)
(* contexts are read off an isomorphism at hand by MATCH_MP                  *)
let BEAL_PCI_CTX_ISO_PRICE_OF = prove
 (`!(u:(I)net) (L:I->beal_pm) G H e.
        beal_pci_ctx_iso u L G H e
        ==> beal_pc_series (u,L) /\ beal_pci_ctx u L G /\ beal_pci_ctx u L H
            ==> beal_asym_eq u (beal_pci_ctx_price L H)
                               (beal_pci_ctx_price L G)`,
  MESON_TAC[BEAL_PCI_CTX_ISO_PRICE]);;

let BEAL_PCI_CTX_PRICE_PROD = prove
 (`!(u:(I)net) (L:I->beal_pm) G H.
        beal_pc_series (u,L) /\ beal_pci_ctx u L G /\ beal_pci_ctx u L H
        ==> beal_asym_eq u
              (beal_pci_ctx_price L (beal_pci_ctx_prod L G H))
              (\i. beal_pci_ctx_price L G i + beal_pci_ctx_price L H i)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN BEAL_PCI_FACTS_TAC THEN
  MATCH_MP_TAC BEAL_ASYM_MK_CONGR THEN BEAL_PCI_EVENTUALLY_TAC THEN
  ASM_SIMP_TAC[beal_pci_ctx_price; BEAL_PCI_CTX_PROD_CLAUSES;
    BEAL_CONE_COSTS_COST_PROD]);;

let BEAL_PCI_CTX_PRICE_SHIFT = prove
 (`!(u:(I)net) (L:I->beal_pm) G s.
        beal_pc_series (u,L) /\ beal_pci_ctx u L G
        ==> beal_asym_eq u
              (beal_pci_ctx_price L (beal_pci_ctx_shift L G s))
              (\i. beal_pci_ctx_price L G i +
                   beal_cone_env_drift (beal_pci_ctx_env G i) (s i))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN BEAL_PCI_FACTS_TAC THEN
  MATCH_MP_TAC BEAL_ASYM_MK_CONGR THEN BEAL_PCI_EVENTUALLY_TAC THEN
  ASM_SMT_TAC[beal_pci_ctx_price; BEAL_PCI_CTX_SHIFT_CLAUSES;
    BEAL_CONE_COSTS_COST_SHIFT]);;

(* ------------------------------------------------------------------------- *)
(* Drift (a price model is given, the statement does not mention it; its     *)
(* type variable is that of beal_pm).                                        *)
(* ------------------------------------------------------------------------- *)

let BEAL_PCI_DRIFT_PROD = prove
 (`!(M:beal_pm) A B a.
        beal_cone_price_model M /\
        FINITE (beal_cone_env_carrier A) /\ ~(beal_cone_env_carrier A = {}) /\
        FINITE (beal_cone_env_carrier B) /\ ~(beal_cone_env_carrier B = {})
        ==> beal_cone_env_drift (beal_cone_env_prod A B) a =
            beal_cone_env_drift A a + beal_cone_env_drift B a`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPEC_ALL BEAL_CONE_ENVIRONMENT_ROWS) THEN
  MP_TAC(SPEC `B:beal_env` BEAL_CONE_ENVIRONMENT_ROWS) THEN
  MP_TAC(SPEC_ALL BEAL_CONE_ENV_ROWS_ENV) THEN
  MP_TAC(SPEC `B:beal_env` BEAL_CONE_ENV_ROWS_ENV) THEN
  REWRITE_TAC[beal_cone_env_drift] THEN
  ABBREV_TAC `R = beal_cone_env_rows A` THEN
  ABBREV_TAC `S = beal_cone_env_rows B` THEN
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`M:beal_pm`; `beal_cone_rows_prod R S`; `a:real^2`]
    BEAL_CONE_COSTS_DRIFT) THEN
  ASM_SIMP_TAC[BEAL_CONE_ROWS_PROD; BEAL_CONE_ROWS_ENV_PROD;
               TR_BASIC_FINITE_IXPROD; TR_BASIC_IXPROD_EQ_EMPTY] THEN
  REWRITE_TAC[beal_cone_env_drift] THEN DISCH_THEN SUBST1_TAC THEN
  ASM_SIMP_TAC[beal_cone_rows_drift; BEAL_CONE_LIMIT_ROWS_PROD_COMPONENTS] THEN
  W(MP_TAC o PART_MATCH (lhs o rand) BEAL_CONE_LIMIT_RSUM_IXSUM o lhand o
    snd) THEN
  ANTS_TAC THENL [ASM_MESON_TAC[beal_cone_rows]; ALL_TAC] THEN
  DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[TR_BASIC_IXCASE]);;

(* The drift of an atom (the logarithm of CARD X, X finite nonempty) *)
let BEAL_PCI_DRIFT_ATOM = prove
 (`!(M:beal_pm) si X a.
        beal_cone_price_model M /\ FINITE X /\ ~(X = {})
        ==> beal_cone_env_drift (beal_cone_env_atom si X) a =
            beal_cone_sector_dot si a * lib_rlog(&(CARD X))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`M:beal_pm`; `beal_cone_rows_atom si X`; `a:real^2`]
    BEAL_CONE_COSTS_DRIFT) THEN
  ASM_REWRITE_TAC[BEAL_CONE_ROWS_ATOM; BEAL_CONE_ROWS_ENV_ATOM] THEN
  DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[beal_cone_rows_drift; beal_cone_rows_atom; beal_cone_rows_index;
              beal_cone_rows_tag; beal_cone_rows_alpha; SUM_SING]);;

type_invention_error := false;;
