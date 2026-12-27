(* ========================================================================= *)
(* The internal model of the probe calculus: the product of a finite family  *)
(* of contexts; increments and supplies of the raw probes of bodies, taps,   *)
(* products and finite products.                                             *)
(*                                                                           *)
(*   beal_pci_ctx_pi L J G             the product of the contexts G j, j    *)
(*                                     in J                                  *)
(*   BEAL_PCI_CTX_PI                   it is a context on the tuples         *)
(*   BEAL_PCI_CTX_PRICE_PI             its price is the sum of the prices    *)
(*   BEAL_PCI_RAW_SEED_PRICE_OF_BODY   the seed of the raw probe of a valid  *)
(*                                     body has price 0                      *)
(*   BEAL_PCI_CTX_INC_OF_BODY          the increment of the raw probe of a   *)
(*                                     valid body                            *)
(*   BEAL_PCI_CTX_SUPPLIES_OF_BODY     it is supplied iff the body, comapped *)
(*                                     along the value, is free              *)
(*   BEAL_PCI_CTX_INC_TAP              the increment of a tap                *)
(*   BEAL_PCI_CTX_SUPPLIES_TAP         a tap is supplied iff                 *)
(*                                     beal_pci_ctx_at holds                 *)
(*   BEAL_PCI_RAW_SEED_PRICE_PROD      the seed price of a product is the    *)
(*                                     sum of the seed prices                *)
(*   BEAL_PCI_CTX_INC_PROD             the increment of a product: that of   *)
(*                                     P, then that of Q on the context      *)
(*                                     with P attached                       *)
(*   BEAL_PCI_CTX_SUPPLIES_PROD        a product is supplied iff both        *)
(*                                     factors are                           *)
(*   BEAL_PCI_RAW_SEED_PRICE_PI        the seed price of a finite product    *)
(*                                     is the sum of the seed prices         *)
(*   BEAL_PCI_CTX_INC_PI               the increment of a finite product on  *)
(*                                     the product of the contexts is the    *)
(*                                     sum of the increments                 *)
(*                                                                           *)
(* Encoding: the general rules (finite types are finite sets of idx; the     *)
(* series is the two arguments u:(I)net, L:I->beal_pm; maps between families *)
(* are x:I->idx->idx, meaningful on the carriers; equivalences are maps with *)
(* BIJ; asymptotic quantities are representatives I->real with beal_asym_eq  *)
(* u, beal_asym_le u) are in the header of                                   *)
(* Beal/beal_probe_calculus_raw_probes.ml. In this file:                     *)
(* - The index set of beal_pci_ctx_pi and beal_pci_raw_pi is a finite set J  *)
(*   of idx; the families of contexts, groups and raw probes are             *)
(*   G:idx->beal_pci_ctx, X:idx->I->(idx)group, P:idx->beal_pci_raw, used on *)
(*   J only; the tuples are the codes in ixpi J, the tuple of the values in  *)
(*   BEAL_PCI_CTX_INC_PI is \i z. ixfun J (\j. x j i (ixapp J z j)).         *)
(* - The equations between prices and increments are beal_asym_eq u; a       *)
(*   finite sum of them over J is \i. sum J (\j. .. i); 0 is \i. &0.         *)
(* - A valid family of bodies b on X is given by beal_pc_groups X,           *)
(*   !i. beal_cone_body (L i) (group_carrier (X i)) (b i) and                *)
(*   beal_pc_valid (u,L) X b (validity constrains b only along the           *)
(*   ultrafilter); its raw probe is beal_pci_raw_of_body L X b, the raw      *)
(*   probe of the tap at s is beal_pci_raw_tap L X s.                        *)
(* - The raw probes beal_pci_raw_prod L X Y P Q and beal_pci_raw_pi L J X P  *)
(*   are raw probes on the families of product groups                        *)
(*   \i. beal_ix_prod_group (X i) (Y i) and                                  *)
(*   \i. beal_ix_pi_group J (\j. X j i), which are the explicit arguments    *)
(*   for the ports of beal_pci_raw_seed, beal_pci_ctx_inc and                *)
(*   beal_pci_ctx_supplies; the pair (x i c,y i c) is ixpair (x i c) (y i c) *)
(*   and the first component of p is ixfst p.                                *)
(* - The index set J may be empty.                                           *)
(*                                                                           *)
(* The cost laws. No statement of this file mentions them. The proofs use    *)
(* them directly (BEAL_PCI_CTX_PRICE_PI: BEAL_CONE_COSTS_COST_PI;            *)
(* BEAL_PCI_RAW_SEED_PRICE_OF_BODY: BEAL_CONE_COSTS_COST_TAP_ZERO): the file *)
(* has the needs line of Beal/beal_cone.ml.                                  *)
(* Inputs: Beal/beal_probe_calculus_decoupling.ml, Beal/beal_cone.ml (the    *)
(* cost laws).                                                               *)
(* Lemmas: BEAL_PCI_EVENTUALLY_ALL (eventually for all members of a finite   *)
(* set), BEAL_PCI_CTX_FAMILY_FACTS (BEAL_PCI_CTX_FACTS for a family of       *)
(* contexts), BEAL_PCI_CTX_PI_CLAUSES (the unfolding clauses of              *)
(* beal_pci_ctx_pi), BEAL_PCI_BIJ_PROD_UNIT, BEAL_PCI_ENV_IS_ISO_PROD_UNIT   *)
(* (the product with the one-point set, on codes),                           *)
(* BEAL_PCI_CTX_INC_PROD_FACTS (the increments of a product probe: what the  *)
(* three parts of BEAL_PCI_CTX_SUPPLIES_PROD use),                           *)
(* BEAL_PCI_PI_PROD_TYPING, BEAL_PCI_BIJ_PI_PROD,                            *)
(* BEAL_PCI_ENV_IS_ISO_PI_PROD (a tuple of pairs as the pair of the tuples,  *)
(* on codes: the map z |-> ixpair (ixfun J (\j. ixfst (ixapp J z j)))        *)
(* (ixfun J (\j. ixsnd (ixapp J z j)))), BEAL_PCI_BODY_PI_ATT (the body      *)
(* identity inside BEAL_PCI_CTX_INC_PI, for one price model). The proofs     *)
(* use BEAL_PCI_BIJ_PROD_ASSOC and BEAL_PCI_ENV_IS_ISO_PROD_ASSOC of         *)
(* Beal/beal_probe_calculus_attachment.ml.                                   *)
(* Arithmetic priority: real.                                                *)
(* ========================================================================= *)

type_invention_error := false;;
needs "Beal/pbeal_prelude.ml";;
needs "Beal/beal_prelude.ml";;
needs "Beal/beal_probe_calculus_decoupling.ml";;
needs "Beal/beal_cone.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* The product of a finite family of contexts.                               *)
(* ------------------------------------------------------------------------- *)

let beal_pci_ctx_pi = new_definition
 `beal_pci_ctx_pi (L:I->beal_pm) (J:idx->bool) (G:idx->beal_pci_ctx) =
    ((\i. beal_cone_env_pi J (\j. beal_pci_ctx_env (G j) i)),
     (\i. beal_cone_body_sum (L i)
            (ixpi J (\j. beal_pci_ctx_car (G j) i)) J
            (\j. beal_cone_body_comap (L i) (beal_pci_ctx_car (G j) i)
                   (ixpi J (\j. beal_pci_ctx_car (G j) i))
                   (beal_pci_ctx_body (G j) i)
                   (\z. ixapp J z j))))`;;

(* ------------------------------------------------------------------------- *)
(* The product of a finite family of contexts is a context on the tuples     *)
(* (the bodies separate by BEAL_CONE_BODY_SEP_PI; the pattern is             *)
(* BEAL_PCI_CTX_ATT of Beal/beal_probe_calculus_raw_probes.ml). J may be     *)
(* empty.                                                                    *)
(* ------------------------------------------------------------------------- *)

(* Eventually for all members of a finite index set (the same lemma is       *)
(* BEAL_PCI_EVENTUALLY_FORALL of                                             *)
(* Beal/beal_probe_calculus_saturation_typing.ml, which this file does not   *)
(* load).                                                                    *)
let BEAL_PCI_EVENTUALLY_ALL = prove
 (`!(net:(I)net) (J:K->bool) p.
        FINITE J /\ (!j. j IN J ==> eventually (p j) net)
        ==> eventually (\i. !j. j IN J ==> p j i) net`,
  MATCH_ACCEPT_TAC RH_PRICE_LIMIT_FORALL);;

(* The unfolding clauses of beal_pci_ctx_pi. *)
let BEAL_PCI_CTX_PI_CLAUSES = prove
 (`!(L:I->beal_pm) J G.
        beal_pci_ctx_env (beal_pci_ctx_pi L J G) =
        (\i. beal_cone_env_pi J (\j. beal_pci_ctx_env (G j) i)) /\
        beal_pci_ctx_body (beal_pci_ctx_pi L J G) =
        (\i. beal_cone_body_sum (L i)
               (ixpi J (\j. beal_pci_ctx_car (G j) i)) J
               (\j. beal_cone_body_comap (L i) (beal_pci_ctx_car (G j) i)
                      (ixpi J (\j. beal_pci_ctx_car (G j) i))
                      (beal_pci_ctx_body (G j) i)
                      (\z. ixapp J z j)))`,
  REWRITE_TAC[beal_pci_ctx_pi; beal_pci_ctx_env; beal_pci_ctx_body]);;

(* BEAL_PCI_CTX_FACTS for a family of contexts (for ASSUME_TAC o MATCH_MP)    *)
let BEAL_PCI_CTX_FAMILY_FACTS = prove
 (`!(u:(I)net) (L:I->beal_pm) (J:K->bool) G.
        (!j. j IN J ==> beal_pci_ctx u L (G j))
        ==> !j. j IN J
                ==> (!i. FINITE (beal_pci_ctx_car (G j) i)) /\
                    (!i. ~(beal_pci_ctx_car (G j) i = {})) /\
                    (!i. beal_cone_env_carrier (beal_pci_ctx_env (G j) i) =
                         beal_pci_ctx_car (G j) i) /\
                    (!i. beal_cone_body (L i) (beal_pci_ctx_car (G j) i)
                                        (beal_pci_ctx_body (G j) i)) /\
                    eventually
                      (\i. beal_cone_body_sep (L i) (beal_pci_ctx_car (G j) i)
                                              (beal_pci_ctx_body (G j) i)) u`,
  ASM_SMT_TAC[BEAL_PCI_CTX_FACTS]);;

let BEAL_PCI_CTX_PI = prove
 (`!(u:(I)net) (L:I->beal_pm) J G.
        beal_pc_series (u,L) /\ FINITE J /\
        (!j. j IN J ==> beal_pci_ctx u L (G j))
        ==> beal_pci_ctx u L (beal_pci_ctx_pi L J G) /\
            beal_pci_ctx_car (beal_pci_ctx_pi L J G) =
            (\i. ixpi J (\j. beal_pci_ctx_car (G j) i))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP BEAL_PCI_SERIES_FACTS) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_PCI_CTX_FAMILY_FACTS) THEN
  SUBGOAL_THEN
   `beal_pci_ctx_car (beal_pci_ctx_pi (L:I->beal_pm) J G) =
    (\i. ixpi J (\j. beal_pci_ctx_car (G j) i))`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[beal_pci_ctx_car; beal_pci_ctx_pi; beal_pci_ctx_env;
      BEAL_CONE_ENV_PI];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[beal_pci_ctx; BEAL_PCI_CTX_PI_CLAUSES] THEN
  REPEAT CONJ_TAC THENL
   [ASM_SMT_TAC[BEAL_PC_TYPING_RULES];
    ASM_SIMP_TAC[BEAL_CONE_BODY_SUM; BEAL_CONE_BODY_COMAP; TR_BASIC_IXAPP_IN_IXPI];
    MP_TAC(ISPECL
     [`u:(I)net`; `J:idx->bool`;
      `\(j:idx) (i:I). beal_cone_body_sep ((L:I->beal_pm) i)
                        (beal_pci_ctx_car ((G:idx->beal_pci_ctx) j) i)
                        (beal_pci_ctx_body (G j) i)`]
     BEAL_PCI_EVENTUALLY_ALL) THEN
    ASM_SIMP_TAC[] THEN
    MATCH_MP_TAC(REWRITE_RULE[IMP_CONJ] EVENTUALLY_MONO) THEN
    ASM_SIMP_TAC[BEAL_CONE_BODY_SEP_PI]]);;

(* ------------------------------------------------------------------------- *)
(* Prices and increments of the raw probes of bodies, taps, products and     *)
(* finite products.                                                          *)
(* ------------------------------------------------------------------------- *)

let BEAL_PCI_CTX_PRICE_PI = prove
 (`!(u:(I)net) (L:I->beal_pm) J G.
        beal_pc_series (u,L) /\ FINITE J /\
        (!j. j IN J ==> beal_pci_ctx u L (G j))
        ==> beal_asym_eq u
              (beal_pci_ctx_price L (beal_pci_ctx_pi L J G))
              (\i. sum J (\j. beal_pci_ctx_price L (G j) i))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP BEAL_PCI_SERIES_FACTS) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_PCI_CTX_FAMILY_FACTS) THEN
  MP_TAC(SPEC_ALL BEAL_PCI_CTX_PI) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MATCH_MP_TAC BEAL_ASYM_MK_CONGR THEN
  ASM_REWRITE_TAC[beal_pci_ctx_price; BEAL_PCI_CTX_PI_CLAUSES] THEN
  MP_TAC(ISPECL
   [`u:(I)net`; `J:idx->bool`;
    `\(j:idx) (i:I). beal_cone_body_sep ((L:I->beal_pm) i)
                      (beal_pci_ctx_car ((G:idx->beal_pci_ctx) j) i)
                      (beal_pci_ctx_body (G j) i)`]
   BEAL_PCI_EVENTUALLY_ALL) THEN
  ASM_SIMP_TAC[] THEN
  MATCH_MP_TAC(REWRITE_RULE[IMP_CONJ] EVENTUALLY_MONO) THEN
  ASM_SIMP_TAC[BEAL_CONE_COSTS_COST_PI]);;

(* The seed of the raw probe of a valid body has price 0 *)
let BEAL_PCI_RAW_SEED_PRICE_OF_BODY = prove
 (`!(u:(I)net) (L:I->beal_pm) X b.
        beal_pc_series (u,L) /\ beal_pc_groups X /\
        (!i. beal_cone_body (L i) (group_carrier (X i)) (b i)) /\
        beal_pc_valid (u,L) X b
        ==> beal_asym_eq u
              (beal_pci_ctx_price L
                 (beal_pci_raw_seed L X (beal_pci_raw_of_body L X b)))
              (\i. &0)`,
  REPEAT STRIP_TAC THEN BEAL_PCI_FACTS_TAC THEN
  MATCH_MP_TAC BEAL_ASYM_MK_CONGR THEN
  MP_TAC(ISPECL
   [`u:(I)net`; `L:I->beal_pm`; `X:I->(idx)group`; `(\i. {ixunit}):I->idx->bool`;
    `b:I->beal_body`; `\i:I. group_id ((X:I->(idx)group) i)`]
   BEAL_PCI_WEAK_CONST) THEN
  ASM_SIMP_TAC[BEAL_PCI_WEAK; FINITE_SING; GROUP_ID] THEN
  MATCH_MP_TAC(REWRITE_RULE[IMP_CONJ] EVENTUALLY_MONO) THEN
  X_GEN_TAC `i:I` THEN REWRITE_TAC[] THEN DISCH_TAC THEN
  REWRITE_TAC[beal_pci_ctx_price; BEAL_PCI_RAW_SEED_CLAUSES;
              BEAL_PCI_RAW_OF_BODY_CLAUSES; beal_pci_ctx_car;
              GSYM beal_pci_ctx_env; BEAL_PC_CARRIER_CLAUSES] THEN
  MP_TAC(ISPECL
   [`(L:I->beal_pm) i`; `group_carrier ((X:I->(idx)group) i)`;
    `ixprod (group_carrier ((X:I->(idx)group) i)) {ixunit}`; `{ixunit}`;
    `(b:I->beal_body) i`; `ixfst`;
    `\y:idx. ixpair (group_id ((X:I->(idx)group) i)) y`]
   BEAL_CONE_BODY_COMAP_COMAP) THEN
  ASM_SIMP_TAC[TR_BASIC_IN_IXPROD; TR_BASIC_IXPAIR] THEN
  ANTS_TAC THENL [MESON_TAC[TR_BASIC_IXPAIR; GROUP_ID]; ALL_TAC] THEN
  DISCH_THEN SUBST1_TAC THEN
  MP_TAC(ISPECL
   [`(L:I->beal_pm) i`; `{ixunit}`; `(vec 0):real^2`; `ixunit`]
   BEAL_CONE_BODY_TAP_CONST) THEN
  ASM_REWRITE_TAC[FINITE_SING] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  MP_TAC(ISPECL
   [`(L:I->beal_pm) i`; `{ixunit}`;
    `beal_cone_env_atom beal_cone_sector_default {ixunit}`]
   BEAL_CONE_COSTS_COST_TAP_ZERO) THEN
  ASM_REWRITE_TAC[FINITE_SING; NOT_INSERT_EMPTY; BEAL_PC_CARRIER_CLAUSES] THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN ASM_SIMP_TAC[BEAL_CONE_BODY_TAP_CONGR; IN_SING]);;

(* The first projection of a product with the one-point set is a bijection   *)
(* and an isomorphism of the product with the atom environment on {ixunit}   *)
(* (for BEAL_PCI_CTX_INC_OF_BODY).                                           *)
let BEAL_PCI_BIJ_PROD_UNIT = prove
 (`!C. BIJ ixfst (ixprod C {ixunit}) C`,
  GEN_TAC THEN REWRITE_TAC[BIJ; INJ; SURJ; IMP_CONJ; RIGHT_FORALL_IMP_THM] THEN
  REWRITE_TAC[TR_BASIC_FORALL_IN_IXPROD; TR_BASIC_EXISTS_IN_IXPROD;
              TR_BASIC_IXPAIR; IN_SING] THEN
  ASM_SMT_TAC[]);;

let BEAL_PCI_ENV_IS_ISO_PROD_UNIT = prove
 (`!A si. beal_cone_env_is_iso
            (beal_cone_env_prod A (beal_cone_env_atom si {ixunit})) A ixfst`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[beal_cone_env_is_iso; BEAL_CONE_ENV_PROD; BEAL_CONE_ENV_ATOM;
    BEAL_PCI_BIJ_PROD_UNIT; IMP_CONJ; RIGHT_FORALL_IMP_THM] THEN
  REWRITE_TAC[TR_BASIC_FORALL_IN_IXPROD] THEN
  ASM_SMT_TAC[TR_BASIC_IXPAIR; BEAL_CONE_ENV_PROD; BEAL_CONE_ENV_ATOM]);;

let BEAL_PCI_CTX_INC_OF_BODY = prove
 (`!(u:(I)net) (L:I->beal_pm) X G b x.
        beal_pc_series (u,L) /\ beal_pci_ctx u L G /\ beal_pc_groups X /\
        (!i. beal_cone_body (L i) (group_carrier (X i)) (b i)) /\
        beal_pc_valid (u,L) X b /\
        (!i c. c IN beal_pci_ctx_car G i ==> x i c IN group_carrier (X i))
        ==> beal_asym_eq u
              (beal_pci_ctx_inc L X G (beal_pci_raw_of_body L X b) x)
              (\i. beal_pci_ctx_price L
                     (beal_pci_ctx_more L G
                        (\i. beal_cone_body_comap (L i) (group_carrier (X i))
                               (beal_pci_ctx_car G i) (b i) (x i))) i -
                   beal_pci_ctx_price L G i)`,
  REPEAT STRIP_TAC THEN
  BEAL_PCI_FACTS_TAC THEN
  ABBREV_TAC
   `M:beal_pci_ctx =
    beal_pci_ctx_more (L:I->beal_pm) G
      (\i. beal_cone_body_comap (L i) (group_carrier (X i))
             (beal_pci_ctx_car G i) (b i) (x i))` THEN
  ABBREV_TAC
   `A:beal_pci_ctx =
    beal_pci_ctx_att (L:I->beal_pm) X G (beal_pci_raw_of_body L X b) x` THEN
  SUBGOAL_THEN
   `beal_pci_ctx (u:(I)net) (L:I->beal_pm) M /\
    beal_pci_ctx_car (M:beal_pci_ctx) = beal_pci_ctx_car (G:beal_pci_ctx) /\
    beal_pci_ctx_env M = beal_pci_ctx_env G /\
    beal_pci_ctx_body M =
    (\i. beal_cone_body_add (L i) (beal_pci_ctx_car G i)
           (beal_pci_ctx_body G i)
           (beal_cone_body_comap (L i) (group_carrier (X i))
              (beal_pci_ctx_car G i) (b i) (x i)))`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[BEAL_PCI_CTX_MORE_CLAUSES; BEAL_PCI_CTX_MORE; BEAL_CONE_BODY_COMAP];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `beal_pci_ctx (u:(I)net) (L:I->beal_pm) A /\
    beal_pci_ctx_car (A:beal_pci_ctx) =
    (\i. ixprod (beal_pci_ctx_car (G:beal_pci_ctx) i) {ixunit})`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[BEAL_PCI_CTX_ATT; BEAL_PCI_RAW_OF_BODY_CLAUSES; BEAL_PCI_RAW_OF_BODY];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `beal_pci_ctx_iso (u:(I)net) (L:I->beal_pm) M A (\i. ixfst)`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[beal_pci_ctx_iso; BEAL_PCI_BIJ_PROD_UNIT] THEN
    EXPAND_TAC "A" THEN
    ASM_SIMP_TAC[BEAL_PCI_CTX_ATT_CLAUSES; BEAL_PCI_RAW_OF_BODY_CLAUSES;
      BEAL_PCI_ENV_IS_ISO_PROD_UNIT] THEN CONJ_TAC THEN
    MATCH_MP_TAC ALWAYS_EVENTUALLY THEN X_GEN_TAC `i:I` THEN
    REWRITE_TAC[] THEN
    BEAL_PC_BODY_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`u:(I)net`; `L:I->beal_pm`; `M:beal_pci_ctx`; `A:beal_pci_ctx`;
    `(\i. ixfst):I->idx->idx`] BEAL_PCI_CTX_ISO_PRICE) THEN
  MP_TAC(SPEC_ALL BEAL_PCI_RAW_SEED_PRICE_OF_BODY) THEN
  ASM_SIMP_TAC[beal_pci_ctx_inc] THEN
  DISCH_THEN(fun th1 -> DISCH_THEN(fun th2 ->
    BEAL_ASYM_ARITH_TAC[th1; th2])));;

let BEAL_PCI_CTX_SUPPLIES_OF_BODY = prove
 (`!(u:(I)net) (L:I->beal_pm) X G b x.
        beal_pc_series (u,L) /\ beal_pci_ctx u L G /\ beal_pc_groups X /\
        (!i. beal_cone_body (L i) (group_carrier (X i)) (b i)) /\
        beal_pc_valid (u,L) X b /\
        (!i c. c IN beal_pci_ctx_car G i ==> x i c IN group_carrier (X i))
        ==> (beal_pci_ctx_supplies u L X G (beal_pci_raw_of_body L X b) x <=>
             beal_pci_ctx_free u L G
               (\i. beal_cone_body_comap (L i) (group_carrier (X i))
                      (beal_pci_ctx_car G i) (b i) (x i)))`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP BEAL_PCI_SERIES_FACTS) THEN
  REWRITE_TAC[beal_pci_ctx_supplies; beal_pci_ctx_free] THEN
  SUBGOAL_THEN
   `!H f. beal_pci_ctx (u:(I)net) (L:I->beal_pm) H /\
          beal_pci_ctx_ext u L G H f
          ==> (beal_asym_eq u
                 (beal_pci_ctx_inc L X H (beal_pci_raw_of_body L X b)
                    (\i d. (x:I->idx->idx) i (f i d))) (\i. &0) <=>
               beal_asym_eq u
                 (beal_pci_ctx_price L
                    (beal_pci_ctx_more L H
                       (\i. beal_cone_body_comap (L i) (beal_pci_ctx_car G i)
                              (beal_pci_ctx_car H i)
                              (beal_cone_body_comap (L i)
                                 (group_carrier (X i)) (beal_pci_ctx_car G i)
                                 (b i) (x i))
                              (f i))))
                 (beal_pci_ctx_price L H))`
   (fun th -> EQ_TAC THEN DISCH_TAC THEN
              REPEAT GEN_TAC THEN
              STRIP_TAC THEN
              FIRST_X_ASSUM(MP_TAC o SPECL [`H:beal_pci_ctx`; `f:I->idx->idx`]) THEN
              ASM_SIMP_TAC[th]) THEN
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o GEN_REWRITE_RULE I [beal_pci_ctx_ext]) THEN
  MP_TAC(ISPECL
   [`u:(I)net`; `L:I->beal_pm`; `X:I->(idx)group`; `H:beal_pci_ctx`;
    `b:I->beal_body`; `\(i:I) (d:idx). (x:I->idx->idx) i (f i d)`]
   BEAL_PCI_CTX_INC_OF_BODY) THEN
  ASM_SIMP_TAC[] THEN
  SUBGOAL_THEN
   `(\i. beal_cone_body_comap ((L:I->beal_pm) i)
           (beal_pci_ctx_car (G:beal_pci_ctx) i)
           (beal_pci_ctx_car (H:beal_pci_ctx) i)
           (beal_cone_body_comap (L i) (group_carrier (X i))
              (beal_pci_ctx_car G i) (b i) (x i))
           ((f:I->idx->idx) i)) =
    (\i. beal_cone_body_comap (L i) (group_carrier (X i))
           (beal_pci_ctx_car H i) (b i) (\d. x i (f i d)))`
  SUBST1_TAC THENL
   [ASM_SMT_TAC[BEAL_CONE_BODY_COMAP_COMAP];
    ALL_TAC] THEN
  DISCH_TAC THEN EQ_TAC THEN DISCH_TAC THEN
  POP_ASSUM(fun th1 -> POP_ASSUM(fun th2 -> BEAL_ASYM_ARITH_TAC[th1; th2])));;

let BEAL_PCI_CTX_INC_TAP = prove
 (`!(u:(I)net) (L:I->beal_pm) X G s x.
        beal_pc_series (u,L) /\ beal_pci_ctx u L G /\ beal_pc_groups X /\
        (!i c. c IN beal_pci_ctx_car G i ==> x i c IN group_carrier (X i))
        ==> beal_asym_eq u
              (beal_pci_ctx_inc L X G (beal_pci_raw_tap L X s) x)
              (\i. beal_pci_ctx_price L
                     (beal_pci_ctx_more L G
                        (\i. beal_cone_body_tap (L i) (beal_pci_ctx_car G i)
                               (s i) (x i))) i -
                   beal_pci_ctx_price L G i)`,
  REPEAT STRIP_TAC THEN BEAL_PCI_FACTS_TAC THEN
  REWRITE_TAC[beal_pci_raw_tap] THEN
  MP_TAC(ISPECL
   [`u:(I)net`; `L:I->beal_pm`; `X:I->(idx)group`; `G:beal_pci_ctx`;
    `\i:I. beal_cone_body_tap ((L:I->beal_pm) i)
             (group_carrier ((X:I->(idx)group) i)) (s i) (\x. x)`;
    `x:I->idx->idx`] BEAL_PCI_CTX_INC_OF_BODY) THEN
  ASM_SIMP_TAC[BEAL_PCI_VALID_TAP; BEAL_CONE_BODY_TAP;
               BEAL_CONE_BODY_COMAP_TAP; ETA_AX]);;

let BEAL_PCI_CTX_SUPPLIES_TAP = prove
 (`!(u:(I)net) (L:I->beal_pm) X G s x.
        beal_pc_series (u,L) /\ beal_pci_ctx u L G /\ beal_pc_groups X /\
        (!i c. c IN beal_pci_ctx_car G i ==> x i c IN group_carrier (X i))
        ==> (beal_pci_ctx_supplies u L X G (beal_pci_raw_tap L X s) x <=>
             beal_pci_ctx_at u L G s x)`,
  REPEAT STRIP_TAC THEN BEAL_PCI_FACTS_TAC THEN
  ASM_SIMP_TAC[beal_pci_raw_tap; beal_pci_ctx_at; BEAL_PCI_CTX_SUPPLIES_OF_BODY;
    BEAL_PCI_VALID_TAP; BEAL_CONE_BODY_TAP; BEAL_CONE_BODY_COMAP_TAP; ETA_AX]);;

(* The seed price of a product (a raw probe on the product groups) *)
let BEAL_PCI_RAW_SEED_PRICE_PROD = prove
 (`!(u:(I)net) (L:I->beal_pm) X Y P Q.
        beal_pc_series (u,L) /\ beal_pci_raw u L X P /\ beal_pci_raw u L Y Q
        ==> beal_asym_eq u
              (beal_pci_ctx_price L
                 (beal_pci_raw_seed L (\i. beal_ix_prod_group (X i) (Y i))
                    (beal_pci_raw_prod L X Y P Q)))
              (\i. beal_pci_ctx_price L (beal_pci_raw_seed L X P) i +
                   beal_pci_ctx_price L (beal_pci_raw_seed L Y Q) i)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPEC_ALL BEAL_PCI_RAW_SEED) THEN
  STRIP_TAC THEN
  BEAL_PCI_FACTS_TAC THEN
  SUBGOAL_THEN
   `beal_pci_raw_seed (L:I->beal_pm) (\i. beal_ix_prod_group (X i) (Y i))
      (beal_pci_raw_prod L X Y P Q) =
    beal_pci_ctx_prod L (beal_pci_raw_seed L X P) (beal_pci_raw_seed L Y Q)`
  SUBST1_TAC THENL
   [ASM_SIMP_TAC[BEAL_PCI_CTX_EQ; BEAL_PCI_RAW_SEED_CLAUSES;
                    BEAL_PCI_CTX_PROD_CLAUSES; BEAL_PCI_RAW_PROD_CLAUSES;
                    BEAL_IX_PROD_GROUP; BEAL_PCI_RAW_SEED] THEN
    ABS_TAC THEN BEAL_PC_BODY_TAC[];
    MATCH_MP_TAC BEAL_PCI_CTX_PRICE_PROD THEN ASM_SIMP_TAC[BEAL_PCI_RAW_SEED]]);;

let BEAL_PCI_CTX_INC_PROD = prove
 (`!(u:(I)net) (L:I->beal_pm) X Y G P Q x y.
        beal_pc_series (u,L) /\ beal_pci_ctx u L G /\
        beal_pci_raw u L X P /\ beal_pci_raw u L Y Q /\
        (!i c. c IN beal_pci_ctx_car G i ==> x i c IN group_carrier (X i)) /\
        (!i c. c IN beal_pci_ctx_car G i ==> y i c IN group_carrier (Y i))
        ==> beal_asym_eq u
              (beal_pci_ctx_inc L (\i. beal_ix_prod_group (X i) (Y i)) G
                 (beal_pci_raw_prod L X Y P Q)
                 (\i c. ixpair (x i c) (y i c)))
              (\i. beal_pci_ctx_inc L X G P x i +
                   beal_pci_ctx_inc L Y (beal_pci_ctx_att L X G P x) Q
                     (\i p. y i (ixfst p)) i)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPEC_ALL BEAL_PCI_CTX_ATT) THEN
  ASM_SIMP_TAC[] THEN
  ABBREV_TAC
   `A1:beal_pci_ctx = beal_pci_ctx_att (L:I->beal_pm) X G P x` THEN
  STRIP_TAC THEN
  MP_TAC(ISPECL
   [`u:(I)net`; `L:I->beal_pm`; `Y:I->(idx)group`; `A1:beal_pci_ctx`;
    `Q:beal_pci_raw`; `\(i:I) (p:idx). (y:I->idx->idx) i (ixfst p)`]
   BEAL_PCI_CTX_ATT) THEN
  ASM_SIMP_TAC[RH_PRICE_JOINT_SPLIT_IN_IXPROD] THEN
  ABBREV_TAC
   `A2:beal_pci_ctx =
    beal_pci_ctx_att (L:I->beal_pm) Y A1 Q (\i p. (y:I->idx->idx) i (ixfst p))` THEN
  STRIP_TAC THEN
  MP_TAC(ISPECL
   [`u:(I)net`; `L:I->beal_pm`;
    `\i:I. beal_ix_prod_group ((X:I->(idx)group) i) ((Y:I->(idx)group) i)`;
    `G:beal_pci_ctx`; `beal_pci_raw_prod (L:I->beal_pm) X Y P Q`;
    `\(i:I) (c:idx). ixpair ((x:I->idx->idx) i c) ((y:I->idx->idx) i c)`]
   BEAL_PCI_CTX_ATT) THEN
  ASM_SIMP_TAC[BEAL_IX_PROD_GROUP; TR_BASIC_IXPAIR_IN_IXPROD;
               BEAL_PCI_RAW_PROD_CLAUSES; BEAL_PCI_RAW_PROD] THEN
  ABBREV_TAC
   `A3:beal_pci_ctx =
    beal_pci_ctx_att (L:I->beal_pm)
      (\i. beal_ix_prod_group ((X:I->(idx)group) i) ((Y:I->(idx)group) i)) G
      (beal_pci_raw_prod L X Y P Q)
      (\i c. ixpair ((x:I->idx->idx) i c) ((y:I->idx->idx) i c))` THEN
  STRIP_TAC THEN BEAL_PCI_FACTS_TAC THEN
  SUBGOAL_THEN
   `beal_pci_ctx_iso (u:(I)net) (L:I->beal_pm) A3 A2
      (\i p. ixpair (ixfst (ixfst p)) (ixpair (ixsnd (ixfst p)) (ixsnd p)))`
  ASSUME_TAC THENL
   [MAP_EVERY (fun v -> FIRST_X_ASSUM(SUBST_ALL_TAC o SYM o check
      (fun th -> is_eq(concl th) && rand(concl th) = v)))
     [`A3:beal_pci_ctx`; `A2:beal_pci_ctx`; `A1:beal_pci_ctx`] THEN
    ASM_SIMP_TAC[beal_pci_ctx_iso; BEAL_PCI_BIJ_PROD_ASSOC; BEAL_PCI_CTX_ATT_CLAUSES;
      BEAL_PCI_RAW_PROD_CLAUSES;
      BEAL_PCI_ENV_IS_ISO_PROD_ASSOC; EVENTUALLY_TRUE; BEAL_PC_CARRIER_CLAUSES] THEN
    MATCH_MP_TAC ALWAYS_EVENTUALLY THEN X_GEN_TAC `i:I` THEN
    REWRITE_TAC[] THEN BEAL_PC_BODY_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`u:(I)net`; `L:I->beal_pm`; `A3:beal_pci_ctx`; `A2:beal_pci_ctx`;
    `\(i:I) (p:idx).
        ixpair (ixfst (ixfst p)) (ixpair (ixsnd (ixfst p)) (ixsnd p))`]
   BEAL_PCI_CTX_ISO_PRICE) THEN
  MP_TAC(SPEC_ALL BEAL_PCI_RAW_SEED_PRICE_PROD) THEN
  ASM_SIMP_TAC[beal_pci_ctx_inc] THEN
  DISCH_THEN(fun th1 -> DISCH_THEN(fun th2 ->
    BEAL_ASYM_ARITH_TAC[th1; th2])));;

(* The facts about the increments of a product probe that the three parts    *)
(* of BEAL_PCI_CTX_SUPPLIES_PROD use: BEAL_PCI_CTX_INC_PROD with the bound   *)
(* variable of the definition of beal_pci_ctx_supplies,                      *)
(* BEAL_PCI_CTX_INC_SWAP, four instances of BEAL_PCI_CTX_INC_NONNEG,         *)
(* BEAL_PCI_CTX_SUPPLIES_INC_ATT.                                            *)
let BEAL_PCI_CTX_INC_PROD_FACTS = prove
 (`!(u:(I)net) (L:I->beal_pm) X Y G P Q x y.
        beal_pc_series (u,L) /\ beal_pci_ctx u L G /\
        beal_pci_raw u L X P /\ beal_pci_raw u L Y Q /\
        (!i c. c IN beal_pci_ctx_car G i ==> x i c IN group_carrier (X i)) /\
        (!i c. c IN beal_pci_ctx_car G i ==> y i c IN group_carrier (Y i))
        ==> beal_asym_eq u
              (beal_pci_ctx_inc L (\i. beal_ix_prod_group (X i) (Y i)) G
                 (beal_pci_raw_prod L X Y P Q)
                 (\i d. ixpair (x i d) (y i d)))
              (\i. beal_pci_ctx_inc L X G P x i +
                   beal_pci_ctx_inc L Y (beal_pci_ctx_att L X G P x) Q
                     (\i p. y i (ixfst p)) i) /\
            beal_asym_eq u
              (\i. beal_pci_ctx_inc L X G P x i +
                   beal_pci_ctx_inc L Y (beal_pci_ctx_att L X G P x) Q
                     (\i p. y i (ixfst p)) i)
              (\i. beal_pci_ctx_inc L Y G Q y i +
                   beal_pci_ctx_inc L X (beal_pci_ctx_att L Y G Q y) P
                     (\i p. x i (ixfst p)) i) /\
            beal_asym_le u (\i. &0) (beal_pci_ctx_inc L X G P x) /\
            beal_asym_le u (\i. &0)
              (beal_pci_ctx_inc L Y (beal_pci_ctx_att L X G P x) Q
                 (\i p. y i (ixfst p))) /\
            beal_asym_le u (\i. &0) (beal_pci_ctx_inc L Y G Q y) /\
            beal_asym_le u (\i. &0)
              (beal_pci_ctx_inc L X (beal_pci_ctx_att L Y G Q y) P
                 (\i p. x i (ixfst p))) /\
            (beal_pci_ctx_supplies u L X G P x
             ==> beal_asym_eq u
                   (beal_pci_ctx_inc L Y (beal_pci_ctx_att L X G P x) Q
                      (\i p. y i (ixfst p)))
                   (beal_pci_ctx_inc L Y G Q y))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPEC_ALL BEAL_PCI_CTX_ATT) THEN
  STRIP_TAC THEN
  REPEAT CONJ_TAC THENL
   [ASM_SIMP_TAC[BEAL_PCI_CTX_INC_PROD];
    ASM_SIMP_TAC[BEAL_PCI_CTX_INC_SWAP];
    MATCH_MP_TAC BEAL_PCI_CTX_INC_NONNEG THEN ASM_SIMP_TAC[];
    ASM_SIMP_TAC[BEAL_PCI_CTX_INC_NONNEG; RH_PRICE_JOINT_SPLIT_IN_IXPROD];
    MATCH_MP_TAC BEAL_PCI_CTX_INC_NONNEG THEN ASM_SIMP_TAC[];
    MATCH_MP_TAC BEAL_PCI_CTX_INC_NONNEG THEN
    ASM_SIMP_TAC[RH_PRICE_JOINT_SPLIT_IN_IXPROD; BEAL_PCI_CTX_ATT];
    ASM_SIMP_TAC[BEAL_PCI_CTX_SUPPLIES_INC_ATT]]);;

let BEAL_PCI_CTX_SUPPLIES_PROD = prove
 (`!(u:(I)net) (L:I->beal_pm) X Y G P Q x y.
        beal_pc_series (u,L) /\ beal_pci_ctx u L G /\
        beal_pci_raw u L X P /\ beal_pci_raw u L Y Q /\
        (!i c. c IN beal_pci_ctx_car G i ==> x i c IN group_carrier (X i)) /\
        (!i c. c IN beal_pci_ctx_car G i ==> y i c IN group_carrier (Y i))
        ==> (beal_pci_ctx_supplies u L (\i. beal_ix_prod_group (X i) (Y i)) G
               (beal_pci_raw_prod L X Y P Q)
               (\i c. ixpair (x i c) (y i c)) <=>
             beal_pci_ctx_supplies u L X G P x /\
             beal_pci_ctx_supplies u L Y G Q y)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `!H f. beal_pci_ctx_ext (u:(I)net) (L:I->beal_pm) G H f
          ==> (!i d. d IN beal_pci_ctx_car H i
                     ==> (x:I->idx->idx) i (f i d) IN
                         group_carrier ((X:I->(idx)group) i)) /\
              (!i d. d IN beal_pci_ctx_car H i
                     ==> (y:I->idx->idx) i (f i d) IN
                         group_carrier ((Y:I->(idx)group) i))`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[beal_pci_ctx_ext];
    ALL_TAC] THEN
  EQ_TAC THENL
   [DISCH_THEN(LABEL_TAC "h" o GEN_REWRITE_RULE I [beal_pci_ctx_supplies]) THEN
    CONJ_TAC THEN REWRITE_TAC[beal_pci_ctx_supplies] THEN
    REPEAT GEN_TAC THEN
    STRIP_TAC THEN
    REMOVE_THEN "h" (MP_TAC o SPECL [`H:beal_pci_ctx`; `f:I->idx->idx`]) THEN
    ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL
     [`u:(I)net`; `L:I->beal_pm`; `X:I->(idx)group`; `Y:I->(idx)group`;
      `H:beal_pci_ctx`; `P:beal_pci_raw`; `Q:beal_pci_raw`;
      `\(i:I) (d:idx). (x:I->idx->idx) i (f i d)`;
      `\(i:I) (d:idx). (y:I->idx->idx) i (f i d)`]
     BEAL_PCI_CTX_INC_PROD_FACTS) THEN
    ASM_SIMP_TAC[] THEN
    DISCH_THEN(fun th -> DISCH_THEN(fun h ->
      let cs = CONJUNCTS th in
      BEAL_ASYM_ARITH_TAC
       [h; el 0 cs; el 1 cs; el 2 cs; el 3 cs; el 4 cs; el 5 cs]));
    STRIP_TAC THEN REWRITE_TAC[beal_pci_ctx_supplies] THEN
    REPEAT GEN_TAC THEN
    STRIP_TAC THEN
    MP_TAC(SPEC_ALL BEAL_PCI_CTX_SUPPLIES_EXT) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPECL [`H:beal_pci_ctx`; `f:I->idx->idx`] o
      GEN_REWRITE_RULE I [beal_pci_ctx_supplies] o check
      ((=) `beal_pci_ctx_supplies (u:(I)net) (L:I->beal_pm) Y G Q` o rator o concl))
          THEN
    FIRST_X_ASSUM(MP_TAC o SPECL [`H:beal_pci_ctx`; `f:I->idx->idx`] o
      GEN_REWRITE_RULE I [beal_pci_ctx_supplies] o check
      ((=) `beal_pci_ctx_supplies (u:(I)net) (L:I->beal_pm) X G P` o rator o concl))
          THEN
    ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL
     [`u:(I)net`; `L:I->beal_pm`; `X:I->(idx)group`; `Y:I->(idx)group`;
      `H:beal_pci_ctx`; `P:beal_pci_raw`; `Q:beal_pci_raw`;
      `\(i:I) (d:idx). (x:I->idx->idx) i (f i d)`;
      `\(i:I) (d:idx). (y:I->idx->idx) i (f i d)`]
     BEAL_PCI_CTX_INC_PROD_FACTS) THEN
    ASM_SIMP_TAC[] THEN
    DISCH_THEN(fun th -> DISCH_THEN(fun b0 -> DISCH_THEN(fun d0 ->
      let cs = CONJUNCTS th in
      BEAL_ASYM_ARITH_TAC[b0; d0; el 0 cs; el 6 cs])))]);;

(* The seed price of a finite product (the index set is a finite set J) *)
let BEAL_PCI_RAW_SEED_PRICE_PI = prove
 (`!(u:(I)net) (L:I->beal_pm) J X P.
        beal_pc_series (u,L) /\ FINITE J /\
        (!j. j IN J ==> beal_pci_raw u L (X j) (P j))
        ==> beal_asym_eq u
              (beal_pci_ctx_price L
                 (beal_pci_raw_seed L (\i. beal_ix_pi_group J (\j. X j i))
                    (beal_pci_raw_pi L J X P)))
              (\i. sum J
                    (\j. beal_pci_ctx_price L
                           (beal_pci_raw_seed L (X j) (P j)) i))`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP BEAL_PCI_SERIES_FACTS) THEN
  SUBGOAL_THEN
   `!j. j IN J
        ==> beal_pci_ctx (u:(I)net) (L:I->beal_pm)
              (beal_pci_raw_seed L ((X:idx->I->(idx)group) j)
                                   ((P:idx->beal_pci_raw) j)) /\
            beal_pci_ctx_car (beal_pci_raw_seed L (X j) (P j)) =
            beal_pci_raw_car (P j)`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[BEAL_PCI_RAW_SEED];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!j i. j IN J
          ==> FINITE (group_carrier ((X:idx->I->(idx)group) j (i:I))) /\
              FINITE (beal_pci_raw_car ((P:idx->beal_pci_raw) j) i) /\
              beal_cone_body ((L:I->beal_pm) i)
                (ixprod (group_carrier (X j i)) (beal_pci_raw_car (P j) i))
                (beal_pci_raw_body (P j) i)`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[BEAL_PCI_RAW_FACTS];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`u:(I)net`; `L:I->beal_pm`;
    `\i:I. beal_ix_pi_group J (\j. (X:idx->I->(idx)group) j i)`;
    `beal_pci_raw_pi (L:I->beal_pm) J X P`] BEAL_PCI_RAW_SEED) THEN
  ASM_SIMP_TAC[BEAL_PCI_RAW_PI_CLAUSES; BEAL_PCI_RAW_PI] THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`u:(I)net`; `L:I->beal_pm`; `J:idx->bool`;
    `\j:idx. beal_pci_raw_seed (L:I->beal_pm) ((X:idx->I->(idx)group) j)
                               ((P:idx->beal_pci_raw) j)`]
   BEAL_PCI_CTX_PI) THEN
  ASM_SIMP_TAC[] THEN
  SUBGOAL_THEN
   `!i:I. ixpi J (\j. beal_pci_ctx_car
                        (beal_pci_raw_seed (L:I->beal_pm)
                           ((X:idx->I->(idx)group) j)
                           ((P:idx->beal_pci_raw) j)) i) =
          ixpi J (\j. beal_pci_raw_car (P j) i)`
  ASSUME_TAC THENL
   [GEN_TAC THEN MATCH_MP_TAC TR_BASIC_IXPI_EQ THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`u:(I)net`; `L:I->beal_pm`; `J:idx->bool`;
    `\j:idx. beal_pci_raw_seed (L:I->beal_pm) ((X:idx->I->(idx)group) j)
                               ((P:idx->beal_pci_raw) j)`]
   BEAL_PCI_CTX_PRICE_PI) THEN
  ASM_SIMP_TAC[] THEN
  MATCH_MP_TAC EQ_IMP THEN AP_THM_TAC THEN AP_TERM_TAC THEN
  REWRITE_TAC[beal_pci_ctx_price] THEN ABS_TAC THEN
  ASM_REWRITE_TAC[BEAL_PCI_RAW_SEED_CLAUSES; BEAL_PCI_RAW_PI_CLAUSES;
                  BEAL_PCI_CTX_PI_CLAUSES] THEN
  AP_THM_TAC THEN AP_TERM_TAC THEN ASM_SIMP_TAC[BEAL_IX_PI_GROUP;
    BEAL_PCI_RAW_PI_CLAUSES] THEN
  SUBGOAL_THEN
   `!j p. j IN J /\
          p IN ixprod (ixpi J (\j. group_carrier
                                    ((X:idx->I->(idx)group) j (i:I))))
                      (ixpi J (\j. beal_pci_raw_car
                                    ((P:idx->beal_pci_raw) j) i))
          ==> ixpair (ixapp J (ixfst p) j) (ixapp J (ixsnd p) j) IN
              ixprod (group_carrier (X j i)) (beal_pci_raw_car (P j) i)`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[IMP_CONJ; RIGHT_FORALL_IMP_THM; TR_BASIC_FORALL_IN_IXPROD;
      TR_BASIC_IXPAIR; TR_BASIC_IXPAIR_IN_IXPROD; TR_BASIC_IXAPP_IN_IXPI];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!y. y IN ixpi J (\j. beal_pci_raw_car ((P:idx->beal_pci_raw) j) (i:I))
        ==> ixpair (ixfun J (\j. group_id ((X:idx->I->(idx)group) j i))) y IN
            ixprod (ixpi J (\j. group_carrier (X j i)))
                   (ixpi J (\j. beal_pci_raw_car (P j) i))`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[TR_BASIC_IXPAIR_IN_IXPROD; TR_BASIC_IXFUN_IN_IXPI;
                 GROUP_ID];
    ALL_TAC] THEN
  ASM_SIMP_TAC[BEAL_CONE_BODY_COMAP_SUM; BEAL_CONE_BODY_COMAP] THEN
  MATCH_MP_TAC BEAL_CONE_PRICE_SUM_CONGR THEN ASM_SMT_TAC[TR_BASIC_IXPAIR_IN_IXPROD;
    GROUP_ID; BEAL_CONE_BODY_COMAP_COMAP;
    BEAL_CONE_BODY_COMAP_CONGR; TR_BASIC_IXPAIR; TR_BASIC_IXAPP_IXFUN]);;

(* A tuple of pairs as the pair of the tuples, on codes (for                 *)
(* BEAL_PCI_CTX_INC_PI). The typing of the components, the bijection, the    *)
(* isomorphism of the product environments, the sum of sums of bodies, and   *)
(* the body identity.                                                        *)
let BEAL_PCI_PI_PROD_TYPING = prove
 (`!(J:idx->bool) C Y z j.
        FINITE J /\ z IN ixpi J (\j. ixprod (C j) (Y j)) /\ j IN J
        ==> ixfst (ixapp J z j) IN C j /\ ixsnd (ixapp J z j) IN Y j /\
            ixpair (ixfst (ixapp J z j)) (ixsnd (ixapp J z j)) = ixapp J z j`,
  ASM_SMT_TAC[TR_BASIC_IXAPP_IN_IXPI; RH_PRICE_JOINT_SPLIT_IN_IXPROD]);;

let BEAL_PCI_BIJ_PI_PROD = prove
 (`!(J:idx->bool) C Y.
        FINITE J
        ==> BIJ (\z. ixpair (ixfun J (\j. ixfst (ixapp J z j)))
                            (ixfun J (\j. ixsnd (ixapp J z j))))
                (ixpi J (\j. ixprod (C j) (Y j)))
                (ixprod (ixpi J C) (ixpi J Y))`,
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[BIJ; INJ; SURJ; TR_BASIC_IXPAIR_IN_IXPROD;
    TR_BASIC_IXFUN_IN_IXPI; BEAL_PCI_PI_PROD_TYPING] THEN CONJ_TAC THENL
   [MAP_EVERY X_GEN_TAC [`z:idx`; `w:idx`] THEN
    ASM_SIMP_TAC[TR_BASIC_IXPAIR; TR_BASIC_IXFUN_EQ] THEN STRIP_TAC THEN
    MP_TAC(ISPECL
     [`J:idx->bool`; `\j:idx. ixprod ((C:idx->idx->bool) j) (Y j)`;
      `\j:idx. ixprod ((C:idx->idx->bool) j) (Y j)`; `z:idx`; `w:idx`]
     TR_BASIC_IXPI_EXT) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
    X_GEN_TAC `j:idx` THEN DISCH_TAC THEN
    MP_TAC(SPEC_ALL BEAL_PCI_PI_PROD_TYPING) THEN
    MP_TAC(ISPECL [`J:idx->bool`; `C:idx->idx->bool`; `Y:idx->idx->bool`;
                   `w:idx`; `j:idx`] BEAL_PCI_PI_PROD_TYPING) THEN
    ASM_SMT_TAC[];
    REWRITE_TAC[TR_BASIC_FORALL_IN_IXPROD] THEN
    MAP_EVERY X_GEN_TAC [`a:idx`; `b:idx`] THEN STRIP_TAC THEN
    EXISTS_TAC `ixfun (J:idx->bool) (\j. ixpair (ixapp J a j) (ixapp J b j))` THEN
    CONJ_TAC THENL
     [ASM_SMT_TAC[TR_BASIC_IXFUN_IN_IXPI; TR_BASIC_IXPAIR_IN_IXPROD;
       TR_BASIC_IXAPP_IN_IXPI];
      ALL_TAC] THEN
    ASM_SMT_TAC[TR_BASIC_IXPAIR; TR_BASIC_IXFUN_EQ; TR_BASIC_IXAPP_IXFUN;
      TR_BASIC_IXFUN_IXAPP]]);;

let BEAL_PCI_ENV_IS_ISO_PI_PROD = prove
 (`!(J:idx->bool) A B.
        FINITE J
        ==> beal_cone_env_is_iso
              (beal_cone_env_pi J (\j. beal_cone_env_prod (A j) (B j)))
              (beal_cone_env_prod (beal_cone_env_pi J A) (beal_cone_env_pi J B))
              (\z. ixpair (ixfun J (\j. ixfst (ixapp J z j)))
                          (ixfun J (\j. ixsnd (ixapp J z j))))`,
  REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[beal_cone_env_is_iso; BEAL_CONE_ENV_PI; BEAL_CONE_ENV_PROD] THEN
  CONJ_TAC THENL
   [ASM_SMT_TAC[BEAL_PCI_BIJ_PI_PROD];
    ALL_TAC] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(GEN `j:idx` (ISPECL
   [`J:idx->bool`; `\k:idx. beal_cone_env_carrier ((A:idx->beal_env) k)`;
    `\k:idx. beal_cone_env_carrier ((B:idx->beal_env) k)`; `x:idx`; `j:idx`]
   BEAL_PCI_PI_PROD_TYPING)) THEN
  MP_TAC(GEN `j:idx` (ISPECL
   [`J:idx->bool`; `\k:idx. beal_cone_env_carrier ((A:idx->beal_env) k)`;
    `\k:idx. beal_cone_env_carrier ((B:idx->beal_env) k)`; `y:idx`; `j:idx`]
   BEAL_PCI_PI_PROD_TYPING)) THEN
  ASM_SMT_TAC[BEAL_CONE_ENV_PROD; TR_BASIC_IXFUN_IN_IXPI; TR_BASIC_IXAPP_IXFUN]);;

let BEAL_PCI_BODY_PI_ATT = prove
 (`!(M:beal_pm) (J:idx->bool) C CX YP bG bP x.
        beal_cone_price_model M /\ FINITE J /\
        (!j. j IN J
             ==> FINITE (C j) /\ FINITE (CX j) /\ FINITE (YP j) /\
                 beal_cone_body M (C j) (bG j) /\
                 beal_cone_body M (ixprod (CX j) (YP j)) (bP j) /\
                 (!c. c IN C j ==> x j c IN CX j))
        ==> beal_cone_body_sum M (ixpi J (\j. ixprod (C j) (YP j))) J
              (\j. beal_cone_body_comap M (ixprod (C j) (YP j))
                     (ixpi J (\j. ixprod (C j) (YP j)))
                     (beal_cone_body_add M (ixprod (C j) (YP j))
                        (beal_cone_body_comap M (C j) (ixprod (C j) (YP j))
                           (bG j) ixfst)
                        (beal_cone_body_comap M (ixprod (CX j) (YP j))
                           (ixprod (C j) (YP j)) (bP j)
                           (\p. ixpair (x j (ixfst p)) (ixsnd p))))
                     (\z. ixapp J z j)) =
            beal_cone_body_comap M (ixprod (ixpi J C) (ixpi J YP))
              (ixpi J (\j. ixprod (C j) (YP j)))
              (beal_cone_body_add M (ixprod (ixpi J C) (ixpi J YP))
                 (beal_cone_body_comap M (ixpi J C)
                    (ixprod (ixpi J C) (ixpi J YP))
                    (beal_cone_body_sum M (ixpi J C) J
                       (\j. beal_cone_body_comap M (C j) (ixpi J C) (bG j)
                              (\z. ixapp J z j)))
                    ixfst)
                 (beal_cone_body_comap M (ixprod (ixpi J CX) (ixpi J YP))
                    (ixprod (ixpi J C) (ixpi J YP))
                    (beal_cone_body_sum M (ixprod (ixpi J CX) (ixpi J YP)) J
                       (\j. beal_cone_body_comap M (ixprod (CX j) (YP j))
                              (ixprod (ixpi J CX) (ixpi J YP)) (bP j)
                              (\p. ixpair (ixapp J (ixfst p) j)
                                          (ixapp J (ixsnd p) j))))
                    (\p. ixpair (ixfun J (\j. x j (ixapp J (ixfst p) j)))
                                (ixsnd p))))
              (\z. ixpair (ixfun J (\j. ixfst (ixapp J z j)))
                          (ixfun J (\j. ixsnd (ixapp J z j))))`,
  REPEAT STRIP_TAC THEN
  ABBREV_TAC `T' = ixpi (J:idx->bool) (\j. ixprod ((C:idx->idx->bool) j) (YP j))` THEN
  ABBREV_TAC `U = ixprod (ixpi (J:idx->bool) (C:idx->idx->bool)) (ixpi J YP)` THEN
  ABBREV_TAC `V = ixprod (ixpi (J:idx->bool) (CX:idx->idx->bool)) (ixpi J YP)` THEN
  SUBGOAL_THEN
   `(!z j. z IN T' /\ j IN J
           ==> ixfst (ixapp J z j) IN (C:idx->idx->bool) j /\
               ixsnd (ixapp J z j) IN (YP:idx->idx->bool) j /\
               ixapp (J:idx->bool) z j IN ixprod (C j) (YP j)) /\
    (!z. z IN T'
         ==> ixpair (ixfun J (\j. ixfst (ixapp J z j)))
                    (ixfun J (\j. ixsnd (ixapp J z j))) IN U) /\
    (!p. p IN U ==> ixfst p IN ixpi J C /\ ixsnd p IN ixpi J YP) /\
    (!j w. j IN J /\ w IN ixpi J C ==> ixapp J w j IN C j) /\
    (!j w. j IN J /\ w IN ixpi J YP ==> ixapp J w j IN YP j) /\
    (!j w. j IN J /\ w IN ixpi J CX ==> ixapp J w j IN (CX:idx->idx->bool) j)`
  STRIP_ASSUME_TAC THENL
   [MAP_EVERY EXPAND_TAC ["T'"; "U"] THEN REPEAT CONJ_TAC THENL
     [REPEAT GEN_TAC THEN STRIP_TAC THEN
      ASM_SIMP_TAC[BEAL_PCI_PI_PROD_TYPING; RH_PRICE_JOINT_SPLIT_IN_IXPROD];
      MP_TAC(ISPECL [`J:idx->bool`; `C:idx->idx->bool`; `YP:idx->idx->bool`]
        BEAL_PCI_BIJ_PI_PROD) THEN
      ASM_REWRITE_TAC[BIJ; INJ] THEN SIMP_TAC[];
      SIMP_TAC[RH_PRICE_JOINT_SPLIT_IN_IXPROD];
      ASM_SMT_TAC[TR_BASIC_IXAPP_IN_IXPI];
      ASM_SMT_TAC[TR_BASIC_IXAPP_IN_IXPI];
      ASM_SMT_TAC[TR_BASIC_IXAPP_IN_IXPI]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(!p. p IN U
         ==> ixpair (ixfun J (\j. (x:idx->idx->idx) j (ixapp J (ixfst p) j)))
                    (ixsnd p) IN V) /\
    (!j p. j IN J /\ p IN V
           ==> ixpair (ixapp J (ixfst p) j) (ixapp J (ixsnd p) j) IN
               ixprod ((CX:idx->idx->bool) j) ((YP:idx->idx->bool) j))`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [ASM_SMT_TAC[TR_BASIC_IXPAIR_IN_IXPROD; TR_BASIC_IXFUN_IN_IXPI];
      EXPAND_TAC "V" THEN
      REWRITE_TAC[IMP_CONJ; RIGHT_FORALL_IMP_THM;
                  TR_BASIC_FORALL_IN_IXPROD] THEN
      ASM_SMT_TAC[TR_BASIC_IXPAIR; TR_BASIC_IXPAIR_IN_IXPROD]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(!j. j IN J
         ==> beal_cone_body (M:beal_pm) (ixpi J C)
               (beal_cone_body_comap M ((C:idx->idx->bool) j) (ixpi J C)
                  (bG j) (\z. ixapp J z j))) /\
    (!j. j IN J
         ==> beal_cone_body M V
               (beal_cone_body_comap M (ixprod (CX j) (YP j)) V (bP j)
                  (\p. ixpair (ixapp J (ixfst p) j) (ixapp J (ixsnd p) j))))`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[BEAL_CONE_BODY_COMAP];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `beal_cone_body (M:beal_pm) U
      (beal_cone_body_comap M (ixpi J C) U
         (beal_cone_body_sum M (ixpi J C) J
            (\j. beal_cone_body_comap M ((C:idx->idx->bool) j) (ixpi J C)
                   (bG j) (\z. ixapp J z j))) ixfst) /\
    beal_cone_body M U
      (beal_cone_body_comap M V U
         (beal_cone_body_sum M V J
            (\j. beal_cone_body_comap M (ixprod (CX j) (YP j)) V (bP j)
                   (\p. ixpair (ixapp J (ixfst p) j) (ixapp J (ixsnd p) j))))
         (\p. ixpair (ixfun J (\j. (x:idx->idx->idx) j (ixapp J (ixfst p) j)))
                     (ixsnd p)))`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[BEAL_CONE_BODY_COMAP; BEAL_CONE_BODY_SUM];
    ALL_TAC] THEN
  ASM_SIMP_TAC[BEAL_CONE_BODY_COMAP_ADD; BEAL_CONE_BODY_COMAP_COMAP;
               TR_BASIC_IXPAIR; BEAL_CONE_BODY_SUM] THEN
  SUBGOAL_THEN
   `!z. z IN T'
        ==> ixpair
              (ixfun J (\j. (x:idx->idx->idx) j
                              (ixapp J (ixfun J (\j. ixfst (ixapp J z j))) j)))
              (ixfun J (\j. ixsnd (ixapp J z j))) IN V`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[TR_BASIC_IXPAIR_IN_IXPROD; TR_BASIC_IXFUN_IN_IXPI];
    ALL_TAC] THEN
  ASM_SIMP_TAC[BEAL_CONE_BODY_COMAP_SUM; TR_BASIC_IXFUN_IN_IXPI] THEN
  W(fun (asl,w) ->
      let r = rand w in
      let f = rand(rand(rator r)) and g = rand(rand r) in
      MP_TAC(ISPECL [`M:beal_pm`; `T':idx->bool`; `J:idx->bool`; f; g]
        BEAL_CONE_BACK_SUM_ADD)) THEN
  ASM_SIMP_TAC[] THEN ANTS_TAC THENL
   [ASM_SMT_TAC[BEAL_CONE_BODY_COMAP; TR_BASIC_IXFUN_IN_IXPI];
    DISCH_THEN(SUBST1_TAC o SYM)] THEN
  MATCH_MP_TAC BEAL_CONE_PRICE_SUM_CONGR THEN ASM_SIMP_TAC[TR_BASIC_FORALL_IN_IXPROD;
    TR_BASIC_IXPAIR; TR_BASIC_IXPAIR_IN_IXPROD; BEAL_CONE_BODY_COMAP;
    BEAL_CONE_BODY_COMAP_ADD; BEAL_CONE_BODY_COMAP_COMAP; TR_BASIC_IXAPP_IXFUN;
      TR_BASIC_IXFUN_IN_IXPI]);;

(* The increment of a finite product (the values: ixfun J of the components) *)
let BEAL_PCI_CTX_INC_PI = prove
 (`!(u:(I)net) (L:I->beal_pm) J X G P x.
        beal_pc_series (u,L) /\ FINITE J /\
        (!j. j IN J ==> beal_pci_ctx u L (G j)) /\
        (!j. j IN J ==> beal_pci_raw u L (X j) (P j)) /\
        (!j i c. j IN J /\ c IN beal_pci_ctx_car (G j) i
                 ==> x j i c IN group_carrier (X j i))
        ==> beal_asym_eq u
              (beal_pci_ctx_inc L (\i. beal_ix_pi_group J (\j. X j i))
                 (beal_pci_ctx_pi L J G) (beal_pci_raw_pi L J X P)
                 (\i z. ixfun J (\j. x j i (ixapp J z j))))
              (\i. sum J (\j. beal_pci_ctx_inc L (X j) (G j) (P j) (x j) i))`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP BEAL_PCI_SERIES_FACTS) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_PCI_CTX_FAMILY_FACTS) THEN
  SUBGOAL_THEN
   `!j i. j IN J
          ==> FINITE (group_carrier ((X:idx->I->(idx)group) j (i:I))) /\
              FINITE (beal_pci_raw_car ((P:idx->beal_pci_raw) j) i) /\
              beal_cone_body ((L:I->beal_pm) i)
                (ixprod (group_carrier (X j i)) (beal_pci_raw_car (P j) i))
                (beal_pci_raw_body (P j) i)`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[BEAL_PCI_RAW_FACTS];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!j. j IN J
        ==> beal_pci_ctx (u:(I)net) (L:I->beal_pm)
              (beal_pci_ctx_att L ((X:idx->I->(idx)group) j)
                 ((G:idx->beal_pci_ctx) j) ((P:idx->beal_pci_raw) j) (x j)) /\
            beal_pci_ctx_car (beal_pci_ctx_att L (X j) (G j) (P j) (x j)) =
            (\i. ixprod (beal_pci_ctx_car (G j) i) (beal_pci_raw_car (P j) i))`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[BEAL_PCI_CTX_ATT];
    ALL_TAC] THEN
  MP_TAC(SPEC_ALL BEAL_PCI_CTX_PI) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`u:(I)net`; `L:I->beal_pm`;
    `\i:I. beal_ix_pi_group J (\j. (X:idx->I->(idx)group) j i)`;
    `beal_pci_ctx_pi (L:I->beal_pm) J G`;
    `beal_pci_raw_pi (L:I->beal_pm) J X P`;
    `\(i:I) (z:idx). ixfun J (\j:idx. (x:idx->I->idx->idx) j i (ixapp J z j))`]
   BEAL_PCI_CTX_ATT) THEN
  ASM_SIMP_TAC[BEAL_IX_PI_GROUP; BEAL_PCI_RAW_PI_CLAUSES; BEAL_PCI_RAW_PI] THEN
  ANTS_TAC THENL
   [ASM_SMT_TAC[TR_BASIC_IXFUN_IN_IXPI; TR_BASIC_IXAPP_IN_IXPI];
    ALL_TAC] THEN
  ABBREV_TAC
   `A:beal_pci_ctx =
    beal_pci_ctx_att (L:I->beal_pm)
      (\i. beal_ix_pi_group J (\j. (X:idx->I->(idx)group) j i))
      (beal_pci_ctx_pi L J G) (beal_pci_raw_pi L J X P)
      (\i z. ixfun J (\j. (x:idx->I->idx->idx) j i (ixapp J z j)))` THEN
  STRIP_TAC THEN
  MP_TAC(ISPECL
   [`u:(I)net`; `L:I->beal_pm`; `J:idx->bool`;
    `\j:idx. beal_pci_ctx_att (L:I->beal_pm) ((X:idx->I->(idx)group) j)
               ((G:idx->beal_pci_ctx) j) ((P:idx->beal_pci_raw) j)
               ((x:idx->I->idx->idx) j)`] BEAL_PCI_CTX_PI) THEN
  ASM_SIMP_TAC[] THEN
  SUBGOAL_THEN
   `!i:I. ixpi J (\j. beal_pci_ctx_car
                        (beal_pci_ctx_att (L:I->beal_pm)
                           ((X:idx->I->(idx)group) j)
                           ((G:idx->beal_pci_ctx) j)
                           ((P:idx->beal_pci_raw) j)
                           ((x:idx->I->idx->idx) j)) i) =
          ixpi J (\j. ixprod (beal_pci_ctx_car (G j) i)
                             (beal_pci_raw_car (P j) i))`
  ASSUME_TAC THENL
   [GEN_TAC THEN MATCH_MP_TAC TR_BASIC_IXPI_EQ THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC
   `B:beal_pci_ctx =
    beal_pci_ctx_pi (L:I->beal_pm) J
      (\j. beal_pci_ctx_att L ((X:idx->I->(idx)group) j)
             ((G:idx->beal_pci_ctx) j) ((P:idx->beal_pci_raw) j)
             ((x:idx->I->idx->idx) j))` THEN
  STRIP_TAC THEN
  SUBGOAL_THEN
   `beal_pci_ctx_iso (u:(I)net) (L:I->beal_pm) A B
      (\i z. ixpair (ixfun (J:idx->bool) (\j. ixfst (ixapp J z j)))
                    (ixfun J (\j. ixsnd (ixapp J z j))))`
  ASSUME_TAC THENL
   [MAP_EVERY (fun v -> FIRST_X_ASSUM(SUBST_ALL_TAC o SYM o check
      (fun th -> is_eq(concl th) && rand(concl th) = v)))
     [`A:beal_pci_ctx`; `B:beal_pci_ctx`] THEN
    ASM_SIMP_TAC[beal_pci_ctx_iso; BEAL_PCI_CTX_ATT_CLAUSES; BEAL_PCI_CTX_PI_CLAUSES;
      BEAL_PCI_RAW_PI_CLAUSES; BEAL_PCI_BIJ_PI_PROD; BEAL_IX_PI_GROUP] THEN
    CONJ_TAC THEN MATCH_MP_TAC ALWAYS_EVENTUALLY THEN X_GEN_TAC `i:I` THEN
    REWRITE_TAC[] THENL
     [ASM_SMT_TAC[BEAL_PCI_ENV_IS_ISO_PI_PROD];
      ASM_SIMP_TAC[GSYM BEAL_PCI_BODY_PI_ATT] THEN
      ASM_SMT_TAC[BEAL_CONE_PRICE_SUM_CONGR]];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`u:(I)net`; `L:I->beal_pm`; `A:beal_pci_ctx`; `B:beal_pci_ctx`;
    `\(i:I) (z:idx). ixpair (ixfun (J:idx->bool) (\j. ixfst (ixapp J z j)))
                            (ixfun J (\j. ixsnd (ixapp J z j)))`]
   BEAL_PCI_CTX_ISO_PRICE) THEN
  MP_TAC(ISPECL
   [`u:(I)net`; `L:I->beal_pm`; `J:idx->bool`;
    `\j:idx. beal_pci_ctx_att (L:I->beal_pm) ((X:idx->I->(idx)group) j)
               ((G:idx->beal_pci_ctx) j) ((P:idx->beal_pci_raw) j)
               ((x:idx->I->idx->idx) j)`] BEAL_PCI_CTX_PRICE_PI) THEN
  MP_TAC(SPEC_ALL BEAL_PCI_CTX_PRICE_PI) THEN
  MP_TAC(SPEC_ALL BEAL_PCI_RAW_SEED_PRICE_PI) THEN
  ASM_SIMP_TAC[beal_pci_ctx_inc; SUM_SUB] THEN
  CONV_TAC(ONCE_DEPTH_CONV(fun tm ->
    match tm with
      Comb(Comb(Const("sum",_),_),Abs(v,_)) when fst(dest_var v) = "x" ->
        RAND_CONV(ALPHA_CONV `j:idx`) tm
    | _ -> failwith "rename")) THEN
  DISCH_THEN(fun th1 -> DISCH_THEN(fun th2 -> DISCH_THEN(fun th3 ->
    DISCH_THEN(fun th4 -> BEAL_ASYM_ARITH_TAC[th1; th2; th3; th4])))));;

type_invention_error := false;;
