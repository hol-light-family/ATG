(* ========================================================================= *)
(* Raw probes from bodies, taps, shifts, products and finite products, with  *)
(* their validity (part of the internal model of the probe calculus).        *)
(*                                                                           *)
(*   beal_pci_raw_of_body L X b     the raw probe of a family of bodies      *)
(*   beal_pci_raw_tap L X s         the raw probe of a tap                   *)
(*   beal_pci_raw_shift L X P s     the shift of a raw probe                 *)
(*   beal_pci_raw_prod L X Y P Q    the product of two raw probes            *)
(*   beal_pci_raw_pi L J X P        the finite product of raw probes         *)
(* Theorems:                                                                 *)
(*   the unfolding clauses BEAL_PCI_RAW_OF_BODY_CLAUSES,                     *)
(*     _RAW_SHIFT_CLAUSES, _RAW_PROD_CLAUSES, _RAW_PI_CLAUSES: the           *)
(*     components of the constructed raw probes with the projections         *)
(*     folded (beal_pci_raw_grp, _env, _body, _car); the carrier of          *)
(*     beal_pci_raw_pi needs FINITE J;                                       *)
(*   additive environments: BEAL_PCI_ADDITIVE_ENV_PROD, _ADDITIVE_ENV_ATOM,  *)
(*     _ADDITIVE_ENV_PI;                                                     *)
(*   validity of constructed families of bodies: BEAL_PCI_GOOD_MONO,         *)
(*     BEAL_PCI_VALID_COMAP, _VALID_PAIR, _VALID_SUM, _VALID_TAP,            *)
(*     _VALID_SHIFT;                                                         *)
(*   the constructors give raw probes: BEAL_PCI_RAW_OF_BODY, _RAW_TAP,       *)
(*     _RAW_SHIFT, _RAW_PROD, _RAW_PI (the constructed triple is shown to    *)
(*     be a raw probe).                                                      *)
(* Lemmas (of general use above): BEAL_PCI_RAW_CAR_GRP (group_carrier        *)
(* (beal_pci_raw_grp P i) = beal_pci_raw_car P i, for every triple),         *)
(* BEAL_PCI_GROUPS_PROD, _GROUPS_PI (the products of families of finite      *)
(* abelian groups are such families), BEAL_PCI_HOM_IXFST, _HOM_PROD_LEFT,    *)
(* _HOM_PROD_RIGHT, _HOM_PI (the projections that occur in                   *)
(* beal_pci_raw_of_body, beal_pci_raw_prod, beal_pci_raw_pi are group        *)
(* homomorphisms).                                                           *)
(*                                                                           *)
(* Encoding: the general rules (finite types are finite sets of idx; the     *)
(* series is the two arguments u:(I)net, L:I->beal_pm; maps between          *)
(* families are x:I->idx->idx, meaningful on the carriers; equivalences are  *)
(* maps with BIJ; asymptotic quantities are representatives I->real with     *)
(* beal_asym_eq u, beal_asym_le u) are in the header of                      *)
(* Beal/beal_probe_calculus_raw_probes.ml.                                   *)
(* The seed group of beal_pci_raw_of_body is beal_ix_unit_group with the     *)
(* atom environment on {ixunit}. The index set of beal_pci_raw_pi is a       *)
(* finite set J of idx; the families X and P are indexed by idx and used on  *)
(* J only; the body is beal_cone_body_sum over J; the groups are             *)
(* beal_ix_prod_group, beal_ix_pi_group of Beal/beal_lib_ix.ml.              *)
(* - The additive maps of BEAL_PCI_VALID_COMAP, _VALID_PAIR, _VALID_SUM are  *)
(*   maps with group_homomorphism; their injectivity is relative to the      *)
(*   carriers.                                                               *)
(* - BEAL_PCI_VALID_SUM: the index set is a finite set J:K->bool of any      *)
(*   type K; the sum is beal_cone_body_sum over J and the hypotheses are     *)
(*   asked for j IN J.                                                       *)
(* - BEAL_PCI_ADDITIVE_ENV_ATOM, _ADDITIVE_ENV_PI, _ADDITIVE_ENV_PROD: the   *)
(*   group is an argument of beal_pci_additive_env (G; beal_ix_prod_group G  *)
(*   H; beal_ix_pi_group J G).                                               *)
(* - BEAL_PCI_VALID_PAIR is not BEAL_PC_VALID_PAIR of                        *)
(*   Beal/beal_probe_calculus_validity.ml, which is the unfolding of         *)
(*   beal_pc_valid at a pair.                                                *)
(* Proofs. BEAL_PCI_VALID_SUM: the separation of the sum is                  *)
(* BEAL_CONE_BODY_SEP_PI pulled back along z |-> ixfun J (\j. f j i z)       *)
(* (BEAL_CONE_BODY_SEP_COMAP), with BEAL_CONE_BODY_COMAP_SUM and the         *)
(* congruence of the sum; it holds also at J = {} (the carrier of Z i is     *)
(* then a point). The finite conjunction of eventual properties is           *)
(* EVENTUALLY_FORALL of the library. The cost laws enter                     *)
(* BEAL_PCI_VALID_SHIFT and BEAL_PCI_RAW_SHIFT through BEAL_PCI_WEAK_SHIFT   *)
(* of Beal/beal_probe_calculus_frames.ml, which has the needs lines for      *)
(* them.                                                                     *)
(* Inputs: Beal/beal_probe_calculus_frames.ml.                               *)
(* Arithmetic priority: real.                                                *)
(* ========================================================================= *)
(* Pruned for this repository: 30 of the 31 theorems of this file are kept.  *)

type_invention_error := false;;
needs "Beal/pbeal_prelude.ml";;
needs "Beal/beal_prelude.ml";;
needs "Beal/beal_probe_calculus_frames.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* Raw probes from bodies, taps, shifts, products: the definitions.          *)
(* ------------------------------------------------------------------------- *)

(* The raw probe of a family of bodies (the seed is the unit group)          *)
let beal_pci_raw_of_body = new_definition
 `beal_pci_raw_of_body (L:I->beal_pm) (X:I->(idx)group) (b:I->beal_body) =
    ((\i:I. beal_ix_unit_group),
     (\i:I. beal_cone_env_atom beal_cone_sector_default {ixunit}),
     (\i. beal_cone_body_comap (L i) (group_carrier (X i))
            (ixprod (group_carrier (X i)) {ixunit}) (b i) ixfst))`;;

(* The raw probe of a tap                                                    *)
let beal_pci_raw_tap = new_definition
 `beal_pci_raw_tap (L:I->beal_pm) (X:I->(idx)group) (s:I->real^2) =
    beal_pci_raw_of_body L X
      (\i. beal_cone_body_tap (L i) (group_carrier (X i)) (s i) (\x:idx. x))`;;

(* The shift of a raw probe                                                  *)
let beal_pci_raw_shift = new_definition
 `beal_pci_raw_shift (L:I->beal_pm) (X:I->(idx)group) (P:beal_pci_raw)
                    (s:I->real^2) =
    (beal_pci_raw_grp P,beal_pci_raw_env P,
     (\i. beal_cone_body_shift (L i)
            (ixprod (group_carrier (X i)) (beal_pci_raw_car P i))
            (beal_pci_raw_body P i) (s i)))`;;

(* The product of two raw probes: a raw probe for the product of X and Y *)
let beal_pci_raw_prod = new_definition
 `beal_pci_raw_prod (L:I->beal_pm) (X:I->(idx)group) (Y:I->(idx)group)
                   (P:beal_pci_raw) (Q:beal_pci_raw) =
    ((\i. beal_ix_prod_group (beal_pci_raw_grp P i) (beal_pci_raw_grp Q i)),
     (\i. beal_cone_env_prod (beal_pci_raw_env P i) (beal_pci_raw_env Q i)),
     (\i. beal_cone_body_add (L i)
            (ixprod (ixprod (group_carrier (X i)) (group_carrier (Y i)))
                    (ixprod (beal_pci_raw_car P i) (beal_pci_raw_car Q i)))
            (beal_cone_body_comap (L i)
               (ixprod (group_carrier (X i)) (beal_pci_raw_car P i))
               (ixprod (ixprod (group_carrier (X i)) (group_carrier (Y i)))
                       (ixprod (beal_pci_raw_car P i) (beal_pci_raw_car Q i)))
               (beal_pci_raw_body P i)
               (\p. ixpair (ixfst (ixfst p)) (ixfst (ixsnd p))))
            (beal_cone_body_comap (L i)
               (ixprod (group_carrier (Y i)) (beal_pci_raw_car Q i))
               (ixprod (ixprod (group_carrier (X i)) (group_carrier (Y i)))
                       (ixprod (beal_pci_raw_car P i) (beal_pci_raw_car Q i)))
               (beal_pci_raw_body Q i)
               (\p. ixpair (ixsnd (ixfst p)) (ixsnd (ixsnd p))))))`;;

(* The finite product of the raw probes P j for X j: the index set is a      *)
(* finite set J of idx                                                       *)
let beal_pci_raw_pi = new_definition
 `beal_pci_raw_pi (L:I->beal_pm) (J:idx->bool) (X:idx->I->(idx)group)
                 (P:idx->beal_pci_raw) =
    ((\i. beal_ix_pi_group J (\j. beal_pci_raw_grp (P j) i)),
     (\i. beal_cone_env_pi J (\j. beal_pci_raw_env (P j) i)),
     (\i. beal_cone_body_sum (L i)
            (ixprod (ixpi J (\j. group_carrier (X j i)))
                    (ixpi J (\j. beal_pci_raw_car (P j) i)))
            J
            (\j. beal_cone_body_comap (L i)
                   (ixprod (group_carrier (X j i)) (beal_pci_raw_car (P j) i))
                   (ixprod (ixpi J (\j. group_carrier (X j i)))
                           (ixpi J (\j. beal_pci_raw_car (P j) i)))
                   (beal_pci_raw_body (P j) i)
                   (\p. ixpair (ixapp J (ixfst p) j)
                               (ixapp J (ixsnd p) j)))))`;;

(* ------------------------------------------------------------------------- *)
(* The unfolding clauses: the components of the constructed raw probes,      *)
(* with the projections folded.                                              *)
(* ------------------------------------------------------------------------- *)

let BEAL_PCI_RAW_OF_BODY_CLAUSES = prove
 (`!(L:I->beal_pm) X b.
        beal_pci_raw_grp (beal_pci_raw_of_body L X b) =
        (\i. beal_ix_unit_group) /\
        beal_pci_raw_env (beal_pci_raw_of_body L X b) =
        (\i. beal_cone_env_atom beal_cone_sector_default {ixunit}) /\
        beal_pci_raw_body (beal_pci_raw_of_body L X b) =
        (\i. beal_cone_body_comap (L i) (group_carrier (X i))
               (ixprod (group_carrier (X i)) {ixunit}) (b i) ixfst) /\
        beal_pci_raw_car (beal_pci_raw_of_body L X b) = (\i. {ixunit})`,
  REWRITE_TAC[beal_pci_raw_of_body; beal_pci_raw_grp; beal_pci_raw_env;
              beal_pci_raw_body; beal_pci_raw_car; BEAL_IX_UNIT_GROUP]);;

let BEAL_PCI_RAW_SHIFT_CLAUSES = prove
 (`!(L:I->beal_pm) X P s.
        beal_pci_raw_grp (beal_pci_raw_shift L X P s) = beal_pci_raw_grp P /\
        beal_pci_raw_env (beal_pci_raw_shift L X P s) = beal_pci_raw_env P /\
        beal_pci_raw_body (beal_pci_raw_shift L X P s) =
        (\i. beal_cone_body_shift (L i)
               (ixprod (group_carrier (X i)) (beal_pci_raw_car P i))
               (beal_pci_raw_body P i) (s i)) /\
        beal_pci_raw_car (beal_pci_raw_shift L X P s) = beal_pci_raw_car P`,
  REWRITE_TAC[beal_pci_raw_shift; beal_pci_raw_grp; beal_pci_raw_env;
              beal_pci_raw_body; beal_pci_raw_car]);;

let BEAL_PCI_RAW_PROD_CLAUSES = prove
 (`!(L:I->beal_pm) X Y P Q.
        beal_pci_raw_grp (beal_pci_raw_prod L X Y P Q) =
        (\i. beal_ix_prod_group (beal_pci_raw_grp P i) (beal_pci_raw_grp Q i)) /\
        beal_pci_raw_env (beal_pci_raw_prod L X Y P Q) =
        (\i. beal_cone_env_prod (beal_pci_raw_env P i) (beal_pci_raw_env Q i)) /\
        beal_pci_raw_body (beal_pci_raw_prod L X Y P Q) =
        (\i. beal_cone_body_add (L i)
               (ixprod (ixprod (group_carrier (X i)) (group_carrier (Y i)))
                       (ixprod (beal_pci_raw_car P i) (beal_pci_raw_car Q i)))
               (beal_cone_body_comap (L i)
                  (ixprod (group_carrier (X i)) (beal_pci_raw_car P i))
                  (ixprod (ixprod (group_carrier (X i)) (group_carrier (Y i)))
                          (ixprod (beal_pci_raw_car P i) (beal_pci_raw_car Q i)))
                  (beal_pci_raw_body P i)
                  (\p. ixpair (ixfst (ixfst p)) (ixfst (ixsnd p))))
               (beal_cone_body_comap (L i)
                  (ixprod (group_carrier (Y i)) (beal_pci_raw_car Q i))
                  (ixprod (ixprod (group_carrier (X i)) (group_carrier (Y i)))
                          (ixprod (beal_pci_raw_car P i) (beal_pci_raw_car Q i)))
                  (beal_pci_raw_body Q i)
                  (\p. ixpair (ixsnd (ixfst p)) (ixsnd (ixsnd p))))) /\
        beal_pci_raw_car (beal_pci_raw_prod L X Y P Q) =
        (\i. ixprod (beal_pci_raw_car P i) (beal_pci_raw_car Q i))`,
  REWRITE_TAC[beal_pci_raw_prod; beal_pci_raw_grp; beal_pci_raw_env;
              beal_pci_raw_body; beal_pci_raw_car; BEAL_IX_PROD_GROUP]);;

let BEAL_PCI_RAW_PI_CLAUSES = prove
 (`!(L:I->beal_pm) J X P.
        beal_pci_raw_grp (beal_pci_raw_pi L J X P) =
        (\i. beal_ix_pi_group J (\j. beal_pci_raw_grp (P j) i)) /\
        beal_pci_raw_env (beal_pci_raw_pi L J X P) =
        (\i. beal_cone_env_pi J (\j. beal_pci_raw_env (P j) i)) /\
        beal_pci_raw_body (beal_pci_raw_pi L J X P) =
        (\i. beal_cone_body_sum (L i)
               (ixprod (ixpi J (\j. group_carrier (X j i)))
                       (ixpi J (\j. beal_pci_raw_car (P j) i)))
               J
               (\j. beal_cone_body_comap (L i)
                      (ixprod (group_carrier (X j i)) (beal_pci_raw_car (P j) i))
                      (ixprod (ixpi J (\j. group_carrier (X j i)))
                              (ixpi J (\j. beal_pci_raw_car (P j) i)))
                      (beal_pci_raw_body (P j) i)
                      (\p. ixpair (ixapp J (ixfst p) j)
                                  (ixapp J (ixsnd p) j)))) /\
        (FINITE J
         ==> beal_pci_raw_car (beal_pci_raw_pi L J X P) =
             (\i. ixpi J (\j. beal_pci_raw_car (P j) i)))`,
  ASM_SIMP_TAC[beal_pci_raw_pi; beal_pci_raw_grp; beal_pci_raw_env;
    beal_pci_raw_body; beal_pci_raw_car; BEAL_IX_PI_GROUP]);;

(* ------------------------------------------------------------------------- *)
(* Additive environments.                                                    *)
(* ------------------------------------------------------------------------- *)

let BEAL_PCI_ADDITIVE_ENV_PROD = prove
 (`!G H A B.
        beal_pci_additive_env G A /\ beal_pci_additive_env H B
        ==> beal_pci_additive_env (beal_ix_prod_group G H)
                                  (beal_cone_env_prod A B)`,
  ASM_SIMP_TAC[beal_pci_additive_env; BEAL_CONE_ENVIRONMENT_PROD_REL;
    BEAL_IX_PROD_GROUP_COMPONENTS; TR_BASIC_IXPAIR; TR_BASIC_IXPAIR_IN_IXPROD;
    TR_BASIC_IXPROD_FST_SND; GROUP_MUL; GROUP_INV]);;

let BEAL_PCI_ADDITIVE_ENV_ATOM = prove
 (`!G si. beal_pci_additive_env G (beal_cone_env_atom si (group_carrier G))`,
  ASM_SMT_TAC[beal_pci_additive_env; BEAL_CONE_ENV_ATOM; GROUP_MUL; GROUP_INV]);;

(* J is a finite set of idx *)
let BEAL_PCI_ADDITIVE_ENV_PI = prove
 (`!J G A.
        FINITE J /\ (!j. j IN J ==> beal_pci_additive_env (G j) (A j))
        ==> beal_pci_additive_env (beal_ix_pi_group J G) (beal_cone_env_pi J A)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[beal_pci_additive_env] THEN STRIP_TAC THEN
  ASM_SIMP_TAC[BEAL_CONE_ENV_PI; BEAL_IX_PI_GROUP_COMPONENTS] THEN
  SUBGOAL_THEN
   `ixpi J (\k:idx. beal_cone_env_carrier (A k)) =
    ixpi J (\j. group_carrier ((G:idx->(idx)group) j))`
  SUBST1_TAC THENL
   [MATCH_MP_TAC TR_BASIC_IXPI_EQ THEN ASM_SIMP_TAC[]; ALL_TAC] THEN
  ASM_SIMP_TAC[TR_BASIC_IXFUN_IN_IXPI; TR_BASIC_IXAPP_IXFUN;
    TR_BASIC_IXAPP_IN_IXPI; GROUP_MUL; GROUP_INV]);;

(* ------------------------------------------------------------------------- *)
(* Validity of constructed families of bodies. An additive map f from Z to   *)
(* X is a map with group_homomorphism (Z i,X i) (f i); injectivity is        *)
(* relative to the carriers.                                                 *)
(* ------------------------------------------------------------------------- *)

(* No typing hypothesis is needed *)
let BEAL_PCI_GOOD_MONO = prove
 (`!(M:beal_pm) G b d e.
        beal_pc_good M G b d /\ d <= e ==> beal_pc_good M G b e`,
  ASM_SMT_TAC[beal_pc_good; BEAL_CONE_BODY_FRAME_LE_MONO]);;

let BEAL_PCI_VALID_COMAP = prove
 (`!(u:(I)net) (L:I->beal_pm) X Z b f.
        beal_pc_series (u,L) /\ beal_pc_groups X /\ beal_pc_groups Z /\
        (!i. beal_cone_body (L i) (group_carrier (X i)) (b i)) /\
        beal_pc_valid (u,L) X b /\
        (!i. group_homomorphism (Z i,X i) (f i)) /\
        (!i x y. x IN group_carrier (Z i) /\ y IN group_carrier (Z i) /\
                 f i x = f i y ==> x = y)
        ==> beal_pc_valid (u,L) Z
              (\i. beal_cone_body_comap (L i) (group_carrier (X i))
                     (group_carrier (Z i)) (b i) (f i))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN MATCH_MP_TAC BEAL_PCI_WEAK_VALID THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC BEAL_PCI_WEAK_COMAP THEN ASM_SIMP_TAC[BEAL_PCI_WEAK];
    FIRST_ASSUM(MP_TAC o MATCH_MP BEAL_PCI_VALID_SEP) THEN
    BEAL_PCI_FACTS_TAC THEN
    MATCH_MP_TAC(REWRITE_RULE[IMP_CONJ] EVENTUALLY_MONO) THEN
    X_GEN_TAC `i:I` THEN REWRITE_TAC[] THEN DISCH_TAC THEN
    MATCH_MP_TAC BEAL_CONE_BODY_SEP_COMAP THEN ASM_REWRITE_TAC[] THEN
    RULE_ASSUM_TAC(REWRITE_RULE[group_homomorphism; SUBSET;
                                FORALL_IN_IMAGE]) THEN
    ASM_SMT_TAC[]]);;

(* Not to be confused with the unfolding BEAL_PC_VALID_PAIR of               *)
(* Beal/beal_probe_calculus_validity.ml                                      *)
let BEAL_PCI_VALID_PAIR = prove
 (`!(u:(I)net) (L:I->beal_pm) X Y Z b b' f g.
        beal_pc_series (u,L) /\ beal_pc_groups X /\ beal_pc_groups Y /\
        beal_pc_groups Z /\
        (!i. beal_cone_body (L i) (group_carrier (X i)) (b i)) /\
        (!i. beal_cone_body (L i) (group_carrier (Y i)) (b' i)) /\
        beal_pc_valid (u,L) X b /\ beal_pc_valid (u,L) Y b' /\
        (!i. group_homomorphism (Z i,X i) (f i)) /\
        (!i. group_homomorphism (Z i,Y i) (g i)) /\
        (!i x y. x IN group_carrier (Z i) /\ y IN group_carrier (Z i) /\
                 f i x = f i y /\ g i x = g i y ==> x = y)
        ==> beal_pc_valid (u,L) Z
              (\i. beal_cone_body_add (L i) (group_carrier (Z i))
                     (beal_cone_body_comap (L i) (group_carrier (X i))
                        (group_carrier (Z i)) (b i) (f i))
                     (beal_cone_body_comap (L i) (group_carrier (Y i))
                        (group_carrier (Z i)) (b' i) (g i)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN BEAL_PCI_FACTS_TAC THEN
  MP_TAC(ISPECL [`Z:I->(idx)group`; `X:I->(idx)group`; `f:I->idx->idx`]
    BEAL_PCI_HOM_FACTS) THEN
  MP_TAC(ISPECL [`Z:I->(idx)group`; `Y:I->(idx)group`; `g:I->idx->idx`]
    BEAL_PCI_HOM_FACTS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  SUBGOAL_THEN
   `(!i. beal_cone_body ((L:I->beal_pm) i)
           (group_carrier ((Z:I->(idx)group) i))
           (beal_cone_body_comap (L i) (group_carrier ((X:I->(idx)group) i))
              (group_carrier (Z i)) ((b:I->beal_body) i)
              ((f:I->idx->idx) i))) /\
    (!i. beal_cone_body (L i) (group_carrier (Z i))
           (beal_cone_body_comap (L i) (group_carrier ((Y:I->(idx)group) i))
              (group_carrier (Z i)) ((b':I->beal_body) i)
              ((g:I->idx->idx) i)))`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN GEN_TAC THEN BEAL_PC_TYPING_TAC[]; ALL_TAC] THEN
  MATCH_MP_TAC BEAL_PCI_WEAK_VALID THEN CONJ_TAC THENL
   [ASM_SIMP_TAC[BEAL_PCI_WEAK_ADD; BEAL_PCI_WEAK_COMAP; BEAL_PCI_WEAK];
    ALL_TAC] THEN
  MP_TAC(SPEC_ALL BEAL_PCI_VALID_SEP) THEN
  MP_TAC(ISPECL [`u:(I)net`; `L:I->beal_pm`; `Y:I->(idx)group`;
                 `b':I->beal_body`] BEAL_PCI_VALID_SEP) THEN
  ASM_REWRITE_TAC[IMP_IMP; GSYM EVENTUALLY_AND] THEN
  MATCH_MP_TAC(REWRITE_RULE[IMP_CONJ] EVENTUALLY_MONO) THEN
  X_GEN_TAC `i:I` THEN REWRITE_TAC[] THEN STRIP_TAC THEN
  REWRITE_TAC[beal_cone_body_sep] THEN
  MATCH_MP_TAC(INST_TYPE [`:idx#idx`,`:B`] BEAL_CONE_BODY_ENCODES_MONO) THEN
  EXISTS_TAC `\z:idx. (f:I->idx->idx) i z,(g:I->idx->idx) i z` THEN
  CONJ_TAC THENL
   [ALL_TAC; ASM_SMT_TAC[]] THEN
  MP_TAC(ISPECL
   [`(L:I->beal_pm) i`; `group_carrier ((Z:I->(idx)group) i)`;
    `beal_cone_body_add ((L:I->beal_pm) i)
       (group_carrier ((Z:I->(idx)group) i))
       (beal_cone_body_comap (L i) (group_carrier ((X:I->(idx)group) i))
          (group_carrier (Z i)) ((b:I->beal_body) i) ((f:I->idx->idx) i))
       (beal_cone_body_comap (L i) (group_carrier ((Y:I->(idx)group) i))
          (group_carrier (Z i)) ((b':I->beal_body) i) ((g:I->idx->idx) i))`;
    `(f:I->idx->idx) i`; `(g:I->idx->idx) i`]
   BEAL_CONE_BODY_ENCODES_PAIR) THEN
  ASM_SMT_TAC[BEAL_CONE_BODY_ADD; BEAL_CONE_BODY_ENCODES_ADD_RIGHT;
    BEAL_CONE_BODY_SEP_ENCODES_COMAP; BEAL_CONE_BODY_ENCODES_ADD_LEFT]);;

(* J is a finite set, of any type; the sum is the sum over J; the            *)
(* hypotheses are asked for the j in J                                       *)
let BEAL_PCI_VALID_SUM = prove
 (`!(u:(I)net) (L:I->beal_pm) (J:K->bool) X Z b f.
        beal_pc_series (u,L) /\ FINITE J /\
        (!j. j IN J ==> beal_pc_groups (X j)) /\ beal_pc_groups Z /\
        (!j i. j IN J
               ==> beal_cone_body (L i) (group_carrier (X j i)) (b j i)) /\
        (!j. j IN J ==> beal_pc_valid (u,L) (X j) (b j)) /\
        (!j i. j IN J ==> group_homomorphism (Z i,X j i) (f j i)) /\
        (!i x y. x IN group_carrier (Z i) /\ y IN group_carrier (Z i) /\
                 (!j. j IN J ==> f j i x = f j i y) ==> x = y)
        ==> beal_pc_valid (u,L) Z
              (\i. beal_cone_body_sum (L i) (group_carrier (Z i)) J
                     (\j. beal_cone_body_comap (L i) (group_carrier (X j i))
                            (group_carrier (Z i)) (b j i) (f j i)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN POP_ASSUM(fun zinj ->
  BEAL_PCI_FACTS_TAC THEN
  SUBGOAL_THEN
   `!j i. j IN J ==> FINITE (group_carrier ((X:K->I->(idx)group) j i))`
  ASSUME_TAC THENL [ASM_SMT_TAC[beal_pc_groups]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!j i z. j IN J /\ z IN group_carrier ((Z:I->(idx)group) i)
            ==> (f:K->I->idx->idx) j i z IN
                group_carrier ((X:K->I->(idx)group) j i)`
  ASSUME_TAC THENL
   [ASM_MESON_TAC[GROUP_HOMOMORPHISM_IN_CARRIER]; ALL_TAC] THEN
  MATCH_MP_TAC BEAL_PCI_WEAK_VALID THEN CONJ_TAC THENL
   [MATCH_MP_TAC BEAL_PCI_WEAK_SUM THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [ASM_SMT_TAC[BEAL_CONE_BODY_COMAP];
      X_GEN_TAC `j:K` THEN DISCH_TAC THEN
      MP_TAC(ISPECL
       [`u:(I)net`; `L:I->beal_pm`; `(X:K->I->(idx)group) j`;
        `Z:I->(idx)group`; `(b:K->I->beal_body) j`;
        `(f:K->I->idx->idx) j`] BEAL_PCI_WEAK_COMAP) THEN
      ASM_SIMP_TAC[BEAL_PCI_WEAK]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `eventually
     (\i:I. !j:K. j IN J
                  ==> beal_cone_body_sep ((L:I->beal_pm) i)
                        (group_carrier ((X:K->I->(idx)group) j i))
                        ((b:K->I->beal_body) j i)) (u:(I)net)`
  MP_TAC THENL
   [ASM_CASES_TAC `J:K->bool = {}` THENL
     [ASM_REWRITE_TAC[NOT_IN_EMPTY; EVENTUALLY_TRUE]; ALL_TAC] THEN
    MP_TAC(ISPECL
     [`u:(I)net`;
      `\(j:K) (i:I). beal_cone_body_sep ((L:I->beal_pm) i)
                       (group_carrier ((X:K->I->(idx)group) j i))
                       ((b:K->I->beal_body) j i)`;
      `J:K->bool`] EVENTUALLY_FORALL) THEN
    ASM_SMT_TAC[BEAL_PCI_VALID_SEP];
    ALL_TAC] THEN
  MATCH_MP_TAC(REWRITE_RULE[IMP_CONJ] EVENTUALLY_MONO) THEN
  X_GEN_TAC `i:I` THEN REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `(!z. z IN group_carrier ((Z:I->(idx)group) i)
         ==> ixfun J (\j:K. (f:K->I->idx->idx) j i z) IN
             ixpi J (\j. group_carrier ((X:K->I->(idx)group) j i))) /\
    FINITE (ixpi (J:K->bool) (\j. group_carrier ((X:K->I->(idx)group) j i))) /\
    (!j x. j IN J /\
           x IN ixpi J (\j. group_carrier ((X:K->I->(idx)group) j i))
           ==> ixapp J x j IN group_carrier (X j i))`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[TR_BASIC_IXFUN_IN_IXPI; TR_BASIC_FINITE_IXPI;
     TR_BASIC_IXAPP_IN_IXPI];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `beal_cone_body_sum ((L:I->beal_pm) i)
      (group_carrier ((Z:I->(idx)group) i)) (J:K->bool)
      (\j. beal_cone_body_comap (L i)
             (group_carrier ((X:K->I->(idx)group) j i))
             (group_carrier (Z i)) ((b:K->I->beal_body) j i)
             ((f:K->I->idx->idx) j i)) =
    beal_cone_body_comap (L i)
      (ixpi J (\j. group_carrier (X j i))) (group_carrier (Z i))
      (beal_cone_body_sum (L i) (ixpi J (\j. group_carrier (X j i))) J
         (\j. beal_cone_body_comap (L i) (group_carrier (X j i))
                (ixpi J (\j. group_carrier (X j i))) (b j i)
                (\x. ixapp J x j)))
      (\z. ixfun J (\j. f j i z))`
  SUBST1_TAC THENL
   [ASM_SMT_TAC[BEAL_CONE_BODY_COMAP_SUM; BEAL_CONE_PRICE_SUM_CONGR;
     BEAL_CONE_BODY_COMAP_COMAP; BEAL_CONE_BODY_COMAP_CONGR; TR_BASIC_IXAPP_IXFUN;
       BEAL_CONE_BODY_COMAP];
    ALL_TAC] THEN
  MATCH_MP_TAC BEAL_CONE_BODY_SEP_COMAP THEN
  ASM_SIMP_TAC[] THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC BEAL_CONE_BODY_SUM THEN ASM_SIMP_TAC[BEAL_CONE_BODY_COMAP];
    ASM_SIMP_TAC[BEAL_CONE_BODY_SEP_PI];
    REPEAT GEN_TAC THEN
    ASM_SIMP_TAC[TR_BASIC_IXFUN_EQ] THEN
    MATCH_ACCEPT_TAC zinj]));;

let BEAL_PCI_VALID_TAP = prove
 (`!(u:(I)net) (L:I->beal_pm) X s.
        beal_pc_series (u,L) /\ beal_pc_groups X
        ==> beal_pc_valid (u,L) X
              (\i. beal_cone_body_tap (L i) (group_carrier (X i)) (s i)
                     (\x:idx. x))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN MATCH_MP_TAC BEAL_PCI_WEAK_VALID THEN
  ASM_SIMP_TAC[BEAL_PCI_WEAK_TAP] THEN BEAL_PCI_FACTS_TAC THEN
  ASM_SMT_TAC[ALWAYS_EVENTUALLY; BEAL_CONE_BODY_SEP_TAP]);;

(* By BEAL_PCI_WEAK_SHIFT *)
let BEAL_PCI_VALID_SHIFT = prove
 (`!(u:(I)net) (L:I->beal_pm) X b s.
        beal_pc_series (u,L) /\ beal_pc_groups X /\
        (!i. beal_cone_body (L i) (group_carrier (X i)) (b i)) /\
        beal_pc_valid (u,L) X b
        ==> beal_pc_valid (u,L) X
              (\i. beal_cone_body_shift (L i) (group_carrier (X i))
                     (b i) (s i))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN MATCH_MP_TAC BEAL_PCI_WEAK_VALID THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC BEAL_PCI_WEAK_SHIFT THEN ASM_SIMP_TAC[BEAL_PCI_WEAK];
    FIRST_ASSUM(MP_TAC o MATCH_MP BEAL_PCI_VALID_SEP) THEN
    BEAL_PCI_FACTS_TAC THEN
    ASM_SMT_TAC[EVENTUALLY_MONO; BEAL_CONE_BODY_SEP_SHIFT]]);;

(* ------------------------------------------------------------------------- *)
(* The constructors give raw probes.                                         *)
(* ------------------------------------------------------------------------- *)

(* The carrier of the seed group of a raw probe (definitional, for every     *)
(* triple; BEAL_PCI_RAW_FACTS has it for the valid ones)                     *)
let BEAL_PCI_RAW_CAR_GRP = prove
 (`!(P:beal_pci_raw) i.
        group_carrier (beal_pci_raw_grp P i) = beal_pci_raw_car P i`,
  REWRITE_TAC[beal_pci_raw_car; beal_pci_raw_grp]);;

(* Products and finite products of families of finite abelian groups         *)
let BEAL_PCI_GROUPS_PROD = prove
 (`!(X:I->(idx)group) Y.
        beal_pc_groups X /\ beal_pc_groups Y
        ==> beal_pc_groups (\i. beal_ix_prod_group (X i) (Y i))`,
  ASM_SIMP_TAC[beal_pc_groups; BEAL_IX_PROD_GROUP; TR_BASIC_FINITE_IXPROD]);;

let BEAL_PCI_GROUPS_PI = prove
 (`!J (X:idx->I->(idx)group).
        FINITE J /\ (!j. j IN J ==> beal_pc_groups (X j))
        ==> beal_pc_groups (\i. beal_ix_pi_group J (\j. X j i))`,
  ASM_SMT_TAC[beal_pc_groups; BEAL_IX_PI_GROUP; TR_BASIC_FINITE_IXPI]);;

(* The projections of the coded products are homomorphisms (the additivity   *)
(* hypotheses of BEAL_PCI_VALID_COMAP, _VALID_PAIR, _VALID_SUM for the maps  *)
(* of beal_pci_raw_of_body, beal_pci_raw_prod, beal_pci_raw_pi)              *)
let BEAL_PCI_HOM_IXFST = prove
 (`!(G:(idx)group) (H:(idx)group).
        group_homomorphism (beal_ix_prod_group G H,G) ixfst`,
  ASM_SIMP_TAC[GROUP_HOMOMORPHISM; BEAL_IX_PROD_GROUP_COMPONENTS; TR_BASIC_IXPAIR;
    SUBSET; FORALL_IN_IMAGE; TR_BASIC_IXPROD_FST_SND]);;

let BEAL_PCI_HOM_PROD_LEFT = prove
 (`!(G:(idx)group) (H:(idx)group) (K:(idx)group) (M:(idx)group).
        group_homomorphism
          (beal_ix_prod_group (beal_ix_prod_group G H)
                              (beal_ix_prod_group K M),
           beal_ix_prod_group G K)
          (\p. ixpair (ixfst (ixfst p)) (ixfst (ixsnd p)))`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[GROUP_HOMOMORPHISM; BEAL_IX_PROD_GROUP_COMPONENTS;
              TR_BASIC_IXPAIR; SUBSET; FORALL_IN_IMAGE;
              TR_BASIC_IXPAIR_IN_IXPROD] THEN
  MESON_TAC[TR_BASIC_IXPROD_FST_SND]);;

let BEAL_PCI_HOM_PROD_RIGHT = prove
 (`!(G:(idx)group) (H:(idx)group) (K:(idx)group) (M:(idx)group).
        group_homomorphism
          (beal_ix_prod_group (beal_ix_prod_group G H)
                              (beal_ix_prod_group K M),
           beal_ix_prod_group H M)
          (\p. ixpair (ixsnd (ixfst p)) (ixsnd (ixsnd p)))`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[GROUP_HOMOMORPHISM; BEAL_IX_PROD_GROUP_COMPONENTS;
              TR_BASIC_IXPAIR; SUBSET; FORALL_IN_IMAGE;
              TR_BASIC_IXPAIR_IN_IXPROD] THEN
  MESON_TAC[TR_BASIC_IXPROD_FST_SND]);;

let BEAL_PCI_HOM_PI = prove
 (`!J (G:idx->(idx)group) (H:idx->(idx)group) j.
        FINITE J /\ j IN J
        ==> group_homomorphism
              (beal_ix_prod_group (beal_ix_pi_group J G) (beal_ix_pi_group J H),
               beal_ix_prod_group (G j) (H j))
              (\p. ixpair (ixapp J (ixfst p) j) (ixapp J (ixsnd p) j))`,
  ASM_SIMP_TAC[GROUP_HOMOMORPHISM; BEAL_IX_PROD_GROUP_COMPONENTS; TR_BASIC_IXPAIR;
    SUBSET; FORALL_IN_IMAGE; TR_BASIC_IXPAIR_IN_IXPROD;
    BEAL_IX_PI_GROUP_COMPONENTS; TR_BASIC_IXAPP_IXFUN; TR_BASIC_IXPROD_FST_SND;
    TR_BASIC_IXAPP_IN_IXPI]);;

let BEAL_PCI_RAW_OF_BODY = prove
 (`!(u:(I)net) (L:I->beal_pm) X b.
        beal_pc_series (u,L) /\ beal_pc_groups X /\
        (!i. beal_cone_body (L i) (group_carrier (X i)) (b i)) /\
        beal_pc_valid (u,L) X b
        ==> beal_pci_raw u L X (beal_pci_raw_of_body L X b)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN BEAL_PCI_FACTS_TAC THEN
  ASM_REWRITE_TAC[beal_pci_raw; BEAL_PCI_RAW_OF_BODY_CLAUSES] THEN
  REPEAT CONJ_TAC THENL
   [REWRITE_TAC[beal_pc_groups; BEAL_IX_UNIT_GROUP; FINITE_SING];
    ASM_SMT_TAC[BEAL_PCI_ADDITIVE_ENV_ATOM; BEAL_IX_UNIT_GROUP];
    GEN_TAC THEN BEAL_PC_TYPING_TAC[];
    MP_TAC(ISPECL
     [`u:(I)net`; `L:I->beal_pm`; `X:I->(idx)group`;
      `\i:I. beal_ix_prod_group ((X:I->(idx)group) i) beal_ix_unit_group`;
      `b:I->beal_body`; `\i:I. ixfst`] BEAL_PCI_VALID_COMAP) THEN
    ASM_REWRITE_TAC[BEAL_PC_CARRIER_CLAUSES; BEAL_PCI_HOM_IXFST] THEN
    DISCH_THEN MATCH_MP_TAC THEN CONJ_TAC THENL
     [ASM_SMT_TAC[beal_pc_groups; BEAL_IX_PROD_GROUP; BEAL_IX_UNIT_GROUP;
       TR_BASIC_FINITE_IXPROD; FINITE_SING];
      REPEAT GEN_TAC THEN REWRITE_TAC[IMP_CONJ] THEN
      DISCH_THEN BEAL_PC_INTRO_MEM_TAC THEN
      DISCH_THEN BEAL_PC_INTRO_MEM_TAC THEN
      SIMP_TAC[TR_BASIC_IXPAIR]]]);;

let BEAL_PCI_RAW_TAP = prove
 (`!(u:(I)net) (L:I->beal_pm) X s.
        beal_pc_series (u,L) /\ beal_pc_groups X
        ==> beal_pci_raw u L X (beal_pci_raw_tap L X s)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[beal_pci_raw_tap] THEN
  MATCH_MP_TAC BEAL_PCI_RAW_OF_BODY THEN
  ASM_SIMP_TAC[BEAL_PCI_VALID_TAP] THEN BEAL_PCI_FACTS_TAC THEN
  GEN_TAC THEN MATCH_MP_TAC BEAL_CONE_BODY_TAP THEN ASM_REWRITE_TAC[]);;

let BEAL_PCI_RAW_SHIFT = prove
 (`!(u:(I)net) (L:I->beal_pm) X P s.
        beal_pc_series (u,L) /\ beal_pci_raw u L X P
        ==> beal_pci_raw u L X (beal_pci_raw_shift L X P s)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN BEAL_PCI_FACTS_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [beal_pci_raw]) THEN
  ASM_REWRITE_TAC[beal_pci_raw; BEAL_PCI_RAW_SHIFT_CLAUSES] THEN CONJ_TAC THENL
   [GEN_TAC THEN BEAL_PC_TYPING_TAC[]; ALL_TAC] THEN
  MP_TAC(ISPECL
   [`u:(I)net`; `L:I->beal_pm`;
    `\i:I. beal_ix_prod_group ((X:I->(idx)group) i)
                              (beal_pci_raw_grp (P:beal_pci_raw) i)`;
    `beal_pci_raw_body (P:beal_pci_raw)`; `s:I->real^2`]
   BEAL_PCI_VALID_SHIFT) THEN
  ASM_REWRITE_TAC[BEAL_PC_CARRIER_CLAUSES] THEN
  ASM_SMT_TAC[BEAL_PCI_GROUPS_PROD]);;

let BEAL_PCI_RAW_PROD = prove
 (`!(u:(I)net) (L:I->beal_pm) X Y P Q.
        beal_pc_series (u,L) /\ beal_pci_raw u L X P /\ beal_pci_raw u L Y Q
        ==> beal_pci_raw u L (\i. beal_ix_prod_group (X i) (Y i))
                         (beal_pci_raw_prod L X Y P Q)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN BEAL_PCI_FACTS_TAC THEN
  REPEAT(FIRST_X_ASSUM(STRIP_ASSUME_TAC o
    GEN_REWRITE_RULE I [beal_pci_raw])) THEN
  REWRITE_TAC[beal_pci_raw; BEAL_PCI_RAW_PROD_CLAUSES] THEN
  SUBGOAL_THEN
   `beal_pc_groups (\i:I. beal_ix_prod_group ((X:I->(idx)group) i) (Y i)) /\
    beal_pc_groups (\i:I. beal_ix_prod_group
                            (beal_pci_raw_grp (P:beal_pci_raw) i)
                            (beal_pci_raw_grp (Q:beal_pci_raw) i)) /\
    beal_pc_groups (\i:I. beal_ix_prod_group ((X:I->(idx)group) i)
                            (beal_pci_raw_grp (P:beal_pci_raw) i)) /\
    beal_pc_groups (\i:I. beal_ix_prod_group ((Y:I->(idx)group) i)
                            (beal_pci_raw_grp (Q:beal_pci_raw) i))`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[BEAL_PCI_GROUPS_PROD];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [GEN_TAC THEN MATCH_MP_TAC BEAL_PCI_ADDITIVE_ENV_PROD THEN ASM_REWRITE_TAC[];
    GEN_TAC THEN BEAL_PC_TYPING_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`u:(I)net`; `L:I->beal_pm`;
    `\i:I. beal_ix_prod_group ((X:I->(idx)group) i)
                              (beal_pci_raw_grp (P:beal_pci_raw) i)`;
    `\i:I. beal_ix_prod_group ((Y:I->(idx)group) i)
                              (beal_pci_raw_grp (Q:beal_pci_raw) i)`;
    `\i:I. beal_ix_prod_group
             (beal_ix_prod_group ((X:I->(idx)group) i) (Y i))
             (beal_ix_prod_group (beal_pci_raw_grp (P:beal_pci_raw) i)
                                 (beal_pci_raw_grp (Q:beal_pci_raw) i))`;
    `beal_pci_raw_body (P:beal_pci_raw)`;
    `beal_pci_raw_body (Q:beal_pci_raw)`;
    `\(i:I) (p:idx). ixpair (ixfst (ixfst p)) (ixfst (ixsnd p))`;
    `\(i:I) (p:idx). ixpair (ixsnd (ixfst p)) (ixsnd (ixsnd p))`]
   BEAL_PCI_VALID_PAIR) THEN
  ASM_REWRITE_TAC[BEAL_PC_CARRIER_CLAUSES; BEAL_PCI_HOM_PROD_LEFT;
    BEAL_PCI_HOM_PROD_RIGHT] THEN
  DISCH_THEN MATCH_MP_TAC THEN CONJ_TAC THENL
   [ASM_SMT_TAC[BEAL_PCI_GROUPS_PROD];
    REPEAT GEN_TAC THEN REWRITE_TAC[IMP_CONJ] THEN
    DISCH_THEN BEAL_PC_INTRO_MEM_TAC THEN
    DISCH_THEN BEAL_PC_INTRO_MEM_TAC THEN
    SIMP_TAC[TR_BASIC_IXPAIR]]);;

let BEAL_PCI_RAW_PI = prove
 (`!(u:(I)net) (L:I->beal_pm) J X P.
        beal_pc_series (u,L) /\ FINITE J /\
        (!j. j IN J ==> beal_pci_raw u L (X j) (P j))
        ==> beal_pci_raw u L (\i. beal_ix_pi_group J (\j. X j i))
                         (beal_pci_raw_pi L J X P)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN BEAL_PCI_FACTS_TAC THEN
  SUBGOAL_THEN
   `(!j. j IN J ==> beal_pc_groups ((X:idx->I->(idx)group) j)) /\
    (!j. j IN J ==> beal_pc_groups (beal_pci_raw_grp ((P:idx->beal_pci_raw) j))) /\
    (!j i. j IN J
           ==> beal_pci_additive_env (beal_pci_raw_grp (P j) i)
                                     (beal_pci_raw_env (P j) i)) /\
    (!j i. j IN J
           ==> beal_cone_body ((L:I->beal_pm) i)
                 (ixprod (group_carrier (X j i)) (beal_pci_raw_car (P j) i))
                 (beal_pci_raw_body (P j) i)) /\
    (!j. j IN J
         ==> beal_pc_valid ((u:(I)net),L)
               (\i. beal_ix_prod_group (X j i) (beal_pci_raw_grp (P j) i))
               (beal_pci_raw_body (P j)))`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[beal_pci_raw];
    ALL_TAC] THEN
  ASM_SIMP_TAC[beal_pci_raw; BEAL_PCI_RAW_PI_CLAUSES;
    BEAL_IX_PI_GROUP_COMPONENTS] THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC BEAL_PCI_GROUPS_PI THEN ASM_REWRITE_TAC[];
    MP_TAC(ISPECL
     [`J:idx->bool`; `\j:idx. beal_pci_raw_grp ((P:idx->beal_pci_raw) j)`]
     BEAL_PCI_GROUPS_PI) THEN
    ASM_REWRITE_TAC[];
    GEN_TAC THEN MATCH_MP_TAC BEAL_PCI_ADDITIVE_ENV_PI THEN ASM_SIMP_TAC[];
    GEN_TAC THEN BEAL_PC_TYPING_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`u:(I)net`; `L:I->beal_pm`; `J:idx->bool`;
    `\(j:idx) (i:I). beal_ix_prod_group ((X:idx->I->(idx)group) j i)
                       (beal_pci_raw_grp ((P:idx->beal_pci_raw) j) i)`;
    `\i:I. beal_ix_prod_group
             (beal_ix_pi_group J (\j. (X:idx->I->(idx)group) j i))
             (beal_ix_pi_group J
                (\j. beal_pci_raw_grp ((P:idx->beal_pci_raw) j) i))`;
    `\j:idx. beal_pci_raw_body ((P:idx->beal_pci_raw) j)`;
    `\(j:idx) (i:I) (p:idx).
        ixpair (ixapp (J:idx->bool) (ixfst p) j) (ixapp J (ixsnd p) j)`]
   BEAL_PCI_VALID_SUM) THEN
  REWRITE_TAC[BEAL_PC_CARRIER_CLAUSES] THEN
  FIRST_ASSUM(fun th ->
    REWRITE_TAC[MATCH_MP BEAL_IX_PI_GROUP_COMPONENTS th]) THEN
  ASM_REWRITE_TAC[BEAL_PCI_RAW_CAR_GRP] THEN
  DISCH_THEN MATCH_MP_TAC THEN REPEAT CONJ_TAC THENL
   [ASM_SMT_TAC[BEAL_PCI_GROUPS_PROD];
    MATCH_MP_TAC BEAL_PCI_GROUPS_PROD THEN CONJ_TAC THENL
     [MATCH_MP_TAC BEAL_PCI_GROUPS_PI THEN ASM_REWRITE_TAC[];
      MP_TAC(ISPECL
       [`J:idx->bool`; `\j:idx. beal_pci_raw_grp ((P:idx->beal_pci_raw) j)`]
       BEAL_PCI_GROUPS_PI) THEN
      ASM_REWRITE_TAC[]];
    ASM_SMT_TAC[BEAL_PCI_HOM_PI];
    REPEAT GEN_TAC THEN
    REWRITE_TAC[IMP_CONJ] THEN
    DISCH_THEN BEAL_PC_INTRO_MEM_TAC THEN
    DISCH_THEN BEAL_PC_INTRO_MEM_TAC THEN
    ASM_SMT_TAC[TR_BASIC_IXPAIR; TR_BASIC_IXPI_EXT]]);;

type_invention_error := false;;
