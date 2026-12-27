(* ========================================================================= *)
(* Bodies: finite families of placed tensors modulo mutual simulation over   *)
(* the integers of the price model, restricted to droppable families; their  *)
(* order and commutative monoid structure, pullback along assignment maps,   *)
(* change of sites, translation, finite sums.                                *)
(*                                                                           *)
(*   beal_cone_body L X b              b is a body (validity)                *)
(*   beal_cone_body_gen L X b t        the family t generates b              *)
(*   beal_cone_body_out L X b          a generator of b (a choice)           *)
(*   beal_cone_body_of_fam L X t       the families simulated by t           *)
(*   beal_cone_body_zero L X           the zero body                         *)
(*   beal_cone_body_add L X b c        the sum of b and c                    *)
(*   beal_cone_body_monoid L X         the monoid of the bodies              *)
(*   beal_cone_body_sum L X J b        the sum of the b i, i in J            *)
(*   beal_cone_body_comap L X Y b f    the pullback of b along f (f maps Y   *)
(*                                     to X)                                 *)
(*   beal_cone_body_map L X b f        the change of sites of b by f         *)
(*   beal_cone_body_shift L X b a      the translation of b by a             *)
(*                                                                           *)
(* Encoding.                                                                 *)
(* - A body is the set of all families (pairs of a layout and coefficients,  *)
(*   Beal/beal_cone_family.ml) that a generating family simulates.           *)
(*   Membership depends only on the values of the coefficients at            *)
(*   assignments in X and indices in the format, so equality of bodies is    *)
(*   equality of sets (no quotient, no congruence lemmas), and the order of  *)
(*   bodies is SUBSET. beal_cone_body has two conjuncts: the body has a      *)
(*   generator, and the unit family belongs to it.                           *)
(* - Zero and addition are the constants beal_cone_body_zero,                *)
(*   beal_cone_body_add, with the laws of an ordered commutative monoid as   *)
(*   theorems for valid bodies. beal_cone_body_monoid L X is the triple (the *)
(*   set of bodies, add, zero), a commutative monoid on a carrier            *)
(*   (BEAL_CONE_BODY_MONOID), and the finite sums of bodies are              *)
(*   beal_cone_csum of it (Beal/beal_cone_support.ml), with the clauses      *)
(*   BEAL_CONE_BODY_SUM_CLAUSES.                                             *)
(* - L and X are explicit arguments of every operation.                      *)
(* - The statements hold at the junk values too (X or Y empty, an index set  *)
(*   of a family empty); maps leaving the carriers are excluded by the       *)
(*   hypotheses of the comap statements.                                     *)
(* Inputs: Beal/beal_cone_support.ml (sums in a monoid on a carrier);        *)
(* Beal/beal_cone_price_model.ml, Beal/beal_cone_family.ml.                  *)
(* On the proofs.                                                            *)
(* - The laws of the monoid: the left unit by BEAL_CONE_FAM_SIM_EQUIV with   *)
(*   the projection ixsnd; commutativity and associativity by two uses of    *)
(*   BEAL_CONE_FAM_SIM_PULL (a local map each way), so that no bijection has *)
(*   to be proved; the right unit from the left unit and commutativity.      *)
(* - BEAL_CONE_BODY_ZERO_MAP: the image of the unit family under a change of *)
(*   sites is the unit family (the layouts are equal), so                    *)
(*   BEAL_CONE_BODY_GEN_UNIQUE suffices.                                     *)
(* - BEAL_CONE_BODY_COMAP_SUM, BEAL_CONE_BODY_SUM_MAP: one induction,        *)
(*   BEAL_CONE_BODY_SUMS_HOM.                                                *)
(* - BEAL_CONE_BODY_LE_ADD: from BEAL_CONE_BODY_NONNEG, the monotonicity and *)
(*   the laws of the monoid.                                                 *)
(* Lemmas on generators, families and sums:                                  *)
(*   BEAL_CONE_BODY_GENS_FAM, _OUT, _SIM, _EQ, _LE, _SIM_LE                  *)
(*     (generators: typing, the chosen generator, mutual simulation,         *)
(*     BEAL_CONE_BODY_GEN_EQ_IFF and _GEN_LE_IFF as implications for         *)
(*     MATCH_MP_TAC);                                                        *)
(*   BEAL_CONE_BODY_FAMS_SIM_CONGR, BEAL_CONE_BODY_GENS_CONGR                *)
(*     (saturation: only the values on the carriers matter);                 *)
(*   BEAL_CONE_BODY_FAMS_UNIT_LAY, _TMUL_LUNIT, _TMUL_SYM,                   *)
(*     _TMUL_ASSOC (the reindexings of products of families as simulations), *)
(*     with the tactic BEAL_CONE_BODY_FAMS_PULL_TAC;                         *)
(*   BEAL_CONE_BODY_FAMS_COMAP_UNIT, _COMAP_TMUL, _COMAP_ID, _COMAP_COMAP,   *)
(*     _MAP_UNIT, _MAP_TMUL, _MAP_ID, _MAP_MAP, _COMAP_MAP (identities of    *)
(*     families);                                                            *)
(*   BEAL_CONE_BODY_SUMS_HOM (a map of bodies that preserves zero and sums   *)
(*     of two preserves finite sums).                                        *)
(* Arithmetic priority: real.                                                *)
(* ========================================================================= *)
(* Pruned for this repository: 78 of the 84 theorems of this file are kept.  *)

type_invention_error := false;;
needs "Beal/pbeal_prelude.ml";;
needs "Beal/beal_prelude.ml";;
needs "Beal/beal_cone_support.ml";;
needs "Beal/beal_cone_price_model.ml";;
needs "Beal/beal_cone_family.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* The type of a body: a set of families.                                    *)
new_type_abbrev("beal_body",`:beal_fam->bool`);;

(* The families simulated by t *)
let beal_cone_body_of_fam = new_definition
 `beal_cone_body_of_fam
    (L:beal_pm)
    (X:idx->bool) (t:beal_fam) =
    {s | beal_cone_fam (beal_cone_pm_ring L) X s /\
         beal_cone_fam_sim (beal_cone_pm_ring L) (beal_cone_pm_int L) X t s}`;;

let beal_cone_body_gen = new_definition
 `beal_cone_body_gen
    (L:beal_pm)
    (X:idx->bool) (b:beal_body)
    (t:beal_fam) <=>
    beal_cone_fam (beal_cone_pm_ring L) X t /\
    b = beal_cone_body_of_fam L X t`;;

(* A body: it has a generator and the unit family belongs to it *)
let beal_cone_body = new_definition
 `beal_cone_body
    (L:beal_pm)
    (X:idx->bool) (b:beal_body) <=>
    (?t. beal_cone_body_gen L X b t) /\
    beal_cone_fam_unit (beal_cone_pm_ring L) IN b`;;

let beal_cone_body_out = new_definition
 `beal_cone_body_out
    (L:beal_pm)
    (X:idx->bool) (b:beal_body) =
    @t. beal_cone_body_gen L X b t`;;

(* Zero and addition *)
let beal_cone_body_zero = new_definition
 `beal_cone_body_zero
    (L:beal_pm)
    (X:idx->bool) =
    beal_cone_body_of_fam L X (beal_cone_fam_unit (beal_cone_pm_ring L))`;;

let beal_cone_body_add = new_definition
 `beal_cone_body_add
    (L:beal_pm)
    (X:idx->bool) (b:beal_body)
    (c:beal_body) =
    beal_cone_body_of_fam L X
      (beal_cone_fam_tmul (beal_cone_pm_ring L)
         (beal_cone_body_out L X b) (beal_cone_body_out L X c))`;;

(* The bodies as a monoid on a carrier (Beal/beal_cone_support.ml) *)
let beal_cone_body_monoid = new_definition
 `beal_cone_body_monoid (L:beal_pm) (X:idx->bool) =
    ({b | beal_cone_body L X b},
     beal_cone_body_add L X,
     beal_cone_body_zero L X)`;;

(* Finite sums of bodies *)
let beal_cone_body_sum = new_definition
 `beal_cone_body_sum (L:beal_pm) (X:idx->bool) (J:B->bool) (b:B->beal_body) =
    beal_cone_csum (beal_cone_body_monoid L X) J b`;;

let beal_cone_body_comap = new_definition
 `beal_cone_body_comap
    (L:beal_pm)
    (X:idx->bool) (Y:idx->bool) (b:beal_body)
    (f:idx->idx) =
    beal_cone_body_of_fam L Y
      (beal_cone_fam_comap (beal_cone_body_out L X b) f)`;;

let beal_cone_body_map = new_definition
 `beal_cone_body_map
    (L:beal_pm)
    (X:idx->bool) (b:beal_body)
    (f:real^2->real^2) =
    beal_cone_body_of_fam L X
      (beal_cone_fam_map (beal_cone_body_out L X b) f)`;;

let beal_cone_body_shift = new_definition
 `beal_cone_body_shift
    (L:beal_pm)
    (X:idx->bool) (b:beal_body) (a:real^2) =
    beal_cone_body_map L X b (\p. p + a)`;;

(* ------------------------------------------------------------------------- *)
(* Generators.                                                               *)
(* ------------------------------------------------------------------------- *)

let BEAL_CONE_BODY_OUT_GEN = prove
 (`!(L:beal_pm) X b.
        beal_cone_body L X b
        ==> beal_cone_body_gen L X b (beal_cone_body_out L X b)`,
  REWRITE_TAC[beal_cone_body; beal_cone_body_out] THEN MESON_TAC[]);;

(* A typed droppable family generates a body *)
let BEAL_CONE_BODY_OF_FAM = prove
 (`!(L:beal_pm) X t.
        beal_cone_price_model L /\
        beal_cone_fam (beal_cone_pm_ring L) X t /\
        beal_cone_fam_init (beal_cone_pm_ring L) (beal_cone_pm_int L) X t
        ==> beal_cone_body L X (beal_cone_body_of_fam L X t) /\
            beal_cone_body_gen L X (beal_cone_body_of_fam L X t) t`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[beal_cone_body; beal_cone_body_gen] THEN CONJ_TAC THENL
   [EXISTS_TAC `t:beal_fam` THEN ASM_REWRITE_TAC[];
    ASM_REWRITE_TAC[beal_cone_body_of_fam; IN_ELIM_THM; BEAL_CONE_FAMILY_UNIT;
      GSYM beal_cone_fam_init]]);;

let BEAL_CONE_BODY_GEN_MEM = prove
 (`!(L:beal_pm) X b t.
        beal_cone_price_model L /\ beal_cone_body_gen L X b t ==> t IN b`,
  ASM_SIMP_TAC[beal_cone_body_gen; beal_cone_body_of_fam; IN_ELIM_THM;
    BEAL_CONE_FAM_SIM_REFL; BEAL_CONE_PM_INT_SUBRING]);;

let BEAL_CONE_BODY_GEN_SIM = prove
 (`!(L:beal_pm) X b t u.
        beal_cone_body_gen L X b t /\ u IN b
        ==> beal_cone_fam_sim (beal_cone_pm_ring L) (beal_cone_pm_int L) X t u`,
  REPEAT GEN_TAC THEN REWRITE_TAC[beal_cone_body_gen] THEN
  DISCH_THEN(CONJUNCTS_THEN2 MP_TAC (SUBST1_TAC o CONJUNCT2) o
             ONCE_REWRITE_RULE[CONJ_SYM]) THEN
  SIMP_TAC[beal_cone_body_of_fam; IN_ELIM_THM]);;

let BEAL_CONE_BODY_GEN_INIT = prove
 (`!(L:beal_pm) X b t.
        beal_cone_body L X b /\ beal_cone_body_gen L X b t
        ==> beal_cone_fam_init (beal_cone_pm_ring L) (beal_cone_pm_int L) X t`,
  ASM_SMT_TAC[beal_cone_body; beal_cone_fam_init; BEAL_CONE_BODY_GEN_SIM]);;

let BEAL_CONE_BODY_GEN_LE_IFF = prove
 (`!(L:beal_pm)
    X b c t u.
        beal_cone_price_model L /\
        beal_cone_body_gen L X b t /\ beal_cone_body_gen L X c u
        ==> (b SUBSET c <=>
             beal_cone_fam_sim (beal_cone_pm_ring L) (beal_cone_pm_int L)
                               X u t)`,
  REPEAT STRIP_TAC THEN EQ_TAC THEN DISCH_TAC THENL
   [ASM_SMT_TAC[BEAL_CONE_BODY_GEN_SIM; BEAL_CONE_BODY_GEN_MEM];
    RULE_ASSUM_TAC(REWRITE_RULE[beal_cone_body_gen]) THEN
    REPEAT(FIRST_X_ASSUM(CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC)) THEN
    REWRITE_TAC[SUBSET; beal_cone_body_of_fam; IN_ELIM_THM] THEN
    ASM_SMT_TAC[BEAL_CONE_FAM_SIM_TRANS]]);;

let BEAL_CONE_BODY_GEN_EQ_IFF = prove
 (`!(L:beal_pm)
    X b c t u.
        beal_cone_price_model L /\
        beal_cone_body_gen L X b t /\ beal_cone_body_gen L X c u
        ==> (b = c <=>
             beal_cone_fam_sim (beal_cone_pm_ring L) (beal_cone_pm_int L)
                               X t u /\
             beal_cone_fam_sim (beal_cone_pm_ring L) (beal_cone_pm_int L)
                               X u t)`,
  ASM_SMT_TAC[SUBSET_ANTISYM_EQ; BEAL_CONE_BODY_GEN_LE_IFF; CONJ_ACI]);;

let BEAL_CONE_BODY_GEN_UNIQUE = prove
 (`!(L:beal_pm)
    X b c t.
        beal_cone_body_gen L X b t /\ beal_cone_body_gen L X c t ==> b = c`,
  REWRITE_TAC[beal_cone_body_gen] THEN MESON_TAC[]);;

let BEAL_CONE_BODY_GEN_CHANGE = prove
 (`!(L:beal_pm)
    X b t u.
        beal_cone_price_model L /\ beal_cone_body_gen L X b t /\
        beal_cone_fam (beal_cone_pm_ring L) X u /\
        beal_cone_fam_sim (beal_cone_pm_ring L) (beal_cone_pm_int L) X t u /\
        beal_cone_fam_sim (beal_cone_pm_ring L) (beal_cone_pm_int L) X u t
        ==> beal_cone_body_gen L X b u`,
  ASM_SMT_TAC[BEAL_CONE_BODY_GEN_EQ_IFF; beal_cone_body_gen]);;

let BEAL_CONE_BODY_GEN_REINDEX = prove
 (`!(L:beal_pm)
    X b t u e.
        beal_cone_price_model L /\ beal_cone_body_gen L X b t /\
        beal_cone_fam (beal_cone_pm_ring L) X u /\
        BIJ e (beal_cone_fam_idx t) (beal_cone_fam_idx u) /\
        (!a i j. i IN beal_cone_fam_idx t /\ j IN beal_cone_fam_idx t
                 ==> (tr_tensor_layout_rel (beal_cone_fam_lay t) a i j <=>
                      tr_tensor_layout_rel (beal_cone_fam_lay u) a (e i) (e j))) /\
        (!x i. x IN X /\ i IN beal_cone_fam_idx t
               ==> beal_cone_fam_coeff t x i = beal_cone_fam_coeff u x (e i))
        ==> beal_cone_body_gen L X b u`,
  ASM_SMT_TAC[BEAL_CONE_BODY_GEN_CHANGE; BEAL_CONE_FAM_SIM_EQUIV;
    BEAL_CONE_PM_INT_SUBRING; beal_cone_body_gen]);;

(* ------------------------------------------------------------------------- *)
(* Lemmas on generators: a generator is a typed family; the chosen generator *)
(* of a body is typed, droppable and generates it; two generators of one     *)
(* body simulate each other; BEAL_CONE_BODY_GEN_EQ_IFF and _GEN_LE_IFF as    *)
(* implications for MATCH_MP_TAC; a set generated by a droppable family is a *)
(* body; membership in a generated set.                                      *)
(* ------------------------------------------------------------------------- *)

let BEAL_CONE_BODY_GENS_FAM = prove
 (`!(L:beal_pm) X b t.
        beal_cone_body_gen L X b t
        ==> beal_cone_fam (beal_cone_pm_ring L) X t`,
  SIMP_TAC[beal_cone_body_gen]);;

let BEAL_CONE_BODY_GENS_OUT = prove
 (`!(L:beal_pm) X b.
        beal_cone_body L X b
        ==> beal_cone_fam (beal_cone_pm_ring L) X (beal_cone_body_out L X b) /\
            beal_cone_fam_init (beal_cone_pm_ring L) (beal_cone_pm_int L) X
              (beal_cone_body_out L X b) /\
            beal_cone_body_of_fam L X (beal_cone_body_out L X b) = b`,
  ASM_SMT_TAC[BEAL_CONE_BODY_OUT_GEN; beal_cone_body_gen;
    BEAL_CONE_BODY_GEN_INIT]);;

let BEAL_CONE_BODY_GENS_SIM = prove
 (`!(L:beal_pm) X b t u.
        beal_cone_price_model L /\
        beal_cone_body_gen L X b t /\ beal_cone_body_gen L X b u
        ==> beal_cone_fam_sim (beal_cone_pm_ring L) (beal_cone_pm_int L)
                              X t u`,
  ASM_SMT_TAC[BEAL_CONE_BODY_GEN_SIM; BEAL_CONE_BODY_GEN_MEM]);;

let BEAL_CONE_BODY_GENS_EQ = prove
 (`!(L:beal_pm) X b c t u.
        beal_cone_price_model L /\
        beal_cone_body_gen L X b t /\ beal_cone_body_gen L X c u /\
        beal_cone_fam_sim (beal_cone_pm_ring L) (beal_cone_pm_int L) X t u /\
        beal_cone_fam_sim (beal_cone_pm_ring L) (beal_cone_pm_int L) X u t
        ==> b = c`,
  MESON_TAC[BEAL_CONE_BODY_GEN_EQ_IFF]);;

let BEAL_CONE_BODY_GENS_LE = prove
 (`!(L:beal_pm) X b c t u.
        beal_cone_price_model L /\
        beal_cone_body_gen L X b t /\ beal_cone_body_gen L X c u /\
        beal_cone_fam_sim (beal_cone_pm_ring L) (beal_cone_pm_int L) X u t
        ==> b SUBSET c`,
  MESON_TAC[BEAL_CONE_BODY_GEN_LE_IFF]);;

let BEAL_CONE_BODY_GENS_SIM_LE = prove
 (`!(L:beal_pm) X b c t u.
        beal_cone_price_model L /\
        beal_cone_body_gen L X b t /\ beal_cone_body_gen L X c u /\
        b SUBSET c
        ==> beal_cone_fam_sim (beal_cone_pm_ring L) (beal_cone_pm_int L)
                              X u t`,
  MESON_TAC[BEAL_CONE_BODY_GEN_LE_IFF]);;

(* Saturation: simulation, generation and membership in a body depend only   *)
(* on the layouts and on the coefficients at assignments in X and indices in *)
(* the format. These are the congruences for families that agree on the      *)
(* carriers but are different HOL terms.                                     *)
let BEAL_CONE_BODY_FAMS_SIM_CONGR = prove
 (`!(k:A ring) R X t u t' u'.
        beal_cone_fam_lay t' = beal_cone_fam_lay t /\
        (!x i. x IN X /\ i IN beal_cone_fam_idx t
               ==> beal_cone_fam_coeff t' x i = beal_cone_fam_coeff t x i) /\
        beal_cone_fam_lay u' = beal_cone_fam_lay u /\
        (!x j. x IN X /\ j IN beal_cone_fam_idx u
               ==> beal_cone_fam_coeff u' x j = beal_cone_fam_coeff u x j)
        ==> (beal_cone_fam_sim k R X t' u' <=> beal_cone_fam_sim k R X t u)`,
  ASM_SMT_TAC[beal_cone_fam_sim; beal_cone_fam_idx; beal_cone_fam_lay;
    RING_SUM_EQ]);;

let BEAL_CONE_BODY_GENS_CONGR = prove
 (`!(L:beal_pm) X b t u.
        beal_cone_body_gen L X b t /\
        beal_cone_fam_lay u = beal_cone_fam_lay t /\
        (!x i. x IN X /\ i IN beal_cone_fam_idx t
               ==> beal_cone_fam_coeff u x i = beal_cone_fam_coeff t x i)
        ==> beal_cone_body_gen L X b u`,
  REPEAT GEN_TAC THEN REWRITE_TAC[beal_cone_body_gen] THEN STRIP_TAC THEN
  CONJ_TAC THENL
   [ASM_SMT_TAC[beal_cone_fam; beal_cone_fam_idx; beal_cone_fam_lay];
    ASM_REWRITE_TAC[beal_cone_body_of_fam; EXTENSION; IN_ELIM_THM] THEN
    ASM_SMT_TAC[BEAL_CONE_BODY_FAMS_SIM_CONGR]]);;

(* ------------------------------------------------------------------------- *)
(* Lemmas on families: the layout of the unit family, and the local          *)
(* reindexings behind the monoid laws.                                       *)
(* ------------------------------------------------------------------------- *)

let BEAL_CONE_BODY_FAMS_UNIT_LAY = prove
 (`tr_tensor_layout_fmt (tr_tensor_layout_subsingle {ixunit}:(S)layout) =
   {ixunit} /\
   (!s x y. tr_tensor_layout_rel
              (tr_tensor_layout_subsingle {ixunit}:(S)layout) s x y <=>
            x = ixunit /\ y = ixunit)`,
  ASM_SMT_TAC[TR_TENSOR_LAYOUT_REL_SUBSINGLE; FINITE_SING]);;

let BEAL_CONE_BODY_FAMS_TMUL_LUNIT = prove
 (`!(k:A ring) R X t.
        R subring_of k /\ beal_cone_fam k X t
        ==> beal_cone_fam_sim k R X
              (beal_cone_fam_tmul k (beal_cone_fam_unit k) t) t /\
            beal_cone_fam_sim k R X
              t (beal_cone_fam_tmul k (beal_cone_fam_unit k) t)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MATCH_MP_TAC BEAL_CONE_FAM_SIM_EQUIV THEN EXISTS_TAC `ixsnd` THEN
  ASM_SIMP_TAC[BEAL_CONE_FAMILY_TMUL; BEAL_CONE_FAMILY_UNIT] THEN
  POP_ASSUM MP_TAC THEN
  REWRITE_TAC[beal_cone_fam; beal_cone_fam_tmul; beal_cone_fam_unit;
              beal_cone_fam_idx; beal_cone_fam_lay; beal_cone_fam_coeff;
              TR_TENSOR_LAYOUT_REL_PROD; BEAL_CONE_BODY_FAMS_UNIT_LAY] THEN
  DISCH_TAC THEN REPEAT CONJ_TAC THENL
   [REWRITE_TAC[BIJ; INJ; SURJ; TR_BASIC_IN_IXPROD; IN_SING] THEN
    SMT_TAC[TR_BASIC_IXPAIR];
    ASM_SMT_TAC[TR_BASIC_IN_IXPROD; TR_BASIC_IXPAIR];
    ASM_SIMP_TAC[IMP_CONJ; RIGHT_FORALL_IMP_THM; TR_BASIC_FORALL_IN_IXPROD;
      TR_BASIC_IXPAIR; RING_MUL_LID]]);;

(* Simulation by a local map of the index sets (BEAL_CONE_FAM_SIM_PULL) for  *)
(* rearrangements of products of typed families.                             *)
let BEAL_CONE_BODY_FAMS_PULL_TAC e ths =
  MATCH_MP_TAC BEAL_CONE_FAM_SIM_PULL THEN EXISTS_TAC e THEN
  ASM_SIMP_TAC[BEAL_CONE_FAMILY_TMUL] THEN
  REPEAT(FIRST_X_ASSUM(MP_TAC o check (fun th ->
    fst(strip_comb(concl th)) =
    `beal_cone_fam:A ring->(idx->bool)->beal_fam->bool`))) THEN
  REWRITE_TAC[beal_cone_fam; beal_cone_fam_tmul;
              beal_cone_fam_idx; beal_cone_fam_lay; beal_cone_fam_coeff] THEN
  REPEAT DISCH_TAC THEN CONJ_TAC THENL
   [TR_TENSOR_LAYOUT_LOCAL_TAC;
    REWRITE_TAC[TR_TENSOR_LAYOUT_REL_PROD; IMP_CONJ; RIGHT_FORALL_IMP_THM;
                TR_BASIC_FORALL_IN_IXPROD; TR_BASIC_IXPAIR] THEN
    ASM_SIMP_TAC ths];;

let BEAL_CONE_BODY_FAMS_TMUL_SYM = prove
 (`!(k:A ring) R X t u.
        R subring_of k /\ beal_cone_fam k X t /\ beal_cone_fam k X u
        ==> beal_cone_fam_sim k R X
              (beal_cone_fam_tmul k t u) (beal_cone_fam_tmul k u t)`,
  REPEAT STRIP_TAC THEN
  BEAL_CONE_BODY_FAMS_PULL_TAC `\p. ixpair (ixsnd p) (ixfst p)`
   [RING_MUL_SYM]);;

let BEAL_CONE_BODY_FAMS_TMUL_ASSOC = prove
 (`!(k:A ring) R X t u v.
        R subring_of k /\ beal_cone_fam k X t /\ beal_cone_fam k X u /\
        beal_cone_fam k X v
        ==> beal_cone_fam_sim k R X
              (beal_cone_fam_tmul k (beal_cone_fam_tmul k t u) v)
              (beal_cone_fam_tmul k t (beal_cone_fam_tmul k u v)) /\
            beal_cone_fam_sim k R X
              (beal_cone_fam_tmul k t (beal_cone_fam_tmul k u v))
              (beal_cone_fam_tmul k (beal_cone_fam_tmul k t u) v)`,
  REPEAT STRIP_TAC THENL
   [BEAL_CONE_BODY_FAMS_PULL_TAC
     `\p. ixpair (ixpair (ixfst p) (ixfst (ixsnd p))) (ixsnd (ixsnd p))`
     [RING_MUL_ASSOC];
    BEAL_CONE_BODY_FAMS_PULL_TAC
     `\p. ixpair (ixfst (ixfst p)) (ixpair (ixsnd (ixfst p)) (ixsnd p))`
     [RING_MUL_ASSOC]]);;

(* ------------------------------------------------------------------------- *)
(* Zero, addition, the ordered commutative monoid.                           *)
(* ------------------------------------------------------------------------- *)

let BEAL_CONE_BODY_ZERO = prove
 (`!(L:beal_pm) X.
        beal_cone_price_model L
        ==> beal_cone_body L X (beal_cone_body_zero L X) /\
            beal_cone_body_gen L X (beal_cone_body_zero L X)
              (beal_cone_fam_unit (beal_cone_pm_ring L))`,
  ASM_SMT_TAC[beal_cone_body_zero; BEAL_CONE_BODY_OF_FAM; BEAL_CONE_FAMILY_UNIT;
    BEAL_CONE_FAM_INIT_UNIT; BEAL_CONE_PM_INT_SUBRING]);;

let BEAL_CONE_BODY_NONNEG = prove
 (`!(L:beal_pm) X b.
        beal_cone_price_model L /\ beal_cone_body L X b
        ==> beal_cone_body_zero L X SUBSET b`,
  ASM_SMT_TAC[BEAL_CONE_BODY_GENS_LE; BEAL_CONE_BODY_ZERO; BEAL_CONE_BODY_OUT_GEN;
    beal_cone_fam_init; BEAL_CONE_BODY_GENS_OUT]);;

(* The sum of two bodies is a body *)
let BEAL_CONE_BODY_ADD = prove
 (`!(L:beal_pm) X b c.
        beal_cone_price_model L /\ beal_cone_body L X b /\ beal_cone_body L X c
        ==> beal_cone_body L X (beal_cone_body_add L X b c)`,
  ASM_SMT_TAC[beal_cone_body_add; BEAL_CONE_BODY_OF_FAM; BEAL_CONE_FAMILY_TMUL;
    BEAL_CONE_FAM_INIT_TMUL; BEAL_CONE_BODY_GENS_OUT; BEAL_CONE_PM_INT_SUBRING]);;

let BEAL_CONE_BODY_GEN_ADD = prove
 (`!(L:beal_pm)
    X b c t u.
        beal_cone_price_model L /\ beal_cone_body L X b /\ beal_cone_body L X c /\
        beal_cone_body_gen L X b t /\ beal_cone_body_gen L X c u
        ==> beal_cone_body_gen L X (beal_cone_body_add L X b c)
              (beal_cone_fam_tmul (beal_cone_pm_ring L) t u)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_CONE_PM_INT_SUBRING) THEN
  MATCH_MP_TAC BEAL_CONE_BODY_GEN_CHANGE THEN
  ASM_SMT_TAC[BEAL_CONE_FAMILY_TMUL; beal_cone_body_gen; beal_cone_body_add;
    BEAL_CONE_FAM_SIM_TMUL; BEAL_CONE_BODY_GENS_SIM;
    BEAL_CONE_BODY_OUT_GEN]);;

(* The laws of a commutative monoid *)
let BEAL_CONE_BODY_ADD_LZERO = prove
 (`!(L:beal_pm) X b.
        beal_cone_price_model L /\ beal_cone_body L X b
        ==> beal_cone_body_add L X (beal_cone_body_zero L X) b = b`,
  ASM_SMT_TAC[BEAL_CONE_BODY_GENS_EQ; BEAL_CONE_BODY_OUT_GEN;
    BEAL_CONE_BODY_GEN_ADD; BEAL_CONE_BODY_ZERO; BEAL_CONE_BODY_FAMS_TMUL_LUNIT;
    BEAL_CONE_PM_INT_SUBRING; BEAL_CONE_BODY_GENS_OUT]);;

let BEAL_CONE_BODY_ADD_ASSOC = prove
 (`!(L:beal_pm)
    X b c d.
        beal_cone_price_model L /\ beal_cone_body L X b /\
        beal_cone_body L X c /\ beal_cone_body L X d
        ==> beal_cone_body_add L X (beal_cone_body_add L X b c) d =
            beal_cone_body_add L X b (beal_cone_body_add L X c d)`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC BEAL_CONE_BODY_GENS_EQ THEN
  MAP_EVERY EXISTS_TAC
   [`L:beal_pm`; `X:idx->bool`;
    `beal_cone_fam_tmul (beal_cone_pm_ring (L:beal_pm))
       (beal_cone_fam_tmul (beal_cone_pm_ring L)
          (beal_cone_body_out L X b) (beal_cone_body_out L X c))
       (beal_cone_body_out L X d)`;
    `beal_cone_fam_tmul (beal_cone_pm_ring (L:beal_pm))
       (beal_cone_body_out L X b)
       (beal_cone_fam_tmul (beal_cone_pm_ring L)
          (beal_cone_body_out L X c) (beal_cone_body_out L X d))`] THEN
  ASM_SMT_TAC[BEAL_CONE_BODY_OUT_GEN; BEAL_CONE_BODY_GEN_ADD; BEAL_CONE_BODY_ADD;
    BEAL_CONE_BODY_FAMS_TMUL_ASSOC; BEAL_CONE_PM_INT_SUBRING;
    BEAL_CONE_BODY_GENS_OUT]);;

let BEAL_CONE_BODY_ADD_SYM = prove
 (`!(L:beal_pm) X b c.
        beal_cone_price_model L /\ beal_cone_body L X b /\ beal_cone_body L X c
        ==> beal_cone_body_add L X b c = beal_cone_body_add L X c b`,
  ASM_SMT_TAC[BEAL_CONE_BODY_GENS_EQ; BEAL_CONE_BODY_OUT_GEN;
    BEAL_CONE_BODY_GEN_ADD; BEAL_CONE_BODY_FAMS_TMUL_SYM; BEAL_CONE_PM_INT_SUBRING;
    BEAL_CONE_BODY_GENS_OUT]);;

let BEAL_CONE_BODY_ADD_RZERO = prove
 (`!(L:beal_pm) X b.
        beal_cone_price_model L /\ beal_cone_body L X b
        ==> beal_cone_body_add L X b (beal_cone_body_zero L X) = b`,
  MESON_TAC[BEAL_CONE_BODY_ADD_SYM; BEAL_CONE_BODY_ADD_LZERO;
    BEAL_CONE_BODY_ZERO]);;

(* Addition is monotone for the order of bodies *)
let BEAL_CONE_BODY_ADD_MONO = prove
 (`!(L:beal_pm)
    X b c d.
        beal_cone_price_model L /\ beal_cone_body L X b /\
        beal_cone_body L X c /\ beal_cone_body L X d /\ b SUBSET c
        ==> beal_cone_body_add L X b d SUBSET beal_cone_body_add L X c d`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC BEAL_CONE_BODY_GENS_LE THEN
  MAP_EVERY EXISTS_TAC
   [`L:beal_pm`; `X:idx->bool`;
    `beal_cone_fam_tmul (beal_cone_pm_ring (L:beal_pm))
       (beal_cone_body_out L X b) (beal_cone_body_out L X d)`;
    `beal_cone_fam_tmul (beal_cone_pm_ring (L:beal_pm))
       (beal_cone_body_out L X c) (beal_cone_body_out L X d)`] THEN
  ASM_SMT_TAC[BEAL_CONE_BODY_OUT_GEN; BEAL_CONE_BODY_GEN_ADD;
    BEAL_CONE_FAM_SIM_TMUL; BEAL_CONE_PM_INT_SUBRING; BEAL_CONE_BODY_GENS_OUT;
    BEAL_CONE_FAM_SIM_REFL; BEAL_CONE_BODY_GENS_SIM_LE]);;

let BEAL_CONE_BODY_LE_ADD = prove
 (`!(L:beal_pm) X b c.
        beal_cone_price_model L /\ beal_cone_body L X b /\ beal_cone_body L X c
        ==> b SUBSET beal_cone_body_add L X b c`,
  ASM_SMT_TAC[BEAL_CONE_BODY_ADD_MONO; BEAL_CONE_BODY_ZERO; BEAL_CONE_BODY_NONNEG;
    BEAL_CONE_BODY_ADD_LZERO; BEAL_CONE_BODY_ADD_SYM]);;

(* The bodies form a commutative monoid on a carrier (by the laws above) *)
let BEAL_CONE_BODY_MONOID = prove
 (`!(L:beal_pm) X.
        beal_cone_price_model L
        ==> beal_cone_cmonoid (beal_cone_body_monoid L X)`,
  ASM_SMT_TAC[beal_cone_body_monoid; beal_cone_cmonoid; BEAL_CONE_BODY_ZERO;
    BEAL_CONE_BODY_ADD; BEAL_CONE_BODY_ADD_LZERO;
    BEAL_CONE_BODY_ADD_SYM; BEAL_CONE_BODY_ADD_ASSOC]);;

(* Finite sums: the clauses for the empty set and for insertion              *)
let BEAL_CONE_BODY_SUM_CLAUSES = prove
 (`(!(L:beal_pm) X (b:B->beal_body).
        beal_cone_price_model L
        ==> beal_cone_body_sum L X {} b = beal_cone_body_zero L X) /\
   (!(L:beal_pm) X (J:B->bool) b i.
        beal_cone_price_model L /\ FINITE J /\ ~(i IN J) /\
        (!j. j IN i INSERT J ==> beal_cone_body L X (b j))
        ==> beal_cone_body_sum L X (i INSERT J) b =
            beal_cone_body_add L X (b i) (beal_cone_body_sum L X J b))`,
  CONJ_TAC THEN REPEAT STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o SPEC `X:idx->bool` o MATCH_MP BEAL_CONE_BODY_MONOID) THEN
  ASM_SIMP_TAC[beal_cone_body_sum; beal_cone_body_monoid; BEAL_CONE_CSUM_CLAUSES;
    IN_ELIM_THM; IN_INSERT]);;

let BEAL_CONE_BODY_SUM = prove
 (`!(L:beal_pm) X (J:B->bool) b.
        beal_cone_price_model L /\ FINITE J /\
        (!j. j IN J ==> beal_cone_body L X (b j))
        ==> beal_cone_body L X (beal_cone_body_sum L X J b)`,
  ASM_SMT_TAC[BEAL_CONE_BODY_MONOID; beal_cone_body_sum; beal_cone_body_monoid;
    BEAL_CONE_CSUM_IN]);;

(* A map of bodies that preserves zero and sums of two bodies preserves      *)
(* finite sums (the induction of BEAL_CONE_BODY_COMAP_SUM and                *)
(* BEAL_CONE_BODY_SUM_MAP, done once).                                       *)
let BEAL_CONE_BODY_SUMS_HOM = prove
 (`!(L:beal_pm) X Y (h:beal_body->beal_body) (J:B->bool) b.
        beal_cone_price_model L /\ FINITE J /\
        (!j. j IN J ==> beal_cone_body L X (b j)) /\
        h (beal_cone_body_zero L X) = beal_cone_body_zero L Y /\
        (!c. beal_cone_body L X c ==> beal_cone_body L Y (h c)) /\
        (!c d. beal_cone_body L X c /\ beal_cone_body L X d
               ==> h (beal_cone_body_add L X c d) =
                   beal_cone_body_add L Y (h c) (h d))
        ==> h (beal_cone_body_sum L X J b) =
            beal_cone_body_sum L Y J (\j. h (b j))`,
  REPEAT GEN_TAC THEN
  GEN_REWRITE_TAC I
   [TAUT `p /\ q /\ r /\ s ==> t <=> p /\ s ==> q ==> r ==> t`] THEN
  STRIP_TAC THEN SPEC_TAC(`J:B->bool`,`J:B->bool`) THEN
  MATCH_MP_TAC FINITE_INDUCT_STRONG THEN
  ASM_SIMP_TAC[BEAL_CONE_BODY_SUM_CLAUSES] THEN
  MAP_EVERY X_GEN_TAC [`i:B`; `J:B->bool`] THEN ASM_SMT_TAC[BEAL_CONE_BODY_SUM]);;

(* Identities of families behind the laws of comap and map. The image of the *)
(* unit family under a change of sites is the unit family itself.            *)
let BEAL_CONE_BODY_FAMS_COMAP_UNIT = prove
 (`!(k:A ring) f.
        beal_cone_fam_comap (beal_cone_fam_unit k) f = beal_cone_fam_unit k`,
  REWRITE_TAC[beal_cone_fam_comap; beal_cone_fam_unit; beal_cone_fam_lay;
              beal_cone_fam_coeff]);;

let BEAL_CONE_BODY_FAMS_COMAP_TMUL = prove
 (`!(k:A ring) t u f.
        beal_cone_fam_comap (beal_cone_fam_tmul k t u) f =
        beal_cone_fam_tmul k (beal_cone_fam_comap t f)
                             (beal_cone_fam_comap u f)`,
  REWRITE_TAC[beal_cone_fam_comap; beal_cone_fam_tmul; beal_cone_fam_lay;
              beal_cone_fam_coeff]);;

let BEAL_CONE_BODY_FAMS_COMAP_ID = prove
 (`!t:beal_fam. beal_cone_fam_comap t (\x. x) = t`,
  REWRITE_TAC[beal_cone_fam_comap; beal_cone_fam_lay; beal_cone_fam_coeff;
              ETA_AX]);;

let BEAL_CONE_BODY_FAMS_COMAP_COMAP = prove
 (`!(t:beal_fam) f g.
        beal_cone_fam_comap (beal_cone_fam_comap t f) g =
        beal_cone_fam_comap t (\z. f (g z))`,
  REWRITE_TAC[beal_cone_fam_comap; beal_cone_fam_lay; beal_cone_fam_coeff]);;

let BEAL_CONE_BODY_FAMS_MAP_UNIT = prove
 (`!(k:A ring) f.
        beal_cone_fam_map (beal_cone_fam_unit k) f = beal_cone_fam_unit k`,
  REWRITE_TAC[beal_cone_fam_map; beal_cone_fam_unit; beal_cone_fam_lay;
    beal_cone_fam_coeff; PAIR_EQ; TR_TENSOR_LAYOUT_EXT; TR_TENSOR_LAYOUT_REL_MAP;
    BEAL_CONE_BODY_FAMS_UNIT_LAY; IN_SING] THEN
  MESON_TAC[]);;

let BEAL_CONE_BODY_FAMS_MAP_TMUL = prove
 (`!(k:A ring) t u f.
        beal_cone_fam_map (beal_cone_fam_tmul k t u) f =
        beal_cone_fam_tmul k (beal_cone_fam_map t f) (beal_cone_fam_map u f)`,
  REWRITE_TAC[beal_cone_fam_map; beal_cone_fam_tmul; beal_cone_fam_lay;
              beal_cone_fam_coeff; TR_TENSOR_LAYOUT_MAP_PROD]);;

let BEAL_CONE_BODY_FAMS_MAP_ID = prove
 (`!t:beal_fam. beal_cone_fam_map t (\p. p) = t`,
  REWRITE_TAC[beal_cone_fam_map; beal_cone_fam_lay; beal_cone_fam_coeff;
              TR_TENSOR_LAYOUT_MAP_ID]);;

let BEAL_CONE_BODY_FAMS_MAP_MAP = prove
 (`!(t:beal_fam) f g.
        beal_cone_fam_map (beal_cone_fam_map t f) g =
        beal_cone_fam_map t (\p. g (f p))`,
  REWRITE_TAC[beal_cone_fam_map; beal_cone_fam_lay; beal_cone_fam_coeff;
              TR_TENSOR_LAYOUT_MAP_COMP]);;

let BEAL_CONE_BODY_FAMS_COMAP_MAP = prove
 (`!(t:beal_fam) f g.
        beal_cone_fam_comap (beal_cone_fam_map t f) g =
        beal_cone_fam_map (beal_cone_fam_comap t g) f`,
  REWRITE_TAC[beal_cone_fam_comap; beal_cone_fam_map; beal_cone_fam_lay;
              beal_cone_fam_coeff]);;

(* ------------------------------------------------------------------------- *)
(* Pullback along assignment maps.                                           *)
(* ------------------------------------------------------------------------- *)

let BEAL_CONE_BODY_COMAP = prove
 (`!(L:beal_pm)
    X Y b f.
        beal_cone_price_model L /\ beal_cone_body L X b /\
        (!y. y IN Y ==> f y IN X)
        ==> beal_cone_body L Y (beal_cone_body_comap L X Y b f)`,
  ASM_SMT_TAC[beal_cone_body_comap; BEAL_CONE_BODY_OF_FAM; BEAL_CONE_FAMILY_COMAP;
    BEAL_CONE_FAM_INIT_COMAP; BEAL_CONE_BODY_GENS_OUT]);;

let BEAL_CONE_BODY_GEN_COMAP = prove
 (`!(L:beal_pm)
    X Y b t f.
        beal_cone_price_model L /\ beal_cone_body L X b /\
        beal_cone_body_gen L X b t /\ (!y. y IN Y ==> f y IN X)
        ==> beal_cone_body_gen L Y (beal_cone_body_comap L X Y b f)
              (beal_cone_fam_comap t f)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_CONE_BODY_GENS_FAM) THEN
  MATCH_MP_TAC BEAL_CONE_BODY_GEN_CHANGE THEN
  ASM_SMT_TAC[beal_cone_body_gen; beal_cone_body_comap; BEAL_CONE_FAMILY_COMAP;
    BEAL_CONE_BODY_GENS_OUT; BEAL_CONE_FAM_SIM_COMAP; BEAL_CONE_BODY_GENS_SIM;
    BEAL_CONE_BODY_OUT_GEN]);;

let BEAL_CONE_BODY_COMAP_MONO = prove
 (`!(L:beal_pm)
    X Y b c f.
        beal_cone_price_model L /\ beal_cone_body L X b /\
        beal_cone_body L X c /\ (!y. y IN Y ==> f y IN X) /\ b SUBSET c
        ==> beal_cone_body_comap L X Y b f SUBSET
            beal_cone_body_comap L X Y c f`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC BEAL_CONE_BODY_GENS_LE THEN
  MAP_EVERY EXISTS_TAC
   [`L:beal_pm`; `Y:idx->bool`;
    `beal_cone_fam_comap (beal_cone_body_out (L:beal_pm) X b) f`;
    `beal_cone_fam_comap (beal_cone_body_out (L:beal_pm) X c) f`] THEN
  ASM_SMT_TAC[BEAL_CONE_BODY_GEN_COMAP; BEAL_CONE_BODY_OUT_GEN;
    BEAL_CONE_FAM_SIM_COMAP; BEAL_CONE_BODY_GENS_SIM_LE]);;

let BEAL_CONE_BODY_COMAP_ZERO = prove
 (`!(L:beal_pm)
    X Y f.
        beal_cone_price_model L /\ (!y. y IN Y ==> f y IN X)
        ==> beal_cone_body_comap L X Y (beal_cone_body_zero L X) f =
            beal_cone_body_zero L Y`,
  ASM_SMT_TAC[BEAL_CONE_BODY_GEN_UNIQUE; BEAL_CONE_BODY_ZERO;
    BEAL_CONE_BODY_GEN_COMAP; BEAL_CONE_BODY_FAMS_COMAP_UNIT]);;

let BEAL_CONE_BODY_COMAP_ADD = prove
 (`!(L:beal_pm)
    X Y b c f.
        beal_cone_price_model L /\ beal_cone_body L X b /\
        beal_cone_body L X c /\ (!y. y IN Y ==> f y IN X)
        ==> beal_cone_body_comap L X Y (beal_cone_body_add L X b c) f =
            beal_cone_body_add L Y (beal_cone_body_comap L X Y b f)
                                   (beal_cone_body_comap L X Y c f)`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC BEAL_CONE_BODY_GEN_UNIQUE THEN
  MAP_EVERY EXISTS_TAC
   [`L:beal_pm`; `Y:idx->bool`;
    `beal_cone_fam_tmul (beal_cone_pm_ring (L:beal_pm))
       (beal_cone_fam_comap (beal_cone_body_out L X b) f)
       (beal_cone_fam_comap (beal_cone_body_out L X c) f)`] THEN
  ASM_SMT_TAC[BEAL_CONE_BODY_FAMS_COMAP_TMUL; BEAL_CONE_BODY_GEN_COMAP;
    BEAL_CONE_BODY_ADD; BEAL_CONE_BODY_GEN_ADD; BEAL_CONE_BODY_OUT_GEN;
    BEAL_CONE_BODY_COMAP]);;

let BEAL_CONE_BODY_COMAP_ID = prove
 (`!(L:beal_pm) X b.
        beal_cone_price_model L /\ beal_cone_body L X b
        ==> beal_cone_body_comap L X X b (\x. x) = b`,
  ASM_SMT_TAC[BEAL_CONE_BODY_GEN_UNIQUE; BEAL_CONE_BODY_OUT_GEN;
    BEAL_CONE_BODY_GEN_COMAP; BEAL_CONE_BODY_FAMS_COMAP_ID]);;

let BEAL_CONE_BODY_COMAP_COMAP = prove
 (`!(L:beal_pm)
    X Y Z b f g.
        beal_cone_price_model L /\ beal_cone_body L X b /\
        (!y. y IN Y ==> f y IN X) /\ (!z. z IN Z ==> g z IN Y)
        ==> beal_cone_body_comap L Y Z (beal_cone_body_comap L X Y b f) g =
            beal_cone_body_comap L X Z b (\z. f (g z))`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC BEAL_CONE_BODY_GEN_UNIQUE THEN
  MAP_EVERY EXISTS_TAC
   [`L:beal_pm`; `Z:idx->bool`;
    `beal_cone_fam_comap
       (beal_cone_fam_comap (beal_cone_body_out (L:beal_pm) X b) f) g`] THEN
  ASM_SMT_TAC[BEAL_CONE_BODY_GEN_COMAP; BEAL_CONE_BODY_COMAP;
    BEAL_CONE_BODY_OUT_GEN; BEAL_CONE_BODY_FAMS_COMAP_COMAP]);;

let BEAL_CONE_BODY_COMAP_SUM = prove
 (`!(L:beal_pm)
    X Y (J:B->bool) b f.
        beal_cone_price_model L /\ FINITE J /\
        (!j. j IN J ==> beal_cone_body L X (b j)) /\
        (!y. y IN Y ==> f y IN X)
        ==> beal_cone_body_comap L X Y (beal_cone_body_sum L X J b) f =
            beal_cone_body_sum L Y J (\j. beal_cone_body_comap L X Y (b j) f)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`L:beal_pm`; `X:idx->bool`; `Y:idx->bool`;
    `\c. beal_cone_body_comap (L:beal_pm) X Y c f`;
    `J:B->bool`; `b:B->beal_body`] BEAL_CONE_BODY_SUMS_HOM) THEN
  REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
  ASM_SIMP_TAC[BEAL_CONE_BODY_COMAP_ZERO; BEAL_CONE_BODY_COMAP;
               BEAL_CONE_BODY_COMAP_ADD]);;

(* ------------------------------------------------------------------------- *)
(* Change of sites and translation.                                          *)
(* ------------------------------------------------------------------------- *)

let BEAL_CONE_BODY_MAP = prove
 (`!(L:beal_pm) X b f.
        beal_cone_price_model L /\ beal_cone_body L X b
        ==> beal_cone_body L X (beal_cone_body_map L X b f)`,
  ASM_SMT_TAC[beal_cone_body_map; BEAL_CONE_BODY_OF_FAM; BEAL_CONE_FAMILY_MAP;
    BEAL_CONE_FAM_INIT_MAP; BEAL_CONE_BODY_GENS_OUT; BEAL_CONE_PM_INT_SUBRING]);;

let BEAL_CONE_BODY_GEN_MAP = prove
 (`!(L:beal_pm)
    X b t f.
        beal_cone_price_model L /\ beal_cone_body L X b /\
        beal_cone_body_gen L X b t
        ==> beal_cone_body_gen L X (beal_cone_body_map L X b f)
              (beal_cone_fam_map t f)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_CONE_BODY_GENS_FAM) THEN
  MATCH_MP_TAC BEAL_CONE_BODY_GEN_CHANGE THEN
  ASM_SMT_TAC[BEAL_CONE_FAMILY_MAP; beal_cone_body_gen; beal_cone_body_map;
    BEAL_CONE_FAM_SIM_MAP; BEAL_CONE_BODY_GENS_SIM;
    BEAL_CONE_BODY_OUT_GEN]);;

let BEAL_CONE_BODY_MAP_MONO = prove
 (`!(L:beal_pm)
    X b c f.
        beal_cone_price_model L /\ beal_cone_body L X b /\
        beal_cone_body L X c /\ b SUBSET c
        ==> beal_cone_body_map L X b f SUBSET beal_cone_body_map L X c f`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC BEAL_CONE_BODY_GENS_LE THEN
  MAP_EVERY EXISTS_TAC
   [`L:beal_pm`; `X:idx->bool`;
    `beal_cone_fam_map (beal_cone_body_out (L:beal_pm) X b) f`;
    `beal_cone_fam_map (beal_cone_body_out (L:beal_pm) X c) f`] THEN
  ASM_SMT_TAC[BEAL_CONE_BODY_GEN_MAP; BEAL_CONE_BODY_OUT_GEN;
    BEAL_CONE_FAM_SIM_MAP; BEAL_CONE_BODY_GENS_SIM_LE]);;

let BEAL_CONE_BODY_ZERO_MAP = prove
 (`!(L:beal_pm) X f.
        beal_cone_price_model L
        ==> beal_cone_body_map L X (beal_cone_body_zero L X) f =
            beal_cone_body_zero L X`,
  ASM_SMT_TAC[BEAL_CONE_BODY_GEN_UNIQUE; BEAL_CONE_BODY_ZERO;
    BEAL_CONE_BODY_GEN_MAP; BEAL_CONE_BODY_FAMS_MAP_UNIT]);;

let BEAL_CONE_BODY_ADD_MAP = prove
 (`!(L:beal_pm)
    X b c f.
        beal_cone_price_model L /\ beal_cone_body L X b /\ beal_cone_body L X c
        ==> beal_cone_body_map L X (beal_cone_body_add L X b c) f =
            beal_cone_body_add L X (beal_cone_body_map L X b f)
                                   (beal_cone_body_map L X c f)`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC BEAL_CONE_BODY_GEN_UNIQUE THEN
  MAP_EVERY EXISTS_TAC
   [`L:beal_pm`; `X:idx->bool`;
    `beal_cone_fam_tmul (beal_cone_pm_ring (L:beal_pm))
       (beal_cone_fam_map (beal_cone_body_out L X b) f)
       (beal_cone_fam_map (beal_cone_body_out L X c) f)`] THEN
  ASM_SMT_TAC[BEAL_CONE_BODY_FAMS_MAP_TMUL; BEAL_CONE_BODY_GEN_MAP;
    BEAL_CONE_BODY_ADD; BEAL_CONE_BODY_GEN_ADD; BEAL_CONE_BODY_OUT_GEN;
    BEAL_CONE_BODY_MAP]);;

let BEAL_CONE_BODY_MAP_ID = prove
 (`!(L:beal_pm) X b.
        beal_cone_price_model L /\ beal_cone_body L X b
        ==> beal_cone_body_map L X b (\p. p) = b`,
  ASM_SMT_TAC[BEAL_CONE_BODY_GEN_UNIQUE; BEAL_CONE_BODY_OUT_GEN;
    BEAL_CONE_BODY_GEN_MAP; BEAL_CONE_BODY_FAMS_MAP_ID]);;

let BEAL_CONE_BODY_MAP_MAP = prove
 (`!(L:beal_pm)
    X b f g.
        beal_cone_price_model L /\ beal_cone_body L X b
        ==> beal_cone_body_map L X (beal_cone_body_map L X b f) g =
            beal_cone_body_map L X b (\p. g (f p))`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC BEAL_CONE_BODY_GEN_UNIQUE THEN
  MAP_EVERY EXISTS_TAC
   [`L:beal_pm`; `X:idx->bool`;
    `beal_cone_fam_map
       (beal_cone_fam_map (beal_cone_body_out (L:beal_pm) X b) f) g`] THEN
  ASM_SMT_TAC[BEAL_CONE_BODY_GEN_MAP; BEAL_CONE_BODY_MAP; BEAL_CONE_BODY_OUT_GEN;
    BEAL_CONE_BODY_FAMS_MAP_MAP]);;

let BEAL_CONE_BODY_COMAP_MAP = prove
 (`!(L:beal_pm)
    X Y b f g.
        beal_cone_price_model L /\ beal_cone_body L X b /\
        (!y. y IN Y ==> g y IN X)
        ==> beal_cone_body_comap L X Y (beal_cone_body_map L X b f) g =
            beal_cone_body_map L Y (beal_cone_body_comap L X Y b g) f`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC BEAL_CONE_BODY_GEN_UNIQUE THEN
  MAP_EVERY EXISTS_TAC
   [`L:beal_pm`; `Y:idx->bool`;
    `beal_cone_fam_comap
       (beal_cone_fam_map (beal_cone_body_out (L:beal_pm) X b) f) g`] THEN
  ASM_SMT_TAC[BEAL_CONE_BODY_GEN_COMAP; BEAL_CONE_BODY_MAP; BEAL_CONE_BODY_GEN_MAP;
    BEAL_CONE_BODY_OUT_GEN; BEAL_CONE_BODY_FAMS_COMAP_MAP; BEAL_CONE_BODY_COMAP]);;

let BEAL_CONE_BODY_SUM_MAP = prove
 (`!(L:beal_pm)
    X (J:B->bool) b f.
        beal_cone_price_model L /\ FINITE J /\
        (!j. j IN J ==> beal_cone_body L X (b j))
        ==> beal_cone_body_map L X (beal_cone_body_sum L X J b) f =
            beal_cone_body_sum L X J (\j. beal_cone_body_map L X (b j) f)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`L:beal_pm`; `X:idx->bool`; `X:idx->bool`;
    `\c. beal_cone_body_map (L:beal_pm) X c f`;
    `J:B->bool`; `b:B->beal_body`] BEAL_CONE_BODY_SUMS_HOM) THEN
  REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
  ASM_SIMP_TAC[BEAL_CONE_BODY_ZERO_MAP; BEAL_CONE_BODY_MAP;
               BEAL_CONE_BODY_ADD_MAP]);;

let BEAL_CONE_BODY_SHIFT_MONO = prove
 (`!(L:beal_pm)
    X b c a.
        beal_cone_price_model L /\ beal_cone_body L X b /\
        beal_cone_body L X c /\ b SUBSET c
        ==> beal_cone_body_shift L X b a SUBSET beal_cone_body_shift L X c a`,
  REWRITE_TAC[beal_cone_body_shift; BEAL_CONE_BODY_MAP_MONO]);;

let BEAL_CONE_BODY_SHIFT_ZERO = prove
 (`!(L:beal_pm) X b.
        beal_cone_price_model L /\ beal_cone_body L X b
        ==> beal_cone_body_shift L X b (vec 0) = b`,
  REWRITE_TAC[beal_cone_body_shift; VECTOR_ADD_RID; BEAL_CONE_BODY_MAP_ID]);;

let BEAL_CONE_BODY_ADD_SHIFT = prove
 (`!(L:beal_pm)
    X b c a.
        beal_cone_price_model L /\ beal_cone_body L X b /\ beal_cone_body L X c
        ==> beal_cone_body_shift L X (beal_cone_body_add L X b c) a =
            beal_cone_body_add L X (beal_cone_body_shift L X b a)
                                   (beal_cone_body_shift L X c a)`,
  REWRITE_TAC[beal_cone_body_shift; BEAL_CONE_BODY_ADD_MAP]);;

let BEAL_CONE_BODY_COMAP_SHIFT = prove
 (`!(L:beal_pm)
    X Y b a f.
        beal_cone_price_model L /\ beal_cone_body L X b /\
        (!y. y IN Y ==> f y IN X)
        ==> beal_cone_body_comap L X Y (beal_cone_body_shift L X b a) f =
            beal_cone_body_shift L Y (beal_cone_body_comap L X Y b f) a`,
  REWRITE_TAC[beal_cone_body_shift; BEAL_CONE_BODY_COMAP_MAP]);;

let BEAL_CONE_BODY_SHIFT_SHIFT = prove
 (`!(L:beal_pm)
    X b a a'.
        beal_cone_price_model L /\ beal_cone_body L X b
        ==> beal_cone_body_shift L X (beal_cone_body_shift L X b a) a' =
            beal_cone_body_shift L X b (a + a')`,
  SIMP_TAC[beal_cone_body_shift; BEAL_CONE_BODY_MAP_MAP;
           VECTOR_ADD_ASSOC]);;

type_invention_error := false;;
