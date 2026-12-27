(* ========================================================================= *)
(* Tate cohomology in degrees 0 and -1 for a finite group, Z[G]-lattices and *)
(* Herbrand quotients (generic material for the S-idele and S-unit part of   *)
(* class field theory). Section 1 has the Tate groups as quotient groups,    *)
(* their isomorphism invariance and the Tate groups of finite products;      *)
(* section 2 Shapiro's lemma for Tate cohomology, the decomposition of a     *)
(* module by supports and equivariant averages; section 3 the Z[G]-lattices  *)
(* Z and Z^X; section 4 the finiteness of the Tate groups of finitely        *)
(* generated modules and the Herbrand quotient along homomorphisms with      *)
(* finite cokernel; section 5 a sign lemma for real matrices with negative   *)
(* off-diagonal entries and zero column sums, and additive real functions on *)
(* groups. Sections 3 to 5 are the generic part of the Herbrand quotient of  *)
(* the S-units.                                                              *)
(*                                                                           *)
(* For a finite group G and a G-module M (Algebra/group_modules.ml) the      *)
(* Tate groups H^0_T, the invariants modulo the norms, and H^-1_T, the       *)
(* kernel of the norm modulo the augmentation span, are quotient groups      *)
(* (GROUP_TATE_COHOMOLOGY_QUOTIENT_GROUPS), trivial exactly when the         *)
(* invariants are norms, resp. the kernel of the norm is the augmentation    *)
(* span (TRIVIAL_GROUP_TATE_COHOMOLOGY_0,                                    *)
(* TRIVIAL_GROUP_TATE_COHOMOLOGY_MINUS1), and an equivariant bijective       *)
(* module homomorphism gives isomorphic Tate groups                          *)
(* (GROUP_TATE_COHOMOLOGY_ISOMORPHIC). The Tate groups depend on the group   *)
(* only through its action: for a bijection d from H onto G, H acting        *)
(* through d has the same Tate groups as G (GROUP_TATE_COHOMOLOGY_REINDEX).  *)
(* The Tate groups of a product of G-modules, with the componentwise action, *)
(* are the products of the Tate groups: for H^0_T for any finite G           *)
(* (GROUP_TATE_COHOMOLOGY_0_PRODUCT), for H^-1_T when G is cyclic            *)
(* (GROUP_TATE_COHOMOLOGY_MINUS1_PRODUCT). Shapiro's lemma for Tate          *)
(* cohomology: for a subgroup H of G and an H-module M, H^0_T of the         *)
(* coinduced module Coind_H^G M is isomorphic to H^0_T(H,M) for any finite G *)
(* (GROUP_TATE_COHOMOLOGY_0_SHAPIRO_ISOMORPHIC_GROUP), and H^-1_T likewise   *)
(* when G is cyclic                                                          *)
(* (GROUP_TATE_COHOMOLOGY_MINUS1_SHAPIRO). The H^-1_T statements are for     *)
(* cyclic G, the case that the proof uses; they go through Algebra's         *)
(* GROUP_COHOMOLOGY_1_TATE_CYCLIC. The module forms, isomorphisms of         *)
(* r-modules, are GROUP_TATE_COHOMOLOGY_0_SHAPIRO for any finite G and       *)
(* GROUP_TATE_COHOMOLOGY_MINUS1_SHAPIRO for cyclic G.                        *)
(*                                                                           *)
(* The support decomposition (GROUP_MODULE_DECOMPOSITION_COINDUCED): let G   *)
(* act on a set X and on a module M, and let e x, for x in X, be module      *)
(* endomorphisms of M with g(e x m) = e (g x) (g m) that separate the        *)
(* elements of M and such that every family of components u x in the image   *)
(* of e x comes from one element. For a set R of representatives of the      *)
(* orbits, m |-> (x0 |-> (g |-> e x0 (g m))) is a G-equivariant bijective    *)
(* module homomorphism from M onto the product over R of the modules         *)
(* coinduced from the stabilizer of x0 to the image of e x0. This is the     *)
(* form in which the ideles of l, taken place by place, become coinduced     *)
(* modules in FLT/sidele_cohomology.ml. For a G-set X and any family u from  *)
(* X to a G-module, x |-> the sum over g of g(u(g^-1 x)) is equivariant      *)
(* (GROUP_MODULE_EQUIVARIANT_AVERAGE); this makes an equivariant family out  *)
(* of one chosen element per point, without orbit representatives. A sum of  *)
(* integer powers e(k)^n(k) with exponents 1 at i, -1 at j and 0 elsewhere   *)
(* is the identity when e(i) = e(j) (GROUP_SUM_ZPOW_TWO_POINTS). A group     *)
(* acting on a ring R by ring homomorphisms makes the unit group of R a      *)
(* Z-module, written with Algebra's inline pair (unit_group R, \n x.         *)
(* group_zpow (unit_group R) x n), and so is every stable subgroup           *)
(* (GROUP_MODULE_UNIT_GROUP_ACTION, GROUP_MODULE_UNIT_SUBGROUP_ACTION). A    *)
(* finite product of finite sets has the product of the sizes as its size    *)
(* (FINITE_CARD_CARTESIAN_PRODUCT, CARD_PRODUCT_GROUP).                      *)
(*                                                                           *)
(* Algebra's module of integers ring_module integer_ring is the inline       *)
(* pair (integer_group, \n x. group_zpow integer_group x n)                  *)
(* (RING_MODULE_INTEGER_RING). For any finite G the trivial module Z has     *)
(* H^0_T of size |G| and H^-1_T trivial                                      *)
(* (GROUP_TATE_COHOMOLOGY_TRIVIAL_INTEGERS), and so has every infinite       *)
(* cyclic Z-module on which G acts trivially                                 *)
(* (GROUP_TATE_COHOMOLOGY_TRIVIAL_INFINITE_CYCLIC). For a finite G-set X the *)
(* permutation lattice Z^X, the Z-module of product_group X (\x.             *)
(* integer_group) with (g z)(x) = z(g^-1 x)                                  *)
(* (GROUP_MODULE_PERMUTATION_INTEGERS), is through the coordinate            *)
(* projections (GROUP_MODULE_PERMUTATION_PROJECTIONS) the product over a set *)
(* of orbit representatives x0 of the modules coinduced from the stabilizers *)
(* of x0 to the functions supported at x0, each a copy of Z with the trivial *)
(* action (GROUP_TATE_COHOMOLOGY_PERMUTATION_COMPONENT). So H^0_T(G, Z^X)    *)
(* has size the product of the orders of the stabilizers of the              *)
(* representatives, and H^-1_T(G, Z^X) is trivial when G is cyclic           *)
(* (GROUP_TATE_COHOMOLOGY_PERMUTATION_INTEGERS_EXPLICIT). An equivariant     *)
(* family e                                                                  *)
(* from X to a Z-module M gives the module homomorphism z |-> the sum over x *)
(* of e(x)^z(x) from Z^X to M                                                *)
(* (GROUP_MODULE_PERMUTATION_INTEGERS_HOMOMORPHISM). With Z these give the   *)
(* Herbrand quotients of the permutation lattices on the places that         *)
(* FLT/sidele_cohomology.ml compares with the S-units.                       *)
(*                                                                           *)
(* A finitely generated abelian group is finite if one exponent n > 0 kills  *)
(* it (FINITE_FINITELY_GENERATED_ABELIAN_GROUP_EXPONENT) or if all its       *)
(* elements have finite order                                                *)
(* (FINITE_FINITELY_GENERATED_ABELIAN_GROUP_TORSION), and a nontrivial group *)
(* with an injective homomorphism into integer_group is infinite cyclic      *)
(* (INTEGER_GROUP_MONOMORPHISM_CYCLIC). Since |G| kills both Tate groups,    *)
(* the Tate groups of a G-module whose group is finitely generated are       *)
(* finite, for any finite G                                                  *)
(* (FINITE_GROUP_TATE_COHOMOLOGY of Algebra/tate_cohomology.ml). For cyclic  *)
(* G the Herbrand quotient h(M) is |H^0_T(G,M)| / |H^-1_T(G,M)| when both    *)
(* groups are finite; the statements below are its equations multiplied out, *)
(* as in Algebra's GROUP_HERBRAND_QUOTIENT_SUBMODULE and                     *)
(* GROUP_HERBRAND_QUOTIENT_MULTIPLICATIVE. An injective equivariant module   *)
(* homomorphism from M to N whose image has finite index gives h(N) = h(M),  *)
(* with the finiteness of the Tate groups of N                               *)
(* (GROUP_HERBRAND_QUOTIENT_INJECTION); a finite G-submodule t of M gives    *)
(* h(M) = h(M/t) (GROUP_HERBRAND_QUOTIENT_FINITE_SUBMODULE); and an          *)
(* equivariant module homomorphism f from M to N, both finitely generated,   *)
(* whose image has finite index gives h(M) = h(ker f) h(N)                   *)
(* (GROUP_HERBRAND_QUOTIENT_HOMOMORPHISM_GENERATOR, the form in which        *)
(* FLT/sidele_cohomology.ml compares the S-units with the permutation        *)
(* lattice on the places).                                                   *)
(*                                                                           *)
(* Let a be a real matrix indexed by a finite set s, with negative entries   *)
(* off the diagonal and zero column sums. Every vector c in its kernel, with *)
(* the sum over j of a i j * c j equal to 0 for every i, is positive         *)
(* everywhere, negative everywhere or zero                                   *)
(* (REAL_KERNEL_ZERO_COLUMN_SUMS_SIGN). For the S-units the matrix is that   *)
(* of the logarithms at the infinite places of units dominant at one         *)
(* infinite place: the entries off the diagonal are negative by dominance    *)
(* and the column sums vanish by the product formula. A real function lg on  *)
(* an abelian group with lg(x y) = lg x + lg y takes the sum of e(i)^z(i) to *)
(* the sum of z(i) lg(e(i)) (GROUP_SUM_ZPOW_ADDITIVE_REAL), the form in      *)
(* which logarithms of products of S-units are computed.                     *)
(*                                                                           *)
(* Section 5 is plain real linear algebra on sums over finite sets, with     *)
(* GROUP_SUM_ZPOW_ADDITIVE_REAL beside the group sum lemmas of               *)
(* Library/grouptheory.ml. Of sections 1 to 4,                               *)
(* HAS_SIZE_QUOTIENT_GROUP_TWO_COSETS, FINITE_CARD_CARTESIAN_PRODUCT,        *)
(* CARD_PRODUCT_GROUP, GROUP_SUM_ZPOW_TWO_POINTS,                            *)
(* GROUP_TATE_COHOMOLOGY_0_SHAPIRO_ISOMORPHIC_GROUP,                         *)
(* GROUP_TATE_COHOMOLOGY_PERMUTATION_INTEGERS_EXPLICIT,                      *)
(* FINITE_FINITELY_GENERATED_ABELIAN_GROUP_TORSION,                          *)
(* INTEGER_GROUP_MONOMORPHISM_CYCLIC and                                     *)
(* GROUP_HERBRAND_QUOTIENT_HOMOMORPHISM_GENERATOR are here; the rest is in   *)
(* Algebra/group_modules.ml and Algebra/tate_cohomology.ml, except           *)
(* RING_MODULE_INTEGER_RING, which is in Algebra/modules.ml, and             *)
(* FINITE_FINITELY_GENERATED_ABELIAN_GROUP_EXPONENT, which is in             *)
(* Library/grouptheory.ml. The file loads Algebra/cup_products.ml and        *)
(* Algebra/tate_cohomology.ml.                                               *)
(* ========================================================================= *)
(* Pruned for this repository: 12 of the 17 theorems of this file are kept.  *)

needs "Algebra/cup_products.ml";;
needs "Algebra/tate_cohomology.ml";;

(* ------------------------------------------------------------------------- *)
(* Tate cohomology in degrees 0 and -1 for a finite group: unit groups as    *)
(* modules, the quotient forms, isomorphism invariance and finite products.  *)
(* FST M is abelian, so the image of the norm is normal in the invariants    *)
(* and the augmentation span is normal in the kernel of the norm, and the    *)
(* quotient modules of Algebra have these quotient groups as their           *)
(* groups. An equivariant bijection carries the invariants, the image and    *)
(* kernel of the norm (GROUP_MODULE_HOMOMORPHISM_NORM) and the augmentation  *)
(* span (MODULE_SPAN_HOMOMORPHIC_IMAGE) onto those of the target, so the     *)
(* quotients are isomorphic (ISOMORPHIC_QUOTIENT_GROUP_MONOMORPHIC_IMAGE).   *)
(* Along a bijection d : H -> G the invariants, the norm (the Library's      *)
(* GROUP_SUM_IMAGE) and the augmentation span of the action through d are    *)
(* those of the action of G (GROUP_TATE_COHOMOLOGY_REINDEX). The norm of a   *)
(* product module is the componentwise norm                                  *)
(* (GROUP_MODULE_NORM_PRODUCT_MODULE), so invariants, norms and the kernel   *)
(* of the norm are products, and a product of subgroups modulo a product of  *)
(* normal subgroups is the product of the quotients (the Library's           *)
(* GROUP_ISOMORPHISM_PRODUCT_QUOTIENT_GROUP and                              *)
(* PRODUCT_GROUP_SUBGROUP_GENERATED). The augmentation span of a product is  *)
(* the product of the spans when G is cyclic with generator s, for then the  *)
(* span is the image of x |-> s x - x (Algebra's                             *)
(* GROUP_AUGMENTATION_SPAN_CYCLIC), which is componentwise.                  *)
(* HAS_SIZE_QUOTIENT_GROUP_TWO_COSETS counts the cosets of a normal subgroup *)
(* n when every element outside n is congruent to a fixed a outside n, and   *)
(* FINITE_CARD_CARTESIAN_PRODUCT joins FINITE_CARTESIAN_PRODUCT and          *)
(* CARD_CARTESIAN_PRODUCT of Library/card.ml.                                *)
(* ------------------------------------------------------------------------- *)

let HAS_SIZE_QUOTIENT_GROUP_TWO_COSETS = prove
 (`!G n (a:A).
        n normal_subgroup_of G /\ a IN group_carrier G /\ ~(a IN n) /\
        (!x. x IN group_carrier G /\ ~(x IN n) ==> group_div G x a IN n)
        ==> group_carrier(quotient_group G n) HAS_SIZE 2`,
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[QUOTIENT_GROUP] THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP NORMAL_SUBGROUP_IMP_SUBGROUP) THEN
  SUBGOAL_THEN
   `{right_coset G n x | x | x IN group_carrier G} =
    {n, right_coset G n (a:A)}`
  SUBST1_TAC THENL
   [ASM_SMT_TAC[RIGHT_COSET_EQ_SUBGROUP; RIGHT_COSET_EQ; GROUP_ID; IN_SUBGROUP_ID];
    ALL_TAC] THEN
  ASM_SMT_TAC[RIGHT_COSET_EQ_SUBGROUP; HAS_SIZE; CARD_CLAUSES; FINITE_INSERT;
    FINITE_EMPTY]);;

let FINITE_CARD_CARTESIAN_PRODUCT = prove
 (`!k (s:K->A->bool).
        FINITE k /\ (!i. i IN k ==> FINITE(s i))
        ==> FINITE(cartesian_product k s) /\
            CARD(cartesian_product k s) = nproduct k (\i. CARD(s i))`,
  SIMP_TAC[CARD_CARTESIAN_PRODUCT; FINITE_CARTESIAN_PRODUCT; FINITE_RESTRICT]);;

let CARD_PRODUCT_GROUP = prove
 (`!k (G:K->A group).
        FINITE k /\ (!i. i IN k ==> FINITE(group_carrier(G i)))
        ==> FINITE(group_carrier(product_group k G)) /\
            CARD(group_carrier(product_group k G)) =
            nproduct k (\i. CARD(group_carrier(G i)))`,
  ASM_SMT_TAC[PRODUCT_GROUP; FINITE_CARD_CARTESIAN_PRODUCT]);;

(* ------------------------------------------------------------------------- *)
(* Coinduced modules: Shapiro's lemma for Tate cohomology, the support       *)
(* decomposition and equivariant averages. For a function f in the coinduced *)
(* module Coind_H^G M the sum over a right coset H x is the H-norm of f x    *)
(* (GROUP_COINDUCED_RIGHT_COSET_SUM), so the sum over G, grouped by right    *)
(* cosets (GROUP_SUM_IMAGE_GEN of Library/grouptheory.ml), is an H-norm      *)
(* (GROUP_COINDUCED_SUM);                                                    *)
(* and the function equal to g m for g in H and to 0 off H is coinduced,     *)
(* with sum over G the H-norm of m (GROUP_COINDUCED_EXTENSION_BY_ID). The    *)
(* G-norm of f evaluated at the identity is the sum of f over G              *)
(* (GROUP_COINDUCED_NORM_AT_ID), so evaluation at the identity, which maps   *)
(* the invariants of Coind_H^G M onto the H-invariants of M (Algebra's       *)
(* GROUP_INVARIANTS_COINDUCED), maps the G-norms onto the H-norms and        *)
(* induces the isomorphism of H^0_T. For cyclic G every subgroup is cyclic   *)
(* (SUBGROUP_OF_CYCLIC_GROUP), H^-1_T is isomorphic to H^1 for both groups   *)
(* (GROUP_COHOMOLOGY_1_TATE_CYCLIC), and Algebra's GROUP_SHAPIRO in          *)
(* degree 1 gives the isomorphism of H^-1_T. For the support decomposition   *)
(* each e x0 restricts to a module over the stabilizer of x0                 *)
(* (GROUP_MODULE_DECOMPOSITION_FACTOR) and m |-> (g |-> e x0 (g m)) is       *)
(* equivariant into the coinduced module                                     *)
(* (GROUP_MODULE_DECOMPOSITION_COMPONENT). It is injective since e x m is    *)
(* recovered from the component at the representative of the orbit of x; and *)
(* a family z in the product comes from the element m with e x m = y(x)^-1   *)
(* z(r x)(y(x)) for each x, where r x is the representative of the orbit of  *)
(* x and y(x) x = r x, the choice of y(x) being immaterial since z(r x)      *)
(* transforms under the stabilizer of r x. For the average, f(sum over g of  *)
(* g(u(g^-1 x))) is the sum over g of (f g)(u(g^-1 x)), and reindexing by g  *)
(* |-> f g (left multiplication is a bijection of G, GROUP_SUM_IMAGE) turns  *)
(* it into the sum for f x, since (f g)^-1 (f x) = g^-1 x. The two-point sum *)
(* reduces to the sum over {i, j} (GROUP_SUM_SUPERSET), which is e(i)        *)
(* e(i)^-1. For G cyclic the Tate groups of Coind_1(M) vanish                *)
(* (Algebra's TRIVIAL_GROUP_TATE_COHOMOLOGY_CYCLIC_COINDUCED).               *)
(* ------------------------------------------------------------------------- *)

let GROUP_SUM_ZPOW_TWO_POINTS = prove
 (`!G s (e:K->A) i j.
        abelian_group G /\ i IN s /\ j IN s /\ ~(i = j) /\
        e i IN group_carrier G /\ e j = e i
        ==> group_sum G s
             (\k. group_zpow G (e k)
                    (if k = i then &1 else if k = j then -- &1 else &0)) =
            group_id G`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`G:A group`; `s:K->bool`; `{i:K,j}`;
                 `\k:K. group_zpow G ((e:K->A) k)
                         (if k = i then &1 else if k = j then -- &1 else &0)`]
    GROUP_SUM_SUPERSET) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[INSERT_SUBSET; EMPTY_SUBSET; IN_INSERT; DE_MORGAN_THM;
      GROUP_ZPOW_0];
    DISCH_THEN SUBST1_TAC] THEN
  ASM_SIMP_TAC[ABELIAN_GROUP_SUM_CLAUSES; FINITE_RESTRICT; FINITE_SING; IN_SING;
    GROUP_ZPOW] THEN
  ASM_REWRITE_TAC[GROUP_SUM_SING] THEN
  ASM_SIMP_TAC[GROUP_ZPOW; GROUP_ZPOW_NEG; GROUP_MUL_RINV]);;

let GROUP_TATE_COHOMOLOGY_0_SHAPIRO_MODULE_SHAPIRO_KERNEL = prove
 (`!r G (M:B group#(A->B->B)) (act:K->B->B) h.
        FINITE(group_carrier G) /\ h subgroup_of G /\
        group_module r (subgroup_generated G h) M act
        ==> group_epimorphism
             (subgroup_generated (FST(group_coinduced G h M act))
               (group_invariants G (group_coinduced G h M act)
                  (group_coinduced_action G)),
              subgroup_generated (FST M)
               (group_invariants (subgroup_generated G h) M act))
             (\u:K->B. u(group_id G)) /\
            {u | u IN group_invariants G (group_coinduced G h M act)
                        (group_coinduced_action G) /\
                 u(group_id G) IN
                 group_image (FST M,FST M)
                   (group_module_norm (subgroup_generated G h) M act)} =
            group_image (FST(group_coinduced G h M act),
                         FST(group_coinduced G h M act))
              (group_module_norm G (group_coinduced G h M act)
                 (group_coinduced_action G))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPEC_ALL GROUP_MODULE_COINDUCED) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN `FINITE(group_carrier(subgroup_generated G (h:K->bool)))`
  ASSUME_TAC THENL [ASM_SIMP_TAC[FINITE_SUBGROUP_GENERATED]; ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `G:K group`;
                 `group_coinduced G h (M:B group#(A->B->B)) (act:K->B->B)`;
                 `group_coinduced_action (G:K group):K->(K->B)->(K->B)`]
    GROUP_TATE_COHOMOLOGY_QUOTIENT_GROUPS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `subgroup_generated G (h:K->bool)`;
                 `M:B group#(A->B->B)`; `act:K->B->B`]
    GROUP_TATE_COHOMOLOGY_QUOTIENT_GROUPS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`G:K group`; `h:K->bool`; `M:B group#(A->B->B)`;
                 `act:K->B->B`; `group_id G:K`]
    GROUP_HOMOMORPHISM_COINDUCED_EVAL) THEN
  ASM_REWRITE_TAC[GROUP_ID] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `IMAGE (\u:K->B. u(group_id G))
     (group_invariants G (group_coinduced G h (M:B group#(A->B->B))
       (act:K->B->B)) (group_coinduced_action G)) =
    group_invariants (subgroup_generated G h) M act`
  ASSUME_TAC THENL
   [MATCH_MP_TAC SUBSET_ANTISYM THEN
    REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; IN_IMAGE] THEN CONJ_TAC THENL
     [ASM_SMT_TAC[GROUP_INVARIANTS_COINDUCED];
      X_GEN_TAC `m:B` THEN DISCH_TAC THEN
      EXISTS_TAC `RESTRICTION (group_carrier G) (\x:K. m:B)` THEN
      ASM_SIMP_TAC[RESTRICTION; GROUP_ID; GROUP_INVARIANTS_COINDUCED]];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [ASM_SMT_TAC[group_epimorphism; GROUP_HOMOMORPHISM_BETWEEN_SUBGROUPS];
    ALL_TAC] THEN
  GEN_REWRITE_TAC I [EXTENSION] THEN X_GEN_TAC `u:K->B` THEN
  REWRITE_TAC[IN_ELIM_THM; group_image; IN_IMAGE] THEN EQ_TAC THENL
   [DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
     (X_CHOOSE_THEN `m:B` STRIP_ASSUME_TAC)) THEN
    MP_TAC(SPEC_ALL GROUP_COINDUCED_EXTENSION_BY_ID) THEN
    ASM_REWRITE_TAC[] THEN
    ABBREV_TAC
     `e = RESTRICTION (group_carrier G)
           (\g:K. if g IN h then (act:K->B->B) g m
                  else group_id(FST(M:B group#(A->B->B))))` THEN
    STRIP_TAC THEN EXISTS_TAC `e:K->B` THEN ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN
     `group_module_norm G (group_coinduced G h (M:B group#(A->B->B))
        (act:K->B->B)) (group_coinduced_action G) e IN
      group_invariants G (group_coinduced G h M act)
        (group_coinduced_action G)`
    ASSUME_TAC THENL
     [FIRST_X_ASSUM(MATCH_MP_TAC o REWRITE_RULE[SUBSET; group_image;
        FORALL_IN_IMAGE]) THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    MP_TAC(SPEC_ALL GROUP_INVARIANTS_COINDUCED) THEN
    MP_TAC(ISPECL [`r:A ring`; `G:K group`; `M:B group#(A->B->B)`;
                   `act:K->B->B`; `h:K->bool`;
                   `group_module_norm G (group_coinduced G h
                      (M:B group#(A->B->B)) (act:K->B->B))
                      (group_coinduced_action G) e`]
      GROUP_INVARIANTS_COINDUCED) THEN
    ASM_SIMP_TAC[GROUP_COINDUCED_NORM_AT_ID];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `f:K->B`
    (CONJUNCTS_THEN2 SUBST1_TAC ASSUME_TAC)) THEN
  CONJ_TAC THENL
   [FIRST_X_ASSUM(MATCH_MP_TAC o REWRITE_RULE[SUBSET; group_image;
      FORALL_IN_IMAGE]) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ASM_SMT_TAC[GROUP_COINDUCED_SUM; GROUP_COINDUCED_NORM_AT_ID]);;

let GROUP_TATE_COHOMOLOGY_0_SHAPIRO_ISOMORPHIC_GROUP = prove
 (`!r G (M:B group#(A->B->B)) (act:K->B->B) h.
        FINITE(group_carrier G) /\ h subgroup_of G /\
        group_module r (subgroup_generated G h) M act
        ==> FST(group_tate_cohomology_0 G (group_coinduced G h M act)
                                        (group_coinduced_action G))
            isomorphic_group
            FST(group_tate_cohomology_0 (subgroup_generated G h) M act)`,
  ASM_SMT_TAC[GROUP_MODULE_COINDUCED; FINITE_SUBGROUP_GENERATED;
    GROUP_TATE_COHOMOLOGY_QUOTIENT_GROUPS; FIRST_GROUP_ISOMORPHISM_THEOREM_GEN;
    GROUP_TATE_COHOMOLOGY_0_SHAPIRO_MODULE_SHAPIRO_KERNEL]);;

(* ------------------------------------------------------------------------- *)
(* Z[G]-lattices: the trivial lattice Z and permutation lattices. The        *)
(* additive group of integer_ring is integer_group and its multiplication is *)
(* integer power in that group, so ring_module integer_ring is the inline    *)
(* pair. For Z with the trivial action the norm is multiplication by |G|,    *)
(* the invariants are all of Z and the norms are |G|Z, so H^0_T is Z/|G|Z,   *)
(* of size |G| by the first isomorphism theorem for x |-> x rem |G| (the     *)
(* Library's GROUP_HOMOMORPHISM_INTEGER_MOD_GROUP_REM and                    *)
(* ORDER_INTEGER_MOD_GROUP); the kernel of the norm is 0, so H^-1_T is       *)
(* trivial. An infinite cyclic group is isomorphic to integer_group (the     *)
(* Library's ISOMORPHIC_GROUP_INFINITE_CYCLIC_INTEGER); when G acts          *)
(* trivially, any such isomorphism is an equivariant module isomorphism, a   *)
(* group homomorphism commuting with integer powers, and it carries these    *)
(* sizes over (GROUP_TATE_COHOMOLOGY_ISOMORPHIC). On Z^X the projection e x  *)
(* to the coordinate x satisfies g(e x z) = e (g x) (g z), the projections   *)
(* separate the elements and compatible families glue, so the support        *)
(* decomposition applies; the functions supported at x0 are, through         *)
(* evaluation at x0, a copy of Z on which the stabilizer of x0 acts          *)
(* trivially, and the products, Shapiro's lemma and the count for Z give the *)
(* sizes: this is Algebra's GROUP_TATE_COHOMOLOGY_PERMUTATION_INTEGERS,      *)
(* of which GROUP_TATE_COHOMOLOGY_PERMUTATION_INTEGERS_EXPLICIT is the form  *)
(* with the pair written out. For the homomorphism from an equivariant       *)
(* family, additivity in z                                                   *)
(* is GROUP_ZPOW_ADD with the Library's ABELIAN_GROUP_SUM_MUL, integer       *)
(* scalars come from GROUP_ZPOW_MUL and ABELIAN_GROUP_SUM_ZPOW, and          *)
(* equivariance from reindexing the sum over X by the bijection x |-> g x.   *)
(* ------------------------------------------------------------------------- *)

let GROUP_TATE_COHOMOLOGY_PERMUTATION_INTEGERS_EXPLICIT = prove
 (`!G X (b:K->Z->Z) R.
        FINITE(group_carrier G) /\ group_action G X b /\ FINITE X /\
        R SUBSET X /\
        (!x. x IN X ==> ?!x0. x0 IN R /\ group_orbit G X b x x0)
        ==> group_carrier(FST(group_tate_cohomology_0 G
              (product_group X (\x. integer_group),
               \n z. group_zpow (product_group X (\x. integer_group)) z n)
              (\g z. RESTRICTION X (\x. z(b (group_inv G g) x)))))
            HAS_SIZE nproduct R (\x0. CARD(group_stabilizer G b x0)) /\
            (cyclic_group G
             ==> trivial_group(FST(group_tate_cohomology_minus1 G
                  (product_group X (\x. integer_group),
                   \n z. group_zpow (product_group X (\x. integer_group)) z n)
                  (\g z. RESTRICTION X (\x. z(b (group_inv G g) x))))))`,
  MP_TAC GROUP_TATE_COHOMOLOGY_PERMUTATION_INTEGERS THEN
  REWRITE_TAC[GSYM ZMODULE_PRODUCT_GROUP; zmodule]);;

(* ------------------------------------------------------------------------- *)
(* Finitely generated modules and Herbrand quotients. A finitely generated   *)
(* abelian group is a finite product of groups integer_mod_group d; if one   *)
(* exponent n > 0 kills it, every d is nonzero, since an indicator vector at *)
(* a factor with d = 0 has infinite order, so the product is finite. If      *)
(* every element has finite order, the product of the orders of finitely     *)
(* many generators is such an exponent. A group with an injective            *)
(* homomorphism into integer_group is isomorphic to a subgroup of a cyclic   *)
(* group, hence cyclic, and it is infinite when it is nontrivial, since in a *)
(* finite group every element has finite order, while in integer_group only  *)
(* 0 has. Both Tate groups are killed by n = |G|: an invariant x has norm    *)
(* x^n, and for an x with norm 1, x^n is x^n times the inverse of the norm,  *)
(* the product over g of the elements x (g x)^-1 of the augmentation span.   *)
(* They are quotients of subgroups of the finitely generated abelian group   *)
(* FST M, so they are finite. For an injective f with finite cokernel, f is  *)
(* an equivariant isomorphism onto its image, a G-submodule of N of finite   *)
(* index, and GROUP_HERBRAND_QUOTIENT_SUBMODULE compares the image with N.   *)
(* For a finite G-submodule t the Tate groups of t have the same size        *)
(* (GROUP_HERBRAND_QUOTIENT_FINITE), and multiplicativity on the exact       *)
(* sequence from t through M to M/t gives h(M) = h(M/t). For a homomorphism  *)
(* f of finitely generated modules with finite cokernel the kernel is a      *)
(* G-submodule and all the Tate                                              *)
(* groups involved are finite; multiplicativity on the exact sequence from   *)
(* ker f through M to f(M) gives h(M) = h(ker f) h(f(M)), the submodule      *)
(* comparison gives h(f(M)) = h(N), and the size of H^-1_T(f(M)) is nonzero  *)
(* and cancels.                                                              *)
(* ------------------------------------------------------------------------- *)

let FINITE_FINITELY_GENERATED_ABELIAN_GROUP_TORSION = prove
 (`!G:A group.
        abelian_group G /\ finitely_generated_group G /\
        (!x. x IN group_carrier G
             ==> ?n. ~(n = 0) /\ group_pow G x n = group_id G)
        ==> FINITE(group_carrier G)`,
  GEN_TAC THEN REWRITE_TAC[FINITELY_GENERATED_GROUP] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2
   (X_CHOOSE_THEN `s:A->bool` STRIP_ASSUME_TAC) (LABEL_TAC "tor"))) THEN
  SUBGOAL_THEN
   `!t:A->bool. FINITE t
                ==> t SUBSET group_carrier G
                    ==> ?N. ~(N = 0) /\
                            !x. x IN t ==> group_pow G x N = group_id G`
  (MP_TAC o SPEC `s:A->bool`) THENL
   [MATCH_MP_TAC FINITE_INDUCT_STRONG THEN
    REWRITE_TAC[NOT_IN_EMPTY; INSERT_SUBSET; FORALL_IN_INSERT] THEN
    CONJ_TAC THENL [MESON_TAC[ARITH_RULE `~(1 = 0)`]; ALL_TAC] THEN
    MAP_EVERY X_GEN_TAC [`a:A`; `t:A->bool`] THEN
    DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "ih") STRIP_ASSUME_TAC) THEN
    STRIP_TAC THEN
    REMOVE_THEN "ih" (MP_TAC o C MATCH_MP
      (ASSUME `(t:A->bool) SUBSET group_carrier G`)) THEN
    DISCH_THEN(X_CHOOSE_THEN `N:num` STRIP_ASSUME_TAC) THEN
    USE_THEN "tor" (MP_TAC o C MATCH_MP (ASSUME `(a:A) IN group_carrier G`) o
                    SPEC `a:A`) THEN
    DISCH_THEN(X_CHOOSE_THEN `n:num` STRIP_ASSUME_TAC) THEN
    EXISTS_TAC `N * n:num` THEN ASM_SMT_TAC[MULT_EQ_0; GROUP_POW_MUL; GROUP_POW_ID];
    ASM_REWRITE_TAC[]] THEN
  DISCH_THEN(X_CHOOSE_THEN `N:num` STRIP_ASSUME_TAC) THEN
  MATCH_MP_TAC FINITE_FINITELY_GENERATED_ABELIAN_GROUP_EXPONENT THEN
  EXISTS_TAC `N:num` THEN ASM_REWRITE_TAC[FINITELY_GENERATED_GROUP] THEN
  CONJ_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `group_carrier(subgroup_generated G s) SUBSET
    {x:A | x IN group_carrier G /\ group_element_order G x divides N}`
  MP_TAC THENL
   [MATCH_MP_TAC SUBGROUP_GENERATED_MINIMAL THEN CONJ_TAC THENL
     [ASM_SMT_TAC[GROUP_POW_EQ_ID];
      MATCH_MP_TAC SUBGROUP_OF_TORSION_GENERAL THEN
      ASM_SMT_TAC[DIVIDES_1; LCM_DIVIDES; DIVIDES_TRANS]];
    ASM_SIMP_TAC[SUBSET; IN_ELIM_THM; GROUP_POW_EQ_ID]]);;

let INTEGER_GROUP_MONOMORPHISM_CYCLIC = prove
 (`!G (p:A->int).
        group_homomorphism(G,integer_group) p /\
        (!x y. x IN group_carrier G /\ y IN group_carrier G /\ p x = p y
               ==> x = y) /\
        ~trivial_group G
        ==> cyclic_group G /\ INFINITE(group_carrier G)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN CONJ_TAC THENL
   [ASM_SMT_TAC[GROUP_ISOMORPHISM_ONTO_IMAGE; group_monomorphism;
     GROUP_ISOMORPHISM_IMP_ISOMORPHIC; ISOMORPHIC_GROUP_CYCLICITY; SUBGROUP_OF_CYCLIC_GROUP;
     CYCLIC_INTEGER_GROUP; SUBGROUP_GROUP_IMAGE];
    REWRITE_TAC[INFINITE] THEN DISCH_TAC THEN
    UNDISCH_TAC `~trivial_group(G:A group)` THEN
    REWRITE_TAC[trivial_group; EXTENSION; IN_SING] THEN
    ASM_SMT_TAC[GROUP_ID; FINITE_GROUP_ELEMENT_ORDER_NONZERO; GROUP_POW_ELEMENT_ORDER;
      GROUP_HOMOMORPHISM_OF_ID; GROUP_HOMOMORPHISM_POW; GROUP_POW_INTEGER_GROUP; INTEGER_GROUP;
      INT_ENTIRE]]);;

let GROUP_HERBRAND_QUOTIENT_HOMOMORPHISM_GENERATOR = prove
 (`!r G (M:B group#(A->B->B)) (N:C group#(A->C->C)) (act:K->B->B) act' f s.
        group_module r G M act /\ group_module r G N act' /\
        FINITE(group_carrier G) /\
        s IN group_carrier G /\ subgroup_generated G {s} = G /\
        group_module_homomorphism r G (M,N) (act,act') f /\
        finitely_generated_group(FST M) /\ finitely_generated_group(FST N) /\
        FINITE(group_carrier
         (quotient_group (FST N) (IMAGE f (group_carrier(FST M)))))
        ==> CARD(group_carrier(FST(group_tate_cohomology_0 G M act))) *
            CARD(group_carrier(FST(group_tate_cohomology_minus1 G
             (subgroup_generated (FST M) (group_kernel(FST M,FST N) f),SND M)
             act))) *
            CARD(group_carrier(FST(group_tate_cohomology_minus1 G N act'))) =
            CARD(group_carrier(FST(group_tate_cohomology_minus1 G M act))) *
            CARD(group_carrier(FST(group_tate_cohomology_0 G
             (subgroup_generated (FST M) (group_kernel(FST M,FST N) f),SND M)
             act))) *
            CARD(group_carrier(FST(group_tate_cohomology_0 G N act')))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `module_homomorphism (r:A ring)
     (M:B group#(A->B->B),N:C group#(A->C->C)) (f:B->C) /\
    (!g x. g IN group_carrier G /\ x IN group_carrier(FST M)
           ==> f((act:K->B->B) g x) = (act':K->C->C) g (f x))`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[group_module_homomorphism]; ALL_TAC] THEN
  ABBREV_TAC `k = group_kernel(FST(M:B group#(A->B->B)),
                               FST(N:C group#(A->C->C))) f` THEN
  ABBREV_TAC
   `t = IMAGE (f:B->C) (group_carrier(FST(M:B group#(A->B->B))))` THEN
  SUBGOAL_THEN `group_submodule (r:A ring) G (N:C group#(A->C->C))
    (act':K->C->C) t` ASSUME_TAC THENL
   [ASM_SMT_TAC[group_submodule; SUBMODULE_HOMOMORPHIC_IMAGE; SUBMODULE_CARRIER; IN_IMAGE;
      GROUP_MODULE_ACTION];
    ALL_TAC] THEN
  SUBGOAL_THEN `group_submodule (r:A ring) G (M:B group#(A->B->B))
    (act:K->B->B) k` ASSUME_TAC THENL
   [EXPAND_TAC "k" THEN REWRITE_TAC[group_submodule] THEN CONJ_TAC THENL
     [ASM_SMT_TAC[SUBMODULE_GROUP_KERNEL; group_module];
      REWRITE_TAC[group_kernel; IN_ELIM_THM] THEN
      ASM_SMT_TAC[GROUP_MODULE_ACTION]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `k subgroup_of FST(M:B group#(A->B->B)) /\
    t subgroup_of FST(N:C group#(A->C->C))`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[GROUP_SUBMODULE_IMP_SUBGROUP]; ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `G:K group`; `M:B group#(A->B->B)`;
                 `act:K->B->B`; `k:B->bool`]
    (PURE_REWRITE_RULE[module_on; group_div] GROUP_SUBMODULE_IMP_GROUP_MODULE)) THEN
  MP_TAC(ISPECL [`r:A ring`; `G:K group`; `N:C group#(A->C->C)`;
                 `act':K->C->C`; `t:C->bool`]
    (PURE_REWRITE_RULE[module_on; group_div] GROUP_SUBMODULE_IMP_GROUP_MODULE)) THEN
  ASM_REWRITE_TAC[] THEN REPEAT DISCH_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `G:K group`;
                 `(subgroup_generated (FST M) k,SND(M:B group#(A->B->B)))`;
                 `act:K->B->B`]
    FINITE_GROUP_TATE_COHOMOLOGY) THEN
  MP_TAC(ISPECL [`r:A ring`; `G:K group`;
                 `(subgroup_generated (FST N) t,SND(N:C group#(A->C->C)))`;
                 `act':K->C->C`]
    FINITE_GROUP_TATE_COHOMOLOGY) THEN
  ASM_SIMP_TAC[FINITELY_GENERATED_ABELIAN_SUBGROUP; GROUP_MODULE_IMP_ABELIAN_GROUP] THEN
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `cyclic_group(G:K group)` ASSUME_TAC THENL
   [REWRITE_TAC[cyclic_group] THEN EXISTS_TAC `s:K` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `G:K group`; `N:C group#(A->C->C)`;
                 `act':K->C->C`; `t:C->bool`]
    GROUP_HERBRAND_QUOTIENT_SUBMODULE) THEN
  ASM_REWRITE_TAC[module_on] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (LABEL_TAC "sub"))) THEN
  MP_TAC(ISPECL
   [`r:A ring`; `G:K group`;
    `(subgroup_generated (FST M) k,SND(M:B group#(A->B->B)))`;
    `act:K->B->B`; `M:B group#(A->B->B)`; `act:K->B->B`;
    `(subgroup_generated (FST N) t,SND(N:C group#(A->C->C)))`;
    `act':K->C->C`; `\x:B. x`; `f:B->C`]
   GROUP_HERBRAND_QUOTIENT_MULTIPLICATIVE) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[group_module_homomorphism] THEN
    SUBGOAL_THEN
     `module_homomorphism (r:A ring)
       (M:B group#(A->B->B),
        (subgroup_generated (FST(N:C group#(A->C->C))) t,SND N)) (f:B->C)`
    ASSUME_TAC THENL
     [ASM_SMT_TAC[module_on; MODULE_HOMOMORPHISM_INTO_SUBMODULE];
      ALL_TAC] THEN
    ASM_SIMP_TAC[] THEN
    MP_TAC(ISPECL [`r:A ring`; `M:B group#(A->B->B)`; `k:B->bool`]
      (REWRITE_RULE[module_on] MODULE_MONOMORPHISM_INCLUSION)) THEN
    ASM_SIMP_TAC[MODULE_MONOMORPHISM_INJECTIVE; short_exact_module_sequence; module_exactness;
      MODULE_EPIMORPHISM; CARRIER_SUBGROUP_GENERATED_SUBGROUP;
      GROUP_KERNEL_TO_SUBGROUP_GENERATED; group_image; IMAGE_ID];
    ALL_TAC] THEN
  DISCH_THEN(MP_TAC o CONJUNCT2 o CONJUNCT2) THEN
  REMOVE_THEN "sub" MP_TAC THEN
  SUBGOAL_THEN
   `~(CARD(group_carrier(FST(group_tate_cohomology_minus1 G
       (subgroup_generated (FST N) t,SND(N:C group#(A->C->C)))
       (act':K->C->C)))) = 0)`
  MP_TAC THENL
   [ASM_SIMP_TAC[CARD_EQ_0; GSYM MEMBER_NOT_EMPTY] THEN MESON_TAC[GROUP_ID];
    REWRITE_TAC[IMP_IMP] THEN CONV_TAC NUM_RING]);;

(* ------------------------------------------------------------------------- *)
(* Real matrices with negative off-diagonal entries and zero column sums.    *)
(* Let d be a kernel vector, p the set of indices where d is positive and q  *)
(* the rest. Adding the kernel equations over the rows in p and exchanging   *)
(* the sums gives 0 as the sum over j of (sum over i in p of a i j) times d  *)
(* j. For j in p the inner sum is minus the sum over q of a i j, positive    *)
(* when q is nonempty, and d j is positive; for j in q the inner sum has     *)
(* only off-diagonal entries, so it is at most 0, and d j is at most 0. If p *)
(* and q were both nonempty the total would be positive, so d is positive    *)
(* everywhere or at most 0 everywhere. This for c and for -c gives the sign  *)
(* lemma. For an additive real function lg, lg(1) = 0 and                    *)
(* lg(x^-1) = -lg x, so lg is linear in integer powers, and induction over   *)
(* the finite index set gives the sum.                                       *)
(* ------------------------------------------------------------------------- *)

let REAL_KERNEL_ZERO_COLUMN_SUMS_SIGN = prove
 (`!s (a:K->K->real) c.
        FINITE s /\
        (!i j. i IN s /\ j IN s /\ ~(i = j) ==> a i j < &0) /\
        (!j. j IN s ==> sum s (\i. a i j) = &0) /\
        (!i. i IN s ==> sum s (\j. a i j * c j) = &0)
        ==> (!i. i IN s ==> &0 < c i) \/ (!i. i IN s ==> c i < &0) \/
            (!i. i IN s ==> c i = &0)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!d:K->real. (!i. i IN s ==> sum s (\j. a i j * d j) = &0)
                ==> (!i. i IN s ==> &0 < d i) \/ (!i. i IN s ==> d i <= &0)`
  (LABEL_TAC "half") THENL
   [X_GEN_TAC `d:K->real` THEN DISCH_TAC THEN
    MATCH_MP_TAC(TAUT `(~p /\ ~q ==> F) ==> p \/ q`) THEN
    REWRITE_TAC[NOT_FORALL_THM; NOT_IMP; REAL_NOT_LT; REAL_NOT_LE] THEN
    DISCH_THEN(CONJUNCTS_THEN2 (X_CHOOSE_TAC `i2:K`) (X_CHOOSE_TAC `i1:K`)) THEN
    ABBREV_TAC `p = {i:K | i IN s /\ &0 < (d:K->real) i}` THEN
    ABBREV_TAC `q = {i:K | i IN s /\ (d:K->real) i <= &0}` THEN
    SUBGOAL_THEN
     `FINITE(p:K->bool) /\ FINITE(q:K->bool) /\ DISJOINT p q /\
      p UNION q = s /\ p SUBSET s /\ q SUBSET s /\
      (!i. i IN p ==> &0 < (d:K->real) i) /\ (!i. i IN q ==> d i <= &0) /\
      (i1:K) IN p /\ (i2:K) IN q`
    STRIP_ASSUME_TAC THENL
     [MAP_EVERY EXPAND_TAC ["p"; "q"] THEN
      SIMP_TAC[FINITE_RESTRICT; ASSUME `FINITE(s:K->bool)`] THEN
      REWRITE_TAC[DISJOINT; EXTENSION; IN_INTER; IN_UNION; IN_ELIM_THM;
                  NOT_IN_EMPTY; SUBSET] THEN
      ASM_SMT_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `sum p (\w. sum s (\w'. (a:K->K->real) w w' * d w')) = &0`
    MP_TAC THENL
     [MATCH_MP_TAC SUM_EQ_0 THEN ASM SET_TAC[]; ALL_TAC] THEN
    MP_TAC(BETA_RULE(ISPECL [`\w w'. (a:K->K->real) w w' * d w'`; `p:K->bool`;
                              `s:K->bool`] SUM_SWAP)) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
    REWRITE_TAC[SUM_RMUL] THEN
    SUBGOAL_THEN `s:K->bool = p UNION q` SUBST1_TAC THENL
     [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    ASM_SIMP_TAC[SUM_UNION] THEN
    MATCH_MP_TAC(REAL_ARITH `&0 < x /\ &0 <= y ==> ~(x + y = &0:real)`) THEN
    SUBGOAL_THEN `!j. j IN p ==> &0 < sum p (\i. (a:K->K->real) i j)`
    ASSUME_TAC THENL
     [X_GEN_TAC `j:K` THEN DISCH_TAC THEN
      SUBGOAL_THEN `(j:K) IN s` ASSUME_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
      SUBGOAL_THEN `sum s (\i. (a:K->K->real) i j) = &0` ASSUME_TAC THENL
       [ASM_SIMP_TAC[]; ALL_TAC] THEN
      MP_TAC(ISPECL [`\i. (a:K->K->real) i j`; `p:K->bool`; `q:K->bool`]
        SUM_UNION) THEN
      ANTS_TAC THEN ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC(REAL_ARITH `y < &0 ==> &0 = x + y ==> &0 < x:real`) THEN
      REWRITE_TAC[GSYM REAL_NEG_GT0; GSYM SUM_NEG] THEN
      MATCH_MP_TAC SUM_POS_LT THEN ASM_SMT_TAC[];
      ALL_TAC] THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC SUM_POS_LT THEN ASM_SMT_TAC[REAL_LT_MUL];
      MATCH_MP_TAC SUM_POS_LE THEN X_GEN_TAC `j:K` THEN DISCH_TAC THEN
      MP_TAC(SPECL [`--(sum p (\i. (a:K->K->real) i j))`; `--((d:K->real) j)`]
        REAL_LE_MUL) THEN
      REWRITE_TAC[REAL_NEG_MUL2] THEN DISCH_THEN MATCH_MP_TAC THEN
      CONJ_TAC THENL
       [REWRITE_TAC[GSYM SUM_NEG] THEN ASM_SMT_TAC[SUM_POS_LE];
        MATCH_MP_TAC(REAL_ARITH `x <= &0 ==> &0 <= --x:real`) THEN
        ASM_SIMP_TAC[]]];
    ALL_TAC] THEN
  USE_THEN "half" (MP_TAC o C MATCH_MP (ASSUME
    `!i. i IN s ==> sum s (\j. (a:K->K->real) i j * c j) = &0`)) THEN
  USE_THEN "half" (MP_TAC o SPEC `\i:K. --((c:K->real) i)`) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[REAL_MUL_RNEG; SUM_NEG; REAL_NEG_0];
    ALL_TAC] THEN
  REWRITE_TAC[REAL_NEG_GT0; REAL_ARITH `--x <= &0 <=> &0 <= x:real`] THEN
  MESON_TAC[REAL_LE_ANTISYM]);;

let GROUP_SUM_ZPOW_ADDITIVE_REAL = prove
 (`!G (lg:A->real) s (e:K->A) z.
        abelian_group G /\ FINITE s /\
        (!x y. x IN group_carrier G /\ y IN group_carrier G
               ==> lg(group_mul G x y) = lg x + lg y) /\
        (!i. i IN s ==> e i IN group_carrier G)
        ==> lg(group_sum G s (\i. group_zpow G (e i) (z i))) =
            sum s (\i. real_of_int(z i) * lg(e i))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `(lg:A->real)(group_id G) = &0` ASSUME_TAC THENL
   [ASM_SMT_TAC[GROUP_ID; GROUP_MUL_LID];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!(x:A) n. x IN group_carrier G
              ==> (lg:A->real)(group_pow G x n) = &n * lg x`
  ASSUME_TAC THENL
   [GEN_TAC THEN INDUCT_TAC THEN
    ASM_SMT_TAC[group_pow; GROUP_POW];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!(x:A) n. x IN group_carrier G
              ==> (lg:A->real)(group_zpow G x n) = real_of_int n * lg x`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[FORALL_INT_CASES; GROUP_ZPOW_POW; GROUP_POW; GROUP_INV; GROUP_MUL_RINV];
    ALL_TAC] THEN
  UNDISCH_TAC `!i:K. i IN s ==> (e:K->A) i IN group_carrier G` THEN
  UNDISCH_TAC `FINITE(s:K->bool)` THEN
  SPEC_TAC(`s:K->bool`,`s:K->bool`) THEN
  MATCH_MP_TAC FINITE_INDUCT_STRONG THEN
  ASM_SIMP_TAC[GROUP_SUM_CLAUSES_EXISTS; SUM_CLAUSES; FORALL_IN_INSERT;
    ABELIAN_GROUP_SUM_CLAUSES; FINITE_RESTRICT; GROUP_ZPOW; GROUP_SUM]);;

