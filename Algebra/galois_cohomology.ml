(* ========================================================================= *)
(* Cohomology of the multiplicative group of a Galois extension.             *)
(*                                                                           *)
(* galois_unit_cohomology (k,l) h n is the n-th cohomology module of the     *)
(* Galois group of l over k (through h) acting on the units of l, and        *)
(* relative_brauer_group (k,l) h is the group in degree 2. For an            *)
(* algebraically closed Galois extension c of k, brauer_group (k,c) j is the *)
(* continuous cohomology in degree 2 of the Galois group with its Krull      *)
(* topology, and brauer_cyclic_class (k,c) j l z a is the class in it of the *)
(* cyclic algebra (l/k, z, a), for an intermediate field l of c/k such that  *)
(* the coset of z generates Gal(c/k) / Gal(c/l).                             *)
(*                                                                           *)
(* brauer_restriction (k,c) j l restricts Brauer classes to an intermediate  *)
(* field l, and the Brauer group is abelian (ABELIAN_BRAUER_GROUP). The      *)
(* cohomology of the units is invariant under isomorphism of the top field   *)
(* (GALOIS_UNIT_COHOMOLOGY_ISOMORPHIC). norm_group (k,l) h is the group of   *)
(* norms of units of l; for a finite Galois extension the norm of the Galois *)
(* module of units is the field norm (GROUP_MODULE_NORM_GALOIS_UNIT_GROUP),  *)
(* and the Tate group in degree 0 of the units is k^x / N(l^x)               *)
(* (GALOIS_UNIT_TATE_COHOMOLOGY_0), the class of x going to the class of h x *)
(* (GALOIS_UNIT_TATE_COHOMOLOGY_0_EXPLICIT).                                 *)
(*                                                                           *)
(* Transport along an isomorphism of the top field: the Galois groups        *)
(* (GALOIS_GROUP_TRANSPORT_ISOMORPHISMS) with their Krull topologies         *)
(* (GALOIS_GROUP_TRANSPORT_HOMEOMORPHISMS) and the cohomology of the units,  *)
(* also at a finite Galois level (GALOIS_UNIT_COMPATIBLE_PAIR,               *)
(* GALOIS_UNIT_COHOMOLOGY_TRANSPORT), where the transport also preserves     *)
(* norms and norm groups (ALGEBRA_NORM_TRANSPORT, NORM_GROUP_TRANSPORT).     *)
(* Continuous inflation commutes with compatible maps                        *)
(* (GROUP_CONTINUOUS_COMPATIBLE_COHOMOLOGY_MAP_INFLATION), and a compatible  *)
(* pair induces one on the levels of the invariants                          *)
(* (GROUP_QUOTIENT_COMPATIBLE_PAIR).                                         *)
(*                                                                           *)
(* General supplements are in library files: zmodule (Algebra/modules.ml);   *)
(* group_cohomology_class (Algebra/group_cohomology.ml); the carry cocycle   *)
(* sum (Algebra/tate_cohomology.ml); the cyclic index under isomorphisms and *)
(* orders of elements (Library/grouptheory.ml); algebraic_closure            *)
(* (Library/fieldtheory.ml);                                                 *)
(* ALGEBRAIC_CLOSURE_IMP_GALOIS_EXTENSION, ALGEBRAIC_CLOSURE_ISOMORPHIC and  *)
(* the transport of closures and finite Galois subfields                     *)
(* (Library/galois.ml); maps of quotient groups induced by homomorphisms and *)
(* isomorphisms (Library/grouptheory.ml).                                    *)
(* ========================================================================= *)
(* Pruned for this repository: 33 of the 39 theorems of this file are kept.  *)

needs "Library/galois.ml";;
needs "FLT/kummer.ml";;

(* ------------------------------------------------------------------------- *)
(* Names for the cohomology of the multiplicative group of a Galois          *)
(* extension, and the relative Brauer group.                                 *)
(* ------------------------------------------------------------------------- *)

let galois_unit_cohomology = new_definition
 `galois_unit_cohomology (k:A ring,l:B ring) (h:A->B) n =
        group_cohomology (galois_group(k,l) h) (zmodule(unit_group l))
                         (\f x. f x) n`;;

let relative_brauer_group = new_definition
 `relative_brauer_group (k:A ring,l:B ring) (h:A->B) =
        FST(galois_unit_cohomology (k,l) h 2)`;;

let GROUP_MODULE_ZMODULE_UNIT_GROUP = prove
 (`!(h:A->B) k l.
        group_module integer_ring (galois_group(k,l) h)
                     (zmodule(unit_group l)) (\f x. f x)`,
  REWRITE_TAC[zmodule; GROUP_MODULE_GALOIS_UNIT_GROUP]);;

let GALOIS_UNIT_COHOMOLOGY_1 = prove
 (`!(h:A->B) k l.
        finite_extension(k,l) h
        ==> trivial_group(FST(galois_unit_cohomology (k,l) h 1))`,
  REWRITE_TAC[galois_unit_cohomology; zmodule;
              GROUP_COHOMOLOGY_1_GALOIS_UNIT_GROUP]);;

(* ------------------------------------------------------------------------- *)
(* The Brauer group of a field k as continuous cohomology of the Galois      *)
(* group of an algebraically closed Galois extension c of k.                 *)
(* ------------------------------------------------------------------------- *)

let brauer_group = new_definition
 `brauer_group (k:A ring,c:B ring) (j:A->B) =
        FST(group_continuous_cohomology
             (galois_group(k,c) j) (krull_topology(k,c) j)
             (zmodule(unit_group c)) (\f x. f x) 2)`;;

(* ------------------------------------------------------------------------- *)
(* Cyclic classes in the Brauer group. For an intermediate field l of c/k    *)
(* such that the coset of z generates Gal(c/k) / Gal(c/l), and a in k^x,     *)
(* this is the class of the cyclic algebra (l/k, z, a): the inflation of the *)
(* class of the carry cocycle of (z, a) on that finite cyclic quotient, with *)
(* values in the Gal(c/l)-invariants of c^x.                                 *)
(* ------------------------------------------------------------------------- *)

let brauer_cyclic_class = new_definition
 `brauer_cyclic_class (k:A ring,c:B ring) (j:A->B) (l:B ring) (z:B->B) (a:B) =
    group_continuous_inflation (galois_group(k,c) j) (krull_topology(k,c) j)
     (group_carrier(galois_group(l,c) I)) (zmodule(unit_group c)) (\f x. f x) 2
     (group_cohomology_class
       (quotient_group (galois_group(k,c) j)
                       (group_carrier(galois_group(l,c) I)))
       (subgroup_generated (unit_group c)
          (group_invariants
            (subgroup_generated (galois_group(k,c) j)
                                (group_carrier(galois_group(l,c) I)))
            (zmodule(unit_group c)) (\f x. f x)),
        (\n x. group_zpow (unit_group c) x n))
       (group_quotient_action (\f x. f x)) 2
       (group_carry_cocycle
         (quotient_group (galois_group(k,c) j)
                         (group_carrier(galois_group(l,c) I)))
         (subgroup_generated (unit_group c)
            (group_invariants
              (subgroup_generated (galois_group(k,c) j)
                                  (group_carrier(galois_group(l,c) I)))
              (zmodule(unit_group c)) (\f x. f x)),
          (\n x. group_zpow (unit_group c) x n))
         (right_coset (galois_group(k,c) j)
                      (group_carrier(galois_group(l,c) I)) z)
         a))`;;

(* ------------------------------------------------------------------------- *)
(* Restriction of Brauer classes to an intermediate field (its Galois group  *)
(* and Krull topology by KRULL_TOPOLOGY_INTERMEDIATE_SUBGROUP of             *)
(* FLT/kummer.ml).                                                           *)
(* ------------------------------------------------------------------------- *)

let brauer_restriction = new_definition
 `brauer_restriction (k:A ring,c:B ring) (j:A->B) (l:B ring) =
        group_continuous_restriction
          (galois_group(k,c) j) (krull_topology(k,c) j)
          (group_carrier(galois_group(l,c) I))
          (zmodule(unit_group c)) (\f x. f x) 2`;;

let BRAUER_RESTRICTION = prove
 (`!(k:A ring) (c:B ring) j e.
        algebraic_extension (k,c) j /\
        e subfield_of c /\ IMAGE j (ring_carrier k) SUBSET e
        ==> group_homomorphism
             (brauer_group (k,c) j,
              brauer_group (subfield_generated c e,c) I)
             (brauer_restriction (k,c) j (subfield_generated c e))`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[brauer_group; brauer_restriction] THEN
  MP_TAC(ISPECL
   [`integer_ring`; `galois_group (k:A ring,c:B ring) j`;
    `krull_topology (k:A ring,c:B ring) j`;
    `zmodule(unit_group (c:B ring))`; `\(f:B->B) (x:B). f x`;
    `group_carrier(galois_group (subfield_generated (c:B ring) e,c) I)`;
    `2`] GROUP_CONTINUOUS_RESTRICTION_CLOSED) THEN
  ASM_SMT_TAC[krull_topology; zmodule; DISCRETE_GROUP_MODULE_GALOIS_UNIT_GROUP;
    PROFINITE_GROUP_GALOIS_GROUP; CLOSED_IN_GALOIS_GROUP_INTERMEDIATE; SUBGROUP_SUBGROUP_GENERATED;
    MODULE_HOMOMORPHISM_IMP_GROUP_HOMOMORPHISM_GEN; KRULL_TOPOLOGY_INTERMEDIATE_SUBGROUP]);;

(* ------------------------------------------------------------------------- *)
(* The Brauer group is abelian.                                              *)
(* ------------------------------------------------------------------------- *)

let ABELIAN_BRAUER_GROUP = prove
 (`!(k:A ring) (c:B ring) j.
        algebraic_extension (k,c) j ==> abelian_group(brauer_group (k,c) j)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[brauer_group] THEN
  ASM_SMT_TAC[MODULE_GROUP_CONTINUOUS_COHOMOLOGY; krull_topology; zmodule;
    DISCRETE_GROUP_MODULE_GALOIS_UNIT_GROUP; PROFINITE_GROUP_GALOIS_GROUP;
      MODULE_IMP_ABELIAN_GROUP]);;

(* ------------------------------------------------------------------------- *)
(* Transport along an isomorphism of the top field: it maps the Galois group *)
(* into the Galois group (GALOIS_GROUP_TRANSPORT) and is an isomorphism of   *)
(* the Galois groups (GALOIS_GROUP_TRANSPORT_ISOMORPHISMS, which adapts the  *)
(* proof of ISOMORPHIC_GALOIS_GROUPS of Library/galois.ml); and the          *)
(* cohomology of the units.                                                  *)
(* ------------------------------------------------------------------------- *)

let GALOIS_GROUP_TRANSPORT = prove
 (`!(h:A->B) (h':A->C) (f:B->C) f' k l l' s.
        ring_isomorphisms(l,l') (f,f') /\
        (!x. x IN ring_carrier k ==> h x IN ring_carrier l /\ f(h x) = h' x) /\
        s IN group_carrier(galois_group(k,l) h)
        ==> (\y. if y IN ring_carrier l' then f(s(f' y)) else y) IN
            group_carrier(galois_group(k,l') h')`,
  REPEAT GEN_TAC THEN REWRITE_TAC[IN_GALOIS_GROUP] THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [ring_isomorphisms]) THEN
  SUBGOAL_THEN `ring_automorphism l' ((f:B->C) o (s:B->B) o (f':C->B))`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[ring_automorphism; RING_ISOMORPHISM_COMPOSE; ring_isomorphism;
      RING_ISOMORPHISMS_SYM];
    ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [REWRITE_TAC[RESTRICT_PERMUTES_EQ] THEN
    FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [ring_automorphism]) THEN
    REWRITE_TAC[RING_ISOMORPHISM; o_DEF] THEN MESON_TAC[];
    ASM_SMT_TAC[RING_AUTOMORPHISM_EQ; o_THM];
    ASM_SMT_TAC[]]);;

let GALOIS_GROUP_TRANSPORT_ISOMORPHISMS = prove
 (`!(h:A->B) (h':A->C) (f:B->C) f' k l l'.
        ring_homomorphism(k,l) h /\ ring_isomorphisms(l,l') (f,f') /\
        (!x. x IN ring_carrier k ==> f(h x) = h' x)
        ==> group_isomorphisms (galois_group(k,l) h,galois_group(k,l') h')
             ((\s y. if y IN ring_carrier l' then f(s(f' y)) else y),
              (\t x. if x IN ring_carrier l then f'(t(f x)) else x))`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [ring_isomorphisms]) THEN
  REWRITE_TAC[GROUP_ISOMORPHISMS; GROUP_HOMOMORPHISM; SUBSET; FORALL_IN_IMAGE;
    CONJUNCT2(CONJUNCT2(CONJUNCT2 GALOIS_GROUP))] THEN
  REPEAT CONJ_TAC THENL
   [ASM_SMT_TAC[GALOIS_GROUP_TRANSPORT; RING_HOMOMORPHISM_IN_CARRIER];
    ASM_SMT_TAC[o_THM; GALOIS_GROUP_PERMUTES; PERMUTES_IN_IMAGE;
      RING_HOMOMORPHISM_IN_CARRIER];
    ASM_SMT_TAC[GALOIS_GROUP_PERMUTES; RING_HOMOMORPHISM_IN_CARRIER; permutes];
    X_GEN_TAC `t:C->C` THEN DISCH_TAC THEN CONJ_TAC THENL
     [MATCH_MP_TAC GALOIS_GROUP_TRANSPORT THEN
      MAP_EVERY EXISTS_TAC [`h':A->C`; `l':C ring`] THEN
      ASM_SMT_TAC[RING_ISOMORPHISMS_SYM; RING_HOMOMORPHISM_IN_CARRIER];
      ALL_TAC] THEN
    ASM_SMT_TAC[GALOIS_GROUP_PERMUTES; RING_HOMOMORPHISM_IN_CARRIER; permutes]]);;

let GALOIS_UNIT_COHOMOLOGY_ISOMORPHIC = prove
 (`!(h:A->B) (h':A->C) (f:B->C) k l l' n.
        ring_homomorphism(k,l) h /\ ring_isomorphism(l,l') f /\
        (!x. x IN ring_carrier k ==> f(h x) = h' x)
        ==> FST(galois_unit_cohomology (k,l) h n) isomorphic_group
            FST(galois_unit_cohomology (k,l') h' n)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(X_CHOOSE_TAC `f':C->B` o GEN_REWRITE_RULE I
   [ring_isomorphism]) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [ring_isomorphisms]) THEN
  MP_TAC(ISPECL [`h:A->B`; `h':A->C`; `f:B->C`; `f':C->B`; `k:A ring`;
                 `l:B ring`; `l':C ring`]
    GALOIS_GROUP_TRANSPORT_ISOMORPHISMS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(fun th ->
    STRIP_ASSUME_TAC(REWRITE_RULE[GROUP_ISOMORPHISMS] th) THEN
    STRIP_ASSUME_TAC(REWRITE_RULE[GROUP_ISOMORPHISMS]
      (ONCE_REWRITE_RULE[GROUP_ISOMORPHISMS_SYM] th))) THEN
  REWRITE_TAC[galois_unit_cohomology] THEN
  MATCH_MP_TAC MODULE_ISOMORPHISM_IMP_ISOMORPHIC_GROUP THEN
  EXISTS_TAC `integer_ring` THEN
  MP_TAC(ISPECL
   [`integer_ring`; `galois_group(k:A ring,l:B ring) h`;
    `galois_group(k:A ring,l':C ring) h'`;
    `zmodule(unit_group(l:B ring))`; `\(s:B->B) (x:B). s x`;
    `zmodule(unit_group(l':C ring))`; `\(t:C->C) (y:C). t y`;
    `\t x. if x IN ring_carrier l then (f':C->B)(t((f:B->C) x)) else x`;
    `\s y. if y IN ring_carrier l' then (f:B->C)(s((f':C->B) y)) else y`;
    `f:B->C`; `f':C->B`; `n:num`]
   GROUP_COMPATIBLE_COHOMOLOGY_MAP_ISOMORPHISM) THEN
  ANTS_TAC THENL [ALL_TAC; SMT_TAC[]] THEN
  ASM_REWRITE_TAC[] THEN
  ASM_SIMP_TAC[GROUP_MODULE_ZMODULE_UNIT_GROUP; MODULE_HOMOMORPHISM_ZMODULE;
               GROUP_HOMOMORPHISM_UNIT_GROUP; ZMODULE; UNIT_GROUP;
               IN_ELIM_THM; RING_UNIT_IN_CARRIER] THEN
  ASM_SMT_TAC[RING_UNIT_IN_CARRIER]);;

(* ------------------------------------------------------------------------- *)
(* If u in H^n(G,M) has order |G| and H^n(h,M) has |h| elements, then the    *)
(* restriction of u generates H^n(h,M): cor(res u) = u^[G:h] has order |h|.  *)
(* ------------------------------------------------------------------------- *)

let GROUP_COHOMOLOGY_RESTRICTION_GENERATES = prove
 (`!G (M:B group#(int->B->B)) (act:K->B->B) h n u.
        group_module integer_ring G M act /\ FINITE(group_carrier G) /\
        h subgroup_of G /\
        u IN group_carrier(FST(group_cohomology G M act n)) /\
        group_element_order (FST(group_cohomology G M act n)) u =
        CARD(group_carrier G) /\
        group_carrier(FST(group_cohomology (subgroup_generated G h) M act n))
        HAS_SIZE CARD h
        ==> subgroup_generated
              (FST(group_cohomology (subgroup_generated G h) M act n))
              {group_cohomology_restriction G h M act n u} =
            FST(group_cohomology (subgroup_generated G h) M act n)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`integer_ring`; `G:K group`; `M:B group#(int->B->B)`;
                 `act:K->B->B`; `h:K->bool`; `n:num`]
    GROUP_COHOMOLOGY_RESTRICTION) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(ASSUME_TAC o
    MATCH_MP MODULE_HOMOMORPHISM_IMP_GROUP_HOMOMORPHISM_GEN o CONJUNCT1) THEN
  MP_TAC(ISPECL [`integer_ring`; `G:K group`; `M:B group#(int->B->B)`;
                 `act:K->B->B`; `h:K->bool`; `n:num`]
    GROUP_COHOMOLOGY_CORESTRICTION_RESTRICTION_LEFT_COSETS) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[SIMPLE_IMAGE; FINITE_IMAGE];
    DISCH_THEN(X_CHOOSE_THEN
     `cor:(((num->K)->B)->bool)->(((num->K)->B)->bool)` STRIP_ASSUME_TAC)] THEN
  FIRST_ASSUM(ASSUME_TAC o
    MATCH_MP MODULE_HOMOMORPHISM_IMP_GROUP_HOMOMORPHISM_GEN o
    check (free_in `cor:(((num->K)->B)->bool)->(((num->K)->B)->bool)` o
           concl)) THEN
  MP_TAC(ISPECL [`G:K group`; `h:K->bool`] LAGRANGE_THEOREM_LEFT) THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC
   `i = CARD {left_coset G g (h:K->bool) | g | g IN group_carrier G}` THEN
  DISCH_TAC THEN
  ABBREV_TAC
   `x = group_cohomology_restriction G (h:K->bool) (M:B group#(int->B->B))
          (act:K->B->B) n u` THEN
  SUBGOAL_THEN
   `(x:((num->K)->B)->bool) IN group_carrier
      (FST(group_cohomology (subgroup_generated G (h:K->bool))
             (M:B group#(int->B->B)) (act:K->B->B) n))`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[group_homomorphism; FUN_IN_IMAGE];
    ALL_TAC] THEN
  SUBGOAL_THEN `~(CARD(h:K->bool) = 0) /\ ~(i = 0)` STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[CARD_EQ_0; GROUP_CARRIER_NONEMPTY];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `group_element_order
      (FST(group_cohomology (subgroup_generated G (h:K->bool))
             (M:B group#(int->B->B)) (act:K->B->B) n)) x = CARD h`
  ASSUME_TAC THENL
   [GEN_REWRITE_TAC I [GSYM DIVIDES_ANTISYM] THEN CONJ_TAC THENL
     [ASM_SMT_TAC[GROUP_ELEMENT_ORDER_DIVIDES_GROUP_ORDER; HAS_SIZE];
      ALL_TAC] THEN
    TRANS_TAC DIVIDES_TRANS `group_element_order (FST(group_cohomology G (M:B group#(int->B->B))
      (act:K->B->B) n)) ((cor:(((num->K)->B)->bool)->(((num->K)->B)->bool)) x)` THEN
    CONJ_TAC THENL
     [ALL_TAC;
      ASM_SIMP_TAC[GROUP_ELEMENT_ORDER_HOMOMORPHIC_IMAGE]] THEN
    SUBGOAL_THEN
     `(cor:(((num->K)->B)->bool)->(((num->K)->B)->bool)) x =
      group_pow (FST(group_cohomology G (M:B group#(int->B->B))
                       (act:K->B->B) n)) u i`
    SUBST1_TAC THENL
     [ASM_SMT_TAC[];
      ALL_TAC] THEN
    MP_TAC(ISPECL
     [`FST(group_cohomology G (M:B group#(int->B->B)) (act:K->B->B) n)`;
      `u:((num->K)->B)->bool`; `i:num`] GROUP_ELEMENT_ORDER_POW) THEN
    ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC `i * CARD(h:K->bool) = CARD(group_carrier(G:K group))` THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN
    ASM_SIMP_TAC[DIV_MULT] THEN
    REPEAT(ANTS_TAC THENL [CONV_TAC NUMBER_RULE; ALL_TAC]) THEN
    DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[DIVIDES_REFL];
    ALL_TAC] THEN
  ASM_SMT_TAC[SUBGROUP_GENERATED_EQ; CARD_SUBSET_EQ; HAS_SIZE;
    GROUP_CARRIER_SUBGROUP_GENERATED_SUBSET; CARD_CYCLIC_SUBGROUP_ORDER;
    FINITE_CYCLIC_SUBGROUP_ORDER]);;

(* ------------------------------------------------------------------------- *)
(* The norm group N(l^x) of a finite extension, and the Tate group in degree *)
(* 0 of the units of a finite Galois extension as k^x / N(l^x).              *)
(* ------------------------------------------------------------------------- *)

let norm_group = new_definition
 `norm_group (k:A ring,l:B ring) (h:A->B) =
        {algebra_norm (k,l) h y | y | ring_unit l y}`;;

(* The norms of the units of an algebra with a free basis form a subgroup of *)
(* the units of the base ring.                                               *)

let ALGEBRA_NORM_UNIT_IMAGE_NORMAL_SUBGROUP = prove
 (`!(kp:A ring) (lw:B ring) hw.
        ring_homomorphism(kp,lw) hw /\ (?n g. free_basis (kp,lw) hw n g)
        ==> IMAGE (algebra_norm (kp,lw) hw) (group_carrier(unit_group lw))
            normal_subgroup_of unit_group kp`,
  REPEAT GEN_TAC THEN DISCH_THEN(CONJUNCTS_THEN ASSUME_TAC) THEN
  SIMP_TAC[ABELIAN_GROUP_NORMAL_SUBGROUP; ABELIAN_UNIT_GROUP] THEN
  MATCH_MP_TAC SUBGROUP_OF_HOMOMORPHIC_IMAGE THEN
  EXISTS_TAC `unit_group(lw:B ring)` THEN
  ASM_SIMP_TAC[CARRIER_SUBGROUP_OF; GROUP_HOMOMORPHISM; UNIT_GROUP; SUBSET;
    FORALL_IN_IMAGE; IN_ELIM_THM; ALGEBRA_NORM_UNIT; ALGEBRA_NORM_MUL;
    RING_UNIT_IN_CARRIER]);;

let NORM_GROUP_SUBGROUP = prove
 (`!(k:A ring) (l:B ring) h.
        finite_extension (k,l) h
        ==> norm_group (k,l) h subgroup_of unit_group k`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`]
    ALGEBRA_NORM_UNIT_IMAGE_NORMAL_SUBGROUP) THEN
  SUBGOAL_THEN
   `norm_group (k:A ring,l:B ring) h =
    IMAGE (algebra_norm (k,l) h) (group_carrier(unit_group l))`
  SUBST1_TAC THENL
   [REWRITE_TAC[norm_group; UNIT_GROUP] THEN SET_TAC[]; ALL_TAC] THEN
  ASM_MESON_TAC[normal_subgroup_of; FINITE_EXTENSION_FREE_BASIS;
    finite_extension; field_extension; RING_MONOMORPHISM_IMP_HOMOMORPHISM]);;

(* ------------------------------------------------------------------------- *)
(* For a finite Galois extension the norm of the Galois module of units is   *)
(* the field norm (GROUP_MODULE_NORM_GALOIS_UNIT_GROUP). A monomorphism f of *)
(* G into H induces an isomorphism of G/n onto f(G)/f(n) that sends the      *)
(* coset of x to the coset of f x                                            *)
(* (QUOTIENT_GROUP_MONOMORPHIC_IMAGE_EXPLICIT). Hence the Tate group in      *)
(* degree 0 of the units is k^x / N(l^x), the class of x in k^x / N(l^x)     *)
(* going to the class of h x (GALOIS_UNIT_TATE_COHOMOLOGY_0_EXPLICIT); so    *)
(* the two groups are isomorphic (GALOIS_UNIT_TATE_COHOMOLOGY_0).            *)
(* ------------------------------------------------------------------------- *)

let GROUP_MODULE_NORM_GALOIS_UNIT_GROUP = prove
 (`!(k:A ring) (l:B ring) h y.
        finite_extension (k,l) h /\ galois_extension (k,l) h /\
        ring_unit l y
        ==> group_module_norm (galois_group(k,l) h) (zmodule(unit_group l))
              (\f x. f x) y =
            h(algebra_norm (k,l) h y)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`h:A->B`; `k:A ring`; `l:B ring`; `y:B`]
    ALGEBRA_TRACE_NORM_GALOIS) THEN
  ASM_SMT_TAC[RING_UNIT_IN_CARRIER; group_module_norm; ZMODULE; UNIT_GROUP_SUM; FINITE_GALOIS_GROUP;
    IN_GALOIS_GROUP; ring_automorphism; RING_UNIT_HOMOMORPHIC_IMAGE;
    RING_ISOMORPHISM_IMP_HOMOMORPHISM]);;

let QUOTIENT_GROUP_MONOMORPHIC_IMAGE_EXPLICIT = prove
 (`!(G:A group) (H:B group) f n.
        group_monomorphism (G,H) f /\ n normal_subgroup_of G
        ==> ?phi. group_isomorphism
                   (quotient_group G n,
                    quotient_group
                     (subgroup_generated H (group_image (G,H) f)) (IMAGE f n))
                   phi /\
                  !x. x IN group_carrier G
                      ==> phi(right_coset G n x) =
                          right_coset
                           (subgroup_generated H (group_image (G,H) f))
                           (IMAGE f n) (f x)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[GSYM GROUP_ISOMORPHISM_ONTO_IMAGE] THEN
  ABBREV_TAC `K = subgroup_generated H (group_image (G,H) (f:A->B))` THEN
  STRIP_TAC THEN
  FIRST_ASSUM(X_CHOOSE_TAC `g:B->A` o GEN_REWRITE_RULE I [group_isomorphism]) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP GROUP_ISOMORPHISM_IMP_EPIMORPHISM) THEN
  EXISTS_TAC `\X. right_coset K (IMAGE f n) ((f:A->B) (@x. x IN X))` THEN
  MP_TAC(ISPECL [`G:A group`; `K:B group`; `f:A->B`; `g:B->A`; `n:A->bool`;
                 `IMAGE (f:A->B) n`] QUOTIENT_GROUP_ISOMORPHISMS_INDUCED) THEN
  MP_TAC(ISPECL [`G:A group`; `K:B group`; `f:A->B`; `n:A->bool`;
                 `IMAGE (f:A->B) n`] QUOTIENT_GROUP_HOMOMORPHISM_INDUCED) THEN
  SUBGOAL_THEN
   `IMAGE (f:A->B) n normal_subgroup_of K /\
    IMAGE (g:B->A) (IMAGE f n) SUBSET n`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [ASM_MESON_TAC[NORMAL_SUBGROUP_OF_EPIMORPHIC_IMAGE];
      REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN
      ASM_MESON_TAC[group_isomorphisms; NORMAL_SUBGROUP_IMP_SUBGROUP;
                    SUBGROUP_OF_IMP_SUBSET; SUBSET]];
    ALL_TAC] THEN
  ASM_SIMP_TAC[SUBSET_REFL; GROUP_EPIMORPHISM_IMP_HOMOMORPHISM] THEN
  MESON_TAC[GROUP_ISOMORPHISMS_IMP_ISOMORPHISM]);;

let GALOIS_UNIT_TATE_COHOMOLOGY_0_EXPLICIT = prove
 (`!(k:A ring) (l:B ring) h.
        finite_extension (k,l) h /\ galois_extension (k,l) h
        ==> ?phi. group_isomorphism
                   (quotient_group (unit_group k) (norm_group (k,l) h),
                    FST(group_tate_cohomology_0 (galois_group(k,l) h)
                          (zmodule(unit_group l)) (\f x. f x)))
                   phi /\
                  !x. ring_unit k x
                      ==> phi(right_coset (unit_group k) (norm_group (k,l) h)
                                x) =
                          right_coset
                           (subgroup_generated (unit_group l)
                              (group_invariants (galois_group(k,l) h)
                                 (zmodule(unit_group l)) (\f x. f x)))
                           (group_image (unit_group l,unit_group l)
                              (group_module_norm (galois_group(k,l) h)
                                 (zmodule(unit_group l)) (\f x. f x)))
                           (h x)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `field(k:A ring) /\ field(l:B ring) /\ ring_monomorphism(k,l) (h:A->B)`
  STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[finite_extension; field_extension]; ALL_TAC] THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_MONOMORPHISM_IMP_HOMOMORPHISM) THEN
  REWRITE_TAC[group_tate_cohomology_0; module_on; quotient_module; ZMODULE] THEN
  SUBGOAL_THEN
   `group_invariants (galois_group(k,l) h)
      (zmodule(unit_group l)) (\f x. f x) =
    group_image (unit_group k,unit_group l) (h:A->B) /\
    group_image (unit_group l,unit_group l)
      (group_module_norm (galois_group(k,l) h)
        (zmodule(unit_group l)) (\f x. f x)) =
    IMAGE h (norm_group (k,l) h)`
  (CONJUNCTS_THEN SUBST1_TAC) THENL
   [CONJ_TAC THENL
     [ASM_SIMP_TAC[zmodule; group_image; GROUP_INVARIANTS_GALOIS_UNIT_GROUP] THEN
      AP_TERM_TAC THEN
      ASM_SIMP_TAC[UNIT_GROUP; EXTENSION; IN_ELIM_THM; IN_DELETE; FIELD_UNIT];
      REWRITE_TAC[norm_group; group_image; UNIT_GROUP; EXTENSION; IN_IMAGE;
                  IN_ELIM_THM] THEN
      ASM_SMT_TAC[GROUP_MODULE_NORM_GALOIS_UNIT_GROUP]];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`unit_group(k:A ring)`; `unit_group(l:B ring)`; `h:A->B`;
    `norm_group (k:A ring,l:B ring) h`]
    QUOTIENT_GROUP_MONOMORPHIC_IMAGE_EXPLICIT) THEN
  REWRITE_TAC[CONJUNCT1 UNIT_GROUP; IN_ELIM_THM] THEN
  DISCH_THEN MATCH_MP_TAC THEN
  ASM_SIMP_TAC[group_monomorphism; GROUP_HOMOMORPHISM_UNIT_GROUP] THEN
  CONJ_TAC THENL
   [REWRITE_TAC[UNIT_GROUP; IN_ELIM_THM] THEN
    ASM_SMT_TAC[ring_monomorphism; RING_UNIT_IN_CARRIER];
    ASM_SIMP_TAC[ABELIAN_GROUP_NORMAL_SUBGROUP; ABELIAN_UNIT_GROUP;
                 NORM_GROUP_SUBGROUP]]);;

let GALOIS_UNIT_TATE_COHOMOLOGY_0 = prove
 (`!(k:A ring) (l:B ring) h.
        finite_extension (k,l) h /\ galois_extension (k,l) h
        ==> FST(group_tate_cohomology_0 (galois_group(k,l) h)
                  (zmodule(unit_group l)) (\f x. f x)) isomorphic_group
            quotient_group (unit_group k) (norm_group (k,l) h)`,
  ASM_SMT_TAC[GALOIS_UNIT_TATE_COHOMOLOGY_0_EXPLICIT; ISOMORPHIC_GROUP_SYM; isomorphic_group]);;

(* ------------------------------------------------------------------------- *)
(* The image of a unit of k is an invariant unit of l                        *)
(* (GALOIS_UNIT_GROUP_INVARIANT), and for a generator s of a finite cyclic   *)
(* Galois group the class of the carry cocycle of s and a unit x of k lies   *)
(* in the relative Brauer group and has the order of x in k^x / N(l^x)       *)
(* (GALOIS_UNIT_CARRY_CLASS_ORDER): the periodicity isomorphism sends it to  *)
(* the class of x in the Tate group.                                         *)
(* ------------------------------------------------------------------------- *)

let GALOIS_UNIT_GROUP_INVARIANT = prove
 (`!(h:A->B) k l x.
        galois_extension (k,l) h /\ ring_unit k x
        ==> h x IN group_invariants (galois_group(k,l) h)
                     (zmodule(unit_group l)) (\f x. f x)`,
  ASM_SMT_TAC[zmodule; GROUP_INVARIANTS_GALOIS_UNIT_GROUP; FUN_IN_IMAGE; FIELD_UNIT;
    GALOIS_IMP_FIELD_EXTENSION; field_extension]);;

let GALOIS_UNIT_CARRY_CLASS_ORDER = prove
 (`!(h:A->B) k l s x.
        finite_extension (k,l) h /\ galois_extension (k,l) h /\
        s IN group_carrier(galois_group(k,l) h) /\
        subgroup_generated (galois_group(k,l) h) {s} = galois_group(k,l) h /\
        ring_unit k x
        ==> group_cohomology_class (galois_group(k,l) h)
              (zmodule(unit_group l)) (\f x. f x) 2
              (group_carry_cocycle (galois_group(k,l) h)
                 (zmodule(unit_group l)) s (h x)) IN
            group_carrier(relative_brauer_group (k,l) h) /\
            group_element_order (relative_brauer_group (k,l) h)
             (group_cohomology_class (galois_group(k,l) h)
               (zmodule(unit_group l)) (\f x. f x) 2
               (group_carry_cocycle (galois_group(k,l) h)
                  (zmodule(unit_group l)) s (h x))) =
            group_element_order
             (quotient_group (unit_group k) (norm_group (k,l) h))
             (right_coset (unit_group k) (norm_group (k,l) h) x)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[relative_brauer_group; galois_unit_cohomology] THEN
  MP_TAC(SPEC_ALL GALOIS_UNIT_GROUP_INVARIANT) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  ASSUME_TAC(SPEC_ALL GROUP_MODULE_ZMODULE_UNIT_GROUP) THEN
  SUBGOAL_THEN
   `FINITE(group_carrier(galois_group(k:A ring,l:B ring) h)) /\
    right_coset (unit_group k) (norm_group (k,l) h) x IN
    group_carrier(quotient_group (unit_group k) (norm_group (k,l) h))`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[FINITE_GALOIS_GROUP; QUOTIENT_GROUP; NORM_GROUP_SUBGROUP;
      ABELIAN_GROUP_NORMAL_SUBGROUP; ABELIAN_UNIT_GROUP; IN_ELIM_THM] THEN EXISTS_TAC `x:A` THEN
    ASM_REWRITE_TAC[UNIT_GROUP; IN_ELIM_THM];
    ALL_TAC] THEN
  ASM_SIMP_TAC[GROUP_COHOMOLOGY_CLASS_IN_CARRIER; GROUP_CARRY_COCYCLE] THEN
  MP_TAC(ISPECL
   [`integer_ring`; `galois_group(k:A ring,l:B ring) h`;
    `zmodule(unit_group(l:B ring))`; `\f x. (f:B->B) x`; `s:B->B`]
    GROUP_COHOMOLOGY_2_CYCLIC) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(ASSUME_TAC o MATCH_MP
   (ONCE_REWRITE_RULE[IMP_CONJ] GROUP_ELEMENT_ORDER_MONOMORPHIC_IMAGE) o
    MATCH_MP GROUP_ISOMORPHISM_IMP_MONOMORPHISM o
    MATCH_MP MODULE_ISOMORPHISM_IMP_GROUP_ISOMORPHISM) THEN
  ASM_SMT_TAC[GALOIS_UNIT_TATE_COHOMOLOGY_0_EXPLICIT; GROUP_ELEMENT_ORDER_MONOMORPHIC_IMAGE;
    GROUP_ISOMORPHISM_IMP_MONOMORPHISM;
    GROUP_PERIODICITY_MAP_CARRY; ZMODULE; GROUP_COHOMOLOGY_CLASS_IN_CARRIER; GROUP_CARRY_COCYCLE]);;

(* ------------------------------------------------------------------------- *)
(* A ring homomorphism is a homomorphism of the unit groups as Z-modules     *)
(* (RING_HOMOMORPHISM_UNIT_GROUP_MODULE). Transport along an isomorphism of  *)
(* the top field is continuous for the Krull topologies                      *)
(* (GALOIS_GROUP_TRANSPORT_CONTINUOUS), in both directions, so it is a       *)
(* homeomorphism (GALOIS_GROUP_TRANSPORT_HOMEOMORPHISMS).                    *)
(* ------------------------------------------------------------------------- *)

let RING_HOMOMORPHISM_UNIT_GROUP_MODULE = prove
 (`!r r' (f:A->B).
        ring_homomorphism(r,r') f
        ==> module_homomorphism integer_ring
             ((unit_group r,\n x. group_zpow (unit_group r) x n),
              (unit_group r',\n x. group_zpow (unit_group r') x n)) f`,
  ASM_SMT_TAC[GROUP_HOMOMORPHISM_UNIT_GROUP; module_homomorphism; GROUP_HOMOMORPHISM_ZPOW]);;

let GALOIS_GROUP_TRANSPORT_CONTINUOUS = prove
 (`!(h:A->B) (h':A->C) (f:B->C) f' k l l'.
        ring_isomorphisms(l,l') (f,f') /\
        (!x. x IN ring_carrier k ==> h x IN ring_carrier l /\ f(h x) = h' x)
        ==> continuous_map (krull_topology(k,l) h,krull_topology(k,l') h')
             (\s y. if y IN ring_carrier l' then f(s(f' y)) else y)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [ring_isomorphisms]) THEN
  SUBGOAL_THEN
   `(!s x. s IN group_carrier(galois_group(k:A ring,l:B ring) h) /\
           x IN ring_carrier l ==> s x IN ring_carrier l) /\
    (!x. x IN ring_carrier l ==> (f:B->C) x IN ring_carrier l') /\
    (!y. y IN ring_carrier l' ==> (f':C->B) y IN ring_carrier l)`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[IN_GALOIS_GROUP; PERMUTES_IN_IMAGE; RING_HOMOMORPHISM_IN_CARRIER];
    ALL_TAC] THEN
  REWRITE_TAC[krull_topology; CONTINUOUS_MAP_POINTWISE_TOPOLOGY;
              TOPSPACE_POINTWISE_TOPOLOGY] THEN
  CONJ_TAC THENL [ASM_MESON_TAC[GALOIS_GROUP_TRANSPORT]; ALL_TAC] THEN
  REPEAT GEN_TAC THEN
  ASM_CASES_TAC `(x:C) IN ring_carrier l'` THEN ASM_REWRITE_TAC[] THENL
   [ASM_CASES_TAC `(y:C) IN ring_carrier l'` THENL
     [SUBGOAL_THEN
       `{z | z IN group_carrier(galois_group(k:A ring,l:B ring) (h:A->B)) /\
             (f:B->C)(z((f':C->B) x)) = y} =
        {z | z IN group_carrier(galois_group(k:A ring,l:B ring) (h:A->B)) /\
             z(f' x) = f' y}`
      SUBST1_TAC THENL
       [ASM_SMT_TAC[]; REWRITE_TAC[OPEN_IN_POINTWISE_TOPOLOGY_POINT]];
      SUBGOAL_THEN
       `{z | z IN group_carrier(galois_group(k:A ring,l:B ring) (h:A->B)) /\
             (f:B->C)(z((f':C->B) x)) = y} = {}`
      SUBST1_TAC THENL [ASM_SMT_TAC[]; REWRITE_TAC[OPEN_IN_EMPTY]]];
    ASM_CASES_TAC `(x:C) = y` THEN
    ASM_REWRITE_TAC[EMPTY_GSPEC; OPEN_IN_EMPTY; SET_RULE `!s:K->bool. {z | z IN s} = s`] THEN
    MESON_TAC[OPEN_IN_TOPSPACE; TOPSPACE_POINTWISE_TOPOLOGY]]);;

let GALOIS_GROUP_TRANSPORT_HOMEOMORPHISMS = prove
 (`!(h:A->B) (h':A->C) (f:B->C) f' k l l'.
        ring_homomorphism(k,l) h /\ ring_isomorphisms(l,l') (f,f') /\
        (!x. x IN ring_carrier k ==> f(h x) = h' x)
        ==> group_isomorphisms (galois_group(k,l) h,galois_group(k,l') h')
             ((\s y. if y IN ring_carrier l' then (f:B->C)(s((f':C->B) y))
               else y),(\t x. if x IN ring_carrier l then
                    (f':C->B)(t((f:B->C) x)) else x)) /\
            continuous_map (krull_topology(k,l) h,krull_topology(k,l') h')
              (\s y. if y IN ring_carrier l' then (f:B->C)(s((f':C->B) y))
               else y) /\
            continuous_map (krull_topology(k,l') h',krull_topology(k,l) h)
              (\t x. if x IN ring_carrier l then (f':C->B)(t((f:B->C) x))
               else x) /\
            (!g x. g IN group_carrier(galois_group(k,l) h) /\ x IN
             ring_carrier l
                   ==> (\s y. if y IN ring_carrier l' then
                        (f:B->C)(s((f':C->B) y)) else y) g (f x) =
                     f(g x))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ASM_SIMP_TAC[GALOIS_GROUP_TRANSPORT_ISOMORPHISMS] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [ring_isomorphisms]) THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC GALOIS_GROUP_TRANSPORT_CONTINUOUS THEN
    ASM_MESON_TAC[RING_HOMOMORPHISM_IN_CARRIER];
    MATCH_MP_TAC GALOIS_GROUP_TRANSPORT_CONTINUOUS THEN
    ASM_MESON_TAC[RING_ISOMORPHISMS_SYM; RING_HOMOMORPHISM_IN_CARRIER];
    ASM_SIMP_TAC[RING_HOMOMORPHISM_IN_CARRIER]]);;

(* ------------------------------------------------------------------------- *)
(* A compatible pair induces a compatible pair on the levels G/U and G'/U'   *)
(* of the invariants (GROUP_QUOTIENT_COMPATIBLE_PAIR), and continuous        *)
(* inflation commutes with compatible maps                                   *)
(* (GROUP_CONTINUOUS_COMPATIBLE_COHOMOLOGY_MAP_INFLATION).                   *)
(* ------------------------------------------------------------------------- *)

let GROUP_QUOTIENT_COMPATIBLE_PAIR = prove
 (`!r G (M:B group#(A->B->B)) (act:K->B->B) G' (N:C group#(A->C->C))
     (act':L->C->C) U U' (p:L->K) (f:B->C) pbar.
        group_module r G M act /\ group_module r G' N act' /\
        group_homomorphism(G',G) p /\ module_homomorphism r (M,N) f /\
        (!g x. g IN group_carrier G' /\ x IN group_carrier(FST M)
               ==> f(act (p g) x) = act' g (f x)) /\
        U normal_subgroup_of G /\ U' normal_subgroup_of G' /\
        IMAGE p U' SUBSET U /\
        (!x. x IN group_carrier G'
             ==> pbar(right_coset G' U' x) = right_coset G U (p x))
        ==> module_homomorphism r
              ((subgroup_generated (FST M)
                 (group_invariants (subgroup_generated G U) M act),SND M),
               (subgroup_generated (FST N)
                 (group_invariants (subgroup_generated G' U') N act'),SND N))
              f /\
            (!g x. g IN group_carrier(quotient_group G' U') /\
                   x IN group_carrier(subgroup_generated (FST M)
                          (group_invariants (subgroup_generated G U) M act))
                   ==> f(group_quotient_action act (pbar g) x) =
                       group_quotient_action act' g (f x))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPEC_ALL GROUP_QUOTIENT_INFLATION_COMPATIBLE_ALT) THEN
  MP_TAC(ISPECL [`r:A ring`; `G':L group`; `N:C group#(A->C->C)`;
                 `act':L->C->C`; `U':L->bool`]
    GROUP_QUOTIENT_INFLATION_COMPATIBLE_ALT) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `G:K group`; `M:B group#(A->B->B)`;
                 `act:K->B->B`; `U:K->bool`]
    GROUP_INVARIANTS_SUBGROUP_GENERATED_CARRIER) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[NORMAL_SUBGROUP_IMP_SUBGROUP]; ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC) THEN
  MP_TAC(ISPECL [`r:A ring`; `G':L group`; `N:C group#(A->C->C)`;
                 `act':L->C->C`; `U':L->bool`]
    GROUP_INVARIANTS_SUBGROUP_GENERATED_CARRIER) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[NORMAL_SUBGROUP_IMP_SUBGROUP]; ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC) THEN
  SUBGOAL_THEN
   `!x. x IN group_carrier(FST(M:B group#(A->B->B))) /\
        (!g. g IN U ==> (act:K->B->B) g x = x)
        ==> (f:B->C) x IN group_carrier(FST(N:C group#(A->C->C))) /\
            (!g. g IN U' ==> (act':L->C->C) g (f x) = f x)`
  ASSUME_TAC THENL
   [X_GEN_TAC `x:B` THEN STRIP_TAC THEN CONJ_TAC THENL
     [ASM_SMT_TAC[MODULE_HOMOMORPHISM_IN_CARRIER]; ALL_TAC] THEN
    X_GEN_TAC `g:L` THEN DISCH_TAC THEN
    SUBGOAL_THEN `(p:L->K) g IN U` ASSUME_TAC THENL
     [UNDISCH_TAC `IMAGE (p:L->K) U' SUBSET U` THEN
      ASM_SIMP_TAC[SUBSET; FORALL_IN_IMAGE];
      ALL_TAC] THEN
    ASM_SMT_TAC[NORMAL_SUBGROUP_IMP_SUBGROUP; SUBGROUP_OF_IMP_SUBSET];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC (REWRITE_RULE[module_on] MODULE_HOMOMORPHISM_INTO_SUBMODULE) THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC (REWRITE_RULE[module_on] MODULE_HOMOMORPHISM_FROM_SUBMODULE) THEN
      ASM_REWRITE_TAC[];
      REWRITE_TAC[] THEN ASM_REWRITE_TAC[] THEN
      REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; IN_ELIM_THM] THEN ASM_SIMP_TAC[]];
    REWRITE_TAC[IMP_CONJ; RIGHT_FORALL_IMP_THM] THEN
    ASM_SIMP_TAC[QUOTIENT_GROUP; FORALL_IN_GSPEC] THEN
    ASM_SIMP_TAC[IN_ELIM_THM; GROUP_HOMOMORPHISM_IN_CARRIER]]);;

let GROUP_CONTINUOUS_COMPATIBLE_COHOMOLOGY_MAP_INFLATION = prove
 (`!r G (top:K topology) G' (top':L topology) (M:B group#(A->B->B))
     (act:K->B->B)
    (N:C group#(A->C->C)) (act':L->C->C) U U' (p:L->K) (f:B->C) pbar n w.
     profinite_group G top /\ profinite_group G' top' /\
     discrete_group_module r G top M act /\ discrete_group_module r G' top' N
         act' /\
     group_homomorphism(G',G) p /\ continuous_map(top',top) p /\
     module_homomorphism r (M,N) f /\
     (!g x. g IN group_carrier G' /\ x IN group_carrier(FST M)
            ==> f(act (p g) x) = act' g (f x)) /\
     U normal_subgroup_of G /\ open_in top U /\
     U' normal_subgroup_of G' /\ open_in top' U' /\ IMAGE p U' SUBSET U /\
     group_homomorphism(quotient_group G' U',quotient_group G U) pbar /\
     (!x. x IN group_carrier G' ==> pbar(right_coset G' U' x) = right_coset G
         U (p x)) /\
     w IN group_carrier(FST(group_cohomology (quotient_group G U)
            (subgroup_generated (FST M) (group_invariants (subgroup_generated
                G U) M act),SND M)
            (group_quotient_action act) n))
     ==> group_compatible_cohomology_map (quotient_group G' U')
              (subgroup_generated (FST N) (group_invariants
                  (subgroup_generated G' U') N act'),SND N)
              (group_quotient_action act') n pbar f w IN
         group_carrier(FST(group_cohomology (quotient_group G' U')
              (subgroup_generated (FST N) (group_invariants
                  (subgroup_generated G' U') N act'),SND N)
              (group_quotient_action act') n)) /\
         group_continuous_compatible_cohomology_map G' top' N act' n p f
           (group_continuous_inflation G top U M act n w) =
         group_continuous_inflation G' top' U' N act' n
           (group_compatible_cohomology_map (quotient_group G' U')
              (subgroup_generated (FST N) (group_invariants
                  (subgroup_generated G' U') N act'),SND N)
              (group_quotient_action act') n pbar f w)`,
  REPEAT GEN_TAC THEN
  ABBREV_TAC `MU = subgroup_generated (FST(M:B group#(A->B->B)))
                    (group_invariants (subgroup_generated (G:K group) U) M (act:K->B->B))` THEN
  ABBREV_TAC `NU = subgroup_generated (FST(N:C group#(A->C->C)))
                    (group_invariants (subgroup_generated (G':L group) U') N (act':L->C->C))` THEN
  STRIP_TAC THEN
  SUBGOAL_THEN
   `group_module (r:A ring) (G:K group) (M:B group#(A->B->B)) (act:K->B->B) /\
    group_module r (G':L group) (N:C group#(A->C->C)) (act':L->C->C) /\
    (!y. y IN group_carrier G' ==> (p:L->K) y IN group_carrier G)`
  STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[discrete_group_module; GROUP_HOMOMORPHISM_IN_CARRIER]; ALL_TAC] THEN
  MP_TAC(SPEC_ALL GROUP_QUOTIENT_INFLATION_COMPATIBLE_ALT) THEN
  MP_TAC(ISPECL [`r:A ring`; `G':L group`; `N:C group#(A->C->C)`; `act':L->C->C`; `U':L->bool`]
    GROUP_QUOTIENT_INFLATION_COMPATIBLE_ALT) THEN
  MP_TAC(SPEC_ALL GROUP_QUOTIENT_COMPATIBLE_PAIR) THEN
  ASM_REWRITE_TAC[] THEN REPEAT(DISCH_THEN STRIP_ASSUME_TAC) THEN
  FIRST_X_ASSUM(MP_TAC o check (free_in `w:((num->K->bool)->B)->bool` o concl)) THEN
  SPEC_TAC(`w:((num->K->bool)->B)->bool`,`w:((num->K->bool)->B)->bool`) THEN
  ASM_SIMP_TAC[FORALL_IN_GROUP_COHOMOLOGY] THEN
  X_GEN_TAC `c:(num->K->bool)->B` THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `group_compatible_cochain_map (quotient_group G' U') n
      (pbar:(L->bool)->(K->bool)) (f:B->C) (c:(num->K->bool)->B) IN
    group_cocycles (quotient_group G' U') (NU,SND(N:C group#(A->C->C)))
      (group_quotient_action (act':L->C->C)) n`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[GROUP_COMPATIBLE_COCHAIN_MAP_COCYCLES];
    ALL_TAC] THEN
  ASM_SIMP_TAC[GROUP_COMPATIBLE_COHOMOLOGY_MAP; GROUP_COHOMOLOGY_CLASS_IN_CARRIER] THEN
  REWRITE_TAC[GROUP_COHOMOLOGY_CLASS_ALT] THEN
  MP_TAC(SPEC_ALL GROUP_CONTINUOUS_INFLATION) THEN
  MP_TAC(ISPECL
   [`r:A ring`; `G':L group`; `top':L topology`; `N:C group#(A->C->C)`;
    `act':L->C->C`; `U':L->bool`; `n:num`] GROUP_CONTINUOUS_INFLATION) THEN
  MP_TAC(SPEC_ALL GROUP_CONTINUOUS_COMPATIBLE_COHOMOLOGY_MAP) THEN
  ASM_REWRITE_TAC[] THEN REPEAT(DISCH_THEN(ASSUME_TAC o CONJUNCT2)) THEN
  ASM_SIMP_TAC[GROUP_CONTINUOUS_INFLATION_COCYCLES] THEN
  AP_TERM_TAC THEN
  REWRITE_TAC[group_compatible_cochain_map; FUN_EQ_THM; RESTRICTION] THEN
  X_GEN_TAC `t:num->L` THEN COND_CASES_TAC THEN REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `(p:L->K) o t IN group_tuples G n /\
    right_coset G' (U':L->bool) o t IN group_tuples (quotient_group G' U') n`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `(t:num->L) IN group_tuples G' n` THEN
    ASM_SIMP_TAC[group_tuples; IN_ELIM_THM; o_THM; QUOTIENT_GROUP] THEN
    REPEAT STRIP_TAC THEN EXISTS_TAC `(t:num->L) i` THEN ASM_SIMP_TAC[];
    ASM_REWRITE_TAC[]] THEN
  AP_TERM_TAC THEN
  UNDISCH_TAC
   `(c:(num->K->bool)->B) IN group_cocycles (quotient_group G U)
      (MU,SND(M:B group#(A->B->B))) (group_quotient_action (act:K->B->B)) n` THEN
  REWRITE_TAC[group_cocycles; group_kernel; IN_ELIM_THM] THEN
  DISCH_THEN(MP_TAC o CONJUNCT1) THEN
  REWRITE_TAC[IN_GROUP_COCHAINS] THEN
  DISCH_THEN(MATCH_MP_TAC o CONJUNCT2 o CONJUNCT2) THEN
  X_GEN_TAC `i:num` THEN DISCH_TAC THEN REWRITE_TAC[o_THM] THEN
  CONV_TAC SYM_CONV THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
  UNDISCH_TAC `(t:num->L) IN group_tuples G' n` THEN
  ASM_SIMP_TAC[group_tuples; IN_ELIM_THM]);;

(* ------------------------------------------------------------------------- *)
(* At a finite Galois level the transport along an isomorphism of the top    *)
(* fields is an isomorphism of Galois groups                                 *)
(* (FINITE_GALOIS_SUBFIELD_TRANSPORT_ISOMORPHISMS) and a compatible pair     *)
(* (GALOIS_UNIT_COMPATIBLE_PAIR), so the induced map of the Galois           *)
(* cohomology of units is a module homomorphism                              *)
(* (GALOIS_UNIT_COHOMOLOGY_TRANSPORT).                                       *)
(* ------------------------------------------------------------------------- *)

let FINITE_GALOIS_SUBFIELD_TRANSPORT_ISOMORPHISMS = prove
 (`!(k:A ring) (c:B ring) (c':C ring) j h h' e.
        galois_extension(k,c) j /\ ring_isomorphisms(c,c') (h,h') /\
        e IN finite_galois_subfields (k,c) j
        ==> IMAGE h e IN finite_galois_subfields (k,c') (h o j) /\
            ring_carrier(subfield_generated c e) = e /\
            ring_carrier(subfield_generated c' (IMAGE h e)) = IMAGE h e /\
            ring_isomorphisms (subfield_generated c e,
                               subfield_generated c' (IMAGE h e)) (h,h') /\
            group_isomorphisms
             (galois_group(k,subfield_generated c e) j,
              galois_group(k,subfield_generated c' (IMAGE h e)) (h o j))
             ((\s y. if y IN IMAGE h e then h(s(h' y)) else y),
              (\t x. if x IN e then h'(t(h x)) else x))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `field(c:B ring)` ASSUME_TAC THENL
   [ASM_MESON_TAC[GALOIS_IMP_FIELD_EXTENSION; field_extension]; ALL_TAC] THEN
  MP_TAC(SPEC_ALL FINITE_GALOIS_SUBFIELDS_TRANSPORT) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `(e:B->bool) subfield_of c /\
                IMAGE (h:B->C) e subfield_of c'` STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[IN_FINITE_GALOIS_SUBFIELDS]; ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_carrier(subfield_generated (c:B ring) e) = e /\
    ring_carrier(subfield_generated (c':C ring) (IMAGE (h:B->C) e)) =
    IMAGE h e`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[CARRIER_SUBFIELD_GENERATED_SUBFIELD]; ASM_REWRITE_TAC[]] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [ring_isomorphisms]) THEN
  SUBGOAL_THEN
   `ring_isomorphisms (subfield_generated (c:B ring) e,
                       subfield_generated (c':C ring) (IMAGE (h:B->C) e))
                      (h,h')`
  ASSUME_TAC THENL
   [ONCE_REWRITE_TAC[GSYM SUBRING_GENERATED_BY_SUBFIELD_GENERATED] THEN
    MATCH_MP_TAC RING_ISOMORPHISMS_BETWEEN_SUBRINGS THEN
    ASM_REWRITE_TAC[SUBSET_REFL] THEN
    REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN ASM_SMT_TAC[SUBFIELD_OF_IMP_SUBSET];
    ASM_REWRITE_TAC[]] THEN
  SUBGOAL_THEN `ring_homomorphism(k:A ring,subfield_generated (c:B ring) e) j`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[IN_FINITE_GALOIS_SUBFIELDS; finite_extension;
                  field_extension; RING_MONOMORPHISM_IMP_HOMOMORPHISM];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`j:A->B`; `(h:B->C) o (j:A->B)`; `h:B->C`; `h':C->B`;
                 `k:A ring`; `subfield_generated (c:B ring) e`;
                 `subfield_generated (c':C ring) (IMAGE (h:B->C) e)`]
    GALOIS_GROUP_TRANSPORT_ISOMORPHISMS) THEN
  ASM_REWRITE_TAC[o_THM]);;

let GALOIS_UNIT_COMPATIBLE_PAIR = prove
 (`!(k:A ring) (c:B ring) (c':C ring) j h h' e.
        galois_extension(k,c) j /\ ring_isomorphisms(c,c') (h,h') /\
        e IN finite_galois_subfields (k,c) j
        ==> group_module integer_ring
              (galois_group(k,subfield_generated c e) j)
              (zmodule(unit_group(subfield_generated c e))) (\f x. f x) /\
            group_module integer_ring
              (galois_group(k,subfield_generated c' (IMAGE h e)) (h o j))
              (zmodule(unit_group(subfield_generated c' (IMAGE h e))))
              (\f x. f x) /\
            group_homomorphism
              (galois_group(k,subfield_generated c' (IMAGE h e)) (h o j),
               galois_group(k,subfield_generated c e) j)
              (\s x. if x IN e then h'(s(h x)) else x) /\
            module_homomorphism integer_ring
              (zmodule(unit_group(subfield_generated c e)),
               zmodule(unit_group(subfield_generated c' (IMAGE h e)))) h /\
            (!g x. g IN group_carrier
                         (galois_group(k,subfield_generated c' (IMAGE h e))
                            (h o j)) /\
                   x IN group_carrier(unit_group(subfield_generated c e))
                   ==> h(if x IN e then h'(g(h x)) else x) = g(h x))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPEC_ALL FINITE_GALOIS_SUBFIELD_TRANSPORT_ISOMORPHISMS) THEN
  ASM_REWRITE_TAC[group_isomorphisms; GROUP_MODULE_ZMODULE_UNIT_GROUP] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [ring_isomorphisms] o
    check (fun th -> not(concl th = `ring_isomorphisms(c:B ring,c':C ring)
                                      (h,h')`))) THEN
  ASM_SIMP_TAC[zmodule; RING_HOMOMORPHISM_UNIT_GROUP_MODULE] THEN
  REWRITE_TAC[UNIT_GROUP; GALOIS_GROUP; IN_ELIM_THM; ring_unit] THEN
  ASM_SMT_TAC[PERMUTES_IN_IMAGE; RING_HOMOMORPHISM_IN_CARRIER]);;

let GALOIS_UNIT_COHOMOLOGY_TRANSPORT = prove
 (`!(k:A ring) (c:B ring) (c':C ring) j h h' e n.
        galois_extension(k,c) j /\ ring_isomorphisms(c,c') (h,h') /\
        e IN finite_galois_subfields (k,c) j
        ==> module_homomorphism integer_ring
             (group_cohomology (galois_group(k,subfield_generated c e) j)
                (zmodule(unit_group(subfield_generated c e))) (\f x. f x) n,
              group_cohomology
                (galois_group(k,subfield_generated c' (IMAGE h e)) (h o j))
                (zmodule(unit_group(subfield_generated c' (IMAGE h e))))
                (\f x. f x) n)
             (group_compatible_cohomology_map
                (galois_group(k,subfield_generated c' (IMAGE h e)) (h o j))
                (zmodule(unit_group(subfield_generated c' (IMAGE h e))))
                (\f x. f x) n
                (\s x. if x IN e then h'(s(h x)) else x) h)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP GALOIS_UNIT_COMPATIBLE_PAIR) THEN
  ASM_SMT_TAC[GROUP_COMPATIBLE_COHOMOLOGY_MAP; ZMODULE]);;

(* ------------------------------------------------------------------------- *)
(* The transport along an isomorphism h : c -> c' of the top field, with     *)
(* inverse h': the Galois groups with their Krull topologies and the units   *)
(* form a compatible pair, and the fixing groups of a finite Galois subfield *)
(* e and of its image correspond.                                            *)
(* ------------------------------------------------------------------------- *)

let GALOIS_UNIT_TRANSPORT_COMPATIBLE_PAIR = prove
 (`!(k:A ring) (c:B ring) (c':C ring) j h h' e.
        galois_extension(k,c) j /\ ring_isomorphisms(c,c') (h,h') /\
        e IN finite_galois_subfields (k,c) j
        ==> galois_extension(k,c') (h o j) /\
            IMAGE h e IN finite_galois_subfields (k,c') (h o j) /\
            group_isomorphisms
             (galois_group(k,c) j,galois_group(k,c') (h o j))
             ((\s y. if y IN ring_carrier c' then h(s(h' y)) else y),
              (\t x. if x IN ring_carrier c then h'(t(h x)) else x)) /\
            continuous_map
             (krull_topology(k,c') (h o j),krull_topology(k,c) j)
             (\t x. if x IN ring_carrier c then h'(t(h x)) else x) /\
            module_homomorphism integer_ring
             (zmodule(unit_group c),zmodule(unit_group c')) h /\
            (!g x. g IN group_carrier(galois_group(k,c') (h o j)) /\
                   x IN group_carrier(unit_group c)
                   ==> h(if x IN ring_carrier c then h'(g(h x)) else x) =
                       g(h x)) /\
            IMAGE (\t x. if x IN ring_carrier c then h'(t(h x)) else x)
                  (group_carrier
                    (galois_group(subfield_generated c' (IMAGE h e),c') I))
            SUBSET group_carrier(galois_group(subfield_generated c e,c) I) /\
            IMAGE (\s y. if y IN ring_carrier c' then h(s(h' y)) else y)
                  (group_carrier(galois_group(subfield_generated c e,c) I))
            SUBSET group_carrier
                    (galois_group(subfield_generated c' (IMAGE h e),c') I)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `field(c:B ring) /\ ring_homomorphism(k:A ring,c) j /\
    ring_homomorphism(c,c':C ring) h`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[GALOIS_IMP_FIELD_EXTENSION; field_extension;
                RING_MONOMORPHISM_IMP_HOMOMORPHISM; ring_isomorphisms];
    ALL_TAC] THEN
  MP_TAC(SPEC_ALL FINITE_GALOIS_SUBFIELD_TRANSPORT_ISOMORPHISMS) THEN
  MP_TAC(ISPECL [`j:A->B`; `(h:B->C) o (j:A->B)`; `h:B->C`; `h':C->B`;
                 `k:A ring`; `c:B ring`; `c':C ring`]
    GALOIS_GROUP_TRANSPORT_HOMEOMORPHISMS) THEN
  ASM_REWRITE_TAC[o_THM] THEN REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[] THENL
   [ASM_SMT_TAC[GALOIS_EXTENSION_HOMOMORPHIC_IMAGE; isomorphic_ring;
     RING_ISOMORPHISMS_IMP_ISOMORPHISM; ISOMORPHIC_RING_FIELDNESS; RING_ISOMORPHISM_IMP_EPIMORPHISM;
     ring_epimorphism; SUBFIELD_GENERATED_RING_CARRIER];
    ASM_SIMP_TAC[zmodule; RING_HOMOMORPHISM_UNIT_GROUP_MODULE];
    UNDISCH_TAC `(g:C->C) IN group_carrier(galois_group(k:A ring,c':C ring)
                                             ((h:B->C) o j))` THEN
    UNDISCH_TAC `(x:B) IN group_carrier(unit_group c)` THEN
    REWRITE_TAC[UNIT_GROUP; GALOIS_GROUP; IN_ELIM_THM; ring_unit] THEN
    ASM_SMT_TAC[ring_isomorphisms; PERMUTES_IN_IMAGE; RING_HOMOMORPHISM_IN_CARRIER];
    ALL_TAC; ALL_TAC] THEN
  MP_TAC(ISPECL [`I:B->B`; `h:B->C`; `h:B->C`; `h':C->B`;
                 `subfield_generated (c:B ring) e`; `c:B ring`; `c':C ring`]
    GALOIS_GROUP_TRANSPORT_ISOMORPHISMS) THEN
  ASM_REWRITE_TAC[RING_HOMOMORPHISM_SUBFIELD_INCLUSION; I_THM] THEN
  MP_TAC(ISPECL [`h:B->C`; `I:C->C`; `subfield_generated (c:B ring) e`;
                 `subfield_generated (c':C ring) (IMAGE (h:B->C) e)`;
                 `c':C ring`] GALOIS_GROUP_EQ_IMAGE) THEN
  ASM_SMT_TAC[IMAGE_I; group_isomorphisms; group_homomorphism]);;

(* ------------------------------------------------------------------------- *)
(* At a finite Galois level the transport preserves norms                    *)
(* (ALGEBRA_NORM_TRANSPORT) and norm groups (NORM_GROUP_TRANSPORT).          *)
(* ------------------------------------------------------------------------- *)

let ALGEBRA_NORM_TRANSPORT = prove
 (`!(k:A ring) (c:B ring) (c':C ring) j h h' e y.
        galois_extension(k,c) j /\ ring_isomorphisms(c,c') (h,h') /\
        e IN finite_galois_subfields (k,c) j /\ y IN e
        ==> algebra_norm(k,subfield_generated c' (IMAGE h e)) (h o j) (h y) =
            algebra_norm(k,subfield_generated c e) j y`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPEC_ALL FINITE_GALOIS_SUBFIELD_TRANSPORT_ISOMORPHISMS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I
    [IN_FINITE_GALOIS_SUBFIELDS] o
    check (fun th -> concl th =
      `IMAGE (h:B->C) e IN finite_galois_subfields (k:A ring,c') (h o j)`))
        THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I
    [IN_FINITE_GALOIS_SUBFIELDS] o
    check (fun th -> concl th =
      `(e:B->bool) IN finite_galois_subfields (k:A ring,c) j`)) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [ring_isomorphisms] o
    check (fun th -> concl th = `ring_isomorphisms(c:B ring,c':C ring)
      (h,h')`)) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [ring_isomorphisms] o
    check (fun th -> concl th = `ring_isomorphisms
      (subfield_generated (c:B ring) e,
       subfield_generated (c':C ring) (IMAGE (h:B->C) e)) (h,h')`)) THEN
  SUBGOAL_THEN
   `(h:B->C)((j:A->B)(algebra_norm(k,subfield_generated c' (IMAGE h e))
                         (h o j) (h y))) =
    h(j(algebra_norm(k,subfield_generated c e) j y))`
  MP_TAC THENL
   [ALL_TAC;
    ASM_SMT_TAC[ALGEBRA_TRACE_NORM_IN_CARRIER; RING_HOMOMORPHISM_IN_CARRIER;
      ring_monomorphism; GALOIS_IMP_FIELD_EXTENSION; field_extension]] THEN
  MP_TAC(ISPECL [`(h:B->C) o (j:A->B)`; `k:A ring`;
                 `subfield_generated c' (IMAGE (h:B->C) e)`; `(h:B->C) y`]
    ALGEBRA_TRACE_NORM_GALOIS) THEN
  MP_TAC(ISPECL [`j:A->B`; `k:A ring`; `subfield_generated c (e:B->bool)`;
                 `y:B`] ALGEBRA_TRACE_NORM_GALOIS) THEN
  ASM_SIMP_TAC[FUN_IN_IMAGE] THEN
  DISCH_THEN(SUBST1_TAC o CONJUNCT1) THEN
  DISCH_THEN(SUBST1_TAC o REWRITE_RULE[o_THM] o CONJUNCT1) THEN
  FIRST_ASSUM(MP_TAC o ISPECL
   [`\s:B->B. s y`;
    `group_carrier(galois_group(k:A ring,subfield_generated c (e:B->bool))
      j)`] o
    MATCH_MP RING_HOMOMORPHISM_PRODUCT o
    check (fun th -> concl th =
      `ring_homomorphism (subfield_generated (c:B ring) e,
                          subfield_generated (c':C ring) (IMAGE (h:B->C) e))
                            h`)) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[FINITE_GALOIS_GROUP; GALOIS_GROUP; IN_ELIM_THM; PERMUTES_IN_IMAGE];
    DISCH_THEN SUBST1_TAC] THEN
  ASM_SMT_TAC[GROUP_ISOMORPHISMS_IMP_ISOMORPHISM; GROUP_ISOMORPHISM; RING_PRODUCT_IMAGE;
    RING_PRODUCT_EQ; o_THM; FUN_IN_IMAGE]);;

let NORM_GROUP_TRANSPORT = prove
 (`!(k:A ring) (c:B ring) (c':C ring) j h h' e.
        galois_extension(k,c) j /\ ring_isomorphisms(c,c') (h,h') /\
        e IN finite_galois_subfields (k,c) j
        ==> norm_group (k,subfield_generated c' (IMAGE h e)) (h o j) =
            norm_group (k,subfield_generated c e) j`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPEC_ALL FINITE_GALOIS_SUBFIELD_TRANSPORT_ISOMORPHISMS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [ring_isomorphisms] o
    check (fun th -> concl th = `ring_isomorphisms
      (subfield_generated (c:B ring) e,
       subfield_generated (c':C ring) (IMAGE (h:B->C) e)) (h,h')`)) THEN
  SUBGOAL_THEN
   `(!w. ring_unit (subfield_generated (c:B ring) e) w
         ==> ring_unit (subfield_generated (c':C ring) (IMAGE (h:B->C) e))
                       (h w)) /\
    (!w. ring_unit (subfield_generated (c':C ring) (IMAGE (h:B->C) e)) w
         ==> ring_unit (subfield_generated (c:B ring) e) ((h':C->B) w))`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[FIELD_UNIT; RING_HOMOMORPHISM_0; RING_HOMOMORPHISM_IN_CARRIER;
      IN_FINITE_GALOIS_SUBFIELDS; GALOIS_IMP_FIELD_EXTENSION; field_extension];
    ALL_TAC] THEN
  REWRITE_TAC[norm_group; EXTENSION; IN_ELIM_THM] THEN ASM_SMT_TAC[ring_unit;
    ALGEBRA_NORM_TRANSPORT]);;
