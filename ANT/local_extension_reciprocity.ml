(* ========================================================================= *)
(* The Artin map of a finite Galois extension of a local field.              *)
(*                                                                           *)
(* For a finite Galois extension l of a local field k of characteristic      *)
(* zero, given through a map i : k -> l and not inside an algebraic closure, *)
(* local_extension_artin_map (k,l) i is the reciprocity map of the           *)
(* fundamental class of the extension (local_extension_fundamental_class,    *)
(* ANT/local_extension_class.ml) in the classical direction: it maps k^x     *)
(* onto the abelianization of Gal(l/k) with kernel the norm group and is     *)
(* given by the Tate-Nakayama formula (LOCAL_EXTENSION_ARTIN_MAP); every     *)
(* element s of the Galois group is the Artin element of an x for which i x  *)
(* is the column product at s of a given cocycle of the fundamental class    *)
(* (LOCAL_EXTENSION_ARTIN_MAP_REPRESENTATIVE).                               *)
(*                                                                           *)
(* For a cyclic extension with generator s the class of the carry cocycle    *)
(* of (s, i x) is a homomorphism in x with kernel the norm group, and the    *)
(* fundamental class is the carry class of an x whose Artin element is s:    *)
(* so if the carry class of (s, i b) is the m-th power of the fundamental    *)
(* class then the Artin element of b is s^m                                  *)
(* (LOCAL_EXTENSION_ARTIN_MAP_CARRY).                                        *)
(*                                                                           *)
(* In an algebraic closure c of l through ph it is the Artin map of the      *)
(* image of l (local_artin_map, ANT/local_reciprocity.ml), read through the  *)
(* transport s |-> ph o s o ph' of the Galois group                          *)
(* (LOCAL_EXTENSION_ARTIN_MAP_EMBEDDED): the transport of a cocycle of the   *)
(* fundamental class is a cocycle of the fundamental class of the image with *)
(* the image column products (LOCAL_EXTENSION_ARTIN_MAP_EMBEDDED_COCYCLE),   *)
(* and two homomorphisms with the same kernel that agree on representatives  *)
(* of all values have the same fibres.                                       *)
(*                                                                           *)
(* Hence the theorems on the Artin map of a subfield of a closure hold for   *)
(* an extension: the uniqueness of the Artin map of an abelian extension     *)
(* (LOCAL_EXTENSION_ARTIN_MAP_UNIQUE, from LOCAL_ARTIN_MAP_UNIQUE; the       *)
(* fields between k and l correspond to the fields between k and the image,  *)
(* with the same norm groups) and the tower rule: for l inside l' the Artin  *)
(* element at l is the restriction of the Artin element at l'                *)
(* (LOCAL_EXTENSION_ARTIN_MAP_TOWER, from LOCAL_ARTIN_MAP_TOWER).            *)
(* ========================================================================= *)

needs "ANT/local_reciprocity_unique.ml";;
needs "ANT/local_extension_class.ml";;

let local_extension_reciprocity_saved_interface = !the_interface;;
prioritize_int();;
prioritize_real();;
prioritize_num();;

(* ------------------------------------------------------------------------- *)
(* The definition: the map of local_artin_map with the fundamental class of  *)
(* the extension.                                                            *)
(* ------------------------------------------------------------------------- *)

let local_extension_artin_map = new_definition
 `local_extension_artin_map (k:A ring,l:B ring) (i:A->B) =
    @phi. group_epimorphism
            (unit_group k,abelianization(galois_group(k,l) i)) phi /\
          group_kernel
            (unit_group k,abelianization(galois_group(k,l) i)) phi =
          norm_group (k,l) i /\
          !f s x. f IN local_extension_fundamental_class (k,l) i /\
                  s IN group_carrier(galois_group(k,l) i) /\
                  ring_unit k x /\
                  group_sum (unit_group l)
                    (group_carrier(galois_group(k,l) i))
                    (\t. f (\n. if n = 0 then t else s)) = i x
                  ==> phi x =
                      right_coset (galois_group(k,l) i)
                        (derived_subgroup(galois_group(k,l) i)) s`;;

(* ------------------------------------------------------------------------- *)
(* The Artin map of a finite Galois extension l of a local field k of        *)
(* characteristic zero, through a map i : k -> l: the reciprocity map of the *)
(* fundamental class of the extension in the classical direction.            *)
(* ------------------------------------------------------------------------- *)

let LOCAL_EXTENSION_ARTIN_MAP = prove
 (`!(k:A ring) (l:B ring) i.
        local_field k /\ ring_char k = 0 /\
        finite_extension (k,l) i /\ galois_extension (k,l) i
        ==> group_epimorphism
              (unit_group k,abelianization(galois_group(k,l) i))
              (local_extension_artin_map (k,l) i) /\
            group_kernel
              (unit_group k,abelianization(galois_group(k,l) i))
              (local_extension_artin_map (k,l) i) =
            norm_group (k,l) i /\
            !f s x. f IN local_extension_fundamental_class (k,l) i /\
                    s IN group_carrier(galois_group(k,l) i) /\
                    ring_unit k x /\
                    group_sum (unit_group l)
                      (group_carrier(galois_group(k,l) i))
                      (\t. f (\n. if n = 0 then t else s)) = i x
                    ==> local_extension_artin_map (k,l) i x =
                        right_coset (galois_group(k,l) i)
                          (derived_subgroup(galois_group(k,l) i)) s`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[local_extension_artin_map] THEN
  ASM_SMT_TAC[LOCAL_RECIPROCITY_ARTIN; LOCAL_EXTENSION_FUNDAMENTAL_CLASS]);;

(* ------------------------------------------------------------------------- *)
(* Two homomorphisms with the same kernel have the same fibres, and the norm *)
(* group of a finite Galois extension does not change under an isomorphism   *)
(* of the top field.                                                         *)
(* ------------------------------------------------------------------------- *)

let GROUP_HOMOMORPHISMS_SAME_KERNEL_EQ = prove
 (`!(G:A group) (H1:B group) (H2:C group) f1 f2 x y.
        group_homomorphism (G,H1) f1 /\ group_homomorphism (G,H2) f2 /\
        group_kernel (G,H1) f1 = group_kernel (G,H2) f2 /\
        x IN group_carrier G /\ y IN group_carrier G /\ f1 x = f1 y
        ==> f2 x = f2 y`,
  REPEAT STRIP_TAC THEN
  MATCH_MP_TAC(ISPECL [`G:A group`; `H1:B group`; `H2:C group`; `f1:A->B`]
    GROUP_HOMOMORPHISMS_KERNEL_IMP_EQ) THEN
  FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [EXTENSION]) THEN
  ASM_REWRITE_TAC[group_kernel; IN_ELIM_THM] THEN MESON_TAC[]);;

let NORM_GROUP_RING_ISOMORPHISMS = prove
 (`!(k:A ring) (l:B ring) (m:C ring) i ph ph'.
        finite_extension (k,l) i /\ galois_extension (k,l) i /\
        ring_isomorphisms (l,m) (ph,ph')
        ==> norm_group (k,m) (ph o i) = norm_group (k,l) i`,
  ASM_SMT_TAC[FINITE_IMP_FIELD_EXTENSION; field_extension;
    RING_MONOMORPHISM_IMP_HOMOMORPHISM; NORM_GROUP_TRANSPORT;
    IN_FINITE_GALOIS_SUBFIELDS; CARRIER_SUBFIELD_OF;
    SUBFIELD_GENERATED_RING_CARRIER; RING_ISOMORPHISM;
    RING_ISOMORPHISMS_ISOMORPHISM; ring_homomorphism]);;

(* ------------------------------------------------------------------------- *)
(* Every element of the Galois group is the Artin element of some x, with    *)
(* i x the column product at s of any given cocycle of the fundamental class.*)
(* ------------------------------------------------------------------------- *)

let LOCAL_EXTENSION_ARTIN_MAP_REPRESENTATIVE = prove
 (`!(k:A ring) (l:B ring) i f s.
        local_field k /\ ring_char k = 0 /\
        finite_extension (k,l) i /\ galois_extension (k,l) i /\
        f IN local_extension_fundamental_class (k,l) i /\
        s IN group_carrier(galois_group(k,l) i)
        ==> ?x. ring_unit k x /\
                group_sum (unit_group l) (group_carrier(galois_group(k,l) i))
                  (\t. f (\n. if n = 0 then t else s)) = i x /\
                local_extension_artin_map (k,l) i x =
                right_coset (galois_group(k,l) i)
                  (derived_subgroup(galois_group(k,l) i)) s`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPEC_ALL LOCAL_EXTENSION_FUNDAMENTAL_CLASS) THEN
  ASM_SIMP_TAC[] THEN
  DISCH_THEN(MP_TAC o CONJUNCT1) THEN
  REWRITE_TAC[relative_brauer_group; galois_unit_cohomology] THEN
  DISCH_TAC THEN
  MP_TAC(ISPECL [`integer_ring`; `galois_group(k:A ring,l:B ring) i`;
                 `zmodule(unit_group(l:B ring))`; `\(f:B->B) (x:B). f x`; `2`;
                 `local_extension_fundamental_class (k:A ring,l:B ring) i`;
                 `f:(num->B->B)->B`] GROUP_COHOMOLOGY_CLASS_MEMBER) THEN
  ASM_SIMP_TAC[GROUP_MODULE_ZMODULE_UNIT_GROUP] THEN
  DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  MP_TAC(ISPECL [`integer_ring`; `galois_group(k:A ring,l:B ring) i`;
                 `zmodule(unit_group(l:B ring))`; `\(f:B->B) (x:B). f x`;
                 `f:(num->B->B)->B`; `s:B->B`]
    GROUP_COCYCLE_2_SUM_INVARIANT) THEN
  ASM_SMT_TAC[GROUP_MODULE_ZMODULE_UNIT_GROUP; FINITE_GALOIS_GROUP; zmodule;
    GROUP_INVARIANTS_GALOIS_UNIT_GROUP; IN_IMAGE; FIELD_UNIT;
    LOCAL_EXTENSION_ARTIN_MAP; finite_extension; field_extension]);;

(* ------------------------------------------------------------------------- *)
(* The Artin element from the carry class of a generator: for a cyclic       *)
(* extension with generator s, if the carry class of (s, i b) is the m-th    *)
(* power of the fundamental class then the Artin element of b is s^m. The    *)
(* class of the carry cocycle of (s, i x) is a homomorphism in x with kernel *)
(* the norm group, and the fundamental class is the carry class of an x      *)
(* whose Artin element is s.                                                 *)
(* ------------------------------------------------------------------------- *)

let LOCAL_EXTENSION_ARTIN_MAP_CARRY = prove
 (`!(k:A ring) (l:B ring) i s b m.
        local_field k /\ ring_char k = 0 /\
        finite_extension (k,l) i /\ galois_extension (k,l) i /\
        s IN group_carrier(galois_group(k,l) i) /\
        subgroup_generated (galois_group(k,l) i) {s} = galois_group(k,l) i /\
        ring_unit k b /\
        group_cohomology_class (galois_group(k,l) i)
          (zmodule(unit_group l)) (\f x. f x) 2
          (group_carry_cocycle (galois_group(k,l) i)
            (zmodule(unit_group l)) s (i b)) =
        group_zpow (relative_brauer_group (k,l) i)
          (local_extension_fundamental_class (k,l) i) m
        ==> local_extension_artin_map (k,l) i b =
            {group_zpow (galois_group(k,l) i) s m}`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `field(k:A ring) /\ field(l:B ring) /\ ring_monomorphism(k,l) (i:A->B)`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[finite_extension; field_extension]; ALL_TAC] THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_MONOMORPHISM_IMP_HOMOMORPHISM) THEN
  MP_TAC(SPEC_ALL LOCAL_EXTENSION_ARTIN_MAP) THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(SPEC_ALL LOCAL_EXTENSION_FUNDAMENTAL_CLASS) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o CONJUNCT1) THEN
  FIRST_X_ASSUM(MP_TAC o check (fun th ->
    is_eq(concl th) &&
    can (find_term (fun t -> is_const t &&
           fst(dest_const t) = "group_carry_cocycle")) (concl th))) THEN
  REWRITE_TAC[relative_brauer_group; galois_unit_cohomology] THEN
  ABBREV_TAC `G = galois_group(k:A ring,l:B ring) i` THEN
  ABBREV_TAC `M = zmodule(unit_group(l:B ring))` THEN
  ABBREV_TAC `u = local_extension_fundamental_class (k:A ring,l:B ring) i` THEN
  ABBREV_TAC
   `H2 = FST(group_cohomology (G:(B->B)group) (M:B group#(int->B->B))
                (\f x. f x) 2)` THEN
  DISCH_TAC THEN DISCH_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2
   (ASSUME_TAC o MATCH_MP GROUP_EPIMORPHISM_IMP_HOMOMORPHISM)
   (CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC)) THEN
  SUBGOAL_THEN
   `group_module integer_ring (G:(B->B)group) (M:B group#(int->B->B))
      (\f x. f x) /\
    FINITE(group_carrier G) /\ module integer_ring (M:B group#(int->B->B))`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[GROUP_MODULE_ZMODULE_UNIT_GROUP; FINITE_GALOIS_GROUP;
     group_module];
    ALL_TAC] THEN
  SUBGOAL_THEN `abelian_group(G:(B->B)group)` ASSUME_TAC THENL
   [MATCH_MP_TAC CYCLIC_IMP_ABELIAN_GROUP THEN REWRITE_TAC[cyclic_group] THEN
    EXISTS_TAC `s:B->B` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `group_invariants (G:(B->B)group) (M:B group#(int->B->B)) (\f x. f x) =
    IMAGE (i:A->B) (ring_carrier k DELETE ring_0 k) /\
    FST (M:B group#(int->B->B)) = unit_group(l:B ring)`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[zmodule; GROUP_INVARIANTS_GALOIS_UNIT_GROUP];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!x:A. ring_unit k x
          ==> (i:A->B) x IN IMAGE i (ring_carrier k DELETE ring_0 k) /\
              ring_unit l (i x)`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[FUN_IN_IMAGE; FIELD_UNIT;
     RING_UNIT_HOMOMORPHIC_IMAGE];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!x:A. ring_unit k x
          ==> group_carry_cocycle (G:(B->B)group) (M:B group#(int->B->B)) s
                ((i:A->B) x) IN
              group_cocycles G (M:B group#(int->B->B)) (\f x. f x) 2`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[GROUP_CARRY_COCYCLE];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `group_homomorphism (unit_group (k:A ring),H2)
      (\x:A. group_cohomology_class (G:(B->B)group)
               (M:B group#(int->B->B)) (\f x. f x) 2
               (group_carry_cocycle G M s ((i:A->B) x)))`
  ASSUME_TAC THENL
   [REWRITE_TAC[GROUP_HOMOMORPHISM; SUBSET; FORALL_IN_IMAGE; UNIT_GROUP;
                IN_ELIM_THM] THEN
    ASM_SMT_TAC[GROUP_COHOMOLOGY_CLASS_IN_CARRIER;
      GROUP_COHOMOLOGY_CLASS_CLAUSES; GROUP_COHOMOLOGY_CLASS_ALT;
      GROUP_CARRY_COCYCLE_MUL; UNIT_GROUP; RING_HOMOMORPHISM_MUL;
      RING_UNIT_IN_CARRIER];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `group_kernel (unit_group (k:A ring),H2)
      (\x:A. group_cohomology_class (G:(B->B)group)
               (M:B group#(int->B->B)) (\f x. f x) 2
               (group_carry_cocycle G M s ((i:A->B) x))) =
    norm_group (k,l) i`
  ASSUME_TAC THENL
   [GEN_REWRITE_TAC I [EXTENSION] THEN
    REWRITE_TAC[group_kernel; IN_ELIM_THM; UNIT_GROUP;
                GROUP_COHOMOLOGY_CLASS_ALT] THEN
    X_GEN_TAC `x:A` THEN ASM_CASES_TAC `ring_unit k (x:A)` THENL
     [ASM_REWRITE_TAC[] THEN
      MP_TAC(ISPECL [`integer_ring`; `G:(B->B)group`;
                     `M:B group#(int->B->B)`; `\(f:B->B) (x:B). f x`; `2`;
                     `group_carry_cocycle (G:(B->B)group)
                        (M:B group#(int->B->B)) s ((i:A->B) x)`]
        GROUP_COHOMOLOGY_CLASS_EQ_ID) THEN
      ASM_SIMP_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
      ASM_SIMP_TAC[GROUP_CARRY_COCYCLE_COBOUNDARY_EQ] THEN
      REWRITE_TAC[group_image; norm_group; IN_IMAGE; IN_ELIM_THM;
                  UNIT_GROUP] THEN
      ASM_SMT_TAC[GROUP_MODULE_NORM_GALOIS_UNIT_GROUP;
        ALGEBRA_TRACE_NORM_IN_CARRIER; ring_monomorphism;
        RING_UNIT_IN_CARRIER];
      ASM_REWRITE_TAC[] THEN
      MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `i:A->B`]
        NORM_GROUP_SUBGROUP) THEN
      ASM_REWRITE_TAC[] THEN
      DISCH_THEN(MP_TAC o MATCH_MP SUBGROUP_OF_IMP_SUBSET) THEN
      REWRITE_TAC[UNIT_GROUP; SUBSET; IN_ELIM_THM] THEN ASM_SMT_TAC[]];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`integer_ring`; `G:(B->B)group`; `M:B group#(int->B->B)`;
                 `\(f:B->B) (x:B). f x`; `s:B->B`;
                 `u:((num->B->B)->B)->bool`]
    GROUP_COHOMOLOGY_2_CYCLIC_CARRY) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `m0:B` (CONJUNCTS_THEN2 MP_TAC SUBST_ALL_TAC)) THEN
  REWRITE_TAC[IN_IMAGE; IN_DELETE] THEN
  DISCH_THEN(X_CHOOSE_THEN `x1:A`
   (CONJUNCTS_THEN2 SUBST_ALL_TAC STRIP_ASSUME_TAC)) THEN
  SUBGOAL_THEN `ring_unit k (x1:A)` ASSUME_TAC THENL
   [ASM_SIMP_TAC[FIELD_UNIT]; ALL_TAC] THEN
  SUBGOAL_THEN
   `local_extension_artin_map (k:A ring,l:B ring) i x1 =
    right_coset G (derived_subgroup G) (s:B->B)`
  ASSUME_TAC THENL
   [EXPAND_TAC "G" THEN MATCH_MP_TAC LOCAL_RECIPROCITY_ARTIN_CARRY THEN
    EXISTS_TAC
     `group_cohomology_class (G:(B->B)group) (M:B group#(int->B->B))
        (\f x. f x) 2 (group_carry_cocycle G M s ((i:A->B) x1))` THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(b:A) IN group_carrier(unit_group k) /\
    (x1:A) IN group_carrier(unit_group k) /\
    group_zpow (unit_group k) (x1:A) m IN group_carrier(unit_group k)`
  STRIP_ASSUME_TAC THENL
   [MATCH_MP_TAC(TAUT `a /\ b /\ (b ==> c) ==> a /\ b /\ c`) THEN
    SIMP_TAC[GROUP_ZPOW] THEN ASM_REWRITE_TAC[UNIT_GROUP; IN_ELIM_THM];
    ALL_TAC] THEN
  ASM_SMT_TAC[GROUP_HOMOMORPHISMS_SAME_KERNEL_EQ; GROUP_HOMOMORPHISM_ZPOW;
    abelianization; QUOTIENT_GROUP_ZPOW; NORMAL_SUBGROUP_DERIVED_SUBGROUP;
    DERIVED_SUBGROUP_EQ_TRIVIAL; RIGHT_COSET_TRIVIAL; GROUP_ZPOW]);;

let LOCAL_EXTENSION_FUNDAMENTAL_CLASS_NONEMPTY = prove
 (`!(k:A ring) (l:B ring) i.
        local_field k /\ ring_char k = 0 /\
        finite_extension (k,l) i /\ galois_extension (k,l) i
        ==> ?f. f IN local_extension_fundamental_class (k,l) i`,
  ASM_SMT_TAC[LOCAL_EXTENSION_FUNDAMENTAL_CLASS; relative_brauer_group;
    galois_unit_cohomology; GROUP_COHOMOLOGY_REPRESENTATIVE;
    GROUP_MODULE_ZMODULE_UNIT_GROUP]);;

(* ------------------------------------------------------------------------- *)
(* The transport of a cocycle of the fundamental class into an algebraic     *)
(* closure is a cocycle of the fundamental class of the image, with the      *)
(* image column products: so an x with i x the column product at s has the   *)
(* transport of s as its Artin element at the image.                         *)
(* ------------------------------------------------------------------------- *)

let LOCAL_EXTENSION_ARTIN_MAP_EMBEDDED_COCYCLE = prove
 (`!(k:A ring) (l:B ring) (c:C ring) i ph ph' f s x.
        local_field k /\ ring_char k = 0 /\
        finite_extension (k,l) i /\ galois_extension (k,l) i /\
        algebraic_closure (l,c) ph /\
        ring_isomorphisms
         (l,subfield_generated c (IMAGE ph (ring_carrier l))) (ph,ph') /\
        f IN local_extension_fundamental_class (k,l) i /\
        s IN group_carrier(galois_group(k,l) i) /\ ring_unit k x /\
        group_sum (unit_group l) (group_carrier(galois_group(k,l) i))
          (\t. f (\n. if n = 0 then t else s)) = i x
        ==> local_artin_map (k,c) (ph o i) (IMAGE ph (ring_carrier l)) x =
            right_coset
              (galois_group
                (k,subfield_generated c (IMAGE ph (ring_carrier l)))
                (ph o i))
              (derived_subgroup
                (galois_group
                  (k,subfield_generated c (IMAGE ph (ring_carrier l)))
                  (ph o i)))
              (\y. if y IN ring_carrier
                            (subfield_generated c (IMAGE ph (ring_carrier l)))
                   then ph(s(ph' y)) else y)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `ring_homomorphism(k:A ring,l:B ring) i` ASSUME_TAC THENL
   [ASM_SMT_TAC[finite_extension; field_extension;
                  RING_MONOMORPHISM_IMP_HOMOMORPHISM];
    ALL_TAC] THEN
  MP_TAC(SPEC_ALL LOCAL_EXTENSION_EMBEDDED_CLOSURE) THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(SPEC_ALL LOCAL_EXTENSION_FUNDAMENTAL_CLASS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 MP_TAC
   (MP_TAC o ISPECL [`c:C ring`; `ph:B->C`; `ph':C->B`] o CONJUNCT2)) THEN
  ASM_REWRITE_TAC[relative_brauer_group; galois_unit_cohomology] THEN
  ABBREV_TAC `e = IMAGE (ph:B->C) (ring_carrier l)` THEN
  ABBREV_TAC `E = subfield_generated (c:C ring) e` THEN
  ABBREV_TAC `G = galois_group(k:A ring,l:B ring) i` THEN
  ABBREV_TAC `G' = galois_group(k:A ring,E:C ring) ((ph:B->C) o (i:A->B))` THEN
  REPEAT DISCH_TAC THEN
  FIRST_X_ASSUM(CONJUNCTS_THEN STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `E:C ring`; `i:A->B`; `ph:B->C`;
                 `ph':C->B`] GALOIS_UNIT_EMBEDDED_PAIR) THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC
   `fw = \(s:B->B) (y:C).
            if y IN e then (ph:B->C)(s((ph':C->B) y)) else y` THEN
  ABBREV_TAC
   `bw = \(t:C->C) (x:B). if x IN ring_carrier l
                          then (ph':C->B)(t((ph:B->C) x)) else x` THEN
  STRIP_TAC THEN
  SUBGOAL_THEN
   `(\y:C. if y IN e then (ph:B->C)((s:B->B)((ph':C->B) y)) else y) =
    (fw:(B->B)->C->C) s`
  SUBST1_TAC THENL [EXPAND_TAC "fw" THEN REWRITE_TAC[]; ALL_TAC] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [group_isomorphisms]) THEN
  SUBGOAL_THEN `(fw:(B->B)->C->C) s IN group_carrier G'` ASSUME_TAC THENL
   [ASM_SIMP_TAC[GROUP_HOMOMORPHISM_IN_CARRIER];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `group_module integer_ring (G:(B->B)group)
      (zmodule(unit_group(l:B ring))) (\f x. f x) /\
    group_module integer_ring (G':(C->C)group)
      (zmodule(unit_group(E:C ring))) (\f x. f x) /\
    (!g x. g IN group_carrier G' /\
           x IN group_carrier(FST(zmodule(unit_group(l:B ring))))
           ==> (ph:B->C)((\f x. f x) ((bw:(C->C)->B->B) g) x) =
               (\f x. f x) g (ph x))`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[GROUP_MODULE_ZMODULE_UNIT_GROUP; zmodule];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`integer_ring`; `G:(B->B)group`;
                 `zmodule(unit_group(l:B ring))`; `\(f:B->B) (x:B). f x`; `2`;
                 `local_extension_fundamental_class (k:A ring,l:B ring) i`;
                 `f:(num->B->B)->B`] GROUP_COHOMOLOGY_CLASS_MEMBER) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC SUBST_ALL_TAC) THEN
  MP_TAC(ISPECL [`integer_ring`; `G':(C->C)group`; `G:(B->B)group`;
                 `zmodule(unit_group(l:B ring))`; `\(f:B->B) (x:B). f x`;
                 `zmodule(unit_group(E:C ring))`; `\(f:C->C) (x:C). f x`;
                 `bw:(C->C)->B->B`; `ph:B->C`; `2`]
    GROUP_COMPATIBLE_COHOMOLOGY_MAP) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  DISCH_THEN(MP_TAC o SPEC `f:(num->B->B)->B` o CONJUNCT2) THEN
  ASM_REWRITE_TAC[GROUP_COHOMOLOGY_CLASS_ALT] THEN
  ABBREV_TAC
   `f' = group_compatible_cochain_map (G':(C->C)group) 2
           (bw:(C->C)->B->B) (ph:B->C) (f:(num->B->B)->B)` THEN
  DISCH_TAC THEN
  SUBGOAL_THEN
   `(f':(num->C->C)->C) IN
    local_fundamental_class (k:A ring,c:C ring) ((ph:B->C) o (i:A->B)) e`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[GROUP_COHOMOLOGY_CLASS_ALT; GROUP_COHOMOLOGY_CLASS_SELF;
      GROUP_COMPATIBLE_COCHAIN_MAP_COCYCLES];
    ALL_TAC] THEN
  FIRST_X_ASSUM(K ALL_TAC o check (fun th ->
    is_eq(concl th) &&
    can (find_term (fun t -> is_const t &&
           fst(dest_const t) = "local_fundamental_class"))
        (lhs(concl th)))) THEN
  MP_TAC(ISPECL [`k:A ring`; `c:C ring`; `(ph:B->C) o (i:A->B)`; `e:C->bool`]
    LOCAL_ARTIN_MAP) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SPECL
   [`f':(num->C->C)->C`; `(fw:(B->B)->C->C) s`; `x:A`] o
   CONJUNCT2 o CONJUNCT2) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
  REWRITE_TAC[o_THM] THEN
  FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th ->
    is_eq(concl th) && rhs(concl th) = `(i:A->B) x`)) THEN
  MP_TAC(ISPECL
   [`unit_group(l:B ring)`; `unit_group(E:C ring)`; `ph:B->C`;
    `group_carrier(G:(B->B)group)`;
    `\t:B->B. (f:(num->B->B)->B) (\n. if n = 0 then t else s)`]
   GROUP_SUM_HOMOMORPHIC_IMAGE) THEN
  ANTS_TAC THENL
   [REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
     [ASM_SMT_TAC[GROUP_HOMOMORPHISM_UNIT_GROUP;
       RING_ISOMORPHISM_IMP_HOMOMORPHISM];
      ASM_SMT_TAC[FINITE_SUBSET; FINITE_GALOIS_GROUP];
      ASM_SMT_TAC[GROUP_COCHAINS_2_VALUE; SUBGROUP_GROUP_COCYCLES;
        SUBGROUP_OF_IMP_SUBSET; zmodule]];
    DISCH_THEN SUBST1_TAC] THEN
  SUBGOAL_THEN
   `group_carrier(G:(B->B)group) =
    IMAGE (bw:(C->C)->B->B) (group_carrier G') /\
    (!x y. x IN group_carrier G' /\ y IN group_carrier G' /\ bw x = bw y
           ==> x = y)`
  (CONJUNCTS_THEN2 SUBST1_TAC ASSUME_TAC) THENL
   [ASM_SMT_TAC[GROUP_ISOMORPHISMS_IMP_ISOMORPHISM_ALT; GROUP_ISOMORPHISM];
    ALL_TAC] THEN
  W(MP_TAC o PART_MATCH (lhand o rand) GROUP_SUM_IMAGE o rand o snd) THEN
  ASM_REWRITE_TAC[ABELIAN_UNIT_GROUP] THEN DISCH_THEN SUBST1_TAC THEN
  MATCH_MP_TAC GROUP_SUM_EQ THEN X_GEN_TAC `t:C->C` THEN DISCH_TAC THEN
  REWRITE_TAC[o_THM] THEN
  EXPAND_TAC "f'" THEN
  REWRITE_TAC[group_compatible_cochain_map; RESTRICTION] THEN
  SUBGOAL_THEN
   `(\i. if i = 0 then t else (fw:(B->B)->C->C) s) IN
    group_tuples (G':(C->C)group) 2`
  (fun th -> REWRITE_TAC[th]) THENL
   [ASM_SMT_TAC[IN_GROUP_TUPLES];
    ALL_TAC] THEN
  AP_TERM_TAC THEN AP_TERM_TAC THEN ASM_SMT_TAC[o_THM]);;

(* ------------------------------------------------------------------------- *)
(* In an algebraic closure of l the Artin map of the extension is the Artin  *)
(* map of the image of l, read through the transport of the Galois group.    *)
(* ------------------------------------------------------------------------- *)

let LOCAL_EXTENSION_ARTIN_MAP_EMBEDDED = prove
 (`!(k:A ring) (l:B ring) (c:C ring) i ph ph' x s.
        local_field k /\ ring_char k = 0 /\
        finite_extension (k,l) i /\ galois_extension (k,l) i /\
        algebraic_closure (l,c) ph /\
        ring_isomorphisms
         (l,subfield_generated c (IMAGE ph (ring_carrier l))) (ph,ph') /\
        ring_unit k x /\ s IN group_carrier(galois_group(k,l) i)
        ==> (local_artin_map (k,c) (ph o i) (IMAGE ph (ring_carrier l)) x =
             right_coset
              (galois_group
                (k,subfield_generated c (IMAGE ph (ring_carrier l)))
                (ph o i))
              (derived_subgroup
                (galois_group
                  (k,subfield_generated c (IMAGE ph (ring_carrier l)))
                  (ph o i)))
              (\y. if y IN ring_carrier
                            (subfield_generated c (IMAGE ph (ring_carrier l)))
                   then ph(s(ph' y)) else y) <=>
             local_extension_artin_map (k,l) i x =
             right_coset (galois_group(k,l) i)
               (derived_subgroup(galois_group(k,l) i)) s)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPEC_ALL LOCAL_EXTENSION_FUNDAMENTAL_CLASS_NONEMPTY) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_TAC `f:(num->B->B)->B`) THEN
  MP_TAC(SPEC_ALL LOCAL_EXTENSION_ARTIN_MAP_REPRESENTATIVE) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `x0:A` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `c:C ring`; `i:A->B`; `ph:B->C`;
                 `ph':C->B`; `f:(num->B->B)->B`; `s:B->B`; `x0:A`]
    LOCAL_EXTENSION_ARTIN_MAP_EMBEDDED_COCYCLE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  REPEAT(FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th ->
    is_eq(concl th) &&
    can (find_term (fun t -> is_const t &&
           fst(dest_const t) = "right_coset")) (rhs(concl th))))) THEN
  MP_TAC(SPEC_ALL LOCAL_EXTENSION_ARTIN_MAP) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2
   (ASSUME_TAC o MATCH_MP GROUP_EPIMORPHISM_IMP_HOMOMORPHISM)
   (ASSUME_TAC o CONJUNCT1)) THEN
  MP_TAC(ISPECL [`k:A ring`; `c:C ring`; `(ph:B->C) o (i:A->B)`;
                 `IMAGE (ph:B->C) (ring_carrier l)`] LOCAL_ARTIN_MAP) THEN
  ASM_SIMP_TAC[LOCAL_EXTENSION_EMBEDDED_CLOSURE] THEN
  DISCH_THEN(CONJUNCTS_THEN2
   (ASSUME_TAC o MATCH_MP GROUP_EPIMORPHISM_IMP_HOMOMORPHISM)
   (ASSUME_TAC o CONJUNCT1)) THEN
  SUBGOAL_THEN
   `(x:A) IN group_carrier(unit_group k) /\ x0 IN group_carrier(unit_group k)`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[UNIT_GROUP; IN_ELIM_THM];
      ALL_TAC] THEN
  ASM_SMT_TAC[GROUP_HOMOMORPHISMS_SAME_KERNEL_EQ;
    NORM_GROUP_RING_ISOMORPHISMS]);;

(* ------------------------------------------------------------------------- *)
(* Uniqueness of the Artin map of a finite abelian extension: the statement  *)
(* of LOCAL_ARTIN_MAP_UNIQUE for an extension that is not given inside an    *)
(* algebraic closure.                                                        *)
(* ------------------------------------------------------------------------- *)

let LOCAL_EXTENSION_ARTIN_MAP_UNIQUE = prove
 (`!(k:A ring) (l:B ring) i z f.
        local_field k /\ ring_char k = 0 /\
        finite_extension (k,l) i /\ galois_extension (k,l) i /\
        abelian_group(galois_group(k,l) i) /\
        z IN ring_carrier l /\
        coprime(ring_order l z,CARD(ring_carrier(local_residue_field k))) /\
        (!m s. (CARD(ring_carrier(local_residue_field k)) EXP m == 1)
               (mod (ring_order l z)) /\
               s IN group_carrier(galois_group(k,l) i)
               ==> group_pow (galois_group(k,l) i) s m =
                   group_id (galois_group(k,l) i)) /\
        group_homomorphism (unit_group k,galois_group(k,l) i) f /\
        (!t. local_uniformizer k t
             ==> f t z =
                 ring_pow l z (CARD(ring_carrier(local_residue_field k)))) /\
        (!m a. m subfield_of l /\ IMAGE i (ring_carrier k) SUBSET m /\
               a IN norm_group (k,subfield_generated l m) i
               ==> !y. y IN m ==> f a y = y)
        ==> !a. ring_unit k a ==> local_extension_artin_map (k,l) i a = {f a}`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `field(k:A ring) /\ field(l:B ring) /\ ring_homomorphism(k,l) (i:A->B)`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[finite_extension; field_extension;
                  RING_MONOMORPHISM_IMP_HOMOMORPHISM];
    ALL_TAC] THEN
  MP_TAC(ISPEC `l:B ring` EXISTS_ALGEBRAIC_CLOSURE) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `c:(B#num)ring` (X_CHOOSE_TAC `ph:B->B#num`)) THEN
  SUBGOAL_THEN `ring_monomorphism(l:B ring,c:(B#num)ring) ph` ASSUME_TAC THENL
   [ASM_SMT_TAC[algebraic_closure; ALGEBRAIC_IMP_FIELD_EXTENSION;
                  field_extension];
    ALL_TAC] THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_MONOMORPHISM_IMP_HOMOMORPHISM) THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `c:(B#num)ring`; `i:A->B`;
                 `ph:B->B#num`] LOCAL_EXTENSION_EMBEDDED_CLOSURE) THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC `e = IMAGE (ph:B->B#num) (ring_carrier l)` THEN
  ABBREV_TAC `E = subfield_generated (c:(B#num)ring) e` THEN
  ABBREV_TAC `G = galois_group(k:A ring,l:B ring) i` THEN
  ABBREV_TAC
   `G' = galois_group(k:A ring,E:(B#num)ring) ((ph:B->B#num) o (i:A->B))` THEN
  ABBREV_TAC `q = CARD(ring_carrier(local_residue_field (k:A ring)))` THEN
  STRIP_TAC THEN
  FIRST_X_ASSUM(X_CHOOSE_TAC `ph':B#num->B` o
    GEN_REWRITE_RULE I [ring_isomorphism]) THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `E:(B#num)ring`; `i:A->B`;
                 `ph:B->B#num`; `ph':B#num->B`] GALOIS_UNIT_EMBEDDED_PAIR) THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC
   `fw = \(s:B->B) (y:B#num).
            if y IN e then (ph:B->B#num)(s((ph':B#num->B) y)) else y` THEN
  ABBREV_TAC
   `bw = \(t:B#num->B#num) (x:B).
            if x IN ring_carrier l
            then (ph':B#num->B)(t((ph:B->B#num) x)) else x` THEN
  DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [group_isomorphisms]) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [ring_isomorphisms]) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I
    [IN_FINITE_GALOIS_SUBFIELDS]) THEN
  SUBGOAL_THEN `abelian_group(G':(B#num->B#num)group)` ASSUME_TAC THENL
   [ASM_SMT_TAC[ISOMORPHIC_GROUP_ABELIANNESS; isomorphic_group;
     GROUP_ISOMORPHISMS_IMP_ISOMORPHISM];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(!a:A. ring_unit k a ==> (f:A->B->B) a IN group_carrier G) /\
    (!s:B->B. s IN group_carrier G
              ==> (fw:(B->B)->B#num->B#num) s IN group_carrier G') /\
    (!t:B#num->B#num. t IN group_carrier G'
                      ==> (bw:(B#num->B#num)->B->B) t IN group_carrier G)`
  STRIP_ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC GROUP_HOMOMORPHISM_IN_CARRIER THENL
     [EXISTS_TAC `unit_group(k:A ring)` THEN
      ASM_REWRITE_TAC[UNIT_GROUP; IN_ELIM_THM];
      EXISTS_TAC `G:(B->B)group` THEN ASM_REWRITE_TAC[];
      EXISTS_TAC `G':(B#num->B#num)group` THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN `(ph:B->B#num) z IN e` ASSUME_TAC THENL
   [ASM_SMT_TAC[FUN_IN_IMAGE];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `c:(B#num)ring`; `(ph:B->B#num) o (i:A->B)`;
    `e:B#num->bool`; `(ph:B->B#num) z`;
    `(fw:(B->B)->B#num->B#num) o (f:A->B->B)`] LOCAL_ARTIN_MAP_UNIQUE) THEN
  REWRITE_TAC[o_THM] THEN ANTS_TAC THENL
   [ASM_REWRITE_TAC[IN_FINITE_ABELIAN_SUBFIELDS] THEN
    SUBGOAL_THEN
     `ring_order (c:(B#num)ring) ((ph:B->B#num) z) = ring_order l z`
    SUBST1_TAC THENL
     [MATCH_MP_TAC RING_ORDER_MONOMORPHIC_IMAGE THEN ASM_REWRITE_TAC[];
      ASM_REWRITE_TAC[]] THEN
    REPEAT CONJ_TAC THENL
     [ASM_SMT_TAC[GROUP_HOMOMORPHISM_POW; group_homomorphism];
      ASM_SIMP_TAC[GROUP_HOMOMORPHISM_COMPOSE];
      ASM_SMT_TAC[RING_HOMOMORPHISM_POW];
      REPEAT GEN_TAC THEN STRIP_TAC THEN
      ABBREV_TAC `m = IMAGE (ph':B#num->B) e'` THEN
      SUBGOAL_THEN `!y:B#num. y IN e' ==> y IN ring_carrier E`
      ASSUME_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
      SUBGOAL_THEN `(m:B->bool) subfield_of l` ASSUME_TAC THENL
       [ASM_SMT_TAC[SUBFIELD_OF_MONOMORPHIC_IMAGE; RING_ISOMORPHISMS_ISOMORPHISM;
          RING_ISOMORPHISM_IMP_MONOMORPHISM;
            SUBFIELD_OF_SUBFIELD_GENERATED_SUBFIELD_EQ];
        ALL_TAC] THEN
      SUBGOAL_THEN `IMAGE (i:A->B) (ring_carrier k) SUBSET m` ASSUME_TAC THENL
       [REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN ASM_SMT_TAC[IN_IMAGE;
          RING_HOMOMORPHISM_IN_CARRIER; o_THM];
        ALL_TAC] THEN
      SUBGOAL_THEN `IMAGE (ph:B->B#num) m = e'` ASSUME_TAC THENL
       [EXPAND_TAC "m" THEN REWRITE_TAC[GSYM IMAGE_o] THEN
        MATCH_MP_TAC(SET_RULE
         `(!x:A. x IN s ==> f x = x) ==> IMAGE f s = s`) THEN
        ASM_SIMP_TAC[o_THM];
        ALL_TAC] THEN
      SUBGOAL_THEN `(m:B->bool) IN finite_galois_subfields (k:A ring,l) i`
      ASSUME_TAC THENL
       [ASM_SMT_TAC[ABELIAN_GALOIS_SUBFIELDS_INTERMEDIATE;
         IN_FINITE_ABELIAN_SUBFIELDS; IN_FINITE_GALOIS_SUBFIELDS;
         CARRIER_SUBFIELD_OF; SUBFIELD_GENERATED_RING_CARRIER;
         SUBFIELD_OF_IMP_SUBSET];
        ALL_TAC] THEN
      MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `E:(B#num)ring`; `i:A->B`;
                     `ph:B->B#num`; `ph':B#num->B`; `m:B->bool`]
        NORM_GROUP_TRANSPORT) THEN
      ASM_REWRITE_TAC[] THEN
      SUBGOAL_THEN
       `subfield_generated (E:(B#num)ring) e' = subfield_generated c e'`
      SUBST1_TAC THENL
       [EXPAND_TAC "E" THEN
        ASM_SIMP_TAC[SUBFIELD_GENERATED_SUBFIELD_GENERATED] THEN
        AP_TERM_TAC THEN ASM SET_TAC[];
        DISCH_TAC] THEN
      ASM_SMT_TAC[FUN_IN_IMAGE]];
    ALL_TAC] THEN
  DISCH_TAC THEN
  X_GEN_TAC `a:A` THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `c:(B#num)ring`; `i:A->B`;
                 `ph:B->B#num`; `ph':B#num->B`; `a:A`; `(f:A->B->B) a`]
    LOCAL_EXTENSION_ARTIN_MAP_EMBEDDED) THEN
  ASM_SIMP_TAC[] THEN
  ASM_SMT_TAC[RIGHT_COSET_TRIVIAL; DERIVED_SUBGROUP_EQ_TRIVIAL]);;

(* ------------------------------------------------------------------------- *)
(* The tower rule: for finite Galois extensions l and l' of k with a map j   *)
(* of l into l' over k, and a restriction r of the automorphisms of l' to l, *)
(* the Artin element of x at l is the restriction of its Artin element at    *)
(* l'.                                                                       *)
(* ------------------------------------------------------------------------- *)

let LOCAL_EXTENSION_ARTIN_MAP_TOWER = prove
 (`!(k:A ring) (l:B ring) (l':C ring) i j r x s'.
        local_field k /\ ring_char k = 0 /\
        finite_extension (k,l) i /\ galois_extension (k,l) i /\
        finite_extension (k,l') (j o i) /\ galois_extension (k,l') (j o i) /\
        ring_homomorphism (l,l') j /\
        (!s. s IN group_carrier(galois_group(k,l') (j o i))
             ==> r s IN group_carrier(galois_group(k,l) i) /\
                 !y. y IN ring_carrier l ==> s(j y) = j(r s y)) /\
        ring_unit k x /\
        s' IN group_carrier(galois_group(k,l') (j o i)) /\
        local_extension_artin_map (k,l') (j o i) x =
        right_coset (galois_group(k,l') (j o i))
          (derived_subgroup(galois_group(k,l') (j o i))) s'
        ==> local_extension_artin_map (k,l) i x =
            right_coset (galois_group(k,l) i)
              (derived_subgroup(galois_group(k,l) i)) (r s')`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `field(k:A ring) /\ field(l:B ring) /\ field(l':C ring) /\
    ring_homomorphism(k,l) (i:A->B) /\
    ring_homomorphism(k,l') ((j:B->C) o i)`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[field_extension; RING_MONOMORPHISM_IMP_HOMOMORPHISM;
      finite_extension];
    ALL_TAC] THEN
  SUBGOAL_THEN `field_extension(l:B ring,l':C ring) j` ASSUME_TAC THENL
   [ASM_SMT_TAC[field_extension; FIELD_RING_HOMOMORPHISM_MONOMORPHISM;
     FIELD_IMP_NONTRIVIAL_RING];
    ALL_TAC] THEN
  MP_TAC(ISPEC `l':C ring` EXISTS_ALGEBRAIC_CLOSURE) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `c:(C#num)ring` (X_CHOOSE_TAC `ph:C->C#num`)) THEN
  SUBGOAL_THEN
   `algebraic_closure (l:B ring,c:(C#num)ring) ((ph:C->C#num) o (j:B->C))`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[algebraic_closure; ALGEBRAIC_IMP_FIELD_EXTENSION;
     ALGEBRAIC_EXTENSION_TRANS_EQ; FINITE_IMP_ALGEBRAIC_EXTENSION];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `l':C ring`; `c:(C#num)ring`;
                 `(j:B->C) o (i:A->B)`; `ph:C->C#num`]
    LOCAL_EXTENSION_EMBEDDED_CLOSURE) THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `c:(C#num)ring`; `i:A->B`;
                 `(ph:C->C#num) o (j:B->C)`]
    LOCAL_EXTENSION_EMBEDDED_CLOSURE) THEN
  ASM_REWRITE_TAC[GSYM o_ASSOC] THEN
  ABBREV_TAC `jj = (ph:C->C#num) o (j:B->C) o (i:A->B)` THEN
  ABBREV_TAC `e = IMAGE ((ph:C->C#num) o (j:B->C)) (ring_carrier l)` THEN
  ABBREV_TAC `e' = IMAGE (ph:C->C#num) (ring_carrier l')` THEN
  ABBREV_TAC `E = subfield_generated (c:(C#num)ring) e` THEN
  ABBREV_TAC `E' = subfield_generated (c:(C#num)ring) e'` THEN
  STRIP_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `?p1 p2. ring_isomorphisms (l':C ring,E':(C#num)ring) (ph:C->C#num,p1) /\
            ring_isomorphisms (l:B ring,E:(C#num)ring)
                              ((ph:C->C#num) o (j:B->C),p2)`
  STRIP_ASSUME_TAC THENL [ASM_SMT_TAC[ring_isomorphism]; ALL_TAC] THEN
  SUBGOAL_THEN `(e:C#num->bool) SUBSET e'` ASSUME_TAC THENL
   [UNDISCH_TAC
     `IMAGE ((ph:C->C#num) o (j:B->C)) (ring_carrier l) = e` THEN
    UNDISCH_TAC `IMAGE (ph:C->C#num) (ring_carrier l') = e'` THEN
    REPEAT(DISCH_THEN(SUBST1_TAC o SYM)) THEN
    REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; o_THM] THEN ASM_SMT_TAC[FUN_IN_IMAGE;
      RING_HOMOMORPHISM_IN_CARRIER];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `l':C ring`; `E':(C#num)ring`;
                 `(j:B->C) o (i:A->B)`; `ph:C->C#num`; `p1:C#num->C`]
    GALOIS_UNIT_EMBEDDED_PAIR) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o CONJUNCT1) THEN
  REWRITE_TAC[group_isomorphisms; GROUP_HOMOMORPHISM; SUBSET;
              FORALL_IN_IMAGE] THEN
  DISCH_THEN(MP_TAC o SPEC `s':C->C` o CONJUNCT1 o CONJUNCT1) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l':C ring`; `c:(C#num)ring`;
                 `(j:B->C) o (i:A->B)`; `ph:C->C#num`; `p1:C#num->C`;
                 `x:A`; `s':C->C`] LOCAL_EXTENSION_ARTIN_MAP_EMBEDDED) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL
   [`k:A ring`; `c:(C#num)ring`; `jj:A->C#num`; `e:C#num->bool`;
    `e':C#num->bool`; `x:A`;
    `\y:C#num. if y IN e' then (ph:C->C#num)((s':C->C)((p1:C#num->C) y))
               else y`] LOCAL_ARTIN_MAP_TOWER) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `c:(C#num)ring`; `i:A->B`;
                 `(ph:C->C#num) o (j:B->C)`; `p2:C#num->B`; `x:A`;
                 `(r:(C->C)->B->B) s'`]
    LOCAL_EXTENSION_ARTIN_MAP_EMBEDDED) THEN
  ASM_SIMP_TAC[GSYM o_ASSOC] THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN
  AP_TERM_TAC THEN ASM_SMT_TAC[ring_isomorphisms; o_THM;
    RING_HOMOMORPHISM_IN_CARRIER]);;

the_interface := local_extension_reciprocity_saved_interface;;
