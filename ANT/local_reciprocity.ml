(* ========================================================================= *)
(* Local reciprocity for local fields of characteristic zero.                *)
(*                                                                           *)
(* For a finite Galois extension l of a local field k of characteristic      *)
(* zero, the units of l form a class module for Gal(l/k)                     *)
(* (LOCAL_FIELD_SUBGROUP_COHOMOLOGY, LOCAL_FIELD_CLASS_FORMATION_GENERATOR), *)
(* so the Tate-Nakayama theorem (Algebra/tate_nakayama.ml) and the           *)
(* description of the Tate group in degree 0                                 *)
(* (GALOIS_UNIT_TATE_COHOMOLOGY_0_EXPLICIT) give the reciprocity             *)
(* isomorphism Gal(l/k)^ab ~ k^x / N(l^x) for each fundamental class u (an   *)
(* element of order [l:k] of the relative Brauer group): the class of s goes *)
(* to the class of x where h x is the product of the f(t,s) over t, for any  *)
(* cocycle f in u (LOCAL_RECIPROCITY_EXPLICIT).                              *)
(*                                                                           *)
(* The Artin map. A fundamental class u of a finite Galois extension l of k  *)
(* gives a map of k^x onto Gal(l/k)^ab with kernel N(l^x), the reciprocity   *)
(* map in the classical direction, given by the Tate-Nakayama formula        *)
(* (LOCAL_RECIPROCITY_ARTIN); for a cyclic extension with generator s it     *)
(* sends x to the class of s when u is the carry class of s and x            *)
(* (LOCAL_RECIPROCITY_ARTIN_CARRY). For a finite Galois subfield e of an     *)
(* algebraic closure c of k and l = subfield_generated c e, local_artin_map  *)
(* (k,c) j e is this map for the fundamental class (LOCAL_ARTIN_MAP); its    *)
(* values are classes of elements of the Galois group                        *)
(* (LOCAL_ARTIN_MAP_SYMBOL). For the unramified extension of degree d it     *)
(* sends x to the class of Frob^v(x) (LOCAL_ARTIN_MAP_UNRAMIFIED). For an    *)
(* intermediate field k' of l/k and y IN k'^x, the Artin symbol of y for     *)
(* l/k' is also that of N_{k'/k}(y) for l/k (LOCAL_ARTIN_MAP_NORM). For      *)
(* finite Galois subfields e SUBSET e', the Artin symbol for l/k of x IN k^x *)
(* is the restriction to l of its Artin symbol for l'/k                      *)
(* (LOCAL_ARTIN_MAP_TOWER; first for cyclic l/k with the character formula,  *)
(* LOCAL_ARTIN_MAP_TOWER_CYCLIC; both end with LOCAL_ARTIN_MAP_TOWER_STEP:   *)
(* the rule passes from w to x when the symbol of x for l/k is a power of    *)
(* that of w).                                                               *)
(* ========================================================================= *)
(* Pruned for this repository: 13 of the 18 theorems of this file are kept.  *)

needs "ANT/local_cohomology.ml";;
needs "Algebra/tate_nakayama.ml";;

(* ------------------------------------------------------------------------- *)
(* Local reciprocity. For a finite Galois extension l of a local field k of  *)
(* characteristic zero and any element u of order [l:k] of the relative      *)
(* Brauer group (a fundamental class), Gal(l/k)^ab is isomorphic to k^x /    *)
(* N(l^x) by the map sending the class of s to the class of the x with h x = *)
(* prod_t f(t,s), for any cocycle f in u: the Tate-Nakayama map              *)
(* (Algebra/tate_nakayama.ml) followed by the inverse of the isomorphism of  *)
(* GALOIS_UNIT_TATE_COHOMOLOGY_0_EXPLICIT.                                   *)
(* ------------------------------------------------------------------------- *)

let LOCAL_RECIPROCITY_EXPLICIT = prove
 (`!(k:A ring) (l:B ring) h u.
        local_field k /\ ring_char k = 0 /\
        finite_extension (k,l) h /\ galois_extension (k,l) h /\
        u IN group_carrier(relative_brauer_group (k,l) h) /\
        group_element_order (relative_brauer_group (k,l) h) u =
        extension_degree (k,l) h
        ==> ?theta. group_isomorphism
                   (abelianization(galois_group(k,l) h),
                    quotient_group (unit_group k) (norm_group (k,l) h)) theta /\
                  !f s x. f IN u /\ s IN group_carrier(galois_group(k,l) h) /\
                          ring_unit k x /\
                          group_sum (unit_group l)
                            (group_carrier(galois_group(k,l) h))
                            (\t. f (\i. if i = 0 then t else s)) = h x
                          ==> theta(right_coset (galois_group(k,l) h)
                                    (derived_subgroup(galois_group(k,l) h))
                                    s) =
                              right_coset (unit_group k) (norm_group (k,l) h)
                                x`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`galois_group(k:A ring,l:B ring) h`;
                 `zmodule(unit_group(l:B ring))`; `\(f:B->B) (x:B). f x`;
                 `u:((num->B->B)->B)->bool`] TATE_NAKAYAMA) THEN
  ANTS_TAC THENL
   [ASM_SMT_TAC[relative_brauer_group; galois_unit_cohomology; GROUP_MODULE_ZMODULE_UNIT_GROUP;
     FINITE_GALOIS_GROUP; LOCAL_FIELD_SUBGROUP_COHOMOLOGY; LOCAL_FIELD_CLASS_FORMATION_GENERATOR;
       GALOIS_EXTENSION_EQ_CARD];
    REWRITE_TAC[ZMODULE] THEN
    DISCH_THEN(X_CHOOSE_THEN `theta0:((B->B)->bool)->B->bool`
      STRIP_ASSUME_TAC)] THEN
  MP_TAC(SPEC_ALL GALOIS_UNIT_TATE_COHOMOLOGY_0_EXPLICIT) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `iota:(A->bool)->B->bool` (CONJUNCTS_THEN2
   (X_CHOOSE_THEN `kappa:(B->bool)->A->bool` (LABEL_TAC "iso") o
    GEN_REWRITE_RULE I [group_isomorphism])
   (LABEL_TAC "iota"))) THEN
  EXISTS_TAC
   `(kappa:(B->bool)->A->bool) o (theta0:((B->B)->bool)->B->bool)` THEN
  CONJ_TAC THENL
   [ASM_SMT_TAC[GROUP_ISOMORPHISM_COMPOSE; GROUP_ISOMORPHISMS_IMP_ISOMORPHISM_ALT];
    REPEAT GEN_TAC THEN
    STRIP_TAC THEN ASM_SIMP_TAC[o_THM] THEN
    USE_THEN "iota" (fun th -> REWRITE_TAC[SYM(MATCH_MP th
      (ASSUME `ring_unit (k:A ring) x`))]) THEN
    USE_THEN "iso" (MATCH_MP_TAC o CONJUNCT1 o CONJUNCT2 o CONJUNCT2 o
      GEN_REWRITE_RULE I [group_isomorphisms]) THEN
    SUBGOAL_THEN
     `norm_group (k:A ring,l:B ring) h normal_subgroup_of unit_group k`
    ASSUME_TAC THENL
     [ASM_SIMP_TAC[ABELIAN_GROUP_NORMAL_SUBGROUP; ABELIAN_UNIT_GROUP;
                   NORM_GROUP_SUBGROUP];
      ASM_SIMP_TAC[QUOTIENT_GROUP; IN_ELIM_THM] THEN
      EXISTS_TAC `x:A` THEN ASM_REWRITE_TAC[UNIT_GROUP; IN_ELIM_THM]]]);;

(* ------------------------------------------------------------------------- *)
(* The reciprocity map of a fundamental class u in the classical direction:  *)
(* an epimorphism of k^x onto Gal(l/k)^ab with kernel N(l^x), given by the   *)
(* Tate-Nakayama formula: the inverse of the isomorphism of                  *)
(* LOCAL_RECIPROCITY_EXPLICIT after the projection of k^x onto k^x / N(l^x). *)
(* ------------------------------------------------------------------------- *)

let LOCAL_RECIPROCITY_ARTIN = prove
 (`!(k:A ring) (l:B ring) h u.
        local_field k /\ ring_char k = 0 /\
        finite_extension (k,l) h /\ galois_extension (k,l) h /\
        u IN group_carrier(relative_brauer_group (k,l) h) /\
        group_element_order (relative_brauer_group (k,l) h) u =
        extension_degree (k,l) h
        ==> ?phi. group_epimorphism
                    (unit_group k,abelianization(galois_group(k,l) h)) phi /\
                  group_kernel
                    (unit_group k,abelianization(galois_group(k,l) h)) phi =
                  norm_group (k,l) h /\
                  !f s x. f IN u /\
                          s IN group_carrier(galois_group(k,l) h) /\
                          ring_unit k x /\
                          group_sum (unit_group l)
                            (group_carrier(galois_group(k,l) h))
                            (\t. f (\i. if i = 0 then t else s)) = h x
                          ==> phi x =
                              right_coset (galois_group(k,l) h)
                                (derived_subgroup(galois_group(k,l) h)) s`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPEC_ALL LOCAL_RECIPROCITY_EXPLICIT) THEN ASM_REWRITE_TAC[] THEN
  ABBREV_TAC `G = galois_group(k:A ring,l:B ring) h` THEN
  ABBREV_TAC `N = norm_group (k:A ring,l:B ring) h` THEN
  DISCH_THEN(X_CHOOSE_THEN `theta:((B->B)->bool)->A->bool`
    (CONJUNCTS_THEN2 MP_TAC (LABEL_TAC "formula"))) THEN
  REWRITE_TAC[group_isomorphism; LEFT_IMP_EXISTS_THM] THEN
  X_GEN_TAC `psi:(A->bool)->((B->B)->bool)` THEN
  DISCH_THEN(LABEL_TAC "iso") THEN
  SUBGOAL_THEN `(N:A->bool) normal_subgroup_of unit_group k` ASSUME_TAC THENL
   [ASM_SMT_TAC[ABELIAN_GROUP_NORMAL_SUBGROUP; ABELIAN_UNIT_GROUP;
      NORM_GROUP_SUBGROUP];
    ALL_TAC] THEN
  EXISTS_TAC `(psi:(A->bool)->((B->B)->bool)) o
              right_coset (unit_group(k:A ring)) N` THEN
  REPEAT CONJ_TAC THENL
   [ASM_SMT_TAC[GROUP_EPIMORPHISM_COMPOSE; GROUP_EPIMORPHISM_RIGHT_COSET;
      GROUP_ISOMORPHISM_IMP_EPIMORPHISM; group_isomorphism; GROUP_ISOMORPHISMS_SYM];
    FIRST_ASSUM(fun th -> GEN_REWRITE_TAC RAND_CONV
      [SYM(MATCH_MP GROUP_KERNEL_RIGHT_COSET th)]) THEN
    REWRITE_TAC[group_kernel; o_THM] THEN GEN_REWRITE_TAC I [EXTENSION] THEN
    REWRITE_TAC[IN_ELIM_THM] THEN
    X_GEN_TAC `x:A` THEN
    ASM_CASES_TAC `(x:A) IN group_carrier(unit_group k)` THEN
    ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN
     `right_coset (unit_group k) N (x:A) IN
      group_carrier(quotient_group (unit_group k) N)`
    MP_TAC THENL
     [ASM_SIMP_TAC[QUOTIENT_GROUP; IN_ELIM_THM] THEN
      EXISTS_TAC `x:A` THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    ASM_SMT_TAC[group_isomorphisms; group_homomorphism];
    REPEAT STRIP_TAC THEN REWRITE_TAC[o_THM] THEN
    REMOVE_THEN "formula" (MP_TAC o SPECL
     [`f:(num->B->B)->B`; `s:B->B`; `x:A`]) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    USE_THEN "iso" (MATCH_MP_TAC o CONJUNCT1 o CONJUNCT2 o CONJUNCT2 o
      GEN_REWRITE_RULE I [group_isomorphisms]) THEN
    REWRITE_TAC[ABELIANIZATION; IN_ELIM_THM] THEN
    EXISTS_TAC `s:B->B` THEN ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* For a cyclic extension with generator s: if u is the class of the carry   *)
(* cocycle of (s, h x), then a homomorphism with the Tate-Nakayama formula   *)
(* for u sends x to the class of s. In the trivial group every class is      *)
(* that of s; otherwise the column product at s of the carry cocycle is h x  *)
(* (GROUP_SUM_CARRY_COCYCLE).                                                *)
(* ------------------------------------------------------------------------- *)

let LOCAL_RECIPROCITY_ARTIN_CARRY = prove
 (`!(k:A ring) (l:B ring) h u art s x.
        finite_extension (k,l) h /\ galois_extension (k,l) h /\
        group_homomorphism
          (unit_group k,abelianization(galois_group(k,l) h)) art /\
        (!f s x. f IN u /\ s IN group_carrier(galois_group(k,l) h) /\
                 ring_unit k x /\
                 group_sum (unit_group l) (group_carrier(galois_group(k,l) h))
                   (\t. f (\i. if i = 0 then t else s)) = h x
                 ==> art x =
                     right_coset (galois_group(k,l) h)
                       (derived_subgroup(galois_group(k,l) h)) s) /\
        s IN group_carrier(galois_group(k,l) h) /\
        subgroup_generated (galois_group(k,l) h) {s} = galois_group(k,l) h /\
        ring_unit k x /\
        u = group_cohomology_class (galois_group(k,l) h)
              (zmodule(unit_group l)) (\f x. f x) 2
              (group_carry_cocycle (galois_group(k,l) h)
                (zmodule(unit_group l)) s (h x))
        ==> art x =
            right_coset (galois_group(k,l) h)
              (derived_subgroup(galois_group(k,l) h)) s`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `(h:A->B) x IN
    group_invariants (galois_group(k,l) h) (zmodule(unit_group(l:B ring)))
      (\f x. f x)`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[zmodule; GROUP_INVARIANTS_GALOIS_UNIT_GROUP; IN_IMAGE; FIELD_UNIT;
      finite_extension; field_extension];
    ALL_TAC] THEN
  MP_TAC(SPEC_ALL FINITE_GALOIS_GROUP) THEN
  MP_TAC(SPEC_ALL GROUP_MODULE_ZMODULE_UNIT_GROUP) THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC `G = galois_group(k:A ring,l:B ring) h` THEN
  REPEAT DISCH_TAC THEN
  ASM_CASES_TAC `trivial_group(G:(B->B)group)` THENL
   [MP_TAC(ISPECL
     [`unit_group(k:A ring)`; `abelianization(G:(B->B)group)`;
      `art:A->(B->B)->bool`; `x:A`] GROUP_HOMOMORPHISM_IN_CARRIER) THEN
    FIRST_X_ASSUM(X_CHOOSE_TAC `a:B->B` o
      GEN_REWRITE_RULE I [TRIVIAL_GROUP]) THEN
    ASM_REWRITE_TAC[UNIT_GROUP; ABELIANIZATION; IN_ELIM_THM] THEN
    ASM SET_TAC[];
    ASM_SMT_TAC[GROUP_COHOMOLOGY_CLASS_SELF; GROUP_CARRY_COCYCLE; GROUP_SUM_CARRY_COCYCLE;
      ZMODULE]]);;

(* ------------------------------------------------------------------------- *)
(* The Artin map k^x -> Gal(l/k)^ab of a finite Galois subfield of an        *)
(* algebraic closure: the inverse of the reciprocity isomorphism of the      *)
(* fundamental class, composed with the projection to k^x / N(l^x).          *)
(* ------------------------------------------------------------------------- *)

let local_artin_map = new_definition
 `local_artin_map (k:A ring,c:B ring) (j:A->B) (e:B->bool) =
    @phi. group_epimorphism
            (unit_group k,
             abelianization(galois_group(k,subfield_generated c e) j)) phi /\
          group_kernel
            (unit_group k,
             abelianization(galois_group(k,subfield_generated c e) j)) phi =
          norm_group (k,subfield_generated c e) j /\
          !f s x. f IN local_fundamental_class (k,c) j e /\
                  s IN group_carrier
                         (galois_group(k,subfield_generated c e) j) /\
                  ring_unit k x /\
                  group_sum (unit_group(subfield_generated c e))
                    (group_carrier(galois_group(k,subfield_generated c e) j))
                    (\t. f (\i. if i = 0 then t else s)) = j x
                  ==> phi x =
                      right_coset (galois_group(k,subfield_generated c e) j)
                        (derived_subgroup
                          (galois_group(k,subfield_generated c e) j)) s`;;

let LOCAL_ARTIN_MAP = prove
 (`!(k:A ring) (c:B ring) j e.
        local_field k /\ ring_char k = 0 /\ algebraic_closure (k,c) j /\
        e IN finite_galois_subfields (k,c) j
        ==> group_epimorphism
              (unit_group k,
               abelianization(galois_group(k,subfield_generated c e) j))
              (local_artin_map (k,c) j e) /\
            group_kernel
              (unit_group k,
               abelianization(galois_group(k,subfield_generated c e) j))
              (local_artin_map (k,c) j e) =
            norm_group (k,subfield_generated c e) j /\
            !f s x. f IN local_fundamental_class (k,c) j e /\
                    s IN group_carrier
                           (galois_group(k,subfield_generated c e) j) /\
                    ring_unit k x /\
                    group_sum (unit_group(subfield_generated c e))
                      (group_carrier(galois_group(k,subfield_generated c e) j))
                      (\t. f (\i. if i = 0 then t else s)) = j x
                    ==> local_artin_map (k,c) j e x =
                        right_coset (galois_group(k,subfield_generated c e) j)
                          (derived_subgroup
                            (galois_group(k,subfield_generated c e) j)) s`,
  ASM_SMT_TAC[local_artin_map; LOCAL_RECIPROCITY_ARTIN; LOCAL_FUNDAMENTAL_CLASS;
    IN_FINITE_GALOIS_SUBFIELDS]);;

(* ------------------------------------------------------------------------- *)
(* The Artin symbol of x is the class of an element of the Galois group.     *)
(* ------------------------------------------------------------------------- *)

let LOCAL_ARTIN_MAP_SYMBOL = prove
 (`!(k:A ring) (c:B ring) j e x.
        local_field k /\ ring_char k = 0 /\ algebraic_closure (k,c) j /\
        e IN finite_galois_subfields (k,c) j /\ ring_unit k x
        ==> ?s. s IN group_carrier(galois_group(k,subfield_generated c e) j) /\
                local_artin_map (k,c) j e x =
                right_coset (galois_group(k,subfield_generated c e) j)
                  (derived_subgroup(galois_group(k,subfield_generated c e) j))
                  s`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPEC_ALL LOCAL_ARTIN_MAP) THEN
  ASM_SIMP_TAC[group_epimorphism; group_homomorphism; SUBSET; FORALL_IN_IMAGE; UNIT_GROUP;
    IN_ELIM_THM; ABELIANIZATION]);;

(* ------------------------------------------------------------------------- *)
(* For the unramified extension of degree d, the Artin map sends x to the    *)
(* class of Frob^v(x).                                                       *)
(* ------------------------------------------------------------------------- *)

let LOCAL_ARTIN_MAP_UNRAMIFIED = prove
 (`!(k:A ring) (c:B ring) j d z x.
        local_field k /\ ring_char k = 0 /\ algebraic_closure (k,c) j /\
        0 < d /\ local_frobenius_lift (k,c) j z /\ ring_unit k x
        ==> local_artin_map (k,c) j
              (ring_carrier(local_unramified_extension (k,c) j d)) x =
            right_coset
              (galois_group(k,local_unramified_extension (k,c) j d) j)
              (derived_subgroup
                (galois_group(k,local_unramified_extension (k,c) j d) j))
              (group_zpow
                (galois_group(k,local_unramified_extension (k,c) j d) j)
                (\y. if y IN ring_carrier(local_unramified_extension (k,c) j d)
                     then z y else y)
                (local_valuation k x))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(X_CHOOSE_TAC `t:A` o MATCH_MP LOCAL_UNIFORMIZER_EXISTS) THEN
  MP_TAC(SPEC_ALL LOCAL_FUNDAMENTAL_CLASS_UNRAMIFIED) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(SPEC_ALL LOCAL_UNRAMIFIED_EXTENSION) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(SPEC_ALL LOCAL_UNRAMIFIED_EXTENSION_FROBENIUS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(SPEC_ALL LOCAL_UNIFORMIZER_FACTORIZATION) THEN
  ANTS_TAC THENL
   [ASM_SMT_TAC[LOCAL_FIELD_IMP_FIELD; FIELD_UNIT];
    DISCH_THEN(X_CHOOSE_THEN `w:A` (CONJUNCTS_THEN2 ASSUME_TAC
      ASSUME_TAC))] THEN
  MP_TAC(ISPECL [`k:A ring`; `c:B ring`; `j:A->B`; `d:num`; `w:A`]
    LOCAL_UNRAMIFIED_UNITS_NORMS) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL
   [`k:A ring`; `c:B ring`; `j:A->B`;
    `ring_carrier(local_unramified_extension (k:A ring,c:B ring) j d)`]
    LOCAL_ARTIN_MAP) THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `subfield_generated (c:B ring)
      (ring_carrier(local_unramified_extension (k:A ring,c) j d)) =
    local_unramified_extension (k,c) j d`
  ASSUME_TAC THENL
   [REWRITE_TAC[local_unramified_extension;
                SUBFIELD_GENERATED_BY_SUBFIELD_GENERATED]; ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [IN_FINITE_GALOIS_SUBFIELDS]) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  ABBREV_TAC `L = local_unramified_extension (k:A ring,c:B ring) j d` THEN
  ABBREV_TAC `s = \y:B. if y IN ring_carrier L then (z:B->B) y else y` THEN
  ABBREV_TAC `art = local_artin_map (k:A ring,c:B ring) j (ring_carrier L)` THEN
  ABBREV_TAC `G = galois_group(k:A ring,L:B ring) j` THEN
  ABBREV_TAC `v = local_valuation (k:A ring) x` THEN
  DISCH_THEN(CONJUNCTS_THEN2
   (LABEL_TAC "hom" o MATCH_MP GROUP_EPIMORPHISM_IMP_HOMOMORPHISM)
   (CONJUNCTS_THEN2 (LABEL_TAC "ker") (LABEL_TAC "art"))) THEN
  SUBGOAL_THEN
   `(t:A) IN group_carrier(unit_group k) /\
    (w:A) IN group_carrier(unit_group k) /\
    (art:A->(B->B)->bool) w = group_id(abelianization G)`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[UNIT_GROUP; IN_ELIM_THM; LOCAL_UNIFORMIZER_UNIT] THEN
    UNDISCH_TAC `w IN norm_group (k:A ring,L:B ring) j` THEN
    USE_THEN "ker" (SUBST1_TAC o SYM) THEN
    SIMP_TAC[group_kernel; UNIT_GROUP; IN_ELIM_THM];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(art:A->(B->B)->bool) t = right_coset G (derived_subgroup G) (s:B->B)`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[LOCAL_RECIPROCITY_ARTIN_CARRY; LOCAL_UNIFORMIZER_UNIT];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `right_coset G (derived_subgroup G) (group_zpow G s v) =
    group_zpow (abelianization G)
      (right_coset G (derived_subgroup G) (s:B->B)) v /\
    right_coset G (derived_subgroup G) (s:B->B) IN
    group_carrier(abelianization G)`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[abelianization; QUOTIENT_GROUP_ZPOW; NORMAL_SUBGROUP_DERIVED_SUBGROUP;
      QUOTIENT_GROUP; IN_ELIM_THM] THEN
      EXISTS_TAC `s:B->B` THEN ASM_SIMP_TAC[];
    ASM_SIMP_TAC[]] THEN
  ASM_SMT_TAC[UNIT_GROUP; GROUP_HOMOMORPHISM_MUL; GROUP_HOMOMORPHISM_ZPOW; GROUP_ZPOW;
    GROUP_MUL_LID]);;

(* ------------------------------------------------------------------------- *)
(* A homomorphism that is trivial on the kernel of another one is constant   *)
(* on its fibres.                                                            *)
(* ------------------------------------------------------------------------- *)

let GROUP_HOMOMORPHISMS_KERNEL_IMP_EQ = prove
 (`!(G:A group) (H1:B group) (H2:C group) f1 f2 x y.
        group_homomorphism (G,H1) f1 /\ group_homomorphism (G,H2) f2 /\
        (!z. z IN group_carrier G /\ f1 z = group_id H1
             ==> f2 z = group_id H2) /\
        x IN group_carrier G /\ y IN group_carrier G /\ f1 x = f1 y
        ==> f2 x = f2 y`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `(f1:A->B) y IN group_carrier H1 /\ (f2:A->C) x IN group_carrier H2 /\
    f2 y IN group_carrier H2`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[group_homomorphism; IN_IMAGE]; ALL_TAC] THEN
  ASM_SMT_TAC[GROUP_DIV; GROUP_HOMOMORPHISM_DIV; GROUP_DIV_EQ_ID]);;

(* ------------------------------------------------------------------------- *)
(* The local Artin map and norms: for an intermediate field k' of l/k and    *)
(* y IN k'^x, the Artin symbol [s] of y for l/k' (s IN Gal(l/k')) is also    *)
(* the Artin symbol of N_{k'/k}(y) for l/k.                                  *)
(* ------------------------------------------------------------------------- *)

let LOCAL_ARTIN_MAP_NORM = prove
 (`!(k:A ring) (c:B ring) j e e' y.
        local_field k /\ ring_char k = 0 /\ algebraic_closure (k,c) j /\
        e IN finite_galois_subfields (k,c) j /\
        e' subfield_of c /\ IMAGE j (ring_carrier k) SUBSET e' /\ e' SUBSET e /\
        ring_unit (subfield_generated c e') y
        ==> ?s. s IN group_carrier
                   (galois_group(subfield_generated c e',subfield_generated c e)
                      I) /\
                local_artin_map (subfield_generated c e',c) I e y =
                right_coset
                  (galois_group(subfield_generated c e',subfield_generated c e)
                     I)
                  (derived_subgroup
                    (galois_group(subfield_generated c e',
                                  subfield_generated c e) I))
                  s /\
                local_artin_map (k,c) j e
                  (algebra_norm(k,subfield_generated c e') j y) =
                right_coset (galois_group(k,subfield_generated c e) j)
                  (derived_subgroup (galois_group(k,subfield_generated c e) j))
                  s`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPEC_ALL FINITE_GALOIS_SUBFIELDS_INTERMEDIATE) THEN
  ASM_SIMP_TAC[ALGEBRAIC_CLOSURE_IMP_GALOIS_EXTENSION] THEN STRIP_TAC THEN
  MP_TAC(SPEC_ALL LOCAL_ARTIN_MAP) THEN
  MP_TAC(ISPECL [`subfield_generated (c:B ring) e'`; `c:B ring`; `I:B->B`;
                 `e:B->bool`] LOCAL_ARTIN_MAP) THEN
  MP_TAC(ISPECL [`subfield_generated (c:B ring) e'`; `c:B ring`; `I:B->B`;
                 `e:B->bool`; `y:B`] LOCAL_ARTIN_MAP_SYMBOL) THEN
  MP_TAC(SPEC_ALL LOCAL_FUNDAMENTAL_CLASS_INTERMEDIATE) THEN
  MP_TAC(SPEC_ALL LOCAL_FUNDAMENTAL_CLASS) THEN
  ASM_SIMP_TAC[LOCAL_FIELD_INTERMEDIATE_CLOSURE] THEN
  REPEAT(FIRST_X_ASSUM(STRIP_ASSUME_TAC o
    GEN_REWRITE_RULE I [IN_FINITE_GALOIS_SUBFIELDS])) THEN
  SUBGOAL_THEN `ring_carrier(subfield_generated (c:B ring) e') = e' /\
                ring_carrier(subfield_generated (c:B ring) e) = e`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[CARRIER_SUBFIELD_GENERATED_SUBFIELD]; ALL_TAC] THEN
  ABBREV_TAC `l = subfield_generated (c:B ring) e` THEN
  ABBREV_TAC `k' = subfield_generated (c:B ring) e'` THEN
  ABBREV_TAC `G = galois_group(k:A ring,l:B ring) j` THEN
  ABBREV_TAC `H = galois_group(k':B ring,l:B ring) I` THEN
  STRIP_TAC THEN DISCH_THEN(LABEL_TAC "res") THEN
  DISCH_THEN(X_CHOOSE_THEN `s:B->B` STRIP_ASSUME_TAC) THEN
  DISCH_THEN(CONJUNCTS_THEN2
   (LABEL_TAC "homH" o MATCH_MP GROUP_EPIMORPHISM_IMP_HOMOMORPHISM)
   (CONJUNCTS_THEN2 (LABEL_TAC "kerH") (LABEL_TAC "artH"))) THEN
  DISCH_THEN(CONJUNCTS_THEN2
   (LABEL_TAC "homG" o MATCH_MP GROUP_EPIMORPHISM_IMP_HOMOMORPHISM)
   (CONJUNCTS_THEN2 (LABEL_TAC "kerG") (LABEL_TAC "artG"))) THEN
  EXISTS_TAC `s:B->B` THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`integer_ring`; `G:(B->B)group`;
                 `zmodule(unit_group(l:B ring))`; `\f:B->B x:B. f x`; `2`;
                 `local_fundamental_class (k:A ring,c:B ring) j e`]
    GROUP_COHOMOLOGY_REPRESENTATIVE) THEN
  ANTS_TAC THENL
   [ASM_SMT_TAC[GROUP_MODULE_ZMODULE_UNIT_GROUP; relative_brauer_group;
      galois_unit_cohomology];
    REWRITE_TAC[GROUP_COHOMOLOGY_CLASS_ALT] THEN
    SPEC_TAC(`@f:(num->B->B)->B.
                 f IN local_fundamental_class (k:A ring,c:B ring) j e`,
             `f:(num->B->B)->B`) THEN
    X_GEN_TAC `f:(num->B->B)->B` THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "uf" o SYM)))] THEN
  SUBGOAL_THEN
   `subfield_generated (l:B ring) e' = k' /\ (e':B->bool) subfield_of l`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[SUBFIELD_GENERATED_IDEMPOT_GEN; SUBFIELD_OF_SUBFIELD_GENERATED];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `group_homomorphism (H,G) (\s:B->B. s) /\
    group_carrier H subgroup_of (G:(B->B)group)`
  STRIP_ASSUME_TAC THENL
   [MP_TAC(ISPECL [`j:A->B`; `k:A ring`; `l:B ring`; `e':B->bool`]
      GALOIS_GROUP_INTERMEDIATE_SUBGROUP_GENERATED) THEN
    ASM_SMT_TAC[GROUP_HOMOMORPHISM_FROM_SUBGROUP_GENERATED; GROUP_HOMOMORPHISM_ID;
      SUBGROUP_SUBGROUP_GENERATED];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`j:A->B`; `k:A ring`; `l:B ring`]
    GROUP_MODULE_ZMODULE_UNIT_GROUP) THEN
  MP_TAC(ISPECL [`I:B->B`; `k':B ring`; `l:B ring`]
    GROUP_MODULE_ZMODULE_UNIT_GROUP) THEN
  ASM_REWRITE_TAC[] THEN REPEAT DISCH_TAC THEN
  ABBREV_TAC
   `f' = group_compatible_cochain_map H 2 (\s:B->B. s) (\x:B. x) f` THEN
  SUBGOAL_THEN
   `f' IN group_cocycles H (zmodule(unit_group(l:B ring))) (\f:B->B x:B. f x) 2`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[GROUP_COMPATIBLE_COCHAIN_MAP_COCYCLES; MODULE_HOMOMORPHISM_ID];
    ALL_TAC] THEN
  SUBGOAL_THEN `f' IN local_fundamental_class (k':B ring,c:B ring) I e`
  ASSUME_TAC THENL
   [USE_THEN "res" (SUBST1_TAC o SYM) THEN USE_THEN "uf" SUBST1_TAC THEN
    MP_TAC(ISPECL [`integer_ring`; `H:(B->B)group`; `G:(B->B)group`;
                   `zmodule(unit_group(l:B ring))`; `\f:B->B x:B. f x`;
                   `zmodule(unit_group(l:B ring))`; `\f:B->B x:B. f x`;
                   `\s:B->B. s`; `\x:B. x`; `2`]
      GROUP_COMPATIBLE_COHOMOLOGY_MAP) THEN
    ASM_SMT_TAC[MODULE_HOMOMORPHISM_ID; GROUP_COHOMOLOGY_CLASS_ALT; GROUP_COHOMOLOGY_CLASS_SELF];
    ALL_TAC] THEN
  SUBGOAL_THEN `field(l:B ring) /\ field(k':B ring) /\ field(k:A ring)`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[finite_extension; field_extension]; ALL_TAC] THEN
  ABBREV_TAC
   `z = group_sum (unit_group(l:B ring)) (group_carrier H)
          (\t. (f:(num->B->B)->B) (\i. if i = 0 then t else s))` THEN
  SUBGOAL_THEN
   `group_sum (unit_group(l:B ring)) (group_carrier H)
      (\t. (f':(num->B->B)->B) (\i. if i = 0 then t else s)) = z`
  ASSUME_TAC THENL
   [EXPAND_TAC "z" THEN MATCH_MP_TAC GROUP_SUM_EQ THEN
    X_GEN_TAC `t:B->B` THEN DISCH_TAC THEN EXPAND_TAC "f'" THEN
    REWRITE_TAC[group_compatible_cochain_map; RESTRICTION] THEN
    SUBGOAL_THEN `(\i. if i = 0 then (t:B->B) else s) IN group_tuples H 2`
    (fun th -> REWRITE_TAC[th]) THENL
     [REWRITE_TAC[group_tuples; IN_ELIM_THM] THEN
      GEN_TAC THEN DISCH_TAC THEN COND_CASES_TAC THEN ASM_REWRITE_TAC[];
      AP_TERM_TAC THEN REWRITE_TAC[FUN_EQ_THM; o_THM]];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_unit (k':B ring) z /\ ring_unit (l:B ring) z`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [MP_TAC(ISPECL [`integer_ring`; `H:(B->B)group`;
                     `zmodule(unit_group(l:B ring))`; `\f:B->B x:B. f x`;
                     `f':(num->B->B)->B`; `s:B->B`]
        GROUP_COCYCLE_2_SUM_INVARIANT) THEN
      ASM_SMT_TAC[FINITE_GALOIS_GROUP; zmodule; GROUP_INVARIANTS_GALOIS_UNIT_GROUP; IN_IMAGE;
        FIELD_UNIT;
        I_THM];
      EXPAND_TAC "z" THEN
      REWRITE_TAC[REWRITE_RULE[UNIT_GROUP; IN_ELIM_THM]
        (ISPEC `unit_group(l:B ring)` GROUP_SUM)]];
    ALL_TAC] THEN
  REMOVE_THEN "artH" (MP_TAC o
    SPECL [`f':(num->B->B)->B`; `s:B->B`; `z:B`]) THEN
  ASM_REWRITE_TAC[I_THM] THEN DISCH_TAC THEN
  SUBGOAL_THEN `group_mul (G:(B->B)group) = (o)` ASSUME_TAC THENL
   [EXPAND_TAC "G" THEN REWRITE_TAC[GALOIS_GROUP]; ALL_TAC] THEN
  SUBGOAL_THEN `FINITE(group_carrier(G:(B->B)group))` ASSUME_TAC THENL
   [EXPAND_TAC "G" THEN ASM_SIMP_TAC[FINITE_GALOIS_GROUP]; ALL_TAC] THEN
  MP_TAC(ISPECL [`G:(B->B)group`; `group_carrier(H:(B->B)group)`]
    EXISTS_LEFT_TRANSVERSAL) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `R:(B->B)->bool` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `(s:B->B) IN group_carrier G` ASSUME_TAC THENL
   [ASM_SMT_TAC[SUBGROUP_OF_IMP_SUBSET];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`integer_ring`; `G:(B->B)group`;
                 `zmodule(unit_group(l:B ring))`; `\f:B->B x:B. f x`;
                 `f:(num->B->B)->B`; `group_carrier(H:(B->B)group)`;
                 `R:(B->B)->bool`; `s:B->B`]
    GROUP_COCYCLE_2_SUM_TRANSVERSAL) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; REWRITE_TAC[ZMODULE] THEN DISCH_TAC] THEN
  MP_TAC(ISPECL [`j:A->B`; `k:A ring`; `l:B ring`; `e':B->bool`;
                 `R:(B->B)->bool`; `z:B`] ALGEBRA_NORM_GALOIS_TRANSVERSAL) THEN
  ANTS_TAC THENL
   [ASM_SMT_TAC[RING_UNIT_IN_CARRIER];
    ASM_REWRITE_TAC[] THEN DISCH_TAC] THEN
  SUBGOAL_THEN `ring_homomorphism(k:A ring,k':B ring) j` ASSUME_TAC THENL
   [ASM_SMT_TAC[finite_extension; field_extension;
                  RING_MONOMORPHISM_IMP_HOMOMORPHISM];
    ALL_TAC] THEN
  SUBGOAL_THEN `!x:B. x IN ring_carrier k'
                      ==> (ring_unit k (algebra_norm(k:A ring,k') j x) <=>
                           ring_unit k' x)`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[ALGEBRA_NORM_UNIT; FINITE_EXTENSION_FREE_BASIS];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `local_artin_map (k:A ring,c:B ring) j e (algebra_norm(k,k':B ring) j z) =
    right_coset G (derived_subgroup G) (s:B->B)`
  ASSUME_TAC THENL
   [USE_THEN "artG" MATCH_MP_TAC THEN EXISTS_TAC `f:(num->B->B)->B` THEN
    ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [ASM_SMT_TAC[RING_UNIT_IN_CARRIER];
      MATCH_MP_TAC UNIT_GROUP_SUM THEN CONJ_TAC THENL
       [ASM_SMT_TAC[FINITE_SUBSET]; ALL_TAC] THEN
      X_GEN_TAC `x:B->B` THEN DISCH_TAC THEN BETA_TAC THEN
      MATCH_MP_TAC RING_UNIT_HOMOMORPHIC_IMAGE THEN
      EXISTS_TAC `l:B ring` THEN ASM_REWRITE_TAC[] THEN
      SUBGOAL_THEN `(x:B->B) IN group_carrier G` MP_TAC THENL
       [ASM SET_TAC[]; ALL_TAC] THEN
      EXPAND_TAC "G" THEN REWRITE_TAC[GALOIS_GROUP; IN_ELIM_THM] THEN
      MESON_TAC[ring_automorphism; RING_ISOMORPHISM_IMP_HOMOMORPHISM]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `group_homomorphism (unit_group k',unit_group k)
      (algebra_norm (k:A ring,k':B ring) j)`
  ASSUME_TAC THENL
   [REWRITE_TAC[GROUP_HOMOMORPHISM; SUBSET; FORALL_IN_IMAGE; UNIT_GROUP;
                IN_ELIM_THM] THEN
    ASM_SIMP_TAC[ALGEBRA_NORM_MUL; RING_UNIT_IN_CARRIER];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`unit_group(k':B ring)`; `abelianization(H:(B->B)group)`;
    `abelianization(G:(B->B)group)`;
    `local_artin_map (k':B ring,c:B ring) I e`;
    `local_artin_map (k:A ring,c:B ring) j e o algebra_norm (k,k':B ring) j`;
    `y:B`; `z:B`] GROUP_HOMOMORPHISMS_KERNEL_IMP_EQ) THEN
  ASM_REWRITE_TAC[o_THM; UNIT_GROUP; IN_ELIM_THM] THEN
  DISCH_THEN MATCH_MP_TAC THEN CONJ_TAC THENL
   [ASM_SIMP_TAC[GROUP_HOMOMORPHISM_COMPOSE];
    ALL_TAC] THEN
  X_GEN_TAC `v:B` THEN STRIP_TAC THEN
  SUBGOAL_THEN `(v:B) IN norm_group (k',l) I` MP_TAC THENL
   [USE_THEN "kerH" (SUBST1_TAC o SYM) THEN
    REWRITE_TAC[group_kernel; UNIT_GROUP; IN_ELIM_THM] THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[norm_group; IN_ELIM_THM] THEN
  DISCH_THEN(X_CHOOSE_THEN `w:B` (CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC)) THEN
  SUBGOAL_THEN
   `algebra_norm (k:A ring,k':B ring) j (algebra_norm (k',l:B ring) I w) =
    algebra_norm (k,l) j w`
  SUBST1_TAC THENL
   [ASM_SMT_TAC[ALGEBRA_TRACE_NORM_TOWER; I_O_ID; RING_UNIT_IN_CARRIER;
      finite_extension];
    ALL_TAC] THEN
  USE_THEN "kerG" (MP_TAC o SPEC `algebra_norm(k:A ring,l:B ring) j w` o
    GEN_REWRITE_RULE I [EXTENSION]) THEN
  REWRITE_TAC[group_kernel; norm_group; IN_ELIM_THM] THEN
  ASM_SMT_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The setting of the tower theorems: finite Galois subfields e SUBSET e' of *)
(* c, the fields l = subfield_generated c e, l' = subfield_generated c e',   *)
(* and the restriction of Gal(l'/k) onto Gal(l/k) with kernel Gal(l'/l).     *)
(* ------------------------------------------------------------------------- *)

let LOCAL_ARTIN_MAP_TOWER_SETTING = prove
 (`!(k:A ring) (c:B ring) j e e'.
        ring_char k = 0 /\ algebraic_closure (k,c) j /\
        e IN finite_galois_subfields (k,c) j /\
        e' IN finite_galois_subfields (k,c) j /\ e SUBSET e'
        ==> galois_extension(k,c) j /\ field k /\ field c /\
            e subfield_of c /\ IMAGE j (ring_carrier k) SUBSET e /\
            e' subfield_of c /\ IMAGE j (ring_carrier k) SUBSET e' /\
            ring_carrier(subfield_generated c e) = e /\
            ring_carrier(subfield_generated c e') = e' /\
            finite_extension(k,subfield_generated c e) j /\
            galois_extension(k,subfield_generated c e) j /\
            finite_extension(k,subfield_generated c e') j /\
            galois_extension(k,subfield_generated c e') j /\
            e' IN finite_galois_subfields (subfield_generated c e,c) I /\
            finite_extension
             (subfield_generated c e,subfield_generated c e') I /\
            galois_extension
             (subfield_generated c e,subfield_generated c e') I /\
            group_epimorphism
             (galois_group(k,subfield_generated c e') j,
              galois_group(k,subfield_generated c e) j)
             (\f x. if x IN e then f x else x) /\
            group_kernel
             (galois_group(k,subfield_generated c e') j,
              galois_group(k,subfield_generated c e) j)
             (\f x. if x IN e then f x else x) =
            group_carrier
             (galois_group(subfield_generated c e,subfield_generated c e') I)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `c:B ring`; `j:A->B`; `e':B->bool`; `e:B->bool`]
    FINITE_GALOIS_SUBFIELDS_INTERMEDIATE) THEN
  MP_TAC(ISPECL [`j:A->B`; `k:A ring`; `subfield_generated (c:B ring) e'`;
                 `e:B->bool`] GALOIS_GROUP_RESTRICTION) THEN
  ASM_SMT_TAC[IN_FINITE_GALOIS_SUBFIELDS; SUBFIELD_GENERATED_SUBFIELD_GENERATED;
    SUBFIELD_OF_SUBFIELD_GENERATED; CARRIER_SUBFIELD_GENERATED_SUBFIELD;
    GALOIS_IMP_NORMAL_EXTENSION; GALOIS_IMP_FIELD_EXTENSION; field_extension;
      ALGEBRAIC_CLOSURE_IMP_GALOIS_EXTENSION]);;

(* ------------------------------------------------------------------------- *)
(* The step of the tower theorems. Let w have the Artin symbols [u] for l'/k *)
(* and [u|_l] for l/k. If the Artin symbol of x for l/k is the a-th power of *)
(* that of w and its symbol for l'/k is [s'], then its symbol for l/k is     *)
(* [s'|_l]: x / w^a is a norm N(z) from l, the Artin symbol of N(z) for l'/k *)
(* is the class of an element of Gal(l'/l) (LOCAL_ARTIN_MAP_NORM), and the   *)
(* restriction induces a homomorphism of Gal(l'/k)^ab into Gal(l/k)^ab.      *)
(* ------------------------------------------------------------------------- *)

let LOCAL_ARTIN_MAP_TOWER_STEP = prove
 (`!(k:A ring) (c:B ring) j e e' x w a s' u.
        local_field k /\ ring_char k = 0 /\ algebraic_closure (k,c) j /\
        e IN finite_galois_subfields (k,c) j /\
        e' IN finite_galois_subfields (k,c) j /\ e SUBSET e' /\
        ring_unit k x /\ ring_unit k w /\
        s' IN group_carrier(galois_group(k,subfield_generated c e') j) /\
        u IN group_carrier(galois_group(k,subfield_generated c e') j) /\
        local_artin_map (k,c) j e' x =
        right_coset (galois_group(k,subfield_generated c e') j)
          (derived_subgroup (galois_group(k,subfield_generated c e') j)) s' /\
        local_artin_map (k,c) j e' w =
        right_coset (galois_group(k,subfield_generated c e') j)
          (derived_subgroup (galois_group(k,subfield_generated c e') j)) u /\
        local_artin_map (k,c) j e w =
        right_coset (galois_group(k,subfield_generated c e) j)
          (derived_subgroup (galois_group(k,subfield_generated c e) j))
          (\y. if y IN e then u y else y) /\
        local_artin_map (k,c) j e x =
        group_pow (abelianization(galois_group(k,subfield_generated c e) j))
          (local_artin_map (k,c) j e w) a
        ==> local_artin_map (k,c) j e x =
            right_coset (galois_group(k,subfield_generated c e) j)
              (derived_subgroup (galois_group(k,subfield_generated c e) j))
              (\y. if y IN e then s' y else y)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPEC_ALL LOCAL_ARTIN_MAP_TOWER_SETTING) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `c:B ring`; `j:A->B`; `e':B->bool`]
    LOCAL_ARTIN_MAP) THEN
  MP_TAC(SPEC_ALL LOCAL_ARTIN_MAP) THEN ASM_REWRITE_TAC[] THEN
  ABBREV_TAC `G = galois_group(k:A ring,subfield_generated (c:B ring) e) j` THEN
  ABBREV_TAC
   `G' = galois_group(k:A ring,subfield_generated (c:B ring) e') j` THEN
  DISCH_THEN(CONJUNCTS_THEN2
   (LABEL_TAC "A" o MATCH_MP GROUP_EPIMORPHISM_IMP_HOMOMORPHISM)
   (LABEL_TAC "ker" o CONJUNCT1)) THEN
  DISCH_THEN(LABEL_TAC "A'" o MATCH_MP GROUP_EPIMORPHISM_IMP_HOMOMORPHISM o
    CONJUNCT1) THEN
  MP_TAC(ISPECL
   [`G':(B->B)group`; `abelianization(G:(B->B)group)`;
    `right_coset G (derived_subgroup G) o
     (\f x:B. if x IN e then (f:B->B) x else x)`]
   GROUP_HOMOMORPHISM_ABELIANIZATION) THEN
  ANTS_TAC THENL
   [ASM_SMT_TAC[ABELIAN_ABELIANIZATION; GROUP_HOMOMORPHISM_COMPOSE;
      GROUP_EPIMORPHISM_IMP_HOMOMORPHISM; GROUP_EPIMORPHISM_ABELIANIZATION];
    REWRITE_TAC[o_THM]] THEN
  DISCH_THEN(X_CHOOSE_THEN `g:((B->B)->bool)->(B->B)->bool`
   (CONJUNCTS_THEN2 (LABEL_TAC "g") ASSUME_TAC)) THEN
  SUBGOAL_THEN
   `(x:A) IN group_carrier(unit_group k) /\ w IN group_carrier(unit_group k) /\
    right_coset G' (derived_subgroup G') (u:B->B) IN
    group_carrier(abelianization G')`
  STRIP_ASSUME_TAC THENL
   [ASM_REWRITE_TAC[UNIT_GROUP; ABELIANIZATION; IN_ELIM_THM] THEN
    ASM_MESON_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`unit_group(k:A ring)`; `abelianization(G:(B->B)group)`;
    `abelianization(G:(B->B)group)`; `local_artin_map (k:A ring,c:B ring) j e`;
    `(g:((B->B)->bool)->(B->B)->bool) o
     local_artin_map (k:A ring,c:B ring) j e'`;
    `x:A`; `group_pow (unit_group k) (w:A) a`]
   GROUP_HOMOMORPHISMS_KERNEL_IMP_EQ) THEN
  ASM_SIMP_TAC[GROUP_HOMOMORPHISM_COMPOSE; GROUP_POW; GROUP_HOMOMORPHISM_POW;
               o_THM] THEN
  ANTS_TAC THENL [ALL_TAC; MESON_TAC[]] THEN
  X_GEN_TAC `y:A` THEN STRIP_TAC THEN
  SUBGOAL_THEN `(y:A) IN norm_group (k,subfield_generated (c:B ring) e) j`
  MP_TAC THENL
   [USE_THEN "ker" (SUBST1_TAC o SYM) THEN
    REWRITE_TAC[group_kernel; IN_ELIM_THM] THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[norm_group; IN_ELIM_THM] THEN
  DISCH_THEN(X_CHOOSE_THEN `z:B` (CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC)) THEN
  MP_TAC(ISPECL [`k:A ring`; `c:B ring`; `j:A->B`; `e':B->bool`; `e:B->bool`;
                 `z:B`] LOCAL_ARTIN_MAP_NORM) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `t:B->B`
   (CONJUNCTS_THEN2 MP_TAC (SUBST1_TAC o CONJUNCT2))) THEN
  FIRST_ASSUM(fun th -> GEN_REWRITE_TAC (LAND_CONV o RAND_CONV) [SYM th]) THEN
  REWRITE_TAC[group_kernel; IN_ELIM_THM] THEN ASM_SMT_TAC[ABELIANIZATION_COSET_EQ_ID; GROUP_ID;
    IN_SUBGROUP_ID; SUBGROUP_DERIVED_SUBGROUP]);;

(* ------------------------------------------------------------------------- *)
(* The local Artin map in towers, when the bottom extension l/k is cyclic:   *)
(* for l SUBSET l' finite Galois over k and x IN k^x, if the Artin symbol of *)
(* x for l'/k is [s'] then its Artin symbol for l/k is [s'|_l]. Via the      *)
(* character formula, inflation of fundamental classes                       *)
(* (LOCAL_FUNDAMENTAL_CLASS_INFLATION) and LOCAL_ARTIN_MAP_TOWER_STEP.       *)
(* ------------------------------------------------------------------------- *)

let LOCAL_ARTIN_MAP_TOWER_CYCLIC = prove
 (`!(k:A ring) (c:B ring) j e e' q x s'.
        local_field k /\ ring_char k = 0 /\ algebraic_closure (k,c) j /\
        e IN finite_galois_subfields (k,c) j /\
        e' IN finite_galois_subfields (k,c) j /\ e SUBSET e' /\
        q IN group_carrier(galois_group(k,subfield_generated c e) j) /\
        subgroup_generated (galois_group(k,subfield_generated c e) j) {q} =
        galois_group(k,subfield_generated c e) j /\
        ring_unit k x /\
        s' IN group_carrier(galois_group(k,subfield_generated c e') j) /\
        local_artin_map (k,c) j e' x =
        right_coset (galois_group(k,subfield_generated c e') j)
          (derived_subgroup (galois_group(k,subfield_generated c e') j)) s'
        ==> local_artin_map (k,c) j e x =
            right_coset (galois_group(k,subfield_generated c e) j)
              (derived_subgroup (galois_group(k,subfield_generated c e) j))
              (\y. if y IN e then s' y else y)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPEC_ALL LOCAL_ARTIN_MAP_TOWER_SETTING) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  ABBREV_TAC `G = galois_group(k:A ring,subfield_generated (c:B ring) e) j` THEN
  ABBREV_TAC `G' = galois_group(k:A ring,subfield_generated (c:B ring) e') j` THEN
  ABBREV_TAC `rho = \f x:B. if x IN e then (f:B->B) x else x` THEN
  SUBGOAL_THEN
   `CARD(group_kernel(G',G) (rho:(B->B)->B->B)) =
    extension_degree(subfield_generated (c:B ring) e,subfield_generated c e') I`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[GALOIS_EXTENSION_EQ_CARD];
    ALL_TAC] THEN
  MP_TAC(SPEC_ALL LOCAL_FUNDAMENTAL_CLASS) THEN
  MP_TAC(ISPECL [`k:A ring`; `c:B ring`; `j:A->B`; `e':B->bool`]
    LOCAL_FUNDAMENTAL_CLASS) THEN
  ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
  MP_TAC(SPEC_ALL LOCAL_FUNDAMENTAL_CLASS_INFLATION) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN `?sg. sg IN group_carrier G' /\ (rho:(B->B)->B->B) sg = q`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[group_epimorphism; IN_IMAGE];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`integer_ring`; `G':(B->B)group`;
                 `zmodule(unit_group(subfield_generated (c:B ring) e'))`;
                 `\f:B->B x:B. f x`; `2`;
                 `local_fundamental_class (k:A ring,c:B ring) j e'`]
    GROUP_COHOMOLOGY_REPRESENTATIVE) THEN
  ANTS_TAC THENL
   [ASM_SMT_TAC[GROUP_MODULE_ZMODULE_UNIT_GROUP; relative_brauer_group; galois_unit_cohomology];
    REWRITE_TAC[GROUP_COHOMOLOGY_CLASS_ALT] THEN
    SPEC_TAC(`@f:(num->B->B)->B.
                 f IN local_fundamental_class (k:A ring,c:B ring) j e'`,
             `f':(num->B->B)->B`) THEN
    X_GEN_TAC `f':(num->B->B)->B` THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "uf" o SYM)))] THEN
  SUBGOAL_THEN
   `?x0. ring_unit k x0 /\
         group_sum (unit_group(subfield_generated (c:B ring) e')) (group_carrier G')
           (\t. (f':(num->B->B)->B) (\i. if i = 0 then t else sg)) = (j:A->B) x0`
  STRIP_ASSUME_TAC THENL
   [MP_TAC(ISPECL [`integer_ring`; `G':(B->B)group`;
                   `zmodule(unit_group(subfield_generated (c:B ring) e'))`;
                   `\f:B->B x:B. f x`; `f':(num->B->B)->B`; `sg:B->B`]
      GROUP_COCYCLE_2_SUM_INVARIANT) THEN
    ASM_SMT_TAC[GROUP_MODULE_ZMODULE_UNIT_GROUP; FINITE_GALOIS_GROUP; zmodule;
      GROUP_INVARIANTS_GALOIS_UNIT_GROUP; IN_IMAGE; FIELD_UNIT];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `c:B ring`; `j:A->B`; `e':B->bool`]
    LOCAL_ARTIN_MAP) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(MP_TAC o SPECL [`f':(num->B->B)->B`; `sg:B->B`; `x0:A`] o
    CONJUNCT2 o CONJUNCT2) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`integer_ring`; `G':(B->B)group`;
                 `zmodule(unit_group(subfield_generated (c:B ring) e'))`;
                 `\f:B->B x:B. f x`; `G:(B->B)group`;
                 `rho:(B->B)->B->B`; `q:B->B`; `sg:B->B`; `f':(num->B->B)->B`]
    GROUP_COCYCLE_2_SUM_CHARACTER_CARRY) THEN
  ANTS_TAC THENL
   [ASM_SMT_TAC[GROUP_MODULE_ZMODULE_UNIT_GROUP; FINITE_GALOIS_GROUP];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[ZMODULE] THEN
  REMOVE_THEN "uf" (SUBST1_TAC o SYM) THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `module_homomorphism integer_ring
     (zmodule(unit_group(subfield_generated (c:B ring) e)),
      zmodule(unit_group(subfield_generated c e'))) (\x:B. x)`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[zmodule; I_DEF; RING_HOMOMORPHISM_UNIT_GROUP_MODULE; finite_extension;
     field_extension; RING_MONOMORPHISM_IMP_HOMOMORPHISM];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`integer_ring`; `G':(B->B)group`; `G:(B->B)group`;
                 `zmodule(unit_group(subfield_generated (c:B ring) e))`;
                 `\f:B->B x:B. f x`;
                 `zmodule(unit_group(subfield_generated (c:B ring) e'))`;
                 `\f:B->B x:B. f x`; `rho:(B->B)->B->B`; `\x:B. x`; `2`]
    GROUP_COMPATIBLE_COHOMOLOGY_MAP) THEN
  ANTS_TAC THENL
   [MAP_EVERY EXPAND_TAC ["G"; "G'"; "rho"] THEN
    ASM_REWRITE_TAC[GROUP_MODULE_ZMODULE_UNIT_GROUP; ZMODULE] THEN
    CONJ_TAC THENL
     [ASM_SMT_TAC[group_epimorphism];
      ALL_TAC] THEN
    ASM_SIMP_TAC[UNIT_GROUP; IN_ELIM_THM; ring_unit];
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
     (ASSUME_TAC o REWRITE_RULE[GROUP_COHOMOLOGY_CLASS_ALT]))] THEN
  ABBREV_TAC
   `c0 = group_carry_cocycle G (zmodule(unit_group(subfield_generated (c:B ring) e)))
           (q:B->B) ((j:A->B) x0)` THEN
  SUBGOAL_THEN
   `c0 IN group_cocycles G (zmodule(unit_group(subfield_generated (c:B ring) e)))
            (\f:B->B x:B. f x) 2`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[GROUP_CARRY_COCYCLE; GROUP_MODULE_ZMODULE_UNIT_GROUP; FINITE_GALOIS_GROUP;
      zmodule; GROUP_INVARIANTS_GALOIS_UNIT_GROUP; IN_IMAGE; FIELD_UNIT];
    ALL_TAC] THEN
  SUBGOAL_THEN `group_homomorphism(G',G) (rho:(B->B)->B->B) /\
                FINITE(group_carrier(G:(B->B)group))`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[group_epimorphism; FINITE_GALOIS_GROUP];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `local_fundamental_class (k:A ring,c:B ring) j e =
    group_cohomology_class G (zmodule(unit_group(subfield_generated c e)))
      (\f:B->B x:B. f x) 2 c0`
  ASSUME_TAC THENL
   [MP_TAC(SPEC_ALL BRAUER_INFLATION) THEN
    ASM_REWRITE_TAC[group_monomorphism] THEN
    DISCH_THEN(MATCH_MP_TAC o CONJUNCT2) THEN
    SUBGOAL_THEN
     `group_cohomology_class G (zmodule(unit_group(subfield_generated c e)))
        (\f:B->B x:B. f x) 2 c0 IN
      group_carrier
       (relative_brauer_group (k:A ring,subfield_generated (c:B ring) e) j)`
    ASSUME_TAC THENL
     [ASM_SMT_TAC[relative_brauer_group; galois_unit_cohomology;
        GROUP_COHOMOLOGY_CLASS_IN_CARRIER; GROUP_MODULE_ZMODULE_UNIT_GROUP];
      ALL_TAC] THEN
    CONJ_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    CONJ_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    MAP_EVERY (fun t ->
      MP_TAC(ISPECL [`k:A ring`; `c:B ring`; `j:A->B`; `e:B->bool`;
                     `e':B->bool`; t] BRAUER_INFLATION_TRANSITION) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN(SUBST1_TAC o SYM)])
     [`local_fundamental_class (k:A ring,c:B ring) j e`;
      `group_cohomology_class G
         (zmodule(unit_group(subfield_generated (c:B ring) e)))
         (\f:B->B x:B. f x) 2 c0`] THEN
    AP_TERM_TAC THEN
    ASM_SIMP_TAC[relative_brauer_group; galois_unit_cohomology;
                 GROUP_COHOMOLOGY_CLASS_ALT] THEN
    AP_TERM_TAC THEN ASM_SMT_TAC[GROUP_CARRY_COCYCLE_COMPATIBLE_INDEX; RESTRICTION_EXTENSION;
      ZMODULE; UNIT_GROUP; SUBFIELD_GENERATED];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `local_artin_map (k:A ring,c:B ring) j e x0 =
    right_coset G (derived_subgroup G) (q:B->B)`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[LOCAL_ARTIN_MAP; GROUP_EPIMORPHISM_IMP_HOMOMORPHISM;
      LOCAL_RECIPROCITY_ARTIN_CARRY];
    ALL_TAC] THEN
  MP_TAC(SPEC_ALL LOCAL_ARTIN_MAP_SYMBOL) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `g:B->B` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL [`G:(B->B)group`; `q:B->B`] GROUP_DISCRETE_LOG) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SPEC `g:B->B` o CONJUNCT1) THEN ASM_REWRITE_TAC[] THEN
  ABBREV_TAC `a = group_discrete_log G (q:B->B) g` THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`k:A ring`; `c:B ring`; `j:A->B`; `e:B->bool`; `e':B->bool`; `x:A`;
    `x0:A`; `a:num`; `s':B->B`; `sg:B->B`]
   LOCAL_ARTIN_MAP_TOWER_STEP) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN CONJ_TAC THENL
   [ASM_SMT_TAC[];
    MP_TAC(ISPEC `G:(B->B)group` GROUP_EPIMORPHISM_ABELIANIZATION) THEN
    DISCH_THEN(MP_TAC o SPECL [`q:B->B`; `a:num`] o
      MATCH_MP GROUP_HOMOMORPHISM_POW o
      MATCH_MP GROUP_EPIMORPHISM_IMP_HOMOMORPHISM) THEN
    ASM_SIMP_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* The local Artin map in towers: for l SUBSET l' finite Galois over a local *)
(* field k of characteristic 0 and x IN k^x, if the Artin symbol of x for    *)
(* l'/k is [s'] then its Artin symbol for l/k is [s'|_l]. Reduction to the   *)
(* cyclic case over the fixed field of <s>, s the Artin symbol of x for l/k, *)
(* by norms (LOCAL_ARTIN_MAP_NORM) and LOCAL_ARTIN_MAP_TOWER_STEP.           *)
(* ------------------------------------------------------------------------- *)

let LOCAL_ARTIN_MAP_TOWER = prove
 (`!(k:A ring) (c:B ring) j e e' x s'.
        local_field k /\ ring_char k = 0 /\ algebraic_closure (k,c) j /\
        e IN finite_galois_subfields (k,c) j /\
        e' IN finite_galois_subfields (k,c) j /\ e SUBSET e' /\
        ring_unit k x /\
        s' IN group_carrier(galois_group(k,subfield_generated c e') j) /\
        local_artin_map (k,c) j e' x =
        right_coset (galois_group(k,subfield_generated c e') j)
          (derived_subgroup (galois_group(k,subfield_generated c e') j)) s'
        ==> local_artin_map (k,c) j e x =
            right_coset (galois_group(k,subfield_generated c e) j)
              (derived_subgroup (galois_group(k,subfield_generated c e) j))
              (\y. if y IN e then s' y else y)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPEC_ALL LOCAL_ARTIN_MAP_TOWER_SETTING) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(SPEC_ALL LOCAL_ARTIN_MAP_SYMBOL) THEN ASM_REWRITE_TAC[] THEN
  ABBREV_TAC `G = galois_group(k:A ring,subfield_generated (c:B ring) e) j` THEN
  ABBREV_TAC
   `G' = galois_group(k:A ring,subfield_generated (c:B ring) e') j` THEN
  DISCH_THEN(X_CHOOSE_THEN `s:B->B` STRIP_ASSUME_TAC) THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP GROUP_EPIMORPHISM_IMP_HOMOMORPHISM) THEN
  REWRITE_TAC[group_homomorphism; SUBSET; FORALL_IN_IMAGE] THEN
  DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  MP_TAC(ISPECL [`j:A->B`; `k:A ring`; `subfield_generated (c:B ring) e`;
                 `group_carrier(subgroup_generated G {s:B->B})`]
    GALOIS_GROUP_FIXED_FIELD) THEN
  ASM_REWRITE_TAC[SUBGROUP_SUBGROUP_GENERATED] THEN
  ABBREV_TAC
   `eC = fixed_field (subfield_generated (c:B ring) e)
           (group_carrier(subgroup_generated G {s:B->B}))` THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "fix"))) THEN
  SUBGOAL_THEN `(eC:B->bool) SUBSET e /\ eC subfield_of c`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[FIXED_FIELD_SUBSET; SUBFIELD_OF_SUBFIELD_GENERATED_REV];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `subfield_generated (subfield_generated (c:B ring) e) eC =
    subfield_generated c eC`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[SUBFIELD_GENERATED_SUBFIELD_GENERATED;
                 SET_RULE `(eC:B->bool) SUBSET e ==> e INTER eC = eC`];
    ALL_TAC] THEN
  REMOVE_THEN "fix" MP_TAC THEN ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  ABBREV_TAC `kC = subfield_generated (c:B ring) eC` THEN
  MP_TAC(ISPECL [`k:A ring`; `c:B ring`; `j:A->B`; `e:B->bool`; `eC:B->bool`]
    FINITE_GALOIS_SUBFIELDS_INTERMEDIATE) THEN
  MP_TAC(ISPECL [`k:A ring`; `c:B ring`; `j:A->B`; `e':B->bool`; `eC:B->bool`]
    FINITE_GALOIS_SUBFIELDS_INTERMEDIATE) THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `(eC:B->bool) SUBSET e'` ASSUME_TAC THENL
   [ASM_SMT_TAC[]; ASM_REWRITE_TAC[]] THEN
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `c:B ring`; `j:A->B`; `eC:B->bool`]
    LOCAL_FIELD_INTERMEDIATE_CLOSURE) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `galois_group(kC,subfield_generated (c:B ring) e) I =
    subgroup_generated G {s:B->B}`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[GALOIS_GROUP_INTERMEDIATE_SUBGROUP_GENERATED; GROUPS_EQ; SUBGROUP_GENERATED;
     CARRIER_SUBGROUP_GENERATED_SUBGROUP];
    ALL_TAC] THEN
  ABBREV_TAC `Hs = subgroup_generated G {s:B->B}` THEN
  SUBGOAL_THEN `(s:B->B) IN group_carrier Hs` ASSUME_TAC THENL
   [EXPAND_TAC "Hs" THEN ASM_SIMP_TAC[SUBGROUP_GENERATED_INC; IN_SING; SUBSET];
    ALL_TAC] THEN
  SUBGOAL_THEN `subgroup_generated Hs {s:B->B} = Hs` ASSUME_TAC THENL
   [EXPAND_TAC "Hs" THEN SIMP_TAC[SUBGROUP_GENERATED_IDEMPOT; SUBSET_REFL];
    ALL_TAC] THEN
  SUBGOAL_THEN `abelian_group(Hs:(B->B)group)` ASSUME_TAC THENL
   [ASM_SIMP_TAC[CYCLIC_IMP_ABELIAN_GROUP; cyclic_group];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `?y. ring_unit kC y /\
        local_artin_map (kC:B ring,c:B ring) I e y =
        right_coset Hs (derived_subgroup Hs) (s:B->B)`
  STRIP_ASSUME_TAC THENL
   [MP_TAC(ISPECL [`kC:B ring`; `c:B ring`; `I:B->B`; `e:B->bool`]
      LOCAL_ARTIN_MAP) THEN
    ASM_REWRITE_TAC[group_epimorphism] THEN
    DISCH_THEN(MP_TAC o
      SPEC `right_coset Hs (derived_subgroup Hs) (s:B->B)` o
      GEN_REWRITE_RULE I [EXTENSION] o CONJUNCT2 o CONJUNCT1) THEN
    REWRITE_TAC[IN_IMAGE; ABELIANIZATION; IN_ELIM_THM; UNIT_GROUP] THEN
    ASM_MESON_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!u v:B->B. u IN group_carrier Hs /\ v IN group_carrier Hs /\
               right_coset Hs (derived_subgroup Hs) u =
               right_coset Hs (derived_subgroup Hs) v ==> u = v`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`Hs:(B->B)group`; `derived_subgroup(Hs:(B->B)group)`;
                   `u:B->B`; `v:B->B`] RIGHT_COSET_EQ) THEN
    ASM_SMT_TAC[SUBGROUP_DERIVED_SUBGROUP; DERIVED_SUBGROUP_EQ_TRIVIAL; GROUP_DIV_EQ_ID];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `c:B ring`; `j:A->B`; `e:B->bool`; `eC:B->bool`;
                 `y:B`] LOCAL_ARTIN_MAP_NORM) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `t1:B->B` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL [`k:A ring`; `c:B ring`; `j:A->B`; `e':B->bool`; `eC:B->bool`;
                 `y:B`] LOCAL_ARTIN_MAP_NORM) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `t2:B->B` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `(t1:B->B) = s` SUBST_ALL_TAC THENL
   [ASM_SMT_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(t2:B->B) IN group_carrier G' /\ (!z:B. z IN eC ==> t2 z = z)`
  STRIP_ASSUME_TAC THENL
   [MP_TAC(ISPECL [`j:A->B`; `t2:B->B`; `k:A ring`;
                   `subfield_generated (c:B ring) e'`; `eC:B->bool`]
      IN_GALOIS_GROUP_INTERMEDIATE) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[SUBFIELD_OF_SUBFIELD_GENERATED_EQ] THEN ASM SET_TAC[];
      ALL_TAC] THEN
    ASM_SIMP_TAC[SUBFIELD_GENERATED_SUBFIELD_GENERATED;
                 SET_RULE `(eC:B->bool) SUBSET e' ==> e' INTER eC = eC`] THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(\z:B. if z IN e then (t2:B->B) z else z) IN group_carrier Hs`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`j:A->B`; `\z:B. if z IN e then (t2:B->B) z else z`;
                   `k:A ring`; `subfield_generated (c:B ring) e`; `eC:B->bool`]
      IN_GALOIS_GROUP_INTERMEDIATE) THEN
    ASM_SIMP_TAC[COND_ID];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`kC:B ring`; `c:B ring`; `I:B->B`; `e:B->bool`; `e':B->bool`;
                 `s:B->B`; `y:B`; `t2:B->B`] LOCAL_ARTIN_MAP_TOWER_CYCLIC) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN `(\z:B. if z IN e then (t2:B->B) z else z) = s` ASSUME_TAC THENL
   [FIRST_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `ring_unit k (algebra_norm (k:A ring,kC:B ring) j y)`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[ALGEBRA_NORM_UNIT_IMP; finite_extension; field_extension;
      RING_MONOMORPHISM_IMP_HOMOMORPHISM];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `c:B ring`; `j:A->B`; `e:B->bool`; `e':B->bool`; `x:A`;
    `algebra_norm (k:A ring,kC:B ring) j y`; `1`; `s':B->B`; `t2:B->B`]
   LOCAL_ARTIN_MAP_TOWER_STEP) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
  CONV_TAC SYM_CONV THEN MATCH_MP_TAC GROUP_POW_1 THEN
  REWRITE_TAC[ABELIANIZATION; IN_ELIM_THM] THEN ASM_MESON_TAC[]);;
