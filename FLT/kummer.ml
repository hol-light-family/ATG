(* ========================================================================= *)
(* Hilbert's Theorem 90 in group cohomology (Serre, Local Fields, Chap. X,   *)
(* section 1, p. 150; Serre, Galois Cohomology, Chap. II, section 1.2,       *)
(* Proposition 1, pp. 72-73). For a finite extension                         *)
(* (k,l) h, with the Galois group acting by evaluation, galois.ml's          *)
(* HILBERT_90 says that every crossed homomorphism into L^x is principal, so *)
(* H^1(G,L^x) is trivial (GROUP_COHOMOLOGY_1_GALOIS_UNIT_GROUP, through      *)
(* group_cohomology.ml's criterion TRIVIAL_GROUP_COHOMOLOGY_1). For a Galois *)
(* extension, finite or infinite, the G-fixed units are the nonzero elements *)
(* of h(k) (GROUP_INVARIANTS_GALOIS_UNIT_GROUP), and with infgalois.ml's     *)
(* Krull topology L^x is a discrete module with H^1_cont(G,L^x) trivial      *)
(* (GROUP_CONTINUOUS_COHOMOLOGY_1_GALOIS_UNIT_GROUP). L^x is the Z-module    *)
(* unit_group l with group_zpow (MODULE_ZMODULE).                            *)
(* ========================================================================= *)
(* Pruned for this repository: 10 of the 31 theorems of this file are kept.  *)

needs "Library/galois.ml";;
needs "Library/ring_groups.ml";;
needs "FLT/contcohomology.ml";;
needs "FLT/infgalois.ml";;

(* ------------------------------------------------------------------------- *)
(* Hilbert's Theorem 90 (Serre, Local Fields, Chap. X, section 1, p. 150).   *)
(* For a field extension (k,l) h the Galois                                  *)
(* group acts on L^x, as the Z-module (unit_group l,\j x. group_zpow         *)
(* (unit_group l) x j), by evaluation (GROUP_MODULE_GALOIS_UNIT_GROUP).      *)
(* For a finite extension, a crossed                                         *)
(* homomorphism into L^x is a family c f of nonzero elements with c(f o g) = *)
(* c f * f(c g), which galois.ml's HILBERT_90 writes as f b / b, a principal *)
(* crossed homomorphism (GALOIS_CROSSED_HOMOMORPHISMS_UNIT_GROUP). So        *)
(* H^1(G,L^x) is trivial                                                     *)
(* (GROUP_COHOMOLOGY_1_GALOIS_UNIT_GROUP, through group_cohomology.ml's      *)
(* TRIVIAL_GROUP_COHOMOLOGY_1).                                              *)
(* ------------------------------------------------------------------------- *)

let GROUP_MODULE_GALOIS_UNIT_GROUP = prove
 (`!(h:A->B) k l.
        group_module integer_ring (galois_group(k,l) h)
         (unit_group l,\j x. group_zpow (unit_group l) x j) (\f x. f x)`,
  REPEAT GEN_TAC THEN
  SUBGOAL_THEN
   `!f:B->B. f IN group_carrier(galois_group(k,l) (h:A->B))
             ==> group_homomorphism (unit_group l,unit_group l) f`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[GALOIS_GROUP; IN_ELIM_THM; ring_automorphism; GROUP_HOMOMORPHISM_UNIT_GROUP;
      RING_ISOMORPHISM_IMP_HOMOMORPHISM];
    ALL_TAC] THEN
  REWRITE_TAC[group_module] THEN REPEAT CONJ_TAC THENL
   [REWRITE_TAC[GSYM zmodule; MODULE_ZMODULE; ABELIAN_UNIT_GROUP];
    REWRITE_TAC[group_action] THEN REPEAT CONJ_TAC THENL
     [REPEAT STRIP_TAC THEN
      FIRST_X_ASSUM(MP_TAC o SPEC `g:B->B`) THEN
      ASM_SIMP_TAC[group_homomorphism; SUBSET; FORALL_IN_IMAGE];
      REWRITE_TAC[GALOIS_GROUP; I_THM];
      REWRITE_TAC[GALOIS_GROUP; o_THM]];
    ASM_SMT_TAC[module_homomorphism; ETA_AX; GROUP_HOMOMORPHISM_ZPOW]]);;

let GALOIS_CROSSED_HOMOMORPHISMS_UNIT_GROUP = prove
 (`!(h:A->B) k l.
        finite_extension(k,l) h
        ==> crossed_homomorphisms (galois_group(k,l) h)
             (unit_group l,\j x. group_zpow (unit_group l) x j) (\f x. f x) =
            principal_crossed_homomorphisms (galois_group(k,l) h)
             (unit_group l,\j x. group_zpow (unit_group l) x j) (\f x. f x)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `field(l:B ring)` ASSUME_TAC THENL
   [ASM_MESON_TAC[finite_extension; field_extension]; ALL_TAC] THEN
  MATCH_MP_TAC SUBSET_ANTISYM THEN CONJ_TAC THENL
   [ALL_TAC;
    ASM_SMT_TAC[PRINCIPAL_CROSSED_HOMOMORPHISMS_SUBSET; GROUP_MODULE_GALOIS_UNIT_GROUP]] THEN
  REWRITE_TAC[SUBSET; crossed_homomorphisms; principal_crossed_homomorphisms; group_div;
              IN_ELIM_THM; IN_IMAGE] THEN
  X_GEN_TAC `c:(B->B)->B` THEN STRIP_TAC THEN
  MP_TAC(SPEC_ALL HILBERT_90) THEN
  ANTS_TAC THENL
   [ASM_SMT_TAC[FIELD_UNIT_GROUP; GALOIS_GROUP; UNIT_GROUP];
    DISCH_THEN(X_CHOOSE_THEN `b:B` STRIP_ASSUME_TAC)] THEN
  EXISTS_TAC `b:B` THEN
  ASM_SIMP_TAC[UNIT_GROUP; IN_ELIM_THM; FIELD_UNIT] THEN
  ASM_SMT_TAC[FUN_EQ_THM; RESTRICTION; ring_div; IN_EXTENSIONAL]);;

let GROUP_COHOMOLOGY_1_GALOIS_UNIT_GROUP = prove
 (`!(h:A->B) k l.
        finite_extension(k,l) h
        ==> trivial_group(FST(group_cohomology (galois_group(k,l) h)
                              (unit_group l,\j x. group_zpow (unit_group l) x j)
                              (\f x. f x) 1))`,
  ASM_SMT_TAC[TRIVIAL_GROUP_COHOMOLOGY_1; GROUP_MODULE_GALOIS_UNIT_GROUP;
    GALOIS_CROSSED_HOMOMORPHISMS_UNIT_GROUP]);;

(* ------------------------------------------------------------------------- *)
(* Infinite Galois extensions (Serre, Galois Cohomology, Chap. II, section   *)
(* 1.2, Proposition 1, pp. 72-73). With infgalois.ml's Krull topology, the   *)
(* pointwise topology, L^x is a discrete module                              *)
(* (DISCRETE_GROUP_MODULE_GALOIS_UNIT_GROUP), and for a profinite G and a    *)
(* discrete M, H^1_cont(G,M) is trivial exactly when every continuous        *)
(* crossed homomorphism is principal                                         *)
(* (TRIVIAL_GROUP_CONTINUOUS_COHOMOLOGY_1). For a Galois extension, every    *)
(* class of H^n_cont(G,M) is inflated from the quotient of G by Gal(L/E) for *)
(* a finite Galois subextension E                                            *)
(* (GALOIS_CONTINUOUS_COHOMOLOGY_FINITE_LEVEL), the cohomology of that       *)
(* quotient with values in the Gal(L/E)-invariants of L^x is the cohomology  *)
(* of Gal(E/K) with values in E^x                                            *)
(* (GALOIS_QUOTIENT_COHOMOLOGY_UNIT_GROUP_MAP, stated for a group of         *)
(* automorphisms and a normal subgroup with a given fixed field), and        *)
(* H^1(Gal(E/K),E^x) is trivial (GROUP_COHOMOLOGY_1_GALOIS_UNIT_GROUP). So   *)
(* every continuous crossed homomorphism into L^x is principal               *)
(* (GALOIS_CONTINUOUS_CROSSED_HOMOMORPHISMS_UNIT_GROUP). So H^1_cont(G,L^x)  *)
(* is trivial (GROUP_CONTINUOUS_COHOMOLOGY_1_GALOIS_UNIT_GROUP). The G-fixed *)
(* units are the nonzero elements of h(k)                                    *)
(* (GROUP_INVARIANTS_GALOIS_UNIT_GROUP, by galois.ml's                       *)
(* FIXED_FIELD_GALOIS_GROUP).                                                *)
(* ------------------------------------------------------------------------- *)

let DISCRETE_GROUP_MODULE_GALOIS_UNIT_GROUP = prove
 (`!(h:A->B) k l.
        discrete_group_module integer_ring (galois_group(k,l) h)
         (krull_topology(k,l) h)
         (unit_group l,\j x. group_zpow (unit_group l) x j) (\f x. f x)`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[discrete_group_module; GROUP_MODULE_GALOIS_UNIT_GROUP] THEN
  X_GEN_TAC `x:B` THEN DISCH_TAC THEN
  REWRITE_TAC[group_stabilizer; krull_topology] THEN
  MP_TAC(ISPECL [`group_carrier(galois_group(k,l) (h:A->B))`; `{x:B}`]
                OPEN_IN_POINTWISE_STABILIZER) THEN
  REWRITE_TAC[FINITE_SING; IN_SING; FORALL_UNWIND_THM2]);;

(* ------------------------------------------------------------------------- *)
(* The Galois group of c over an intermediate field of c/k is a subgroup of  *)
(* that of c/k, and its Krull topology is the subspace topology.             *)
(* ------------------------------------------------------------------------- *)

let KRULL_TOPOLOGY_INTERMEDIATE_SUBGROUP = prove
 (`!(j:A->B) k c e.
        e subfield_of c /\ IMAGE j (ring_carrier k) SUBSET e
        ==> subgroup_generated (galois_group(k,c) j)
              (group_carrier(galois_group(subfield_generated c e,c) I)) =
            galois_group(subfield_generated c e,c) I /\
            subtopology (krull_topology(k,c) j)
              (group_carrier(galois_group(subfield_generated c e,c) I)) =
            krull_topology(subfield_generated c e,c) I`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `group_carrier(galois_group(subfield_generated c e,c) I) SUBSET
    group_carrier(galois_group(k:A ring,c:B ring) j)`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[SUBGROUP_OF_IMP_SUBSET; GALOIS_GROUP_INTERMEDIATE_SUBGROUP];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [ASM_SMT_TAC[SUBGROUP_GENERATED_GALOIS_GROUP; SUBGROUP_GENERATED_IDEMPOT];
    REWRITE_TAC[krull_topology; pointwise_topology;
                SUBTOPOLOGY_SUBTOPOLOGY] THEN
    AP_TERM_TAC THEN ASM SET_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* The transport behind the quotient levels, for a group G of automorphisms  *)
(* of a field c: let N be normal in G with fixed field e, and let            *)
(* restriction to e be an epimorphism from G onto a group H of automorphisms *)
(* of e with kernel N. The induced map q from G/N onto H is an isomorphism,  *)
(* it carries the action of G/N on the N-invariants of c^x to the action of  *)
(* H on e^x, and so H^i(H,e^x) is isomorphic to H^i(G/N,(c^x)^N) along q.    *)
(* ------------------------------------------------------------------------- *)

let GALOIS_QUOTIENT_COHOMOLOGY_UNIT_GROUP_MAP = prove
 (`!(G:(B->B)group) (H:(B->B)group) N (c:B ring) e i.
        field c /\ e subfield_of c /\ fixed_field c N = e /\
        N normal_subgroup_of G /\
        group_epimorphism (G,H) (\f x. if x IN e then f x else x) /\
        group_kernel (G,H) (\f x. if x IN e then f x else x) = N /\
        group_module integer_ring G
         (unit_group c,\n x. group_zpow (unit_group c) x n) (\f x. f x) /\
        group_module integer_ring H
         (unit_group(subfield_generated c e),
          \n x. group_zpow (unit_group(subfield_generated c e)) x n)
         (\f x. f x)
        ==> ?q. group_isomorphism (quotient_group G N,H) q /\
                (!f. f IN group_carrier G
                     ==> q(right_coset G N f) =
                         (\x. if x IN e then f x else x)) /\
                group_homomorphism
                 (unit_group(subfield_generated c e),
                  subgroup_generated (unit_group c)
                   (group_invariants (subgroup_generated G N)
                     (unit_group c,\n x. group_zpow (unit_group c) x n)
                     (\f x. f x)))
                 (\x. x) /\
                (!s x. s IN group_carrier(quotient_group G N) /\
                       ring_unit (subfield_generated c e) x
                       ==> q s x = group_quotient_action (\f x. f x) s x) /\
                module_isomorphism integer_ring
                 (group_cohomology H
                   (unit_group(subfield_generated c e),
                    \n x. group_zpow (unit_group(subfield_generated c e)) x n)
                   (\f x. f x) i,
                  group_cohomology (quotient_group G N)
                   (subgroup_generated (unit_group c)
                     (group_invariants (subgroup_generated G N)
                       (unit_group c,\n x. group_zpow (unit_group c) x n)
                       (\f x. f x)),
                    \n x. group_zpow (unit_group c) x n)
                   (group_quotient_action (\f x. f x)) i)
                 (group_compatible_cohomology_map (quotient_group G N)
                   (subgroup_generated (unit_group c)
                     (group_invariants (subgroup_generated G N)
                       (unit_group c,\n x. group_zpow (unit_group c) x n)
                       (\f x. f x)),
                    \n x. group_zpow (unit_group c) x n)
                   (group_quotient_action (\f x. f x)) i q (\x. x))`,
  REPEAT GEN_TAC THEN
  ABBREV_TAC `rs = \f:B->B. \x:B. if x IN e then f x else x` THEN
  ABBREV_TAC `ff = subfield_generated (c:B ring) e` THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP NORMAL_SUBGROUP_IMP_SUBGROUP) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [GROUP_EPIMORPHISM]) THEN
  MP_TAC(ISPECL [`G:(B->B)group`; `H:(B->B)group`; `rs:(B->B)->B->B`]
    FIRST_GROUP_ISOMORPHISM_THEOREM_EXPLICIT) THEN
  ASM_REWRITE_TAC[SUBGROUP_GENERATED_GROUP_CARRIER] THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `q:((B->B)->bool)->B->B` THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [group_isomorphism]) THEN
  REWRITE_TAC[group_isomorphisms] THEN
  DISCH_THEN(X_CHOOSE_THEN `p:(B->B)->(B->B)->bool` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN
   `field(ff:B ring) /\ ring_carrier ff = (e:B->bool) /\
    ring_0 ff = ring_0 c /\ group_mul(unit_group ff) = ring_mul c`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[FIELD_SUBFIELD_GENERATED; UNIT_GROUP; CARRIER_SUBFIELD_GENERATED_SUBFIELD;
     SUBFIELD_GENERATED];
    ALL_TAC] THEN
  ABBREV_TAC
   `iv = group_invariants (subgroup_generated G N)
          (unit_group c,\n x. group_zpow (unit_group c) x n)
          (\f x:B. f x)` THEN
  SUBGOAL_THEN `(iv:B->bool) = {x | ring_unit ff x}` ASSUME_TAC THENL
   [EXPAND_TAC "iv" THEN
    REWRITE_TAC[group_invariants; UNIT_GROUP; EXTENSION; IN_ELIM_THM] THEN
    ASM_SMT_TAC[CARRIER_SUBGROUP_GENERATED_SUBGROUP; FIELD_UNIT; IN_FIXED_FIELD];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `group_carrier(subgroup_generated (unit_group c)
                   {x | ring_unit (ff:B ring) x}) = {x | ring_unit ff x} /\
    group_mul(subgroup_generated (unit_group c) {x | ring_unit ff x}) =
    ring_mul c /\
    (!x:B n. ring_unit ff x
             ==> group_zpow (unit_group ff) x n =
                 group_zpow (unit_group c) x n)`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THENL
     [ASM_SMT_TAC[CARRIER_SUBGROUP_GENERATED_SUBGROUP; SUBMODULE_IMP_SUBGROUP;
        SUBMODULE_GROUP_INVARIANTS; GROUP_MODULE_SUBGROUP_GENERATED];
      REWRITE_TAC[SUBGROUP_GENERATED; UNIT_GROUP];
      REPEAT STRIP_TAC THEN
      MP_TAC(ISPECL [`ff:B ring`; `c:B ring`; `I:B->B`]
        GROUP_HOMOMORPHISM_UNIT_GROUP) THEN
      ANTS_TAC THENL
       [ASM_SMT_TAC[FIELD_EXTENSION_SUBFIELD_GENERATED; field_extension;
         RING_MONOMORPHISM_IMP_HOMOMORPHISM];
        ALL_TAC] THEN
      DISCH_THEN(MP_TAC o MATCH_MP GROUP_HOMOMORPHISM_ZPOW) THEN
      ASM_SIMP_TAC[UNIT_GROUP; IN_ELIM_THM; I_THM]];
    ALL_TAC] THEN
  MATCH_MP_TAC(TAUT
   `a /\ b /\ c /\ (c ==> d) ==> a /\ b /\ c /\ d`) THEN
  REPEAT CONJ_TAC THENL
   [ASM_SIMP_TAC[] THEN EXPAND_TAC "rs" THEN REWRITE_TAC[];
    ASM_SIMP_TAC[GROUP_HOMOMORPHISM; UNIT_GROUP; SUBSET; FORALL_IN_IMAGE];
    ASM_SIMP_TAC[QUOTIENT_GROUP; IMP_CONJ; RIGHT_FORALL_IMP_THM;
                 FORALL_IN_GSPEC] THEN
    X_GEN_TAC `f:B->B` THEN DISCH_TAC THEN X_GEN_TAC `x:B` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`integer_ring`; `G:(B->B)group`;
                   `(unit_group c,\n x. group_zpow (unit_group c) x n):
                    B group#(int->B->B)`;
                   `\f x. (f:B->B) x`; `N:(B->B)->bool`; `f:B->B`; `x:B`]
      GROUP_QUOTIENT_ACTION) THEN
    ASM_SIMP_TAC[IN_ELIM_THM] THEN ASM_SMT_TAC[FIELD_UNIT];
    DISCH_THEN(LABEL_TAC "act") THEN
    MP_TAC(ISPECL
     [`integer_ring`; `quotient_group G (N:(B->B)->bool)`; `H:(B->B)group`;
      `(subgroup_generated (unit_group c) iv,
        \n x. group_zpow (unit_group c) x n):B group#(int->B->B)`;
      `group_quotient_action (\f x. (f:B->B) x)`;
      `(unit_group ff,\n x. group_zpow (unit_group ff) x n):
       B group#(int->B->B)`;
      `\f x. (f:B->B) x`;
      `p:(B->B)->(B->B)->bool`; `q:((B->B)->bool)->B->B`;
      `\x:B. x`; `\x:B. x`; `i:num`]
     GROUP_COMPATIBLE_COHOMOLOGY_MAP_ISOMORPHISM) THEN
    ANTS_TAC THENL [ALL_TAC; SIMP_TAC[]] THEN
    CONJ_TAC THENL
     [ASM_SMT_TAC[module_on; GROUP_MODULE_QUOTIENT_GROUP; SND];
      ALL_TAC] THEN
    ASM_SIMP_TAC[module_homomorphism; GROUP_HOMOMORPHISM; UNIT_GROUP; IN_ELIM_THM; SUBSET;
      FORALL_IN_IMAGE] THEN
    ASM_SMT_TAC[group_homomorphism; FUN_IN_IMAGE]]);;

(* ------------------------------------------------------------------------- *)
(* Every class of the continuous cohomology of the Galois group of a Galois  *)
(* extension c of k in a discrete module is inflated from the quotient by    *)
(* Gal(c/L_e) for a finite Galois level L_e = subfield_generated c e: by     *)
(* GROUP_CONTINUOUS_COHOMOLOGY_LIMIT it comes from an open normal subgroup,  *)
(* which contains such a Gal(c/L_e).                                         *)
(* ------------------------------------------------------------------------- *)

let GALOIS_CONTINUOUS_COHOMOLOGY_FINITE_LEVEL = prove
 (`!r (j:A->B) k c (M:C group#(D->C->C)) (act:(B->B)->C->C) n y.
        galois_extension(k,c) j /\
        discrete_group_module r (galois_group(k,c) j) (krull_topology(k,c) j)
          M act /\
        y IN group_carrier(FST(group_continuous_cohomology
                 (galois_group(k,c) j) (krull_topology(k,c) j) M act n))
        ==> ?e x. e IN finite_galois_subfields(k,c) j /\
                  x IN group_carrier(FST(group_cohomology
                         (quotient_group (galois_group(k,c) j)
                           (group_carrier
                             (galois_group(subfield_generated c e,c) I)))
                         (subgroup_generated (FST M)
                           (group_invariants
                             (subgroup_generated (galois_group(k,c) j)
                               (group_carrier
                                 (galois_group(subfield_generated c e,c) I)))
                             M act),SND M)
                         (group_quotient_action act) n)) /\
                  group_continuous_inflation (galois_group(k,c) j)
                    (krull_topology(k,c) j)
                    (group_carrier(galois_group(subfield_generated c e,c) I))
                    M act n x = y`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`r:D ring`; `galois_group(k:A ring,c:B ring) j`;
                 `krull_topology(k:A ring,c:B ring) j`;
                 `M:C group#(D->C->C)`; `act:(B->B)->C->C`; `n:num`]
    GROUP_CONTINUOUS_COHOMOLOGY_LIMIT) THEN
  ASM_SIMP_TAC[PROFINITE_GALOIS_GROUP; GALOIS_IMP_NORMAL_EXTENSION] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "trans")
    (MP_TAC o SPEC `y:((num->B->B)->C)->bool` o CONJUNCT1)) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `U:(B->B)->bool`
    (X_CHOOSE_THEN `x0:((num->(B->B)->bool)->C)->bool` STRIP_ASSUME_TAC)) THEN
  MP_TAC(ISPECL [`j:A->B`; `k:A ring`; `c:B ring`; `U:(B->B)->bool`]
    OPEN_IN_KRULL_TOPOLOGY_SUBGROUP) THEN
  ASM_SIMP_TAC[NORMAL_SUBGROUP_IMP_SUBGROUP] THEN
  DISCH_THEN(X_CHOOSE_THEN `s:B->bool` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL [`j:A->B`; `k:A ring`; `c:B ring`; `s:B->bool`]
    FINITE_GALOIS_SUBFIELDS_FINITE) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `e:B->bool` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL [`j:A->B`; `k:A ring`; `c:B ring`; `e:B->bool`]
    GALOIS_GROUP_RESTRICTION_FINITE_GALOIS_KRULL) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `group_carrier(
           galois_group(subfield_generated (c:B ring) (e:B->bool),c) I)
     SUBSET
    (U:(B->B)->bool)`
  ASSUME_TAC THENL
   [FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I
      [IN_FINITE_GALOIS_SUBFIELDS] o check (fun th -> concl th =
        `(e:B->bool) IN finite_galois_subfields(k:A ring,c:B ring) j`)) THEN
    REWRITE_TAC[SUBSET] THEN X_GEN_TAC `f:B->B` THEN
    ASM_SIMP_TAC[IN_GALOIS_GROUP_INTERMEDIATE] THEN ASM_SMT_TAC[];
    ALL_TAC] THEN
  MAP_EVERY EXISTS_TAC
   [`e:B->bool`;
    `group_inflation_transition (galois_group(k:A ring,c:B ring) j)
       (U:(B->B)->bool)
       (group_carrier(
              galois_group(subfield_generated (c:B ring) (e:B->bool),c) I))
       (M:C group#(D->C->C)) (act:(B->B)->C->C) n x0`] THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [MP_TAC(ISPECL [`r:D ring`; `galois_group(k:A ring,c:B ring) j`;
                   `M:C group#(D->C->C)`; `act:(B->B)->C->C`;
                   `U:(B->B)->bool`;
                   `group_carrier(galois_group(subfield_generated
                                 (c:B ring) (e:B->bool),c) I)`;
                   `n:num`]
      (REWRITE_RULE[GROUP_COHOMOLOGY_CLASS_ALT; module_on]
        GROUP_INFLATION_TRANSITION)) THEN
    ANTS_TAC THENL
     [ASM_SMT_TAC[discrete_group_module];
      DISCH_THEN(MP_TAC o MATCH_MP
        MODULE_HOMOMORPHISM_IMP_GROUP_HOMOMORPHISM_GEN o CONJUNCT1)] THEN
    ASM_SIMP_TAC[group_homomorphism; SUBSET; FORALL_IN_IMAGE];
    ASM_SMT_TAC[]]);;

let GALOIS_CONTINUOUS_CROSSED_HOMOMORPHISMS_UNIT_GROUP = prove
 (`!(h:A->B) k l.
        galois_extension(k,l) h
        ==> continuous_crossed_homomorphisms (galois_group(k,l) h)
             (krull_topology(k,l) h)
             (unit_group l,\j x. group_zpow (unit_group l) x j) (\f x. f x) =
            principal_crossed_homomorphisms (galois_group(k,l) h)
             (unit_group l,\j x. group_zpow (unit_group l) x j) (\f x. f x)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `profinite_group (galois_group(k,l) h) (krull_topology(k,l) (h:A->B))`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[PROFINITE_GALOIS_GROUP; GALOIS_IMP_NORMAL_EXTENSION];
    ALL_TAC] THEN
  ASM_SIMP_TAC[GSYM TRIVIAL_GROUP_CONTINUOUS_COHOMOLOGY_1;
    DISCRETE_GROUP_MODULE_GALOIS_UNIT_GROUP] THEN
  REWRITE_TAC[TRIVIAL_GROUP_SUBSET; SUBSET; IN_SING] THEN
  X_GEN_TAC `y:((num->B->B)->B)->bool` THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`integer_ring`; `h:A->B`; `k:A ring`; `l:B ring`;
                 `(unit_group l,\j x. group_zpow (unit_group l) x j):
                  B group#(int->B->B)`; `\f x. (f:B->B) x`; `1`;
                 `y:((num->B->B)->B)->bool`]
    GALOIS_CONTINUOUS_COHOMOLOGY_FINITE_LEVEL) THEN
  ASM_REWRITE_TAC[DISCRETE_GROUP_MODULE_GALOIS_UNIT_GROUP] THEN
  DISCH_THEN(X_CHOOSE_THEN `e:B->bool`
   (X_CHOOSE_THEN `x:((num->(B->B)->bool)->B)->bool`
     (CONJUNCTS_THEN2 ASSUME_TAC
       (CONJUNCTS_THEN2 ASSUME_TAC (SUBST1_TAC o SYM))))) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I
    [IN_FINITE_GALOIS_SUBFIELDS]) THEN
  MP_TAC(SPEC_ALL GALOIS_GROUP_RESTRICTION_FINITE_GALOIS_KRULL) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `field(l:B ring) /\ galois_extension(subfield_generated l e,l:B ring) I`
  STRIP_ASSUME_TAC THENL
   [MATCH_MP_TAC(TAUT `p /\ (p ==> q) ==> p /\ q`) THEN CONJ_TAC THENL
     [ASM_MESON_TAC[GALOIS_IMP_FIELD_EXTENSION; field_extension];
      DISCH_TAC] THEN
    MATCH_MP_TAC GALOIS_EXTENSION_INTERMEDIATE THEN
    ASM_SMT_TAC[I_O_ID; FIELD_EXTENSION_SUBFIELD_GENERATED; finite_extension];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`galois_group(k:A ring,l:B ring) h`;
    `galois_group(k:A ring,subfield_generated (l:B ring) e) h`;
    `group_carrier(galois_group(subfield_generated (l:B ring) e,l) I)`;
    `l:B ring`; `e:B->bool`; `1`]
   GALOIS_QUOTIENT_COHOMOLOGY_UNIT_GROUP_MAP) THEN
  ASM_SIMP_TAC[GROUP_MODULE_GALOIS_UNIT_GROUP; FIXED_FIELD_GALOIS_GROUP;
               IMAGE_I; CARRIER_SUBFIELD_GENERATED_SUBFIELD] THEN
  DISCH_THEN(X_CHOOSE_THEN `q:((B->B)->bool)->B->B` STRIP_ASSUME_TAC) THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP ISOMORPHIC_GROUP_TRIVIALITY o
    MATCH_MP GROUP_ISOMORPHISM_IMP_ISOMORPHIC o
    MATCH_MP MODULE_ISOMORPHISM_IMP_GROUP_ISOMORPHISM) THEN
  ASM_SIMP_TAC[GROUP_COHOMOLOGY_1_GALOIS_UNIT_GROUP] THEN
  REWRITE_TAC[TRIVIAL_GROUP_SUBSET; SUBSET; IN_SING] THEN
  DISCH_THEN(fun th -> FIRST_ASSUM(SUBST1_TAC o MATCH_MP th)) THEN
  MP_TAC(ISPECL [`integer_ring`; `galois_group(k,l) (h:A->B)`;
                 `krull_topology(k,l) (h:A->B)`;
                 `(unit_group l,\j x. group_zpow (unit_group l) x j):
                  B group#(int->B->B)`; `\f x. (f:B->B) x`;
                 `group_carrier
                   (galois_group(subfield_generated (l:B ring) e,l) I)`;
                 `1`] GROUP_CONTINUOUS_INFLATION) THEN
  ASM_SMT_TAC[DISCRETE_GROUP_MODULE_GALOIS_UNIT_GROUP; GROUP_HOMOMORPHISM_OF_ID;
    MODULE_HOMOMORPHISM_IMP_GROUP_HOMOMORPHISM_GEN]);;

let GROUP_CONTINUOUS_COHOMOLOGY_1_GALOIS_UNIT_GROUP = prove
 (`!(h:A->B) k l.
        galois_extension(k,l) h
        ==> trivial_group
             (FST(group_continuous_cohomology (galois_group(k,l) h)
                   (krull_topology(k,l) h)
                   (unit_group l,\j x. group_zpow (unit_group l) x j)
                   (\f x. f x) 1))`,
  ASM_SMT_TAC[TRIVIAL_GROUP_CONTINUOUS_COHOMOLOGY_1; PROFINITE_GALOIS_GROUP;
    GALOIS_IMP_NORMAL_EXTENSION; DISCRETE_GROUP_MODULE_GALOIS_UNIT_GROUP;
    GALOIS_CONTINUOUS_CROSSED_HOMOMORPHISMS_UNIT_GROUP]);;

let GROUP_INVARIANTS_GALOIS_UNIT_GROUP = prove
 (`!(h:A->B) k l.
        galois_extension(k,l) h
        ==> group_invariants (galois_group(k,l) h)
              (unit_group l,\j x. group_zpow (unit_group l) x j) (\f x. f x) =
            IMAGE h (ring_carrier k DELETE ring_0 k)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [field_extension] o
    MATCH_MP GALOIS_IMP_FIELD_EXTENSION) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [ring_monomorphism]) THEN
  MP_TAC(SPEC_ALL FIXED_FIELD_GALOIS_GROUP) THEN
  ASM_REWRITE_TAC[EXTENSION; IN_FIXED_FIELD; IN_IMAGE] THEN DISCH_TAC THEN
  REWRITE_TAC[group_invariants; UNIT_GROUP; IN_ELIM_THM; IN_DELETE] THEN
  ASM_SMT_TAC[FIELD_UNIT; RING_HOMOMORPHISM_0; RING_0]);;
