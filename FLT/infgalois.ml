(* ========================================================================= *)
(* Infinite Galois theory (Neukirch, Algebraic Number Theory,                *)
(* Chap. IV, section 1, Proposition (1.1), p. 262, and Theorem (1.2),        *)
(* pp. 263-264, and section 2, Example 1, p. 271). galois_group (k,l) h is a *)
(* subgroup of the symmetric group on ring_carrier l, so the pointwise       *)
(* topology of Multivariate/metric.ml applies: krull_topology (k,l) h makes  *)
(* the Galois group a topological group (TOPOLOGICAL_GROUP_KRULL_TOPOLOGY)   *)
(* and a profinite group for a normal extension (PROFINITE_GALOIS_GROUP).    *)
(* For a Galois extension, finite or not, the finite Galois subextensions    *)
(* finite_galois_subfields (k,l) h are directed and every finite subset of L *)
(* lies in one (galois.ml's FINITE_GALOIS_SUBFIELDS_FINITE). For an          *)
(* intermediate field s, Gal(L/s) is open iff s is finite over k             *)
(* (OPEN_IN_KRULL_TOPOLOGY_INTERMEDIATE). Restriction to a finite            *)
(* Galois subextension e is a continuous epimorphism onto the discrete       *)
(* Gal(e/k) with open kernel Gal(L/e)                                        *)
(* (GALOIS_GROUP_RESTRICTION_FINITE_GALOIS_KRULL). A compatible family of    *)
(* nonempty sets in the finite Gal(e/k) has a common                         *)
(* lift to Gal(L/k) (GALOIS_GROUP_COMPATIBLE_RESTRICTIONS of                 *)
(* Multivariate/infinite_galois.ml, the compactness of the Krull topology).  *)
(* The results without topology, among them                                  *)
(* restriction to a normal subextension (GALOIS_GROUP_RESTRICTION_NORMAL),   *)
(* are in Library/galois.ml and Library/fieldtheory.ml.                      *)
(* ========================================================================= *)
(* Pruned for this repository: 10 of the 24 theorems of this file are kept.  *)

needs "Library/galois.ml";;
needs "Library/symmetric_group.ml";;
needs "FLT/profinite.ml";;
needs "Multivariate/infinite_galois.ml";;

(* ------------------------------------------------------------------------- *)
(* The Krull topology. krull_topology (k,l) h is pointwise_topology on the   *)
(* carrier of galois_group (k,l) h, which that carrier generates in          *)
(* symmetric_group(ring_carrier l) (galois.ml's                              *)
(* SUBGROUP_GENERATED_GALOIS_GROUP), so profinite_groups.ml's                *)
(* TOPOLOGICAL_GROUP_POINTWISE_TOPOLOGY applies. For a normal extension      *)
(* every orbit {f x | f IN Gal} is finite, a set of roots of the minimal     *)
(* polynomial of x (galois.ml's GALOIS_GROUP_ORBIT_FINITE), and a            *)
(* permutation of L that agrees on each finite set with some element of the  *)
(* Galois group is in it (galois.ml's GALOIS_GROUP_LOCAL), so                *)
(* profinite_groups.ml's PROFINITE_GROUP_POINTWISE_TOPOLOGY_LOCAL makes the  *)
(* Galois group profinite (PROFINITE_GALOIS_GROUP; Neukirch's Proposition    *)
(* (1.1)). A subgroup is open iff it contains the pointwise stabilizer of a  *)
(* finite subset of L (OPEN_IN_KRULL_TOPOLOGY_SUBGROUP).                     *)
(* TOPOLOGICAL_GROUP_KRULL_TOPOLOGY, PROFINITE_GALOIS_GROUP,                 *)
(* OPEN_IN_KRULL_TOPOLOGY_SUBGROUP and, below,                               *)
(* OPEN_IN_KRULL_TOPOLOGY_INTERMEDIATE and                                   *)
(* GALOIS_GROUP_RESTRICTION_FINITE_GALOIS_KRULL are the theorems of          *)
(* Multivariate/infinite_galois.ml on the pointwise topology of the Galois   *)
(* group (TOPOLOGICAL_GROUP_GALOIS_GROUP, PROFINITE_GROUP_GALOIS_GROUP,      *)
(* OPEN_IN_GALOIS_GROUP_SUBGROUP, OPEN_IN_GALOIS_GROUP_INTERMEDIATE,         *)
(* GALOIS_GROUP_RESTRICTION_FINITE_GALOIS), restated for krull_topology.     *)
(* ------------------------------------------------------------------------- *)

let krull_topology = new_definition
 `krull_topology (k:A ring,l:B ring) (h:A->B) =
        pointwise_topology (group_carrier(galois_group(k,l) h))`;;

let TOPOLOGICAL_GROUP_KRULL_TOPOLOGY = prove
 (`!(h:A->B) k l.
        topological_group (galois_group(k,l) h) (krull_topology(k,l) h)`,
  REWRITE_TAC[krull_topology; TOPOLOGICAL_GROUP_GALOIS_GROUP]);;

let PROFINITE_GALOIS_GROUP = prove
 (`!(h:A->B) k l.
        normal_extension(k,l) h
        ==> profinite_group (galois_group(k,l) h) (krull_topology(k,l) h)`,
  SIMP_TAC[krull_topology; PROFINITE_GROUP_GALOIS_GROUP;
           NORMAL_IMP_ALGEBRAIC_EXTENSION]);;

let OPEN_IN_KRULL_TOPOLOGY_SUBGROUP = prove
 (`!(h:A->B) k l H.
        H subgroup_of galois_group(k,l) h
        ==> (open_in (krull_topology(k,l) h) H <=>
             ?s. FINITE s /\ s SUBSET ring_carrier l /\
                 {f | f IN group_carrier(galois_group(k,l) h) /\
                      !x. x IN s ==> f x = x} SUBSET H)`,
  REWRITE_TAC[krull_topology; OPEN_IN_GALOIS_GROUP_SUBGROUP]);;

(* ------------------------------------------------------------------------- *)
(* The Galois correspondence (Neukirch's Theorem (1.2)): the open subgroups. *)
(* For an intermediate field s of a Galois extension, Gal(L/s) is open iff s *)
(* is finite over k (OPEN_IN_KRULL_TOPOLOGY_INTERMEDIATE).                   *)
(* ------------------------------------------------------------------------- *)

let OPEN_IN_KRULL_TOPOLOGY_INTERMEDIATE = prove
 (`!(h:A->B) k l s.
        galois_extension(k,l) h /\
        s subfield_of l /\ IMAGE h (ring_carrier k) SUBSET s
        ==> (open_in (krull_topology(k,l) h)
              (group_carrier(galois_group(subfield_generated l s,l) I)) <=>
             finite_extension(k,subfield_generated l s) h)`,
  REWRITE_TAC[krull_topology; OPEN_IN_GALOIS_GROUP_INTERMEDIATE]);;

(* ------------------------------------------------------------------------- *)
(* Restriction (Neukirch, Chap. IV, section 2,                               *)
(* Example 1, p. 271). For e in finite_galois_subfields (k,l) h, restriction *)
(* is a continuous epimorphism onto the discrete Gal(e/k) whose kernel is    *)
(* the open normal subgroup Gal(L/e)                                         *)
(* (GALOIS_GROUP_RESTRICTION_FINITE_GALOIS_KRULL); the surjectivity is       *)
(* galois.ml's GALOIS_GROUP_RESTRICTION, from the extension of               *)
(* k-homomorphisms in a normal extension (GALOIS_GROUP_EXTEND_HOMOMORPHISM), *)
(* and Gal(e/k) = Gal(L/k)/Gal(L/e) is GALOIS_GROUP_QUOTIENT.                *)
(* ------------------------------------------------------------------------- *)

let GALOIS_GROUP_RESTRICTION_FINITE_GALOIS_KRULL = prove
 (`!(h:A->B) k l e.
        galois_extension(k,l) h /\ e IN finite_galois_subfields(k,l) h
        ==> group_epimorphism
             (galois_group(k,l) h,galois_group(k,subfield_generated l e) h)
             (\f x. if x IN e then f x else x) /\
            continuous_map
             (krull_topology(k,l) h,
              discrete_topology
               (group_carrier(galois_group(k,subfield_generated l e) h)))
             (\f x. if x IN e then f x else x) /\
            group_kernel
             (galois_group(k,l) h,galois_group(k,subfield_generated l e) h)
             (\f x. if x IN e then f x else x) =
            group_carrier(galois_group(subfield_generated l e,l) I) /\
            group_carrier(galois_group(subfield_generated l e,l) I)
            normal_subgroup_of galois_group(k,l) h /\
            open_in (krull_topology(k,l) h)
                    (group_carrier(galois_group(subfield_generated l e,l) I))`,
  REWRITE_TAC[krull_topology; GALOIS_GROUP_RESTRICTION_FINITE_GALOIS]);;

(* ------------------------------------------------------------------------- *)
(* Adjoining a root of unity. If l is generated over k by an element z of    *)
(* order n > 1 and the Galois group is finite, it has fewer than n elements  *)
(* (GALOIS_GROUP_ROOT_OF_UNITY_CARD_LT), as g |-> g(z) maps it injectively   *)
(* into the n-th roots of unity other than 1. So for z of order n > 1 in l   *)
(* and a subfield e, e(z) is finite Galois over e of degree less than n      *)
(* (EXTENSION_DEGREE_ROOT_OF_UNITY_LT).                                      *)
(* ------------------------------------------------------------------------- *)

let GALOIS_GROUP_ROOT_OF_UNITY_CARD_LT = prove
 (`!k (l:A ring) z n.
        field l /\ z IN ring_carrier l /\ ring_order l z = n /\ 1 < n /\
        subfield_generated l (IMAGE I (ring_carrier k) UNION {z}) = l /\
        FINITE(group_carrier(galois_group(k,l) I))
        ==> CARD(group_carrier(galois_group(k,l) I)) < n`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`l:A ring`; `z:A`; `n:num`] ROOTS_OF_UNITY_RING_ORDER) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[FIELD_IMP_INTEGRAL_DOMAIN] THEN
    ASM_ARITH_TAC;
    DISCH_THEN(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [HAS_SIZE] o
               CONJUNCT2)] THEN
  SUBGOAL_THEN
   `IMAGE (\f:A->A. f z) (group_carrier(galois_group(k,l) I)) SUBSET
    {x | x IN ring_carrier l /\ ring_pow l x n = ring_1 l} DELETE ring_1 l`
  ASSUME_TAC THENL
   [REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; IN_DELETE; IN_ELIM_THM] THEN
    ASM_SMT_TAC[GALOIS_GROUP_RING_AUTOMORPHISM; ring_automorphism;
      RING_ISOMORPHISM; RING_HOMOMORPHISM_IN_CARRIER; RING_HOMOMORPHISM_POW;
      RING_HOMOMORPHISM_1; RING_ORDER_1; RING_POW_RING_ORDER];
    ALL_TAC] THEN
  ASM_SMT_TAC[CARD_IMAGE_INJ; GALOIS_GROUP_EQ_ON_GENERATORS; CARD_SUBSET;
    FINITE_DELETE; CARD_DELETE; RING_1; RING_POW_ONE]);;

let EXTENSION_DEGREE_ROOT_OF_UNITY_LT = prove
 (`!l e (z:A) n.
        field l /\ e subfield_of l /\ z IN ring_carrier l /\
        ring_order l z = n /\ 1 < n
        ==> finite_extension(subfield_generated l e,
                             subfield_generated l (z INSERT e)) I /\
            galois_extension(subfield_generated l e,
                             subfield_generated l (z INSERT e)) I /\
            extension_degree(subfield_generated l e,
                             subfield_generated l (z INSERT e)) I < n`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `ring_pow l (z:A) n = ring_1 l` ASSUME_TAC THENL
   [ASM_MESON_TAC[RING_POW_RING_ORDER]; ALL_TAC] THEN
  MP_TAC(ISPECL [`l:A ring`; `e:A->bool`; `z:A`; `n:num`]
    CYCLOTOMIC_EXTENSION_ABELIAN_INTERMEDIATE) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC; STRIP_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`I:A->A`; `subfield_generated l (e:A->bool)`;
                 `subfield_generated l ((z:A) INSERT e)`]
    GALOIS_EXTENSION_EQ_CARD) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  MATCH_MP_TAC GALOIS_GROUP_ROOT_OF_UNITY_CARD_LT THEN
  EXISTS_TAC `z:A` THEN
  ASM_SIMP_TAC[FIELD_SUBFIELD_GENERATED; RING_ORDER_SUBFIELD_GENERATED;
    CARD_GALOIS_GROUP_LE; CARRIER_SUBFIELD_GENERATED_SUBFIELD; IMAGE_I;
    SUBFIELD_GENERATED_INC_GEN; IN_INSERT;
    SET_RULE `e UNION {z:A} = z INSERT e`; SUBFIELD_GENERATED_IDEMPOT]);;

(* ------------------------------------------------------------------------- *)
(* Galois extensions of prime degree: composita. For                         *)
(* subfields e SUBSET m, t of l with m/e of prime degree p and t/e finite of *)
(* degree prime to p, m INTER t = e (SUBFIELD_INTER_PRIME_DEGREE); if m/e is *)
(* Galois, the compositum m t is Galois of degree p over t, by natural       *)
(* irrationalities (GALOIS_COMPOSITUM_PRIME_DEGREE).                         *)
(* ------------------------------------------------------------------------- *)

let SUBFIELD_INTER_PRIME_DEGREE = prove
 (`!(l:A ring) e m t p.
        field l /\ e subfield_of l /\ m subfield_of l /\ t subfield_of l /\
        e SUBSET m /\ e SUBSET t /\ prime p /\
        field_extension(subfield_generated l e,subfield_generated l m) I /\
        extension_degree(subfield_generated l e,subfield_generated l m) I = p /\
        finite_extension(subfield_generated l e,subfield_generated l t) I /\
        ~(p divides
          extension_degree(subfield_generated l e,subfield_generated l t) I)
        ==> m INTER t = e`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `subfield_generated (subfield_generated l m) (m INTER t) =
    subfield_generated l (m INTER t:A->bool) /\
    subfield_generated (subfield_generated l t) (m INTER t) =
    subfield_generated l (m INTER t)`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN MATCH_MP_TAC SUBFIELD_GENERATED_IDEMPOT_GEN THEN
    ASM_SIMP_TAC[CARRIER_SUBFIELD_GENERATED_SUBFIELD] THEN SET_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`I:A->A`; `subfield_generated l (e:A->bool)`;
                 `subfield_generated l (m:A->bool)`; `m INTER t:A->bool`]
    EXTENSION_DEGREE_SUBFIELD_GENERATED_DIVIDES) THEN
  ASM_SMT_TAC[EXTENSION_DEGREE_SUBFIELD_GENERATED_DIVIDES;
    CARRIER_SUBFIELD_GENERATED_SUBFIELD; IMAGE_I; prime; EXTENSION_DEGREE_EQ_1;
    FIELD_EXTENSION_INTO_SUBFIELD_GENERATED; FIELD_EXTENSION_SUBFIELD_GENERATED;
    SUBFIELD_OF_INTER]);;

let GALOIS_COMPOSITUM_PRIME_DEGREE = prove
 (`!(l:A ring) e m t p.
        field l /\ e subfield_of l /\ m subfield_of l /\ t subfield_of l /\
        e SUBSET m /\ e SUBSET t /\ prime p /\
        galois_extension(subfield_generated l e,subfield_generated l m) I /\
        extension_degree(subfield_generated l e,subfield_generated l m) I = p /\
        finite_extension(subfield_generated l e,subfield_generated l t) I /\
        ~(p divides
          extension_degree(subfield_generated l e,subfield_generated l t) I)
        ==> m INTER t = e /\
            finite_extension(subfield_generated l e,subfield_generated l m) I /\
            finite_extension(subfield_generated l t,
                             subfield_generated l (m UNION t)) I /\
            galois_extension(subfield_generated l t,
                             subfield_generated l (m UNION t)) I /\
            extension_degree(subfield_generated l t,
                             subfield_generated l (m UNION t)) I = p`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP GALOIS_IMP_FIELD_EXTENSION) THEN
  ASM_SIMP_TAC[SUBFIELD_INTER_PRIME_DEGREE] THEN
  MP_TAC(ISPECL [`I:A->A`; `subfield_generated l (e:A->bool)`; `l:A ring`;
                 `m:A->bool`; `t:A->bool`] GALOIS_COMPOSITUM_DEGREE) THEN
  ASM_SMT_TAC[GALOIS_COMPOSITUM; CARRIER_SUBFIELD_GENERATED_SUBFIELD;
              IMAGE_I; EXTENSION_DEGREE_EQ_0; SUBFIELD_INTER_PRIME_DEGREE;
                PRIME_IMP_NZ]);;
