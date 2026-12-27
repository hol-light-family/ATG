(* ========================================================================= *)
(* The idele class group of a number field as a topological group.           *)
(*                                                                           *)
(* Two new constants: idele_class_group k, the quotient of the unit group of *)
(* the adele ring of k by the principal ideles, and idele_class_topology k,  *)
(* the quotient topology of the idele topology. Lemmas: the idele class      *)
(* group is a Hausdorff locally compact topological group with a continuous  *)
(* open quotient map; the finite, infinite and full idele topologies are     *)
(* second countable; the principal ideles are countable; and, for the        *)
(* pushforward to the idele class group of a Haar measure of the ideles      *)
(* restricted to a fundamental domain of the principal ideles, Borel sets    *)
(* are measurable and compact sets have finite measure.                      *)
(* ========================================================================= *)
(* Pruned for this repository: 9 of the 20 theorems of this file are kept.   *)

needs "FLT/fundomain.ml";;
needs "FLT/adeles_topology.ml";;
needs "FLT/adele_ring.ml";;
needs "FLT/ideles.ml";;
needs "FLT/unit_ideles.ml";;

(* ------------------------------------------------------------------------- *)
(* The idele class group and its topology.                                   *)
(* ------------------------------------------------------------------------- *)

let idele_class_group = new_definition
 `idele_class_group (k:A ring) =
        quotient_group (unit_group(adele_ring k)) (principal_ideles k)`;;

let idele_class_topology = new_definition
 `idele_class_topology (k:A ring) =
        quotient_topology (idele_topology k,
                           right_coset (unit_group(adele_ring k))
                                       (principal_ideles k))`;;

(* ------------------------------------------------------------------------- *)
(* Second countability of the idele topologies.                              *)
(* ------------------------------------------------------------------------- *)

(* The finite idele topology of a Dedekind domain with countable carrier     *)
(* (the restricted product of the unit groups of the adic completions) is    *)
(* second countable.                                                         *)
let SECOND_COUNTABLE_FINITE_IDELE_TOPOLOGY = prove
 (`!r:A ring. dedekind_domain r /\ COUNTABLE(ring_carrier r)
      ==> second_countable (finite_idele_topology r)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[finite_idele_topology] THEN
  MATCH_MP_TAC SECOND_COUNTABLE_RESTRICTED_PRODUCT_TOPOLOGY THEN
  REWRITE_TAC[IN_ELIM_THM] THEN CONJ_TAC THENL
   [MATCH_MP_TAC COUNTABLE_SUBSET THEN
    ASM_SMT_TAC[COUNTABLE_NOETHERIAN_RING_IDEALS; DEDEKIND_IMP_NOETHERIAN;
      PRIME_IMP_RING_IDEAL];
    ASM_SMT_TAC[ADIC_COMPLETION_INTEGRAL_UNITS; SECOND_COUNTABLE_SUBTOPOLOGY;
      SECOND_COUNTABLE_ADIC_COMPLETION_FIELD_TOPOLOGY]]);;

(* The infinite idele topology of a number field is second countable.        *)
let SECOND_COUNTABLE_INFINITE_IDELE_TOPOLOGY = prove
 (`!k:A ring. number_field k ==> second_countable (infinite_idele_topology k)`,
  ASM_SMT_TAC[infinite_idele_topology; SECOND_COUNTABLE_SUBTOPOLOGY;
    SECOND_COUNTABLE_INFINITE_ADELE_TOPOLOGY]);;

(* The idele topology of a number field (the product of the infinite and     *)
(* finite parts) is second countable.                                        *)
let SECOND_COUNTABLE_IDELE_TOPOLOGY = prove
 (`!k:A ring. number_field k ==> second_countable (idele_topology k)`,
  ASM_SMT_TAC[idele_topology; SECOND_COUNTABLE_PROD_TOPOLOGY;
    SECOND_COUNTABLE_INFINITE_IDELE_TOPOLOGY;
    SECOND_COUNTABLE_FINITE_IDELE_TOPOLOGY; DEDEKIND_RING_OF_INTEGERS;
    COUNTABLE_RING_OF_INTEGERS]);;

(* ------------------------------------------------------------------------- *)
(* The idele class group: topological group, countable principal ideles.     *)
(* ------------------------------------------------------------------------- *)

(* The idele class group is a Hausdorff locally compact topological group,   *)
(* and the quotient map from the ideles is continuous and open.              *)
let IDELE_CLASS_TOPOLOGY_BASIC = prove
 (`!k:A ring.
        number_field k
        ==> topological_group (idele_class_group k) (idele_class_topology k) /\
            hausdorff_space (idele_class_topology k) /\
            locally_compact_space (idele_class_topology k) /\
            continuous_map (idele_topology k,idele_class_topology k)
              (right_coset (unit_group(adele_ring k)) (principal_ideles k)) /\
            open_map (idele_topology k,idele_class_topology k)
              (right_coset (unit_group(adele_ring k)) (principal_ideles k))`,
  GEN_TAC THEN DISCH_TAC THEN
  REWRITE_TAC[idele_class_group; idele_class_topology; principal_ideles] THEN
  ASM_SMT_TAC[TOPOLOGICAL_GROUP_IDELE_CLASS_GROUP;
    ABELIAN_GROUP_NORMAL_SUBGROUP; ABELIAN_UNIT_GROUP;
    SUBGROUP_ADELE_MAP_UNITS; TOPOLOGICAL_GROUP_IDELES; OPEN_MAP_RIGHT_COSET;
    CONTINUOUS_MAP_QUOTIENT_TOPOLOGY;
    LOCALLY_COMPACT_SPACE_CONTINUOUS_OPEN_MAP_IMAGE;
    TOPSPACE_QUOTIENT_TOPOLOGY; LOCALLY_COMPACT_SPACE_IDELE_TOPOLOGY]);;

(* The principal ideles of a number field form a countable set.              *)
let COUNTABLE_PRINCIPAL_IDELES = prove
 (`!k:A ring. number_field k ==> COUNTABLE (principal_ideles k)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[principal_ideles] THEN
  MATCH_MP_TAC COUNTABLE_IMAGE THEN
  MATCH_MP_TAC COUNTABLE_SUBSET THEN ASM_SMT_TAC[COUNTABLE_FIELD_OF_FRACTIONS;
    RING_OF_INTEGERS_FRACTION_FIELD; COUNTABLE_RING_OF_INTEGERS; ring_unit]);;

(* ------------------------------------------------------------------------- *)
(* Pushing a Haar measure of the ideles to the idele class group.            *)
(* ------------------------------------------------------------------------- *)

(* The hypotheses on the quotient map used to push a Haar measure of the     *)
(* ideles forward to the idele class group.                                  *)

let IDELE_CLASS_MAP_HAAR_PUSHFORWARD_HYPS = prove
 (`!k:A ring.
        number_field k
        ==> abelian_group (unit_group(adele_ring k)) /\
            abelian_group (idele_class_group k) /\
            group_homomorphism (unit_group(adele_ring k),idele_class_group k)
              (right_coset (unit_group(adele_ring k)) (principal_ideles k)) /\
            IMAGE (right_coset (unit_group(adele_ring k)) (principal_ideles k))
                  (group_carrier(unit_group(adele_ring k))) =
            group_carrier(idele_class_group k) /\
            principal_ideles k subgroup_of unit_group(adele_ring k) /\
            (!z. z IN principal_ideles k
                 ==> right_coset (unit_group(adele_ring k))
                                 (principal_ideles k) z =
                     group_id(idele_class_group k)) /\
            compact_in (idele_topology k)
                       {group_id(unit_group(adele_ring k))} /\
            group_kernel (unit_group(adele_ring k),idele_class_group k)
              (right_coset (unit_group(adele_ring k)) (principal_ideles k))
            SUBSET group_setmul (unit_group(adele_ring k)) (principal_ideles k)
                     {group_id(unit_group(adele_ring k))}`,
  GEN_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `principal_ideles (k:A ring) subgroup_of unit_group(adele_ring k)`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[principal_ideles; SUBGROUP_ADELE_MAP_UNITS]; ALL_TAC] THEN
  SUBGOAL_THEN
   `principal_ideles (k:A ring) normal_subgroup_of unit_group(adele_ring k)`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[ABELIAN_GROUP_NORMAL_SUBGROUP; ABELIAN_UNIT_GROUP];
    ALL_TAC] THEN
  REWRITE_TAC[idele_class_group] THEN REPEAT CONJ_TAC THENL
   [REWRITE_TAC[ABELIAN_UNIT_GROUP];
    ASM_SIMP_TAC[ABELIAN_QUOTIENT_GROUP; ABELIAN_UNIT_GROUP];
    ASM_SIMP_TAC[GROUP_HOMOMORPHISM_RIGHT_COSET];
    FIRST_ASSUM(MP_TAC o MATCH_MP GROUP_EPIMORPHISM_RIGHT_COSET) THEN
    SIMP_TAC[group_epimorphism];
    ASM_REWRITE_TAC[];
    ASM_SIMP_TAC[QUOTIENT_GROUP_ID] THEN REPEAT STRIP_TAC THEN
    ASM_MESON_TAC[RIGHT_COSET_EQ_SUBGROUP; SUBGROUP_OF_IMP_SUBSET; SUBSET];
    ASM_SMT_TAC[COMPACT_IN_SING; TOPOLOGICAL_GROUP_IDELES; topological_group;
      GROUP_ID];
    ASM_SIMP_TAC[GROUP_KERNEL_RIGHT_COSET; GROUP_SETMUL_RID;
                 SUBGROUP_OF_IMP_SUBSET; SUBSET_REFL]]);;

(* ------------------------------------------------------------------------- *)
(* Pushing a Haar measure of the ideles to the idele class group, part 2:    *)
(* compact sets have finite measure.                                         *)
(* ------------------------------------------------------------------------- *)

(* Compact sets of the idele class group have finite measure for the         *)
(* pushforward n of m restricted to d (n as in the section above).           *)

let IDELE_CLASS_PUSHFORWARD_MEASURE_COMPACT_FINITE = prove
 (`!(k:A ring) m d.
        number_field k /\
        haar_measure (unit_group(adele_ring k)) (idele_topology k) m /\
        fundamental_domain (principal_ideles k)
                           (group_mul(unit_group(adele_ring k))) m d
        ==> !c. compact_in (idele_class_topology k) c
                ==> c IN measure_finite
                         (pushforward_measure
                           (right_coset (unit_group(adele_ring k))
                                        (principal_ideles k))
                           (group_carrier(idele_class_group k))
                           (restrict_measure m d))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP
    IDELE_CLASS_MAP_HAAR_PUSHFORWARD_HYPS) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP IDELE_CLASS_TOPOLOGY_BASIC) THEN
  SUBGOAL_THEN
   `d IN measure_sets m /\
    d SUBSET group_carrier(unit_group(adele_ring(k:A ring)))`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[fundamental_domain; MEASURE_SETS_SUBSET_CARRIER;
                  haar_measure; radon_measure; topological_group];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!x. x IN d
        ==> right_coset (unit_group(adele_ring(k:A ring)))
                        (principal_ideles k) x IN
            group_carrier(idele_class_group k)`
  ASSUME_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
  GEN_TAC THEN DISCH_TAC THEN ASM_SIMP_TAC[PUSHFORWARD_RESTRICT_MEASURE] THEN
  CONJ_TAC THENL [ASM_MESON_TAC[COMPACT_IN_SUBSET_TOPSPACE; topological_group];
    ALL_TAC] THEN
  MATCH_MP_TAC HAAR_MEASURE_FUNDAMENTAL_DOMAIN_PREIMAGE_COMPACT_FINITE THEN
  ASM_SMT_TAC[ETA_AX; COUNTABLE_PRINCIPAL_IDELES]);;
