(* ========================================================================= *)
(* Cohomology of the idele class group. Let l/k be a Galois extension of     *)
(* number fields with group G and let C_l = I_l/l^x be the idele class       *)
(* group. Then H^1(S, C_l) is trivial for every subgroup S of G, and for     *)
(* cyclic l/k the groups H^0_T(G, C_l) and H^2(G, C_l) have [l:k] elements   *)
(* and the norm index [I_k : k^x N(I_l)] is [l:k].                           *)
(*                                                                           *)
(* Everything rests on the second inequality of prime degree                 *)
(* (NUMBER_FIELD_NORM_INDEX_PRIME_DEGREE of FLT/second_inequality.ml): for   *)
(* l/k Galois of prime degree p, the norm index is finite and divides p.     *)
(* Only the proof of IDELE_CLASS_GROUP_COHOMOLOGY_PRIME cites it; the other  *)
(* theorems reach it through that one.                                       *)
(*                                                                           *)
(* Section 1. If [l:k] = p is prime, then G is cyclic, the first inequality  *)
(* of FLT/first_inequality.ml gives p | NI and the second inequality gives   *)
(* NI | p, so NI = p.                                                        *)
(* Then |H^0_T| = p by IDELE_CLASS_TATE_COHOMOLOGY_0_NORM_QUOTIENT and       *)
(* |H^-1_T| = 1 by the Herbrand quotient of FLT/sidele_cohomology.ml. So     *)
(* H^1 is trivial, and H^2 has p elements by                                 *)
(* IDELE_CLASS_GROUP_COHOMOLOGY_CYCLIC_SIZE of FLT/sidele_cohomology.ml      *)
(* (IDELE_CLASS_GROUP_COHOMOLOGY_PRIME).                                     *)
(*                                                                           *)
(* Section 2. H^1(S, C_l) is trivial for every subgroup S of G               *)
(* (IDELE_CLASS_GROUP_COHOMOLOGY_1_TRIVIAL). This is                         *)
(* GROUP_COHOMOLOGY_1_TRIVIAL_SUBGROUPS of FLT/classformation.ml. Its        *)
(* hypothesis, for K normal of prime index in a subgroup H, is that H^1(H/K, *)
(* (C_l)^K) is trivial. By IDELE_CLASS_GROUP_COHOMOLOGY_QUOTIENT of          *)
(* FLT/ideleclass_descent.ml that group is isomorphic to H^1(Gal(l^K/l^H),   *)
(* C_l^K), where l^K/l^H is a Galois extension of number fields              *)
(* (NUMBER_FIELD_GALOIS_SUBGROUP_FIXED_FIELD,                                *)
(* GALOIS_GROUP_QUOTIENT_FIXED_FIELDS) of the prime degree [H:K]. So section *)
(* 1 applies.                                                                *)
(*                                                                           *)
(* Section 3. For cyclic l/k, H^1(G, C_l) is trivial by section 2, so H^0_T  *)
(* and H^2 have [l:k] elements by IDELE_CLASS_GROUP_COHOMOLOGY_CYCLIC_SIZE   *)
(* (IDELE_CLASS_GROUP_COHOMOLOGY_CYCLIC). The first inequality identifies    *)
(* H^0_T with the norm quotient I_k/k^x N(I_l), so the norm index of a       *)
(* cyclic extension is its degree (IDELE_NORM_INDEX_CYCLIC).                 *)
(*                                                                           *)
(* The file loads FLT/ideleclass_descent.ml, FLT/classformation.ml and       *)
(* FLT/second_inequality.ml.                                                 *)
(* ========================================================================= *)
(* Pruned for this repository: 4 of the 6 theorems of this file are kept.    *)

needs "FLT/ideleclass_descent.ml";;
needs "FLT/classformation.ml";;
needs "FLT/second_inequality.ml";;

(* ------------------------------------------------------------------------- *)
(* Extensions of prime degree (IDELE_CLASS_GROUP_COHOMOLOGY_PRIME).          *)
(* ------------------------------------------------------------------------- *)

let IDELE_CLASS_GROUP_COHOMOLOGY_PRIME = prove
 (`!k:A ring l:B ring h.
        number_field k /\ number_field l /\ ring_homomorphism(k,l) h /\
        galois_extension(k,l) h /\ prime(extension_degree(k,l) h)
        ==> trivial_group(FST(group_cohomology (galois_group(k,l) h)
                               (quotient_module
                                 (unit_group(adele_ring l),\n x. group_zpow
                                 (unit_group(adele_ring l)) x n)
                                 (principal_ideles l))
                                 (group_module_quotient_action
                                 (unit_group(adele_ring l),\n x. group_zpow
                                 (unit_group(adele_ring l)) x n)
                                 (principal_ideles l)
                                 (adele_transport (l,l))) 1)) /\
            group_carrier(FST(group_cohomology (galois_group(k,l) h)
                               (quotient_module
                                 (unit_group(adele_ring l),\n x. group_zpow
                                 (unit_group(adele_ring l)) x n)
                                 (principal_ideles l))
                                 (group_module_quotient_action
                                 (unit_group(adele_ring l),\n x. group_zpow
                                 (unit_group(adele_ring l)) x n)
                                 (principal_ideles l)
                                 (adele_transport (l,l))) 2)) HAS_SIZE
            extension_degree(k,l) h`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPEC_ALL NUMBER_FIELD_TOWER_LAW) THEN
  ASM_SIMP_TAC[NUMBER_FIELD_IMP_FIELD] THEN
    DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  SUBGOAL_THEN
   `FINITE(group_carrier(galois_group(k,l) (h:A->B))) /\
    CARD(group_carrier(galois_group(k,l) h)) = extension_degree(k,l) h`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[FINITE_GALOIS_GROUP; GSYM GALOIS_EXTENSION_EQ_CARD];
    ALL_TAC] THEN
  MATCH_MP_TAC(TAUT `p /\ (p ==> q) ==> p /\ q`) THEN CONJ_TAC THENL
   [ALL_TAC;
    ASM_SMT_TAC[IDELE_CLASS_GROUP_COHOMOLOGY_CYCLIC_SIZE;
      PRIME_ORDER_IMP_CYCLIC_GROUP]] THEN
  MP_TAC(SPEC_ALL NUMBER_FIELD_FIRST_INEQUALITY) THEN
  ASM_SIMP_TAC[PRIME_ORDER_IMP_CYCLIC_GROUP] THEN STRIP_TAC THEN
  SUBGOAL_THEN `CARD(group_carrier(quotient_group
    (unit_group(adele_ring (k:A ring)))
    (group_setmul (unit_group(adele_ring k)) (principal_ideles k)
    (IMAGE (idelic_norm (k,l) h) (group_carrier(unit_group(adele_ring l))))))) =
    extension_degree(k,l) (h:A->B)` ASSUME_TAC THENL
   [ASM_MESON_TAC[DIVIDES_ANTISYM; NUMBER_FIELD_NORM_INDEX_PRIME_DEGREE];
      ALL_TAC] THEN
  MP_TAC(SPEC_ALL IDELE_CLASS_TATE_COHOMOLOGY_0_NORM_QUOTIENT) THEN
  ASM_SIMP_TAC[PRIME_ORDER_IMP_CYCLIC_GROUP] THEN DISCH_TAC THEN
  MP_TAC(SPEC_ALL IDELE_CLASS_GROUP_TATE_COHOMOLOGY) THEN
  ASM_SIMP_TAC[PRIME_ORDER_IMP_CYCLIC_GROUP] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `CARD(group_carrier(FST(group_tate_cohomology_minus1
      (galois_group(k,l) (h:A->
          B)) (quotient_module
            (unit_group(adele_ring l),\n x. group_zpow
            (unit_group(adele_ring l)) x n) (principal_ideles l))
            (group_module_quotient_action
            (unit_group(adele_ring l),\n x. group_zpow
            (unit_group(adele_ring l)) x n) (principal_ideles l)
            (adele_transport (l,l)))))) = 1`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[EQ_MULT_LCANCEL; PRIME_IMP_NZ;
      ISOMORPHIC_GROUP_CARD_EQ; CARD_EQ_CARD];
    ALL_TAC] THEN
  ASM_SMT_TAC[cyclic_group; GROUP_COHOMOLOGY_1_TATE_CYCLIC;
    ISOMORPHIC_GROUP_TRIVIALITY; MODULE_ISOMORPHISM_IMP_ISOMORPHIC_GROUP;
    GROUP_CARRIER_HAS_SIZE_1; HAS_SIZE; PRIME_ORDER_IMP_CYCLIC_GROUP]);;

(* ------------------------------------------------------------------------- *)
(* H^1 of the idele class group under every subgroup of the Galois group     *)
(* (IDELE_CLASS_GROUP_COHOMOLOGY_1_TRIVIAL).                                 *)
(* ------------------------------------------------------------------------- *)

let IDELE_CLASS_GROUP_COHOMOLOGY_1_TRIVIAL = prove
 (`!k:A ring l:B ring h S.
        number_field k /\ number_field l /\ ring_homomorphism(k,l) h /\
        galois_extension(k,l) h /\ S subgroup_of galois_group(k,l) h
        ==> trivial_group(FST(group_cohomology
                               (subgroup_generated (galois_group(k,l) h) S)
                               (quotient_module
                                 (unit_group(adele_ring l),\n x. group_zpow
                                 (unit_group(adele_ring l)) x n)
                                 (principal_ideles l))
                                 (group_module_quotient_action
                                 (unit_group(adele_ring l),\n x. group_zpow
                                 (unit_group(adele_ring l)) x n)
                                 (principal_ideles l)
                                 (adele_transport (l,l))) 1))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPEC_ALL NUMBER_FIELD_TOWER_LAW) THEN
  ASM_SIMP_TAC[NUMBER_FIELD_IMP_FIELD] THEN
    DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  MATCH_MP_TAC(REWRITE_RULE[RIGHT_IMP_FORALL_THM; IMP_IMP]
    GROUP_COHOMOLOGY_1_TRIVIAL_SUBGROUPS) THEN
  EXISTS_TAC `integer_ring` THEN ASM_SIMP_TAC[FINITE_GALOIS_GROUP] THEN
  CONJ_TAC THENL
   [ASM_SMT_TAC[GROUP_MODULE_IDELES; GROUP_MODULE_QUOTIENT_MODULE];
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`H:(B->B)->bool`; `K:(B->B)->bool`] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `H:(B->B)->bool`;
                 `K:(B->B)->
                     bool`; `1`] IDELE_CLASS_GROUP_COHOMOLOGY_QUOTIENT) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CHOOSE_THEN (MP_TAC o MATCH_MP ISOMORPHIC_GROUP_TRIVIALITY o
    MATCH_MP MODULE_ISOMORPHISM_IMP_ISOMORPHIC_GROUP)) THEN
  ASM_SMT_TAC[NUMBER_FIELD_GALOIS_SUBGROUP_FIXED_FIELD;
    GALOIS_GROUP_QUOTIENT_FIXED_FIELDS; NUMBER_FIELD_TOWER_LAW;
    NUMBER_FIELD_IMP_FIELD; GALOIS_EXTENSION_EQ_CARD;
    GROUP_ISOMORPHISM_IMP_ISOMORPHIC; FINITE_GALOIS_GROUP;
    ISOMORPHIC_GROUP_CARD_EQ; ISOMORPHIC_GROUP_FINITENESS; CARD_EQ_CARD;
    IDELE_CLASS_GROUP_COHOMOLOGY_PRIME; NORMAL_SUBGROUP_IMP_SUBGROUP]);;

(* ------------------------------------------------------------------------- *)
(* The cyclic case and the norm index of a cyclic extension                  *)
(* (IDELE_CLASS_GROUP_COHOMOLOGY_CYCLIC, IDELE_NORM_INDEX_CYCLIC).           *)
(* ------------------------------------------------------------------------- *)

let IDELE_CLASS_GROUP_COHOMOLOGY_CYCLIC = prove
 (`!k:A ring l:B ring h.
        number_field k /\ number_field l /\ ring_homomorphism(k,l) h /\
        galois_extension(k,l) h /\ cyclic_group(galois_group(k,l) h)
        ==> trivial_group(FST(group_cohomology (galois_group(k,l) h)
                               (quotient_module
                                 (unit_group(adele_ring l),\n x. group_zpow
                                 (unit_group(adele_ring l)) x n)
                                 (principal_ideles l))
                                 (group_module_quotient_action
                                 (unit_group(adele_ring l),\n x. group_zpow
                                 (unit_group(adele_ring l)) x n)
                                 (principal_ideles l)
                                 (adele_transport (l,l))) 1)) /\
            group_carrier(FST(group_tate_cohomology_0 (galois_group(k,l) h)
                               (quotient_module
                                 (unit_group(adele_ring l),\n x. group_zpow
                                 (unit_group(adele_ring l)) x n)
                                 (principal_ideles l))
                                 (group_module_quotient_action
                                 (unit_group(adele_ring l),\n x. group_zpow
                                 (unit_group(adele_ring l)) x n)
                                 (principal_ideles l)
                                 (adele_transport (l,l))))) HAS_SIZE
            extension_degree(k,l) h /\
            group_carrier(FST(group_cohomology (galois_group(k,l) h)
                               (quotient_module
                                 (unit_group(adele_ring l),\n x. group_zpow
                                 (unit_group(adele_ring l)) x n)
                                 (principal_ideles l))
                                 (group_module_quotient_action
                                 (unit_group(adele_ring l),\n x. group_zpow
                                 (unit_group(adele_ring l)) x n)
                                 (principal_ideles l)
                                 (adele_transport (l,l))) 2)) HAS_SIZE
            extension_degree(k,l) h`,
  ASM_SMT_TAC[IDELE_CLASS_GROUP_COHOMOLOGY_1_TRIVIAL; CARRIER_SUBGROUP_OF;
    SUBGROUP_GENERATED_GROUP_CARRIER;
      IDELE_CLASS_GROUP_COHOMOLOGY_CYCLIC_SIZE]);;

let IDELE_NORM_INDEX_CYCLIC = prove
 (`!k:A ring l:B ring h.
        number_field k /\ number_field l /\ ring_homomorphism(k,l) h /\
        galois_extension(k,l) h /\ cyclic_group(galois_group(k,l) h)
        ==> group_carrier(quotient_group (unit_group(adele_ring k))
             (group_setmul (unit_group(adele_ring k)) (principal_ideles k)
               (IMAGE (idelic_norm (k,l) h)
                      (group_carrier(unit_group(adele_ring l)))))) HAS_SIZE
            extension_degree(k,l) h`,
  ASM_SMT_TAC[IDELE_CLASS_GROUP_COHOMOLOGY_CYCLIC;
    IDELE_CLASS_TATE_COHOMOLOGY_0_NORM_QUOTIENT; ISOMORPHIC_GROUP_CARD_EQ;
    ISOMORPHIC_GROUP_FINITENESS; HAS_SIZE; CARD_EQ_CARD]);;
