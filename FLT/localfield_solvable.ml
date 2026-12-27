(* ========================================================================= *)
(* Local fields: solvable Galois groups of finite extensions of Q_p. Let h   *)
(* make k a finite extension of Q_p and let j: k -> l be a field extension.  *)
(* For l finite and normal over k, the Galois group of l over k is solvable  *)
(* (PADIC_FINITE_EXTENSION_GALOIS_GROUP_SOLVABLE, in a general form: l need  *)
(* not lie in an algebraic closure of k). The group theory input is that a   *)
(* finite p-group is solvable (FINITE_PGROUP_IMP_SOLVABLE_GROUP of           *)
(* Library/grouptheory.ml).                                                  *)
(* ========================================================================= *)
(* Pruned for this repository: 1 of the 2 theorems of this file is kept.     *)

needs "FLT/localfield_cyclo.ml";;
needs "ANT/ramification_groups.ml";;

(* ------------------------------------------------------------------------- *)
(* Solvable Galois groups. For the Galois group G of l over k (normal, hence *)
(* Galois in characteristic 0), the integral closure b of Z_p in l is a DVR, *)
(* stable under G (INTEGRAL_ELEMENT_AUTOMORPHISM of                          *)
(* FLT/localfield_qbarp.ml); G permutes the maximal ideals of b              *)
(* (GALOIS_GROUP_ACTION_SUBRING of ANT/decomposition.ml), so it fixes the    *)
(* only one, Q, and the decomposition group D_Q is G. Then D_Q/I_Q is        *)
(* isomorphic to the Galois group of the finite residue field extension      *)
(* (DECOMPOSITION_GROUP_RESIDUE_EPIMORPHISM,                                 *)
(* FIRST_GROUP_ISOMORPHISM_THEOREM), which is cyclic                         *)
(* (CYCLIC_GALOIS_GROUP_FINITE_FIELD of Library/galois.ml); I_Q/G_1 is       *)
(* cyclic (INERTIA_GROUP_TAME_QUOTIENT of ANT/ramification_groups.ml) and    *)
(* G_1 is a p-group (INERTIA_GROUP_WILD_PGROUP), solvable by                 *)
(* FINITE_PGROUP_IMP_SOLVABLE_GROUP; SOLVABLE_GROUP_NORMAL_EXTENSION,        *)
(* applied twice, gives the solvability of G.                                *)
(* ------------------------------------------------------------------------- *)

let PADIC_FINITE_EXTENSION_GALOIS_GROUP_SOLVABLE = prove
 (`!p (k:B ring) (l:C ring) h j.
        prime p /\ finite_extension(padic_number_field p,k) h /\
        finite_extension(k,l) j /\ normal_extension(k,l) j
        ==> solvable_group(galois_group(k,l) j)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `field_extension(padic_number_field p,k)
     (h:padic_number->B) /\
    field_extension(k:B ring,l:C ring) j /\
    field_extension(padic_number_field p,l) ((j:B->C) o h) /\
    finite_extension(padic_number_field p,l) ((j:B->C) o h) /\
    field(l:C ring)`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[finite_extension; FINITE_EXTENSION_TRANS; field_extension];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_homomorphism(padic_integer_ring p,k)
     ((h:padic_number->B) o
      padic_integer_inclusion p) /\
    ring_homomorphism(padic_integer_ring p,l)
     (((j:B->C) o h) o padic_integer_inclusion p) /\
    ring_homomorphism(k:B ring,l:C ring) j`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[RING_HOMOMORPHISM_COMPOSE; FIELD_EXTENSION_IMP_HOMOMORPHISM;
      RING_MONOMORPHISM_IMP_HOMOMORPHISM; padic_integer_inclusion;
      padic_number_field; RING_MONOMORPHISM_FRACTIONATE];
    ALL_TAC] THEN
  SUBGOAL_THEN `galois_extension(k:B ring,l:C ring) j` ASSUME_TAC THENL
   [ASM_SMT_TAC[galois_extension; SEPARABLE_EXTENSION_CHAR0;
      FINITE_IMP_ALGEBRAIC_EXTENSION; PADIC_NUMBER_FIELD_CHAR;
      RING_CHAR_MONOMORPHIC_IMAGE; FIELD_EXTENSION_IMP_MONOMORPHISM];
    ALL_TAC] THEN
  ABBREV_TAC
   `icl = {x | integral_element (padic_integer_ring p,l:C ring)
                (((j:B->C) o
                  (h:padic_number->B)) o
                 padic_integer_inclusion p) x}` THEN
  POP_ASSUM(LABEL_TAC "icldef") THEN
  SUBGOAL_THEN `(icl:C->bool) subring_of l` ASSUME_TAC THENL
   [ASM_SMT_TAC[INTEGRAL_CLOSURE_SUBRING];
    ALL_TAC] THEN
  ABBREV_TAC `b = subring_generated (l:C ring) icl` THEN
  SUBGOAL_THEN
   `ring_carrier b = (icl:C->bool) /\
    subring_generated l (ring_carrier b) = (b:C ring)`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "b" THEN ASM_SIMP_TAC[CARRIER_SUBRING_GENERATED_SUBRING];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!f. f IN group_carrier(galois_group(k,l) (j:B->C))
        ==> IMAGE f (ring_carrier b) SUBSET ring_carrier (b:C ring)`
  ASSUME_TAC THENL
   [ASM_REWRITE_TAC[] THEN X_GEN_TAC `f:C->C` THEN
    REWRITE_TAC[IN_GALOIS_GROUP] THEN STRIP_TAC THEN
    USE_THEN "icldef" (SUBST1_TAC o SYM) THEN
    REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; IN_ELIM_THM] THEN
    X_GEN_TAC `x:C` THEN DISCH_TAC THEN
    MP_TAC(ISPECL
     [`padic_integer_ring p`; `l:C ring`;
      `((j:B->C) o (h:padic_number->B)) o
       padic_integer_inclusion p`; `f:C->C`; `x:C`]
      INTEGRAL_ELEMENT_AUTOMORPHISM) THEN
    ASM_SMT_TAC[o_THM; RING_HOMOMORPHISM_IN_CARRIER; integral_element];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`p:num`; `l:C ring`; `(j:B->C) o (h:padic_number->B)`]
    PADIC_FINITE_EXTENSION_DVR) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN `?Q:C->bool. maximal_ideal b Q` STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[DVR; local_ring];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `dedekind_domain(b:C ring) /\ prime_ideal b Q /\ ring_ideal b Q /\
    ~(Q = {ring_0 l}) /\ field_of_fractions (b,l) I /\
    FINITE(ring_carrier(quotient_ring b Q))`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THENL
     [ASM_SIMP_TAC[DVR_IMP_DEDEKIND];
      ASM_SIMP_TAC[MAXIMAL_IMP_PRIME_IDEAL];
      ASM_SIMP_TAC[MAXIMAL_IMP_RING_IDEAL];
      ASM_SMT_TAC[DVR; MAXIMAL_IDEAL_0; SUBRING_GENERATED];
      MP_TAC(ISPECL
       [`padic_integer_ring p`; `l:C ring`; `(j:B->C) o (h:padic_number->B)`]
        INTEGRAL_CLOSURE_FIELD_OF_FRACTIONS) THEN
      ASM_SIMP_TAC[GSYM padic_number_field; GSYM padic_integer_inclusion;
        FINITE_IMP_ALGEBRAIC_EXTENSION];
      ASM_SMT_TAC[PADIC_FINITE_EXTENSION_RESIDUE_FIELD]];
    ALL_TAC] THEN
  SUBGOAL_THEN `!Q':C->bool. maximal_ideal b Q' ==> Q' = Q`
  (LABEL_TAC "uniq") THENL
   [ASM_SMT_TAC[DVR; local_ring];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `decomposition_group(k,l) (j:B->C) Q = galois_group(k,l) j`
  (SUBST1_TAC o SYM) THENL
   [REWRITE_TAC[decomposition_group] THEN
    GEN_REWRITE_TAC RAND_CONV [GSYM SUBGROUP_GENERATED_GROUP_CARRIER] THEN
    AP_TERM_TAC THEN GEN_REWRITE_TAC I [EXTENSION] THEN
    REWRITE_TAC[IN_ELIM_THM] THEN
    X_GEN_TAC `f:C->C` THEN EQ_TAC THEN SIMP_TAC[] THEN DISCH_TAC THEN
    USE_THEN "uniq" MATCH_MP_TAC THEN
    MP_TAC(ISPECL [`j:B->C`; `k:B ring`; `l:C ring`; `b:C ring`]
      GALOIS_GROUP_ACTION_SUBRING) THEN
    ASM_SMT_TAC[group_action];
    ALL_TAC] THEN
  REMOVE_THEN "uniq" (K ALL_TAC) THEN
  SUBGOAL_THEN
   `group_carrier(inertia_group(k,l) (j:B->C) b Q) SUBSET
    {f | f IN group_carrier(galois_group(k,l) j) /\ IMAGE f Q = Q} /\
    group_carrier(inertia_group(k,l) (j:B->C) b (ideal_pow b Q 2)) SUBSET
    {f | f IN group_carrier(galois_group(k,l) j) /\ IMAGE f Q = Q /\
         !x. x IN ring_carrier b ==> ring_sub l (f x) x IN Q} /\
    group_carrier(inertia_group(k,l) (j:B->C) b (ideal_pow b Q 2)) SUBSET
    group_carrier(inertia_group(k,l) j b Q)`
  STRIP_ASSUME_TAC THENL
   [MP_TAC(ISPECL [`j:B->C`; `k:B ring`; `l:C ring`; `b:C ring`; `Q:C->bool`]
      (CONJUNCT1 INERTIA_GROUP)) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[DECOMPOSITION_GROUP; IN_ELIM_THM];
      ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`j:B->C`; `k:B ring`; `l:C ring`; `b:C ring`;
                   `Q:C->bool`; `0`; `1`] INERTIA_GROUP_IDEAL_POW_MONO) THEN
    ASM_REWRITE_TAC[ARITH; MATCH_MP IDEAL_POW_1
                      (ASSUME `ring_ideal b (Q:C->bool)`)] THEN
    DISCH_TAC THEN ASM SET_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `subgroup_generated (decomposition_group(k,l) (j:B->C) Q)
      (group_carrier(inertia_group(k,l) j b Q)) =
    inertia_group(k,l) j b Q /\
    subgroup_generated (inertia_group(k,l) (j:B->C) b Q)
      (group_carrier(inertia_group(k,l) j b (ideal_pow b Q 2))) =
    inertia_group(k,l) j b (ideal_pow b Q 2)`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[decomposition_group; SUBGROUP_GENERATED_IDEMPOT;
     INERTIA_GROUP_SUBGROUP_GENERATED_CARRIER];
    ALL_TAC] THEN
  MATCH_MP_TAC SOLVABLE_GROUP_NORMAL_EXTENSION THEN
  EXISTS_TAC `group_carrier(inertia_group(k,l) (j:B->C) b Q)` THEN
  ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC INERTIA_GROUP_NORMAL_SUBGROUP THEN ASM_REWRITE_TAC[];
    MP_TAC(ISPECL [`j:B->C`; `k:B ring`; `l:C ring`; `b:C ring`; `Q:C->bool`]
      DECOMPOSITION_GROUP_RESIDUE_HOMOMORPHISM) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[DECOMPOSITION_GROUP; IN_ELIM_THM];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`j:B->C`; `k:B ring`; `l:C ring`; `b:C ring`; `Q:C->bool`]
      DECOMPOSITION_GROUP_RESIDUE_EPIMORPHISM) THEN
    ASM_REWRITE_TAC[] THEN
    ABBREV_TAC
     `rmap = \f X. if X IN ring_carrier(quotient_ring b Q)
                   then IMAGE (f:C->C) X else X` THEN
    REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`decomposition_group(k,l) (j:B->C) Q`;
                   `galois_group
                     (subring_generated (quotient_ring b Q)
                       (IMAGE (ring_coset b Q o (j:B->C))
                         {a | a IN ring_carrier k /\ j a IN ring_carrier b}),
                      quotient_ring b (Q:C->bool)) I`;
                   `rmap:(C->C)->(C->bool)->(C->bool)`]
      FIRST_GROUP_ISOMORPHISM_THEOREM) THEN
    ASM_REWRITE_TAC[group_image] THEN
    FIRST_ASSUM(SUBST1_TAC o CONJUNCT2 o GEN_REWRITE_RULE I
      [group_epimorphism]) THEN
    REWRITE_TAC[SUBGROUP_GENERATED_GROUP_CARRIER] THEN
    ASM_SMT_TAC[ISOMORPHIC_GROUP_ABELIANNESS; CYCLIC_IMP_ABELIAN_GROUP;
      CYCLIC_GALOIS_GROUP_FINITE_FIELD; field_extension; FIELD_QUOTIENT_RING;
      FINITE_INTEGRAL_DOMAIN_IMP_FIELD; INTEGRAL_DOMAIN_SUBRING_GENERATED;
      FIELD_IMP_INTEGRAL_DOMAIN; FINITE_SUBSET;
      RING_CARRIER_SUBRING_GENERATED_SUBSET; RING_MONOMORPHISM_INCLUSION;
      I_DEF];
    MATCH_MP_TAC SOLVABLE_GROUP_NORMAL_EXTENSION THEN
    EXISTS_TAC
     `group_carrier(inertia_group(k,l) (j:B->C) b (ideal_pow b Q 2))` THEN
    ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
     [UNDISCH_THEN
       `subgroup_generated (decomposition_group(k,l) (j:B->C) Q)
          (group_carrier(inertia_group(k,l) j b Q)) =
        inertia_group(k,l) j b Q` (SUBST1_TAC o SYM) THEN
      MATCH_MP_TAC NORMAL_SUBGROUP_OF_SUBGROUP_GENERATED THEN
      ASM_REWRITE_TAC[] THEN
      MP_TAC(ISPECL [`j:B->C`; `k:B ring`; `l:C ring`; `b:C ring`;
                     `Q:C->bool`; `1`] INERTIA_GROUP_IDEAL_POW_NORMAL) THEN
      ASM_REWRITE_TAC[ARITH];
      ASM_SMT_TAC[CYCLIC_IMP_ABELIAN_GROUP; INERTIA_GROUP_TAME_QUOTIENT];
      ASM_SMT_TAC[FINITE_PGROUP_IMP_SOLVABLE_GROUP;
        FINITE_INTEGRAL_DOMAIN_CHAR; FIELD_IMP_INTEGRAL_DOMAIN;
        FIELD_QUOTIENT_RING; FINITE_SUBSET; FINITE_GALOIS_GROUP;
        INERTIA_GROUP_WILD_PGROUP]]]);;
