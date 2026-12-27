(* ========================================================================= *)
(* Existence of a Haar measure on the idele group of a number field:         *)
(*                                                                           *)
(*   - EXISTS_HAAR_MEASURE_IDELE_NUMBER_FIELD:                               *)
(*     for a number field k, the unit group of the adele ring with the       *)
(*     idele topology has a Haar measure.                                    *)
(*                                                                           *)
(* The idele group is the product of the infinite ideles and the finite      *)
(* ideles. The finite part comes from the index content of the               *)
(* congruence unit subgroups (open and compact, a neighbourhood base of      *)
(* 1); the infinite part is an additive Haar measure of the infinite         *)
(* adeles, restricted to the units, with the density 1/|z|                   *)
(* (HAAR_MEASURE_INFINITE_IDELE_DENSITY of FLT/idelefundomain.ml); the       *)
(* product measure of the two parts is a Haar measure of the product.        *)
(* ========================================================================= *)

needs "Multivariate/measure.ml";;
needs "FLT/adelichaar.ml";;
needs "FLT/ideleclass_haar.ml";;
needs "Multivariate/complex_ring.ml";;
needs "FLT/idelefundomain.ml";;

(* ------------------------------------------------------------------------- *)
(* Lemmas (in order): the sets n! O^ of finite adeles decrease, and every    *)
(* neighbourhood of 0 contains one of them                                   *)
(* (FINITE_ADELE_RING_HAAR_ADH_NBHD of FLT/adelichaar.ml); a closed set of   *)
(* finite ideles inside the integral units is compact, hence closed in the   *)
(* finite adeles, so the congruence units 1 + n! O^ are a neighbourhood base *)
(* of 1 in the finite ideles; they are subgroups and open in the finite      *)
(* ideles (INTEGRAL_FINITE_UNIT_CONGRUENCE_SUBGROUP,                         *)
(* OPEN_IN_INTEGRAL_FINITE_UNIT_CONGRUENCE of FLT/ideles.ml), hence closed,  *)
(* and compact as subsets of the integral units, which gives the Haar        *)
(* measure of the finite ideles; and the Haar measure of the units of a      *)
(* product of two rings.                                                     *)
(* ------------------------------------------------------------------------- *)

let EXISTS_HAAR_MEASURE_IDELE_NUMBER_FIELD_IHE_F_FACT_SUC_IMAGE = prove
 (`!(r:A ring) s n. s subring_of r
     ==> IMAGE (ring_mul r (ring_of_num r (FACT(SUC n)))) s SUBSET
         IMAGE (ring_mul r (ring_of_num r (FACT n))) s`,
  ASM_SMT_TAC[IN_IMAGE; subring_of; FACT;
    RING_OF_NUM_MUL; RING_MUL_ASSOC; IN_SUBRING_NUM]);;

let EXISTS_HAAR_MEASURE_IDELE_NUMBER_FIELD_IHE_F_NBHD = prove
 (`!k:A ring. number_field k
   ==> !v. open_in (finite_adele_topology (ring_of_integers k)) v /\
           ring_0 (finite_adele_ring (ring_of_integers k)) IN v
           ==> ?n. IMAGE (ring_mul (finite_adele_ring (ring_of_integers k))
                    (ring_of_num (finite_adele_ring (ring_of_integers k))
                                 (FACT n)))
                   (integral_finite_adeles (ring_of_integers k)) SUBSET v`,
  MATCH_ACCEPT_TAC FINITE_ADELE_RING_HAAR_ADH_NBHD);;

let EXISTS_HAAR_MEASURE_IDELE_NUMBER_FIELD_IHE_NBG = prove
 (`!(r:A ring) v.
     dedekind_domain r /\
     (!P. prime_ideal r P /\ ~(P = {ring_0 r})
          ==> FINITE(ring_carrier(quotient_ring r P))) /\
     (!w. open_in (finite_adele_topology r) w /\
          ring_0 (finite_adele_ring r) IN w
          ==> ?n. IMAGE (ring_mul (finite_adele_ring r)
                          (ring_of_num (finite_adele_ring r) (FACT n)))
                        (integral_finite_adeles r) SUBSET w) /\
     open_in (finite_idele_topology r) v /\ ring_1 (finite_adele_ring r) IN v
     ==> ?n. {x | ring_unit (subring_generated (finite_adele_ring r)
                               (integral_finite_adeles r)) x /\
                  ?z. z IN integral_finite_adeles r /\
                      x = ring_add (finite_adele_ring r)
                           (ring_1 (finite_adele_ring r))
                           (ring_mul (finite_adele_ring r)
                             (ring_of_num (finite_adele_ring r) (FACT n)) z)}
             SUBSET v`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (LABEL_TAC "nb") STRIP_ASSUME_TAC))) THEN
  MP_TAC(SPEC_ALL COMPACT_IN_INTEGRAL_FINITE_IDELES) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP COMPACT_IN_SUBSET_TOPSPACE) THEN
  REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN DISCH_TAC THEN
  ABBREV_TAC
   `c = {x | ring_unit (subring_generated (finite_adele_ring (r:A ring))
                         (integral_finite_adeles r)) x} INTER
        (topspace (finite_idele_topology r) DIFF v)` THEN
  SUBGOAL_THEN `closed_in (finite_adele_topology (r:A ring)) c` ASSUME_TAC
  THENL
   [ASM_SMT_TAC[COMPACT_IN_IMP_CLOSED_IN;
     HAUSDORFF_SPACE_FINITE_ADELE_TOPOLOGY; IMAGE_COMPACT_IN; IMAGE_ID;
     CONTINUOUS_MAP_FINITE_IDELE_INCLUSION; COMPACT_INTER_CLOSED_IN;
     CLOSED_IN_DIFF; CLOSED_IN_TOPSPACE];
    ALL_TAC] THEN
  REMOVE_THEN "nb" (MP_TAC o SPEC
   `{x | x IN topspace (finite_adele_topology (r:A ring)) /\
         ring_add (finite_adele_ring r) (ring_1 (finite_adele_ring r)) x IN
         topspace (finite_adele_topology r) DIFF c}`) THEN
  ANTS_TAC THENL
   [CONJ_TAC THENL
     [MATCH_MP_TAC OPEN_IN_CONTINUOUS_MAP_PREIMAGE THEN
      EXISTS_TAC `finite_adele_topology (r:A ring)` THEN
      ASM_SIMP_TAC[OPEN_IN_DIFF; OPEN_IN_TOPSPACE; CONTINUOUS_MAP_RING_ADD;
        TOPOLOGICAL_RING_FINITE_ADELE_RING; CONTINUOUS_MAP_ID;
        CONTINUOUS_MAP_CONST; TOPSPACE_FINITE_ADELE_TOPOLOGY; RING_1];
      ASM_SMT_TAC[TOPSPACE_FINITE_ADELE_TOPOLOGY; RING_0;
        RING_ADD_RZERO; RING_1]];
    ALL_TAC] THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `n:num` THEN
  REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; IN_ELIM_THM] THEN
  ASM_SMT_TAC[]);;

let EXISTS_HAAR_MEASURE_IDELE_NUMBER_FIELD_IHE_FIN = prove
 (`!k:A ring.
     number_field k
     ==> ?m. haar_measure (unit_group(finite_adele_ring(ring_of_integers k)))
                          (finite_idele_topology(ring_of_integers k)) m`,
  X_GEN_TAC `k:A ring` THEN DISCH_TAC THEN
  MP_TAC(ISPECL
   [`unit_group(finite_adele_ring(ring_of_integers(k:A ring)))`;
    `finite_idele_topology(ring_of_integers(k:A ring))`;
    `\n. {x | ring_unit (subring_generated
                (finite_adele_ring (ring_of_integers (k:A ring)))
                (integral_finite_adeles (ring_of_integers k))) x /\
              ?z. z IN integral_finite_adeles (ring_of_integers k) /\
                  x = ring_add (finite_adele_ring (ring_of_integers k))
                       (ring_1 (finite_adele_ring (ring_of_integers k)))
                       (ring_mul (finite_adele_ring (ring_of_integers k))
                         (ring_of_num (finite_adele_ring (ring_of_integers k))
                           (FACT n)) z)}`]
   HAAR_MEASURE_INDEX_CONTENT) THEN
  ANTS_TAC THENL [ALL_TAC; SMT_TAC[]] THEN
  ASM_SIMP_TAC[TOPOLOGICAL_GROUP_FINITE_IDELES; DEDEKIND_RING_OF_INTEGERS;
    HAUSDORFF_SPACE_FINITE_IDELE_TOPOLOGY;
    SECOND_COUNTABLE_FINITE_IDELE_TOPOLOGY; COUNTABLE_RING_OF_INTEGERS] THEN
  REPEAT CONJ_TAC THENL
   [X_GEN_TAC `n:num` THEN
    MATCH_MP_TAC(TAUT `a /\ (a ==> b) /\ (a /\ b ==> c) ==> a /\ b /\ c`) THEN
    REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC INTEGRAL_FINITE_UNIT_CONGRUENCE_SUBGROUP THEN
      SIMP_TAC[INTEGRAL_FINITE_ADELES_SUBRING; IN_SUBRING_NUM];
      ASM_SMT_TAC[OPEN_IN_INTEGRAL_FINITE_UNIT_CONGRUENCE;
        RING_HOMOMORPHISM_FINITE_ADELE_MAP; RING_OF_INTEGERS_FRACTION_FIELD;
        RING_HOMOMORPHISM_RING_OF_NUM; RING_UNIT_HOMOMORPHIC_IMAGE; FIELD_UNIT;
        NUMBER_FIELD_IMP_FIELD; RING_OF_NUM; RING_OF_NUM_EQ_0; number_field;
        DIVIDES_ZERO; FACT_NZ];
      ASM_SMT_TAC[CLOSED_COMPACT_IN; COMPACT_IN_INTEGRAL_FINITE_IDELES;
        DEDEKIND_RING_OF_INTEGERS; RING_OF_INTEGERS_FINITE_RESIDUE_FIELDS;
        CLOSED_IN_OPEN_SUBGROUP; TOPOLOGICAL_GROUP_FINITE_IDELES]];
    X_GEN_TAC `n:num` THEN
    MP_TAC(SPEC `n:num` (MATCH_MP
      EXISTS_HAAR_MEASURE_IDELE_NUMBER_FIELD_IHE_F_FACT_SUC_IMAGE
      (ISPEC `ring_of_integers(k:A ring)` INTEGRAL_FINITE_ADELES_SUBRING)))
    THEN REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; IN_IMAGE; IN_ELIM_THM] THEN
    MESON_TAC[];
    ASM_SIMP_TAC[UNIT_GROUP; EXISTS_HAAR_MEASURE_IDELE_NUMBER_FIELD_IHE_NBG;
      DEDEKIND_RING_OF_INTEGERS; RING_OF_INTEGERS_FINITE_RESIDUE_FIELDS;
      EXISTS_HAAR_MEASURE_IDELE_NUMBER_FIELD_IHE_F_NBHD]]);;

let EXISTS_HAAR_MEASURE_UNIT_GROUP_PROD_RING = prove
 (`!(r:A ring) (r':B ring) top top'.
        (?m. haar_measure (unit_group r) top m) /\
        (?m. haar_measure (unit_group r') top' m) /\
        second_countable top /\ second_countable top'
        ==> ?m. haar_measure (unit_group(prod_ring r r'))
                             (prod_topology top top') m`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 (X_CHOOSE_TAC `m1:A measure_space`)
   (CONJUNCTS_THEN2 (X_CHOOSE_TAC `m2:B measure_space`) STRIP_ASSUME_TAC)) THEN
  EXISTS_TAC
   `pushforward_measure (\x:A#B. x)
      (group_carrier(unit_group(prod_ring r r')))
      (prod_measure (m1:A measure_space) (m2:B measure_space))` THEN
  MATCH_MP_TAC HAAR_MEASURE_PUSHFORWARD_ISOMORPHISM THEN
  MAP_EVERY EXISTS_TAC
   [`prod_group (unit_group (r:A ring)) (unit_group (r':B ring))`;
    `prod_topology (top:A topology) (top':B topology)`] THEN
  ASM_SMT_TAC[HAAR_MEASURE_PROD_GROUP; HOMEOMORPHIC_MAP_ID;
    GROUP_ISOMORPHISM_INVERSE; UNIT_GROUP_PROD_RING; I_THM]);;

let EXISTS_HAAR_MEASURE_IDELE_NUMBER_FIELD =
  prove
   (`!k:A ring. number_field k
       ==> ?m. haar_measure (unit_group(adele_ring k)) (idele_topology k) m`,
    ASM_SMT_TAC[adele_ring; idele_topology;
      EXISTS_HAAR_MEASURE_UNIT_GROUP_PROD_RING;
      EXISTS_HAAR_MEASURE_IDELE_NUMBER_FIELD_IHE_FIN;
      SECOND_COUNTABLE_INFINITE_IDELE_TOPOLOGY;
      SECOND_COUNTABLE_FINITE_IDELE_TOPOLOGY; DEDEKIND_RING_OF_INTEGERS;
      COUNTABLE_RING_OF_INTEGERS; INFINITE_ADELE_RING_HAAR;
      HAAR_MEASURE_INFINITE_IDELE_DENSITY]);;
