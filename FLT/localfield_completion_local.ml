(* ========================================================================= *)
(* The completion of a number field at a prime as a local field.             *)
(*                                                                           *)
(* A local field is met in three models: the field of fractions K_P of the   *)
(* completion of the integers of a number field k at a nonzero prime P       *)
(* (FLT/localfield.ml, FLT/adele_basechange.ml), a finite extension of Q_q   *)
(* (FLT/localfield_brauerunr.ml), and the predicate local_field of           *)
(* ANT/local_fields.ml on the field alone. The second is related to the      *)
(* third in ANT/local_extensions.ml                                          *)
(* (LOCAL_FIELD_PADIC_FINITE_EXTENSION_SETTING). This file relates the first *)
(* to the third: K_P is a local field of characteristic zero whose integers  *)
(* are the completed integers, whose residue field has as many elements as   *)
(* O_k/P, and in which the image of an element of P of valuation 1 is a      *)
(* uniformizer (NUMBER_FIELD_COMPLETION_LOCAL_FIELD); such elements exist    *)
(* (NUMBER_FIELD_PRIME_UNIFORMIZER_EXISTS).                                  *)
(*                                                                           *)
(* The field of fractions of a complete discrete valuation ring r with       *)
(* finite residue field is a local field whose integers are r, with the      *)
(* maximal ideal, the residue field and the uniformizers of r                *)
(* (LOCAL_FIELD_FRACTION_RING_INTEGERS).                                     *)
(* ========================================================================= *)

needs "FLT/adele_galois.ml";;
needs "ANT/local_fields.ml";;

let localfield_completion_local_saved_interface = !the_interface;;
prioritize_num();;

(* ------------------------------------------------------------------------- *)
(* The field of fractions of a complete discrete valuation ring with finite  *)
(* residue field.                                                            *)
(* ------------------------------------------------------------------------- *)

let LOCAL_FIELD_FRACTION_RING_INTEGERS = prove
 (`!(r:A ring) m.
        DVR r /\ maximal_ideal r m /\ adically_complete r m /\
        FINITE(ring_carrier(quotient_ring r m))
        ==> local_field(fraction_ring r) /\
            ring_isomorphism
             (r,local_integers(fraction_ring r))
             (ring_fractionate r {a | ring_regular r a}) /\
            local_maximal_ideal(fraction_ring r) =
            IMAGE (ring_fractionate r {a | ring_regular r a}) m /\
            CARD(ring_carrier(local_residue_field(fraction_ring r))) =
            CARD(ring_carrier(quotient_ring r m)) /\
            (!t. t IN ring_carrier r /\ ideal_generated r {t} = m
                 ==> local_uniformizer (fraction_ring r)
                       (ring_fractionate r {a | ring_regular r a} t))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPEC_ALL LOCAL_FIELD_FRACTION_RING) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  ABBREV_TAC `k = fraction_ring (r:A ring)` THEN
  ABBREV_TAC `fr = ring_fractionate (r:A ring) {a | ring_regular r a}` THEN
  SUBGOAL_THEN
   `ring_isomorphism
     (r:A ring,local_integers (k:(A#A->bool)ring)) (fr:A->(A#A->bool))`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[LOCAL_INTEGERS_SUBRING_GENERATED; RING_ISOMORPHISM_ONTO_IMAGE;
     ring_image; FIELD_OF_FRACTIONS_FRACTION_RING;
     DEDEKIND_IMP_INTEGRAL_DOMAIN; DVR_IMP_DEDEKIND; field_of_fractions];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `local_maximal_ideal (k:(A#A->bool)ring) = IMAGE (fr:A->(A#A->bool)) m`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[MAXIMAL_IDEAL_LOCAL_INTEGERS;
     MAXIMAL_IDEAL_ISOMORPHIC_IMAGE_EQ; maximal_ideal; proper_ideal;
       RING_IDEAL_IMP_SUBSET];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [CONV_TAC SYM_CONV THEN MATCH_MP_TAC ISOMORPHIC_RING_CARD THEN
    ASM_SMT_TAC[local_residue_field; isomorphic_ring;
      RING_ISOMORPHISM_QUOTIENT_RING_IMAGE; maximal_ideal; proper_ideal];
    X_GEN_TAC `t:A` THEN STRIP_TAC THEN REWRITE_TAC[local_uniformizer] THEN
    CONJ_TAC THENL
     [ASM_SIMP_TAC[FUN_IN_IMAGE]; ALL_TAC] THEN
    MP_TAC(ISPECL
     [`r:A ring`; `local_integers (k:(A#A->bool)ring)`;
      `fr:A->(A#A->bool)`; `{t:A}`] IDEAL_GENERATED_BY_EPIMORPHIC_IMAGE) THEN
    ASM_SIMP_TAC[RING_ISOMORPHISM_IMP_EPIMORPHISM; SING_SUBSET;
                 IMAGE_CLAUSES]]);;

(* ------------------------------------------------------------------------- *)
(* The completion of a number field at a nonzero prime.                      *)
(* ------------------------------------------------------------------------- *)

let NUMBER_FIELD_COMPLETION_LOCAL_FIELD = prove
 (`!(k:A ring) P.
        number_field k /\ prime_ideal (ring_of_integers k) P /\
        ~(P = {ring_0 k})
        ==> local_field
             (fraction_ring(adic_completion_ring (ring_of_integers k) P)) /\
            ring_char
             (fraction_ring(adic_completion_ring (ring_of_integers k) P)) =
            0 /\
            ring_isomorphism
             (adic_completion_ring (ring_of_integers k) P,
              local_integers
               (fraction_ring(adic_completion_ring (ring_of_integers k) P)))
             (ring_fractionate (adic_completion_ring (ring_of_integers k) P)
               {a | ring_regular
                     (adic_completion_ring (ring_of_integers k) P) a}) /\
            CARD(ring_carrier(local_residue_field
              (fraction_ring(adic_completion_ring (ring_of_integers k) P)))) =
            CARD(ring_carrier(quotient_ring (ring_of_integers k) P)) /\
            (!t. t IN P /\ ~(t = ring_0 k) /\
                 ideal_valuation (ring_of_integers k) P
                   (ideal_generated (ring_of_integers k) {t}) = 1
                 ==> local_uniformizer
                      (fraction_ring
                        (adic_completion_ring (ring_of_integers k) P))
                      (ring_fractionate
                        (adic_completion_ring (ring_of_integers k) P)
                        {a | ring_regular
                              (adic_completion_ring (ring_of_integers k) P)
                              a}
                        (adic_completion_ring_map (ring_of_integers k) P
                           t)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP DEDEKIND_RING_OF_INTEGERS) THEN
  MP_TAC(ISPECL [`ring_of_integers (k:A ring)`; `P:A->bool`]
    DEDEKIND_ADIC_COMPLETION) THEN
  ASM_SIMP_TAC[RING_OF_INTEGERS] THEN STRIP_TAC THEN
  ABBREV_TAC `r = adic_completion_ring (ring_of_integers (k:A ring)) P` THEN
  ABBREV_TAC
   `m = ideal_generated (r:(num->A->bool)ring)
         (IMAGE (adic_completion_ring_map (ring_of_integers (k:A ring)) P)
                P)` THEN
  SUBGOAL_THEN
   `FINITE(ring_carrier(quotient_ring (r:(num->A->bool)ring) m))`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[DEDEKIND_ADIC_COMPLETION_RESIDUE_FINITE;
      RING_OF_INTEGERS_FINITE_QUOTIENT; PRIME_IMP_RING_IDEAL;
        RING_OF_INTEGERS];
    ALL_TAC] THEN
  ASM_SIMP_TAC[LOCAL_FIELD_FRACTION_RING_INTEGERS] THEN
  REPEAT CONJ_TAC THENL
   [ASM_SMT_TAC[RING_CHAR_MONOMORPHIC_IMAGE; RING_ISOMORPHISM_IMP_MONOMORPHISM;
     RING_CHAR_LOCAL_INTEGERS; ring_of_integers; RING_CHAR_SUBRING_GENERATED;
     number_field; LOCAL_FIELD_FRACTION_RING_INTEGERS];
    ASM_SMT_TAC[ISOMORPHIC_RING_CARD; DEDEKIND_ADIC_COMPLETION_RESIDUE_FIELD;
      RING_OF_INTEGERS];
    ASM_SMT_TAC[PRIME_IMP_RING_IDEAL; RING_IDEAL_IMP_SUBSET;
      RING_HOMOMORPHISM_IN_CARRIER; RING_MONOMORPHISM_IMP_HOMOMORPHISM;
      DEDEKIND_ADIC_COMPLETION_UNIFORMIZER; DEDEKIND_IN_IDEAL_POW_VALUATION;
      RING_OF_INTEGERS; LOCAL_FIELD_FRACTION_RING_INTEGERS]]);;

let NUMBER_FIELD_PRIME_UNIFORMIZER_EXISTS = prove
 (`!(k:A ring) P.
        number_field k /\ prime_ideal (ring_of_integers k) P /\
        ~(P = {ring_0 k})
        ==> ?t. t IN P /\ ~(t = ring_0 k) /\
                ideal_valuation (ring_of_integers k) P
                  (ideal_generated (ring_of_integers k) {t}) = 1`,
  ASM_SMT_TAC[DEDEKIND_RING_OF_INTEGERS; DEDEKIND_PRIME_IDEAL_UNIFORMIZER;
    RING_OF_INTEGERS; PRIME_IMP_RING_IDEAL; RING_IDEAL_IMP_SUBSET;
    IN_RING_IDEAL_0; RING_IDEAL_IDEAL_POW;
    DEDEKIND_IN_IDEAL_POW_VALUATION; IDEAL_POW_1]);;

the_interface := localfield_completion_local_saved_interface;;
