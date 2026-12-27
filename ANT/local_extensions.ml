(* ========================================================================= *)
(* Finite extensions of local fields.                                        *)
(*                                                                           *)
(* A finite extension of a local field of characteristic zero is a local     *)
(* field whose integers are the integral closure                             *)
(* (LOCAL_FIELD_FINITE_EXTENSION). The canonical isomorphism                 *)
(* local_fraction_map k from fraction_ring(local_integers k) onto k carries  *)
(* the theorems about extensions of the field of fractions of a complete     *)
(* discrete valuation ring over to extensions of k. The last sections do the *)
(* same for the theorems about finite extensions of padic_number_field p,    *)
(* which speak of the integral closure of the p-adic integers                *)
(* (LOCAL_FIELD_PADIC_SETTING).                                              *)
(* ========================================================================= *)
(* Pruned for this repository: 14 of the 22 theorems of this file are kept.  *)

needs "ANT/local_fields.ml";;
needs "FLT/localfield_brauer.ml";;
needs "FLT/localfield_qbarp.ml";;

(* ------------------------------------------------------------------------- *)
(* A finite extension of a local field of characteristic zero is a local     *)
(* field, and its integers are the integral closure.                         *)
(* ------------------------------------------------------------------------- *)

let LOCAL_FIELD_FINITE_EXTENSION = prove
 (`!(k:A ring) (l:B ring) h.
        local_field k /\ ring_char k = 0 /\ finite_extension (k,l) h
        ==> local_field l /\ ring_char l = 0 /\
            ring_carrier(local_integers l) =
            {x | integral_element (local_integers k,l) h x}`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ABBREV_TAC `r = local_integers (k:A ring)` THEN
  ABBREV_TAC
   `ph = fraction_field_map (r:A ring,fraction_ring r)
          (ring_fractionate r {a | ring_regular r a}) (k:A ring) I` THEN
  SUBGOAL_THEN
   `ring_isomorphism (fraction_ring r,k:A ring) ph /\
    (!a. a IN ring_carrier r
         ==> ph(ring_fractionate r {a | ring_regular r a} a) = a)`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[FRACTION_FIELD_MAP_ISOMORPHISM; FRACTION_FIELD_MAP; I_THM;
     FIELD_OF_FRACTIONS_IMP_MONOMORPHISM; FIELD_OF_FRACTIONS_FRACTION_RING;
       FIELD_OF_FRACTIONS_LOCAL_INTEGERS];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `l:B ring`; `(h:A->B) o (ph:(A#A->bool)->A)`;
                 `local_maximal_ideal (k:A ring)`]
        COMPLETE_DVR_FINITE_EXTENSION_INTEGERS) THEN
  ANTS_TAC THENL
   [ASM_SMT_TAC[LOCAL_FIELD_COMPLETE_DVR; local_integers;
      RING_CHAR_SUBRING_GENERATED; FINITE_EXTENSION_TRANS;
      FINITE_EXTENSION_ISOMORPHISM; LOCAL_FIELD_IMP_FIELD];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_homomorphism (r:A ring,l:B ring) h` ASSUME_TAC THENL
   [ASM_SMT_TAC[local_integers; RING_HOMOMORPHISM_FROM_SUBRING_GENERATED;
     finite_extension; field_extension; ring_monomorphism];
    ALL_TAC] THEN
  ASM_SMT_TAC[INTEGRAL_ELEMENT_EQ; o_THM; RING_HOMOMORPHISM_EQ;
    LOCAL_FIELD_FIELD_OF_FRACTIONS; IMAGE_I; RING_CHAR_SUBRING_GENERATED;
    CARRIER_SUBRING_GENERATED_SUBRING; INTEGRAL_CLOSURE_SUBRING]);;

(* ------------------------------------------------------------------------- *)
(* A subfield of an algebraic closure c of k that is finite over k is a      *)
(* local field of characteristic zero with algebraic closure c.              *)
(* ------------------------------------------------------------------------- *)

let LOCAL_FIELD_INTERMEDIATE_CLOSURE = prove
 (`!(k:A ring) (c:B ring) j e'.
        local_field k /\ ring_char k = 0 /\ algebraic_closure (k,c) j /\
        e' subfield_of c /\ IMAGE j (ring_carrier k) SUBSET e' /\
        finite_extension(k,subfield_generated c e') j
        ==> local_field(subfield_generated c e') /\
            ring_char(subfield_generated c e') = 0 /\
            algebraic_closure(subfield_generated c e',c) I`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `subfield_generated (c:B ring) e'`; `j:A->B`]
    LOCAL_FIELD_FINITE_EXTENSION) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [algebraic_closure] o
    check (fun th -> try fst(dest_const(rator(rator(concl th)))) =
                         "algebraic_closure" with Failure _ -> false)) THEN
  ASM_REWRITE_TAC[algebraic_closure] THEN
  MP_TAC(ISPECL [`j:A->B`; `I:B->B`; `k:A ring`;
                 `subfield_generated (c:B ring) e'`; `c:B ring`]
    ALGEBRAIC_EXTENSION_TRANS_EQ) THEN
  ASM_REWRITE_TAC[I_O_ID; FIELD_EXTENSION_SUBFIELD_GENERATED] THEN
  ANTS_TAC THENL
   [ASM_SMT_TAC[finite_extension; ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD];
    SIMP_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* The canonical isomorphism from the fraction ring of the integers of a     *)
(* local field k onto k. It transfers statements about extensions of         *)
(* fraction_ring(local_integers k) to statements about extensions of k.      *)
(* ------------------------------------------------------------------------- *)

let local_fraction_map = new_definition
 `local_fraction_map (k:A ring) =
        fraction_field_map
         (local_integers k,fraction_ring(local_integers k))
         (ring_fractionate (local_integers k)
                           {a | ring_regular (local_integers k) a})
         k I`;;

let LOCAL_FRACTION_MAP = prove
 (`!k:A ring.
        local_field k
        ==> ring_isomorphism (fraction_ring(local_integers k),k)
                             (local_fraction_map k) /\
            (!a. a IN ring_carrier(local_integers k)
                 ==> local_fraction_map k
                      (ring_fractionate (local_integers k)
                         {a | ring_regular (local_integers k) a} a) = a)`,
  ASM_SMT_TAC[local_fraction_map; FIELD_OF_FRACTIONS_LOCAL_INTEGERS;
    FIELD_OF_FRACTIONS_FRACTION_RING; FIELD_OF_FRACTIONS_IMP_MONOMORPHISM;
    FRACTION_FIELD_MAP_ISOMORPHISM; FRACTION_FIELD_MAP; I_THM]);;

let IMAGE_LOCAL_FRACTION_MAP = prove
 (`!(k:A ring) (h:A->B).
        local_field k
        ==> IMAGE (h o local_fraction_map k)
                  (ring_carrier(fraction_ring(local_integers k))) =
            IMAGE h (ring_carrier k)`,
  ASM_SMT_TAC[IMAGE_o; LOCAL_FRACTION_MAP; RING_ISOMORPHISM_IMP_EPIMORPHISM;
    ring_epimorphism]);;

let GALOIS_GROUP_LOCAL_FRACTION_MAP = prove
 (`!(k:A ring) (l:B ring) h.
        local_field k
        ==> galois_group (fraction_ring(local_integers k),l)
                         (h o local_fraction_map k) =
            galois_group (k,l) h`,
  ASM_SMT_TAC[GALOIS_GROUP_EQ_IMAGE; IMAGE_LOCAL_FRACTION_MAP]);;

let EXTENSION_DEGREE_LOCAL_FRACTION_MAP = prove
 (`!(k:A ring) (l:B ring) h.
        local_field k
        ==> extension_degree (fraction_ring(local_integers k),l)
                             (h o local_fraction_map k) =
            extension_degree (k,l) h`,
  ASM_SMT_TAC[EXTENSION_DEGREE_EQ_IMAGE; IMAGE_LOCAL_FRACTION_MAP]);;

let FINITE_EXTENSION_LOCAL_FRACTION_MAP = prove
 (`!(k:A ring) (l:B ring) h.
        local_field k /\ finite_extension (k,l) h
        ==> finite_extension (fraction_ring(local_integers k),l)
                             (h o local_fraction_map k)`,
  ASM_SMT_TAC[FINITE_EXTENSION_TRANS; FINITE_EXTENSION_ISOMORPHISM;
    LOCAL_FRACTION_MAP; LOCAL_FIELD_IMP_FIELD]);;

let GALOIS_EXTENSION_LOCAL_FRACTION_MAP = prove
 (`!(k:A ring) (l:B ring) h.
        local_field k /\ finite_extension (k,l) h /\ galois_extension (k,l) h
        ==> galois_extension (fraction_ring(local_integers k),l)
                             (h o local_fraction_map k)`,
  ASM_SMT_TAC[GALOIS_EXTENSION_EQ_CARD; FINITE_EXTENSION_LOCAL_FRACTION_MAP;
    GALOIS_GROUP_LOCAL_FRACTION_MAP; EXTENSION_DEGREE_LOCAL_FRACTION_MAP]);;

(* ------------------------------------------------------------------------- *)
(* Finite extensions of the p-adic numbers are local fields.                 *)
(* ------------------------------------------------------------------------- *)

let LOCAL_FIELD_PADIC_FINITE_EXTENSION = prove
 (`!p (k:A ring) h.
        prime p /\ finite_extension (padic_number_field p,k) h
        ==> local_field k /\ ring_char k = 0`,
  ASM_SMT_TAC[LOCAL_FIELD_FINITE_EXTENSION; LOCAL_FIELD_PADIC_NUMBER_FIELD;
    PADIC_NUMBER_FIELD_CHAR]);;

(* ------------------------------------------------------------------------- *)
(* Bridges to the p-adic setting of the local field files of FLT/, which     *)
(* speak of the integral closure of the p-adic integers in a finite          *)
(* extension of Q_p.                                                         *)
(* ------------------------------------------------------------------------- *)

let LOCAL_INTEGERS_PADIC_FINITE_EXTENSION = prove
 (`!p (k:A ring) h.
        prime p /\ finite_extension (padic_number_field p,k) h
        ==> local_integers k =
            subring_generated k
             {x | integral_element (padic_integer_ring p,k)
                    (h o padic_integer_inclusion p) x}`,
  ASM_SMT_TAC[PADIC_FINITE_EXTENSION_COMPLETE_DVR;
    LOCAL_INTEGER_SUBRING_FIELD_OF_FRACTIONS; IMAGE_I; LOCAL_INTEGERS_UNIQUE;
    SUBRING_GENERATED_BY_SUBRING_GENERATED]);;

let LOCAL_RESIDUE_FIELD_CARD = prove
 (`!k:A ring.
        local_field k
        ==> ?a. 0 < a /\
                CARD(ring_carrier(local_residue_field k)) =
                ring_char(local_residue_field k) EXP a`,
  ASM_SMT_TAC[FINITE_FIELD_CARD_CHAR_POWER; FIELD_LOCAL_RESIDUE_FIELD;
    FINITE_LOCAL_RESIDUE_FIELD]);;

let LOCAL_FIELD_PADIC_SETTING = prove
 (`!k:A ring.
        local_field k /\ ring_char k = 0
        ==> ?q h a.
              prime q /\
              finite_extension (padic_number_field q,k) h /\
              subring_generated k
               {x | integral_element (padic_integer_ring q,k)
                      (h o padic_integer_inclusion q) x} =
              local_integers k /\
              0 < a /\
              CARD(ring_carrier(local_residue_field k)) = q EXP a`,
  ASM_SMT_TAC[LOCAL_FIELD_FINITE_OVER_PADIC; LOCAL_RESIDUE_FIELD_CARD;
    PRIME_LOCAL_RESIDUE_CHAR; LOCAL_INTEGERS_PADIC_FINITE_EXTENSION]);;

(* ------------------------------------------------------------------------- *)
(* The same setting for a given embedding of the p-adic numbers.             *)
(* ------------------------------------------------------------------------- *)

let LOCAL_FIELD_PADIC_FINITE_EXTENSION_SETTING = prove
 (`!q (k:A ring) h.
        prime q /\ finite_extension (padic_number_field q,k) h
        ==> local_field k /\ ring_char k = 0 /\
            subring_generated k
             {x | integral_element (padic_integer_ring q,k)
                    (h o padic_integer_inclusion q) x} =
            local_integers k /\
            ?a. 0 < a /\
                CARD(ring_carrier(local_residue_field k)) = q EXP a`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`q:num`; `k:A ring`; `h:padic_number->A`]
    LOCAL_FIELD_PADIC_FINITE_EXTENSION) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`q:num`; `k:A ring`; `h:padic_number->A`]
    LOCAL_INTEGERS_PADIC_FINITE_EXTENSION) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o SYM) THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`q:num`; `k:A ring`; `h:padic_number->A`;
                 `local_maximal_ideal (k:A ring)`]
    PADIC_FINITE_EXTENSION_RESIDUE_FIELD) THEN
  ASM_SIMP_TAC[local_residue_field; MAXIMAL_IDEAL_LOCAL_MAXIMAL_IDEAL]);;
