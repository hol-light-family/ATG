(* ========================================================================= *)
(* Local fields: fields that carry a complete discrete valuation with finite *)
(* residue field.                                                            *)
(*                                                                           *)
(* local_field k says that the field k has a valuation subring that is a     *)
(* complete discrete valuation ring with finite residue field. Such a        *)
(* subring is unique (LOCAL_INTEGER_SUBRING_UNIQUE), so local_integers k,    *)
(* local_maximal_ideal k, local_residue_field k and the normalized valuation *)
(* local_valuation k depend only on k. A field of fractions of a complete    *)
(* discrete valuation ring with finite residue field is a local field        *)
(* (LOCAL_FIELD_FIELD_OF_FRACTIONS), and so is padic_number_field p          *)
(* (LOCAL_FIELD_PADIC_NUMBER_FIELD). A local field of characteristic zero    *)
(* is a finite extension of the p-adic numbers, p the characteristic of its  *)
(* residue field (LOCAL_FIELD_FINITE_OVER_PADIC). Every nonzero element is   *)
(* a unit of local_integers k times an integer power of a uniformizer        *)
(* (LOCAL_UNIFORMIZER_FACTORIZATION).                                        *)
(* ========================================================================= *)
(* Pruned for this repository: 56 of the 61 theorems of this file are kept.  *)

needs "FLT/localfield_units.ml";;
needs "FLT/localfield.ml";;
needs "FLT/dvrextension.ml";;
needs "FLT/localfield_ext.ml";;

(* ------------------------------------------------------------------------- *)
(* The definitions.                                                          *)
(* ------------------------------------------------------------------------- *)

let local_integer_subring = new_definition
 `local_integer_subring (k:A ring) (b:A->bool) <=>
        valuation_subring k b /\
        DVR(subring_generated k b) /\
        (?m. maximal_ideal (subring_generated k b) m /\
             adically_complete (subring_generated k b) m /\
             FINITE(ring_carrier(quotient_ring (subring_generated k b) m)))`;;

let local_field = new_definition
 `local_field (k:A ring) <=> ?b. local_integer_subring k b`;;

let local_integers = new_definition
 `local_integers (k:A ring) =
        subring_generated k {x | !b. local_integer_subring k b ==> x IN b}`;;

let local_maximal_ideal = new_definition
 `local_maximal_ideal (k:A ring) =
        {x | x IN ring_carrier(local_integers k) /\
             ~ring_unit (local_integers k) x}`;;

let local_residue_field = new_definition
 `local_residue_field (k:A ring) =
        quotient_ring (local_integers k) (local_maximal_ideal k)`;;

(* ------------------------------------------------------------------------- *)
(* Roots of principal units, and elements with roots of arbitrarily large    *)
(* order in a field with a Noetherian valuation subring.                     *)
(* ------------------------------------------------------------------------- *)

let LOCAL_RING_UNIT_ONE_ADD_RESIDUE_CARD = prove
 (`!r (m:A->bool) c.
        local_ring r /\ maximal_ideal r m /\
        FINITE(ring_carrier(quotient_ring r m))
        ==> ring_unit r
             (ring_of_num r (1 + c * CARD(ring_carrier(quotient_ring r m))))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `ring_ideal r (m:A->bool)` ASSUME_TAC THENL
   [ASM_MESON_TAC[maximal_ideal; proper_ideal]; ALL_TAC] THEN
  MATCH_MP_TAC(TAUT `(~p ==> F) ==> p`) THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `ring_of_num r (1 + c * CARD(ring_carrier(quotient_ring r m))) IN
    (m:A->bool)`
  ASSUME_TAC THENL
   [MP_TAC(SPEC_ALL LOCAL_RING_MAXIMAL_IDEAL_NONUNITS) THEN
    ASM_REWRITE_TAC[] THEN GEN_REWRITE_TAC LAND_CONV [EXTENSION] THEN
    ASM_SMT_TAC[RING_OF_NUM];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `quotient_ring r (m:A->bool)`;
                 `ring_coset r (m:A->bool)`] RING_HOMOMORPHISM_RING_OF_NUM) THEN
  ASM_SIMP_TAC[RING_HOMOMORPHISM_RING_COSET] THEN
  DISCH_THEN(MP_TAC o SPEC
   `1 + c * CARD(ring_carrier(quotient_ring r (m:A->bool)))`) THEN
  MP_TAC(ISPECL [`r:A ring`; `m:A->bool`;
    `ring_of_num r (1 + c * CARD(ring_carrier(quotient_ring r (m:A->bool))))`]
    RING_COSET_EQ_IDEAL) THEN
  ASM_REWRITE_TAC[RING_OF_NUM] THEN DISCH_THEN SUBST1_TAC THEN
  MP_TAC(ISPECL [`quotient_ring r (m:A->bool)`;
                 `1 + c * CARD(ring_carrier(quotient_ring r (m:A->bool)))`]
        RING_OF_NUM_EQ_0) THEN
  ASM_SIMP_TAC[QUOTIENT_RING_0] THEN
  GEN_REWRITE_TAC (RAND_CONV o RAND_CONV) [EQ_SYM_EQ] THEN
  DISCH_THEN SUBST1_TAC THEN
  MP_TAC(ISPEC `quotient_ring r (m:A->bool)` RING_CHAR_DIVIDES_ORDER) THEN
  ASM_REWRITE_TAC[TAUT `p ==> ~q <=> ~(p /\ q)`] THEN
  DISCH_THEN(MP_TAC o MATCH_MP (NUMBER_RULE
   `(d:num) divides q /\ d divides 1 + c * q ==> d divides 1`)) THEN
  ASM_SMT_TAC[DIVIDES_ONE; RING_CHAR_EQ_1; TRIVIAL_RING_10; FIELD_QUOTIENT_RING;
    field]);;

let PRINCIPAL_UNITS_ROOT_ONE_ADD_RESIDUE_CARD = prove
 (`!r (m:A->bool) c w.
        DVR r /\ maximal_ideal r m /\ adically_complete r m /\
        FINITE(ring_carrier(quotient_ring r m)) /\
        w IN principal_units r m 1
        ==> ?u. u IN principal_units r m 1 /\
                ring_pow r u
                 (1 + c * CARD(ring_carrier(quotient_ring r m))) = w`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `m:A->bool`;
                 `1 + c * CARD(ring_carrier(quotient_ring r (m:A->bool)))`;
                 `0`; `1`; `w:A`] PRINCIPAL_UNITS_POW_SURJECTIVE) THEN
  ASM_SMT_TAC[IDEAL_POW_0; IDEAL_GENERATED_SING_EQ_CARRIER;
    RING_OF_NUM; LOCAL_RING_UNIT_ONE_ADD_RESIDUE_CARD; DVR]);;

let VALUATION_SUBRING_DIVISIBLE_ELEMENT = prove
 (`!(k:A ring) b w.
        valuation_subring k b /\ noetherian_ring(subring_generated k b) /\
        w IN ring_carrier k /\ ~(w = ring_0 k) /\
        (!N. ?n u. N <= n /\ u IN ring_carrier k /\ ring_pow k u n = w)
        ==> w IN b`,
  REPEAT STRIP_TAC THEN
  ABBREV_TAC
   `m = {x:A | x IN b /\ (x = ring_0 k \/ ~(ring_inv k x IN b))}` THEN
  SUBGOAL_THEN `maximal_ideal (subring_generated k b) (m:A->bool)`
  ASSUME_TAC THENL
   [ASM_MESON_TAC[VALUATION_SUBRING_MAXIMAL_IDEAL]; ALL_TAC] THEN
  MATCH_MP_TAC(TAUT `(~p ==> F) ==> p`) THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `!N. ring_inv k (w:A) IN ideal_pow (subring_generated k b) m N`
  ASSUME_TAC THENL
   [X_GEN_TAC `N:num` THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `N:num`) THEN
    DISCH_THEN(X_CHOOSE_THEN `n:num` (X_CHOOSE_THEN `u:A`
      STRIP_ASSUME_TAC)) THEN
    SUBGOAL_THEN `ring_inv k (u:A) IN m` ASSUME_TAC THENL
     [ASM_SMT_TAC[VALUATION_SUBRING_INV_MAXIMAL_IDEAL; valuation_subring;
        IN_SUBRING_POW];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `ring_inv k (w:A) =
      ring_pow (subring_generated k b) (ring_inv k u) n`
    SUBST1_TAC THENL
     [REWRITE_TAC[RING_POW_SUBRING_GENERATED] THEN
      ASM_MESON_TAC[RING_INV_POW];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`subring_generated k (b:A->bool)`; `m:A->bool`;
                   `N:num`; `n:num`] IDEAL_POW_ANTIMONO) THEN
    ASM_SMT_TAC[maximal_ideal; proper_ideal; ring_ideal; RING_POW_IN_IDEAL_POW];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`subring_generated k (b:A->bool)`; `m:A->bool`]
     KRULL_INTERSECTION_RING_LOCAL) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[VALUATION_SUBRING_IMP_LOCAL] THEN
    ASM_MESON_TAC[maximal_ideal];
    ALL_TAC] THEN
  REWRITE_TAC[EXTENSION; IN_INTERS; IN_SING; FORALL_IN_GSPEC; IN_UNIV] THEN
  ASM_SMT_TAC[SUBRING_GENERATED; FIELD_INV_EQ_0; valuation_subring]);;

let PRINCIPAL_UNITS_POW_RESIDUE_CARD = prove
 (`!r (m:A->bool) u.
        local_ring r /\ maximal_ideal r m /\
        FINITE(ring_carrier(quotient_ring r m)) /\ ring_unit r u
        ==> ring_pow r u (CARD(ring_carrier(quotient_ring r m)) - 1)
            IN principal_units r m 1`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `ring_ideal r (m:A->bool)` ASSUME_TAC THENL
   [ASM_MESON_TAC[maximal_ideal; proper_ideal]; ALL_TAC] THEN
  SUBGOAL_THEN `field(quotient_ring r (m:A->bool))` ASSUME_TAC THENL
   [ASM_MESON_TAC[FIELD_QUOTIENT_RING]; ALL_TAC] THEN
  ASM_SIMP_TAC[PRINCIPAL_UNITS_1; group_kernel; IN_ELIM_THM; UNIT_GROUP;
               RING_UNIT_POW] THEN
  MP_TAC(ISPECL [`r:A ring`; `quotient_ring r (m:A->bool)`;
                 `ring_coset r (m:A->bool)`] RING_HOMOMORPHISM_POW) THEN
  ASM_SIMP_TAC[RING_HOMOMORPHISM_RING_COSET; RING_UNIT_IN_CARRIER] THEN
  DISCH_THEN(K ALL_TAC) THEN
  MP_TAC(ISPECL [`unit_group(quotient_ring r (m:A->bool))`;
                 `ring_coset r (m:A->bool) u`] GROUP_POW_GROUP_ORDER) THEN
  ASM_SIMP_TAC[UNIT_GROUP_POW; UNIT_GROUP] THEN
  SUBGOAL_THEN
   `{x | ring_unit (quotient_ring r (m:A->bool)) x} =
    ring_carrier(quotient_ring r m) DELETE ring_0(quotient_ring r m)`
  SUBST1_TAC THENL
   [ASM_SIMP_TAC[EXTENSION; IN_ELIM_THM; IN_DELETE; FIELD_UNIT];
    ALL_TAC] THEN
  ASM_SMT_TAC[CARD_DELETE; FINITE_DELETE; RING_0; FIELD_UNIT;
    RING_UNIT_HOMOMORPHIC_IMAGE; RING_HOMOMORPHISM_RING_COSET]);;

(* ------------------------------------------------------------------------- *)
(* Uniqueness of the valuation subring of a local field.                     *)
(* ------------------------------------------------------------------------- *)

let LOCAL_INTEGER_SUBRING_SUBSET = prove
 (`!(k:A ring) b b'.
        local_integer_subring k b /\ local_integer_subring k b'
        ==> b SUBSET b'`,
  REWRITE_TAC[local_integer_subring] THEN REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `field (k:A ring) /\ (b:A->bool) subring_of k /\ (b':A->bool) subring_of k`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[valuation_subring]; ALL_TAC] THEN
  SUBGOAL_THEN `ring_carrier(subring_generated k (b:A->bool)) = b`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[CARRIER_SUBRING_GENERATED_SUBRING]; ALL_TAC] THEN
  SUBGOAL_THEN
   `local_ring(subring_generated k (b:A->bool)) /\
    noetherian_ring(subring_generated k (b':A->bool))`
  STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[DVR; PID_IMP_NOETHERIAN_RING]; ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_ideal (subring_generated k b) (m:A->bool) /\
    field(quotient_ring (subring_generated k b) m)`
  STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[maximal_ideal; proper_ideal; FIELD_QUOTIENT_RING];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!w:A. w IN principal_units (subring_generated k b) m 1 ==> w IN b'`
  ASSUME_TAC THENL
   [X_GEN_TAC `w:A` THEN DISCH_TAC THEN
    MATCH_MP_TAC VALUATION_SUBRING_DIVISIBLE_ELEMENT THEN
    EXISTS_TAC `k:A ring` THEN ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `ring_unit (subring_generated k b) (w:A)` MP_TAC THENL
     [UNDISCH_TAC `(w:A) IN principal_units (subring_generated k b) m 1` THEN
      SIMP_TAC[principal_units; IN_ELIM_THM];
      ALL_TAC] THEN
    ASM_SIMP_TAC[RING_UNIT_SUBRING_GENERATED; FIELD_UNIT] THEN STRIP_TAC THEN
    X_GEN_TAC `N:num` THEN
    MP_TAC(ISPECL [`subring_generated k (b:A->bool)`; `m:A->bool`;
                   `N:num`; `w:A`]
        PRINCIPAL_UNITS_ROOT_ONE_ADD_RESIDUE_CARD) THEN
    ASM_REWRITE_TAC[RING_POW_SUBRING_GENERATED] THEN
    DISCH_THEN(X_CHOOSE_THEN `u:A` STRIP_ASSUME_TAC) THEN
    MAP_EVERY EXISTS_TAC
     [`1 + N * CARD(ring_carrier(quotient_ring (subring_generated k b)
                                 (m:A->bool)))`; `u:A`] THEN
    ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [MP_TAC(ISPEC `quotient_ring (subring_generated k b) (m:A->bool)`
        FINITE_FIELD_CARD_GE_2) THEN
      ASM_REWRITE_TAC[] THEN
      SPEC_TAC(`CARD(ring_carrier(quotient_ring (subring_generated k b)
                                  (m:A->bool)))`,`q:num`) THEN
      GEN_TAC THEN DISCH_TAC THEN
      MATCH_MP_TAC(ARITH_RULE `N * 1 <= N * q ==> N <= 1 + N * q`) THEN
      REWRITE_TAC[LE_MULT_LCANCEL] THEN ASM_ARITH_TAC;
      UNDISCH_TAC `(u:A) IN principal_units (subring_generated k b) m 1` THEN
      REWRITE_TAC[principal_units; IN_ELIM_THM] THEN
      ASM_SMT_TAC[RING_UNIT_IN_CARRIER; SUBRING_OF_IMP_SUBSET]];
    ALL_TAC] THEN
  REWRITE_TAC[SUBSET] THEN X_GEN_TAC `x:A` THEN DISCH_TAC THEN
  SUBGOAL_THEN `(x:A) IN ring_carrier k` ASSUME_TAC THENL
   [ASM_MESON_TAC[SUBRING_OF_IMP_SUBSET; SUBSET]; ALL_TAC] THEN
  ASM_CASES_TAC `ring_unit (subring_generated k b) (x:A)` THENL
   [ALL_TAC;
    SUBGOAL_THEN `(x:A) IN m` ASSUME_TAC THENL
     [MP_TAC(ISPECL [`subring_generated k (b:A->bool)`; `m:A->bool`]
        LOCAL_RING_MAXIMAL_IDEAL_NONUNITS) THEN
      ASM_REWRITE_TAC[] THEN GEN_REWRITE_TAC LAND_CONV [EXTENSION] THEN
      ASM_SMT_TAC[];
      ALL_TAC] THEN
    FIRST_X_ASSUM(MP_TAC o SPEC
     `ring_add (subring_generated k b) (ring_1 (subring_generated k b))
               (x:A)`) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[PRINCIPAL_UNITS_ONE_ADD; IDEAL_POW_1; LE_REFL];
      ALL_TAC] THEN
    REWRITE_TAC[SUBRING_GENERATED] THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `x:A = ring_sub k (ring_add k (ring_1 k) x) (ring_1 k)`
    SUBST1_TAC THENL
     [UNDISCH_TAC `(x:A) IN ring_carrier k` THEN CONV_TAC RING_RULE;
      ASM_MESON_TAC[IN_SUBRING_SUB; IN_SUBRING_1]]] THEN
  FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [MATCH_MP RING_UNIT_SUBRING_GENERATED
    (ASSUME `(b:A->bool) subring_of k`)]) THEN
  STRIP_TAC THEN
  SUBGOAL_THEN `(x:A) IN b' \/ ring_inv k x IN b'` MP_TAC THENL
   [ASM_MESON_TAC[valuation_subring; FIELD_UNIT]; ALL_TAC] THEN
  STRIP_TAC THEN
  MP_TAC(ISPECL [`subring_generated k (b:A->bool)`; `m:A->bool`; `x:A`]
    PRINCIPAL_UNITS_POW_RESIDUE_CARD) THEN
  ASM_SIMP_TAC[RING_POW_SUBRING_GENERATED] THEN DISCH_TAC THEN
  MP_TAC(ISPEC `quotient_ring (subring_generated k b) (m:A->bool)`
    FINITE_FIELD_CARD_GE_2) THEN
  ASM_SIMP_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `?d. CARD(ring_carrier(quotient_ring (subring_generated k b)
                          (m:A->bool))) - 1 = SUC d`
  STRIP_ASSUME_TAC THENL
   [EXISTS_TAC `CARD(ring_carrier(quotient_ring (subring_generated k b)
                                  (m:A->bool))) - 2` THEN
    ASM_ARITH_TAC;
    ALL_TAC] THEN
  UNDISCH_TAC
   `ring_pow k (x:A)
     (CARD (ring_carrier (quotient_ring (subring_generated k b) m)) - 1) IN
    principal_units (subring_generated k b) m 1` THEN
  ASM_SIMP_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `x:A = ring_mul k (ring_pow k x (SUC d)) (ring_pow k (ring_inv k x) d)`
  SUBST1_TAC THENL
   [REWRITE_TAC[ring_pow] THEN
    ASM_SMT_TAC[RING_MUL_RINV; RING_POW_ONE; RING_MUL_RID;
      RING_MUL_POW; RING_INV; RING_MUL_ASSOC; RING_POW];
    ASM_MESON_TAC[IN_SUBRING_MUL; IN_SUBRING_POW]]);;

let LOCAL_INTEGER_SUBRING_UNIQUE = prove
 (`!(k:A ring) b b'.
        local_integer_subring k b /\ local_integer_subring k b' ==> b = b'`,
  ASM_SMT_TAC[LOCAL_INTEGER_SUBRING_SUBSET]);;

(* ------------------------------------------------------------------------- *)
(* The integers, maximal ideal and residue field of a local field.           *)
(* ------------------------------------------------------------------------- *)

let LOCAL_FIELD_IMP_FIELD = prove
 (`!k:A ring. local_field k ==> field k`,
  REWRITE_TAC[local_field; local_integer_subring; valuation_subring] THEN
  MESON_TAC[]);;

let LOCAL_INTEGERS_UNIQUE = prove
 (`!(k:A ring) b.
        local_integer_subring k b
        ==> local_integers k = subring_generated k b`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[local_integers] THEN
  ASM_SMT_TAC[LOCAL_INTEGER_SUBRING_UNIQUE]);;

let CARRIER_LOCAL_INTEGERS = prove
 (`!(k:A ring) b.
        local_integer_subring k b ==> ring_carrier(local_integers k) = b`,
  ASM_SMT_TAC[LOCAL_INTEGERS_UNIQUE; CARRIER_SUBRING_GENERATED_SUBRING;
    local_integer_subring; valuation_subring]);;

let LOCAL_INTEGERS = prove
 (`!k:A ring.
        local_field k
        ==> local_integer_subring k (ring_carrier(local_integers k))`,
  ASM_SMT_TAC[local_field; CARRIER_LOCAL_INTEGERS]);;

let LOCAL_INTEGERS_SUBRING_GENERATED = prove
 (`!k:A ring.
        subring_generated k (ring_carrier(local_integers k)) =
        local_integers k`,
  REWRITE_TAC[local_integers; SUBRING_GENERATED_BY_SUBRING_GENERATED]);;

let VALUATION_SUBRING_LOCAL_INTEGERS = prove
 (`!k:A ring.
        local_field k ==> valuation_subring k (ring_carrier(local_integers k))`,
  ASM_SMT_TAC[LOCAL_INTEGERS; local_integer_subring]);;

let LOCAL_INTEGERS_SUBRING_OF = prove
 (`!k:A ring. local_field k ==> ring_carrier(local_integers k) subring_of k`,
  MESON_TAC[VALUATION_SUBRING_LOCAL_INTEGERS; valuation_subring]);;

let DVR_LOCAL_INTEGERS = prove
 (`!k:A ring. local_field k ==> DVR(local_integers k)`,
  GEN_TAC THEN DISCH_THEN(MP_TAC o MATCH_MP LOCAL_INTEGERS) THEN
  SIMP_TAC[local_integer_subring; LOCAL_INTEGERS_SUBRING_GENERATED]);;

let LOCAL_RING_LOCAL_INTEGERS = prove
 (`!k:A ring. local_field k ==> local_ring(local_integers k)`,
  MESON_TAC[DVR_LOCAL_INTEGERS; DVR]);;

let MAXIMAL_IDEAL_LOCAL_INTEGERS = prove
 (`!(k:A ring) m.
        local_field k
        ==> (maximal_ideal (local_integers k) m <=>
             m = local_maximal_ideal k)`,
  ASM_SMT_TAC[local_maximal_ideal; LOCAL_RING_MAXIMAL_IDEAL_NONUNITS;
    LOCAL_RING_LOCAL_INTEGERS]);;

let MAXIMAL_IDEAL_LOCAL_MAXIMAL_IDEAL = prove
 (`!k:A ring.
        local_field k
        ==> maximal_ideal (local_integers k) (local_maximal_ideal k)`,
  SIMP_TAC[MAXIMAL_IDEAL_LOCAL_INTEGERS]);;

let ADICALLY_COMPLETE_LOCAL_INTEGERS = prove
 (`!k:A ring.
        local_field k
        ==> adically_complete (local_integers k) (local_maximal_ideal k)`,
  ASM_SMT_TAC[LOCAL_INTEGERS; local_integer_subring;
    LOCAL_INTEGERS_SUBRING_GENERATED; MAXIMAL_IDEAL_LOCAL_INTEGERS]);;

let FINITE_LOCAL_RESIDUE_FIELD = prove
 (`!k:A ring.
        local_field k ==> FINITE(ring_carrier(local_residue_field k))`,
  ASM_SMT_TAC[local_residue_field; LOCAL_INTEGERS; local_integer_subring;
    LOCAL_INTEGERS_SUBRING_GENERATED; MAXIMAL_IDEAL_LOCAL_INTEGERS]);;

let FIELD_LOCAL_RESIDUE_FIELD = prove
 (`!k:A ring. local_field k ==> field(local_residue_field k)`,
  ASM_SMT_TAC[local_residue_field; FIELD_QUOTIENT_RING;
    MAXIMAL_IDEAL_LOCAL_MAXIMAL_IDEAL; maximal_ideal; proper_ideal]);;

(* ------------------------------------------------------------------------- *)
(* A field of fractions of a complete discrete valuation ring with finite    *)
(* residue field is a local field, and its integers are the image.           *)
(* ------------------------------------------------------------------------- *)

let LOCAL_INTEGER_SUBRING_FIELD_OF_FRACTIONS = prove
 (`!(r:A ring) (k:B ring) h m.
     DVR r /\ maximal_ideal r m /\ adically_complete r m /\
     FINITE(ring_carrier(quotient_ring r m)) /\ field_of_fractions (r,k) h
     ==> local_integer_subring k (IMAGE h (ring_carrier r))`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP
    FIELD_OF_FRACTIONS_IMP_MONOMORPHISM) THEN
  SUBGOAL_THEN `ring_ideal r (m:A->bool)` ASSUME_TAC THENL
   [ASM_MESON_TAC[maximal_ideal; proper_ideal]; ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_isomorphism
     (r,subring_generated k (IMAGE (h:A->B) (ring_carrier r))) h`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[RING_ISOMORPHISM_ONTO_IMAGE; ring_image];
    ALL_TAC] THEN
  SUBGOAL_THEN `IMAGE (h:A->B) (ring_carrier r) subring_of k` ASSUME_TAC THENL
   [ASM_SIMP_TAC[SUBRING_OF_HOMOMORPHIC_IMAGE; CARRIER_SUBRING_OF];
    ALL_TAC] THEN
  REWRITE_TAC[local_integer_subring] THEN REPEAT CONJ_TAC THENL
   [ASM_REWRITE_TAC[valuation_subring] THEN X_GEN_TAC `x:B` THEN STRIP_TAC THEN
    UNDISCH_TAC `field_of_fractions (r,k) (h:A->B)` THEN
    REWRITE_TAC[field_of_fractions] THEN
    DISCH_THEN(MP_TAC o SPEC `x:B` o last o CONJUNCTS) THEN
    ASM_REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
    MAP_EVERY X_GEN_TAC [`a:A`; `c:A`] THEN STRIP_TAC THEN
    SUBGOAL_THEN `integral_domain (k:B ring)` ASSUME_TAC THENL
     [ASM_SIMP_TAC[FIELD_IMP_INTEGRAL_DOMAIN]; ALL_TAC] THEN
    SUBGOAL_THEN
     `(h:A->B) a IN ring_carrier k /\ h c IN ring_carrier k /\
      ~(h c = ring_0 k)`
    STRIP_ASSUME_TAC THENL
     [ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER; RING_MONOMORPHISM_EQ_0];
      ALL_TAC] THEN
    MP_TAC(SPEC_ALL DVR_IMP_VALUATION_RING) THEN
    ASM_REWRITE_TAC[valuation_ring] THEN
    DISCH_THEN(MP_TAC o SPECL [`a:A`; `c:A`]) THEN
    ASM_REWRITE_TAC[ring_divides] THEN
    DISCH_THEN(DISJ_CASES_THEN (X_CHOOSE_THEN `d:A` STRIP_ASSUME_TAC)) THEN
    SUBGOAL_THEN `(h:A->B) d IN ring_carrier k` ASSUME_TAC THENL
     [ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER]; ALL_TAC;
      ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER]; ALL_TAC] THENL
     [DISJ2_TAC THEN REWRITE_TAC[IN_IMAGE] THEN EXISTS_TAC `d:A` THEN
      ASM_REWRITE_TAC[] THEN MATCH_MP_TAC RING_LINV_UNIQUE THEN
      ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC(INTEGRAL_DOMAIN_RULE
       `!r (a:B) c d x.
          integral_domain r /\ a IN ring_carrier r /\ c IN ring_carrier r /\
          d IN ring_carrier r /\ x IN ring_carrier r /\
          ~(c = ring_0 r) /\ ~(x = ring_0 r) /\
          c = ring_mul r a d /\ ring_mul r c x = a
          ==> ring_mul r d x = ring_1 r`) THEN
      MAP_EVERY EXISTS_TAC [`(h:A->B) a`; `(h:A->B) c`] THEN
      ASM_SMT_TAC[RING_HOMOMORPHISM_MUL];
      DISJ1_TAC THEN REWRITE_TAC[IN_IMAGE] THEN EXISTS_TAC `d:A` THEN
      ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC(INTEGRAL_DOMAIN_RULE
       `!r (a:B) c d x.
          integral_domain r /\ a IN ring_carrier r /\ c IN ring_carrier r /\
          d IN ring_carrier r /\ x IN ring_carrier r /\
          ~(c = ring_0 r) /\
          a = ring_mul r c d /\ ring_mul r c x = a
          ==> x = d`) THEN
      MAP_EVERY EXISTS_TAC [`k:B ring`; `(h:A->B) a`; `(h:A->B) c`] THEN
      ASM_SMT_TAC[RING_HOMOMORPHISM_MUL]];
    ASM_MESON_TAC[ISOMORPHIC_RING_DVR; isomorphic_ring];
    ALL_TAC] THEN
  EXISTS_TAC `IMAGE (h:A->B) m` THEN
  ASM_SMT_TAC[MAXIMAL_IDEAL_ISOMORPHIC_IMAGE_EQ; RING_IDEAL_IMP_SUBSET;
    ADICALLY_COMPLETE_ISOMORPHIC_IMAGE; RING_ISOMORPHISM_QUOTIENT_RING_IMAGE;
    ISOMORPHIC_RING_FINITENESS; isomorphic_ring]);;

let LOCAL_FIELD_FIELD_OF_FRACTIONS = prove
 (`!(r:A ring) (k:B ring) h m.
     DVR r /\ maximal_ideal r m /\ adically_complete r m /\
     FINITE(ring_carrier(quotient_ring r m)) /\ field_of_fractions (r,k) h
     ==> local_field k /\
         ring_carrier(local_integers k) = IMAGE h (ring_carrier r)`,
  ASM_SMT_TAC[LOCAL_INTEGER_SUBRING_FIELD_OF_FRACTIONS; local_field;
    CARRIER_LOCAL_INTEGERS]);;

let LOCAL_FIELD_FRACTION_RING = prove
 (`!(r:A ring) m.
     DVR r /\ maximal_ideal r m /\ adically_complete r m /\
     FINITE(ring_carrier(quotient_ring r m))
     ==> local_field(fraction_ring r) /\
         ring_carrier(local_integers(fraction_ring r)) =
         IMAGE (ring_fractionate r {a | ring_regular r a}) (ring_carrier r)`,
  ASM_SMT_TAC[LOCAL_FIELD_FIELD_OF_FRACTIONS; FIELD_OF_FRACTIONS_FRACTION_RING;
    DVR_IMP_VALUATION_RING; valuation_ring]);;

let LOCAL_FIELD_PADIC_NUMBER_FIELD = prove
 (`!p. prime p
       ==> local_field(padic_number_field p) /\
           ring_carrier(local_integers(padic_number_field p)) =
           IMAGE (padic_integer_inclusion p)
                 (ring_carrier(padic_integer_ring p))`,
  ASM_SMT_TAC[LOCAL_FIELD_FIELD_OF_FRACTIONS; PADIC_NUMBER_FIELD;
    INTEGER_ADIC_COMPLETION; ISOMORPHIC_RING_FINITENESS;
    FINITE_INTEGER_MOD_RING; PRIME_0]);;

(* ------------------------------------------------------------------------- *)
(* A local field is the field of fractions of its integers; the hypotheses   *)
(* of the theorems about complete discrete valuation rings in one package.   *)
(* ------------------------------------------------------------------------- *)

let LOCAL_INTEGERS_OPERATIONS = prove
 (`(!k:A ring. ring_0(local_integers k) = ring_0 k) /\
   (!k:A ring. ring_1(local_integers k) = ring_1 k) /\
   (!k:A ring. ring_neg(local_integers k) = ring_neg k) /\
   (!k:A ring. ring_add(local_integers k) = ring_add k) /\
   (!k:A ring. ring_mul(local_integers k) = ring_mul k)`,
  REWRITE_TAC[local_integers; SUBRING_GENERATED]);;

let FIELD_OF_FRACTIONS_LOCAL_INTEGERS = prove
 (`!k:A ring. local_field k ==> field_of_fractions (local_integers k,k) I`,
  GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP VALUATION_SUBRING_LOCAL_INTEGERS) THEN
  REWRITE_TAC[valuation_subring; field_of_fractions] THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[I_DEF] THEN ASM_SMT_TAC[LOCAL_INTEGERS_SUBRING_GENERATED;
    RING_MONOMORPHISM_INCLUSION; LOCAL_INTEGERS_OPERATIONS; IN_SUBRING_0;
      IN_SUBRING_1; field; RING_MUL_LID; FIELD_MUL_LINV;
    FIELD_INV_EQ_0]);;

let LOCAL_FIELD_COMPLETE_DVR = prove
 (`!k:A ring.
        local_field k
        ==> DVR(local_integers k) /\
            maximal_ideal (local_integers k) (local_maximal_ideal k) /\
            adically_complete (local_integers k) (local_maximal_ideal k) /\
            FINITE(ring_carrier
                    (quotient_ring (local_integers k)
                                   (local_maximal_ideal k)))`,
  SIMP_TAC[DVR_LOCAL_INTEGERS; MAXIMAL_IDEAL_LOCAL_MAXIMAL_IDEAL;
           ADICALLY_COMPLETE_LOCAL_INTEGERS;
           REWRITE_RULE[local_residue_field] FINITE_LOCAL_RESIDUE_FIELD]);;

(* ------------------------------------------------------------------------- *)
(* Local fields are preserved by isomorphisms.                               *)
(* ------------------------------------------------------------------------- *)

let LOCAL_FIELD_ISOMORPHIC_IMAGE = prove
 (`!(k:A ring) (k':B ring) f.
        ring_isomorphism (k,k') f /\ local_field k
        ==> local_field k' /\
            ring_carrier(local_integers k') =
            IMAGE f (ring_carrier(local_integers k))`,
  ASM_SMT_TAC[LOCAL_FIELD_FIELD_OF_FRACTIONS; I_O_ID; LOCAL_FIELD_COMPLETE_DVR;
    FIELD_OF_FRACTIONS_ISOMORPHISM_RIGHT; FIELD_OF_FRACTIONS_LOCAL_INTEGERS]);;

(* ------------------------------------------------------------------------- *)
(* The normalized valuation of a local field, and uniformizers.              *)
(* ------------------------------------------------------------------------- *)

let local_valuation = new_definition
 `local_valuation (k:A ring) =
        dedekind_valuation (local_integers k,k) I (local_maximal_ideal k)`;;

let local_uniformizer = new_definition
 `local_uniformizer (k:A ring) t <=>
        t IN ring_carrier(local_integers k) /\
        ideal_generated (local_integers k) {t} = local_maximal_ideal k`;;

let LOCAL_FIELD_DEDEKIND = prove
 (`!k:A ring.
        local_field k
        ==> dedekind_domain(local_integers k) /\
            field_of_fractions (local_integers k,k) I /\
            prime_ideal (local_integers k) (local_maximal_ideal k) /\
            ~(local_maximal_ideal k = {ring_0 (local_integers k)})`,
  ASM_SMT_TAC[FIELD_OF_FRACTIONS_LOCAL_INTEGERS; DVR_IMP_DEDEKIND;
    DVR_LOCAL_INTEGERS; MAXIMAL_IMP_PRIME_IDEAL;
    MAXIMAL_IDEAL_LOCAL_MAXIMAL_IDEAL; DVR_MAXIMAL_IDEAL_NONZERO]);;

let LOCAL_VALUATION_MUL = prove
 (`!(k:A ring) x y.
        local_field k /\
        x IN ring_carrier k /\ ~(x = ring_0 k) /\
        y IN ring_carrier k /\ ~(y = ring_0 k)
        ==> local_valuation k (ring_mul k x y) =
            local_valuation k x + local_valuation k y`,
  ASM_SMT_TAC[local_valuation; DEDEKIND_VALUATION_MUL; LOCAL_FIELD_DEDEKIND]);;

let LOCAL_VALUATION_POW = prove
 (`!(k:A ring) x n.
        local_field k /\ x IN ring_carrier k /\ ~(x = ring_0 k)
        ==> local_valuation k (ring_pow k x n) = &n * local_valuation k x`,
  ASM_SMT_TAC[local_valuation; DEDEKIND_VALUATION_POW; LOCAL_FIELD_DEDEKIND]);;

let LOCAL_VALUATION_INV = prove
 (`!(k:A ring) x.
        local_field k /\ x IN ring_carrier k /\ ~(x = ring_0 k)
        ==> local_valuation k (ring_inv k x) = --(local_valuation k x)`,
  ASM_SMT_TAC[local_valuation; DEDEKIND_VALUATION_INV; LOCAL_FIELD_DEDEKIND]);;

let LOCAL_INTEGERS_VALUATION = prove
 (`!k:A ring.
        local_field k
        ==> ring_carrier(local_integers k) =
            {x | x IN ring_carrier k /\
                 (x = ring_0 k \/ &0 <= local_valuation k x)} /\
            {u | ring_unit (local_integers k) u} =
            {x | x IN ring_carrier k /\ ~(x = ring_0 k) /\
                 local_valuation k x = &0}`,
  GEN_TAC THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`local_integers (k:A ring)`; `k:A ring`; `I:A->A`;
                 `local_maximal_ideal (k:A ring)`] DVR_DEDEKIND_VALUATION) THEN
  ASM_SIMP_TAC[DVR_LOCAL_INTEGERS; MAXIMAL_IDEAL_LOCAL_MAXIMAL_IDEAL;
    FIELD_OF_FRACTIONS_LOCAL_INTEGERS; IMAGE_I; local_valuation]);;

let LOCAL_MAXIMAL_IDEAL_VALUATION = prove
 (`!k:A ring.
        local_field k
        ==> local_maximal_ideal k =
            {x | x IN ring_carrier k /\
                 (x = ring_0 k \/ &0 < local_valuation k x)}`,
  GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP LOCAL_INTEGERS_VALUATION) THEN
  REWRITE_TAC[local_maximal_ideal; EXTENSION; IN_ELIM_THM] THEN
  ASM_SMT_TAC[]);;

let LOCAL_UNIFORMIZER_EXISTS = prove
 (`!k:A ring. local_field k ==> ?t. local_uniformizer k t`,
  ASM_SMT_TAC[local_uniformizer; DVR; DVR_LOCAL_INTEGERS; PID; principal_ideal;
    MAXIMAL_IDEAL_LOCAL_MAXIMAL_IDEAL; maximal_ideal; proper_ideal]);;

let LOCAL_UNIFORMIZER_NONZERO = prove
 (`!(k:A ring) t.
        local_field k /\ local_uniformizer k t ==> ~(t = ring_0 k)`,
  ASM_SMT_TAC[local_uniformizer; LOCAL_FIELD_DEDEKIND;
    LOCAL_INTEGERS_OPERATIONS; IDEAL_GENERATED_0]);;

(* ------------------------------------------------------------------------- *)
(* A uniformizer is a unit of the field.                                     *)
(* ------------------------------------------------------------------------- *)

let LOCAL_UNIFORMIZER_UNIT = prove
 (`!(k:A ring) t. local_field k /\ local_uniformizer k t ==> ring_unit k t`,
  ASM_SMT_TAC[LOCAL_FIELD_IMP_FIELD; FIELD_UNIT; LOCAL_UNIFORMIZER_NONZERO;
    local_uniformizer; local_integers; RING_CARRIER_SUBRING_GENERATED_SUBSET]);;

(* ------------------------------------------------------------------------- *)
(* The residue characteristic, and local fields of characteristic zero as    *)
(* finite extensions of the p-adic numbers.                                  *)
(* ------------------------------------------------------------------------- *)

let PRIME_LOCAL_RESIDUE_CHAR = prove
 (`!k:A ring. local_field k ==> prime(ring_char(local_residue_field k))`,
  ASM_SMT_TAC[FINITE_INTEGRAL_DOMAIN_CHAR; FINITE_LOCAL_RESIDUE_FIELD;
    FIELD_IMP_INTEGRAL_DOMAIN; FIELD_LOCAL_RESIDUE_FIELD]);;

let LOCAL_MAXIMAL_IDEAL_RING_OF_INT = prove
 (`!(k:A ring) x.
        local_field k
        ==> (ring_of_int (local_integers k) x IN local_maximal_ideal k <=>
             &(ring_char(local_residue_field k)) divides x)`,
  ASM_SMT_TAC[MAXIMAL_IDEAL_LOCAL_MAXIMAL_IDEAL; maximal_ideal; proper_ideal;
    RING_OF_INT_EQ_0; local_residue_field; RING_HOMOMORPHISM_RING_OF_INT;
    RING_HOMOMORPHISM_RING_COSET; QUOTIENT_RING_0; RING_COSET_EQ_IDEAL;
    RING_OF_INT]);;

let RING_CHAR_LOCAL_INTEGERS = prove
 (`!k:A ring. ring_char(local_integers k) = ring_char k`,
  REWRITE_TAC[local_integers; RING_CHAR_SUBRING_GENERATED]);;

let LOCAL_FIELD_FINITE_OVER_PADIC = prove
 (`!k:A ring.
        local_field k /\ ring_char k = 0
        ==> ?h. finite_extension
                 (padic_number_field (ring_char(local_residue_field k)),k) h`,
  GEN_TAC THEN STRIP_TAC THEN
  ABBREV_TAC `p = ring_char(local_residue_field (k:A ring))` THEN
  SUBGOAL_THEN `prime p` ASSUME_TAC THENL
   [ASM_MESON_TAC[PRIME_LOCAL_RESIDUE_CHAR]; ALL_TAC] THEN
  ABBREV_TAC `r = local_integers (k:A ring)` THEN
  ABBREV_TAC `m = local_maximal_ideal (k:A ring)` THEN
  MP_TAC(SPEC `k:A ring` LOCAL_FIELD_DEDEKIND) THEN
  MP_TAC(SPEC `k:A ring` LOCAL_FIELD_COMPLETE_DVR) THEN
  ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `{x | x IN ring_carrier integer_ring /\ ring_of_int (r:A ring) x IN m} =
    ideal_generated integer_ring {&p}`
  ASSUME_TAC THENL
   [REWRITE_TAC[INTEGER_RING_IDEAL_GENERATED_SING; INTEGER_RING; IN_UNIV] THEN
    MAP_EVERY EXPAND_TAC ["r"; "m"; "p"] THEN
    ASM_SIMP_TAC[LOCAL_MAXIMAL_IDEAL_RING_OF_INT];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_monomorphism (integer_ring,r:A ring) (ring_of_int r)`
  ASSUME_TAC THENL
   [REWRITE_TAC[RING_MONOMORPHISM_INTEGER_RING_OF_INT] THEN
    EXPAND_TAC "r" THEN ASM_REWRITE_TAC[RING_CHAR_LOCAL_INTEGERS];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `~(residue_degree (integer_ring,r:A ring) (ring_of_int r) m = 0)`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[local_residue_field; FIELD_LOCAL_RESIDUE_FIELD;
      RESIDUE_DEGREE_INTEGER_RING; PRIME_0; EXTENSION_DEGREE_EQ_0;
      FIELD_EXTENSION_SUBFIELD_GENERATED; FINITE_FINITE_FIELD_EXTENSION;
      FINITE_SUBSET; RING_CARRIER_SUBFIELD_GENERATED_SUBSET];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`integer_ring`; `r:A ring`; `ring_of_int (r:A ring)`; `m:A->bool`;
    `ideal_generated integer_ring {&p}`;
    `ramification_index (integer_ring,r:A ring) (ring_of_int r) m`;
    `residue_degree (integer_ring,r:A ring) (ring_of_int r) m`;
    `padic_number_field p`;
    `fraction_ring(adic_completion_ring (r:A ring) m)`;
    `fraction_field_map (padic_integer_ring p,padic_number_field p)
       (padic_integer_inclusion p)
       (fraction_ring(adic_completion_ring (r:A ring) m))
       (ring_fractionate (adic_completion_ring r m)
          {a | ring_regular (adic_completion_ring r m) a} o
        adic_completion_ring_hom r m (ring_of_int r))`]
   DEDEKIND_ADIC_COMPLETION_EXTENSION_DEGREE) THEN
  ASM_SIMP_TAC[DEDEKIND_INTEGER_RING; INTEGER_RING_PRIME_IDEAL_GENERATED] THEN
  REWRITE_TAC[padic_number_field; padic_integer_ring;
              padic_integer_inclusion] THEN
  ABBREV_TAC `c = adic_completion_ring (r:A ring) m` THEN
  ABBREV_TAC
   `kq = fraction_ring
          (adic_completion_ring integer_ring
            (ideal_generated integer_ring {&p}))` THEN
  ABBREV_TAC
   `h0 = fraction_field_map
          (adic_completion_ring integer_ring
            (ideal_generated integer_ring {&p}),kq)
          (ring_fractionate
            (adic_completion_ring integer_ring
              (ideal_generated integer_ring {&p}))
            {a | ring_regular
                  (adic_completion_ring integer_ring
                    (ideal_generated integer_ring {&p})) a})
          (fraction_ring c)
          (ring_fractionate c {a | ring_regular c a} o
           adic_completion_ring_hom (r:A ring) m (ring_of_int r))` THEN
  DISCH_THEN(CONJUNCTS_THEN2 (K ALL_TAC) (CONJUNCTS_THEN2 ASSUME_TAC
    (ASSUME_TAC o CONJUNCT2))) THEN
  SUBGOAL_THEN `?ginv. ring_isomorphism (c:(num->A->bool)ring,r:A ring) ginv`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[adically_complete; ring_isomorphism;
     RING_ISOMORPHISMS_ISOMORPHISM];
    ALL_TAC] THEN
  EXISTS_TAC
   `fraction_field_map (c:(num->A->bool)ring,fraction_ring c)
     (ring_fractionate c {a | ring_regular c a}) (k:A ring) (I o ginv) o
    (h0:padic_number->
        adic_number)` THEN
  MATCH_MP_TAC FINITE_EXTENSION_TRANS THEN
  EXISTS_TAC `fraction_ring(c:(num->A->bool)ring)` THEN
  ASM_SMT_TAC[FINITE_EXTENSION_ISOMORPHISM; FRACTION_FIELD_MAP_ISOMORPHISM;
    FIELD_OF_FRACTIONS_FRACTION_RING; FIELD_OF_FRACTIONS_ISOMORPHISM_LEFT;
      EXTENSION_DEGREE_EQ_0; field_extension; MULT_EQ_0;
      DEDEKIND_RAMIFICATION_INDEX_NONZERO;
      INTEGER_RING_PRIME_IDEAL_GENERATED; FRACTION_FIELD;
        INTEGER_ADIC_COMPLETION; padic_integer_ring; DVR; PID;
          DEDEKIND_ADIC_COMPLETION]);;

(* ------------------------------------------------------------------------- *)
(* The valuation of an integer through the ideal it generates; uniformizers  *)
(* are the elements of valuation one.                                        *)
(* ------------------------------------------------------------------------- *)

let LOCAL_VALUATION_INTEGER = prove
 (`!(k:A ring) x.
        local_field k /\ x IN ring_carrier(local_integers k) /\
        ~(x = ring_0 k)
        ==> local_valuation k x =
            &(ideal_valuation (local_integers k) (local_maximal_ideal k)
                              (ideal_generated (local_integers k) {x}))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[local_valuation] THEN
  MP_TAC(SPEC `k:A ring` LOCAL_FIELD_DEDEKIND) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`local_integers (k:A ring)`; `k:A ring`; `I:A->A`;
    `local_maximal_ideal (k:A ring)`; `x:A`; `x:A`;
    `ring_1 (local_integers (k:A ring))`] DEDEKIND_VALUATION) THEN
  ASM_REWRITE_TAC[I_THM; RING_1; LOCAL_INTEGERS_OPERATIONS] THEN
  ANTS_TAC THENL
   [ASM_SMT_TAC[LOCAL_INTEGERS_SUBRING_OF; SUBRING_OF_IMP_SUBSET; RING_MUL_LID;
     FIELD_OF_FRACTIONS_IMP_MONOMORPHISM; field];
    ALL_TAC] THEN
  ASM_SMT_TAC[IDEAL_GENERATED_SING_EQ_CARRIER; RING_1; RING_UNIT_1;
    LOCAL_INTEGERS_OPERATIONS; IDEAL_VALUATION_CARRIER;
    MAXIMAL_IDEAL_LOCAL_MAXIMAL_IDEAL; maximal_ideal; proper_ideal]);;

let LOCAL_UNIFORMIZER_VALUATION = prove
 (`!(k:A ring) t.
        local_field k
        ==> (local_uniformizer k t <=>
             t IN ring_carrier k /\ ~(t = ring_0 k) /\
             local_valuation k t = &1)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPEC `k:A ring` LOCAL_FIELD_DEDEKIND) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`local_integers (k:A ring)`; `local_maximal_ideal (k:A ring)`;
                 `local_maximal_ideal (k:A ring)`] IDEAL_VALUATION_PRIME) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN EQ_TAC THENL
   [ASM_SMT_TAC[LOCAL_UNIFORMIZER_NONZERO; local_uniformizer;
     LOCAL_VALUATION_INTEGER; LOCAL_INTEGERS_SUBRING_OF;
     SUBRING_OF_IMP_SUBSET];
    STRIP_TAC] THEN
  SUBGOAL_THEN `(t:A) IN local_maximal_ideal k` ASSUME_TAC THENL
   [ASM_SIMP_TAC[LOCAL_MAXIMAL_IDEAL_VALUATION; IN_ELIM_THM] THEN
    INT_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `(t:A) IN ring_carrier(local_integers k)` ASSUME_TAC THENL
   [UNDISCH_TAC `(t:A) IN local_maximal_ideal k` THEN
    SIMP_TAC[local_maximal_ideal; IN_ELIM_THM];
    ALL_TAC] THEN
  ASM_SMT_TAC[local_uniformizer; DVR_IDEAL_MAXIMAL_POW; DVR_LOCAL_INTEGERS;
    MAXIMAL_IDEAL_LOCAL_MAXIMAL_IDEAL; RING_IDEAL_IDEAL_GENERATED;
    IDEAL_GENERATED_INC_GEN; LOCAL_INTEGERS_OPERATIONS; prime_ideal;
    proper_ideal; LOCAL_VALUATION_INTEGER; IDEAL_VALUATION_IDEAL_POW]);;

(* ------------------------------------------------------------------------- *)
(* The valuation of an integer power, and every nonzero element is a unit    *)
(* of the valuation ring times an integer power of a uniformizer.            *)
(* ------------------------------------------------------------------------- *)

let LOCAL_VALUATION_ZPOW = prove
 (`!(k:A ring) x n.
        local_field k /\ x IN ring_carrier k /\ ~(x = ring_0 k)
        ==> local_valuation k (group_zpow (unit_group k) x n) =
            n * local_valuation k x`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP LOCAL_FIELD_IMP_FIELD) THEN
  DISJ_CASES_THEN (X_CHOOSE_THEN `m:num` SUBST1_TAC)
    (SPEC `n:int` INT_IMAGE) THEN
  ASM_SIMP_TAC[GROUP_ZPOW_POW; UNIT_GROUP_POW; UNIT_GROUP; LOCAL_VALUATION_POW;
    LOCAL_VALUATION_INV; RING_POW; FIELD_POW_EQ_0] THEN INT_ARITH_TAC);;

let LOCAL_UNIFORMIZER_FACTORIZATION = prove
 (`!(k:A ring) t x.
        local_field k /\ local_uniformizer k t /\
        x IN ring_carrier k /\ ~(x = ring_0 k)
        ==> ?u. ring_unit (local_integers k) u /\
                x = ring_mul k u
                     (group_zpow (unit_group k) t (local_valuation k x))`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP LOCAL_FIELD_IMP_FIELD) THEN
  SUBGOAL_THEN `(t:A) IN group_carrier(unit_group k)` ASSUME_TAC THENL
   [ASM_SIMP_TAC[UNIT_GROUP; IN_ELIM_THM; LOCAL_UNIFORMIZER_UNIT]; ALL_TAC] THEN
  SUBGOAL_THEN `!n. ring_unit (k:A ring) (group_zpow (unit_group k) t n)`
  ASSUME_TAC THENL
   [GEN_TAC THEN
    MP_TAC(ISPECL [`unit_group(k:A ring)`; `t:A`; `n:int`] GROUP_ZPOW) THEN
    ASM_REWRITE_TAC[UNIT_GROUP; IN_ELIM_THM];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!n. local_valuation k (group_zpow (unit_group k) (t:A) n) = n`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[LOCAL_VALUATION_ZPOW; LOCAL_UNIFORMIZER_VALUATION];
    ALL_TAC] THEN
  EXISTS_TAC
   `ring_mul (k:A ring) x
      (group_zpow (unit_group k) t (--(local_valuation k x)))` THEN
  CONJ_TAC THENL
   [MP_TAC(SPEC `k:A ring` LOCAL_INTEGERS_VALUATION) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o CONJUNCT2) THEN
    REWRITE_TAC[EXTENSION; IN_ELIM_THM] THEN
    ASM_SMT_TAC[RING_UNIT_MUL; FIELD_UNIT; LOCAL_VALUATION_MUL];
    ASM_SMT_TAC[RING_UNIT_IN_CARRIER; RING_MUL_ASSOC; UNIT_GROUP;
      GROUP_ZPOW_ADD; GROUP_ZPOW_0; RING_MUL_RID]]);;

(* ------------------------------------------------------------------------- *)
(* The integers, the maximal ideal, the residue field and the uniformizers   *)
(* of a local field under a ring isomorphism.                                *)
(* ------------------------------------------------------------------------- *)

let LOCAL_INTEGERS_ISOMORPHIC_IMAGE = prove
 (`!(k:A ring) (k':B ring) f.
        ring_isomorphism (k,k') f /\ local_field k
        ==> ring_isomorphism (local_integers k,local_integers k') f`,
  ASM_SMT_TAC[LOCAL_INTEGERS_SUBRING_GENERATED;
    RING_ISOMORPHISM_BETWEEN_SUBRINGS; LOCAL_INTEGERS_SUBRING_OF;
    SUBRING_OF_IMP_SUBSET; LOCAL_FIELD_ISOMORPHIC_IMAGE]);;

let LOCAL_MAXIMAL_IDEAL_ISOMORPHIC_IMAGE = prove
 (`!(k:A ring) (k':B ring) f.
        ring_isomorphism (k,k') f /\ local_field k
        ==> local_maximal_ideal k' = IMAGE f (local_maximal_ideal k)`,
  REPEAT STRIP_TAC THEN CONV_TAC SYM_CONV THEN
  ASM_SIMP_TAC[GSYM MAXIMAL_IDEAL_LOCAL_INTEGERS;
    LOCAL_FIELD_ISOMORPHIC_IMAGE] THEN
  MP_TAC(ISPECL
   [`local_integers (k:A ring)`; `local_integers (k':B ring)`; `f:A->B`;
    `local_maximal_ideal (k:A ring)`] MAXIMAL_IDEAL_ISOMORPHIC_IMAGE_EQ) THEN
  ASM_SIMP_TAC[LOCAL_INTEGERS_ISOMORPHIC_IMAGE;
               MAXIMAL_IDEAL_LOCAL_MAXIMAL_IDEAL] THEN
  DISCH_THEN MATCH_MP_TAC THEN REWRITE_TAC[local_maximal_ideal] THEN
  SET_TAC[]);;

let LOCAL_RESIDUE_FIELD_CARD_ISOMORPHIC_IMAGE = prove
 (`!(k:A ring) (k':B ring) f.
        ring_isomorphism (k,k') f /\ local_field k
        ==> CARD(ring_carrier(local_residue_field k')) =
            CARD(ring_carrier(local_residue_field k))`,
  REPEAT STRIP_TAC THEN CONV_TAC SYM_CONV THEN
  MATCH_MP_TAC ISOMORPHIC_RING_CARD THEN
  ASM_SMT_TAC[FINITE_LOCAL_RESIDUE_FIELD; local_residue_field; isomorphic_ring;
    RING_ISOMORPHISM_QUOTIENT_RING_IMAGE; LOCAL_INTEGERS_ISOMORPHIC_IMAGE;
    LOCAL_MAXIMAL_IDEAL_ISOMORPHIC_IMAGE; MAXIMAL_IDEAL_LOCAL_MAXIMAL_IDEAL;
    maximal_ideal; proper_ideal]);;

let LOCAL_UNIFORMIZER_ISOMORPHIC_IMAGE = prove
 (`!(k:A ring) (k':B ring) f t.
        ring_isomorphism (k,k') f /\ local_field k /\ local_uniformizer k t
        ==> local_uniformizer k' (f t)`,
  REWRITE_TAC[local_uniformizer] THEN REPEAT STRIP_TAC THENL
   [ASM_SMT_TAC[LOCAL_FIELD_ISOMORPHIC_IMAGE; FUN_IN_IMAGE];
    MP_TAC(ISPECL
     [`local_integers (k:A ring)`; `local_integers (k':B ring)`; `f:A->B`;
      `{t:A}`] IDEAL_GENERATED_BY_EPIMORPHIC_IMAGE) THEN
    ASM_SMT_TAC[RING_ISOMORPHISM_IMP_EPIMORPHISM;
      LOCAL_INTEGERS_ISOMORPHIC_IMAGE; IMAGE_CLAUSES;
      LOCAL_MAXIMAL_IDEAL_ISOMORPHIC_IMAGE]]);;
