(* ========================================================================= *)
(* The transfer of the extended Riemann hypothesis from the number fields    *)
(* inside C to abstract number fields: the step from erh_critical_line       *)
(* (RH/erh_rational.ml, stated for the number fields inside C) to a number   *)
(* field k:A ring on any type A, used in RH/extended_riemann_hypothesis.ml.  *)
(*                                                                           *)
(*   ERH_DEDEKIND_ZETA_RING_ISOMORPHISM: isomorphic number fields have the   *)
(*     same Dedekind zeta function (dedekind_zeta of ANT/dedekind_zeta.ml).  *)
(*     A ring isomorphism f of k onto l restricts to the rings of integers   *)
(*     (RING_ISOMORPHISM_RING_OF_INTEGERS); j |-> IMAGE f j is a bijection   *)
(*     between their nonzero ideals that preserves the ideal norm (the       *)
(*     quotient rings are isomorphic, RING_ISOMORPHISM_QUOTIENT_RING_IMAGE,  *)
(*     and finite, RING_OF_INTEGERS_FINITE_QUOTIENT), so the numbers of      *)
(*     ideals of each norm agree (they are finite sets,                      *)
(*     NUMBER_FIELD_FINITE_IDEALS_BOUNDED_NORM).                             *)
(*   ERH_NUMBER_FIELD_COMPLEX_MODEL: every number field k:A ring is          *)
(*     isomorphic to a number field inside C, the image of k under a complex *)
(*     embedding (COMPLEX_EMBEDDINGS_NONEMPTY,                               *)
(*     RING_ISOMORPHISM_ONTO_SUBFIELD_IMAGE, NUMBER_FIELD_ISOMORPHIC_IMAGE). *)
(*   ERH_CRITICAL_LINE_TRANSFER: every number field k:A ring has a           *)
(*     continuation g of its pole-removed zeta function (erh_is_continuation *)
(*     k g of RH/erh_dedekind_zeta.ml) whose zeros in the strip              *)
(*     0 < Re s < 1 lie on the line Re s = 1/2: the extended Riemann         *)
(*     hypothesis for the number fields on an arbitrary type A. The theorem  *)
(*     is not conditional: erh_critical_line is the theorem                  *)
(*     ERH_CRITICAL_LINE_OF_COMPARISON of                                    *)
(*     RH/erh_comparison_critical_line.ml, which this file loads.            *)
(*                                                                           *)
(* Internal lemmas (prefix ERH_TRANSFER_): the ideal norm of an ideal of     *)
(* finite index is invariant under ring isomorphisms                         *)
(* (ERH_TRANSFER_IDEAL_NORM_ISOMORPHIC_IMAGE, any rings), the image of a     *)
(* nonzero ideal of the integers (ERH_TRANSFER_IDEAL_IMAGE) and the ideal    *)
(* counts (ERH_TRANSFER_IDEAL_COUNT).                                        *)
(*                                                                           *)
(* Overload priority: prioritize_complex (stated in the preamble).           *)
(* ========================================================================= *)

type_invention_error := false;;
needs "Library/ringtheory.ml";;
needs "Library/fieldtheory.ml";;
needs "ANT/numfield.ml";;
needs "ANT/ideal_norm.ml";;
needs "ANT/ring_of_integers.ml";;
needs "ANT/classgroup.ml";;
needs "ANT/trace_form.ml";;
needs "ANT/complex_embeddings.ml";;
needs "ANT/dedekind_zeta.ml";;
needs "RH/erh_dedekind_zeta.ml";;
needs "RH/erh_rational.ml";;
needs "RH/erh_comparison_critical_line.ml";;
prioritize_num();;
prioritize_complex();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* Ideal norms along ring isomorphisms.                                      *)
(* ------------------------------------------------------------------------- *)

let ERH_TRANSFER_IDEAL_NORM_ISOMORPHIC_IMAGE = prove
 (`!(r:A ring) (r':B ring) (f:A->B) (j:A->bool).
        ring_isomorphism(r,r') f /\ ring_ideal r j /\
        FINITE(ring_carrier(quotient_ring r j))
        ==> ideal_norm r' (IMAGE f j) = ideal_norm r j`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[ideal_norm] THEN
  MP_TAC(SPEC_ALL RING_ISOMORPHISM_QUOTIENT_RING_IMAGE) THEN
  ASM_SMT_TAC[CARD_EQ_RING_ISOMORPHIC_IMAGE; CARD_EQ_SYM; CARD_EQ_CARD_IMP]);;

let ERH_TRANSFER_IDEAL_IMAGE = prove
 (`!(k:A ring) (l:B ring) (f:A->B) (g:B->A) (j:A->bool).
        number_field k /\
        ring_isomorphisms(ring_of_integers k,ring_of_integers l) (f,g) /\
        ring_ideal (ring_of_integers k) j /\ ~(j = {ring_0 k})
        ==> ring_ideal (ring_of_integers l) (IMAGE f j) /\
            ~(IMAGE f j = {ring_0 l}) /\
            ideal_norm (ring_of_integers l) (IMAGE f j) =
            ideal_norm (ring_of_integers k) j /\
            IMAGE g (IMAGE f j) = j`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_IDEAL_IMP_SUBSET) THEN
  SUBGOAL_THEN `IMAGE (g:B->A) (IMAGE (f:A->B) j) = j` ASSUME_TAC THENL
   [RULE_ASSUM_TAC(REWRITE_RULE[ring_isomorphisms]) THEN ASM SET_TAC[];
    ALL_TAC] THEN
  ASM_SMT_TAC[RING_IDEAL_EPIMORPHIC_IMAGE; RING_ISOMORPHISM_IMP_EPIMORPHISM;
    IMAGE_CLAUSES; ERH_TRANSFER_IDEAL_NORM_ISOMORPHIC_IMAGE;
    RING_OF_INTEGERS_FINITE_QUOTIENT; ring_isomorphism; ring_isomorphisms;
      RING_HOMOMORPHISM_0; RING_OF_INTEGERS]);;

let ERH_TRANSFER_IDEAL_COUNT = prove
 (`!(k:A ring) (l:B ring) (f:A->B) (m:num).
        number_field k /\ number_field l /\ ring_isomorphism(k,l) f
        ==> CARD {j | ring_ideal (ring_of_integers k) j /\
                      ~(j = {ring_0 k}) /\
                      ideal_norm (ring_of_integers k) j = m} =
            CARD {j | ring_ideal (ring_of_integers l) j /\
                      ~(j = {ring_0 l}) /\
                      ideal_norm (ring_of_integers l) j = m}`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o MATCH_MP RING_ISOMORPHISM_RING_OF_INTEGERS) THEN
  REWRITE_TAC[ring_isomorphism] THEN
  DISCH_THEN(X_CHOOSE_TAC `g:B->A`) THEN
  MATCH_MP_TAC BIJECTIONS_CARD_EQ THEN
  MAP_EVERY EXISTS_TAC [`IMAGE (f:A->B)`; `IMAGE (g:B->A)`] THEN
  REWRITE_TAC[IN_ELIM_THM] THEN REPEAT CONJ_TAC THENL
   [DISJ1_TAC THEN MATCH_MP_TAC FINITE_SUBSET THEN
    EXISTS_TAC `{j | ring_ideal (ring_of_integers k) j /\
                     ~(j = {ring_0 k}) /\
                     ideal_norm (ring_of_integers k) (j:A->bool) <= m}` THEN
    ASM_SIMP_TAC[NUMBER_FIELD_FINITE_IDEALS_BOUNDED_NORM] THEN
    REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN MESON_TAC[LE_REFL];
    ASM_SMT_TAC[ERH_TRANSFER_IDEAL_IMAGE];
    ASM_SMT_TAC[ERH_TRANSFER_IDEAL_IMAGE; RING_ISOMORPHISMS_SYM]]);;

(* ------------------------------------------------------------------------- *)
(* Isomorphic number fields have the same Dedekind zeta function.            *)
(* ------------------------------------------------------------------------- *)

let ERH_DEDEKIND_ZETA_RING_ISOMORPHISM = prove
 (`!(k:A ring) (l:B ring) (f:A->B).
        number_field k /\ number_field l /\ ring_isomorphism(k,l) f
        ==> dedekind_zeta k = dedekind_zeta l`,
  REPEAT STRIP_TAC THEN GEN_REWRITE_TAC I [FUN_EQ_THM] THEN
  X_GEN_TAC `s:complex` THEN REWRITE_TAC[dedekind_zeta] THEN
  AP_TERM_TAC THEN ASM_SMT_TAC[ERH_TRANSFER_IDEAL_COUNT]);;

(* ------------------------------------------------------------------------- *)
(* Every number field is isomorphic to a number field inside C.              *)
(* ------------------------------------------------------------------------- *)

let ERH_NUMBER_FIELD_COMPLEX_MODEL = prove
 (`!k:A ring.
        number_field k
        ==> ?(K:complex->bool) (f:A->complex).
                number_field(subfield_generated complex_ring K) /\
                ring_isomorphism(k,subfield_generated complex_ring K) f`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP COMPLEX_EMBEDDINGS_NONEMPTY) THEN
  REWRITE_TAC[GSYM MEMBER_NOT_EMPTY; complex_embeddings; IN_ELIM_THM] THEN
  ASM_SMT_TAC[RING_ISOMORPHISM_ONTO_SUBFIELD_IMAGE; NUMBER_FIELD_IMP_FIELD;
    FIELD_COMPLEX_RING; NUMBER_FIELD_ISOMORPHIC_IMAGE]);;

(* ------------------------------------------------------------------------- *)
(* The extended Riemann hypothesis for the number fields on any type.        *)
(* ------------------------------------------------------------------------- *)

let ERH_CRITICAL_LINE_TRANSFER = prove
 (`!k:A ring.
        number_field k
        ==> ?g. erh_is_continuation k g /\
                (!s. &0 < Re s /\ Re s < &1 /\ g s = Cx(&0)
                     ==> Re s = &1 / &2)`,
  MP_TAC ERH_CRITICAL_LINE_OF_COMPARISON THEN
  REWRITE_TAC[erh_critical_line; erh_is_continuation] THEN
  ASM_SMT_TAC[ERH_NUMBER_FIELD_COMPLEX_MODEL;
    ERH_DEDEKIND_ZETA_RING_ISOMORPHISM]);;
