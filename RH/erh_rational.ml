(* ========================================================================= *)
(* The extended Riemann hypothesis (erh_critical_line) and the rational      *)
(* specialization of the continuations, for a general number field: the      *)
(* general version of RH/rh_rational.ml (which is the case K = Q).           *)
(*                                                                           *)
(* Encoding:                                                                 *)
(*  - erh_critical_line quantifies over the number fields inside C: the      *)
(*    fields subfield_generated complex_ring K for sets K:complex->bool with *)
(*    number_field (subfield_generated complex_ring K). Every number field   *)
(*    embeds into C and dedekind_zeta is invariant under isomorphism, so     *)
(*    this is equivalent to the statement for all number fields; the         *)
(*    transfer to an abstract number field k:A ring is a later theorem       *)
(*    (ERH_CRITICAL_LINE_TRANSFER of RH/erh_transfer.ml, not in this file).  *)
(*  - K = Q (in ERH_DEDEKIND_ZETA_RAT and                                    *)
(*    ERH_IS_CONTINUATION_MEROMORPHIC_ZETA_EQ_RIEMANN_ZETA) is any number    *)
(*    field k:A ring of degree one,                                          *)
(*    extension_degree (subfield_generated k {},k) I = 1 (a model of Q). The *)
(*    Riemann zeta function is riemann_zeta (Multivariate/zeta.ml).          *)
(*  - The theorems on the zeros for K = Q (RH_NONTRIVIAL_ZERO_IN_STRIP,      *)
(*    RH_CRITICAL_LINE_RIEMANN_HYPOTHESIS) are in RH/rh_rational.ml.         *)
(*    ERH_IS_CONTINUATION_RAT (for a model of Q the general continuation is  *)
(*    rh_is_continuation) and ERH_RATIONAL_Q (the rationals inside C form a  *)
(*    number field of degree one) relate the definitions to those of the     *)
(*    case K = Q. The Riemann hypothesis as the case K = Q of                *)
(*    erh_critical_line is a theorem of the top file, after the proof of     *)
(*    erh_critical_line: ERH_MAIN_RIEMANN_HYPOTHESIS                         *)
(*    (RH/extended_riemann_hypothesis.ml).                                   *)
(*                                                                           *)
(* Overload priority: prioritize_complex (stated in the preamble).           *)
(* ========================================================================= *)

type_invention_error := false;;
needs "ANT/complex_embeddings.ml";;
needs "ANT/infinite_places.ml";;
needs "ANT/ideal_norm.ml";;
needs "ANT/ring_of_integers.ml";;
needs "RH/rh_rational.ml";;
needs "RH/erh_dedekind_zeta.ml";;
prioritize_num();;
prioritize_complex();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* The extended Riemann hypothesis for the number fields inside C.           *)
(* ------------------------------------------------------------------------- *)

let erh_critical_line = new_definition
 `erh_critical_line <=>
        !K:complex->bool.
            number_field (subfield_generated complex_ring K)
            ==> ?g:complex->complex.
                    g holomorphic_on (:complex) /\
                    ~(g(Cx(&1)) = Cx(&0)) /\
                    (!s. &1 < Re s
                         ==> g s = (s - Cx(&1)) *
                                   dedekind_zeta
                                     (subfield_generated complex_ring K) s) /\
                    (!s. &0 < Re s /\ Re s < &1 /\ g s = Cx(&0)
                         ==> Re s = &1 / &2)`;;

(* ------------------------------------------------------------------------- *)
(* The rational case: the Dedekind zeta function of a model of Q.            *)
(* ------------------------------------------------------------------------- *)

let ERH_RATIONAL_IDEAL_COUNT = prove
 (`!(k:A ring) m.
        number_field k /\ extension_degree (subfield_generated k {},k) I = 1 /\
        1 <= m
        ==> {j | ring_ideal (ring_of_integers k) j /\ ~(j = {ring_0 k}) /\
                 ideal_norm (ring_of_integers k) j = m} =
            {ideal_generated (ring_of_integers k) {ring_of_num k m}}`,
  REPEAT STRIP_TAC THEN
  ASM_SMT_TAC[IDEAL_GENERATED_EQ_0; RING_OF_INTEGERS; RING_IDEAL_IDEAL_GENERATED;
    RING_OF_INTEGERS_FINITE_QUOTIENT; RING_OF_INTEGERS_IDEAL_NORM_INTEGER;
    RING_OF_INT_OF_NUM; EXP_1; IN_SING; IDEAL_GENERATED_MINIMAL; SING_SUBSET;
    IDEAL_NORM_IN_IDEAL; IDEAL_NORM_SUBSET_EQ; RING_OF_NUM; RING_OF_NUM_EQ_0;
      number_field; DIVIDES_ZERO]);;

let ERH_DEDEKIND_ZETA_RAT = prove
 (`!(k:A ring) s.
        number_field k /\ extension_degree (subfield_generated k {},k) I = 1 /\
        &1 < Re s
        ==> dedekind_zeta k s = riemann_zeta s`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[dedekind_zeta] THEN
  MATCH_MP_TAC INFSUM_UNIQUE THEN
  MP_TAC(SPEC_ALL RIEMANN_ZETA_SUMS) THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC(REWRITE_RULE[IMP_CONJ] SUMS_EQ) THEN
  REWRITE_TAC[IN_FROM] THEN ASM_SMT_TAC[ERH_RATIONAL_IDEAL_COUNT; CARD_SING]);;

let ERH_IS_CONTINUATION_RAT = prove
 (`!(k:A ring) g.
        number_field k /\ extension_degree (subfield_generated k {},k) I = 1
        ==> (erh_is_continuation k g <=> rh_is_continuation g)`,
  ASM_SMT_TAC[erh_is_continuation; rh_is_continuation; ERH_DEDEKIND_ZETA_RAT]);;

let ERH_IS_CONTINUATION_MEROMORPHIC_ZETA_EQ_RIEMANN_ZETA = prove
 (`!(k:A ring) (g:complex->complex) s.
        number_field k /\ extension_degree (subfield_generated k {},k) I = 1 /\
        erh_is_continuation k g /\ ~(s = Cx(&1))
        ==> rh_meromorphic_zeta g s = riemann_zeta s`,
  MESON_TAC[ERH_IS_CONTINUATION_RAT;
            RH_IS_CONTINUATION_MEROMORPHIC_ZETA_EQ_RIEMANN_ZETA]);;

(* ------------------------------------------------------------------------- *)
(* The rationals inside C.                                                   *)
(* ------------------------------------------------------------------------- *)

let ERH_RATIONAL_Q = prove
 (`number_field (subfield_generated complex_ring {}) /\
   extension_degree (subfield_generated (subfield_generated complex_ring {}) {},
                     subfield_generated complex_ring {}) I = 1`,
  ASM_SMT_TAC[PRIME_SUBFIELD_SUBFIELD_GENERATED; NUMBER_FIELD_PRIME_SUBFIELD;
    FIELD_COMPLEX_RING; RING_CHAR_COMPLEX_RING]);;
