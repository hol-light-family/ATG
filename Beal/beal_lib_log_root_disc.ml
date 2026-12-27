(* ========================================================================= *)
(* The logarithmic root discriminant of a number field: the logarithm of     *)
(* the absolute value of the discriminant, divided by the degree,            *)
(*     beal_log_root_disc k =                                                *)
(*     log(abs(real_of_int(number_field_discriminant k))) /                  *)
(*     &(extension_degree (subfield_generated k {},k) I).                    *)
(* The Tensor files have no constant for it: where the quantity occurs there *)
(* (Tensor/tr_arith_gauge_minkowski.ml,                                      *)
(* Tensor/rh_price_height_obstruction.ml) it is written out, with abs around *)
(* the logarithm.                                                            *)
(*                                                                           *)
(* Encoding (ANT/numfield.ml, ANT/discriminant.ml).                          *)
(* - The field is k:K ring with number_field k; its discriminant is          *)
(*   number_field_discriminant k:int, as a real number                       *)
(*   real_of_int(number_field_discriminant k) and as an element of k         *)
(*   ring_of_int k (number_field_discriminant k); the degree is              *)
(*   extension_degree (subfield_generated k {},k) I, as in                   *)
(*   Beal/beal_residue.ml, and it is CARD(complex_embeddings k)              *)
(*   (COMPLEX_EMBEDDINGS_HAS_SIZE).                                          *)
(* - The logarithm is the HOL log of abs(real_of_int d); for a number field  *)
(*   the discriminant is a nonzero integer, so the argument is at least 1    *)
(*   (BEAL_LOG_ROOT_DISC_ABS_GE_1). Every statement has number_field k; for  *)
(*   other k the constant is unspecified.                                    *)
(* Statements (d the discriminant of k, [k:Q] the degree).                   *)
(*   BEAL_LOG_ROOT_DISC_ABS_GE_1   1 <= |d|                                  *)
(*   BEAL_LOG_ROOT_DISC_MUL        [k:Q] * beal_log_root_disc k = log |d|    *)
(*   BEAL_LOG_ROOT_DISC_CAST       d as an element of k is an integer of k   *)
(*                                 and is not zero                           *)
(*   BEAL_LOG_ROOT_DISC_EMBEDDINGS the mean over the embeddings sg of        *)
(*                                 log |sg d| is                             *)
(*                                 [k:Q] * beal_log_root_disc k              *)
(* The last one is what BEAL_SB_TOTAL_DISC of                                *)
(* Beal/beal_spectral_bound_discriminant.ml (the weighted sum over the       *)
(* finite places of log |d|_v is -[k:Q] beal_log_root_disc k) needs beside   *)
(* the product formula: that theorem is BEAL_WEIGHTED_TOTAL_LOG of           *)
(* Beal/beal_weighted.ml at x = ring_of_int k (number_field_discriminant k), *)
(* rewritten with BEAL_LOG_ROOT_DISC_EMBEDDINGS. It is stated there, not     *)
(* here, so that this file needs the preludes only.                          *)
(* Inputs: number_field, NUMBER_FIELD_DEGREE_POS (ANT/numfield.ml),          *)
(* extension_degree (Library/fieldtheory.ml), number_field_discriminant,     *)
(* NUMBER_FIELD_DISCRIMINANT_NONZERO (ANT/discriminant.ml),                  *)
(* complex_embeddings, COMPLEX_EMBEDDINGS_HAS_SIZE                           *)
(* (ANT/complex_embeddings.ml), lib_rlog (Tensor/lib_real_log.ml); all       *)
(* through the preludes.                                                     *)
(* Arithmetic priority: real.                                                *)
(* ========================================================================= *)
(* Pruned for this repository: 5 of the 7 theorems of this file are kept.    *)

type_invention_error := false;;
needs "Beal/pbeal_prelude.ml";;
needs "Beal/beal_prelude.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* The logarithmic root discriminant.                                        *)
(* ------------------------------------------------------------------------- *)

let beal_log_root_disc = new_definition
 `beal_log_root_disc (k:K ring) =
    log(abs(real_of_int(number_field_discriminant k))) /
    &(extension_degree (subfield_generated k {},k) I)`;;

(* The discriminant of a number field is a nonzero integer: 1 <= |d| *)
let BEAL_LOG_ROOT_DISC_ABS_GE_1 = prove
 (`!k:K ring.
        number_field k
        ==> &1 <= abs(real_of_int(number_field_discriminant k))`,
  ASM_SMT_TAC[NUMBER_FIELD_DISCRIMINANT_NONZERO]);;

(* The definition, multiplied by the degree *)
let BEAL_LOG_ROOT_DISC_MUL = prove
 (`!k:K ring.
        number_field k
        ==> &(extension_degree (subfield_generated k {},k) I) *
            beal_log_root_disc k =
            log(abs(real_of_int(number_field_discriminant k)))`,
  ASM_SMT_TAC[beal_log_root_disc; REAL_DIV_LMUL; NUMBER_FIELD_DEGREE_POS]);;

(* The discriminant as an element of k: an integer of k, not zero *)
let BEAL_LOG_ROOT_DISC_CAST = prove
 (`!k:K ring.
        number_field k
        ==> ring_of_int k (number_field_discriminant k) IN
            ring_carrier (ring_of_integers k) /\
            ~(ring_of_int k (number_field_discriminant k) = ring_0 k)`,
  GEN_TAC THEN DISCH_TAC THEN CONJ_TAC THENL
   [ASM_SMT_TAC[RING_OF_INT; RING_OF_INTEGERS];
    FIRST_ASSUM(MP_TAC o MATCH_MP NUMBER_FIELD_DISCRIMINANT_NONZERO) THEN
    FIRST_ASSUM(MP_TAC o CONJUNCT1 o GEN_REWRITE_RULE I [number_field]) THEN
    SIMP_TAC[RING_OF_INT_EQ_0] THEN DISCH_TAC THEN
    CONV_TAC INTEGER_RULE]);;

(* The mean over the complex embeddings of log |sg d|, d the discriminant as *)
(* an element of k: every embedding sends it to the integer, so each term is *)
(* log |d|. (The right-hand side of BEAL_WEIGHTED_TOTAL_LOG at the           *)
(* discriminant is minus the left-hand side.)                                *)
let BEAL_LOG_ROOT_DISC_EMBEDDINGS = prove
 (`!k:K ring.
        number_field k
        ==> sum (complex_embeddings k)
                (\sg. lib_rlog(norm(sg (ring_of_int k
                                          (number_field_discriminant k))))) /
            &(CARD(complex_embeddings k)) =
            &(extension_degree (subfield_generated k {},k) I) *
            beal_log_root_disc k`,
  GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o REWRITE_RULE[HAS_SIZE] o
    MATCH_MP COMPLEX_EMBEDDINGS_HAS_SIZE) THEN
  ASM_SIMP_TAC[BEAL_LOG_ROOT_DISC_MUL] THEN
  SUBGOAL_THEN
   `sum (complex_embeddings (k:K ring))
        (\sg. lib_rlog(norm(sg (ring_of_int k
                                  (number_field_discriminant k))))) =
    sum (complex_embeddings k)
        (\sg. log(abs(real_of_int(number_field_discriminant k))))`
  SUBST1_TAC THENL
   [MATCH_MP_TAC SUM_EQ THEN X_GEN_TAC `sg:K->complex` THEN
    REWRITE_TAC[complex_embeddings; IN_ELIM_THM] THEN
    ASM_SMT_TAC[RING_HOMOMORPHISM_RING_OF_INT; COMPLEX_RING_OF_INT;
      COMPLEX_NORM_CX; LIB_RLOG_POS; BEAL_LOG_ROOT_DISC_ABS_GE_1];
    ASM_SIMP_TAC[SUM_CONST] THEN
    MATCH_MP_TAC(REAL_FIELD `~(n = &0) ==> (n * x) / n = x`) THEN
    ASM_SMT_TAC[NUMBER_FIELD_DEGREE_POS]]);;

type_invention_error := false;;
