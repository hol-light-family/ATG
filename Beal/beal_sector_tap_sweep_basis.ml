(* ========================================================================= *)
(* For every sufficiently large d there is an integral basis of a number     *)
(* field, with as many members as the field has complex embeddings, for      *)
(* which passing between the sup norm over the embeddings and the sup norm   *)
(* of the integral coordinates costs at most a factor exp d, in both         *)
(* directions (BEAL_STAP_SWEEP_BASIS). The file has no definition.           *)
(*                                                                           *)
(* Encoding (those of Beal/beal_residue.ml, Beal/beal_residue_norm.ml).      *)
(* - The number field is k:K ring with number_field k; an integer x of k is  *)
(*   x IN ring_carrier(ring_of_integers k).                                  *)
(* - For all sufficiently large real d is                                    *)
(*   eventually (\d. ...) at_posinfinity (EVENTUALLY_AT_POSINFINITY:         *)
(*   ?b. !d. d >= b ==> ...).                                                *)
(* - The basis is w:num->K with free_basis (integer_ring,ring_of_integers k) *)
(*   (ring_of_int k) n w for n = CARD(complex_embeddings k), the number of   *)
(*   the embeddings (it is the degree of k: COMPLEX_EMBEDDINGS_HAS_SIZE);    *)
(*   the coordinates of x are basis_coordinates ... n w x i for i < n. The   *)
(*   length of the basis is part of the statement because                    *)
(*   Beal/beal_sector_tap_sweep.ml counts the coordinates of the box by the  *)
(*   number of the embeddings.                                               *)
(* - The embeddings: in the first part (a hypothesis for all sg) sg ranges   *)
(*   over complex_embeddings k; in the second part (a conclusion for all sg) *)
(*   over all sg with ring_homomorphism (k,complex_ring) sg, which contain   *)
(*   the embeddings. Both choices make the statement as strong as possible.  *)
(* Inputs: Beal/beal_residue_norm.ml (beal_residue_mod_o_rep_constant,       *)
(* BEAL_RESIDUE_MOD_O_NORM_LE: the second part); Beal/beal_lib_house.ml      *)
(* (BEAL_HOUSE_INTEGRAL_BASIS,                                               *)
(* BEAL_HOUSE_BASIS_REPR_NORM_LE_CONST_MUL_HOUSE, BEAL_HOUSE_LE,             *)
(* BEAL_HOUSE_NONNEG: the first part).                                       *)
(* Used in Beal/beal_sector_tap_sweep.ml (BEAL_STAP_SWEEP_ENTROPY: the first *)
(* part bounds the coordinates of the input, the second the embeddings of    *)
(* the box variables).                                                       *)
(* Arithmetic priority: real.                                                *)
(* ========================================================================= *)

type_invention_error := false;;
needs "Beal/pbeal_prelude.ml";;
needs "Beal/beal_prelude.ml";;
needs "Beal/beal_residue_norm.ml";;
needs "Beal/beal_lib_house.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

let BEAL_STAP_SWEEP_BASIS = prove
 (`!(k:K ring).
        number_field k
        ==> eventually
             (\d. ?w. free_basis (integer_ring,ring_of_integers k)
                        (ring_of_int k) (CARD(complex_embeddings k)) w /\
                      (!x r. x IN ring_carrier(ring_of_integers k) /\
                             (!sg. sg IN complex_embeddings k
                                   ==> norm(sg x) <= exp r)
                             ==> !i. i < CARD(complex_embeddings k)
                                     ==> abs(real_of_int
                                          (basis_coordinates
                                            (integer_ring,ring_of_integers k)
                                            (ring_of_int k)
                                            (CARD(complex_embeddings k))
                                            w x i))
                                         <= exp(r + d)) /\
                      (!x r. x IN ring_carrier(ring_of_integers k) /\
                             (!i. i < CARD(complex_embeddings k)
                                  ==> abs(real_of_int
                                       (basis_coordinates
                                         (integer_ring,ring_of_integers k)
                                         (ring_of_int k)
                                         (CARD(complex_embeddings k))
                                         w x i))
                                      <= exp r)
                             ==> !sg. ring_homomorphism (k,complex_ring) sg
                                      ==> norm(sg x) <= exp(r + d)))
             at_posinfinity`,
  GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(X_CHOOSE_TAC `w:num->K` o MATCH_MP BEAL_HOUSE_INTEGRAL_BASIS) THEN
  ABBREV_TAC `n = CARD(complex_embeddings (k:K ring))` THEN
  MP_TAC(ISPECL [`k:K ring`; `n:num`; `w:num->K`]
    BEAL_HOUSE_BASIS_REPR_NORM_LE_CONST_MUL_HOUSE) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `c:real` STRIP_ASSUME_TAC) THEN
  REWRITE_TAC[EVENTUALLY_AT_POSINFINITY] THEN
  EXISTS_TAC `max c (beal_residue_mod_o_rep_constant (k:K ring) n w)` THEN
  X_GEN_TAC `d:real` THEN DISCH_TAC THEN
  EXISTS_TAC `w:num->K` THEN ASM_SIMP_TAC[] THEN CONJ_TAC THENL
   [ASM_SMT_TAC[REAL_LE_TRANS; REAL_EXP_ADD; REAL_LE_MUL2;
     BEAL_HOUSE_NONNEG; BEAL_HOUSE_LE; REAL_EXP_LE_X];
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    X_GEN_TAC `sg:K->complex` THEN DISCH_TAC THEN
    TRANS_TAC REAL_LE_TRANS
     `beal_residue_mod_o_rep_constant (k:K ring) n w * exp r` THEN
    ASM_SMT_TAC[BEAL_RESIDUE_MOD_O_NORM_LE; REAL_EXP_POS_LE; REAL_EXP_ADD;
      REAL_LE_RMUL; REAL_EXP_LE_X]]);;

type_invention_error := false;;

type_invention_error := false;;
