(* ========================================================================= *)
(* The norm loss of an integral basis, and the bound of the complex absolute *)
(* values of an integer by its coordinates, in particular of the             *)
(* representatives of the residue classes modulo n.                          *)
(*                                                                           *)
(*   beal_residue_mod_o_rep_constant k d w   the norm loss of the basis w:   *)
(*                                           the sum of norm(sg (w i)) over  *)
(*                                           sg IN complex_embeddings k and  *)
(*                                           i < d                           *)
(*                                                                           *)
(* Encoding (as Beal/beal_residue.ml).                                       *)
(* - An integral basis is d:num, w:num->K with                               *)
(*   free_basis (integer_ring,ring_of_integers k) (ring_of_int k) d w; the   *)
(*   coordinates of x are basis_coordinates ... d w x i : int.               *)
(* - The sum over all embeddings of k into the complex numbers is the sum    *)
(*   over the finite set complex_embeddings k (ANT/complex_embeddings.ml:    *)
(*   the ring homomorphisms from k to complex_ring, normalized to be         *)
(*   EXTENSIONAL on the carrier). A single embedding is any sg with          *)
(*   ring_homomorphism (k,complex_ring) sg; this includes every              *)
(*   sg IN complex_embeddings k, and the statements only use the values of   *)
(*   sg on the carrier. The norm of a complex number is norm.                *)
(* - The absolute value of an integer c is abs(real_of_int c).               *)
(* BEAL_RESIDUE_MOD_O_REP_CONSTANT_NONNEG is proved without hypotheses;      *)
(* BEAL_RESIDUE_MOD_O_NORM_REP_LE is proved from BEAL_RESIDUE_MOD_O_NORM_LE  *)
(* and from BEAL_RESIDUE_MOD_O_REP and BEAL_RESIDUE_MOD_O_REP_BOUND of       *)
(* Beal/beal_residue.ml.                                                     *)
(* Inputs: Beal/beal_residue.ml (beal_residue_mod_o, beal_residue_mod_o_rep, *)
(* BEAL_RESIDUE_MOD_O_REP and BEAL_RESIDUE_MOD_O_REP_BOUND);                 *)
(* ANT/complex_embeddings.ml.                                                *)
(* Arithmetic priority: real.                                                *)
(* ========================================================================= *)

type_invention_error := false;;
needs "Beal/pbeal_prelude.ml";;
needs "Beal/beal_prelude.ml";;
needs "Beal/beal_residue.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* The norm loss bound for an integral basis *)
let beal_residue_mod_o_rep_constant = new_definition
 `beal_residue_mod_o_rep_constant (k:K ring) (d:num) (w:num->K) =
    sum (complex_embeddings k)
        (\sg. sum {i | i < d} (\i. norm(sg (w i))))`;;

let BEAL_RESIDUE_MOD_O_REP_CONSTANT_NONNEG = prove
 (`!(k:K ring) d w. &0 <= beal_residue_mod_o_rep_constant k d w`,
  ASM_SMT_TAC[beal_residue_mod_o_rep_constant; SUM_POS_LE; NORM_POS_LE]);;

let BEAL_RESIDUE_MOD_O_NORM_LE = prove
 (`!(k:K ring) d w x sg M.
        number_field k /\
        free_basis (integer_ring,ring_of_integers k) (ring_of_int k) d w /\
        x IN ring_carrier(ring_of_integers k) /\
        ring_homomorphism (k,complex_ring) sg /\
        &0 <= M /\
        (!i. i < d
             ==> abs(real_of_int
                      (basis_coordinates (integer_ring,ring_of_integers k)
                                         (ring_of_int k) d w x i)) <= M)
        ==> norm(sg x) <= beal_residue_mod_o_rep_constant k d w * M`,
  REPEAT STRIP_TAC THEN
  ABBREV_TAC `c = basis_coordinates (integer_ring,ring_of_integers (k:K ring))
                                    (ring_of_int k) d w x` THEN
  SUBGOAL_THEN `!i. i < d ==> (w:num->K) i IN ring_carrier k` ASSUME_TAC THENL
   [ASM_SMT_TAC[FREE_BASIS_IN_CARRIER; RING_OF_INTEGERS_SUBSET];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `x:K = ring_sum k {i:num | i < d}
            (\i. ring_mul k (ring_of_int k (c i)) (w i))`
  SUBST1_TAC THENL
   [MP_TAC(ISPECL [`ring_of_int (k:K ring)`; `integer_ring`;
                   `ring_of_integers (k:K ring)`; `d:num`; `w:num->K`; `x:K`]
      BASIS_COORDINATES_EXPAND) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    REWRITE_TAC[RING_OF_INTEGERS] THEN
    ASM_SMT_TAC[RING_SUM_RING_OF_INTEGERS; RING_MUL;
      RING_OF_INTEGERS; RING_OF_INT_IN_RING_OF_INTEGERS;
      FREE_BASIS_IN_CARRIER];
    ALL_TAC] THEN
  MP_TAC(ISPECL
    [`\i:num. ring_mul k (ring_of_int (k:K ring) (c i)) (w i)`;
     `{i:num | i < d}`]
    (MATCH_MP (INST_TYPE [`:num`,`:K`] RING_HOMOMORPHISM_SUM)
       (ASSUME `ring_homomorphism (k:K ring,complex_ring) sg`))) THEN
  REWRITE_TAC[FINITE_NUMSEG_LT; IN_ELIM_THM] THEN ANTS_TAC THENL
   [ASM_SMT_TAC[RING_MUL; RING_OF_INT];
    DISCH_THEN SUBST1_TAC] THEN
  SIMP_TAC[COMPLEX_RING_SUM; FINITE_NUMSEG_LT; o_DEF] THEN
  MATCH_MP_TAC REAL_LE_TRANS THEN
  EXISTS_TAC `sum {i:num | i < d} (\i. M * norm((sg:K->complex) (w i)))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC VSUM_NORM_LE THEN
    REWRITE_TAC[FINITE_NUMSEG_LT; IN_ELIM_THM] THEN
    X_GEN_TAC `i:num` THEN DISCH_TAC THEN
    FIRST_ASSUM(fun th ->
      ASM_SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_MUL th; RING_OF_INT;
                   MATCH_MP RING_HOMOMORPHISM_RING_OF_INT th]) THEN
    ASM_SIMP_TAC[COMPLEX_RING_CLAUSES; COMPLEX_RING_OF_INT; COMPLEX_NORM_MUL;
      COMPLEX_NORM_CX; REAL_LE_RMUL; NORM_POS_LE];
    ALL_TAC] THEN
  REWRITE_TAC[SUM_LMUL] THEN GEN_REWRITE_TAC RAND_CONV [REAL_MUL_SYM] THEN
  MATCH_MP_TAC REAL_LE_LMUL THEN
  ASM_REWRITE_TAC[beal_residue_mod_o_rep_constant] THEN
  FIRST_ASSUM(X_CHOOSE_THEN `g:K->complex` STRIP_ASSUME_TAC o
    MATCH_MP COMPLEX_EMBEDDINGS_RESTRICTION) THEN
  TRANS_TAC REAL_LE_TRANS `sum {g:K->complex} (\sg. sum {i:num | i < d} (\i.
    norm((sg:K->complex) (w i))))` THEN
  ASM_SMT_TAC[SUM_SING; REAL_EQ_IMP_LE; SUM_EQ; SUM_SUBSET_SIMPLE;
    FINITE_COMPLEX_EMBEDDINGS; SUM_POS_LE; NORM_POS_LE]);;

let BEAL_RESIDUE_MOD_O_NORM_REP_LE = prove
 (`!(k:K ring) d w n X sg.
        number_field k /\
        free_basis (integer_ring,ring_of_integers k) (ring_of_int k) d w /\
        ~(n = 0) /\ X IN ring_carrier(beal_residue_mod_o k n) /\
        ring_homomorphism (k,complex_ring) sg
        ==> norm(sg (beal_residue_mod_o_rep k d w n X)) <=
            beal_residue_mod_o_rep_constant k d w * &n`,
  ASM_SMT_TAC[NUMBER_FIELD_IMP_FIELD; BEAL_RESIDUE_MOD_O_NORM_LE;
    BEAL_RESIDUE_MOD_O_REP; BEAL_RESIDUE_MOD_O_REP_BOUND]);;

type_invention_error := false;;
