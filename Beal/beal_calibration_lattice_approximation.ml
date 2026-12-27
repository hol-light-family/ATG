(* ========================================================================= *)
(* Archimedean approximation by integers of a number field: every vector of  *)
(* the Minkowski space (a family of complex numbers indexed by the complex   *)
(* embeddings, compatible with complex conjugation) is within a constant of  *)
(* the image of an integer (BEAL_CAL_ARCH_APPROX_ROUNDING), and is the       *)
(* limit of the images of integers divided by n                              *)
(* (BEAL_CAL_ARCH_APPROX_APPROXIMATE).                                       *)
(*                                                                           *)
(* Encoding.                                                                 *)
(* - The file is for every number field: k:K ring over the type variable K   *)
(*   with number_field k; the ring of integers is ring_of_integers k.        *)
(* - The embeddings sg are the elements of complex_embeddings k              *)
(*   (ANT/complex_embeddings.ml: homomorphisms that are EXTENSIONAL on the   *)
(*   carrier); a vector is v:(K->complex)->complex, and only its values on   *)
(*   complex_embeddings k matter. The conjugate embedding of sg is           *)
(*   RESTRICTION (ring_carrier k) (cnj o sg) (COMPLEX_EMBEDDINGS_CNJ of      *)
(*   ANT/infinite_places.ml).                                                *)
(* - The limit of a sequence is (f --> a) sequentially; the division by n    *)
(*   is the product with inv (Cx (&n)) (0 at n = 0).                         *)
(* - BEAL_CAL_ARCH_APPROX_EXISTS_COEFF is stated for every integral basis w  *)
(*   of length n, in the form free_basis (integer_ring,ring_of_integers k)   *)
(*   (ring_of_int k) n w (Library/ring_det.ml; the form of                   *)
(*   ANT/discriminant.ml), with the sum over {i | i < n}. The proof uses     *)
(*   only that the images of the basis under the embeddings form a basis of  *)
(*   the complex vector space of the families (BEAL_CAL_ARCH_APPROX_SOLVE:   *)
(*   the square system of the embeddings of an integral basis is solvable).  *)
(* Inputs: the preludes (ANT: number fields, complex embeddings, integral    *)
(* bases).                                                                   *)
(* Used in Beal/beal_calibration_move_costs_b.ml                             *)
(* (BEAL_CAL_ARCH_APPROX_APPROXIMATE, in the construction of the negative    *)
(* move; BEAL_CAL_ARCH_APPROX_EMBEDDING_HOM: a complex embedding is a ring   *)
(* homomorphism).                                                            *)
(* Lemmas used in the proofs: the existence of an integral basis             *)
(* (RING_OF_INTEGERS_FREE, ANT/ring_of_integers.ml),                         *)
(* NUMBER_FIELD_DISCRIMINANT_EMBEDDINGS and COMPLEX_EMBEDDINGS_CNJ           *)
(* (ANT/infinite_places.ml), COMPLEX_EMBEDDINGS_HAS_SIZE and                 *)
(* COMPLEX_MATRIX_SOLVE (ANT/complex_embeddings.ml: a square complex matrix  *)
(* with nonzero determinant is onto), the nonvanishing of the discriminant   *)
(* (NUMBER_FIELD_DISCRIMINANT_NONZERO, ANT/discriminant.ml), FLOOR for the   *)
(* rounding.                                                                 *)
(* Arithmetic priority: real.                                                *)
(* ========================================================================= *)

type_invention_error := false;;
needs "Beal/pbeal_prelude.ml";;
needs "Beal/beal_prelude.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

let BEAL_CAL_ARCH_APPROX_SOLVE = prove
 (`!(k:K ring) (n:num) w (v:(K->complex)->complex).
        number_field k /\
        free_basis (integer_ring,ring_of_integers k) (ring_of_int k) n w
        ==> ?t:num->complex.
              !sg. sg IN complex_embeddings k
                   ==> vsum {i | i < n} (\i. sg (w i) * t i) = v sg`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`k:K ring`; `n:num`; `w:num->K`]
    RING_OF_INTEGERS_FREE_BASIS_FIELD) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP HAS_SIZE_INDEX o
    MATCH_MP COMPLEX_EMBEDDINGS_HAS_SIZE) THEN
  FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN
  REWRITE_TAC[EXISTS_UNIQUE_THM] THEN
  DISCH_THEN(X_CHOOSE_THEN `e:num->K->complex` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL [`k:K ring`; `n:num`; `w:num->K`; `e:num->K->complex`]
    NUMBER_FIELD_DISCRIMINANT_EMBEDDINGS) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL [ASM_MESON_TAC[]; DISCH_TAC] THEN
  MP_TAC(ISPECL
   [`{i:num | i < n}`; `\(i:num) (j:num). (e:num->K->complex) i (w j)`;
    `\i:num. (v:(K->complex)->complex) (e i)`] COMPLEX_MATRIX_SOLVE) THEN
  REWRITE_TAC[FINITE_NUMSEG_LT; IN_ELIM_THM] THEN
  ANTS_TAC THENL
   [DISCH_TAC THEN
    UNDISCH_TAC
     `ring_det complex_ring {i:num | i < n}
        (\i j. (e:num->K->complex) i (w j)) pow 2 =
      Cx (real_of_int (number_field_discriminant (k:K ring)))` THEN
    ASM_REWRITE_TAC[COMPLEX_RING `Cx(&0) pow 2 = Cx(&0)`; CX_INJ] THEN
    ASM_SMT_TAC[NUMBER_FIELD_DISCRIMINANT_NONZERO];
    ALL_TAC] THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `t:num->complex` THEN
  DISCH_TAC THEN X_GEN_TAC `sg:K->complex` THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `sg:K->complex`) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `m:num` STRIP_ASSUME_TAC o CONJUNCT1) THEN
  FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN ASM_SIMP_TAC[]);;

(* For every integral basis w of length n *)
let BEAL_CAL_ARCH_APPROX_EXISTS_COEFF = prove
 (`!(k:K ring) (n:num) w (v:(K->complex)->complex).
        number_field k /\
        free_basis (integer_ring,ring_of_integers k) (ring_of_int k) n w
        ==> ?a:num->real.
              !sg. sg IN complex_embeddings k
                   ==> vsum {i | i < n} (\i. Cx(a i) * sg (w i)) =
                       (v sg +
                        cnj (v (RESTRICTION (ring_carrier k) (cnj o sg)))) /
                       Cx(&2)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPEC_ALL BEAL_CAL_ARCH_APPROX_SOLVE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_TAC `t:num->complex`) THEN
  EXISTS_TAC `\i:num. Re(t i)` THEN X_GEN_TAC `sg:K->complex` THEN
  DISCH_TAC THEN
  FIRST_ASSUM(MP_TAC o SPEC
   `RESTRICTION (ring_carrier k) (cnj o (sg:K->complex))`) THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `sg:K->complex`) THEN
  ASM_SIMP_TAC[COMPLEX_EMBEDDINGS_CNJ] THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  SIMP_TAC[CNJ_VSUM; FINITE_NUMSEG_LT; GSYM VSUM_ADD; complex_div;
           GSYM VSUM_COMPLEX_RMUL] THEN
  MATCH_MP_TAC VSUM_EQ THEN REWRITE_TAC[IN_ELIM_THM] THEN
  X_GEN_TAC `i:num` THEN DISCH_TAC THEN
  SUBGOAL_THEN `(w:num->K) i IN ring_carrier k` ASSUME_TAC THENL
   [ASM_SMT_TAC[FREE_BASIS_IN_CARRIER; RING_OF_INTEGERS_SUBSET];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[RESTRICTION; o_THM; CNJ_MUL; CNJ_CNJ] THEN
  MATCH_MP_TAC(COMPLEX_FIELD
   `t + cnj t = Cx(&2) * r
    ==> r * s = (s * t + s * cnj t) * inv(Cx(&2))`) THEN
  REWRITE_TAC[COMPLEX_ADD_CNJ; CX_MUL]);;

(* A complex embedding of k is a ring homomorphism into the complex numbers  *)
let BEAL_CAL_ARCH_APPROX_EMBEDDING_HOM = prove
 (`!(k:K ring) (sg:K->complex).
        sg IN complex_embeddings k ==> ring_homomorphism (k,complex_ring) sg`,
  SIMP_TAC[complex_embeddings; IN_ELIM_THM]);;

let BEAL_CAL_ARCH_APPROX_ROUNDING = prove
 (`!k:K ring.
        number_field k
        ==> ?C. !v:(K->complex)->complex.
                  (!sg. sg IN complex_embeddings k
                        ==> v (RESTRICTION (ring_carrier k) (cnj o sg)) =
                            cnj (v sg))
                  ==> ?x. x IN ring_carrier (ring_of_integers k) /\
                          !sg. sg IN complex_embeddings k
                               ==> norm (sg x - v sg) <= C`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(X_CHOOSE_TAC `w:num->K` o MATCH_MP RING_OF_INTEGERS_FREE) THEN
  ABBREV_TAC `n = extension_degree (subfield_generated k {},k:K ring) I` THEN
  EXISTS_TAC
   `sum (complex_embeddings (k:K ring))
        (\sg. sum {i:num | i < n} (\i. norm(sg ((w:num->K) i))))` THEN
  X_GEN_TAC `v:(K->complex)->complex` THEN DISCH_TAC THEN
  MP_TAC(SPEC_ALL BEAL_CAL_ARCH_APPROX_EXISTS_COEFF) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_TAC `a:num->real`) THEN
  EXISTS_TAC
   `ring_sum (ring_of_integers k) {i:num | i < n}
      (\i. ring_mul (ring_of_integers k)
             (ring_of_int (ring_of_integers k) (int_of_real(floor(a i))))
             ((w:num->K) i))` THEN
  REWRITE_TAC[RING_SUM] THEN
  X_GEN_TAC `sg:K->complex` THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `sg:K->complex`) THEN
  ASM_SIMP_TAC[CNJ_CNJ; COMPLEX_FIELD `(z + z) / Cx(&2) = z`] THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN
  W(MP_TAC o PART_MATCH (lhand o rand) RING_SUM_RING_OF_INTEGERS o
    rand o lhand o rand o lhand o snd) THEN
  ANTS_TAC THENL
   [ASM_SMT_TAC[RING_MUL; RING_OF_INT; FREE_BASIS_IN_CARRIER];
    DISCH_THEN SUBST1_TAC] THEN
  REWRITE_TAC[RING_OF_INTEGERS] THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_CAL_ARCH_APPROX_EMBEDDING_HOM) THEN
  MP_TAC(ISPECL
   [`k:K ring`; `complex_ring`; `sg:K->complex`; `{i:num | i < n}`;
    `\i:num. ring_of_int (k:K ring) (int_of_real (floor ((a:num->real) i)))`;
    `w:num->K`] RING_HOMOMORPHISM_SUM_MUL) THEN
  ASM_SIMP_TAC[FINITE_NUMSEG_LT; IN_ELIM_THM; RING_OF_INT] THEN
  ANTS_TAC THENL
   [ASM_SMT_TAC[RING_OF_INTEGERS_SUBSET; FREE_BASIS_IN_CARRIER];
      DISCH_THEN SUBST1_TAC] THEN
  FIRST_ASSUM(fun th ->
    REWRITE_TAC[MATCH_MP RING_HOMOMORPHISM_RING_OF_INT th]) THEN
  SIMP_TAC[COMPLEX_RING_SUM; FINITE_NUMSEG_LT; COMPLEX_RING_CLAUSES;
    COMPLEX_RING_OF_INT; GSYM VSUM_SUB; REAL_OF_INT_OF_REAL; FLOOR] THEN
  TRANS_TAC REAL_LE_TRANS
   `sum {i:num | i < n} (\i. norm((sg:K->complex) ((w:num->K) i)))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC VSUM_NORM_LE THEN
    REWRITE_TAC[FINITE_NUMSEG_LT; IN_ELIM_THM] THEN
    X_GEN_TAC `i:num` THEN DISCH_TAC THEN
    REWRITE_TAC[GSYM COMPLEX_SUB_RDISTRIB; COMPLEX_NORM_MUL; GSYM CX_SUB;
                COMPLEX_NORM_CX] THEN
    MATCH_MP_TAC(REAL_ARITH
     `&0 <= y /\ x * y <= &1 * y ==> x * y <= y`) THEN
    ASM_SMT_TAC[NORM_POS_LE; REAL_LE_RMUL; FLOOR];
    ALL_TAC] THEN
  ASM_SMT_TAC[SUM_SUBSET_SIMPLE; SUM_SING; FINITE_COMPLEX_EMBEDDINGS;
    SUM_POS_LE; NORM_POS_LE]);;

let BEAL_CAL_ARCH_APPROX_APPROXIMATE = prove
 (`!(k:K ring) (v:(K->complex)->complex).
        number_field k /\
        (!sg. sg IN complex_embeddings k
              ==> v (RESTRICTION (ring_carrier k) (cnj o sg)) = cnj (v sg))
        ==> ?x:num->K.
              (!n. x n IN ring_carrier (ring_of_integers k)) /\
              !sg. sg IN complex_embeddings k
                   ==> ((\n. inv (Cx (&n)) * sg (x n)) --> v sg)
                       sequentially`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(X_CHOOSE_TAC `C:real` o
    MATCH_MP BEAL_CAL_ARCH_APPROX_ROUNDING) THEN
  SUBGOAL_THEN
   `!n:num. ?x. x IN ring_carrier (ring_of_integers k) /\
                !sg. sg IN complex_embeddings (k:K ring)
                     ==> norm (sg x - Cx(&n) * v sg) <= C`
  MP_TAC THENL
   [ASM_SIMP_TAC[CNJ_MUL; CNJ_CX];
    ALL_TAC] THEN
  REWRITE_TAC[SKOLEM_THM] THEN MATCH_MP_TAC MONO_EXISTS THEN
  X_GEN_TAC `x:num->K` THEN REWRITE_TAC[FORALL_AND_THM] THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[] THEN X_GEN_TAC `sg:K->complex` THEN DISCH_TAC THEN
  ONCE_REWRITE_TAC[LIM_NULL] THEN MATCH_MP_TAC LIM_NULL_COMPARISON THEN
  EXISTS_TAC `\n:num. C * inv(&n)` THEN
  SIMP_TAC[LIFT_CMUL; LIM_NULL_CMUL; SEQ_HARMONIC;
    EVENTUALLY_SEQUENTIALLY] THEN EXISTS_TAC `1` THEN
  X_GEN_TAC `m:num` THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `inv (Cx (&m)) * (sg:K->complex) (x m) - v sg =
    inv (Cx (&m)) * (sg (x (m:num)) - Cx(&m) * v sg)`
  SUBST1_TAC THENL
   [SUBGOAL_THEN `~(Cx(&m) = Cx(&0))` MP_TAC THENL
     [REWRITE_TAC[CX_INJ; REAL_OF_NUM_EQ] THEN ASM_ARITH_TAC;
      CONV_TAC COMPLEX_FIELD];
    ALL_TAC] THEN
  ASM_SMT_TAC[COMPLEX_NORM_MUL; COMPLEX_NORM_INV; COMPLEX_NORM_CX;
    REAL_LE_LMUL; REAL_LE_INV_EQ]);;

type_invention_error := false;;
