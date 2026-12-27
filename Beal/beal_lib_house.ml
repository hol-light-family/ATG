(* ========================================================================= *)
(* HOUSES. The house of an algebraic number x of a number field k is the     *)
(* largest absolute value of its conjugates: the maximum of norm(sg x) over  *)
(* the complex embeddings sg of k.                                           *)
(*                                                                           *)
(*   beal_house k x                    the house of x                        *)
(*   BEAL_HOUSE_NORM_LE                every conjugate is at most the house  *)
(*   BEAL_HOUSE_ATTAINED               the house is attained at an embedding *)
(*   BEAL_HOUSE_LE                     the house is at most b iff every      *)
(*                                     conjugate is                          *)
(*   BEAL_HOUSE_NONNEG                 the house is not negative             *)
(*   BEAL_HOUSE_INTEGRAL_BASIS         an integral basis indexed by the      *)
(*                                     embeddings                            *)
(*   BEAL_HOUSE_BASIS_REPR_NORM_LE_CONST_MUL_HOUSE                           *)
(*                                     the coordinates of an integer in an   *)
(*                                     integral basis are bounded by a       *)
(*                                     constant times its house              *)
(*   BEAL_HOUSE_EXISTS_CONJUGATE_ONE_LE_NORM                                 *)
(*                                     a nonzero integer has a conjugate of  *)
(*                                     absolute value at least 1             *)
(*                                                                           *)
(* Encoding (those of Beal/beal_residue.ml, Beal/beal_residue_norm.ml).      *)
(* - The field is k:K ring with number_field k; its embeddings are the       *)
(*   finite set complex_embeddings k (ANT/complex_embeddings.ml: the ring    *)
(*   homomorphisms from k to complex_ring, EXTENSIONAL on the carrier), of   *)
(*   CARD the degree (COMPLEX_EMBEDDINGS_HAS_SIZE).                          *)
(* - An integral basis is d:num, w:num->K with                               *)
(*   free_basis (integer_ring,ring_of_integers k) (ring_of_int k) d w, its   *)
(*   coordinates are basis_coordinates ... d w x i : int. A basis indexed by *)
(*   the embeddings is a basis with d = CARD(complex_embeddings k)           *)
(*   (BEAL_HOUSE_INTEGRAL_BASIS: one exists).                                *)
(* - The house is the sup of a finite nonempty set when k is a number field; *)
(*   it is 0 when k has no embedding, and unspecified when the set of the    *)
(*   norm(sg x) is infinite. Every statement has number_field k.             *)
(* - BEAL_HOUSE_BASIS_REPR_NORM_LE_CONST_MUL_HOUSE is stated for EVERY       *)
(*   integral basis, with an existential constant c >= 0.                    *)
(* Proofs. The basis bound inverts the matrix of the embeddings of the       *)
(* basis, with the steps of the proof of TR_TENSOR_DUAL_ANNIHILATE_ATOM in   *)
(* Tensor/tr_tensor_dual_separation.ml: enumerate the embeddings e l, l < d  *)
(* (COMPLEX_EMBEDDINGS_HAS_SIZE, HAS_SIZE_INDEX; d is the degree by          *)
(* RING_OF_INTEGERS_FREE_BASIS_FIELD); the determinant of (e l (w j)) is     *)
(* nonzero (NUMBER_FIELD_DISCRIMINANT_EMBEDDINGS,                            *)
(* NUMBER_FIELD_DISCRIMINANT_NONZERO); COMPLEX_MATRIX_SOLVE gives the        *)
(* inverse matrix A; the coordinate j of x is the sum over l of              *)
(* A j l * e l x, so its absolute value is at most (the sum of the           *)
(* norm(A j l)) * house x; c is the sum of all norm(A j l).                  *)
(* BEAL_HOUSE_EXISTS_CONJUGATE_ONE_LE_NORM is from                           *)
(* RING_OF_INTEGERS_NORM_PRODUCT_GE_1.                                       *)
(* Inputs: ANT/complex_embeddings.ml, ANT/infinite_places.ml                 *)
(* (RING_OF_INTEGERS_NORM_PRODUCT_GE_1), ANT/ring_of_integers.ml             *)
(* (RING_OF_INTEGERS_FREE), Library/ring_det.ml.                             *)
(* Used in Beal/beal_sector_tap_sweep_basis.ml (the basis bound,             *)
(* BEAL_HOUSE_LE, BEAL_HOUSE_NONNEG, BEAL_HOUSE_INTEGRAL_BASIS) and          *)
(* Beal/beal_sector_tap_sweep_recover.ml                                     *)
(* (BEAL_HOUSE_EXISTS_CONJUGATE_ONE_LE_NORM, with COMPLEX_EMBEDDINGS_CNJ of  *)
(* ANT/infinite_places.ml for the conjugate embedding).                      *)
(* Arithmetic priority: real.                                                *)
(* ========================================================================= *)
(* Pruned for this repository: 8 of the 9 theorems of this file are kept.    *)

type_invention_error := false;;
needs "Beal/pbeal_prelude.ml";;
needs "Beal/beal_prelude.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* The house.                                                                *)
(* ------------------------------------------------------------------------- *)

let beal_house = new_definition
 `beal_house (k:K ring) (x:K) =
    if complex_embeddings k = {} then &0
    else sup (IMAGE (\sg. norm(sg x)) (complex_embeddings k))`;;

(* every conjugate is at most the house *)
let BEAL_HOUSE_NORM_LE = prove
 (`!(k:K ring) sg x.
        number_field k /\ sg IN complex_embeddings k
        ==> norm(sg x) <= beal_house k x`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[beal_house] THEN
  COND_CASES_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
  MP_TAC(ISPEC `IMAGE (\sg:K->complex. norm(sg (x:K))) (complex_embeddings k)`
    SUP_FINITE) THEN
  ASM_SIMP_TAC[FINITE_IMAGE; FINITE_COMPLEX_EMBEDDINGS; IMAGE_EQ_EMPTY;
    FORALL_IN_IMAGE]);;

(* the house is attained at an embedding *)
let BEAL_HOUSE_ATTAINED = prove
 (`!(k:K ring) x.
        number_field k
        ==> ?sg. sg IN complex_embeddings k /\ beal_house k x = norm(sg x)`,
  ASM_SMT_TAC[beal_house; COMPLEX_EMBEDDINGS_NONEMPTY; SUP_FINITE; FINITE_IMAGE;
    FINITE_COMPLEX_EMBEDDINGS; IMAGE_EQ_EMPTY; IN_IMAGE]);;

(* the house is at most b iff every conjugate is *)
let BEAL_HOUSE_LE = prove
 (`!(k:K ring) x b.
        number_field k
        ==> (beal_house k x <= b <=>
             !sg. sg IN complex_embeddings k ==> norm(sg x) <= b)`,
  ASM_SIMP_TAC[beal_house; COMPLEX_EMBEDDINGS_NONEMPTY; REAL_SUP_LE_FINITE;
    FINITE_IMAGE; FINITE_COMPLEX_EMBEDDINGS; IMAGE_EQ_EMPTY; FORALL_IN_IMAGE]);;

let BEAL_HOUSE_NONNEG = prove
 (`!(k:K ring) x. number_field k ==> &0 <= beal_house k x`,
  ASM_SMT_TAC[BEAL_HOUSE_ATTAINED; NORM_POS_LE]);;

(* ------------------------------------------------------------------------- *)
(* Integral bases and the house.                                             *)
(* ------------------------------------------------------------------------- *)

(* an integral basis indexed by the embeddings *)
let BEAL_HOUSE_INTEGRAL_BASIS = prove
 (`!(k:K ring).
        number_field k
        ==> ?w. free_basis (integer_ring,ring_of_integers k) (ring_of_int k)
                  (CARD(complex_embeddings k)) w`,
  ASM_SMT_TAC[COMPLEX_EMBEDDINGS_HAS_SIZE; HAS_SIZE; RING_OF_INTEGERS_FREE]);;

(* the coordinates of an integer in an integral basis are bounded by a       *)
(* constant times its house                                                  *)
let BEAL_HOUSE_BASIS_REPR_NORM_LE_CONST_MUL_HOUSE = prove
 (`!(k:K ring) d w.
        number_field k /\
        free_basis (integer_ring,ring_of_integers k) (ring_of_int k) d w
        ==> ?c. &0 <= c /\
                !x i. x IN ring_carrier(ring_of_integers k) /\ i < d
                      ==> abs(real_of_int
                               (basis_coordinates
                                  (integer_ring,ring_of_integers k)
                                  (ring_of_int k) d w x i))
                          <= c * beal_house k x`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`k:K ring`; `d:num`; `w:num->K`]
    RING_OF_INTEGERS_FREE_BASIS_FIELD) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o SYM o CONJUNCT1) THEN
  MP_TAC(ISPEC `k:K ring` COMPLEX_EMBEDDINGS_HAS_SIZE) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o MATCH_MP HAS_SIZE_INDEX) THEN
  DISCH_THEN(X_CHOOSE_THEN `e:num->K->complex`
    (CONJUNCTS_THEN2 (LABEL_TAC "eemb") (LABEL_TAC "eonto"))) THEN
  SUBGOAL_THEN
   `!i j. i < d /\ j < d /\ (e:num->K->complex) i = e j ==> i = j`
  (LABEL_TAC "einj") THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!l. l < d ==> ring_homomorphism (ring_of_integers k,complex_ring)
                    ((e:num->K->complex) l)`
  (LABEL_TAC "ehomO") THENL
   [REPEAT STRIP_TAC THEN REWRITE_TAC[ring_of_integers] THEN
    MATCH_MP_TAC RING_HOMOMORPHISM_FROM_SUBRING_GENERATED THEN
    USE_THEN "eemb" (MP_TAC o C MP (ASSUME `(l:num) < d`) o SPEC `l:num`) THEN
    SIMP_TAC[complex_embeddings; IN_ELIM_THM];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `?A:num->num->complex.
      !j j'. j < d /\ j' < d
             ==> vsum {l | l < d}
                   (\l. (e:num->K->complex) l ((w:num->K) j') * A j l) =
                 (if j' = j then Cx(&1) else Cx(&0))`
  (X_CHOOSE_THEN `A:num->num->complex` (LABEL_TAC "inv")) THENL
   [REWRITE_TAC[GSYM SKOLEM_THM] THEN X_GEN_TAC `j:num` THEN
    MP_TAC(ISPECL [`{l:num | l < d}`;
                   `\j' l. (e:num->K->complex) l ((w:num->K) j')`;
                   `\j':num. if j' = j then Cx(&1) else Cx(&0)`]
      COMPLEX_MATRIX_SOLVE) THEN
    REWRITE_TAC[FINITE_NUMSEG_LT; IN_ELIM_THM] THEN
    ANTS_TAC THENL
     [ASM_SMT_TAC[RING_DET_TRANSP; FINITE_NUMSEG_LT;
        NUMBER_FIELD_DISCRIMINANT_EMBEDDINGS; NUMBER_FIELD_DISCRIMINANT_NONZERO;
        COMPLEX_POW_2; COMPLEX_MUL_LZERO; CX_INJ];
      MATCH_MP_TAC MONO_EXISTS THEN SIMP_TAC[]];
    ALL_TAC] THEN
  EXISTS_TAC
   `sum {j | j < d}
        (\j. sum {l | l < d} (\l. norm((A:num->num->complex) j l)))` THEN
  CONJ_TAC THENL
   [ASM_SMT_TAC[SUM_POS_LE; NORM_POS_LE];
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`x:K`; `j:num`] THEN STRIP_TAC THEN
  ABBREV_TAC
   `c = basis_coordinates (integer_ring,ring_of_integers (k:K ring))
          (ring_of_int k) d w x` THEN
  SUBGOAL_THEN
   `!l. l < d
        ==> (e:num->K->complex) l x =
            vsum {j' | j' < d}
                 (\j'. Cx(real_of_int((c:num->int) j')) * e l ((w:num->K) j'))`
  (LABEL_TAC "ex") THENL
   [REPEAT STRIP_TAC THEN
      MP_TAC(ISPECL
       [`ring_of_int (k:K ring)`; `integer_ring`; `ring_of_integers (k:K ring)`;
        `d:num`; `w:num->K`; `x:K`] BASIS_COORDINATES_EXPAND) THEN
      ASM_REWRITE_TAC[] THEN
  DISCH_THEN(fun th -> GEN_REWRITE_TAC (LAND_CONV o RAND_CONV) [SYM th]) THEN
    ONCE_REWRITE_TAC[GSYM(el 8 (CONJUNCTS RING_OF_INTEGERS))] THEN
    MP_TAC(BETA_RULE(ISPECL
     [`ring_of_integers (k:K ring)`; `complex_ring`;
      `(e:num->K->complex) l`; `{j:num | j < d}`;
      `\j. ring_of_int (ring_of_integers (k:K ring)) ((c:num->int) j)`;
      `w:num->K`] RING_HOMOMORPHISM_SUM_MUL)) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[FINITE_NUMSEG_LT; IN_ELIM_THM; RING_OF_INT] THEN
      FIRST_ASSUM(ACCEPT_TAC o MATCH_MP FREE_BASIS_IN_CARRIER);
      DISCH_THEN SUBST1_TAC] THEN
    SIMP_TAC[COMPLEX_RING_SUM; FINITE_NUMSEG_LT; COMPLEX_RING_CLAUSES] THEN
    ASM_SMT_TAC[VSUM_EQ; RING_HOMOMORPHISM_RING_OF_INT; COMPLEX_RING_OF_INT];
    ALL_TAC] THEN
  REWRITE_TAC[GSYM COMPLEX_NORM_CX] THEN
  SUBGOAL_THEN
   `Cx(real_of_int((c:num->int) j)) =
    vsum {l | l < d} (\l. (A:num->num->complex) j l * (e:num->K->complex) l x)`
  SUBST1_TAC THENL
   [CONV_TAC SYM_CONV THEN
    TRANS_TAC EQ_TRANS
     `vsum {l | l < d} (\l. vsum {j' | j' < d}
        (\j'. (A:num->num->complex) j l *
              (Cx(real_of_int((c:num->int) j')) *
               (e:num->K->complex) l ((w:num->K) j'))))` THEN
    CONJ_TAC THENL
     [ASM_SMT_TAC[VSUM_EQ; VSUM_COMPLEX_LMUL; FINITE_NUMSEG_LT];
      ALL_TAC] THEN
    W(MP_TAC o PART_MATCH (lhand o rand) VSUM_SWAP o lhand o snd) THEN
    REWRITE_TAC[FINITE_NUMSEG_LT] THEN DISCH_THEN SUBST1_TAC THEN
    TRANS_TAC EQ_TRANS
     `vsum {j' | j' < d}
        (\j'. if j' = j then Cx(real_of_int((c:num->int) j)) else vec 0)` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC VSUM_EQ THEN REWRITE_TAC[IN_ELIM_THM] THEN
      X_GEN_TAC `j':num` THEN DISCH_TAC THEN
      TRANS_TAC EQ_TRANS
       `Cx(real_of_int((c:num->int) j')) *
        vsum {l | l < d} (\l. (e:num->K->complex) l ((w:num->K) j') *
                              (A:num->num->complex) j l)` THEN
      CONJ_TAC THENL
       [SIMP_TAC[GSYM VSUM_COMPLEX_LMUL; FINITE_NUMSEG_LT] THEN
        MATCH_MP_TAC VSUM_EQ THEN REPEAT STRIP_TAC THEN BETA_TAC THEN
        CONV_TAC COMPLEX_RING;
        ASM_SMT_TAC[COMPLEX_MUL_RID; COMPLEX_MUL_RZERO; COMPLEX_VEC_0]];
      ASM_REWRITE_TAC[VSUM_DELTA; IN_ELIM_THM]];
    ALL_TAC] THEN
  TRANS_TAC REAL_LE_TRANS
   `sum {l | l < d}
        (\l. norm((A:num->num->complex) j l) * beal_house (k:K ring) x)` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC VSUM_NORM_LE THEN REWRITE_TAC[FINITE_NUMSEG_LT; IN_ELIM_THM] THEN
    ASM_SMT_TAC[COMPLEX_NORM_MUL; REAL_LE_LMUL; NORM_POS_LE; BEAL_HOUSE_NORM_LE];
    REWRITE_TAC[SUM_RMUL] THEN MATCH_MP_TAC REAL_LE_RMUL THEN
    ASM_SIMP_TAC[BEAL_HOUSE_NONNEG] THEN
    MP_TAC(ISPECL
     [`{j:num}`; `{j:num | j < d}`;
      `\j. sum {l | l < d} (\l. norm((A:num->num->complex) j l))`]
     SUM_SUBSET_SIMPLE) THEN
    REWRITE_TAC[FINITE_NUMSEG_LT; SUM_SING; SING_SUBSET; IN_ELIM_THM] THEN
    DISCH_THEN MATCH_MP_TAC THEN ASM_SMT_TAC[SUM_POS_LE; NORM_POS_LE]]);;

(* ------------------------------------------------------------------------- *)
(* A nonzero integer has a conjugate of absolute value at least 1.           *)
(* ------------------------------------------------------------------------- *)

let BEAL_HOUSE_EXISTS_CONJUGATE_ONE_LE_NORM = prove
 (`!(k:K ring) x.
        number_field k /\ x IN ring_carrier(ring_of_integers k) /\
        ~(x = ring_0 k)
        ==> ?sg. sg IN complex_embeddings k /\ &1 <= norm(sg x)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPEC_ALL BEAL_HOUSE_ATTAINED) THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC MONO_EXISTS THEN
  X_GEN_TAC `sg:K->complex` THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[GSYM REAL_NOT_LT] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`k:K ring`; `x:K`] RING_OF_INTEGERS_NORM_PRODUCT_GE_1) THEN
  ASM_REWRITE_TAC[REAL_NOT_LE] THEN
  TRANS_TAC REAL_LET_TRANS `product (complex_embeddings (k:K ring)) (\g.
    norm((sg:K->complex) x))` THEN
  ASM_SMT_TAC[PRODUCT_LE; FINITE_COMPLEX_EMBEDDINGS; NORM_POS_LE;
    BEAL_HOUSE_NORM_LE; PRODUCT_CONST; REAL_POW_1_LT; CARD_EQ_0]);;

type_invention_error := false;;
