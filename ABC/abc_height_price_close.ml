(* ========================================================================= *)
(* The price input over every number field. Embed the field into C and       *)
(* adjoin i; the construction of the ERH proof                               *)
(* (RH_PRICE_HEIGHT_EXISTS_OF_HEIGHT_OBSTRUCTION) gives, over that subfield  *)
(* of C, a cold price with the purely archimedean obstruction                *)
(* (rh_price_height_arch_only) and the TP upper bound                        *)
(* (rh_cold_price_tp_upper), hence (by thermalization,                       *)
(* RH_ENVELOPE_THERMALIZE) the product formula at the identity; restrict it  *)
(* to the field: the restriction keeps rh_price_height_arch_only (hence the  *)
(* menu bound, ABC_HEIGHT_PRICE_MENU) and the product formula (by descent    *)
(* from the subfield).                                                       *)
(*                                                                           *)
(*   ABC_HEIGHT_PRICE_EXISTS_PRICE      every number field has the price     *)
(*                                      input                                *)
(*                                                                           *)
(* Encoding (that of ABC/abc_height_price_spec.ml).                          *)
(* - The theorem is polymorphic: for every type A and every number field     *)
(*   k:A ring, abc_height_price_has_price k.                                 *)
(* - Lemmas: ABC_HEIGHT_PRICE_ARCH_RESTRICT and                              *)
(*   ABC_HEIGHT_PRICE_PF_RESTRICT, the two restrictions (with                *)
(*   ABC_HEIGHT_PRICE_TPOW_HOM_LEMMA, powers along an embedding). The        *)
(*   embedding of the field into C is the isomorphism onto a number field    *)
(*   inside C of ABC_HEIGHT_PRICE_COMPLEX_MODEL_LEMMA (a copy of             *)
(*   ERH_NUMBER_FIELD_COMPLEX_MODEL of RH/erh_transfer.ml, to avoid that     *)
(*   file's dependencies), the field with i adjoined is a number field       *)
(*   subfield_generated complex_ring S0 for a descent stage S0 containing    *)
(*   ii (RH_PRICE_DESCENT_GROWS, RH_PRICE_DESCENT_STAGE_FIELD), and the      *)
(*   restriction of H along i is rh_price_restrict H i of                    *)
(*   Tensor/rh_price_restrict.ml.                                            *)
(* Arithmetic priority: real.                                                *)
(* ========================================================================= *)

type_invention_error := false;;
needs "ABC/abc_height_price_spec.ml";;
needs "ABC/abc_height_price_menu.ml";;
needs "Tensor/rh_price_height_profile.ml";;
needs "Tensor/rh_price_height_obstruction.ml";;
needs "Tensor/rh_price_tensor_height.ml";;
needs "Tensor/rh_price_envelope_close.ml";;
needs "Tensor/rh_price_descent.ml";;
needs "Tensor/rh_price_restrict.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* The price input over every number field.                                  *)
(* ------------------------------------------------------------------------- *)

(* ------------------------------------------------------------------------- *)
(* Internal lemmas: powers along field embeddings, restriction of the        *)
(* archimedean obstruction and of the product formula, and a model of a      *)
(* number field inside C.                                                    *)
(* ------------------------------------------------------------------------- *)

let ABC_HEIGHT_PRICE_TPOW_HOM_LEMMA = prove
 (`!(k:B ring) (l:A ring) (f:B->A) (TT:idx->B) X n x.
        ring_homomorphism(k,l) f /\ (!y. y IN X ==> TT y IN ring_carrier k) /\
        x IN ixpow X n
        ==> tr_tensor_tpow l (\y. f (TT y)) n x = f (tr_tensor_tpow k TT n x)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[TR_TENSOR_TPOW_APPLY] THEN
  MP_TAC(ISPECL
   [`\m:num. (TT:idx->B) (ixapp {i:num | i < n} x m)`; `{i:num | i < n}`]
   (MATCH_MP RING_HOMOMORPHISM_PRODUCT
     (ASSUME `ring_homomorphism(k:B ring,l:A ring) (f:B->A)`))) THEN
  ASM_SIMP_TAC[FINITE_NUMSEG_LT; IN_ELIM_THM; o_DEF; RH_PRICE_HEIGHT_IXAPP_LEMMA]);;

let ABC_HEIGHT_PRICE_ARCH_RESTRICT = prove
 (`!(k:B ring) (l:A ring) (i:B->A) (H:plane_price).
        number_field k /\ number_field l /\ ring_homomorphism (k,l) i /\
        rh_price_height_arch_only l H
        ==> rh_price_height_arch_only k (rh_price_restrict H i)`,
  (REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:B ring`; `l:A ring`; `i:B->A`]
         RH_PRICE_RESTRICT_INJ_LEMMA) THEN
  ASM_SIMP_TAC[NUMBER_FIELD_IMP_FIELD] THEN STRIP_TAC THEN
  REWRITE_TAC[rh_price_height_arch_only] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[RH_COLD_PRICE_RESTRICT_VAL; RH_COLD_PRICE_RESTRICT_REAL] THEN
  DISCH_TAC THEN
  SUBGOAL_THEN
   `!x. x IN tr_tensor_layout_fmt (L:(real^2)layout)
        ==> (TT:idx->B) x IN ring_carrier k`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[RING_OF_INTEGERS_SUBSET]; ALL_TAC] THEN
  UNDISCH_TAC `rh_price_height_arch_only (l:A ring) H` THEN
  REWRITE_TAC[rh_price_height_arch_only] THEN
  DISCH_THEN(MP_TAC o BETA_RULE o
    SPECL [`L:(real^2)layout`; `\x. (i:B->A) ((TT:idx->B) x)`]) THEN
  ANTS_TAC THENL
   [ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER; RING_HOMOMORPHISM_RING_OF_INTEGERS];
    REWRITE_TAC[]]) THEN
  (X_GEN_TAC `n:num` THEN
  FIRST_X_ASSUM(X_CHOOSE_THEN `E:idx->B` (X_CHOOSE_THEN `Z:idx->B`
    STRIP_ASSUME_TAC) o SPEC `n:num`) THEN
  MAP_EVERY EXISTS_TAC
   [`\x. (i:B->A) ((E:idx->B) x)`; `\x. (i:B->A) ((Z:idx->B) x)`] THEN
  ASM_SIMP_TAC[TR_TENSOR_LAYOUT_REL_POW] THEN
  REPEAT CONJ_TAC) THENL
   [X_GEN_TAC `y:idx` THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`k:B ring`; `l:A ring`; `i:B->A`; `TT:idx->B`;
                 `tr_tensor_layout_fmt (L:(real^2)layout)`; `n:num`; `y:idx`]
         ABC_HEIGHT_PRICE_TPOW_HOM_LEMMA) THEN
  ASM_SMT_TAC[TR_TENSOR_LAYOUT_REL_POW; RING_HOMOMORPHISM_ADD];
    X_GEN_TAC `w:A->real` THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`k:B ring`; `l:A ring`; `i:B->A`; `INL w:(A->real)+(A->bool)`]
         TR_ARITH_PLACE_COMAP_IN) THEN
  ASM_REWRITE_TAC[tr_arith_place_comap; ABC_HEIGHT_PRICE_PLACE_LEMMA] THEN
  DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC
    `\x. if x IN ring_carrier k then (w:A->real) ((i:B->A) x)
         else norm(ARB:complex)`) THEN
  ASM_REWRITE_TAC[TR_TENSOR_LAYOUT_REL_POW] THEN
  MATCH_MP_TAC(REAL_ARITH `a = b ==> a <= c ==> b <= c`) THEN
  REWRITE_TAC[rh_price_arch_eu] THEN ASM_SMT_TAC[SUM_EQ; TR_TENSOR_LAYOUT_REL_POW]]);;

let ABC_HEIGHT_PRICE_PF_RESTRICT = prove
 (`!(k:B ring) (l:A ring) (i:B->A) (H:plane_price).
        number_field k /\ number_field l /\ ring_homomorphism (k,l) i /\
        rh_cold_price_product_formula_at l H l (\x. x)
        ==> rh_cold_price_product_formula_at k (rh_price_restrict H i) k
              (\x. x)`,
  (REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[rh_cold_price_product_formula_at] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`l:A ring`; `H:plane_price`;
                 `l:A ring`; `\x:A. x`; `k:B ring`; `i:B->A`;
                 `L:(real^2)layout`; `TT:idx->B`; `s:(B->bool)->bool`; `t:real`]
         RH_PRICE_DESCENT_FROM_SUBFIELD) THEN
  ASM_REWRITE_TAC[]) THEN
  (ANTS_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `w:(B->bool)->A->bool`
   (X_CHOOSE_THEN `av:(B->bool)->A->real`
     (X_CHOOSE_THEN `price:(B->bool)->plane_price` STRIP_ASSUME_TAC))) THEN
  MAP_EVERY EXISTS_TAC
   [`\P:B->bool. \x:B. (av:(B->bool)->A->real) P ((i:B->A) x)`;
    `\P:B->bool. rh_price_restrict
                   ((price:(B->bool)->plane_price) P)
                   (i:B->A)`] THEN
  REWRITE_TAC[RH_COLD_PRICE_RESTRICT_REAL] THEN
  CONJ_TAC THENL [ALL_TAC; ASM_REWRITE_TAC[]]) THEN
  ASM_SMT_TAC[rh_cold_price_sample; rh_plane_price; RH_COLD_PRICE_RESTRICT_VAL;
    RH_PRICE_RESTRICT; NUMBER_FIELD_IMP_FIELD; RH_PRICE_RESTRICT_INJ_LEMMA]);;

let ABC_HEIGHT_PRICE_COMPLEX_MODEL_LEMMA = prove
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

let ABC_HEIGHT_PRICE_EXISTS_PRICE = prove
 (`!k:A ring. number_field k ==> abc_height_price_has_price k`,
  (REPEAT STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP ABC_HEIGHT_PRICE_COMPLEX_MODEL_LEMMA) THEN
  DISCH_THEN(X_CHOOSE_THEN `K:complex->bool`
    (X_CHOOSE_THEN `f:A->complex` STRIP_ASSUME_TAC)) THEN
  MP_TAC(ISPECL [`K:complex->bool`; `K:complex->bool`; `\x:complex. x`]
         RH_PRICE_DESCENT_GROWS) THEN
  ASM_SIMP_TAC[] THEN
  ANTS_TAC THENL
   [ASM_SMT_TAC[NUMBER_FIELD_SUBSET_ALGEBRAIC_NUMBERS;
      SUBFIELD_GENERATED_INC_GEN; COMPLEX_RING_CLAUSES; RH_PRICE_DESCENT_INCLUSION];
    ALL_TAC]) THEN
  (REWRITE_TAC[RH_PRICE_DESCENT_EVENTUALLY; IMAGE_ID] THEN
  DISCH_THEN(X_CHOOSE_THEN `S0:complex->bool` STRIP_ASSUME_TAC) THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `S0:complex->bool`) THEN
  ASM_REWRITE_TAC[SUBSET_REFL] THEN STRIP_TAC THEN
  MP_TAC(SPEC `S0:complex->bool` RH_PRICE_DESCENT_STAGE_FIELD) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  UNDISCH_TAC `ring_carrier (subfield_generated complex_ring K) SUBSET
               ring_carrier (rh_price_descent_field S0)` THEN
  ASM_REWRITE_TAC[rh_price_descent_field] THEN DISCH_TAC) THEN
  (SUBGOAL_THEN
   `ring_homomorphism (k,subfield_generated complex_ring S0) (f:A->complex)`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `subfield_generated complex_ring K`;
                   `subfield_generated complex_ring S0`; `f:A->complex`;
                   `\z:complex. z`] RING_HOMOMORPHISM_COMPOSE) THEN
    ASM_SMT_TAC[RH_PRICE_DESCENT_INCLUSION; RING_ISOMORPHISM_IMP_HOMOMORPHISM;
      FUN_EQ_THM; o_THM];
    ALL_TAC] THEN
  MP_TAC(SPEC `S0:complex->bool` RH_PRICE_HEIGHT_EXISTS_OF_HEIGHT_OBSTRUCTION) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `H:(real^2)layout->(idx->complex)->real option`
    STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL [`S0:complex->bool`; `H:(real^2)layout->(idx->complex)->real option`]
         RH_ENVELOPE_THERMALIZE) THEN
  ASM_SIMP_TAC[RH_PRICE_HEIGHT_ARCH_ONLY_HEIGHT] THEN DISCH_TAC THEN
  REWRITE_TAC[abc_height_price_has_price] THEN
  EXISTS_TAC `rh_price_restrict (H:(real^2)layout->(idx->complex)->real option)
                                (f:A->complex)` THEN
  REPEAT CONJ_TAC THENL
   [ASM_SIMP_TAC[RH_COLD_PRICE_RESTRICT; NUMBER_FIELD_IMP_FIELD];
    ASM_SMT_TAC[ABC_HEIGHT_PRICE_MENU; RH_COLD_PRICE_RESTRICT; NUMBER_FIELD_IMP_FIELD;
      ABC_HEIGHT_PRICE_ARCH_RESTRICT];
    ASM_SIMP_TAC[ABC_HEIGHT_PRICE_PF_RESTRICT]]));;
