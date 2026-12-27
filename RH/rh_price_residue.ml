(* ========================================================================= *)
(* The reduction inequality from the product formula                         *)
(* (RH_COLD_PRICE_PRODUCT_FORMULA_AT_EXISTS_REDUCTION). If a cold price H on *)
(* A has the product formula property for a number field K embedded by i,    *)
(* then for every surjective homomorphism rho from the integers of K onto a  *)
(* field F there is a cold price J on F with J (rho o T) <= H (i o T) for    *)
(* all integral tensors T (only the existence of a thermal sample at the     *)
(* place ker rho is used, then RH_PRICE_EXISTS_RESIDUE of                    *)
(* RH/rh_price_tangent.ml).                                                  *)
(*                                                                           *)
(* Encoding (conventions of Tensor/rh_price_product_formula.ml and           *)
(* Tensor/rh_price_sampling.ml).                                             *)
(* - The field A of the cold price is a ring a:A ring, with rh_cold_price a  *)
(*   H; the number field K is a ring k:B ring with number_field k, embedded  *)
(*   by i:B->A with ring_homomorphism (k,a) i; the product formula property  *)
(*   is rh_cold_price_product_formula_at a H k i.                            *)
(* - The integers of K are ring_of_integers k (a subring of k on the same    *)
(*   type); rho is rho:B->C with                                             *)
(*   ring_homomorphism (ring_of_integers k,f) rho, for f:C ring with         *)
(*   field f; that rho is surjective is                                      *)
(*   IMAGE rho (ring_carrier (ring_of_integers k)) = ring_carrier f. The     *)
(*   cold price J on F is rh_cold_price f J.                                 *)
(* - The integral tensors are tensors TT with values in                      *)
(*   ring_carrier (ring_of_integers k) on the format; rho o T and i o T are  *)
(*   \x. rho (TT x) and \x. i (TT x). For K = Q and F = Z/p (the use in      *)
(*   RH/rh_activation_theorem.ml) take f = integer_mod_ring p with p prime.  *)
(* Arithmetic priority: real.                                                *)
(* ========================================================================= *)

type_invention_error := false;;
needs "Tensor/rh_price_product_formula.ml";;
needs "Tensor/rh_price_sampling.ml";;
needs "RH/rh_price_tangent.ml";;
needs "Tensor/tr_arith_place_value.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

let RH_PRICE_RESIDUE_KERNEL_PLACE = prove
 (`!(k:B ring) (f:C ring) (rho:B->C).
        number_field k /\ field f /\
        ring_homomorphism (ring_of_integers k,f) rho /\
        IMAGE rho (ring_carrier (ring_of_integers k)) = ring_carrier f
        ==> ring_kernel (ring_of_integers k,f) rho IN tr_arith_fin_place k`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[tr_arith_fin_place; IN_ELIM_THM] THEN
  CONJ_TAC THENL
   [ASM_SMT_TAC[MAXIMAL_IMP_PRIME_IDEAL; MAXIMAL_IDEAL_EPIMORPHISM_KERNEL;
     ring_epimorphism];
    DISCH_TAC] THEN
  ABBREV_TAC `two = ring_of_num (k:B ring) 2` THEN
  SUBGOAL_THEN `(two:B) IN ring_carrier (ring_of_integers k)` ASSUME_TAC THENL
   [ASM_SMT_TAC[RING_OF_NUM; RING_OF_INTEGERS];
    ALL_TAC] THEN
  SUBGOAL_THEN `!g. g IN complex_embeddings (k:B ring) ==> norm(g (two:B)) = &2`
  ASSUME_TAC THENL
   [EXPAND_TAC "two" THEN SIMP_TAC[COMPLEX_EMBEDDINGS_NORM_RING_OF_NUM];
    ALL_TAC] THEN
  SUBGOAL_THEN `~((rho:B->C) two = ring_0 f)` ASSUME_TAC THENL
   [DISCH_TAC THEN
    SUBGOAL_THEN `(two:B) = ring_0 k` ASSUME_TAC THENL
     [SUBGOAL_THEN `(two:B) IN ring_kernel (ring_of_integers k,(f:C ring)) (rho:B->C)`
      MP_TAC THENL
       [REWRITE_TAC[ring_kernel; IN_ELIM_THM] THEN ASM_REWRITE_TAC[];
        ASM_SIMP_TAC[IN_SING]];
      ALL_TAC] THEN
    MP_TAC(ISPEC `k:B ring` COMPLEX_EMBEDDINGS_NONEMPTY) THEN
    ASM_REWRITE_TAC[GSYM MEMBER_NOT_EMPTY] THEN
    DISCH_THEN(X_CHOOSE_TAC `g:B->complex`) THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `g:B->complex`) THEN ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC `(g:B->complex) IN complex_embeddings k` THEN
    REWRITE_TAC[complex_embeddings; IN_ELIM_THM] THEN ASM_SMT_TAC[RING_HOMOMORPHISM_0;
      COMPLEX_RING_CLAUSES; COMPLEX_NORM_0];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_unit (ring_of_integers (k:B ring)) (two:B)` MP_TAC THENL
   [MP_TAC(ISPECL [`f:C ring`; `(rho:B->C) two`] FIELD_UNIT) THEN
    ASM_SIMP_TAC[RING_HOMOMORPHISM_IN_CARRIER] THEN DISCH_TAC THEN
    SUBGOAL_THEN `ring_inv f ((rho:B->C) two) IN ring_carrier f` MP_TAC THENL
     [ASM_SIMP_TAC[RING_INV; RING_HOMOMORPHISM_IN_CARRIER]; ALL_TAC] THEN
    FIRST_ASSUM(fun th -> GEN_REWRITE_TAC (LAND_CONV o RAND_CONV) [SYM th]) THEN
    REWRITE_TAC[IN_IMAGE] THEN DISCH_THEN(X_CHOOSE_THEN `y:B`
      (CONJUNCTS_THEN2 (ASSUME_TAC o SYM) ASSUME_TAC)) THEN
    ASM_REWRITE_TAC[ring_unit] THEN EXISTS_TAC `y:B` THEN
    ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN
     `ring_sub (ring_of_integers k) (ring_mul (ring_of_integers k) two y)
               (ring_1 (ring_of_integers k)) IN
      ring_kernel (ring_of_integers (k:B ring),(f:C ring)) rho`
    MP_TAC THENL
     [REWRITE_TAC[ring_kernel; IN_ELIM_THM] THEN
      ASM_SMT_TAC[RING_SUB; RING_MUL; RING_1; RING_HOMOMORPHISM_SUB;
        RING_HOMOMORPHISM_MUL; RING_HOMOMORPHISM_1; RING_MUL_RINV; RING_SUB_REFL];
      ASM_SMT_TAC[RING_OF_INTEGERS; RING_SUB_EQ_0; RING_MUL; RING_1]];
    ALL_TAC] THEN
  ASM_SMT_TAC[RING_OF_INTEGERS_UNIT_NORM_PRODUCT; PRODUCT_EQ; PRODUCT_CONST;
    FINITE_COMPLEX_EMBEDDINGS; REAL_POW_EQ_1; CARD_EQ_0;
    COMPLEX_EMBEDDINGS_NONEMPTY]);;

let RH_COLD_PRICE_PRODUCT_FORMULA_AT_EXISTS_REDUCTION = prove
 (`!(a:A ring) (H:plane_price) (k:B ring)
    (i:B->A) (f:C ring) (rho:B->C).
        rh_cold_price a H /\ number_field k /\ ring_homomorphism (k,a) i /\
        rh_cold_price_product_formula_at a H k i /\
        field f /\ ring_homomorphism (ring_of_integers k,f) rho /\
        IMAGE rho (ring_carrier (ring_of_integers k)) = ring_carrier f
        ==> ?J. rh_cold_price f J /\
                !L TT. (!x. x IN tr_tensor_layout_fmt L
                            ==> TT x IN ring_carrier (ring_of_integers k))
                       ==> rh_bot_le (J L (\x. rho (TT x)))
                                     (H L (\x. i (TT x)))`,
  REPEAT STRIP_TAC THEN
  ABBREV_TAC `Pl = ring_kernel (ring_of_integers (k:B ring),(f:C ring)) rho` THEN
  SUBGOAL_THEN `(Pl:B->bool) IN tr_arith_fin_place k` ASSUME_TAC THENL
   [ASM_SMT_TAC[RH_PRICE_RESIDUE_KERNEL_PLACE];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`a:A ring`; `H:plane_price`;
                 `k:B ring`; `i:B->A`; `&1`; `Pl:B->bool`]
         RH_COLD_PRICE_PRODUCT_FORMULA_AT_SAMPLE_NONEMPTY) THEN
  ASM_REWRITE_TAC[REAL_LT_01] THEN
  DISCH_THEN(X_CHOOSE_THEN `av:A->real`
   (X_CHOOSE_THEN `price:plane_price` MP_TAC)) THEN
  REWRITE_TAC[rh_cold_price_sample; RPOW_POW; REAL_POW_1] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!x. x IN ring_carrier (ring_of_integers (k:B ring))
        ==> (av:A->real) ((i:B->A) x) = tr_arith_fin_place_abv k Pl x`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[RING_OF_INTEGERS_SUBSET];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`ring_of_integers (k:B ring)`; `a:A ring`; `f:C ring`;
                 `av:A->real`; `price:plane_price`;
                 `i:B->A`; `rho:B->C`] RH_PRICE_EXISTS_RESIDUE) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
     [ASM_SMT_TAC[ring_of_integers; RING_HOMOMORPHISM_FROM_SUBRING_GENERATED];
      ASM_SIMP_TAC[TR_ARITH_FIN_PLACE_ABV_LE_ONE];
      X_GEN_TAC `x:B` THEN DISCH_TAC THEN
      ASM_SIMP_TAC[TR_ARITH_FIN_PLACE_ABV_LT_ONE_IFF] THEN
      EXPAND_TAC "Pl" THEN REWRITE_TAC[ring_kernel; IN_ELIM_THM] THEN
      ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  MATCH_MP_TAC MONO_EXISTS THEN
  ASM_SMT_TAC[RH_BOT_LE_TRANS; RING_HOMOMORPHISM_IN_CARRIER; RING_OF_INTEGERS_SUBSET;
    TR_ARITH_FIN_PLACE_ABV_LE_ONE]);;
