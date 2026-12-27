(* ========================================================================= *)
(* Interface lemmas for the product formula of one cold price H and one      *)
(* number field K with an embedding i. For every finite place there exist    *)
(* thermal samples, whatever the test                                        *)
(* (RH_COLD_PRICE_PRODUCT_FORMULA_AT_SAMPLE_NONEMPTY); the product formula   *)
(* can be queried with any finite family of distinct places                  *)
(* (RH_COLD_PRICE_PRODUCT_FORMULA_AT_QUERY).                                 *)
(*                                                                           *)
(* Encoding (conventions of Tensor/rh_price_product_formula.ml).             *)
(* - The number field K is a ring k:B ring with number_field k; the field A  *)
(*   of the cold price is a ring a:A ring, the embedding i:B->A; the product *)
(*   formula property is rh_cold_price_product_formula_at a H k i. A finite  *)
(*   place is P IN tr_arith_fin_place k.                                     *)
(* - That a thermal sample exists is                                         *)
(*   ?av price. rh_cold_price_sample a H k i t P av price.                   *)
(* - RH_COLD_PRICE_PRODUCT_FORMULA_AT_QUERY: the index set is a FINITE set J *)
(*   of any type C, the injective family of places is q:C->B->bool with      *)
(*   q j IN tr_arith_fin_place k on J and injective on J; the family of      *)
(*   samples is a pair of families av, price indexed by C, with              *)
(*   rh_cold_price_sample at q j for j IN J. That T is not zero and that it  *)
(*   is integral are as in rh_cold_price_product_formula_at; i o T is        *)
(*   \x. i (TT x).                                                           *)
(* Arithmetic priority: real.                                                *)
(* ========================================================================= *)

type_invention_error := false;;
needs "Tensor/rh_price_product_formula.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

let RH_COLD_PRICE_PRODUCT_FORMULA_AT_SAMPLE_NONEMPTY = prove
 (`!(a:A ring) (H:plane_price) (k:B ring) i t P.
        number_field k /\ rh_cold_price_product_formula_at a H k i /\
        &0 < t /\ P IN tr_arith_fin_place k
        ==> ?av price. rh_cold_price_sample a H k i t P av price`,
  REPEAT GEN_TAC THEN REWRITE_TAC[rh_cold_price_product_formula_at] THEN
  STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPECL
   [`tr_tensor_layout_atom (vec 0:real^2) {ixunit}`; `\x:idx. ring_1 (k:B ring)`]) THEN
  SIMP_TAC[TR_TENSOR_LAYOUT_REL_ATOM; FINITE_SING; IN_SING] THEN
  ASM_SMT_TAC[NUMBER_FIELD_IMP_FIELD; FIELD_NONTRIVIAL; FINITE_SING; RING_1;
    RING_OF_INTEGERS]);;

let RH_COLD_PRICE_PRODUCT_FORMULA_AT_QUERY = prove
 (`!(a:A ring) (H:plane_price) (k:B ring) i L TT
    (J:C->bool) q t.
        rh_cold_price_product_formula_at a H k i /\
        (!x. x IN tr_tensor_layout_fmt L
             ==> TT x IN ring_carrier (ring_of_integers k)) /\
        (?x. x IN tr_tensor_layout_fmt L /\ ~(TT x = ring_0 k)) /\
        FINITE J /\ (!j. j IN J ==> q j IN tr_arith_fin_place k) /\
        (!j j'. j IN J /\ j' IN J /\ q j = q j' ==> j = j') /\ &0 < t
        ==> ?(av:C->A->real)
             (price:C->plane_price).
              (!j. j IN J
                   ==> rh_cold_price_sample a H k i t (q j) (av j) (price j)) /\
              &0 <= sum J (\j. tr_arith_place_weight k (INR (q j)) *
                               (rh_flex_price_real (price j) L
                                  (\x. i (TT x)) -
                                rh_flex_price_real H L (\x. i (TT x)))) +
                    t * rh_price_arch k (tr_tensor_layout_fmt L) TT`,
  REPEAT GEN_TAC THEN REWRITE_TAC[rh_cold_price_product_formula_at] THEN
  STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`L:(real^2)layout`; `TT:idx->B`]) THEN
  ANTS_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
  DISCH_THEN(MP_TAC o SPECL [`IMAGE (q:C->B->bool) J`; `t:real`]) THEN
  ASM_SIMP_TAC[FINITE_IMAGE] THEN ANTS_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
  REWRITE_TAC[FORALL_IN_IMAGE] THEN
  DISCH_THEN(X_CHOOSE_THEN `av:(B->bool)->A->real`
    (X_CHOOSE_THEN `price:(B->bool)->plane_price` STRIP_ASSUME_TAC)) THEN
  EXISTS_TAC `\j:C. (av:(B->bool)->A->real) (q j)` THEN
  EXISTS_TAC `\j:C. (price:(B->bool)->plane_price) (q j)` THEN
  ASM_SMT_TAC[SUM_IMAGE; o_DEF]);;
