(* ========================================================================= *)
(* The wire obstruction used as input to robust pricing. A block discount is *)
(* a family of modular approximations of powers of blocks of wires by sums   *)
(* of words in a fixed finite alphabet of cheaper tensors; the obstruction   *)
(* says that for fixed wires and a positive saving such discounts cannot     *)
(* exist at all precisions and arbitrarily small entropies.                  *)
(*                                                                           *)
(*   tr_tensor_block_discount W delta p ent   a block discount exists for    *)
(*                                            the wires W, the saving delta, *)
(*                                            the precision p and the        *)
(*                                            entropy ent                    *)
(*   TR_TENSOR_BLOCK_DISCOUNT_INTRO           (witnesses of any types)       *)
(*                                                                           *)
(* Encoding (conventions of Tensor/tr_tensor_price.ml).                      *)
(* - No proposition names the block obstruction: it is the statement of      *)
(*   TR_TENSOR_TROPICAL_ASSEMBLY_STEP_BLOCK                                  *)
(*   (Tensor/rh_price_tensor_height.ml) and the consequent of                *)
(*   TR_TENSOR_TROPICAL_OBSTRUCTION (Tensor/tr_tensor_tropical_block.ml):    *)
(*   for all wires W and all delta > 0, not for all p and all ent > 0 a      *)
(*   block discount tr_tensor_block_discount W delta p ent.                  *)
(* - tr_tensor_block_discount is the predicate stating that the data of a    *)
(*   block discount exist: the block set H and the alphabet Iz are finite    *)
(*   nonempty sets of idx, z i is a tensor on the block format ixpi H (the   *)
(*   index format of W), price i a real. TR_TENSOR_BLOCK_DISCOUNT_INTRO      *)
(*   accepts H and Iz of any types.                                          *)
(* - A word of length k is an EXTENSIONAL function on the numbers below k    *)
(*   with values in Iz: the finite set of words is a subset of               *)
(*   cartesian_product of the numbers below k and Iz.                        *)
(* - A point x is an element of the format                                   *)
(*   ixpow (ixpi H (the index format of W)) k; the product over the copies   *)
(*   and the block of the wire tensor is the tensor power of the block       *)
(*   tensor (tr_tensor_tpow of tr_tensor_tpi), and the product of the        *)
(*   letters of a word is tr_tensor_tpi over the numbers below k.            *)
(* - The plane is real^2 with the distance dist; W : (real^2)wires.          *)
(* Arithmetic priority: real.                                                *)
(* ========================================================================= *)

type_invention_error := false;;
needs "Tensor/tr_tensor_price.ml";;
needs "Tensor/tr_tensor_price_basic.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

let tr_tensor_block_discount = new_definition
 `tr_tensor_block_discount (W:(real^2)wires) delta p ent <=>
    ?(H:idx->bool) (Iz:idx->bool) (z:idx->idx->complex) (price:idx->real).
      FINITE H /\ ~(H = {}) /\ FINITE Iz /\ ~(Iz = {}) /\
      &(CARD Iz) <= &2 rpow (ent * &(CARD H)) /\
      (!i. i IN Iz
           ==> tr_tensor_tp dist
                 (tr_tensor_layout_pi H (\h. tr_tensor_wires_layout W))
                 (z i) (price i)) /\
      (!k. ?Jw. FINITE Jw /\
                Jw SUBSET cartesian_product {i | i < k} (\i. Iz) /\
                (!f. f IN Jw
                     ==> sum {i | i < k} (\i. price (f i)) <=
                         (tr_tensor_wires_cost dist W - delta) * &k * &(CARD H)) /\
                (!x. x IN ixpow (ixpi H (\h. tr_tensor_wires_index W)) k
                     ==> ?d:int.
                           norm((tr_tensor_tpow complex_ring
                                   (tr_tensor_tpi complex_ring H
                                      (\h. tr_tensor_wires_tensor complex_ring W))
                                   k x -
                                 vsum Jw (\f. tr_tensor_tpi complex_ring
                                                {i | i < k} (\i. z (f i)) x)) -
                                Cx(&2) pow (p * k * CARD H) * Cx(real_of_int d))
                           <= inv(&2 pow (p * k * CARD H))))`;;

let TR_TENSOR_BLOCK_DISCOUNT_INTRO = prove
 (`!(W:(real^2)wires) delta p ent (H:B->bool) (Iz:C->bool)
    (z:C->idx->complex) (price:C->real).
      FINITE H /\ ~(H = {}) /\ FINITE Iz /\ ~(Iz = {}) /\
      &(CARD Iz) <= &2 rpow (ent * &(CARD H)) /\
      (!i. i IN Iz
           ==> tr_tensor_tp dist
                 (tr_tensor_layout_pi H (\h. tr_tensor_wires_layout W))
                 (z i) (price i)) /\
      (!k. ?Jw. FINITE Jw /\
                Jw SUBSET cartesian_product {i | i < k} (\i. Iz) /\
                (!f. f IN Jw
                     ==> sum {i | i < k} (\i. price (f i)) <=
                         (tr_tensor_wires_cost dist W - delta) * &k * &(CARD H)) /\
                (!x. x IN ixpow (ixpi H (\h. tr_tensor_wires_index W)) k
                     ==> ?d:int.
                           norm((tr_tensor_tpow complex_ring
                                   (tr_tensor_tpi complex_ring H
                                      (\h. tr_tensor_wires_tensor complex_ring W))
                                   k x -
                                 vsum Jw (\f. tr_tensor_tpi complex_ring
                                                {i | i < k} (\i. z (f i)) x)) -
                                Cx(&2) pow (p * k * CARD H) * Cx(real_of_int d))
                           <= inv(&2 pow (p * k * CARD H))))
      ==> tr_tensor_block_discount W delta p ent`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  X_CHOOSE_THEN `hB:B->idx` (X_CHOOSE_TAC `gB:idx->B`)
    (MATCH_MP TR_TENSOR_SENSOR_TWO_IDX_CODE_LEMMA (ASSUME `FINITE (H:B->bool)`)) THEN
  X_CHOOSE_THEN `hC:C->idx` (X_CHOOSE_TAC `gC:idx->C`)
    (MATCH_MP TR_TENSOR_SENSOR_TWO_IDX_CODE_LEMMA (ASSUME `FINITE (Iz:C->bool)`)) THEN
  SUBGOAL_THEN `CARD(IMAGE (hC:C->idx) Iz) = CARD(Iz:C->bool)`
  ASSUME_TAC THENL [ASM_SMT_TAC[CARD_IMAGE_INJ]; ALL_TAC] THEN
  SUBGOAL_THEN
   `?H':idx->bool.
        FINITE H' /\ ~(H' = {}) /\ CARD H' = CARD(H:B->bool) /\
        (!b. b IN H ==> (hB:B->idx) b IN H') /\
        (!g. ring_product complex_ring H' g =
             ring_product complex_ring H (\b. g (hB b)))`
  STRIP_ASSUME_TAC THENL
   [EXISTS_TAC `IMAGE (hB:B->idx) H` THEN
    ASM_SMT_TAC[FINITE_IMAGE; IMAGE_EQ_EMPTY; CARD_IMAGE_INJ; IN_IMAGE;
      RING_PRODUCT_IMAGE; o_DEF];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `?R. (!y b. b IN H ==> ixapp H (R y) b = ixapp H' y ((hB:B->idx) b)) /\
        (!y. y IN ixpi H' (\h. tr_tensor_wires_index (W:(real^2)wires))
             ==> R y IN ixpi H (\h:B. tr_tensor_wires_index W)) /\
        tr_tensor_layout_local
          (tr_tensor_layout_pi H' (\h. tr_tensor_wires_layout W))
          (tr_tensor_layout_pi (H:B->bool) (\h. tr_tensor_wires_layout W)) R`
  STRIP_ASSUME_TAC THENL
   [EXISTS_TAC `\x. ixfun (H:B->bool) (\b. ixapp H' x ((hB:B->idx) b))` THEN
    ASM_SIMP_TAC[TR_BASIC_IXAPP_IXFUN; TR_BASIC_IXFUN_IN_IXPI;
                 TR_BASIC_IXAPP_IN_IXPI; TR_TENSOR_LAYOUT_LOCAL_PI;
                 TR_TENSOR_LAYOUT_LOCAL_EVAL];
    ALL_TAC]  THEN
  REWRITE_TAC[tr_tensor_block_discount] THEN
  MAP_EVERY EXISTS_TAC
   [`H':idx->bool`;
    `IMAGE (hC:C->idx) Iz`;
    `\i x. (z:C->idx->complex) ((gC:idx->C) i) ((R:idx->idx) x)`;
    `\i. (price:C->real) ((gC:idx->C) i)`] THEN
  ASM_SIMP_TAC[FINITE_IMAGE; IMAGE_EQ_EMPTY] THEN CONJ_TAC THENL
   [REWRITE_TAC[FORALL_IN_IMAGE] THEN ASM_SMT_TAC[TR_TENSOR_TP_PULL];
    ALL_TAC] THEN
  X_GEN_TAC `k:num` THEN
  FIRST_X_ASSUM(X_CHOOSE_THEN `Jw:(num->C)->bool`
    (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
      (CONJUNCTS_THEN2 (LABEL_TAC "price") (LABEL_TAC "approx")))) o
    SPEC `k:num`) THEN
  EXISTS_TAC
   `IMAGE (\f:num->C. RESTRICTION {i:num | i < k} (\i. (hC:C->idx) (f i))) Jw` THEN
  SUBGOAL_THEN
   `!f:num->C. f IN Jw ==> EXTENSIONAL {i | i < k} f /\ !i. i < k ==> f i IN Iz`
  ASSUME_TAC THENL [ASM_SMT_TAC[IN_CARTESIAN_PRODUCT]; ALL_TAC] THEN
  ASM_SIMP_TAC[FINITE_IMAGE] THEN REPEAT CONJ_TAC THENL
   [REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; IN_CARTESIAN_PRODUCT] THEN
    X_GEN_TAC `f:num->C` THEN DISCH_TAC THEN
    REWRITE_TAC[REWRITE_RULE[IN] RESTRICTION_IN_EXTENSIONAL; RESTRICTION;
      IN_ELIM_THM] THEN
    ASM_SMT_TAC[IN_IMAGE];
    REWRITE_TAC[FORALL_IN_IMAGE] THEN X_GEN_TAC `f:num->C` THEN DISCH_TAC THEN
    USE_THEN "price" (MP_TAC o C MP (ASSUME `(f:num->C) IN Jw`) o SPEC `f:num->C`) THEN
    MATCH_MP_TAC(REAL_ARITH `x = y ==> y <= z ==> x <= z`) THEN
    MATCH_MP_TAC SUM_EQ THEN ASM_SIMP_TAC[IN_ELIM_THM; RESTRICTION];
    ALL_TAC] THEN
  X_GEN_TAC `x:idx` THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `ixfun {i:num | i < k} (\i. (R:idx->idx) (ixapp {i | i < k} x i)) IN
    ixpow (ixpi (H:B->bool) (\h. tr_tensor_wires_index (W:(real^2)wires))) k`
  ASSUME_TAC THENL [TR_IX_TAC; ALL_TAC] THEN
  REMOVE_THEN "approx" (MP_TAC o SPEC
    `ixfun {i:num | i < k} (\i. (R:idx->idx) (ixapp {i | i < k} x i))`) THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `d:int` THEN
  MATCH_MP_TAC(REAL_ARITH `x = y ==> y <= z ==> x <= z`) THEN
  AP_TERM_TAC THEN AP_THM_TAC THEN AP_TERM_TAC THEN BINOP_TAC THENL
   [REWRITE_TAC[TR_TENSOR_TPOW_APPLY] THEN
    MATCH_MP_TAC RING_PRODUCT_EQ THEN X_GEN_TAC `i:num` THEN
    REWRITE_TAC[IN_ELIM_THM] THEN DISCH_TAC THEN
    SIMP_TAC[TR_BASIC_IXAPP_IXFUN; FINITE_NUMSEG_LT; IN_ELIM_THM;
             ASSUME `i:num < k`] THEN
    ASM_SMT_TAC[TR_TENSOR_TPI_APPLY; RING_PRODUCT_EQ];
    ALL_TAC] THEN
  W(MP_TAC o PART_MATCH (lhand o rand) VSUM_IMAGE o lhand o snd) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN
    MAP_EVERY X_GEN_TAC [`f:num->C`; `f':num->C`] THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
      (LABEL_TAC "eq"))) THEN
    MATCH_MP_TAC CARTESIAN_PRODUCT_EQ_MEMBERS THEN
    MAP_EVERY EXISTS_TAC [`{i:num | i < k}`; `\i:num. (Iz:C->bool)`] THEN
    ASM_SMT_TAC[RESTRICTION];
    DISCH_THEN SUBST1_TAC] THEN
  MATCH_MP_TAC VSUM_EQ THEN X_GEN_TAC `f:num->C` THEN DISCH_TAC THEN
  REWRITE_TAC[o_THM; TR_TENSOR_TPI_APPLY] THEN
  MATCH_MP_TAC RING_PRODUCT_EQ THEN X_GEN_TAC `i:num` THEN
  ASM_SIMP_TAC[RESTRICTION; IN_ELIM_THM] THEN
  TR_IX_EXT_TAC);;
