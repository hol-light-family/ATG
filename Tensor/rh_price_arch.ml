(* ========================================================================= *)
(* The basic API of the Euclidean magnitude rh_price_arch_eu w X TT of a     *)
(* tensor at an infinite place (the square root of the sum of the squares    *)
(* of the absolute values of the entries) and of the archimedean             *)
(* contribution rh_price_arch k X TT: nonnegativity, zero, negation, the     *)
(* unit tensor, the form at the place of a complex embedding, positivity,    *)
(* the triangle inequality for sums, scalars and multiplicativity under      *)
(* tensor products (tr_tensor_tmul, tr_tensor_tpi, tr_tensor_tpow), and      *)
(* the contribution of the unit and of tensor products.                      *)
(*                                                                           *)
(* Encoding (conventions of Tensor/rh_price_product_formula.ml).             *)
(* - The field is a ring k:B ring; an infinite place is                      *)
(*   w IN infinite_places k (used as a function); the format of the tensor   *)
(*   TT is X (a set of any type C in the generic lemmas, a set of idx for    *)
(*   the tensor products: the formats ixprod, ixpi, ixpow).                  *)
(* - Tensors take values in ring_carrier k on X: a hypothesis where the      *)
(*   proof computes with the entries. The tensors 0, 1, -T and the multiple  *)
(*   of T by c are \x. ring_0 k, \x. ring_1 k, \x. ring_neg k (TT x) and     *)
(*   \x. ring_mul k c (TT x); that T is not zero is                          *)
(*   ?x. x IN X /\ ~(TT x = ring_0 k); sums of tensors are pointwise ring    *)
(*   sums over a FINITE set J of any type.                                   *)
(* - The format of the unit tensor is a singleton {a}                        *)
(*   (RH_PRICE_ARCH_EU_UNIT, RH_PRICE_ARCH_UNIT).                            *)
(* - RH_PRICE_ARCH_EU_MK: the place of a complex embedding is the function   *)
(*   \x. norm(g x) for a map g:B->complex (an element of infinite_places k   *)
(*   when g IN complex_embeddings k), and the Euclidean norm of the vector   *)
(*   of the g (TT x) is written out as                                       *)
(*   sqrt(sum X (\x. norm(g(TT x)) pow 2)); this is                          *)
(*   tr_schanuel_thermal_price_eu X (\x. g (TT x)) of                        *)
(*   Tensor/tr_schanuel_thermal_price_defs.ml by its definition. The         *)
(*   statement holds for every g (no hypothesis).                            *)
(* - Nonnegativity is RH_PRICE_ARCH_EU_NONNEG of                             *)
(*   Tensor/rh_price_product_formula.ml: no new theorem here.                *)
(* - field k is a hypothesis where it is used (RH_PRICE_ARCH_EU_POS),        *)
(*   number_field k in RH_PRICE_ARCH_TMUL. Lemmas that only use that an      *)
(*   infinite place is the norm of a ring homomorphism into C have no field  *)
(*   hypothesis; RH_PRICE_ARCH_UNIT holds for every ring k.                  *)
(* - FINITE X is a hypothesis where the proof needs it                       *)
(*   (RH_PRICE_ARCH_EU_SUM_LE, _EU_POS, _EU_TMUL, _EU_TPI, _EU_TPOW);        *)
(*   _EU_SMUL, _EU_NEG and _EU_ZERO hold for all X.                          *)
(* Arithmetic priority: real.                                                *)
(* ========================================================================= *)

type_invention_error := false;;
needs "Tensor/rh_price_product_formula.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* The Euclidean magnitude at an infinite place.                             *)
(* ------------------------------------------------------------------------- *)

let RH_PRICE_ARCH_PLACE_LEMMA = prove
 (`!(k:B ring) w.
        w IN infinite_places k
        ==> ?g. ring_homomorphism (k,complex_ring) g /\ !x. w x = norm(g x)`,
  REWRITE_TAC[infinite_places; IN_IMAGE; complex_embeddings; IN_ELIM_THM] THEN
  REPEAT STRIP_TAC THEN EXISTS_TAC `x:B->complex` THEN ASM_REWRITE_TAC[]);;

let RH_PRICE_ARCH_PLACE_FACTS = prove
 (`!(k:B ring) w.
        w IN infinite_places k
        ==> w (ring_0 k) = &0 /\ w (ring_1 k) = &1 /\ (!x. &0 <= w x) /\
            (!x. x IN ring_carrier k ==> w (ring_neg k x) = w x) /\
            (!x y. x IN ring_carrier k /\ y IN ring_carrier k
                   ==> w (ring_mul k x y) = w x * w y)`,
  ASM_SMT_TAC[RH_PRICE_ARCH_PLACE_LEMMA; NORM_POS_LE; ring_homomorphism;
    COMPLEX_RING_CLAUSES; NORM_NEG; COMPLEX_NORM_MUL; COMPLEX_NORM_CX]);;

let RH_PRICE_ARCH_SUM_LE_LEMMA = prove
 (`!(k:B ring) w (J:I->bool) f.
        w IN infinite_places k /\ FINITE J /\
        (!i. i IN J ==> f i IN ring_carrier k)
        ==> w (ring_sum k J f) <= sum J (\i. w (f i))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 (X_CHOOSE_THEN `g:B->complex` STRIP_ASSUME_TAC o
    MATCH_MP RH_PRICE_ARCH_PLACE_LEMMA) STRIP_ASSUME_TAC) THEN
  ASM_REWRITE_TAC[] THEN
  FIRST_ASSUM(fun th -> REWRITE_TAC[MATCH_MP (MATCH_MP RING_HOMOMORPHISM_SUM th)
    (CONJ (ASSUME `FINITE (J:I->bool)`)
          (ASSUME `!i:I. i IN J ==> (f:I->B) i IN ring_carrier k`))]) THEN
  ASM_SIMP_TAC[COMPLEX_RING_SUM; o_DEF; VSUM_NORM]);;

let RH_PRICE_ARCH_CS_POS_LEMMA = prove
 (`!(s:C->bool) a b A B.
        FINITE s /\ &0 < A /\ &0 < B /\
        A pow 2 = sum s (\x. a x pow 2) /\ B pow 2 = sum s (\x. b x pow 2)
        ==> sum s (\x. a x * b x) <= A * B`,
  REPEAT STRIP_TAC THEN
  TRANS_TAC REAL_LE_TRANS
   `sum s (\x. B / (&2 * A) * (a:C->real) x pow 2 +
               A / (&2 * B) * (b:C->real) x pow 2)` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC SUM_LE THEN ASM_REWRITE_TAC[] THEN X_GEN_TAC `x:C` THEN
    DISCH_TAC THEN MATCH_MP_TAC(REAL_ARITH `&0 <= y - x ==> x <= y`) THEN
    SUBGOAL_THEN
     `(B / (&2 * A) * (a:C->real) x pow 2 + A / (&2 * B) * (b:C->real) x pow 2) -
      a x * b x =
      (B * a x - A * b x) pow 2 / (&2 * A * B)`
     SUBST1_TAC THENL
     [UNDISCH_TAC `&0 < A` THEN UNDISCH_TAC `&0 < B` THEN CONV_TAC REAL_FIELD;
      ASM_SMT_TAC[REAL_LE_DIV; REAL_LE_POW_2; REAL_LE_MUL]];
    ASM_SIMP_TAC[SUM_ADD; SUM_LMUL] THEN
    FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN
    MATCH_MP_TAC REAL_EQ_IMP_LE THEN
    UNDISCH_TAC `&0 < A` THEN UNDISCH_TAC `&0 < B` THEN CONV_TAC REAL_FIELD]);;

let RH_PRICE_ARCH_CS_LEMMA = prove
 (`!(s:C->bool) a b.
        FINITE s
        ==> sum s (\x. a x * b x) <=
            sqrt(sum s (\x. a x pow 2)) * sqrt(sum s (\x. b x pow 2))`,
  REPEAT STRIP_TAC THEN
  ASM_CASES_TAC `sum s (\x. (a:C->real) x pow 2) = &0` THENL
   [SUBGOAL_THEN `!x. x IN s ==> (a:C->real) x = &0` ASSUME_TAC THENL
     [ASM_SMT_TAC[SUM_POS_EQ_0; REAL_LE_POW_2; REAL_POW_EQ_0];
      ASM_SIMP_TAC[REAL_MUL_LZERO; SUM_0; SQRT_0; REAL_LE_REFL]];
    ALL_TAC] THEN
  ASM_CASES_TAC `sum s (\x. (b:C->real) x pow 2) = &0` THENL
   [SUBGOAL_THEN `!x. x IN s ==> (b:C->real) x = &0` ASSUME_TAC THENL
     [ASM_SMT_TAC[SUM_POS_EQ_0; REAL_LE_POW_2; REAL_POW_EQ_0];
      ASM_SIMP_TAC[REAL_MUL_RZERO; SUM_0; SQRT_0; REAL_LE_REFL]];
    ALL_TAC] THEN
  MATCH_MP_TAC RH_PRICE_ARCH_CS_POS_LEMMA THEN
  ASM_SMT_TAC[SQRT_POW_2; SQRT_POS_LT; SUM_POS_LE; REAL_LE_POW_2]);;

let RH_PRICE_ARCH_MINKOWSKI_LEMMA = prove
 (`!(s:C->bool) a b.
        FINITE s
        ==> sqrt(sum s (\x. (a x + b x) pow 2)) <=
            sqrt(sum s (\x. a x pow 2)) + sqrt(sum s (\x. b x pow 2))`,
  REPEAT STRIP_TAC THEN
  TRANS_TAC REAL_LE_TRANS `sqrt((sqrt(sum s (\x. (a:C->real) x pow 2)) + sqrt(sum s
    (\x. (b:C->real) x pow 2))) pow 2)` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC SQRT_MONO_LE THEN
    SUBGOAL_THEN
     `sum s (\x. ((a:C->real) x + b x) pow 2) =
      sum s (\x. a x pow 2) + &2 * sum s (\x. a x * b x) +
      sum s (\x. b x pow 2)`
     SUBST1_TAC THENL
     [ASM_SMT_TAC[GSYM SUM_LMUL; GSYM SUM_ADD; SUM_EQ]; ALL_TAC] THEN
    ASM_SMT_TAC[SQRT_POW_2; REAL_LE_POW_2; RH_PRICE_ARCH_CS_LEMMA];
    ASM_SMT_TAC[POW_2_SQRT; SQRT_POS_LE; SUM_POS_LE; REAL_LE_POW_2]]);;

let RH_PRICE_ARCH_MINKOWSKI_SUM_LEMMA = prove
 (`!(X:C->bool) (J:I->bool) c.
        FINITE X /\ FINITE J
        ==> sqrt(sum X (\x. sum J (\i. c i x) pow 2)) <=
            sum J (\i. sqrt(sum X (\x. c i x pow 2)))`,
  GEN_TAC THEN REWRITE_TAC[IMP_CONJ; RIGHT_FORALL_IMP_THM] THEN
  DISCH_TAC THEN MATCH_MP_TAC FINITE_INDUCT_STRONG THEN
  SIMP_TAC[SUM_CLAUSES] THEN CONJ_TAC THENL
   [ASM_SMT_TAC[SUM_0; SQRT_0]; ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`j:I`; `J:I->bool`] THEN STRIP_TAC THEN
  X_GEN_TAC `c:I->C->real` THEN
  TRANS_TAC REAL_LE_TRANS `sqrt(sum X (\x. (c:I->C->real) j x pow 2)) + sqrt(sum X
    (\x. sum J (\i. c i x) pow 2))` THEN
  ASM_SIMP_TAC[RH_PRICE_ARCH_MINKOWSKI_LEMMA; REAL_LE_LADD_IMP]);;

let RH_PRICE_ARCH_SUM_IXPROD_LEMMA = prove
 (`!X Y (H:idx->real).
        FINITE X /\ FINITE Y
        ==> sum (ixprod X Y) H = sum X (\x. sum Y (\y. H (ixpair x y)))`,
  MATCH_ACCEPT_TAC TR_BASIC_SUM_IXPROD);;

let RH_PRICE_ARCH_PRODUCT_SUM_IXPI_LEMMA = prove
 (`!(J:B->bool) (C:B->idx->bool) (h:B->idx->real).
        FINITE J /\ (!i. i IN J ==> FINITE (C i))
        ==> product J (\i. sum (C i) (h i)) =
            sum (ixpi J C) (\z. product J (\i. h i (ixapp J z i)))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`real_ring`; `J:B->bool`; `C:B->idx->bool`; `h:B->idx->real`]
    TR_TENSOR_LAYOUT_PRODUCT_SUM_IXPI) THEN
  ASM_REWRITE_TAC[REAL_RING_SUM; REAL_RING_PRODUCT; REAL_RING_CLAUSES;
                  IN_UNIV]);;

let RH_PRICE_ARCH_EU_ZERO = prove
 (`!(k:B ring) w (X:C->bool).
        w IN infinite_places k
        ==> rh_price_arch_eu w X (\x. ring_0 k) = &0`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP RH_PRICE_ARCH_PLACE_FACTS) THEN
  ASM_REWRITE_TAC[rh_price_arch_eu; REAL_POW_ZERO; ARITH_EQ; SUM_0; SQRT_0]);;

let RH_PRICE_ARCH_EU_NEG = prove
 (`!(k:B ring) w (X:C->bool) TT.
        w IN infinite_places k /\
        (!x. x IN X ==> TT x IN ring_carrier k)
        ==> rh_price_arch_eu w X (\x. ring_neg k (TT x)) =
            rh_price_arch_eu w X TT`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP RH_PRICE_ARCH_PLACE_FACTS) THEN
  REWRITE_TAC[rh_price_arch_eu] THEN ASM_SMT_TAC[SUM_EQ]);;

let RH_PRICE_ARCH_EU_UNIT = prove
 (`!(k:B ring) w (a:C).
        w IN infinite_places k
        ==> rh_price_arch_eu w {a} (\x. ring_1 k) = &1`,
  ASM_SMT_TAC[RH_PRICE_ARCH_PLACE_FACTS; rh_price_arch_eu; SUM_SING; SQRT_1]);;

let RH_PRICE_ARCH_EU_MK = prove
 (`!(g:B->complex) (X:C->bool) TT.
        rh_price_arch_eu (\x. norm(g x)) X TT =
        sqrt(sum X (\x. norm(g(TT x)) pow 2))`,
  REWRITE_TAC[rh_price_arch_eu]);;

let RH_PRICE_ARCH_EU_POS = prove
 (`!(k:B ring) w (X:C->bool) TT.
        field k /\ w IN infinite_places k /\ FINITE X /\
        (!x. x IN X ==> TT x IN ring_carrier k) /\
        (?x. x IN X /\ ~(TT x = ring_0 k))
        ==> &0 < rh_price_arch_eu w X TT`,
  ASM_SMT_TAC[rh_price_arch_eu; SQRT_POS_LT; SUM_POS_LT; REAL_LE_POW_2; REAL_POW_LT;
    INFINITE_PLACES_POS]);;

let RH_PRICE_ARCH_EU_SUM_LE = prove
 (`!(k:B ring) w (X:C->bool) (J:I->bool) TT.
        w IN infinite_places k /\ FINITE X /\ FINITE J /\
        (!i x. i IN J /\ x IN X ==> TT i x IN ring_carrier k)
        ==> rh_price_arch_eu w X (\x. ring_sum k J (\i. TT i x)) <=
            sum J (\i. rh_price_arch_eu w X (TT i))`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP RH_PRICE_ARCH_PLACE_FACTS) THEN
  REWRITE_TAC[rh_price_arch_eu] THEN MATCH_MP_TAC REAL_LE_TRANS THEN
  EXISTS_TAC `sqrt(sum X (\x. sum J (\i. (w:B->real) ((TT:I->C->B) i x)) pow 2))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC SQRT_MONO_LE THEN MATCH_MP_TAC SUM_LE THEN
    ASM_SMT_TAC[REAL_POW_LE2; RH_PRICE_ARCH_SUM_LE_LEMMA];
    ASM_SIMP_TAC[RH_PRICE_ARCH_MINKOWSKI_SUM_LEMMA]]);;

let RH_PRICE_ARCH_EU_SMUL = prove
 (`!(k:B ring) w (X:C->bool) c TT.
        w IN infinite_places k /\ c IN ring_carrier k /\
        (!x. x IN X ==> TT x IN ring_carrier k)
        ==> rh_price_arch_eu w X (\x. ring_mul k c (TT x)) =
            w c * rh_price_arch_eu w X TT`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP RH_PRICE_ARCH_PLACE_FACTS) THEN
  REWRITE_TAC[rh_price_arch_eu] THEN
  TRANS_TAC EQ_TRANS
   `sqrt((w:B->real) c pow 2 * sum X (\x. w ((TT:C->B) x) pow 2))` THEN
  CONJ_TAC THENL
   [AP_TERM_TAC THEN ASM_SMT_TAC[GSYM SUM_LMUL; SUM_EQ; REAL_POW_MUL];
    ASM_SIMP_TAC[SQRT_MUL; POW_2_SQRT]]);;

let RH_PRICE_ARCH_PRODUCT_LEMMA = prove
 (`!(k:B ring) w (J:I->bool) f.
        w IN infinite_places k /\ FINITE J /\
        (!i. i IN J ==> f i IN ring_carrier k)
        ==> w (ring_product k J f) = product J (\i. w (f i))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 (X_CHOOSE_THEN `g:B->complex` STRIP_ASSUME_TAC o
    MATCH_MP RH_PRICE_ARCH_PLACE_LEMMA) STRIP_ASSUME_TAC) THEN
  ASM_REWRITE_TAC[] THEN
  FIRST_ASSUM(fun th -> REWRITE_TAC[MATCH_MP
    (MATCH_MP RING_HOMOMORPHISM_PRODUCT th)
    (CONJ (ASSUME `FINITE (J:I->bool)`)
          (ASSUME `!i:I. i IN J ==> (f:I->B) i IN ring_carrier k`))]) THEN
  ASM_SIMP_TAC[COMPLEX_RING_PRODUCT; o_DEF; NORM_CPRODUCT]);;

let RH_PRICE_ARCH_EU_TMUL = prove
 (`!(k:B ring) w (X:idx->bool) (Y:idx->bool) TT U.
        w IN infinite_places k /\ FINITE X /\ FINITE Y /\
        (!x. x IN X ==> TT x IN ring_carrier k) /\
        (!y. y IN Y ==> U y IN ring_carrier k)
        ==> rh_price_arch_eu w (ixprod X Y) (tr_tensor_tmul k TT U) =
            rh_price_arch_eu w X TT * rh_price_arch_eu w Y U`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP RH_PRICE_ARCH_PLACE_FACTS) THEN
  REWRITE_TAC[rh_price_arch_eu; GSYM SQRT_MUL] THEN AP_TERM_TAC THEN
  ASM_SIMP_TAC[RH_PRICE_ARCH_SUM_IXPROD_LEMMA; TR_TENSOR_TMUL_APPLY] THEN
  ASM_SMT_TAC[SUM_RMUL; SUM_EQ; SUM_LMUL; REAL_POW_MUL]);;

let RH_PRICE_ARCH_EU_TPI = prove
 (`!(k:B ring) w (J:I->bool) (X:I->idx->bool) TT.
        w IN infinite_places k /\ FINITE J /\
        (!i. i IN J ==> FINITE (X i)) /\
        (!i x. i IN J /\ x IN X i ==> TT i x IN ring_carrier k)
        ==> rh_price_arch_eu w (ixpi J X) (tr_tensor_tpi k J TT) =
            product J (\i. rh_price_arch_eu w (X i) (TT i))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[rh_price_arch_eu; GSYM SQRT_PRODUCT_GEN] THEN
  AP_TERM_TAC THEN ASM_SIMP_TAC[RH_PRICE_ARCH_PRODUCT_SUM_IXPI_LEMMA] THEN
  MATCH_MP_TAC SUM_EQ THEN X_GEN_TAC `z:idx` THEN DISCH_TAC THEN
  REWRITE_TAC[TR_TENSOR_TPI_APPLY] THEN
  ASM_SMT_TAC[RH_PRICE_ARCH_PRODUCT_LEMMA; TR_BASIC_IXAPP_IN_IXPI; PRODUCT_POW]);;

let RH_PRICE_ARCH_EU_TPOW = prove
 (`!(k:B ring) w (X:idx->bool) TT n.
        w IN infinite_places k /\ FINITE X /\
        (!x. x IN X ==> TT x IN ring_carrier k)
        ==> rh_price_arch_eu w (ixpow X n) (tr_tensor_tpow k TT n) =
            rh_price_arch_eu w X TT pow n`,
  ASM_SMT_TAC[ixpow; tr_tensor_tpow; RH_PRICE_ARCH_EU_TPI; FINITE_NUMSEG_LT;
    PRODUCT_CONST; CARD_NUMSEG_LT]);;

(* The tensor power of an integral tensor is integral.                       *)

let RH_PRICE_HEIGHT_OBSTRUCTION_TPOW_INTEGRAL = prove
 (`!(k:B ring) X TT n x.
        (!y. y IN X ==> TT y IN ring_carrier (ring_of_integers k)) /\
        x IN ixpow X n
        ==> tr_tensor_tpow k TT n x IN ring_carrier (ring_of_integers k)`,
  REWRITE_TAC[TR_TENSOR_TPOW_APPLY; ixpow] THEN
  REPEAT STRIP_TAC THEN
  MATCH_MP_TAC(BETA_RULE(ISPECL
   [`k:B ring`; `\x:B. x IN ring_carrier (ring_of_integers k)`]
   RING_PRODUCT_CLOSED)) THEN
  ASM_SMT_TAC[RING_1; RING_OF_INTEGERS; RING_MUL; TR_BASIC_IXAPP_IN_IXPI;
    FINITE_NUMSEG_LT]);;

(* ------------------------------------------------------------------------- *)
(* The archimedean contribution.                                             *)
(* ------------------------------------------------------------------------- *)

let RH_PRICE_ARCH_UNIT = prove
 (`!(k:B ring) (a:C). rh_price_arch k {a} (\x. ring_1 k) = &0`,
  ASM_SMT_TAC[rh_price_arch; SUM_EQ_0; RH_PRICE_ARCH_EU_UNIT; LOG_1]);;

let RH_PRICE_ARCH_TMUL = prove
 (`!(k:B ring) (X:idx->bool) (Y:idx->bool) TT U.
        number_field k /\ FINITE X /\ FINITE Y /\
        (!x. x IN X ==> TT x IN ring_carrier k) /\
        (!y. y IN Y ==> U y IN ring_carrier k) /\
        (?x. x IN X /\ ~(TT x = ring_0 k)) /\
        (?y. y IN Y /\ ~(U y = ring_0 k))
        ==> rh_price_arch k (ixprod X Y) (tr_tensor_tmul k TT U) =
            rh_price_arch k X TT + rh_price_arch k Y U`,
  ASM_SMT_TAC[NUMBER_FIELD_IMP_FIELD; rh_price_arch; SUM_ADD; FINITE_INFINITE_PLACES;
    SUM_EQ; RH_PRICE_ARCH_EU_TMUL; RH_PRICE_ARCH_EU_POS; REAL_ENTIRE;
    LOG_MUL]);;
