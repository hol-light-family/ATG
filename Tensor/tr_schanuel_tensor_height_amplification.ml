(* ========================================================================= *)
(* No tile discount. The square estimates of a planar price, the boundary    *)
(* coupons and transaction finance give a short-selling contradiction if a   *)
(* price defect exists; hence the height obstruction of the pulled-back      *)
(* price on every finite nonempty site set                                   *)
(* (TR_SCHANUEL_TENSOR_HEIGHT_FENCE_SQUARE).                                 *)
(*                                                                           *)
(* Encoding (Tensor/tr_schanuel_cube_basic.ml,                               *)
(* Tensor/tr_schanuel_tensor_height_defect.ml,                               *)
(* Tensor/tr_schanuel_tensor_height_comparison.ml,                           *)
(* Tensor/tr_schanuel_tensor_height_boundary.ml).                            *)
(* - The square property is tr_schanuel_cube_square with phantom types       *)
(*   (:S) (:B) (:E) (:X): the statement holds for the test site type S of    *)
(*   the square property and any boundary, tile and hidden types; the sites  *)
(*   are a finite nonempty site set s0 of S with a map s:S->real^2; the      *)
(*   conclusion is the obstruction on s0                                     *)
(*   (tr_schanuel_tensor_height_finite_obstruction k s0).                    *)
(* - No statement has a law of prices as a hypothesis: the proofs cite the   *)
(*   theorems TR_SCHANUEL_TENSOR_PRICE_PRICE_... on prices.                  *)
(* - The lemmas TR_SCHANUEL_TENSOR_HEIGHT_AMPLIFICATION_... are internal to  *)
(*   the proof; the price defect of the proof                                *)
(*   (tr_schanuel_tensor_height_price_defect) is taken with the target       *)
(*   sites idx+X and the index type (idx)layout#(idx->A)->real of the        *)
(*   prices on idx.                                                          *)
(* Arithmetic priority: real.                                                *)
(* ========================================================================= *)

type_invention_error := false;;
needs "Tensor/tr_schanuel_tensor_height_defect.ml";;
needs "Tensor/tr_schanuel_tensor_height_comparison.ml";;
needs "Tensor/tr_schanuel_tensor_height_boundary.ml";;
needs "Tensor/tr_schanuel_cube_basic.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

let TR_SCHANUEL_TENSOR_HEIGHT_AMPLIFICATION_PULL_SCALE_LEMMA = prove
 (`!(k:A ring) (p:(S')layout#(idx->A)->real) (f:S->S') t.
        tr_schanuel_tensor_price_price_pull k (tr_schanuel_tensor_price_price_scale k p t) f =
        tr_schanuel_tensor_price_price_scale k (tr_schanuel_tensor_price_price_pull k p f) t`,
  ASM_SIMP_TAC[tr_schanuel_tensor_price_price_pull; tr_schanuel_tensor_price_price_scale;
    RESTRICTION; FUN_EQ_THM; TR_SCHANUEL_TENSOR_PRICE_OBJ_MAP_IN]);;

let TR_SCHANUEL_TENSOR_HEIGHT_AMPLIFICATION_GRID_PRICE_LEMMA = prove
 (`!(k:A ring) (q:(B+X)layout#(idx->A)->real) (sc:(B+X)layout#(idx->A))
    (Tl:E->bool) (tile:E->S->X) (TT:(S)layout#(idx->A)).
        tr_schanuel_tensor_price_is_price k q /\
        tr_schanuel_tensor_price_raw k sc /\
        ~(tr_schanuel_tensor_price_raw_obj k sc = tr_schanuel_tensor_price_obj_zero k) /\
        FINITE Tl /\ TT IN tr_schanuel_tensor_price_obj k /\
        ~(TT = tr_schanuel_tensor_price_obj_zero k)
        ==> q (tr_schanuel_tensor_price_obj_mul k (tr_schanuel_tensor_price_raw_obj k sc)
                 (tr_schanuel_tensor_price_obj_product k Tl
                    (\i. tr_schanuel_cube_device_place (:B) k tile i TT))) =
            q (tr_schanuel_tensor_price_raw_obj k sc) +
            sum Tl (\i. q (tr_schanuel_cube_device_place (:B) k tile i TT))`,
  ASM_SMT_TAC[TR_SCHANUEL_TENSOR_PRICE_BASIC_IS_PRICE_FIELD; tr_schanuel_cube_device_place;
    TR_SCHANUEL_TENSOR_PRICE_OBJ_MAP_IN; TR_SCHANUEL_TENSOR_PRICE_OBJ_MAP_EQ_ZERO;
    TR_SCHANUEL_TENSOR_PRICE_PRICE_MUL; TR_SCHANUEL_TENSOR_PRICE_RAW_OBJ_IN;
    TR_SCHANUEL_TENSOR_PRICE_OBJ_PRODUCT_IN; TR_SCHANUEL_TENSOR_PRICE_BASIC_OBJ_PRODUCT_NE_ZERO;
    TR_SCHANUEL_TENSOR_PRICE_PRICE_PROD]);;

let TR_SCHANUEL_TENSOR_HEIGHT_AMPLIFICATION_BOND_SPARSE_LEMMA = prove
 (`!(k:A ring) (Is:I->bool) (pr:I->(T)layout#(idx->A)->real) sl (L:(T)layout) v n.
        number_field k /\ tr_schanuel_tensor_height_weighted_prices k Is pr sl /\
        tr_schanuel_tensor_price_raw k (L,v) /\
        (!x. x IN tr_tensor_layout_fmt L ==> v x = ring_0 k \/ v x = ring_1 k) /\
        CARD {x | x IN tr_tensor_layout_fmt L /\ ~(v x = ring_0 k)} <= 2 EXP n
        ==> tr_schanuel_tensor_height_power_bound k Is pr sl
              (tr_schanuel_tensor_price_raw_obj k (L,v)) (&n)
              (\i. pr i (tr_schanuel_tensor_price_raw_obj k (L,v)))`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP TR_SCHANUEL_TENSOR_HEIGHT_SPAN_NF_LEMMA) THEN
  SUBGOAL_THEN
   `!x. x IN tr_tensor_layout_fmt (L:(T)layout)
        ==> integral_element (integer_ring,k) (ring_of_int k) ((v:idx->A) x)`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[TR_SCHANUEL_TENSOR_HEIGHT_INTEGRAL_CLAUSES];
    ALL_TAC] THEN
  MATCH_MP_TAC TR_SCHANUEL_TENSOR_HEIGHT_POWER_BOUND_OF_FITS THEN
  ASM_REWRITE_TAC[tr_schanuel_tensor_height_integral_entries] THEN
  X_GEN_TAC `t:(A->complex)option` THEN
  REWRITE_TAC[TR_SCHANUEL_TENSOR_HEIGHT_LOCAL_INDEX_CASES] THEN
  DISCH_THEN(DISJ_CASES_THEN2 SUBST1_TAC
    (X_CHOOSE_THEN `g:A->complex` (CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC))) THEN
  REWRITE_TAC[tr_schanuel_tensor_height_local_bound; GSYM(distinctness "option");
    injectivity "option"] THENL
   [ASM_SMT_TAC[TR_SCHANUEL_TENSOR_HEIGHT_DYADIC_BOUND_MONO;
      TR_SCHANUEL_TENSOR_HEIGHT_DYADIC_BOUND_OF_INT];
    ALL_TAC] THEN
  X_GEN_TAC `g':A->complex` THEN DISCH_THEN(SUBST_ALL_TAC o SYM) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP TR_SCHANUEL_TENSOR_HEIGHT_EMBEDDING_HOM) THEN
  TRANS_TAC REAL_LE_TRANS `sum (tr_tensor_layout_fmt (L:(T)layout)) (\x. if (v:idx->A) x = ring_0 k
    then &0 else &1)` THEN
  CONJ_TAC THENL
   [ASM_SMT_TAC[SUM_LE; TR_TENSOR_LAYOUT_FINITE; RING_HOMOMORPHISM_0; RING_HOMOMORPHISM_1;
     COMPLEX_RING_CLAUSES; COMPLEX_NORM_CX];
    ALL_TAC] THEN
  ONCE_REWRITE_TAC[GSYM COND_SWAP] THEN
  SIMP_TAC[GSYM SUM_RESTRICT_SET; GSYM CARD_EQ_SUM; FINITE_RESTRICT; TR_TENSOR_LAYOUT_FINITE] THEN
  TRANS_TAC REAL_LE_TRANS `&2 pow n` THEN CONJ_TAC THENL
   [ASM_REWRITE_TAC[REAL_OF_NUM_POW; REAL_OF_NUM_LE]; ALL_TAC] THEN
  ASM_SMT_TAC[RPOW_POW; REAL_POW_LE_1; REAL_LE_LMUL]);;

let TR_SCHANUEL_TENSOR_HEIGHT_AMPLIFICATION_LOWER_LEMMA = prove
 (`!(k:A ring) (H:(real^2)layout#(idx->A)->real) (Bs:B->bool) U beta C
    (s:S->real^2) TT Ls N J (Tl:E->bool) (tile:E->S->X) sc D C' Y
    (Q:(B+X)layout#(idx->A)->real).
        tr_schanuel_cube_good k H Bs U beta C s TT Ls N J Tl tile sc /\
        tr_schanuel_tensor_price_raw k sc /\
        ~(tr_schanuel_tensor_price_raw_obj k sc = tr_schanuel_tensor_price_obj_zero k) /\
        FINITE Tl /\ TT IN tr_schanuel_tensor_price_obj k /\
        ~(TT = tr_schanuel_tensor_price_obj_zero k) /\
        D IN tr_schanuel_tensor_price_menu k /\
        C' IN tr_schanuel_tensor_price_menu k /\
        tr_schanuel_tensor_price_is_price k Q /\
        tr_schanuel_tensor_height_boundary_bound k Bs U
          (beta + tr_schanuel_tensor_price_price_pull k H s TT) (&C) D C' Y
          (tr_schanuel_tensor_price_price_pull k Q INL)
        ==> &J * (tr_schanuel_tensor_price_price_pay
                    (tr_schanuel_tensor_price_price_pull k Q INL) D -
                  tr_schanuel_tensor_price_price_pay
                    (tr_schanuel_tensor_price_price_pull k Q INL) C') <=
            Q (tr_schanuel_tensor_price_obj_mul k (tr_schanuel_tensor_price_raw_obj k sc)
                 (tr_schanuel_tensor_price_obj_product k Tl
                    (\i. tr_schanuel_cube_device_place (:B) k tile i TT)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [tr_schanuel_cube_good]) THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "lower")
    ASSUME_TAC)) THEN
  ASM_SIMP_TAC[TR_SCHANUEL_TENSOR_HEIGHT_AMPLIFICATION_GRID_PRICE_LEMMA] THEN
  FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [tr_schanuel_tensor_height_boundary_bound]) THEN
  DISCH_THEN(DISJ_CASES_THEN2
    (X_CHOOSE_THEN `t:real` STRIP_ASSUME_TAC) STRIP_ASSUME_TAC) THENL
   [USE_THEN "lower" (MP_TAC o SPEC
     `tr_schanuel_tensor_price_price_scale k (Q:(B+X)layout#(idx->A)->real) t`) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[TR_SCHANUEL_TENSOR_PRICE_PRICE_SCALE; REAL_LT_IMP_LE;
                   TR_SCHANUEL_TENSOR_HEIGHT_AMPLIFICATION_PULL_SCALE_LEMMA];
      ALL_TAC] THEN
    ASM_SIMP_TAC[TR_SCHANUEL_TENSOR_PRICE_BASIC_SCALE_APPLY; SUM_LMUL; GSYM REAL_ADD_LDISTRIB;
      tr_schanuel_cube_device_place; TR_SCHANUEL_TENSOR_PRICE_OBJ_MAP_IN;
        TR_SCHANUEL_TENSOR_PRICE_RAW_OBJ_IN] THEN
    DISCH_TAC THEN
    ONCE_REWRITE_TAC[GSYM(MATCH_MP REAL_LE_LMUL_EQ (ASSUME `&0 < t`))] THEN
    TRANS_TAC REAL_LE_TRANS `&J * (beta + tr_schanuel_tensor_price_price_pull (k:A ring)
      (H:(real^2)layout#(idx->A)->real) (s:S->real^2) (TT:(S)layout#(idx->A)) - &1)` THEN
    ASM_SIMP_TAC[] THEN
    MATCH_MP_TAC(REAL_ARITH
     `j * (t * x) <= j * (t * y + c)
      ==> t * (j * (x - y)) <= j * c`) THEN
    ASM_SMT_TAC[REAL_LE_LMUL];
    TRANS_TAC REAL_LE_TRANS `&0` THEN CONJ_TAC THENL
     [MATCH_MP_TAC(REAL_ARITH `&0 <= j * (y - x) ==> j * (x - y) <= &0`) THEN
      MATCH_MP_TAC REAL_LE_MUL THEN ASM_REAL_ARITH_TAC;
      ASM_SMT_TAC[TR_SCHANUEL_TENSOR_PRICE_PRICE_NONNEG; SUM_POS_LE;
        tr_schanuel_cube_device_place; TR_SCHANUEL_TENSOR_PRICE_OBJ_MAP_IN;
          TR_SCHANUEL_TENSOR_PRICE_RAW_OBJ_IN]]]);;

let TR_SCHANUEL_TENSOR_HEIGHT_AMPLIFICATION_TRACK_ARITH_LEMMA = prove
 (`!a n x h e. &0 < a /\ &0 < n /\ n * x <= h + e
               ==> a * x <= (a * inv n) * h + a * inv n * e`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `(a * inv n) * h + a * inv n * e = a * ((h + e) / n)` SUBST1_TAC THENL
   [REWRITE_TAC[real_div] THEN REAL_ARITH_TAC; ALL_TAC] THEN
  ASM_SIMP_TAC[REAL_LE_LMUL_EQ; REAL_LE_RDIV_EQ] THEN ASM_REAL_ARITH_TAC);;

let TR_SCHANUEL_TENSOR_HEIGHT_AMPLIFICATION_HI_ARITH_LEMMA = prove
 (`!tt n j A Sg P beta cC cY.
        &0 < tt /\ &0 < n /\ &0 <= j /\ A <= j * (beta + &1) /\ Sg <= n * j /\
        tt * cC + ((beta + P) - &10) <= tt * cY
        ==> inv tt * A + (inv tt * inv n) * (n * j) * (P - &20) +
            &2 * inv tt * inv n * Sg <= j * (cY - cC)`,
  REPEAT STRIP_TAC THEN
  ONCE_REWRITE_TAC[GSYM(MATCH_MP REAL_LE_LMUL_EQ (ASSUME `&0 < tt`))] THEN
  SUBGOAL_THEN
   `tt * (inv tt * A + (inv tt * inv n) * (n * j) * (P - &20) +
          &2 * inv tt * inv n * Sg) =
    A + j * (P - &20) + &2 * (inv n * Sg)`
  SUBST1_TAC THENL
   [UNDISCH_TAC `&0 < tt` THEN UNDISCH_TAC `&0 < n` THEN CONV_TAC REAL_FIELD;
    ALL_TAC] THEN
  SUBGOAL_THEN `inv n * Sg <= j` ASSUME_TAC THENL
   [TRANS_TAC REAL_LE_TRANS `inv n * (n * j)` THEN CONJ_TAC THENL
     [MATCH_MP_TAC REAL_LE_LMUL THEN ASM_SIMP_TAC[REAL_LE_INV_EQ; REAL_LT_IMP_LE];
      MATCH_MP_TAC REAL_EQ_IMP_LE THEN UNDISCH_TAC `&0 < n` THEN CONV_TAC REAL_FIELD];
    ALL_TAC] THEN
  ASM_SMT_TAC[REAL_LE_LMUL]);;

let TR_SCHANUEL_TENSOR_HEIGHT_AMPLIFICATION_UPPER_LEMMA = prove
 (`!(k:A ring) (H:(real^2)layout#(idx->A)->real) (Bs:B->bool) U beta C
    (s:S->real^2) TT Ls N J (Tl:E->bool) (tile:E->S->X) sc D C' Y
    (t:idx->bool) (f:B->idx) (p:(idx)layout#(idx->A)->real).
        tr_schanuel_cube_good k H Bs U beta C s TT Ls N J Tl tile sc /\
        tr_schanuel_tensor_price_raw k sc /\
        0 < N /\ FINITE Tl /\ CARD Tl = N * J /\ FINITE Bs /\
        (!x. x IN Ls ==> x IN tr_schanuel_tensor_price_obj k) /\
        FINITE t /\ ~(t = {}) /\ (!a. a IN Bs ==> f a IN t) /\
        tr_schanuel_tensor_price_is_price k p /\
        tr_schanuel_tensor_height_boundary_bound k Bs U
          (beta + tr_schanuel_tensor_price_price_pull k H s TT) (&C) D C' Y
          (tr_schanuel_tensor_price_price_pull k p f)
        ==> ?(q:(idx+X)layout#(idx->A)->real) sca (er:E->real).
              tr_schanuel_tensor_price_is_price k q /\ &0 <= sca /\
              (!y. y IN tr_schanuel_tensor_price_obj k /\
                   tr_schanuel_tensor_price_obj_supp k y SUBSET t
                   ==> tr_schanuel_tensor_price_price_pull k q INL y = p y) /\
              (!i x. i IN Tl /\ x IN Ls
                     ==> tr_schanuel_tensor_price_price_pull k q
                           (tr_schanuel_cube_sum_map f (\x:X. x))
                           (tr_schanuel_cube_device_place (:B) k tile i x) <=
                         sca * tr_schanuel_tensor_price_price_pull k H s x + er i) /\
              tr_schanuel_tensor_price_price_pull k q
                (tr_schanuel_cube_sum_map f (\x:X. x))
                (tr_schanuel_tensor_price_raw_obj k sc) +
              sum Tl (\i. sca * (tr_schanuel_tensor_price_price_pull k H s TT - &20) +
                          &2 * er i) <=
              &J * (tr_schanuel_tensor_price_price_pay
                      (tr_schanuel_tensor_price_price_pull k p f) Y -
                    tr_schanuel_tensor_price_price_pay
                      (tr_schanuel_tensor_price_price_pull k p f) C')`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [tr_schanuel_cube_good]) THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 (LABEL_TAC "up") (LABEL_TAC "rough")))) THEN
  SUBGOAL_THEN `&0 < &N` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[REAL_OF_NUM_LT]; ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [tr_schanuel_tensor_height_boundary_bound]) THEN
  DISCH_THEN(DISJ_CASES_THEN2
    (X_CHOOSE_THEN `tt:real` STRIP_ASSUME_TAC) STRIP_ASSUME_TAC) THENL
   [USE_THEN "up" (MP_TAC o SPECL
     [`t:idx->bool`; `f:B->idx`;
      `tr_schanuel_tensor_price_price_scale k (p:(idx)layout#(idx->A)->real) tt`]) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[TR_SCHANUEL_TENSOR_PRICE_PRICE_SCALE; REAL_LT_IMP_LE;
                   TR_SCHANUEL_TENSOR_HEIGHT_AMPLIFICATION_PULL_SCALE_LEMMA];
      ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `q0:(idx+X)layout#(idx->A)->real`
      (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "agree")
        (CONJUNCTS_THEN2 ASSUME_TAC
          (X_CHOOSE_THEN `e:E->real` STRIP_ASSUME_TAC))))) THEN
    MAP_EVERY EXISTS_TAC
     [`tr_schanuel_tensor_price_price_scale k (q0:(idx+X)layout#(idx->A)->real)
         (inv tt)`;
      `inv tt * inv(&N)`; `\i:E. inv tt * inv(&N) * (e:E->real) i`] THEN
    REWRITE_TAC[TR_SCHANUEL_TENSOR_HEIGHT_AMPLIFICATION_PULL_SCALE_LEMMA] THEN
    ASM_SIMP_TAC[TR_SCHANUEL_TENSOR_PRICE_PRICE_SCALE; REAL_LE_INV_EQ; REAL_LT_IMP_LE;
                 REAL_LE_MUL; TR_SCHANUEL_TENSOR_PRICE_BASIC_SCALE_APPLY;
                 TR_SCHANUEL_TENSOR_PRICE_RAW_OBJ_IN] THEN
    REPEAT CONJ_TAC THENL
     [REPEAT STRIP_TAC THEN
      ASM_SIMP_TAC[REAL_MUL_ASSOC; REAL_MUL_LINV; REAL_LT_IMP_NZ; REAL_MUL_LID];
      ASM_SMT_TAC[tr_schanuel_cube_device_place; TR_SCHANUEL_TENSOR_PRICE_OBJ_MAP_IN;
        TR_SCHANUEL_TENSOR_PRICE_BASIC_SCALE_APPLY;
        TR_SCHANUEL_TENSOR_HEIGHT_AMPLIFICATION_TRACK_ARITH_LEMMA; REAL_LT_INV_EQ];
      ASM_SIMP_TAC[SUM_ADD; SUM_CONST; SUM_LMUL; GSYM REAL_OF_NUM_MUL;
        TR_SCHANUEL_TENSOR_HEIGHT_AMPLIFICATION_HI_ARITH_LEMMA; REAL_POS]];
    USE_THEN "rough" (MP_TAC o C MATCH_MP
      (ASSUME `tr_schanuel_tensor_price_is_price k (p:(idx)layout#(idx->A)->real)`) o
      SPEC `f:B->idx`) THEN
    DISCH_THEN(X_CHOOSE_THEN `q0:(idx+X)layout#(idx->A)->real` STRIP_ASSUME_TAC) THEN
    MAP_EVERY EXISTS_TAC
     [`q0:(idx+X)layout#(idx->A)->real`; `&0`; `\i:E. &0`] THEN
    ASM_REWRITE_TAC[REAL_LE_REFL; REAL_MUL_LZERO; REAL_MUL_RZERO; REAL_ADD_RID;
                    SUM_0] THEN
    CONJ_TAC THENL
     [ASM_SMT_TAC[];
      TRANS_TAC REAL_LE_TRANS `&C * &J * tr_schanuel_tensor_price_price_width k
        (p:(idx)layout#(idx->A)->real) Bs (f:B->idx)` THEN
      ASM_REWRITE_TAC[] THEN
      UNDISCH_TAC
       `tr_schanuel_tensor_price_price_pay
          (tr_schanuel_tensor_price_price_pull k (p:(idx)layout#(idx->A)->real)
             (f:B->idx)) C' +
        &C * tr_schanuel_tensor_price_price_width k
               (tr_schanuel_tensor_price_price_pull k p f) Bs (\a. a) <=
        tr_schanuel_tensor_price_price_pay (tr_schanuel_tensor_price_price_pull k p f) Y` THEN
      ASM_SIMP_TAC[TR_SCHANUEL_TENSOR_PRICE_PRICE_WIDTH_PULL; ETA_AX] THEN
      DISCH_TAC THEN
      MATCH_MP_TAC(REAL_ARITH `j * (c * w) <= j * (y - x) ==> c * j * w <= j * (y - x)`) THEN
      MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REAL_ARITH_TAC]]);;

let TR_SCHANUEL_TENSOR_HEIGHT_AMPLIFICATION_GRID_POWER_LEMMA = prove
 (`!(k:A ring) (H:(real^2)layout#(idx->A)->real) (s0:S->bool) (s:S->real^2)
    tile0 tests slope (Tl:E->bool) (tile:E->S->X) (sc:(B+X)layout#(idx->A)) C N J
    (pr:((idx)layout#(idx->A)->real)->(idx+X)layout#(idx->A)->real) sca
    (er:((idx)layout#(idx->A)->real)->E->real) (f:B->idx) a bb.
        number_field k /\
        tr_schanuel_tensor_height_price_defect (:idx+X) (:(idx)layout#(idx->A)->real) k s0
          (tr_schanuel_tensor_price_price_pull k H s) tile0 tests slope /\
        tr_schanuel_tensor_price_raw k sc /\ FINITE Tl /\ CARD Tl = N * J /\
        (!x. x IN tr_tensor_layout_fmt (FST sc)
             ==> SND sc x = ring_0 k \/ SND sc x = ring_1 k) /\
        CARD {x | x IN tr_tensor_layout_fmt (FST sc) /\ ~(SND sc x = ring_0 k)}
        <= 2 EXP (C * J) /\
        &C - &N <= a /\
        tr_schanuel_tensor_height_weighted_prices k (tr_schanuel_tensor_price_price k)
          pr (\p. sca p * slope) /\
        (!p. p IN tr_schanuel_tensor_price_price k ==> &0 <= sca p) /\
        (!p i x. p IN tr_schanuel_tensor_price_price k /\ i IN Tl /\ x IN tests
                 ==> tr_schanuel_tensor_price_price_pull k (pr p)
                       (tr_schanuel_cube_sum_map f (\x:X. x))
                       (tr_schanuel_cube_device_place (:B) k tile i x) <=
                     sca p * tr_schanuel_tensor_price_price_pull k H s x + er p i) /\
        (!p. p IN tr_schanuel_tensor_price_price k
             ==> tr_schanuel_tensor_price_price_pull k (pr p)
                   (tr_schanuel_cube_sum_map f (\x:X. x))
                   (tr_schanuel_tensor_price_raw_obj k sc) +
                 sum Tl (\i. sca p * (tr_schanuel_tensor_price_price_pull k H s tile0 -
                                      &20) + &2 * er p i) <= bb p)
        ==> tr_schanuel_tensor_height_power_bound k (tr_schanuel_tensor_price_price k)
              pr (\p. sca p * slope)
              (tr_schanuel_tensor_price_obj_map k (tr_schanuel_cube_sum_map f (\x:X. x))
                 (tr_schanuel_tensor_price_obj_mul k
                    (tr_schanuel_tensor_price_raw_obj k sc)
                    (tr_schanuel_tensor_price_obj_product k Tl
                       (\i. tr_schanuel_cube_device_place (:B) k tile i tile0))))
              (&J * a) bb`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 MP_TAC STRIP_ASSUME_TAC)) THEN
  REWRITE_TAC[tr_schanuel_tensor_height_price_defect] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "bond"))))))) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP TR_SCHANUEL_TENSOR_HEIGHT_SPAN_NF_LEMMA) THEN
  ABBREV_TAC `F0 = tr_schanuel_cube_sum_map (f:B->idx) (\x:X. x)` THEN
  SUBGOAL_THEN
   `!i x. x IN tr_schanuel_tensor_price_obj k
          ==> tr_schanuel_tensor_price_obj_map k (F0:B+X->idx+X)
                (tr_schanuel_cube_device_place (:B) k (tile:E->S->X) i
                   (x:(S)layout#(idx->A))) =
              tr_schanuel_tensor_price_obj_map k (\a. INR (tile i a):idx+X) x`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN REWRITE_TAC[tr_schanuel_cube_device_place;
      TR_SCHANUEL_TENSOR_PRICE_OBJ_MAP_MAP] THEN
    EXPAND_TAC "F0" THEN REWRITE_TAC[tr_schanuel_cube_sum_map];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!i. tr_schanuel_cube_device_place (:B) k (tile:E->S->X) i
          (tile0:(S)layout#(idx->A)) IN tr_schanuel_tensor_price_obj k`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[tr_schanuel_cube_device_place; TR_SCHANUEL_TENSOR_PRICE_OBJ_MAP_IN];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `tr_schanuel_tensor_price_raw_obj k (sc:(B+X)layout#(idx->A)) IN
    tr_schanuel_tensor_price_obj k`
  ASSUME_TAC THENL [ASM_SIMP_TAC[TR_SCHANUEL_TENSOR_PRICE_RAW_OBJ_IN]; ALL_TAC] THEN
  ASM_SIMP_TAC[TR_SCHANUEL_TENSOR_PRICE_OBJ_MAP_MUL; TR_SCHANUEL_TENSOR_PRICE_OBJ_PRODUCT_IN;
               TR_SCHANUEL_TENSOR_PRICE_BASIC_OBJ_MAP_PRODUCT] THEN
  MATCH_MP_TAC TR_SCHANUEL_TENSOR_HEIGHT_POWER_BOUND_MONO THEN
  EXISTS_TAC `&(C * J) + sum (Tl:E->bool) (\i. -- &1)` THEN
  EXISTS_TAC
   `\p. (pr:((idx)layout#(idx->A)->real)->(idx+X)layout#(idx->A)->real) p
          (tr_schanuel_tensor_price_obj_map k (F0:B+X->idx+X)
             (tr_schanuel_tensor_price_raw_obj k (sc:(B+X)layout#(idx->A)))) +
        sum (Tl:E->bool)
          (\i. sca p * (tr_schanuel_tensor_price_price_pull (k:A ring) (H:(real^2)layout#(idx->A)->real) (s:S->real^2) (tile0:(S)layout#(idx->A)) - &20) +
               &2 * (er:((idx)layout#(idx->A)->real)->E->real) p i)` THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC TR_SCHANUEL_TENSOR_HEIGHT_POWER_BOUND_MUL THEN
    ASM_SIMP_TAC[TR_SCHANUEL_TENSOR_PRICE_OBJ_MAP_IN;
                 TR_SCHANUEL_TENSOR_PRICE_OBJ_PRODUCT_IN] THEN
    CONJ_TAC THENL
     [REWRITE_TAC[GSYM TR_SCHANUEL_TENSOR_PRICE_RAW_MAP_OBJ;
                  tr_schanuel_tensor_price_raw_map] THEN
      MATCH_MP_TAC TR_SCHANUEL_TENSOR_HEIGHT_AMPLIFICATION_BOND_SPARSE_LEMMA THEN
      ASM_REWRITE_TAC[TR_TENSOR_LAYOUT_REL_MAP] THEN
      UNDISCH_TAC `tr_schanuel_tensor_price_raw k (sc:(B+X)layout#(idx->A))` THEN
      REWRITE_TAC[tr_schanuel_tensor_price_raw; TR_TENSOR_LAYOUT_REL_MAP];
      ALL_TAC] THEN
    MATCH_MP_TAC TR_SCHANUEL_TENSOR_HEIGHT_POWER_BOUND_PROD THEN ASM_REWRITE_TAC[] THEN
    X_GEN_TAC `j:E` THEN DISCH_TAC THEN
    ASM_SIMP_TAC[TR_SCHANUEL_TENSOR_PRICE_OBJ_MAP_IN] THEN
    USE_THEN "bond" MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
    REPEAT GEN_TAC THEN
    STRIP_TAC THEN
    SUBGOAL_THEN `(x:(S)layout#(idx->A)) IN tr_schanuel_tensor_price_obj k`
    ASSUME_TAC THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
    FIRST_X_ASSUM((fun th -> REWRITE_TAC[GSYM(MATCH_MP th
      (ASSUME `(x:(S)layout#(idx->A)) IN tr_schanuel_tensor_price_obj k`))])) THEN
    SUBGOAL_THEN
     `tr_schanuel_cube_device_place (:B) k (tile:E->S->X) j
        (x:(S)layout#(idx->A)) IN tr_schanuel_tensor_price_obj k`
    ASSUME_TAC THENL
     [ASM_SIMP_TAC[tr_schanuel_cube_device_place; TR_SCHANUEL_TENSOR_PRICE_OBJ_MAP_IN];
      ALL_TAC] THEN
    ASM_SIMP_TAC[GSYM TR_SCHANUEL_TENSOR_PRICE_BASIC_PULL_APPLY];
    ASM_SIMP_TAC[SUM_CONST; GSYM REAL_OF_NUM_MUL] THEN
    MATCH_MP_TAC(REAL_ARITH `j * (c - n) <= j * a ==> c * j + (n * j) * -- &1 <= j * a`) THEN
    MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REWRITE_TAC[REAL_POS];
    X_GEN_TAC `p:(idx)layout#(idx->A)->real` THEN DISCH_TAC THEN REWRITE_TAC[] THEN
    FIRST_X_ASSUM(MP_TAC o C MATCH_MP (ASSUME
      `(p:(idx)layout#(idx->A)->real) IN tr_schanuel_tensor_price_price k`)) THEN
    ASM_SIMP_TAC[TR_SCHANUEL_TENSOR_PRICE_BASIC_PULL_APPLY]]);;

let TR_SCHANUEL_TENSOR_HEIGHT_AMPLIFICATION_GRID_FINANCE_LEMMA = prove
 (`!(k:A ring) (H:(real^2)layout#(idx->A)->real) (s0:S->bool) (s:S->real^2)
    tile0 tests slope (Bs:B->bool) (b:B->real^2) U beta C D C' Y
    (t:idx->bool) (f:B->idx).
        number_field k /\ tr_schanuel_tensor_price_is_price k H /\
        tr_schanuel_tensor_height_price_defect (:idx+X) (:(idx)layout#(idx->A)->real) k s0
          (tr_schanuel_tensor_price_price_pull k H s) tile0 tests slope /\
        tr_schanuel_cube_outline k H Bs b U beta /\
        (!n. ?N J (Tl:E->bool) (Xs:X->bool) (tile:E->S->X) sc.
               tr_schanuel_cube_device k s0 Bs N J Tl Xs tile sc /\ n <= N /\
               tr_schanuel_cube_good k H Bs U beta C s tile0 tests N J Tl tile sc) /\
        D IN tr_schanuel_tensor_price_menu_on k Bs /\
        C' IN tr_schanuel_tensor_price_menu_on k Bs /\
        Y IN tr_schanuel_tensor_price_menu_on k Bs /\
        (!q. tr_schanuel_tensor_price_is_price k q
             ==> tr_schanuel_tensor_height_boundary_bound k Bs U
                   (beta + tr_schanuel_tensor_price_price_pull k H s tile0) (&C)
                   D C' Y q) /\
        FINITE t /\ ~(t = {}) /\ (!a. f a IN t)
        ==> tr_schanuel_tensor_height_finance (:idx+X) k t
              (IMAGE (tr_schanuel_tensor_price_obj_map k f) D)
              (IMAGE (tr_schanuel_tensor_price_obj_map k f) Y)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (LABEL_TAC "supply") (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (LABEL_TAC "off") STRIP_ASSUME_TAC))))))))) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP TR_SCHANUEL_TENSOR_HEIGHT_SPAN_NF_LEMMA) THEN
  SUBGOAL_THEN
   `(tile0:(S)layout#(idx->A)) IN tr_schanuel_tensor_price_obj k /\
    ~(tile0 = tr_schanuel_tensor_price_obj_zero k) /\
    (!x:(S)layout#(idx->A). x IN tests ==> x IN tr_schanuel_tensor_price_obj k) /\
    &0 <= slope`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[tr_schanuel_tensor_height_price_defect];
    ALL_TAC] THEN
  SUBGOAL_THEN `FINITE (Bs:B->bool)` ASSUME_TAC THENL
   [ASM_SMT_TAC[tr_schanuel_cube_outline]; ALL_TAC] THEN
  SUBGOAL_THEN
   `(D:(B)layout#(idx->A)->bool) IN tr_schanuel_tensor_price_menu k /\
    (C':(B)layout#(idx->A)->bool) IN tr_schanuel_tensor_price_menu k /\
    (Y:(B)layout#(idx->A)->bool) IN tr_schanuel_tensor_price_menu k`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[TR_SCHANUEL_TENSOR_PRICE_MENU_ON_PROPS]; ALL_TAC] THEN
  MATCH_MP_TAC TR_SCHANUEL_TENSOR_HEIGHT_FINANCE_CREDIT THEN
  EXISTS_TAC `IMAGE (tr_schanuel_tensor_price_obj_map k (f:B->idx))
                (C':(B)layout#(idx->A)->bool)` THEN
  ASM_SIMP_TAC[TR_SCHANUEL_TENSOR_HEIGHT_COMPARISON_IMAGE_ON_LEMMA;
    tr_schanuel_tensor_height_price_comparison] THEN
  X_GEN_TAC `a:real` THEN
  MP_TAC(SPEC `&C - a` REAL_ARCH_LT) THEN DISCH_THEN(X_CHOOSE_TAC `n0:num`) THEN
  USE_THEN "supply" (MP_TAC o SPEC `n0:num`) THEN
  REWRITE_TAC[tr_schanuel_cube_device] THEN
  DISCH_THEN(X_CHOOSE_THEN `N:num` (X_CHOOSE_THEN `J:num`
    (X_CHOOSE_THEN `Tl:E->bool` (X_CHOOSE_THEN `Xs:X->bool`
      (X_CHOOSE_THEN `tile:E->S->X`
        (X_CHOOSE_THEN `sc:(B+X)layout#(idx->A)` STRIP_ASSUME_TAC)))))) THEN
  MP_TAC(GEN `p:(idx)layout#(idx->A)->real` (REWRITE_RULE[IMP_CONJ] (INST
   [`tile0:(S)layout#(idx->A)`,`TT:(S)layout#(idx->A)`;
    `tests:(S)layout#(idx->A)->bool`,`Ls:(S)layout#(idx->A)->bool`]
   (SPEC_ALL TR_SCHANUEL_TENSOR_HEIGHT_AMPLIFICATION_UPPER_LEMMA)))) THEN
  ASM_SIMP_TAC[TR_SCHANUEL_TENSOR_PRICE_PRICE_PULL] THEN
  DISCH_THEN(X_CHOOSE_THEN
    `pr:((idx)layout#(idx->A)->real)->(idx+X)layout#(idx->A)->real`
    (X_CHOOSE_THEN `sca:((idx)layout#(idx->A)->real)->real`
      (X_CHOOSE_THEN `er:((idx)layout#(idx->A)->real)->E->real` (LABEL_TAC "up"))) o
    REWRITE_RULE[RIGHT_IMP_EXISTS_THM; SKOLEM_THM]) THEN
  EXISTS_TAC `J:num` THEN ASM_REWRITE_TAC[] THEN
  MAP_EVERY EXISTS_TAC
   [`INL:idx->idx+X`;
    `pr:((idx)layout#(idx->A)->real)->(idx+X)layout#(idx->A)->real`;
    `\p:(idx)layout#(idx->A)->real. sca p * slope`] THEN
  SUBGOAL_THEN
   `tr_schanuel_tensor_height_weighted_prices k (tr_schanuel_tensor_price_price k)
      (pr:((idx)layout#(idx->A)->real)->(idx+X)layout#(idx->A)->real)
      (\p. sca p * slope)`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[tr_schanuel_tensor_height_weighted_prices; TR_SCHANUEL_TENSOR_PRICE_PRICE_SPEC;
     REAL_LE_MUL];
    ALL_TAC] THEN
  ABBREV_TAC
   `Z = tr_schanuel_tensor_price_obj_mul k
          (tr_schanuel_tensor_price_raw_obj k (sc:(B+X)layout#(idx->A)))
          (tr_schanuel_tensor_price_obj_product k (Tl:E->bool)
             (\i. tr_schanuel_cube_device_place (:B) k (tile:E->S->X) i
                    (tile0:(S)layout#(idx->A))))` THEN
  SUBGOAL_THEN
   `(Z:(B+X)layout#(idx->A)) IN tr_schanuel_tensor_price_obj k /\
    ~(Z = tr_schanuel_tensor_price_obj_zero k)`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[TR_SCHANUEL_TENSOR_PRICE_OBJ_MUL_IN; TR_SCHANUEL_TENSOR_PRICE_RAW_OBJ_IN;
     TR_SCHANUEL_TENSOR_PRICE_OBJ_PRODUCT_IN; TR_SCHANUEL_TENSOR_PRICE_OBJ_MUL_EQ_ZERO;
     TR_SCHANUEL_TENSOR_PRICE_BASIC_OBJ_PRODUCT_NE_ZERO; tr_schanuel_cube_device_place;
       TR_SCHANUEL_TENSOR_PRICE_OBJ_MAP_IN; TR_SCHANUEL_TENSOR_PRICE_OBJ_MAP_EQ_ZERO];
    ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [REWRITE_TAC[injectivity "sum"];
    ASM_REWRITE_TAC[];
    USE_THEN "up" (fun th -> MESON_TAC[th; TR_SCHANUEL_TENSOR_PRICE_PRICE_SPEC]);
    ALL_TAC] THEN
  EXISTS_TAC `{tr_schanuel_tensor_price_obj_map k (tr_schanuel_cube_sum_map (f:B->idx) (\x:X. x))
                 (Z:(B+X)layout#(idx->A))}` THEN
  REPEAT CONJ_TAC THENL
   [ASM_SIMP_TAC[GSYM(INST_TYPE [`:idx+X`,`:S`] TR_SCHANUEL_TENSOR_PRICE_MENU_ON_UNIV);
      TR_SCHANUEL_TENSOR_PRICE_MENU_SINGLE; TR_SCHANUEL_TENSOR_PRICE_OBJ_MAP_IN;
      TR_SCHANUEL_TENSOR_PRICE_OBJ_MAP_EQ_ZERO; SUBSET_UNIV];
    MATCH_MP_TAC TR_SCHANUEL_TENSOR_HEIGHT_UNIFORM_BOUND_SINGLETON THEN EXPAND_TAC "Z" THEN
    MATCH_MP_TAC TR_SCHANUEL_TENSOR_HEIGHT_AMPLIFICATION_GRID_POWER_LEMMA THEN
    MAP_EVERY EXISTS_TAC
     [`H:(real^2)layout#(idx->A)->real`; `s0:S->bool`; `s:S->real^2`;
      `tests:(S)layout#(idx->A)->bool`; `C:num`; `N:num`;
      `er:((idx)layout#(idx->A)->real)->E->real`] THEN
    ASM_SMT_TAC[tr_schanuel_cube_good; TR_SCHANUEL_TENSOR_PRICE_PRICE_SPEC;
      TR_SCHANUEL_TENSOR_PRICE_PRICE_PAY_PULL];
    X_GEN_TAC `q:(idx+X)layout#(idx->A)->real` THEN DISCH_TAC THEN
    ASM_SIMP_TAC[TR_SCHANUEL_TENSOR_PRICE_PRICE_PAY_SINGLE;
      GSYM TR_SCHANUEL_TENSOR_PRICE_PRICE_PAY_PULL; TR_SCHANUEL_TENSOR_PRICE_PRICE_PULL] THEN
    SUBGOAL_THEN
     `tr_schanuel_tensor_price_price_pull k
        (tr_schanuel_tensor_price_price_pull k (q:(idx+X)layout#(idx->A)->real) INL)
        (f:B->idx) =
      tr_schanuel_tensor_price_price_pull k
        (tr_schanuel_tensor_price_price_pull k q
           (tr_schanuel_cube_sum_map f (\x:X. x))) INL`
    SUBST1_TAC THENL
     [REWRITE_TAC[GSYM TR_SCHANUEL_TENSOR_PRICE_PRICE_PULL_COMP] THEN
      AP_TERM_TAC THEN REWRITE_TAC[tr_schanuel_cube_sum_map];
      ALL_TAC] THEN
    ASM_SIMP_TAC[GSYM TR_SCHANUEL_TENSOR_PRICE_BASIC_PULL_APPLY] THEN EXPAND_TAC "Z" THEN
    MATCH_MP_TAC TR_SCHANUEL_TENSOR_HEIGHT_AMPLIFICATION_LOWER_LEMMA THEN
    ASM_SMT_TAC[TR_SCHANUEL_TENSOR_PRICE_PRICE_PULL]]);;

let TR_SCHANUEL_TENSOR_HEIGHT_FENCE_SQUARE = prove
 (`!(k:A ring) (H:(real^2)layout#(idx->A)->real).
        number_field k /\ tr_schanuel_tensor_price_is_price k H /\
        (!a b. tr_schanuel_tensor_price_price_d k H a b = dist(a,b)) /\
        tr_schanuel_cube_square (:S) (:B) (:E) (:X) k H
        ==> !(s0:S->bool) (s:S->real^2).
              FINITE s0 /\ ~(s0 = {})
              ==> tr_schanuel_tensor_height_finite_obstruction k s0
                    (tr_schanuel_tensor_price_price_pull k H s)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP TR_SCHANUEL_TENSOR_HEIGHT_SPAN_NF_LEMMA) THEN
  MATCH_MP_TAC(INST_TYPE [`:idx+X`,`:T`; `:(idx)layout#(idx->A)->real`,`:I`]
    TR_SCHANUEL_TENSOR_HEIGHT_FENCE_OF_NO_DISCOUNT) THEN
  ASM_SIMP_TAC[TR_SCHANUEL_TENSOR_PRICE_PRICE_PULL] THEN
  MAP_EVERY X_GEN_TAC
   [`tile0:(S)layout#(idx->A)`; `tests:(S)layout#(idx->A)->bool`; `slope:real`] THEN
  DISCH_TAC THEN
  SUBGOAL_THEN
   `tile0 IN tr_schanuel_tensor_price_obj (k:A ring) /\
    tr_schanuel_tensor_price_obj_supp k tile0 SUBSET (s0:S->bool) /\
    FINITE tests /\
    (!x. x IN tests
         ==> x IN tr_schanuel_tensor_price_obj k /\
             tr_schanuel_tensor_price_obj_supp k x SUBSET s0)`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[tr_schanuel_tensor_height_price_defect];
    ALL_TAC] THEN
  UNDISCH_TAC `tr_schanuel_cube_square (:S) (:B) (:E) (:X) (k:A ring)
                 (H:(real^2)layout#(idx->A)->real)` THEN
  REWRITE_TAC[tr_schanuel_cube_square] THEN
  DISCH_THEN(MP_TAC o SPECL
   [`s0:S->bool`; `s:S->real^2`; `tile0:(S)layout#(idx->A)`;
    `tests:(S)layout#(idx->A)->bool`]) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `Bs:B->bool` (X_CHOOSE_THEN `b:B->real^2`
    (X_CHOOSE_THEN `U:((B)layout#(idx->A)->real)->bool`
      (X_CHOOSE_THEN `beta:real` (X_CHOOSE_THEN `C:num`
        (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "supply"))))))) THEN
  FIRST_ASSUM(MP_TAC o REWRITE_RULE[tr_schanuel_cube_outline] o
    check (fun th -> can (find_term ((=) `tr_schanuel_cube_outline:A ring->((real^2)layout#(idx->A)->real)->(B->bool)->(B->real^2)->(((B)layout#(idx->A)->real)->bool)->real->bool`)) (concl th))) THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 (X_CHOOSE_THEN `i:B` (X_CHOOSE_THEN `j:B` STRIP_ASSUME_TAC))
      (CONJUNCTS_THEN2 (LABEL_TAC "nbhd") ASSUME_TAC)))) THEN
  MP_TAC(ISPECL
   [`k:A ring`; `Bs:B->bool`;
    `tr_schanuel_tensor_price_price_pull k (H:(real^2)layout#(idx->A)->real)
       (b:B->real^2)`;
    `i:B`; `j:B`; `U:((B)layout#(idx->A)->real)->bool`;
    `beta + tr_schanuel_tensor_price_price_pull k (H:(real^2)layout#(idx->A)->real)
              (s:S->real^2) (tile0:(S)layout#(idx->A))`;
    `&C:real`] TR_SCHANUEL_TENSOR_HEIGHT_COUPONS) THEN
  ANTS_TAC THENL
   [ASM_SMT_TAC[TR_SCHANUEL_TENSOR_PRICE_PRICE_PULL; TR_SCHANUEL_TENSOR_PRICE_PRICE_D_PULL;
      TR_SCHANUEL_TENSOR_PRICE_PRICE_NONNEG];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `D:(B)layout#(idx->A)->bool`
    (X_CHOOSE_THEN `C':(B)layout#(idx->A)->bool`
      (X_CHOOSE_THEN `Y:(B)layout#(idx->A)->bool` STRIP_ASSUME_TAC))) THEN
  SUBGOAL_THEN
   `tr_schanuel_tensor_price_price_pay
      (tr_schanuel_tensor_price_price_pull k (H:(real^2)layout#(idx->A)->real)
         (b:B->real^2)) D <=
    tr_schanuel_tensor_price_price_pay
      (tr_schanuel_tensor_price_price_pull k H b) Y`
  MP_TAC THENL
   [MATCH_MP_TAC TR_SCHANUEL_TENSOR_PRICE_PRICE_PAY_TX THEN
    EXISTS_TAC `k:A ring` THEN
    ASM_SIMP_TAC[TR_SCHANUEL_TENSOR_PRICE_PRICE_PULL; TR_SCHANUEL_TENSOR_PRICE_MENU_ON_PROPS] THEN
    MATCH_MP_TAC(INST_TYPE [`:idx+X`,`:T`] TR_SCHANUEL_TENSOR_HEIGHT_FINANCE_TX) THEN
    ASM_SMT_TAC[TR_SCHANUEL_TENSOR_HEIGHT_AMPLIFICATION_GRID_FINANCE_LEMMA;
      TR_SCHANUEL_TENSOR_PRICE_MENU_ON_PROPS];
    ASM_REAL_ARITH_TAC]);;
