(* ========================================================================= *)
(* Span bounds for restrictions of tensor powers. The charge of              *)
(* polynomially many terms, weighted prices (prices with nonnegative         *)
(* slopes) and their price cut, power bounds (a nonzero object is a          *)
(* restriction of a tensor whose powers have local expansions at mass n a,   *)
(* polynomial overhead and bill n b), their closure properties (zero,        *)
(* monotonicity, restriction, products, the unit, finite products, powers),  *)
(* the trivial bound from local bounds, the crude bound after any site       *)
(* relabelling, and their liquidity (span bounds of the object and of large  *)
(* powers at small overhead rates).                                          *)
(*                                                                           *)
(*   tr_schanuel_tensor_height_charge d n         the charge                 *)
(*   tr_schanuel_tensor_height_weighted_prices k Is pr sl                    *)
(*                                weighted prices                            *)
(*   tr_schanuel_tensor_height_weighted_prices_within Is pr sl b             *)
(*                                their price cut                            *)
(*   tr_schanuel_tensor_height_power_bound k Is pr sl x a b                  *)
(*                                a power bound of x (mass a, bill b)        *)
(*                                                                           *)
(* Encoding (Tensor/tr_schanuel_tensor_height_span.ml,                       *)
(* Tensor/tr_schanuel_tensor_height_signs.ml,                                *)
(* Tensor/tr_tensor_price_sums.ml).                                          *)
(* - The charge is taken over the set of the numbers below n + 1.            *)
(* - Weighted prices are the data of an index set Is:I->bool (the set        *)
(*   tr_schanuel_tensor_price_price k where the indices are prices) and      *)
(*   the functions pr and sl:I->real, with the predicate                     *)
(*   tr_schanuel_tensor_height_weighted_prices (pr i a price and 0 <= sl i   *)
(*   on Is). Quantifiers over the indices range over Is.                     *)
(* - tr_schanuel_tensor_height_power_bound: the tensor is a raw pair (L,v)   *)
(*   (values in the carrier); restriction is                                 *)
(*   tr_schanuel_tensor_price_obj_res; the powers are tr_tensor_layout_pow   *)
(*   and tr_tensor_tpow k.                                                   *)
(* - TR_SCHANUEL_TENSOR_HEIGHT_POWER_BOUND_CRUDE is stated at fixed types T  *)
(*   (sites) and J (indices) of the theorem (the users use one T and one     *)
(*   J); the mass a is chosen before the weighted prices and the site map.   *)
(* - TR_SCHANUEL_TENSOR_HEIGHT_POWER_BOUND_LIQUID, _LIQUID_POW: the site     *)
(*   type need not be finite: the supports of layouts are finite (the        *)
(*   polynomial overhead uses the sites of the supports).                    *)
(* - Finite products are tr_schanuel_tensor_price_obj_product k t x over a   *)
(*   FINITE set t of any type; powers of objects are                         *)
(*   tr_schanuel_tensor_price_obj_pow.                                       *)
(* - The theorems TR_SCHANUEL_TENSOR_HEIGHT_POWERS_..._LEMMA are auxiliary.  *)
(* Arithmetic priority: real.                                                *)
(* ========================================================================= *)
(* Pruned for this repository: 37 of the 40 theorems of this file are kept.  *)

type_invention_error := false;;
needs "Tensor/tr_schanuel_tensor_height_span.ml";;
needs "Tensor/tr_schanuel_tensor_height_signs.ml";;
needs "Tensor/tr_tensor_price_sums.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* The charge.                                                               *)
(* ------------------------------------------------------------------------- *)

let tr_schanuel_tensor_height_charge = new_definition
 `tr_schanuel_tensor_height_charge (d:num) (n:num) =
    &d * tr_tensor_bits {i:num | i < n + 1}`;;

let TR_SCHANUEL_TENSOR_HEIGHT_CHARGE_NONNEG = prove
 (`!d n. &0 <= tr_schanuel_tensor_height_charge d n`,
  ASM_SMT_TAC[tr_schanuel_tensor_height_charge; REAL_POS; TR_TENSOR_BITS_NONNEG; REAL_LE_MUL]);;

let TR_SCHANUEL_TENSOR_HEIGHT_CHARGE_ADD = prove
 (`!d e n. tr_schanuel_tensor_height_charge (d + e) n =
           tr_schanuel_tensor_height_charge d n +
           tr_schanuel_tensor_height_charge e n`,
  ASM_SMT_TAC[tr_schanuel_tensor_height_charge]);;

let TR_SCHANUEL_TENSOR_HEIGHT_TWO_CHARGE = prove
 (`!d n. &2 rpow tr_schanuel_tensor_height_charge d n = &(n + 1) pow d`,
  REPEAT GEN_TAC THEN REWRITE_TAC[tr_schanuel_tensor_height_charge] THEN
  ONCE_REWRITE_TAC[REAL_MUL_SYM] THEN
  SIMP_TAC[GSYM RPOW_RPOW; REAL_ARITH `&0 <= &2`] THEN
  SUBGOAL_THEN `&2 rpow tr_tensor_bits {i:num | i < n + 1} = &(n + 1)`
  SUBST1_TAC THENL
   [MP_TAC(ISPEC `{i:num | i < n + 1}` TR_TENSOR_RPOW_BITS) THEN
    REWRITE_TAC[FINITE_NUMSEG_LT; CARD_NUMSEG_LT] THEN
    DISCH_THEN MATCH_MP_TAC THEN
    REWRITE_TAC[EXTENSION; NOT_IN_EMPTY; IN_ELIM_THM; NOT_FORALL_THM] THEN
    EXISTS_TAC `0` THEN ARITH_TAC;
    REWRITE_TAC[RPOW_POW]]);;

let TR_SCHANUEL_TENSOR_HEIGHT_EVENTUALLY_CHARGE_LE = prove
 (`!d e. &0 < e
         ==> ?N. !n. N <= n ==> tr_schanuel_tensor_height_charge d n <= e * &n`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(X_CHOOSE_TAC `N:num` o SPEC `d:num` o
    MATCH_MP (ONCE_REWRITE_RULE[SWAP_FORALL_THM] TR_TENSOR_EVENTUALLY_POLY_LE)) THEN
  EXISTS_TAC `N:num` THEN ASM_SMT_TAC[TR_SCHANUEL_TENSOR_HEIGHT_TWO_CHARGE; RPOW_MONO_LE_EQ]);;

(* ------------------------------------------------------------------------- *)
(* Weighted prices, the price cut and power bounds.                          *)
(* ------------------------------------------------------------------------- *)

let tr_schanuel_tensor_height_weighted_prices = new_definition
 `tr_schanuel_tensor_height_weighted_prices (k:A ring) (Is:I->bool)
     (pr:I->(S)layout#(idx->A)->real) (sl:I->real) <=>
    !i. i IN Is ==> tr_schanuel_tensor_price_is_price k (pr i) /\ &0 <= sl i`;;

let tr_schanuel_tensor_height_weighted_prices_within = new_definition
 `tr_schanuel_tensor_height_weighted_prices_within (Is:I->bool)
     (pr:I->(S)layout#(idx->A)->real) (sl:I->real) (b:I->real) =
    \x (j:int). !i. i IN Is ==> pr i x + sl i * real_of_int j <= b i`;;

let tr_schanuel_tensor_height_power_bound = new_definition
 `tr_schanuel_tensor_height_power_bound (k:A ring) (Is:I->bool)
     (pr:I->(S)layout#(idx->A)->real) (sl:I->real) (x:(S)layout#(idx->A))
     (a:real) (b:I->real) <=>
    ~(x = tr_schanuel_tensor_price_obj_zero k)
    ==> ?(L:(S)layout) (v:idx->A).
          tr_schanuel_tensor_price_raw k (L,v) /\
          tr_schanuel_tensor_price_obj_res k
            (tr_schanuel_tensor_price_raw_obj k (L,v)) x /\
          ?d. !n. tr_schanuel_tensor_height_local_expansion k
                    (tr_tensor_layout_pow L n) (tr_tensor_tpow k v n) (&n * a)
                    (tr_schanuel_tensor_height_charge d n)
                    (tr_schanuel_tensor_height_weighted_prices_within Is pr sl (\i. &n * b i))`;;

let TR_SCHANUEL_TENSOR_HEIGHT_POWERS_RAW_POWER_LEMMA = prove
 (`!(k:A ring) (L:(S)layout) v n.
        tr_schanuel_tensor_price_raw_power k (L,v) n =
        (tr_tensor_layout_pow L n,tr_tensor_tpow k v n)`,
  REWRITE_TAC[tr_schanuel_tensor_price_raw_power; tr_schanuel_tensor_price_raw_pi;
              tr_tensor_layout_pow; tr_tensor_tpow]);;

let TR_SCHANUEL_TENSOR_HEIGHT_POWERS_TPOW_CARRIER_LEMMA = prove
 (`!(k:A ring) (L:(S)layout) v n.
        (!x. x IN tr_tensor_layout_fmt L ==> v x IN ring_carrier k)
        ==> !x. x IN tr_tensor_layout_fmt (tr_tensor_layout_pow L n)
                ==> tr_tensor_tpow k v n x IN ring_carrier k`,
  REWRITE_TAC[TR_TENSOR_TPOW_APPLY; RING_PRODUCT]);;

let TR_SCHANUEL_TENSOR_HEIGHT_POWERS_LE_CONGR_LEMMA = prove
 (`!(k:A ring) (L:(S)layout) v v' a b W.
        tr_schanuel_tensor_height_local_expansion k L v a b W /\
        (!x. x IN tr_tensor_layout_fmt L ==> v' x = v x)
        ==> tr_schanuel_tensor_height_local_expansion k L v' a b W`,
  ASM_SIMP_TAC[tr_schanuel_tensor_height_local_expansion;
    tr_schanuel_tensor_height_integral_entries]);;

let TR_SCHANUEL_TENSOR_HEIGHT_POWERS_VIA_OBJ_LEMMA = prove
 (`!(k:A ring) (L:(S)layout) (M:(S)layout) v z a b W.
        number_field k /\
        tr_schanuel_tensor_price_raw k (M,z) /\
        tr_schanuel_tensor_price_raw_obj k (L,v) =
        tr_schanuel_tensor_price_raw_obj k (M,z) /\
        ~(tr_schanuel_tensor_price_raw_obj k (L,v) =
          tr_schanuel_tensor_price_obj_zero k) /\
        tr_schanuel_tensor_height_local_expansion k M z a b W
        ==> tr_schanuel_tensor_height_local_expansion k L v a b W`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `(L:(S)layout,(v:idx->A))`; `(M:(S)layout,(z:idx->A))`]
    TR_SCHANUEL_TENSOR_PRICE_RAW_ISO_OF) THEN
  ASM_SMT_TAC[tr_schanuel_tensor_price_raw_iso; TR_SCHANUEL_TENSOR_HEIGHT_POWERS_LE_CONGR_LEMMA;
    TR_SCHANUEL_TENSOR_HEIGHT_LOCAL_EXPANSION_COMAP; tr_schanuel_tensor_price_raw]);;

let TR_SCHANUEL_TENSOR_HEIGHT_POWERS_OBJ_MUL_POW_LEMMA = prove
 (`!(k:A ring) (x:(S)layout#(idx->A)) y n.
        x IN tr_schanuel_tensor_price_obj k /\
        y IN tr_schanuel_tensor_price_obj k
        ==> tr_schanuel_tensor_price_obj_pow k
              (tr_schanuel_tensor_price_obj_mul k x y) n =
            tr_schanuel_tensor_price_obj_mul k
              (tr_schanuel_tensor_price_obj_pow k x n)
              (tr_schanuel_tensor_price_obj_pow k y n)`,
  MATCH_ACCEPT_TAC TR_SCHANUEL_TENSOR_PRICE_COMPOSITION_OBJ_MUL_POW);;

let TR_SCHANUEL_TENSOR_HEIGHT_POWER_BOUND_MONO = prove
 (`!(k:A ring) (Is:I->bool) (pr:I->(S)layout#(idx->A)->real) sl x a a' b b'.
        tr_schanuel_tensor_height_power_bound k Is pr sl x a b /\ a <= a' /\
        (!i. i IN Is ==> b i <= b' i)
        ==> tr_schanuel_tensor_height_power_bound k Is pr sl x a' b'`,
  REPEAT GEN_TAC THEN REWRITE_TAC[tr_schanuel_tensor_height_power_bound] THEN
  STRIP_TAC THEN DISCH_TAC THEN FIRST_X_ASSUM(MP_TAC o check (is_imp o concl)) THEN
  ASM_REWRITE_TAC[] THEN
  REPEAT(MATCH_MP_TAC MONO_EXISTS THEN GEN_TAC) THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN EXISTS_TAC `d:num` THEN
  X_GEN_TAC `n:num` THEN
  MATCH_MP_TAC TR_SCHANUEL_TENSOR_HEIGHT_LOCAL_EXPANSION_MONO THEN
  MAP_EVERY EXISTS_TAC
   [`&n * a`; `tr_schanuel_tensor_height_charge d n`;
    `tr_schanuel_tensor_height_weighted_prices_within (Is:I->bool)
       (pr:I->(S)layout#(idx->A)->real) (sl:I->real) (\i:I. &n * (b:I->real) i)`] THEN
  ASM_REWRITE_TAC[REAL_LE_REFL] THEN CONJ_TAC THENL
   [MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REWRITE_TAC[REAL_POS];
    REWRITE_TAC[tr_schanuel_tensor_height_weighted_prices_within] THEN
    ASM_SMT_TAC[REAL_LE_TRANS; REAL_LE_LMUL]]);;

let TR_SCHANUEL_TENSOR_HEIGHT_POWER_BOUND_RES = prove
 (`!(k:A ring) (Is:I->bool) (pr:I->(S)layout#(idx->A)->real) sl x y a b.
        number_field k /\
        x IN tr_schanuel_tensor_price_obj k /\ y IN tr_schanuel_tensor_price_obj k /\
        tr_schanuel_tensor_height_power_bound k Is pr sl x a b /\
        tr_schanuel_tensor_price_obj_res k x y
        ==> tr_schanuel_tensor_height_power_bound k Is pr sl y a b`,
  ASM_SMT_TAC[tr_schanuel_tensor_height_power_bound; TR_SCHANUEL_TENSOR_PRICE_OBJ_RES_NE;
    TR_SCHANUEL_TENSOR_PRICE_OBJ_RES_TRANS; TR_SCHANUEL_TENSOR_PRICE_RAW_OBJ_IN]);;

let TR_SCHANUEL_TENSOR_HEIGHT_POWERS_WITHIN_MUL_LEMMA = prove
 (`!(k:A ring) (Is:I->bool) (pr:I->(S)layout#(idx->A)->real) sl b b' r j s i.
        tr_schanuel_tensor_height_weighted_prices k Is pr sl /\
        r IN tr_schanuel_tensor_price_obj k /\
        s IN tr_schanuel_tensor_price_obj k /\
        tr_schanuel_tensor_height_weighted_prices_within Is pr sl b r j /\
        tr_schanuel_tensor_height_weighted_prices_within Is pr sl b' s i
        ==> tr_schanuel_tensor_height_weighted_prices_within Is pr sl
              (\p. b p + b' p) (tr_schanuel_tensor_price_obj_mul k r s) (j + i)`,
  REWRITE_TAC[tr_schanuel_tensor_height_weighted_prices_within;
              tr_schanuel_tensor_height_weighted_prices] THEN
  ASM_SMT_TAC[TR_SCHANUEL_TENSOR_PRICE_PRICE_MUL_LE]);;

let TR_SCHANUEL_TENSOR_HEIGHT_POWERS_RAW_PROD_LEMMA = prove
 (`!(k:A ring) (L:(S)layout) (M:(S)layout) v z.
        tr_schanuel_tensor_price_raw k (L,v) /\ tr_schanuel_tensor_price_raw k (M,z)
        ==> tr_schanuel_tensor_price_raw k
              (tr_tensor_layout_prod L M,tr_tensor_tmul k v z) /\
            tr_schanuel_tensor_price_raw_obj k
              (tr_tensor_layout_prod L M,tr_tensor_tmul k v z) =
            tr_schanuel_tensor_price_obj_mul k
              (tr_schanuel_tensor_price_raw_obj k (L,v))
              (tr_schanuel_tensor_price_raw_obj k (M,z))`,
  ASM_SMT_TAC[tr_schanuel_tensor_price_raw_prod; TR_SCHANUEL_TENSOR_PRICE_RAW_PROD_RAW;
    TR_SCHANUEL_TENSOR_PRICE_RAW_PROD_OBJ]);;

let TR_SCHANUEL_TENSOR_HEIGHT_POWER_BOUND_MUL = prove
 (`!(k:A ring) (Is:I->bool) (pr:I->(S)layout#(idx->A)->real) sl x y a a' b b'.
        number_field k /\ tr_schanuel_tensor_height_weighted_prices k Is pr sl /\
        x IN tr_schanuel_tensor_price_obj k /\ y IN tr_schanuel_tensor_price_obj k /\
        tr_schanuel_tensor_height_power_bound k Is pr sl x a b /\
        tr_schanuel_tensor_height_power_bound k Is pr sl y a' b'
        ==> tr_schanuel_tensor_height_power_bound k Is pr sl
              (tr_schanuel_tensor_price_obj_mul k x y) (a + a') (\i. b i + b' i)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[tr_schanuel_tensor_height_power_bound] THEN
  STRIP_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP TR_SCHANUEL_TENSOR_HEIGHT_SPAN_NF_LEMMA) THEN
  SUBGOAL_THEN
   `~(x = tr_schanuel_tensor_price_obj_zero (k:A ring):(S)layout#(idx->A)) /\
    ~(y = tr_schanuel_tensor_price_obj_zero (k:A ring):(S)layout#(idx->A))`
  STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[TR_SCHANUEL_TENSOR_PRICE_OBJ_MUL_LZERO; TR_SCHANUEL_TENSOR_PRICE_OBJ_MUL_RZERO];
    ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o C MATCH_MP (ASSUME
   `~(y = tr_schanuel_tensor_price_obj_zero (k:A ring):(S)layout#(idx->A))`)) THEN
  DISCH_THEN(X_CHOOSE_THEN `M:(S)layout` (X_CHOOSE_THEN `z:idx->A`
    (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
      (X_CHOOSE_THEN `d:num` (LABEL_TAC "Y")))))) THEN
  FIRST_X_ASSUM(MP_TAC o C MATCH_MP (ASSUME
   `~(x = tr_schanuel_tensor_price_obj_zero (k:A ring):(S)layout#(idx->A))`)) THEN
  DISCH_THEN(X_CHOOSE_THEN `L:(S)layout` (X_CHOOSE_THEN `v:idx->A`
    (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
      (X_CHOOSE_THEN `c:num` (LABEL_TAC "X")))))) THEN
  MAP_EVERY EXISTS_TAC [`tr_tensor_layout_prod (L:(S)layout) M`;
                        `tr_tensor_tmul k (v:idx->A) z`] THEN
  MP_TAC(SPEC_ALL TR_SCHANUEL_TENSOR_HEIGHT_POWERS_RAW_PROD_LEMMA) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  REPEAT CONJ_TAC THENL [ASM_SIMP_TAC[];
    ASM_SIMP_TAC[TR_SCHANUEL_TENSOR_PRICE_OBJ_RES_MUL; TR_SCHANUEL_TENSOR_PRICE_RAW_OBJ_IN];
      ALL_TAC] THEN
  EXISTS_TAC `c + d:num` THEN X_GEN_TAC `n:num` THEN
  MATCH_MP_TAC TR_SCHANUEL_TENSOR_HEIGHT_POWERS_VIA_OBJ_LEMMA THEN
  MAP_EVERY EXISTS_TAC
   [`tr_tensor_layout_prod (tr_tensor_layout_pow (L:(S)layout) n)
                           (tr_tensor_layout_pow M n)`;
    `tr_tensor_tmul k (tr_tensor_tpow k (v:idx->A) n) (tr_tensor_tpow k z n)`] THEN
  MP_TAC(ISPECL [`k:A ring`; `tr_tensor_layout_pow (L:(S)layout) n`;
                 `tr_tensor_layout_pow (M:(S)layout) n`;
                 `tr_tensor_tpow k (v:idx->A) n`; `tr_tensor_tpow k (z:idx->A) n`]
    TR_SCHANUEL_TENSOR_HEIGHT_POWERS_RAW_PROD_LEMMA) THEN
  ASM_SIMP_TAC[tr_schanuel_tensor_price_raw; TR_TENSOR_TPOW_APPLY; RING_PRODUCT] THEN
  STRIP_TAC THEN REPEAT CONJ_TAC THENL
   [ASM_SMT_TAC[TR_SCHANUEL_TENSOR_HEIGHT_POWERS_RAW_POWER_LEMMA;
     TR_SCHANUEL_TENSOR_PRICE_RAW_POWER_OBJ; TR_SCHANUEL_TENSOR_HEIGHT_POWERS_OBJ_MUL_POW_LEMMA;
       TR_SCHANUEL_TENSOR_PRICE_RAW_OBJ_IN];
    ASM_SMT_TAC[TR_SCHANUEL_TENSOR_HEIGHT_POWERS_RAW_POWER_LEMMA;
      TR_SCHANUEL_TENSOR_PRICE_RAW_POWER_OBJ; TR_SCHANUEL_TENSOR_PRICE_OBJ_RES_NE;
      TR_SCHANUEL_TENSOR_PRICE_OBJ_MUL_IN; TR_SCHANUEL_TENSOR_PRICE_BASIC_OBJ_POW_NE_ZERO;
        TR_SCHANUEL_TENSOR_PRICE_OBJ_RES_MUL; TR_SCHANUEL_TENSOR_PRICE_RAW_OBJ_IN];
    ALL_TAC] THEN
  REWRITE_TAC[TR_SCHANUEL_TENSOR_HEIGHT_CHARGE_ADD; REAL_ADD_LDISTRIB] THEN
  MATCH_MP_TAC TR_SCHANUEL_TENSOR_HEIGHT_LOCAL_EXPANSION_PROD THEN
  MAP_EVERY EXISTS_TAC
   [`tr_schanuel_tensor_height_weighted_prices_within (Is:I->bool)
       (pr:I->(S)layout#(idx->A)->real) (sl:I->real) (\i:I. &n * (b:I->real) i)`;
    `tr_schanuel_tensor_height_weighted_prices_within (Is:I->bool)
       (pr:I->(S)layout#(idx->A)->real) (sl:I->real) (\i:I. &n * (b':I->real) i)`] THEN
  ASM_SIMP_TAC[TR_TENSOR_TPOW_APPLY; RING_PRODUCT;
    TR_SCHANUEL_TENSOR_HEIGHT_POWERS_WITHIN_MUL_LEMMA]);;

let TR_SCHANUEL_TENSOR_HEIGHT_POWER_BOUND_OF_FITS = prove
 (`!(k:A ring) (Is:I->bool) (pr:I->(S)layout#(idx->A)->real) sl L v a.
        number_field k /\ tr_schanuel_tensor_height_weighted_prices k Is pr sl /\
        tr_schanuel_tensor_price_raw k (L,v) /\
        tr_schanuel_tensor_height_integral_entries k (tr_tensor_layout_fmt L) v /\
        (!t. t IN tr_schanuel_tensor_height_local_index k
             ==> tr_schanuel_tensor_height_local_bound k
                   (tr_tensor_layout_fmt L) t v a)
        ==> tr_schanuel_tensor_height_power_bound k Is pr sl
              (tr_schanuel_tensor_price_raw_obj k (L,v)) a
              (\i. pr i (tr_schanuel_tensor_price_raw_obj k (L,v)))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[tr_schanuel_tensor_height_power_bound] THEN
  DISCH_TAC THEN MAP_EVERY EXISTS_TAC [`L:(S)layout`; `v:idx->A`] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP TR_SCHANUEL_TENSOR_HEIGHT_SPAN_NF_LEMMA) THEN
  ASM_SIMP_TAC[TR_SCHANUEL_TENSOR_PRICE_OBJ_RES_REFL; TR_SCHANUEL_TENSOR_PRICE_RAW_OBJ_IN] THEN
  EXISTS_TAC `0` THEN X_GEN_TAC `n:num` THEN
  REWRITE_TAC[tr_schanuel_tensor_height_charge; REAL_MUL_LZERO] THEN
  MATCH_MP_TAC TR_SCHANUEL_TENSOR_HEIGHT_LOCAL_EXPANSION_TRIVIAL THEN
  RULE_ASSUM_TAC(REWRITE_RULE[tr_schanuel_tensor_price_raw; FST; SND]) THEN
  ASM_REWRITE_TAC[TR_TENSOR_TPOW_APPLY; RING_PRODUCT; TR_TENSOR_LAYOUT_REL_POW] THEN
  REPEAT CONJ_TAC THENL
   [ASM_SIMP_TAC[TR_SCHANUEL_TENSOR_HEIGHT_INTEGRAL_ENTRIES_POW];
    ASM_SIMP_TAC[TR_SCHANUEL_TENSOR_HEIGHT_LOCAL_BOUND_POW; TR_TENSOR_LAYOUT_FINITE];
    ASM_SIMP_TAC[GSYM TR_SCHANUEL_TENSOR_HEIGHT_POWERS_RAW_POWER_LEMMA;
      TR_SCHANUEL_TENSOR_PRICE_RAW_POWER_OBJ; tr_schanuel_tensor_price_raw;
      tr_schanuel_tensor_height_weighted_prices_within] THEN
    ASM_SMT_TAC[tr_schanuel_tensor_height_weighted_prices; TR_SCHANUEL_TENSOR_PRICE_PRICE_POW;
      TR_SCHANUEL_TENSOR_PRICE_RAW_OBJ_IN; tr_schanuel_tensor_price_raw]]);;

let TR_SCHANUEL_TENSOR_HEIGHT_POWER_BOUND_ONE = prove
 (`!(k:A ring) (Is:I->bool) (pr:I->(S)layout#(idx->A)->real) sl.
        number_field k /\ tr_schanuel_tensor_height_weighted_prices k Is pr sl
        ==> tr_schanuel_tensor_height_power_bound k Is pr sl
              (tr_schanuel_tensor_price_obj_one k) (&0) (\i. &0)`,
  REPEAT STRIP_TAC THEN
  MATCH_MP_TAC TR_SCHANUEL_TENSOR_HEIGHT_POWER_BOUND_MONO THEN
  MAP_EVERY EXISTS_TAC
   [`&0`; `\i:I. (pr:I->(S)layout#(idx->A)->real) i
                   (tr_schanuel_tensor_price_obj_one k)`] THEN
  REWRITE_TAC[REAL_LE_REFL] THEN CONJ_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `Is:I->bool`; `pr:I->(S)layout#(idx->A)->real`;
                   `sl:I->real`;
                   `FST(tr_schanuel_tensor_price_raw_one k:(S)layout#(idx->A))`;
                   `SND(tr_schanuel_tensor_price_raw_one k:(S)layout#(idx->A))`;
                   `&0`] TR_SCHANUEL_TENSOR_HEIGHT_POWER_BOUND_OF_FITS) THEN
    REWRITE_TAC[TR_SCHANUEL_TENSOR_PRICE_RAW_ONE_RAW;
                TR_SCHANUEL_TENSOR_PRICE_RAW_ONE_OBJ] THEN
    DISCH_THEN MATCH_MP_TAC THEN ASM_SIMP_TAC[TR_SCHANUEL_TENSOR_PRICE_RAW_ONE_FMT;
      tr_schanuel_tensor_height_integral_entries; TR_SCHANUEL_TENSOR_HEIGHT_INTEGRAL_CLAUSES;
      TR_SCHANUEL_TENSOR_HEIGHT_LOCAL_BOUND_UNIT];
    ASM_SMT_TAC[tr_schanuel_tensor_height_weighted_prices; TR_SCHANUEL_TENSOR_PRICE_PRICE_ONE]]);;

let TR_SCHANUEL_TENSOR_HEIGHT_POWER_BOUND_PROD = prove
 (`!(k:A ring) (Is:I->bool) (pr:I->(S)layout#(idx->A)->real) sl
    (t:J->bool) x a b.
        number_field k /\ tr_schanuel_tensor_height_weighted_prices k Is pr sl /\
        FINITE t /\
        (!j. j IN t
             ==> x j IN tr_schanuel_tensor_price_obj k /\
                 tr_schanuel_tensor_height_power_bound k Is pr sl (x j) (a j) (b j))
        ==> tr_schanuel_tensor_height_power_bound k Is pr sl
              (tr_schanuel_tensor_price_obj_product k t x) (sum t a)
              (\i. sum t (\j. b j i))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[IMP_CONJ] THEN DISCH_TAC THEN DISCH_TAC THEN
  SPEC_TAC(`t:J->bool`,`t:J->bool`) THEN
  MATCH_MP_TAC FINITE_INDUCT_STRONG THEN
  ASM_SIMP_TAC[TR_SCHANUEL_TENSOR_PRICE_OBJ_PRODUCT_EMPTY; SUM_CLAUSES;
    TR_SCHANUEL_TENSOR_HEIGHT_POWER_BOUND_ONE; FORALL_IN_INSERT;
    TR_SCHANUEL_TENSOR_PRICE_OBJ_PRODUCT_INSERT; TR_SCHANUEL_TENSOR_HEIGHT_POWER_BOUND_MUL;
    TR_SCHANUEL_TENSOR_PRICE_OBJ_PRODUCT_IN; ETA_AX]);;

let TR_SCHANUEL_TENSOR_HEIGHT_POWER_BOUND_CRUDE = prove
 (`!(k:A ring) (x:(S)layout#(idx->A)).
        number_field k /\ x IN tr_schanuel_tensor_price_obj k
        ==> ?a. !(Is:J->bool) (pr:J->(T)layout#(idx->A)->real) sl (f:S->T).
                  tr_schanuel_tensor_height_weighted_prices k Is pr sl
                  ==> tr_schanuel_tensor_height_power_bound k Is pr sl
                        (tr_schanuel_tensor_price_obj_map k f x) a
                        (\i. pr i (tr_schanuel_tensor_price_obj_map k f x))`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP TR_SCHANUEL_TENSOR_PRICE_OBJ_REP) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP TR_SCHANUEL_TENSOR_HEIGHT_SPAN_NF_LEMMA) THEN
  FIRST_ASSUM(ASSUME_TAC o GEN_REWRITE_RULE I [tr_schanuel_tensor_price_raw]) THEN
  MP_TAC(ISPECL [`k:A ring`; `tr_tensor_layout_fmt (FST(x:(S)layout#(idx->A)))`;
                 `SND(x:(S)layout#(idx->A))`] TR_SCHANUEL_TENSOR_HEIGHT_CLEAR) THEN
  ASM_SIMP_TAC[TR_TENSOR_LAYOUT_FINITE] THEN
  DISCH_THEN(X_CHOOSE_THEN `z:A` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL [`k:A ring`; `tr_tensor_layout_fmt (FST(x:(S)layout#(idx->A)))`;
                 `\y. ring_mul k (z:A) (SND(x:(S)layout#(idx->A)) y)`]
    TR_SCHANUEL_TENSOR_HEIGHT_INTEGRAL_ENTRIES_FITS) THEN
  ASM_SIMP_TAC[TR_TENSOR_LAYOUT_FINITE] THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `a:real` THEN DISCH_TAC THEN
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  ABBREV_TAC `L' = tr_tensor_layout_map (FST(x:(S)layout#(idx->A))) (f:S->T)` THEN
  SUBGOAL_THEN `tr_tensor_layout_fmt (L':(T)layout) =
                tr_tensor_layout_fmt (FST(x:(S)layout#(idx->A)))` ASSUME_TAC THENL
   [EXPAND_TAC "L'" THEN REWRITE_TAC[TR_TENSOR_LAYOUT_REL_MAP]; ALL_TAC] THEN
  ASM_SIMP_TAC[tr_schanuel_tensor_price_obj_map; tr_schanuel_tensor_price_raw_map] THEN
  SUBGOAL_THEN
   `tr_schanuel_tensor_price_raw k ((L':(T)layout),SND(x:(S)layout#(idx->A))) /\
    tr_schanuel_tensor_price_raw k
      ((L':(T)layout),(\y. ring_mul k (z:A) (SND(x:(S)layout#(idx->A)) y)))`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[tr_schanuel_tensor_price_raw; RING_MUL]; ALL_TAC] THEN
  SUBGOAL_THEN
   `tr_schanuel_tensor_price_obj_res k
      (tr_schanuel_tensor_price_raw_obj k ((L':(T)layout),SND(x:(S)layout#(idx->A))))
      (tr_schanuel_tensor_price_raw_obj k
        (L',(\y. ring_mul k (z:A) (SND(x:(S)layout#(idx->A)) y)))) /\
    tr_schanuel_tensor_price_obj_res k
      (tr_schanuel_tensor_price_raw_obj k
        ((L':(T)layout),(\y. ring_mul k (z:A) (SND(x:(S)layout#(idx->A)) y))))
      (tr_schanuel_tensor_price_raw_obj k (L',SND x))`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[TR_SCHANUEL_TENSOR_PRICE_OBJ_RES_OBJ] THEN CONJ_TAC THENL
     [ASM_SMT_TAC[TR_TENSOR_LAYOUT_RES_CONGR; TR_TENSOR_LAYOUT_RES_MUL;
        TR_TENSOR_LAYOUT_PURE_CONST; RING_MUL_SYM];
      MATCH_MP_TAC TR_TENSOR_LAYOUT_RES_CONGR THEN
      EXISTS_TAC `\y. ring_mul k (ring_mul k (z:A) (SND(x:(S)layout#(idx->A)) y))
                        (ring_inv k z)` THEN
      CONJ_TAC THENL
       [ASM_SIMP_TAC[TR_TENSOR_LAYOUT_PURE_CONST; RING_INV; RING_MUL; TR_TENSOR_LAYOUT_RES_MUL];
        X_GEN_TAC `y:idx` THEN ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
        MATCH_MP_TAC(RING_RULE
         `!r (a:A) b c. a IN ring_carrier r /\ b IN ring_carrier r /\
                        c IN ring_carrier r /\ ring_mul r a c = ring_1 r
                        ==> ring_mul r (ring_mul r a b) c = b`) THEN
        ASM_SIMP_TAC[RING_INV; FIELD_MUL_RINV]]];
    ALL_TAC] THEN
  MATCH_MP_TAC TR_SCHANUEL_TENSOR_HEIGHT_POWER_BOUND_MONO THEN
  ASM_SMT_TAC[TR_SCHANUEL_TENSOR_HEIGHT_POWER_BOUND_RES;
    TR_SCHANUEL_TENSOR_PRICE_RAW_OBJ_IN; TR_SCHANUEL_TENSOR_HEIGHT_POWER_BOUND_OF_FITS;
    tr_schanuel_tensor_height_weighted_prices; TR_SCHANUEL_TENSOR_PRICE_PRICE_RES]);;

let TR_SCHANUEL_TENSOR_HEIGHT_POWERS_EQ_RMUL_LEMMA = prove
 (`!(k:A ring) (X:idx->bool) (Is:idx->bool) f v w.
        FINITE X /\ FINITE Is /\ (!x. x IN X ==> f x IN ring_carrier k) /\
        (!i x. i IN Is /\ x IN X ==> w i x IN ring_carrier k) /\
        (!x. x IN X ==> v x = ring_sum k Is (\i. w i x))
        ==> ring_sum k X (\x. ring_mul k (v x) (f x)) =
            ring_sum k Is (\i. ring_sum k X (\x. ring_mul k (w i x) (f x)))`,
  REPEAT STRIP_TAC THEN
  TRANS_TAC EQ_TRANS
   `ring_sum k X (\x:idx. ring_sum k (Is:idx->bool)
                    (\i. ring_mul k ((w:idx->idx->A) i x) ((f:idx->A) x)))` THEN
  CONJ_TAC THENL
   [ASM_SIMP_TAC[RING_SUM_RMUL];
    W(MP_TAC o PART_MATCH (lhand o rand) RING_SUM_SWAP o lhand o snd) THEN
    ASM_SIMP_TAC[RING_MUL]]);;

let TR_SCHANUEL_TENSOR_HEIGHT_POWERS_ACT_DYADIC_LEMMA = prove
 (`!(k:A ring) (X:idx->bool) w dd e.
        field k /\ ring_char k = 0 /\ FINITE X /\
        (!x. x IN X ==> tr_schanuel_tensor_height_dyadic_bound k e (w x))
        ==> tr_schanuel_tensor_height_dyadic_bound k e
              (ring_sum k X (\x. ring_mul k (w x) (ring_of_int k (dd x))))`,
  ASM_SMT_TAC[TR_SCHANUEL_TENSOR_HEIGHT_DYADIC_BOUND_SUM;
    TR_SCHANUEL_TENSOR_HEIGHT_DYADIC_BOUND_MUL; TR_SCHANUEL_TENSOR_HEIGHT_DYADIC_BOUND_OF_INT;
    TR_SCHANUEL_TENSOR_HEIGHT_INTEGRAL_OF_INT]);;

let TR_SCHANUEL_TENSOR_HEIGHT_POWERS_ACT_EMB_LEMMA = prove
 (`!(k:A ring) g (X:idx->bool) w dd.
        ring_homomorphism (k,complex_ring) g /\ FINITE X /\
        (!x. x IN X ==> w x IN ring_carrier k)
        ==> g(ring_sum k X (\x. ring_mul k (w x) (ring_of_int k (dd x)))) =
            vsum X (\x. g(w x) * Cx(real_of_int(dd x)))`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(fun th -> W(MP_TAC o PART_MATCH (lhand o rand)
    (MATCH_MP RING_HOMOMORPHISM_SUM th) o lhand o snd)) THEN
  ASM_SMT_TAC[RING_MUL; RING_OF_INT; COMPLEX_RING_SUM; VSUM_EQ; o_THM; RING_HOMOMORPHISM_MUL;
    RING_HOMOMORPHISM_RING_OF_INT; COMPLEX_RING_CLAUSES; COMPLEX_RING_OF_INT]);;

let TR_SCHANUEL_TENSOR_HEIGHT_POWERS_SCALED_LEMMA = prove
 (`!(Y:idx->bool) (G:idx->complex) wt ex.
        sum Y (\y. norm(Cx(&2 rpow (--wt)) * G y) pow 2) <= (&2 rpow ex) pow 2
        ==> sum Y (\y. norm(G y) pow 2) <= (&2 rpow (ex + wt)) pow 2`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[COMPLEX_NORM_MUL; COMPLEX_NORM_CX; REAL_POW_MUL; SUM_LMUL] THEN
  ASM_SMT_TAC[RPOW_NEG; TR_SCHANUEL_TENSOR_HEIGHT_TWO_ADD; REAL_POW_MUL;
    REAL_POW_INV; REAL_POW_LT; RPOW_POS_LT; real_div; REAL_LE_LDIV_EQ]);;

let TR_SCHANUEL_TENSOR_HEIGHT_POWERS_COST_TERM_LEMMA = prove
 (`!(k:A ring) (X:idx->bool) g w wt.
        FINITE X /\ tr_schanuel_tensor_height_local_bound k X (SOME g) w wt
        ==> sum X (\x. norm(Cx(&2 rpow (--wt)) * g(w x)) pow 2) <= &1`,
  REPEAT GEN_TAC THEN
  ASM_SIMP_TAC[tr_schanuel_tensor_height_local_bound; distinctness "option"; injectivity "option";
    FORALL_UNWIND_THM1; COMPLEX_NORM_MUL; COMPLEX_NORM_CX; REAL_POW_MUL; SUM_LMUL] THEN
  ASM_SMT_TAC[RPOW_NEG; REAL_POW_INV; REAL_POW_LT;
    RPOW_POS_LT; REAL_MUL_SYM; real_div; REAL_LE_LDIV_EQ]);;

let TR_SCHANUEL_TENSOR_HEIGHT_POWERS_E0_LEMMA = prove
 (`!(G:B->bool) (Is:B->idx->bool) b.
        FINITE G /\ ~(G = {}) /\
        (!g. g IN G ==> FINITE (Is g) /\ &(CARD (Is g)) <= &2 rpow b)
        ==> FINITE {(g,i) | g IN G /\ i IN Is g} /\
            &(CARD {(g,i) | g IN G /\ i IN Is g}) <= &2 rpow (tr_tensor_bits G + b)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`G:B->bool`; `Is:B->idx->bool`; `\(g:B) (i:idx). (g,i)`;
                 `\(g:B) (i:idx). T`; `b:real`]
    TR_SCHANUEL_TENSOR_HEIGHT_SPAN_EXIT_COUNT_LEMMA) THEN
  ASM_REWRITE_TAC[]);;

let TR_SCHANUEL_TENSOR_HEIGHT_POWERS_SINGLE_LE_LEMMA = prove
 (`!(s:B->bool) a f.
        FINITE s /\ a IN s /\ (!x. x IN s ==> &0 <= f x) ==> f a <= sum s f`,
  ASM_SMT_TAC[SUM_SING; SUM_SUBSET_SIMPLE]);;

let TR_SCHANUEL_TENSOR_HEIGHT_POWERS_TINTABLE_LEMMA = prove
 (`!(k:A ring) (L:(S)layout) (M:(S)layout) v z a b c W.
  number_field k /\
  (!x. x IN tr_tensor_layout_fmt L ==> v x IN ring_carrier k) /\
  tr_schanuel_tensor_height_local_expansion k L v a b W /\
  (!r s j. r IN tr_schanuel_tensor_price_obj k /\ s IN tr_schanuel_tensor_price_obj k /\
           tr_schanuel_tensor_price_obj_res k r s /\ W r j /\
           ~(s = tr_schanuel_tensor_price_obj_zero k) ==> W s j) /\
  &0 <= b /\ &0 <= c /\
  (!(E:(A->complex)#idx->bool) (f:(A->complex)#idx->idx->complex).
     FINITE E
     ==> ?(Jb:idx->bool) (p:idx->A) (dd:idx->idx->int).
           FINITE Jb /\ &(CARD Jb) <= &2 rpow c /\
           (!i. i IN Jb ==> p i IN ring_carrier k) /\
           (!y. y IN tr_tensor_layout_fmt M
                ==> z y = ring_sum k Jb (\i. ring_mul k (p i)
                            (ring_sum k (tr_tensor_layout_fmt L)
                              (\x. ring_mul k (v x) (ring_of_int k (dd i (ixpair x y))))))) /\
           (!i. i IN Jb
                ==> tr_tensor_layout_pure integer_ring (tr_tensor_layout_prod L M) (dd i) /\
                    sum E (\e. sum (tr_tensor_layout_fmt M)
                       (\y. norm(vsum (tr_tensor_layout_fmt L)
                              (\x. f e x * Cx(real_of_int(dd i (ixpair x y))))) pow 2)) <=
                    &(CARD (tr_tensor_layout_fmt M)) *
                    sum E (\e. sum (tr_tensor_layout_fmt L) (\x. norm(f e x) pow 2))))
  ==> tr_schanuel_tensor_height_has_span_bound k (tr_schanuel_tensor_price_raw_obj k (M,z))
        (a + (tr_tensor_bits (complex_embeddings k) + b)) (b + c) W`,
  REPEAT GEN_TAC THEN REWRITE_TAC[tr_schanuel_tensor_height_local_expansion] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 (CONJUNCTS_THEN2 ASSUME_TAC
       (X_CHOOSE_THEN `u:(A->complex)option->real` (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC)))
     (CONJUNCTS_THEN2 (LABEL_TAC "ST") (CONJUNCTS_THEN2 ASSUME_TAC
        (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "TINT"))))))) THEN
  REWRITE_TAC[RIGHT_IMP_EXISTS_THM; SKOLEM_THM; LEFT_IMP_EXISTS_THM] THEN
  REPEAT GEN_TAC THEN
  DISCH_THEN(LABEL_TAC "E") THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP TR_SCHANUEL_TENSOR_HEIGHT_SPAN_NF_LEMMA) THEN
  MP_TAC(SPEC_ALL TR_TENSOR_LAYOUT_FINITE) THEN
  MP_TAC(ISPECL [`M:(S)layout`] TR_TENSOR_LAYOUT_FINITE) THEN
  REPEAT DISCH_TAC THEN
  SUBGOAL_THEN `!g. g IN complex_embeddings k
                    ==> SOME (g:A->complex) IN tr_schanuel_tensor_height_local_index k`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[tr_schanuel_tensor_height_local_index; IN_IMAGE];
    ALL_TAC] THEN
  ABBREV_TAC `E0 = {(g,i) | g IN complex_embeddings k /\
                            i IN (Is:(A->complex)option->idx->bool) (SOME g)}` THEN
  MP_TAC(ISPECL [`complex_embeddings (k:A ring)`;
                 `\g:A->complex. (Is:(A->complex)option->idx->bool) (SOME g)`; `b:real`]
    TR_SCHANUEL_TENSOR_HEIGHT_POWERS_E0_LEMMA) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[FINITE_COMPLEX_EMBEDDINGS; COMPLEX_EMBEDDINGS_NONEMPTY];
    ASM_REWRITE_TAC[] THEN STRIP_TAC] THEN
  ABBREV_TAC `ff = \(e:(A->complex)#idx) (x:idx).
       Cx(&2 rpow (--((u:(A->complex)option->real) (SOME (FST e)) +
                      real_of_int ((j:(A->complex)option->idx->int) (SOME (FST e)) (SND e))))) *
       FST e ((w:(A->complex)option->idx->idx->A) (SOME (FST e)) (SND e) x)` THEN
  USE_THEN "TINT" (MP_TAC o C MATCH_MP (ASSUME `FINITE (E0:(A->complex)#idx->bool)`) o
    SPECL [`E0:(A->complex)#idx->bool`; `ff:(A->complex)#idx->idx->complex`]) THEN
  DISCH_THEN(X_CHOOSE_THEN `Jb:idx->bool` (X_CHOOSE_THEN `p:idx->A`
    (X_CHOOSE_THEN `dd:idx->idx->int` STRIP_ASSUME_TAC))) THEN
  SUBGOAL_THEN
   `sum (E0:(A->complex)#idx->bool)
      (\e. sum (tr_tensor_layout_fmt (L:(S)layout))
               (\x. norm((ff:(A->complex)#idx->idx->complex) e x) pow 2))
    <= &2 rpow (tr_tensor_bits (complex_embeddings (k:A ring)) + b)`
  ASSUME_TAC THENL
   [TRANS_TAC REAL_LE_TRANS `sum (E0:(A->complex)#idx->bool) (\e. &1)` THEN CONJ_TAC THENL
     [MATCH_MP_TAC SUM_LE THEN ASM_REWRITE_TAC[] THEN
      MAP_EVERY EXPAND_TAC ["E0"; "ff"] THEN
      ASM_SMT_TAC[TR_SCHANUEL_TENSOR_HEIGHT_POWERS_COST_TERM_LEMMA];
      ASM_SIMP_TAC[SUM_CONST; REAL_MUL_RID]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `&0 <= tr_tensor_bits (tr_tensor_layout_fmt (M:(S)layout)) +
          (tr_tensor_bits (complex_embeddings (k:A ring)) + b)`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[TR_TENSOR_BITS_NONNEG];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `&(CARD (tr_tensor_layout_fmt (M:(S)layout))) *
    sum (E0:(A->complex)#idx->bool)
      (\e. sum (tr_tensor_layout_fmt (L:(S)layout))
               (\x. norm((ff:(A->complex)#idx->idx->complex) e x) pow 2))
    <= (&2 rpow (tr_tensor_bits (tr_tensor_layout_fmt M) +
                 (tr_tensor_bits (complex_embeddings (k:A ring)) + b))) pow 2`
  (LABEL_TAC "c") THENL
   [TRANS_TAC REAL_LE_TRANS `&2 rpow (tr_tensor_bits (tr_tensor_layout_fmt (M:(S)layout)) +
      (tr_tensor_bits (complex_embeddings (k:A ring)) + b))` THEN
    CONJ_TAC THENL
     [GEN_REWRITE_TAC RAND_CONV [TR_SCHANUEL_TENSOR_HEIGHT_TWO_ADD] THEN
      ASM_SIMP_TAC[TR_TENSOR_CARD_LE_RPOW_BITS; REAL_POS; REAL_LE_POW_2; REAL_LE_MUL2; SUM_POS_LE];
      REWRITE_TAC[REAL_POW_2] THEN
      GEN_REWRITE_TAC LAND_CONV [GSYM REAL_MUL_RID] THEN
      ASM_SMT_TAC[REAL_LE_LMUL; RPOW_LE_1]];
    ALL_TAC] THEN
  MATCH_MP_TAC TR_SCHANUEL_TENSOR_HEIGHT_SPAN_BOUND_LIQUID THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [ASM_SIMP_TAC[tr_schanuel_tensor_price_raw; RING_SUM];
    ALL_TAC] THEN
  REWRITE_TAC[tr_schanuel_tensor_height_span_bound] THEN
  MAP_EVERY EXISTS_TAC
   [`Jb:idx->bool`; `p:idx->A`;
    `\i y. ring_sum k (tr_tensor_layout_fmt (L:(S)layout))
             (\x. ring_mul k ((v:idx->A) x)
                    (ring_of_int k ((dd:idx->idx->int) i (ixpair x y))))`] THEN
  ASM_SIMP_TAC[RING_SUM] THEN CONJ_TAC THENL
   [ASM_SMT_TAC[REAL_LE_TRANS; TR_SCHANUEL_TENSOR_HEIGHT_TWO_MONO];
    ALL_TAC] THEN
  X_GEN_TAC `i:idx` THEN DISCH_TAC THEN
  REWRITE_TAC[tr_schanuel_tensor_height_local_expansion] THEN CONJ_TAC THENL
   [ASM_SMT_TAC[tr_schanuel_tensor_height_integral_entries; TR_SCHANUEL_TENSOR_HEIGHT_INTEGRAL_SUM;
     TR_SCHANUEL_TENSOR_HEIGHT_INTEGRAL_CLAUSES; TR_SCHANUEL_TENSOR_HEIGHT_INTEGRAL_OF_INT];
    ALL_TAC] THEN
  EXISTS_TAC `\t:(A->complex)option.
                (tr_tensor_bits (tr_tensor_layout_fmt (M:(S)layout)) +
                 (tr_tensor_bits (complex_embeddings (k:A ring)) + b)) +
                (u:(A->complex)option->real) t` THEN
  CONJ_TAC THENL
   [ASM_SIMP_TAC[TR_SCHANUEL_TENSOR_HEIGHT_TAX_ADD; TR_SCHANUEL_TENSOR_HEIGHT_TAX_CONST] THEN
    ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  X_GEN_TAC `t:(A->complex)option` THEN DISCH_TAC THEN REWRITE_TAC[] THEN
  USE_THEN "E" (STRIP_ASSUME_TAC o C MATCH_MP
    (ASSUME `(t:(A->complex)option) IN tr_schanuel_tensor_height_local_index k`)) THEN
  MAP_EVERY EXISTS_TAC
   [`(Is:(A->complex)option->idx->bool) t`;
    `\kk y. ring_sum k (tr_tensor_layout_fmt (L:(S)layout))
              (\x. ring_mul k ((w:(A->complex)option->idx->idx->A) t kk x)
                     (ring_of_int k ((dd:idx->idx->int) i (ixpair x y))))`;
    `(j:(A->complex)option->idx->int) t`] THEN
  ASM_SIMP_TAC[RING_SUM] THEN REPEAT CONJ_TAC THENL
   [ASM_SMT_TAC[REAL_LE_TRANS; TR_SCHANUEL_TENSOR_HEIGHT_TWO_MONO];
    X_GEN_TAC `y:idx` THEN DISCH_TAC THEN
    MATCH_MP_TAC TR_SCHANUEL_TENSOR_HEIGHT_POWERS_EQ_RMUL_LEMMA THEN
    ASM_SIMP_TAC[RING_OF_INT];
    ALL_TAC] THEN
  X_GEN_TAC `kk:idx` THEN DISCH_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o C MATCH_MP
    (ASSUME `(kk:idx) IN (Is:(A->complex)option->idx->bool) t`)) THEN
  CONJ_TAC THENL
   [FIRST_ASSUM(DISJ_CASES_THEN MP_TAC o
      GEN_REWRITE_RULE I [TR_SCHANUEL_TENSOR_HEIGHT_LOCAL_INDEX_CASES]) THENL
     [DISCH_THEN SUBST_ALL_TAC THEN
      REWRITE_TAC[tr_schanuel_tensor_height_local_bound; distinctness "option"] THEN
      X_GEN_TAC `y:idx` THEN DISCH_TAC THEN
      MATCH_MP_TAC TR_SCHANUEL_TENSOR_HEIGHT_POWERS_ACT_DYADIC_LEMMA THEN
      ASM_SMT_TAC[TR_SCHANUEL_TENSOR_HEIGHT_DYADIC_BOUND_MONO;
        tr_schanuel_tensor_height_local_bound];
      DISCH_THEN(X_CHOOSE_THEN `g:A->complex` (CONJUNCTS_THEN2 ASSUME_TAC
        SUBST_ALL_TAC)) THEN
      FIRST_ASSUM(ASSUME_TAC o MATCH_MP TR_SCHANUEL_TENSOR_HEIGHT_EMBEDDING_HOM) THEN
      REWRITE_TAC[tr_schanuel_tensor_height_local_bound; distinctness "option";
                  injectivity "option"; FORALL_UNWIND_THM1] THEN
      GEN_REWRITE_TAC (RAND_CONV o LAND_CONV o RAND_CONV) [GSYM REAL_ADD_ASSOC] THEN
      MATCH_MP_TAC TR_SCHANUEL_TENSOR_HEIGHT_POWERS_SCALED_LEMMA THEN
      TRANS_TAC REAL_LE_TRANS `sum (E0:(A->complex)#idx->bool) (\e. sum (tr_tensor_layout_fmt
        (M:(S)layout)) (\y. norm(vsum (tr_tensor_layout_fmt (L:(S)layout)) (\x.
        (ff:(A->complex)#idx->idx->complex) e x * Cx(real_of_int((dd:idx->idx->int) i (ixpair x
        y))))) pow 2))` THEN
      CONJ_TAC THENL
       [W(fun (asl,w) -> MP_TAC(ISPECL
          [`E0:(A->complex)#idx->bool`; `(g:A->complex),(kk:idx)`; rand(rand w)]
          TR_SCHANUEL_TENSOR_HEIGHT_POWERS_SINGLE_LE_LEMMA)) THEN
        ANTS_TAC THENL
         [ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
           [EXPAND_TAC "E0" THEN ASM_SMT_TAC[];
            ASM_SIMP_TAC[REAL_LE_POW_2; SUM_POS_LE]];
          ALL_TAC] THEN
        MATCH_MP_TAC(REAL_ARITH `a = b ==> b <= c ==> a <= c`) THEN
        EXPAND_TAC "ff" THEN REWRITE_TAC[] THEN MATCH_MP_TAC SUM_EQ THEN
        X_GEN_TAC `y:idx` THEN DISCH_TAC THEN REWRITE_TAC[] THEN
        AP_THM_TAC THEN AP_TERM_TAC THEN AP_TERM_TAC THEN
        ASM_SIMP_TAC[TR_SCHANUEL_TENSOR_HEIGHT_POWERS_ACT_EMB_LEMMA; GSYM VSUM_COMPLEX_LMUL;
          COMPLEX_MUL_ASSOC];
        USE_THEN "c" (MATCH_MP_TAC o MATCH_MP (REWRITE_RULE[IMP_CONJ_ALT] REAL_LE_TRANS)) THEN
        ASM_SIMP_TAC[]]];
    DISCH_TAC THEN USE_THEN "ST" MATCH_MP_TAC THEN
    EXISTS_TAC `tr_schanuel_tensor_price_raw_obj k
                  ((L:(S)layout),(w:(A->complex)option->idx->idx->A) t kk)` THEN
    SUBGOAL_THEN
     `tr_schanuel_tensor_price_obj_res k
        (tr_schanuel_tensor_price_raw_obj k
          ((L:(S)layout),(w:(A->complex)option->idx->idx->A) t kk))
        (tr_schanuel_tensor_price_raw_obj k
          ((M:(S)layout),(\y. ring_sum k (tr_tensor_layout_fmt L)
             (\x. ring_mul k (w t kk x)
                    (ring_of_int k ((dd:idx->idx->int) i (ixpair x y)))))))`
    ASSUME_TAC THENL
     [ASM_SIMP_TAC[TR_SCHANUEL_TENSOR_PRICE_OBJ_RES_OBJ; tr_schanuel_tensor_price_raw; RING_SUM;
        TR_TENSOR_LAYOUT_RES_IFF] THEN
      EXISTS_TAC `\q. ring_of_int (k:A ring) ((dd:idx->idx->int) i q)` THEN
      MP_TAC(ISPECL [`integer_ring`; `k:A ring`;
                     `tr_tensor_layout_prod (L:(S)layout) M`;
                     `(dd:idx->idx->int) i`; `ring_of_int (k:A ring)`]
        TR_TENSOR_LAYOUT_PURE_HOM) THEN
      ASM_SIMP_TAC[RING_HOMOMORPHISM_INTEGER_RING_OF_INT];
      ALL_TAC] THEN
    ASM_SMT_TAC[TR_SCHANUEL_TENSOR_PRICE_RAW_OBJ_IN; tr_schanuel_tensor_price_raw; RING_SUM;
      TR_SCHANUEL_TENSOR_PRICE_OBJ_RES_NE]]);;

let TR_SCHANUEL_TENSOR_HEIGHT_POWERS_EXPAND_LEMMA = prove
 (`!(k:A ring) (X:idx->bool) (Y:idx->bool) n (v:idx->A) (m:idx->A) (z:idx->A)
    (Jb:idx->bool) (c:idx->A) (dd:idx->idx->int) y.
        FINITE X /\ FINITE Jb /\
        (!x. x IN X ==> v x IN ring_carrier k) /\
        (!x y. x IN X /\ y IN Y ==> m (ixpair x y) IN ring_carrier k) /\
        (!i. i IN Jb ==> c i IN ring_carrier k) /\
        (!y. y IN Y ==> z y = ring_sum k X (\x. ring_mul k (v x) (m (ixpair x y)))) /\
        (!x. x IN ixpow X n
             ==> ring_product k {j | j < n}
                   (\j. m (ixpair (ixapp {j | j < n} x j) (ixapp {j | j < n} y j))) =
                 ring_sum k Jb
                   (\b. ring_mul k (c b) (ring_of_int k (dd b (ixpair x y))))) /\
        y IN ixpow Y n
        ==> tr_tensor_tpow k z n y =
            ring_sum k Jb
              (\i. ring_mul k (c i)
                     (ring_sum k (ixpow X n)
                        (\x. ring_mul k (tr_tensor_tpow k v n x)
                               (ring_of_int k (dd i (ixpair x y))))))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[TR_TENSOR_TPOW_APPLY] THEN
  TRANS_TAC EQ_TRANS
   `ring_product k {j:num | j < n}
      (\j. ring_sum k (X:idx->bool)
             (\x. ring_mul k ((v:idx->A) x)
                    ((m:idx->A) (ixpair x (ixapp {j | j < n} (y:idx) j)))))` THEN
  CONJ_TAC THENL
   [ASM_SMT_TAC[RING_PRODUCT_EQ; TR_SCHANUEL_TENSOR_HEIGHT_IXPOW_APP];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `{j:num | j < n}`; `\j:num. (X:idx->bool)`;
                 `\j:num x:idx. ring_mul k ((v:idx->A) x)
                    ((m:idx->A) (ixpair x (ixapp {j | j < n} (y:idx) j)))`]
    TR_TENSOR_LAYOUT_PRODUCT_SUM_IXPI) THEN
  ASM_SIMP_TAC[FINITE_NUMSEG_LT; IN_ELIM_THM; RING_MUL; GSYM ixpow;
    TR_SCHANUEL_TENSOR_HEIGHT_IXPOW_APP] THEN DISCH_THEN SUBST1_TAC THEN
  TRANS_TAC EQ_TRANS
   `ring_sum k (ixpow (X:idx->bool) n)
      (\x. ring_sum k (Jb:idx->bool)
             (\b. ring_mul k (ring_product k {j:num | j < n}
                               (\j. (v:idx->A) (ixapp {j | j < n} x j)))
                    (ring_mul k ((c:idx->A) b)
                      (ring_of_int k ((dd:idx->idx->int) b (ixpair x y))))))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC RING_SUM_EQ THEN ASM_SIMP_TAC[TR_SCHANUEL_TENSOR_HEIGHT_IXPOW_APP;
      RING_PRODUCT_MUL; FINITE_NUMSEG_LT; IN_ELIM_THM; RING_SUM_LMUL; RING_PRODUCT; RING_MUL;
      RING_OF_INT];
    ALL_TAC] THEN
  W(MP_TAC o PART_MATCH (lhand o rand) RING_SUM_SWAP o lhand o snd) THEN
  ASM_SIMP_TAC[TR_BASIC_FINITE_IXPOW; RING_MUL; RING_PRODUCT; RING_OF_INT] THEN
  DISCH_THEN SUBST1_TAC THEN MATCH_MP_TAC RING_SUM_EQ THEN
  X_GEN_TAC `b:idx` THEN DISCH_TAC THEN ASM_SIMP_TAC[GSYM RING_SUM_LMUL; RING_MUL; RING_PRODUCT;
    RING_OF_INT; TR_BASIC_FINITE_IXPOW] THEN
  MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `x:idx` THEN DISCH_TAC THEN
  REWRITE_TAC[] THEN
  MATCH_MP_TAC(RING_RULE
   `!r (a:A) b c.
      a IN ring_carrier r /\ b IN ring_carrier r /\ c IN ring_carrier r
      ==> ring_mul r a (ring_mul r b c) = ring_mul r b (ring_mul r a c)`) THEN
  ASM_SIMP_TAC[RING_PRODUCT; RING_OF_INT]);;

let TR_SCHANUEL_TENSOR_HEIGHT_POWERS_LIQUID_POWER_LEMMA = prove
 (`!(k:A ring) (L:(S)layout) (M:(S)layout) v z.
        number_field k /\ ~(tr_tensor_layout_fmt L = {}) /\
        (!x. x IN tr_tensor_layout_fmt L ==> v x IN ring_carrier k) /\
        tr_tensor_layout_res k L v M z
        ==> ?d. !n a b W.
              (!r s j. r IN tr_schanuel_tensor_price_obj k /\
                       s IN tr_schanuel_tensor_price_obj k /\
                       tr_schanuel_tensor_price_obj_res k r s /\ W r j /\
                       ~(s = tr_schanuel_tensor_price_obj_zero k) ==> W s j) /\
              &0 <= b /\
              tr_schanuel_tensor_height_local_expansion k (tr_tensor_layout_pow L n)
                (tr_tensor_tpow k v n) a b W
              ==> tr_schanuel_tensor_height_has_span_bound k
                    (tr_schanuel_tensor_price_obj_pow k
                       (tr_schanuel_tensor_price_raw_obj k (M,z)) n)
                    (a + (tr_tensor_bits (complex_embeddings k) + b))
                    (b + tr_schanuel_tensor_height_charge d n) W`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_X_ASSUM(X_CHOOSE_THEN `m:idx->A` STRIP_ASSUME_TAC o
    GEN_REWRITE_RULE I [TR_TENSOR_LAYOUT_RES_IFF]) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP TR_SCHANUEL_TENSOR_HEIGHT_SPAN_NF_LEMMA) THEN
  MP_TAC(SPEC_ALL TR_TENSOR_LAYOUT_FINITE) THEN
  MP_TAC(ISPECL [`M:(S)layout`] TR_TENSOR_LAYOUT_FINITE) THEN
  REPEAT DISCH_TAC THEN
  SUBGOAL_THEN
   `!x y. x IN tr_tensor_layout_fmt (L:(S)layout) /\ y IN tr_tensor_layout_fmt (M:(S)layout)
          ==> (m:idx->A) (ixpair x y) IN ring_carrier k`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[TR_TENSOR_LAYOUT_PURE_IN_CARRIER; TR_TENSOR_LAYOUT_REL_PROD;
      TR_BASIC_IXPAIR_IN_IXPROD];
    ALL_TAC] THEN
  EXISTS_TAC
   `CARD (tr_tensor_layout_fmt (L:(S)layout)) * CARD (tr_tensor_layout_fmt (M:(S)layout)) +
    CARD (tr_tensor_layout_fmt L) *
    CARD (tr_tensor_layout_supp L UNION tr_tensor_layout_supp M)` THEN
  REPEAT GEN_TAC THEN
  STRIP_TAC THEN
  ASM_SIMP_TAC[GSYM TR_SCHANUEL_TENSOR_PRICE_RAW_POWER_OBJ; tr_schanuel_tensor_price_raw; RING_SUM;
    TR_SCHANUEL_TENSOR_HEIGHT_POWERS_RAW_POWER_LEMMA] THEN
  MATCH_MP_TAC TR_SCHANUEL_TENSOR_HEIGHT_POWERS_TINTABLE_LEMMA THEN
  MAP_EVERY EXISTS_TAC [`tr_tensor_layout_pow (L:(S)layout) n`;
                        `tr_tensor_tpow k (v:idx->A) n`] THEN
  ASM_REWRITE_TAC[TR_SCHANUEL_TENSOR_HEIGHT_CHARGE_NONNEG] THEN CONJ_TAC THENL
   [ASM_MESON_TAC[TR_SCHANUEL_TENSOR_HEIGHT_POWERS_TPOW_CARRIER_LEMMA];
    ALL_TAC] THEN
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `tr_tensor_layout_supp (L:(S)layout) UNION
                               tr_tensor_layout_supp (M:(S)layout)`;
                 `L:(S)layout`; `M:(S)layout`; `m:idx->A`; `n:num`;
                 `E:(A->complex)#idx->bool`; `f:(A->complex)#idx->idx->complex`]
    TR_SCHANUEL_TENSOR_HEIGHT_BENIGN_POWER) THEN
  ASM_REWRITE_TAC[FINITE_UNION; TR_TENSOR_LAYOUT_FINITE_SUPP] THEN
  ANTS_TAC THENL [SET_TAC[]; ALL_TAC] THEN
  REWRITE_TAC[TR_TENSOR_LAYOUT_REL_POW] THEN
  REPEAT(MATCH_MP_TAC MONO_EXISTS THEN GEN_TAC) THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [ASM_SIMP_TAC[TR_SCHANUEL_TENSOR_HEIGHT_TWO_CHARGE; REAL_OF_NUM_POW; REAL_OF_NUM_LE];
    ALL_TAC] THEN
  X_GEN_TAC `y:idx` THEN DISCH_TAC THEN
  MATCH_MP_TAC TR_SCHANUEL_TENSOR_HEIGHT_POWERS_EXPAND_LEMMA THEN
  EXISTS_TAC `tr_tensor_layout_fmt (M:(S)layout)` THEN
  EXISTS_TAC `m:idx->A` THEN ASM_SIMP_TAC[]);;

let TR_SCHANUEL_TENSOR_HEIGHT_POWERS_WITHIN_STABLE_LEMMA = prove
 (`!(k:A ring) (Is:I->bool) (pr:I->(S)layout#(idx->A)->real) sl b r s j.
        tr_schanuel_tensor_height_weighted_prices k Is pr sl /\
        r IN tr_schanuel_tensor_price_obj k /\ s IN tr_schanuel_tensor_price_obj k /\
        tr_schanuel_tensor_price_obj_res k r s /\
        tr_schanuel_tensor_height_weighted_prices_within Is pr sl b r j
        ==> tr_schanuel_tensor_height_weighted_prices_within Is pr sl b s j`,
  ASM_SMT_TAC[tr_schanuel_tensor_height_weighted_prices_within;
    tr_schanuel_tensor_height_weighted_prices; TR_SCHANUEL_TENSOR_PRICE_PRICE_RES]);;

let TR_SCHANUEL_TENSOR_HEIGHT_POWERS_LIQUIDITY_CORE_LEMMA = prove
 (`!(k:A ring) (Is:I->bool) (pr:I->(S)layout#(idx->A)->real) sl x a b.
        number_field k /\ tr_schanuel_tensor_height_weighted_prices k Is pr sl /\
        x IN tr_schanuel_tensor_price_obj k /\
        tr_schanuel_tensor_height_power_bound k Is pr sl x a b /\
        ~(x = tr_schanuel_tensor_price_obj_zero k)
        ==> ?d. !n. tr_schanuel_tensor_height_has_span_bound k
                      (tr_schanuel_tensor_price_obj_pow k x n)
                      (&n * a + (tr_tensor_bits (complex_embeddings k) +
                                 tr_schanuel_tensor_height_charge d n))
                      (tr_tensor_bits (complex_embeddings k) +
                       tr_schanuel_tensor_height_charge d n)
                      (tr_schanuel_tensor_height_weighted_prices_within Is pr sl
                         (\i. &n * b i))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[tr_schanuel_tensor_height_power_bound] THEN
  STRIP_TAC THEN FIRST_X_ASSUM(MP_TAC o check (is_imp o concl)) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `L:(S)layout` (X_CHOOSE_THEN `v:idx->A`
    (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
      (X_CHOOSE_THEN `c:num` (LABEL_TAC "C")))))) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP TR_SCHANUEL_TENSOR_PRICE_OBJ_REP) THEN
  SUBGOAL_THEN
   `tr_tensor_layout_res k (L:(S)layout) (v:idx->A)
      (FST(x:(S)layout#(idx->A))) (SND x)`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[TR_SCHANUEL_TENSOR_PRICE_OBJ_RES_OBJ];
    ALL_TAC] THEN
  SUBGOAL_THEN `~(tr_tensor_layout_fmt (L:(S)layout) = {})` ASSUME_TAC THENL
   [ASM_SMT_TAC[TR_SCHANUEL_TENSOR_PRICE_RAW_EXISTS_NE; TR_SCHANUEL_TENSOR_PRICE_OBJ_RES_NE;
      TR_SCHANUEL_TENSOR_PRICE_RAW_OBJ_IN];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `L:(S)layout`; `FST(x:(S)layout#(idx->A))`;
                 `v:idx->A`; `SND(x:(S)layout#(idx->A))`]
    TR_SCHANUEL_TENSOR_HEIGHT_POWERS_LIQUID_POWER_LEMMA) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[tr_schanuel_tensor_price_raw; FST; SND]) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `d:num` (LABEL_TAC "D")) THEN
  EXISTS_TAC `c + d:num` THEN ASM_SMT_TAC[TR_SCHANUEL_TENSOR_HEIGHT_HAS_SPAN_BOUND_MONO;
    TR_SCHANUEL_TENSOR_HEIGHT_CHARGE_ADD; TR_SCHANUEL_TENSOR_HEIGHT_CHARGE_NONNEG;
    TR_TENSOR_BITS_NONNEG; TR_SCHANUEL_TENSOR_HEIGHT_POWERS_WITHIN_STABLE_LEMMA]);;

let TR_SCHANUEL_TENSOR_HEIGHT_POWERS_OBJ_POW_1_LEMMA = prove
 (`!(k:A ring) (x:(S)layout#(idx->A)).
        x IN tr_schanuel_tensor_price_obj k
        ==> tr_schanuel_tensor_price_obj_pow k x 1 = x`,
  SIMP_TAC[num_CONV `1`; TR_SCHANUEL_TENSOR_PRICE_OBJ_POW_SUC;
           TR_SCHANUEL_TENSOR_PRICE_OBJ_POW_0; TR_SCHANUEL_TENSOR_PRICE_OBJ_MUL_LID]);;

let TR_SCHANUEL_TENSOR_HEIGHT_POWER_BOUND_LIQUID = prove
 (`!(k:A ring) (Is:I->bool) (pr:I->(S)layout#(idx->A)->real) sl x a b.
        number_field k /\ tr_schanuel_tensor_height_weighted_prices k Is pr sl /\
        x IN tr_schanuel_tensor_price_obj k /\
        tr_schanuel_tensor_height_power_bound k Is pr sl x a b
        ==> ?e. tr_schanuel_tensor_height_has_span_bound k x (a + e) e
                  (tr_schanuel_tensor_height_weighted_prices_within Is pr sl b)`,
  REPEAT STRIP_TAC THEN
  ASM_CASES_TAC `x = tr_schanuel_tensor_price_obj_zero (k:A ring):(S)layout#(idx->A)` THENL
   [EXISTS_TAC `&0` THEN ASM_SIMP_TAC[TR_SCHANUEL_TENSOR_HEIGHT_HAS_SPAN_BOUND_ZERO];
    ALL_TAC] THEN
  MP_TAC(SPEC_ALL TR_SCHANUEL_TENSOR_HEIGHT_POWERS_LIQUIDITY_CORE_LEMMA) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `d:num` (MP_TAC o SPEC `1`)) THEN
  ASM_SIMP_TAC[TR_SCHANUEL_TENSOR_HEIGHT_POWERS_OBJ_POW_1_LEMMA; REAL_MUL_LID;
               ETA_AX] THEN
  MESON_TAC[]);;

let TR_SCHANUEL_TENSOR_HEIGHT_POWER_BOUND_LIQUID_POW = prove
 (`!(k:A ring) (Is:I->bool) (pr:I->(S)layout#(idx->A)->real) sl x a b e.
        number_field k /\ tr_schanuel_tensor_height_weighted_prices k Is pr sl /\
        x IN tr_schanuel_tensor_price_obj k /\
        tr_schanuel_tensor_height_power_bound k Is pr sl x a b /\ &0 < e
        ==> ?n. 0 < n /\
                tr_schanuel_tensor_height_has_span_bound k
                  (tr_schanuel_tensor_price_obj_pow k x n) (&n * a + e * &n)
                  (e * &n)
                  (tr_schanuel_tensor_height_weighted_prices_within Is pr sl (\i. &n * b i))`,
  REPEAT STRIP_TAC THEN
  ASM_CASES_TAC `x = tr_schanuel_tensor_price_obj_zero (k:A ring):(S)layout#(idx->A)` THENL
   [ASM_SMT_TAC[TR_SCHANUEL_TENSOR_HEIGHT_POWERS_OBJ_POW_1_LEMMA;
      TR_SCHANUEL_TENSOR_HEIGHT_HAS_SPAN_BOUND_ZERO];
    ALL_TAC] THEN
  MP_TAC(SPEC_ALL TR_SCHANUEL_TENSOR_HEIGHT_POWERS_LIQUIDITY_CORE_LEMMA) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_THEN `d:num` (LABEL_TAC "D")) THEN
  MP_TAC(SPECL [`d:num`; `e / &2`] TR_SCHANUEL_TENSOR_HEIGHT_EVENTUALLY_CHARGE_LE) THEN
  ASM_REWRITE_TAC[REAL_HALF] THEN DISCH_THEN(X_CHOOSE_TAC `N1:num`) THEN
  MP_TAC(SPEC `tr_tensor_bits (complex_embeddings (k:A ring)) / (e / &2)`
    REAL_ARCH_SIMPLE) THEN
  DISCH_THEN(X_CHOOSE_TAC `N2:num`) THEN
  EXISTS_TAC `N1 + N2 + 1` THEN CONJ_TAC THENL [ARITH_TAC; ALL_TAC] THEN
  MATCH_MP_TAC TR_SCHANUEL_TENSOR_HEIGHT_HAS_SPAN_BOUND_MONO THEN
  REMOVE_THEN "D" (fun th -> MAP_EVERY EXISTS_TAC
   [`&(N1 + N2 + 1) * a + (tr_tensor_bits (complex_embeddings (k:A ring)) +
       tr_schanuel_tensor_height_charge d (N1 + N2 + 1))`;
    `tr_tensor_bits (complex_embeddings (k:A ring)) +
     tr_schanuel_tensor_height_charge d (N1 + N2 + 1)`;
    `tr_schanuel_tensor_height_weighted_prices_within (Is:I->bool)
       (pr:I->(S)layout#(idx->A)->real) (sl:I->real)
       (\i:I. &(N1 + N2 + 1) * (b:I->real) i)`] THEN
   REWRITE_TAC[th]) THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `N1 + N2 + 1`) THEN
  ANTS_TAC THENL [ARITH_TAC; DISCH_TAC] THEN
  SUBGOAL_THEN
   `tr_tensor_bits (complex_embeddings (k:A ring)) <= e / &2 * &(N1 + N2 + 1)`
  ASSUME_TAC THENL
   [TRANS_TAC REAL_LE_TRANS `e / &2 * &N2` THEN CONJ_TAC THENL
     [ASM_SMT_TAC[REAL_LE_LDIV_EQ];
      MATCH_MP_TAC REAL_LE_LMUL THEN CONJ_TAC THENL
       [ASM_REAL_ARITH_TAC; REWRITE_TAC[REAL_OF_NUM_LE] THEN ARITH_TAC]];
    ALL_TAC] THEN
  ASM_REAL_ARITH_TAC);;
