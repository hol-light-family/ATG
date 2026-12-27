(* ========================================================================= *)
(* Price defects from local approximations. A price defect of a price p is a *)
(* nonzero tile with finitely many test objects and a slope such that every  *)
(* weighted price family dominated on the tests (after any site map) gives   *)
(* the tile a power bound at mass -1 with a discounted bill. The height      *)
(* obstruction on a site set (no cheap approximations of the powers of an    *)
(* integral tensor at local rates of negative tax), and its proof when no    *)
(* price defect exists (TR_SCHANUEL_TENSOR_HEIGHT_FENCE_OF_NO_DISCOUNT).     *)
(*                                                                           *)
(*   tr_schanuel_tensor_height_price_defect (:T) (:I) k s0 p tile tests      *)
(*     slope                                                                 *)
(*                                   tile, tests, slope: a price defect of p *)
(*   tr_schanuel_tensor_height_finite_obstruction k s0 p                     *)
(*                                   the height obstruction on s0 for p      *)
(*                                                                           *)
(* Encoding (Tensor/tr_schanuel_tensor_height_expansion.ml).                 *)
(* - The sites are a site set s0:S->bool (FINITE s0 is a hypothesis where it *)
(*   is needed): the layouts of tr_schanuel_tensor_height_finite_obstruction *)
(*   are supported in s0 (all layouts when s0 = UNIV), the tile and the      *)
(*   tests of a price defect are objects supported in s0. The width of all   *)
(*   sites is the width over s0 with the identity,                           *)
(*   tr_schanuel_tensor_price_price_width k p s0 (\s. s).                    *)
(* - A price defect is the data tile, tests, slope with the predicate        *)
(*   tr_schanuel_tensor_height_price_defect. Its last conjunct speaks of all *)
(*   site maps f:S->T and all weighted prices with indices in I (data Is,    *)
(*   pr, sl of Tensor/tr_schanuel_tensor_height_powers.ml): the phantom      *)
(*   types (:T) and (:I) are for these types. The functions scale and err    *)
(*   are relevant on Is.                                                     *)
(* - tr_schanuel_tensor_height_finite_obstruction: that v is not zero is     *)
(*   nonvanishing at a point of the format; that the approximations fail     *)
(*   for arbitrarily large n is ~(?N. !n. N <= n ==> ...); an approximation  *)
(*   e takes values in the carrier on the format of the power; its           *)
(*   difference from the power tr_tensor_tpow k v n is the ring difference.  *)
(* - TR_SCHANUEL_TENSOR_HEIGHT_FENCE_OF_NO_DISCOUNT holds for all phantom    *)
(*   types T and I. Steps of its proof:                                      *)
(*   TR_SCHANUEL_TENSOR_HEIGHT_DEFECT_FITS_LEMMA, _DEFECT_COST_LEMMA (it     *)
(*   cites the sum rule TR_SCHANUEL_TENSOR_HEIGHT_AT_MOST_SUM) and           *)
(*   TR_SCHANUEL_TENSOR_HEIGHT_DEFECT_DISCOUNT_LEMMA.                        *)
(* Arithmetic priority: real.                                                *)
(* ========================================================================= *)

type_invention_error := false;;
needs "Tensor/tr_schanuel_tensor_height_expansion.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

let tr_schanuel_tensor_height_price_defect = new_definition
 `tr_schanuel_tensor_height_price_defect (tty:T->bool) (ity:I->bool) (k:A ring)
     (s0:S->bool) (p:(S)layout#(idx->A)->real) (tile:(S)layout#(idx->A))
     (tests:(S)layout#(idx->A)->bool) (slope:real) <=>
    tile IN tr_schanuel_tensor_price_obj k /\
    tr_schanuel_tensor_price_obj_supp k tile SUBSET s0 /\
    ~(tile = tr_schanuel_tensor_price_obj_zero k) /\
    FINITE tests /\
    (!x. x IN tests
         ==> x IN tr_schanuel_tensor_price_obj k /\
             tr_schanuel_tensor_price_obj_supp k x SUBSET s0) /\
    &0 <= slope /\
    !(f:S->T) (Is:I->bool) (pr:I->(T)layout#(idx->A)->real) (sl:I->real)
     (scale:I->real) (err:I->real).
       tr_schanuel_tensor_height_weighted_prices k Is pr sl /\
       (!i. i IN Is ==> &0 <= scale i) /\
       (!i. i IN Is ==> sl i = scale i * slope) /\
       (!i x. i IN Is /\ x IN tests
              ==> pr i (tr_schanuel_tensor_price_obj_map k f x) <=
                  scale i * p x + err i)
       ==> tr_schanuel_tensor_height_power_bound k Is pr sl
             (tr_schanuel_tensor_price_obj_map k f tile) (-- &1)
             (\i. scale i * (p tile - &20) + &2 * err i)`;;

let tr_schanuel_tensor_height_finite_obstruction = new_definition
 `tr_schanuel_tensor_height_finite_obstruction (k:A ring) (s0:S->bool)
     (p:(S)layout#(idx->A)->real) <=>
    !(L:(S)layout) (v:idx->A).
       tr_tensor_layout_supp L SUBSET s0 /\
       tr_schanuel_tensor_price_raw k (L,v) /\
       (?x. x IN tr_tensor_layout_fmt L /\ ~(v x = ring_0 k)) /\
       tr_schanuel_tensor_height_integral_entries k (tr_tensor_layout_fmt L) v
       ==> !a. tr_schanuel_tensor_height_tax k a < &0
               ==> !d. &0 < d
                       ==> ~(?N. !n. N <= n
                                ==> !t. t IN tr_schanuel_tensor_height_local_index k
                                        ==> ?e:idx->A.
                                              (!x. x IN tr_tensor_layout_fmt
                                                          (tr_tensor_layout_pow L n)
                                                   ==> e x IN ring_carrier k) /\
                                              tr_schanuel_tensor_height_local_bound k
                                                (tr_tensor_layout_fmt
                                                   (tr_tensor_layout_pow L n))
                                                t e (&n * a t) /\
                                              tr_schanuel_tensor_height_at_most k p
                                                (tr_schanuel_tensor_price_raw_obj k
                                                   (tr_tensor_layout_pow L n,
                                                    (\x. ring_sub k
                                                           (tr_tensor_tpow k v n x)
                                                           (e x))))
                                                (&n * (p (tr_schanuel_tensor_price_raw_obj
                                                            k (L,v)) - d)))`;;

let TR_SCHANUEL_TENSOR_HEIGHT_DEFECT_ROI_LEMMA = prove
 (`(!n. real_of_int (&n) = &n) /\ (!x. real_of_int (--x) = --real_of_int x)`,
  REWRITE_TAC[REAL_OF_INT_CLAUSES]);;

let TR_SCHANUEL_TENSOR_HEIGHT_EVENTUALLY_LARGE = prove
 (`!c a. &0 < c ==> ?N. !n. N <= n ==> a <= &n * c`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPEC `a / c` REAL_ARCH_SIMPLE) THEN
  ASM_SMT_TAC[REAL_LE_LDIV_EQ]);;

let TR_SCHANUEL_TENSOR_HEIGHT_DEFECT_FITS_LEMMA = prove
 (`!(k:A ring) (X:B->bool) v (a:(A->complex)option->real).
        number_field k /\ FINITE X /\
        tr_schanuel_tensor_height_integral_entries k X v
        ==> ?C. 0 < C /\
                !t. t IN tr_schanuel_tensor_height_local_index k
                    ==> tr_schanuel_tensor_height_local_bound k X t v (a t + &C)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP TR_SCHANUEL_TENSOR_HEIGHT_SPAN_NF_LEMMA) THEN
  MP_TAC(SPEC_ALL TR_SCHANUEL_TENSOR_HEIGHT_INTEGRAL_ENTRIES_FITS) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_TAC `b:real`) THEN
  MP_TAC(ISPEC `IMAGE (\t. b - (a:(A->complex)option->real) t)
                  (tr_schanuel_tensor_height_local_index (k:A ring))` SUP_FINITE) THEN
  ASM_SIMP_TAC[FINITE_IMAGE; IMAGE_EQ_EMPTY; FORALL_IN_IMAGE] THEN
  ASM_SMT_TAC[REAL_ARCH_LT; TR_SCHANUEL_TENSOR_HEIGHT_LOCAL_BOUND_MONO]);;

let TR_SCHANUEL_TENSOR_HEIGHT_DEFECT_NEG_LEMMA = prove
 (`!(k:A ring) (p:(S)layout#(idx->A)->real) (L:(S)layout) u b.
        tr_schanuel_tensor_price_is_price k p /\
        (!x. x IN tr_tensor_layout_fmt L ==> u x IN ring_carrier k) /\
        tr_schanuel_tensor_height_at_most k p
          (tr_schanuel_tensor_price_raw_obj k (L,u)) b
        ==> tr_schanuel_tensor_height_at_most k p
              (tr_schanuel_tensor_price_raw_obj k (L,(\x. ring_neg k (u x)))) b`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP TR_SCHANUEL_TENSOR_PRICE_BASIC_IS_PRICE_FIELD) THEN
  SUBGOAL_THEN
   `tr_schanuel_tensor_price_obj_res k
      (tr_schanuel_tensor_price_raw_obj k (L:(S)layout,(u:idx->A)))
      (tr_schanuel_tensor_price_raw_obj k (L,(\x. ring_neg k (u x))))`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[TR_SCHANUEL_TENSOR_PRICE_OBJ_RES_OBJ; tr_schanuel_tensor_price_raw;
      RING_NEG] THEN
    MATCH_MP_TAC TR_TENSOR_LAYOUT_RES_CONGR THEN
    EXISTS_TAC `\x. ring_mul k ((u:idx->A) x) (ring_neg k (ring_1 k))` THEN
    CONJ_TAC THENL
     [ASM_SIMP_TAC[TR_TENSOR_LAYOUT_PURE_CONST; RING_NEG; RING_1; TR_TENSOR_LAYOUT_RES_MUL];
      REPEAT STRIP_TAC THEN REWRITE_TAC[] THEN
      RING_TAC THEN ASM_SIMP_TAC[]];
    ALL_TAC] THEN
  ASM_SMT_TAC[tr_schanuel_tensor_height_at_most; TR_SCHANUEL_TENSOR_PRICE_PRICE_RES;
    TR_SCHANUEL_TENSOR_PRICE_RAW_OBJ_IN;
    TR_SCHANUEL_TENSOR_PRICE_OBJ_RES_NE; tr_schanuel_tensor_price_raw; RING_NEG]);;

let TR_SCHANUEL_TENSOR_HEIGHT_DEFECT_COST_LEMMA = prove
 (`!(k:A ring) (p:(S)layout#(idx->A)->real) (L:(S)layout) v e (Ig:B->bool) g.
        tr_schanuel_tensor_price_is_price k p /\
        FINITE Ig /\ tr_tensor_layout_supp L SUBSET IMAGE g Ig /\
        (!x. x IN tr_tensor_layout_fmt L ==> v x IN ring_carrier k) /\
        (!x. x IN tr_tensor_layout_fmt L ==> e x IN ring_carrier k) /\
        tr_schanuel_tensor_height_at_most k p
          (tr_schanuel_tensor_price_raw_obj k (L,(\x. ring_sub k (v x) (e x))))
          (p (tr_schanuel_tensor_price_raw_obj k (L,v)))
        ==> p (tr_schanuel_tensor_price_raw_obj k (L,e)) <=
            p (tr_schanuel_tensor_price_raw_obj k (L,v)) +
            tr_schanuel_tensor_price_price_width k p Ig g`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP TR_SCHANUEL_TENSOR_PRICE_BASIC_IS_PRICE_FIELD) THEN
  SUBGOAL_THEN
   `&0 <= p (tr_schanuel_tensor_price_raw_obj k (L:(S)layout,(v:idx->A))) /\
    &0 <= tr_schanuel_tensor_price_price_width k p (Ig:B->bool) g`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[TR_SCHANUEL_TENSOR_PRICE_PRICE_WIDTH_NONNEG;
      TR_SCHANUEL_TENSOR_PRICE_PRICE_NONNEG; tr_schanuel_tensor_price_raw;
      TR_SCHANUEL_TENSOR_PRICE_RAW_OBJ_IN];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `tr_schanuel_tensor_height_at_most k p
      (tr_schanuel_tensor_price_raw_obj k
         (L:(S)layout,(\x. ring_sub k ((e:idx->A) x) ((v:idx->A) x))))
      (p (tr_schanuel_tensor_price_raw_obj k (L,v)))`
  ASSUME_TAC THENL
   [SUBGOAL_THEN
     `tr_schanuel_tensor_price_raw_obj k
        (L:(S)layout,(\x. ring_sub k ((e:idx->A) x) ((v:idx->A) x))) =
      tr_schanuel_tensor_price_raw_obj k
        (L,(\x. ring_neg k ((\x. ring_sub k (v x) (e x)) x)))`
    SUBST1_TAC THENL
     [MATCH_MP_TAC TR_SCHANUEL_TENSOR_PRICE_BASIC_RAW_OBJ_CONGR THEN
      REPEAT STRIP_TAC THEN REWRITE_TAC[] THEN
      RING_TAC THEN ASM_SIMP_TAC[];
      ASM_SIMP_TAC[TR_SCHANUEL_TENSOR_HEIGHT_DEFECT_NEG_LEMMA; RING_SUB]];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `p:(S)layout#(idx->A)->real`; `L:(S)layout`; `Ig:B->bool`;
    `g:B->S`; `(:bool)`;
    `\y:bool. if y then (v:idx->A) else (\x. ring_sub k ((e:idx->A) x) (v x))`;
    `p (tr_schanuel_tensor_price_raw_obj k (L:(S)layout,(v:idx->A))):real`]
    TR_SCHANUEL_TENSOR_HEIGHT_AT_MOST_SUM) THEN
  ASM_REWRITE_TAC[FINITE_BOOL; FORALL_BOOL_THM] THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[RING_SUB; tr_schanuel_tensor_height_at_most; REAL_LE_REFL];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `tr_schanuel_tensor_price_raw_obj k
      (L:(S)layout,
       (\x. ring_sum k (:bool)
              (\y. (if y then (v:idx->A) else (\x. ring_sub k ((e:idx->A) x) (v x)))
                   x))) =
    tr_schanuel_tensor_price_raw_obj k (L,e)`
  SUBST1_TAC THENL
   [MATCH_MP_TAC TR_SCHANUEL_TENSOR_PRICE_BASIC_RAW_OBJ_CONGR THEN
    REPEAT STRIP_TAC THEN ASM_SIMP_TAC[TR_SCHANUEL_TENSOR_HEIGHT_EXPANSION_BOOL_SUM_LEMMA;
      RING_SUB] THEN
    RING_TAC THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  ASM_SMT_TAC[TR_TENSOR_BITS_SIZE2_LEMMA; HAS_SIZE_BOOL; tr_schanuel_tensor_height_at_most;
    TR_SCHANUEL_TENSOR_PRICE_PRICE_ZERO]);;

let TR_SCHANUEL_TENSOR_HEIGHT_DEFECT_DISCOUNT_LEMMA = prove
 (`!(k:A ring) (s0:S->bool) (p:(S)layout#(idx->A)->real) (L:(S)layout) v u r
    (W:(A->complex)option->bool->idx->A) (J:(A->complex)option->bool->int).
        number_field k /\ FINITE s0 /\ tr_schanuel_tensor_price_is_price k p /\
        tr_schanuel_tensor_price_raw k (L,v) /\
        tr_tensor_layout_supp L SUBSET s0 /\
        ~(tr_schanuel_tensor_price_raw_obj k (L,v) =
          tr_schanuel_tensor_price_obj_zero k) /\
        tr_schanuel_tensor_height_integral_entries k (tr_tensor_layout_fmt L) v /\
        tr_schanuel_tensor_height_tax k u <= -- &1 /\ &0 <= r /\
        (!t. t IN tr_schanuel_tensor_height_local_index k
             ==> (!i x. x IN tr_tensor_layout_fmt L ==> W t i x IN ring_carrier k) /\
                 (!x. x IN tr_tensor_layout_fmt L
                      ==> v x = ring_add k (W t T x) (W t F x)) /\
                 !i. tr_schanuel_tensor_height_local_bound k
                       (tr_tensor_layout_fmt L) t (W t i)
                       (u t - &1 + real_of_int (J t i)) /\
                     tr_schanuel_tensor_height_at_most k p
                       (tr_schanuel_tensor_price_raw_obj k (L,W t i))
                       (p (tr_schanuel_tensor_price_raw_obj k (L,v)) - &20 -
                        tr_schanuel_tensor_price_price_width k p s0 (\s. s) -
                        r * real_of_int (J t i)))
        ==> tr_schanuel_tensor_height_price_defect (:T) (:I) k s0 p
              (tr_schanuel_tensor_price_raw_obj k (L,v))
              (tr_schanuel_tensor_price_coin k s0 INSERT
               IMAGE (\c. tr_schanuel_tensor_price_raw_obj k (L,W (FST c) (SND c)))
                     (tr_schanuel_tensor_height_local_index k CROSS (:bool)))
              r`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "split")))))))))) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP TR_SCHANUEL_TENSOR_HEIGHT_SPAN_NF_LEMMA) THEN
  MP_TAC(ISPECL [`k:A ring`; `s0:S->bool`] TR_SCHANUEL_TENSOR_PRICE_COIN_NE) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!t i. t IN tr_schanuel_tensor_height_local_index k
          ==> tr_schanuel_tensor_price_raw_obj k
                (L:(S)layout,(W:(A->complex)option->bool->idx->A) t i) IN
              tr_schanuel_tensor_price_obj k /\
              tr_schanuel_tensor_price_obj_supp k
                (tr_schanuel_tensor_price_raw_obj k (L,W t i)) SUBSET s0`
  (LABEL_TAC "Wobj") THENL
   [ASM_SMT_TAC[TR_SCHANUEL_TENSOR_PRICE_RAW_OBJ_IN; tr_schanuel_tensor_price_raw;
      TR_SCHANUEL_TENSOR_PRICE_OBJ_SUPP_OBJ_LE];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[tr_schanuel_tensor_height_price_defect] THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC TR_SCHANUEL_TENSOR_PRICE_RAW_OBJ_IN THEN ASM_REWRITE_TAC[];
    ASM_SMT_TAC[TR_SCHANUEL_TENSOR_PRICE_OBJ_SUPP_OBJ_LE];
    ASM_SIMP_TAC[FINITE_INSERT; FINITE_IMAGE; FINITE_CROSS; FINITE_BOOL];
    ASM_SIMP_TAC[FORALL_IN_INSERT; FORALL_IN_IMAGE; FORALL_PAIR_THM; IN_CROSS];
    ALL_TAC] THEN
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "low")))) THEN
  SUBGOAL_THEN
   `!kk. kk IN Is
         ==> tr_schanuel_tensor_price_price_width (k:A ring)
               ((pr:I->(T)layout#(idx->A)->real) kk) (s0:S->bool) (f:S->T) <=
             scale kk * tr_schanuel_tensor_price_price_width k
               (p:(S)layout#(idx->A)->real) s0 (\s. s) +
             err kk`
  (LABEL_TAC "wid") THENL
   [REPEAT STRIP_TAC THEN
    USE_THEN "low" (MP_TAC o SPECL
      [`kk:I`; `tr_schanuel_tensor_price_coin (k:A ring) (s0:S->bool)`]) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[IN_INSERT]; ALL_TAC] THEN
    ASM_SIMP_TAC[tr_schanuel_tensor_price_coin; tr_schanuel_tensor_price_price_width;
      GSYM TR_SCHANUEL_TENSOR_PRICE_RAW_MAP_OBJ; TR_SCHANUEL_TENSOR_PRICE_RAW_MAP_LABEL;
      TR_SCHANUEL_TENSOR_PRICE_LABELS_IXNUMS2; ETA_AX];
    ALL_TAC] THEN
  REWRITE_TAC[GSYM TR_SCHANUEL_TENSOR_PRICE_RAW_MAP_OBJ;
              tr_schanuel_tensor_price_raw_map] THEN
  MATCH_MP_TAC(ISPECL
   [`k:A ring`; `Is:I->bool`; `pr:I->(T)layout#(idx->A)->real`; `sl:I->real`;
    `tr_tensor_layout_map (L:(S)layout) (f:S->T)`; `v:idx->A`; `s0:S->bool`;
    `f:S->T`; `u:(A->complex)option->real`; `-- &1`;
    `\i:I. scale i * (p (tr_schanuel_tensor_price_raw_obj k
                         (L:(S)layout,(v:idx->A))) - &20) + &2 * err i`]
    TR_SCHANUEL_TENSOR_HEIGHT_POWER_BOUND_BINARY) THEN
  ASM_REWRITE_TAC[TR_TENSOR_LAYOUT_REL_MAP; TR_TENSOR_LAYOUT_SUPP_MAP] THEN
  REPEAT CONJ_TAC THENL
   [ASM_SMT_TAC[tr_schanuel_tensor_price_raw; TR_TENSOR_LAYOUT_REL_MAP];
    ASM_SIMP_TAC[IMAGE_SUBSET];
    ALL_TAC] THEN
  X_GEN_TAC `t:(A->complex)option` THEN DISCH_TAC THEN
  MAP_EVERY EXISTS_TAC
   [`(W:(A->complex)option->bool->idx->A) t`;
    `(J:(A->complex)option->bool->int) t`] THEN
  USE_THEN "split" (MP_TAC o C MATCH_MP
    (ASSUME `(t:(A->complex)option) IN tr_schanuel_tensor_height_local_index k`)) THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (LABEL_TAC "tb"))) THEN
  ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `i:bool` THEN
  USE_THEN "tb" (MP_TAC o SPEC `i:bool`) THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "am")) THEN
  X_GEN_TAC `kk:I` THEN DISCH_TAC THEN
  REWRITE_TAC[tr_schanuel_tensor_height_at_most;
    REWRITE_RULE[tr_schanuel_tensor_price_raw_map; FST; SND] (ISPECL [`k:A ring`; `f:S->T`;
    `(L:(S)layout,(W:(A->complex)option->bool->idx->A) t i)`]
    TR_SCHANUEL_TENSOR_PRICE_RAW_MAP_OBJ)] THEN
  DISCH_TAC THEN
  USE_THEN "Wobj" (MP_TAC o SPEC `i:bool` o C MATCH_MP
    (ASSUME `(t:(A->complex)option) IN tr_schanuel_tensor_height_local_index k`)) THEN
  USE_THEN "am" (MP_TAC o REWRITE_RULE[tr_schanuel_tensor_height_at_most]) THEN
  ASM_SIMP_TAC[] THEN DISCH_TAC THEN
  USE_THEN "low" (MP_TAC o SPECL
    [`kk:I`; `tr_schanuel_tensor_price_raw_obj k
                (L:(S)layout,(W:(A->complex)option->bool->idx->A) t i)`]) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[IN_INSERT; IN_IMAGE; EXISTS_PAIR_THM; IN_CROSS; IN_UNIV] THEN
    ASM_SMT_TAC[];
    ALL_TAC] THEN
  ASM_SMT_TAC[REAL_LE_LMUL; TR_SCHANUEL_TENSOR_PRICE_OBJ_MAP_ZERO]);;

let TR_SCHANUEL_TENSOR_HEIGHT_FENCE_OF_NO_DISCOUNT = prove
 (`!(k:A ring) (s0:S->bool) (p:(S)layout#(idx->A)->real).
        number_field k /\ FINITE s0 /\ tr_schanuel_tensor_price_is_price k p /\
        (!tile tests slope.
           ~tr_schanuel_tensor_height_price_defect (:T) (:I) k s0 p
              tile tests slope)
        ==> tr_schanuel_tensor_height_finite_obstruction k s0 p`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "ng")))) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP TR_SCHANUEL_TENSOR_HEIGHT_SPAN_NF_LEMMA) THEN
  REWRITE_TAC[tr_schanuel_tensor_height_finite_obstruction] THEN
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 (X_CHOOSE_THEN `x1:idx` STRIP_ASSUME_TAC) ASSUME_TAC))) THEN
  X_GEN_TAC `a:(A->complex)option->real` THEN DISCH_TAC THEN
  X_GEN_TAC `d:real` THEN DISCH_TAC THEN
  DISCH_THEN(X_CHOOSE_THEN `N0:num` (LABEL_TAC "ev")) THEN
  MP_TAC(ISPECL [`k:A ring`; `tr_tensor_layout_fmt (L:(S)layout)`; `v:idx->A`;
                 `a:(A->complex)option->real`]
    TR_SCHANUEL_TENSOR_HEIGHT_DEFECT_FITS_LEMMA) THEN
  ASM_REWRITE_TAC[TR_TENSOR_LAYOUT_FINITE] THEN
  DISCH_THEN(X_CHOOSE_THEN `C:num` (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "fit"))) THEN
  SUBGOAL_THEN `?r. &0 < r /\ r * &C = d / &2`
    (X_CHOOSE_THEN `r:real` STRIP_ASSUME_TAC) THENL
   [EXISTS_TAC `d / &2 / &C` THEN
    ASM_SMT_TAC[REAL_LT_DIV; REAL_DIV_RMUL];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `p:(S)layout#(idx->A)->real`; `s0:S->bool`; `\s:S. s`]
    TR_SCHANUEL_TENSOR_PRICE_PRICE_WIDTH_NONNEG) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  ABBREV_TAC `wd = tr_schanuel_tensor_price_price_width k
                     (p:(S)layout#(idx->A)->real) s0 (\s:S. s)` THEN
  MP_TAC(ISPECL [`r:real`; `&20 + &2 * wd`]
    TR_SCHANUEL_TENSOR_HEIGHT_EVENTUALLY_LARGE) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `M:num` (MP_TAC o SPEC `M:num`)) THEN
  REWRITE_TAC[LE_REFL] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`--(tr_schanuel_tensor_height_tax k (a:(A->complex)option->real))`;
                 `&M + &3`] TR_SCHANUEL_TENSOR_HEIGHT_EVENTUALLY_LARGE) THEN
  ANTS_TAC THENL [ASM_REAL_ARITH_TAC; DISCH_THEN(X_CHOOSE_TAC `N1:num`)] THEN
  MP_TAC(ISPECL [`d / &2`; `&20 + wd`] TR_SCHANUEL_TENSOR_HEIGHT_EVENTUALLY_LARGE) THEN
  ANTS_TAC THENL [ASM_REAL_ARITH_TAC; DISCH_THEN(X_CHOOSE_TAC `N2:num`)] THEN
  ABBREV_TAC `n = (N0:num) + N1 + N2` THEN
  SUBGOAL_THEN `(N0:num) <= n /\ (N1:num) <= n /\ (N2:num) <= n` STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "n" THEN ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN
   `&M + &3 <= &n * --(tr_schanuel_tensor_height_tax k
                         (a:(A->complex)option->real)) /\
    &20 + wd <= &n * (d / &2)`
  STRIP_ASSUME_TAC THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
  USE_THEN "ev" (MP_TAC o C MATCH_MP (ASSUME `(N0:num) <= n`)) THEN
  DISCH_THEN(MP_TAC o GEN_REWRITE_RULE BINDER_CONV [RIGHT_IMP_EXISTS_THM]) THEN
  REWRITE_TAC[SKOLEM_THM] THEN
  DISCH_THEN(X_CHOOSE_THEN `E:(A->complex)option->idx->A` (LABEL_TAC "E")) THEN
  SUBGOAL_THEN
   `tr_schanuel_tensor_price_raw_obj k (L:(S)layout,(v:idx->A)) IN
    tr_schanuel_tensor_price_obj k /\
    ~(tr_schanuel_tensor_price_raw_obj k (L,v) = tr_schanuel_tensor_price_obj_zero k)`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[TR_SCHANUEL_TENSOR_PRICE_RAW_OBJ_IN;
                TR_SCHANUEL_TENSOR_PRICE_RAW_OBJ_ZERO_IFF];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `tr_schanuel_tensor_price_raw_obj k
      (tr_tensor_layout_pow (L:(S)layout) n,tr_tensor_tpow k (v:idx->A) n) =
    tr_schanuel_tensor_price_obj_pow k (tr_schanuel_tensor_price_raw_obj k (L,v)) n`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[GSYM TR_SCHANUEL_TENSOR_HEIGHT_POWERS_RAW_POWER_LEMMA;
      TR_SCHANUEL_TENSOR_PRICE_RAW_POWER_OBJ];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `p (tr_schanuel_tensor_price_raw_obj k
        (tr_tensor_layout_pow (L:(S)layout) n,tr_tensor_tpow k (v:idx->A) n)) =
    &n * p (tr_schanuel_tensor_price_raw_obj k (L,v))`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[TR_SCHANUEL_TENSOR_PRICE_PRICE_POW];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!x. x IN tr_tensor_layout_fmt (tr_tensor_layout_pow (L:(S)layout) n)
        ==> tr_tensor_tpow k (v:idx->A) n x IN ring_carrier k`
  ASSUME_TAC THENL
   [MATCH_MP_TAC TR_SCHANUEL_TENSOR_HEIGHT_POWERS_TPOW_CARRIER_LEMMA THEN
    ASM_SMT_TAC[tr_schanuel_tensor_price_raw];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `s0:S->bool`; `p:(S)layout#(idx->A)->real`;
    `tr_tensor_layout_pow (L:(S)layout) n`; `tr_tensor_tpow k (v:idx->A) n`;
    `\t:(A->complex)option. &n * a t + (&M + &2)`; `r:real`;
    `\(t:(A->complex)option) (i:bool).
        if i then (\x. ring_sub k (tr_tensor_tpow k (v:idx->A) n x)
                         ((E:(A->complex)option->idx->A) t x))
        else E t`;
    `\(t:(A->complex)option) (i:bool).
        if i then (&(n * C):int) else --(&M:int)`]
    TR_SCHANUEL_TENSOR_HEIGHT_DEFECT_DISCOUNT_LEMMA) THEN
  ASM_REWRITE_TAC[] THEN
  REPEAT CONJ_TAC THENL
   [ASM_REWRITE_TAC[tr_schanuel_tensor_price_raw];
    ASM_SMT_TAC[TR_TENSOR_LAYOUT_SUPP_POW];
    ASM_SIMP_TAC[TR_SCHANUEL_TENSOR_PRICE_BASIC_OBJ_POW_NE_ZERO];
    ASM_SIMP_TAC[TR_TENSOR_LAYOUT_REL_POW; TR_SCHANUEL_TENSOR_HEIGHT_INTEGRAL_ENTRIES_POW];
    ASM_SIMP_TAC[TR_SCHANUEL_TENSOR_HEIGHT_TAX_ADD; TR_SCHANUEL_TENSOR_HEIGHT_TAX_SCALE;
                 TR_SCHANUEL_TENSOR_HEIGHT_TAX_CONST] THEN
    ASM_REAL_ARITH_TAC;
    ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  X_GEN_TAC `t:(A->complex)option` THEN DISCH_TAC THEN
  USE_THEN "E" (MP_TAC o C MATCH_MP
    (ASSUME `(t:(A->complex)option) IN tr_schanuel_tensor_height_local_index k`)) THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC)) THEN
  REWRITE_TAC[FORALL_BOOL_THM; TR_SCHANUEL_TENSOR_HEIGHT_DEFECT_ROI_LEMMA] THEN
  SUBGOAL_THEN `r * &(n * C) = &n * (d / &2)` ASSUME_TAC THENL
   [REWRITE_TAC[GSYM REAL_OF_NUM_MUL] THEN
    ONCE_REWRITE_TAC[REAL_ARITH `r * (n * c) = n * (r * c):real`] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [ASM_SIMP_TAC[RING_SUB];
    ASM_SIMP_TAC[];
    REPEAT STRIP_TAC THEN
    MATCH_MP_TAC(GSYM(RING_RULE `ring_add (r:A ring) (ring_sub r x y) y = x`)) THEN
    ASM_SIMP_TAC[];
    REWRITE_TAC[ring_sub] THEN
    MATCH_MP_TAC TR_SCHANUEL_TENSOR_HEIGHT_LOCAL_BOUND_MONO THEN
    EXISTS_TAC `&n * ((a:(A->complex)option->real) t + &C) + &1` THEN CONJ_TAC THENL
     [MATCH_MP_TAC TR_SCHANUEL_TENSOR_HEIGHT_LOCAL_BOUND_ADD THEN
      ASM_SIMP_TAC[TR_TENSOR_LAYOUT_FINITE; RING_NEG; ETA_AX] THEN CONJ_TAC THENL
       [ASM_SMT_TAC[TR_TENSOR_LAYOUT_REL_POW; TR_TENSOR_LAYOUT_FINITE;
                    tr_schanuel_tensor_price_raw;
                    TR_SCHANUEL_TENSOR_HEIGHT_LOCAL_BOUND_POW];
        MATCH_MP_TAC TR_SCHANUEL_TENSOR_HEIGHT_LOCAL_BOUND_MONO THEN
        EXISTS_TAC `&n * (a:(A->complex)option->real) t` THEN CONJ_TAC THENL
         [ASM_SIMP_TAC[ETA_AX; TR_SCHANUEL_TENSOR_HEIGHT_LOCAL_BOUND_NEG];
          MP_TAC(SPECL [`&n`; `&C`] REAL_LE_MUL) THEN REWRITE_TAC[REAL_POS] THEN
          REAL_ARITH_TAC]];
      ASM_SMT_TAC[REAL_OF_NUM_MUL]];
    ASM_SMT_TAC[TR_SCHANUEL_TENSOR_HEIGHT_AT_MOST_MONO];
    ASM_SMT_TAC[TR_SCHANUEL_TENSOR_HEIGHT_LOCAL_BOUND_MONO];
    REWRITE_TAC[tr_schanuel_tensor_height_at_most] THEN DISCH_TAC THEN
    MP_TAC(ISPECL
     [`k:A ring`; `p:(S)layout#(idx->A)->real`; `tr_tensor_layout_pow (L:(S)layout) n`;
      `tr_tensor_tpow k (v:idx->A) n`; `(E:(A->complex)option->idx->A) t`;
      `s0:S->bool`; `\s:S. s`] TR_SCHANUEL_TENSOR_HEIGHT_DEFECT_COST_LEMMA) THEN
    ASM_SMT_TAC[IMAGE_ID; TR_TENSOR_LAYOUT_SUPP_POW;
      TR_SCHANUEL_TENSOR_HEIGHT_AT_MOST_MONO]]);;
