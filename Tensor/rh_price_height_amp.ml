(* ========================================================================= *)
(* Amplifying a two-term expansion. For a tensor E + Z (E small, Z cheap)    *)
(* the n-th power splits by the number of factors Z in each word             *)
(* (RH_PRICE_HEIGHT_TPOW_SPLIT): the low part (fewer than n theta factors    *)
(* Z) stays small at every finite place (RH_PRICE_HEIGHT_FIN_LOW) and at     *)
(* infinity, paying a bit per factor (RH_PRICE_HEIGHT_ARCH_LOW, and the      *)
(* crude RH_PRICE_HEIGHT_ARCH_HIGH), and the high part stays cheap: its      *)
(* price saves theta g per factor, less the toll of the width                *)
(* (RH_PRICE_HEIGHT_VAL_HIGH).                                               *)
(*                                                                           *)
(*   rh_price_height_toll s             the toll: the width of s times log 2 *)
(*   rh_price_height_low k E Z n theta  the low part of the n-th power       *)
(*   rh_price_height_high k E Z n theta the high part of the n-th power      *)
(*                                                                           *)
(* Encoding (conventions of Tensor/rh_price_product_formula.ml and           *)
(* Tensor/rh_price_height_arithmetic.ml).                                    *)
(* - The field K is a ring k:A ring; the tensors are E, Z:idx->A with values *)
(*   in ring_carrier k on the format X. The words are the elements of        *)
(*   cartesian_product {i | i < n} (\i. (:bool)) (as for the families        *)
(*   indexed by i < n in Tensor/rh_price_soft.ml); the number of factors Z   *)
(*   of a word f is the real sum over i < n of (if f i then &1 else &0); the *)
(*   word tensor is tr_tensor_tpi k {i | i < n} (\i. if f i then Z else E).  *)
(*   The low and the high part are ring sums over all words of the word      *)
(*   tensor or ring_0 k, according to whether that number is less than       *)
(*   n theta; they are tensors on the format ixpow X n of the power layout.  *)
(* - RH_PRICE_HEIGHT_TPOW_SPLIT, RH_PRICE_HEIGHT_FIN_LOW: equalities and     *)
(*   bounds at the points x of ixpow X n; the tensor E + Z is                *)
(*   \y. ring_add k (E y) (Z y).                                             *)
(* - RH_PRICE_HEIGHT_FIN_LOW: a finite place is P IN tr_arith_fin_place k    *)
(*   with the absolute value tr_arith_fin_place_abv k P, for number_field k. *)
(* - RH_PRICE_HEIGHT_ARCH_LOW, RH_PRICE_HEIGHT_ARCH_HIGH: an infinite place  *)
(*   is w IN infinite_places k and the magnitude at w is rh_price_arch_eu w  *)
(*   on the format X or ixpow X n, for FINITE X.                             *)
(* - RH_PRICE_HEIGHT_VAL_HIGH: the cold price is H with rh_cold_price k H;   *)
(*   s is FINITE and not empty; p and g are reals with the bounds            *)
(*   rh_bot_le (H L E) (SOME p) and rh_bot_le (H L Z) (SOME(p - g)).         *)
(* Arithmetic priority: real.                                                *)
(* ========================================================================= *)

type_invention_error := false;;
needs "Tensor/rh_price_product_formula.ml";;
needs "Tensor/rh_price_arch.ml";;
needs "Tensor/rh_price_height_arithmetic.ml";;
needs "Tensor/rh_price_sum.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* The toll and the two parts of a power.                                    *)
(* ------------------------------------------------------------------------- *)

let rh_price_height_toll = new_definition
 `rh_price_height_toll (s:real^2->bool) = tr_tensor_flat_width s * log(&2)`;;

let rh_price_height_low = new_definition
 `rh_price_height_low (k:A ring) (E:idx->A) (Z:idx->A) (n:num) (theta:real) =
    \x. ring_sum k (cartesian_product {i:num | i < n} (\i. (:bool)))
          (\f. if sum {i:num | i < n} (\i. if f i then &1 else &0) <
                  &n * theta
               then tr_tensor_tpi k {i:num | i < n} (\i. if f i then Z else E) x
               else ring_0 k)`;;

let rh_price_height_high = new_definition
 `rh_price_height_high (k:A ring) (E:idx->A) (Z:idx->A) (n:num) (theta:real) =
    \x. ring_sum k (cartesian_product {i:num | i < n} (\i. (:bool)))
          (\f. if ~(sum {i:num | i < n} (\i. if f i then &1 else &0) <
                    &n * theta)
               then tr_tensor_tpi k {i:num | i < n} (\i. if f i then Z else E) x
               else ring_0 k)`;;

let RH_PRICE_HEIGHT_WORDS_LEMMA = prove
 (`!n. FINITE (cartesian_product {i:num | i < n} (\i. (:bool))) /\
       CARD (cartesian_product {i:num | i < n} (\i. (:bool))) = 2 EXP n`,
  ASM_SMT_TAC[TR_BASIC_CARD_CARTESIAN_PRODUCT; FINITE_NUMSEG_LT; FINITE_BOOL;
    CARD_BOOL; NPRODUCT_CONST; CARD_NUMSEG_LT]);;

let RH_PRICE_HEIGHT_LETTERS_LEMMA = prove
 (`!n (f:num->bool) a d.
        sum {i:num | i < n} (\i. if f i then a + d else a) =
        &n * a + sum {i:num | i < n} (\i. if f i then &1 else &0) * d`,
  REPEAT GEN_TAC THEN
  TRANS_TAC EQ_TRANS
   `sum {i:num | i < n} (\i. a + (if (f:num->bool) i then &1 else &0) * d)` THEN
  CONJ_TAC THENL
   [ASM_SMT_TAC[SUM_EQ];
    SIMP_TAC[SUM_ADD; FINITE_NUMSEG_LT; SUM_CONST; CARD_NUMSEG_LT; SUM_RMUL]]);;

let RH_PRICE_HEIGHT_UNIV_BOOL_LEMMA = prove
 (`!(k:A ring) (g:bool->A).
        g T IN ring_carrier k /\ g F IN ring_carrier k
        ==> ring_sum k (:bool) g = ring_add k (g F) (g T)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `(:bool) = {F,T}` SUBST1_TAC THENL
   [REWRITE_TAC[EXTENSION; IN_UNIV; IN_INSERT; NOT_IN_EMPTY] THEN MESON_TAC[];
    ALL_TAC] THEN
  ASM_SIMP_TAC[RING_SUM_CLAUSES; FINITE_INSERT; FINITE_EMPTY] THEN
  REWRITE_TAC[IN_INSERT; NOT_IN_EMPTY] THEN ASM_SIMP_TAC[RING_ADD_RZERO]);;

let RH_PRICE_HEIGHT_TPOW_SPLIT = prove
 (`!(k:A ring) E Z (X:idx->bool) n theta x.
        (!y. y IN X ==> E y IN ring_carrier k /\ Z y IN ring_carrier k) /\
        x IN ixpow X n
        ==> tr_tensor_tpow k (\y. ring_add k (E y) (Z y)) n x =
            ring_add k (rh_price_height_low k E Z n theta x)
                       (rh_price_height_high k E Z n theta x)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `!i. i < n ==> ixapp {i:num | i < n} x i IN X` ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    MATCH_MP_TAC TR_BASIC_IXAPP_IN_IXPI THEN
    RULE_ASSUM_TAC(REWRITE_RULE[ixpow]) THEN
    ASM_REWRITE_TAC[FINITE_NUMSEG_LT; IN_ELIM_THM];
    ALL_TAC] THEN
  REWRITE_TAC[tr_tensor_tpow; TR_TENSOR_TPI_APPLY; rh_price_height_low;
              rh_price_height_high] THEN
  TRANS_TAC EQ_TRANS
   `ring_product k {i:num | i < n}
      (\i. ring_sum k (:bool)
             (\b. if b then (Z:idx->A) (ixapp {i | i < n} x i)
                  else E (ixapp {i | i < n} x i)))` THEN
  CONJ_TAC THENL
   [ASM_SMT_TAC[RING_PRODUCT_EQ; RH_PRICE_HEIGHT_UNIV_BOOL_LEMMA]; ALL_TAC] THEN
  W(MP_TAC o PART_MATCH (lhand o rand) TR_TENSOR_LAYOUT_PRODUCT_SUM_LEMMA o
    lhand o snd) THEN
  ANTS_TAC THENL
   [ASM_SMT_TAC[FINITE_NUMSEG_LT; FINITE_BOOL];
    DISCH_THEN SUBST1_TAC] THEN
  MP_TAC(SPEC `n:num` RH_PRICE_HEIGHT_WORDS_LEMMA) THEN STRIP_TAC THEN
  W(MP_TAC o PART_MATCH (rand o rand) RING_SUM_ADD o rand o snd) THEN
  ANTS_TAC THENL
   [ASM_SMT_TAC[RING_PRODUCT; RING_0];
    DISCH_THEN(SUBST1_TAC o SYM)] THEN
  MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `f:num->bool` THEN DISCH_TAC THEN
  REWRITE_TAC[COND_RATOR] THEN
  ASM_SMT_TAC[RING_ADD_LZERO; RING_ADD_RZERO; RING_PRODUCT]);;

(* ------------------------------------------------------------------------- *)
(* Size bounds for the low part, crude bound for the high part.              *)
(* ------------------------------------------------------------------------- *)

let RH_PRICE_HEIGHT_IXAPP_LEMMA = prove
 (`!(X:idx->bool) n x i. x IN ixpow X n /\ i < n ==> ixapp {i:num | i < n} x i IN X`,
  SIMP_TAC[ixpow; TR_BASIC_IXAPP_IN_IXPI; FINITE_NUMSEG_LT; IN_ELIM_THM]);;

let RH_PRICE_HEIGHT_FIN_LOW = prove
 (`!(k:A ring) P E Z (X:idx->bool) n theta a d x.
        number_field k /\ P IN tr_arith_fin_place k /\ &0 <= d /\
        (!y. y IN X ==> E y IN ring_carrier k /\ Z y IN ring_carrier k) /\
        (!y. y IN X ==> tr_arith_fin_place_abv k P (E y) <= exp a) /\
        (!y. y IN X ==> tr_arith_fin_place_abv k P (Z y) <= exp(a + d)) /\
        x IN ixpow X n
        ==> tr_arith_fin_place_abv k P (rh_price_height_low k E Z n theta x)
            <= exp(&n * (a + theta * d))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPEC `n:num` RH_PRICE_HEIGHT_WORDS_LEMMA) THEN STRIP_TAC THEN
  MP_TAC(SPEC_ALL TR_ARITH_FIN_PLACE_ABV) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  REWRITE_TAC[rh_price_height_low] THEN
  MATCH_MP_TAC RH_PRICE_HEIGHT_ABV_SUM_LE THEN ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `f:num->bool` THEN DISCH_TAC THEN
  COND_CASES_TAC THENL
   [REWRITE_TAC[TR_TENSOR_TPI_APPLY; RING_PRODUCT] THEN
    MP_TAC(ISPECL [`k:A ring`; `tr_arith_fin_place_abv (k:A ring) P`;
                   `\i. (if (f:num->bool) i then (Z:idx->A) else E)
                          (ixapp {i:num | i < n} x i)`;
                   `{i:num | i < n}`] ABSOLUTE_VALUE_RING_PRODUCT) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[FINITE_NUMSEG_LT; IN_ELIM_THM] THEN
     ASM_SMT_TAC[NUMBER_FIELD_IMP_FIELD; FIELD_NONTRIVIAL;
       RH_PRICE_HEIGHT_IXAPP_LEMMA];
      DISCH_THEN SUBST1_TAC] THEN
    TRANS_TAC REAL_LE_TRANS `product {i:num | i < n} (\i. exp(if (f:num->bool) i then
      a + d else a))` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC PRODUCT_LE THEN REWRITE_TAC[FINITE_NUMSEG_LT; IN_ELIM_THM] THEN
      ASM_SMT_TAC[RH_PRICE_HEIGHT_IXAPP_LEMMA; ABSOLUTE_VALUE_POS];
      SIMP_TAC[GSYM REAL_EXP_SUM; FINITE_NUMSEG_LT; REAL_EXP_MONO_LE;
               RH_PRICE_HEIGHT_LETTERS_LEMMA] THEN
      MATCH_MP_TAC(REAL_ARITH `c * d <= (n * t) * d
                               ==> n * a + c * d <= n * (a + t * d)`) THEN
      MATCH_MP_TAC REAL_LE_RMUL THEN ASM_REAL_ARITH_TAC];
    ASM_SIMP_TAC[RING_0; ABSOLUTE_VALUE_0; REAL_EXP_POS_LE]]);;

let RH_PRICE_HEIGHT_SUM_LE_LEMMA = prove
 (`!(f:(num->bool)->real) g s.
        FINITE s /\ (!u. u IN s ==> f u <= g u) ==> sum s f <= sum s g`,
  MATCH_ACCEPT_TAC SUM_LE);;

let RH_PRICE_HEIGHT_EU_SUM_LE_LEMMA = prove
 (`!(k:A ring) w (X:idx->bool) (W:(num->bool)->bool) TT.
        w IN infinite_places k /\ FINITE X /\ FINITE W /\
        (!f y. f IN W /\ y IN X ==> TT f y IN ring_carrier k)
        ==> rh_price_arch_eu w X (\y. ring_sum k W (\f. TT f y)) <=
            sum W (\f. rh_price_arch_eu w X (TT f))`,
  MATCH_ACCEPT_TAC RH_PRICE_ARCH_EU_SUM_LE);;

let RH_PRICE_HEIGHT_ARCH_PART_LEMMA = prove
 (`!(k:A ring) w E Z (X:idx->bool) n a d r (Pr:(num->bool)->bool).
        w IN infinite_places k /\ FINITE X /\
        (!y. y IN X ==> E y IN ring_carrier k /\ Z y IN ring_carrier k) /\
        rh_price_arch_eu w X E <= exp a /\
        rh_price_arch_eu w X Z <= exp(a + d) /\
        (!f. f IN cartesian_product {i:num | i < n} (\i. (:bool)) /\ Pr f
             ==> &n * a + sum {i:num | i < n} (\i. if f i then &1 else &0) * d
                 <= &n * r)
        ==> rh_price_arch_eu w (ixpow X n)
              (\x. ring_sum k (cartesian_product {i:num | i < n} (\i. (:bool)))
                     (\f. if Pr f
                          then tr_tensor_tpi k {i:num | i < n}
                                 (\i. if f i then Z else E) x
                          else ring_0 k))
            <= exp(&n * (r + log(&2)))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPEC `n:num` RH_PRICE_HEIGHT_WORDS_LEMMA) THEN STRIP_TAC THEN
  SUBGOAL_THEN `FINITE (ixpow (X:idx->bool) n)` ASSUME_TAC THENL
   [ASM_SMT_TAC[ixpow; TR_BASIC_FINITE_IXPI; FINITE_NUMSEG_LT]; ALL_TAC] THEN
  TRANS_TAC REAL_LE_TRANS `sum (cartesian_product {i:num | i < n} (\i. (:bool))) (\f.
    rh_price_arch_eu (w:A->real) (ixpow X n) (\x. if Pr f then tr_tensor_tpi k {i:num
    | i < n} (\i. if (f:num->bool) i then (Z:idx->A) else E) x else ring_0 k))` THEN
  CONJ_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `w:A->real`; `ixpow (X:idx->bool) n`;
                   `cartesian_product {i:num | i < n} (\i. (:bool))`;
                   `\(f:num->bool) (x:idx).
                       if Pr f
                       then tr_tensor_tpi k {i:num | i < n}
                              (\i. if f i then (Z:idx->A) else E) x
                       else ring_0 k`] RH_PRICE_HEIGHT_EU_SUM_LE_LEMMA) THEN
    ASM_SMT_TAC[TR_TENSOR_TPI_APPLY; RING_PRODUCT; RING_0];
    ALL_TAC] THEN
  TRANS_TAC REAL_LE_TRANS `sum (cartesian_product {i:num | i < n} (\i. (:bool))) (\f.
    exp(&n * r))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC RH_PRICE_HEIGHT_SUM_LE_LEMMA THEN ASM_REWRITE_TAC[] THEN
    X_GEN_TAC `f:num->bool` THEN DISCH_TAC THEN
    ASM_CASES_TAC `(Pr:(num->bool)->bool) f` THEN ASM_REWRITE_TAC[] THENL
     [REWRITE_TAC[ETA_AX; ixpow] THEN
      MP_TAC(ISPECL [`k:A ring`; `w:A->real`; `{i:num | i < n}`;
                     `\i:num. (X:idx->bool)`;
                     `\i:num. if (f:num->bool) i then (Z:idx->A) else E`]
             RH_PRICE_ARCH_EU_TPI) THEN
      ANTS_TAC THENL
       [ASM_SMT_TAC[FINITE_NUMSEG_LT];
        DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[]] THEN
      TRANS_TAC REAL_LE_TRANS `product {i:num | i < n} (\i. exp(if (f:num->bool) i
        then a + d else a))` THEN
      CONJ_TAC THENL
       [MATCH_MP_TAC PRODUCT_LE THEN REWRITE_TAC[FINITE_NUMSEG_LT; IN_ELIM_THM] THEN
        ASM_SMT_TAC[RH_PRICE_ARCH_EU_NONNEG];
        ASM_SIMP_TAC[GSYM REAL_EXP_SUM; FINITE_NUMSEG_LT; REAL_EXP_MONO_LE;
          RH_PRICE_HEIGHT_LETTERS_LEMMA]];
      ASM_SIMP_TAC[RH_PRICE_ARCH_EU_ZERO; REAL_EXP_POS_LE]];
    ASM_SMT_TAC[SUM_CONST; REAL_EXP_ADD; REAL_EXP_N; EXP_LOG;
      REAL_POW_MUL; REAL_OF_NUM_POW]]);;

let RH_PRICE_HEIGHT_ARCH_LOW = prove
 (`!(k:A ring) w E Z (X:idx->bool) n theta a d.
        w IN infinite_places k /\ FINITE X /\ &0 <= d /\
        (!y. y IN X ==> E y IN ring_carrier k /\ Z y IN ring_carrier k) /\
        rh_price_arch_eu w X E <= exp a /\
        rh_price_arch_eu w X Z <= exp(a + d)
        ==> rh_price_arch_eu w (ixpow X n) (rh_price_height_low k E Z n theta)
            <= exp(&n * (a + theta * d + log(&2)))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[rh_price_height_low] THEN
  MP_TAC(ISPECL [`k:A ring`; `w:A->real`; `E:idx->A`; `Z:idx->A`; `X:idx->bool`;
                 `n:num`; `a:real`; `d:real`; `a + theta * d`;
                 `\f:num->bool. sum {i:num | i < n} (\i. if f i then &1 else &0) <
                                &n * theta`] RH_PRICE_HEIGHT_ARCH_PART_LEMMA) THEN
  REWRITE_TAC[REAL_ADD_ASSOC] THEN DISCH_THEN MATCH_MP_TAC THEN
  ASM_SMT_TAC[REAL_LE_RMUL]);;

let RH_PRICE_HEIGHT_ARCH_HIGH = prove
 (`!(k:A ring) w E Z (X:idx->bool) n theta a.
        w IN infinite_places k /\ FINITE X /\
        (!y. y IN X ==> E y IN ring_carrier k /\ Z y IN ring_carrier k) /\
        rh_price_arch_eu w X E <= exp a /\
        rh_price_arch_eu w X Z <= exp a
        ==> rh_price_arch_eu w (ixpow X n) (rh_price_height_high k E Z n theta)
            <= exp(&n * (a + log(&2)))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[rh_price_height_high] THEN
  MATCH_MP_TAC RH_PRICE_HEIGHT_ARCH_PART_LEMMA THEN
  ASM_SMT_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The price of the high part.                                               *)
(* ------------------------------------------------------------------------- *)

let RH_PRICE_HEIGHT_VAL_SUM_LE_LEMMA = prove
 (`!(k:A ring) W v (P:flex_price)
    (U:(num->bool)->bool) s L TT b.
        rh_price k W v P /\ FINITE U /\ FINITE s /\ ~(s = {}) /\
        tr_tensor_layout_supp L SUBSET s /\
        (!f y. f IN U /\ y IN tr_tensor_layout_fmt L
               ==> TT f y IN ring_carrier k) /\
        (!f. f IN U ==> rh_bot_le (P L (TT f)) b)
        ==> rh_bot_le (P L (\y. ring_sum k U (\f. TT f y)))
                      (rh_bot_add b (SOME(W s * lib_rlog(&(CARD U)))))`,
  MATCH_ACCEPT_TAC RH_PRICE_VAL_SUM_LE);;

let RH_PRICE_HEIGHT_VAL_HIGH = prove
 (`!(k:A ring) (H:plane_price) L E Z n theta s p g.
        rh_cold_price k H /\ FINITE s /\ ~(s = {}) /\
        tr_tensor_layout_supp L SUBSET s /\ &0 <= g /\
        (!x. x IN tr_tensor_layout_fmt L
             ==> E x IN ring_carrier k /\ Z x IN ring_carrier k) /\
        rh_bot_le (H L E) (SOME p) /\ rh_bot_le (H L Z) (SOME(p - g))
        ==> rh_bot_le
              (H (tr_tensor_layout_pow L n) (rh_price_height_high k E Z n theta))
              (SOME(&n * (p - theta * g + rh_price_height_toll s)))`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP RH_COLD_PRICE_PRICE) THEN
  MP_TAC(SPEC `n:num` RH_PRICE_HEIGHT_WORDS_LEMMA) THEN STRIP_TAC THEN
  REWRITE_TAC[rh_price_height_high] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `tr_tensor_flat_width`; `rh_triv_av (k:A ring)`; `H:plane_price`;
    `cartesian_product {i:num | i < n} (\i. (:bool))`; `s:real^2->bool`;
    `tr_tensor_layout_pow (L:(real^2)layout) n`;
    `\(f:num->bool) (x:idx).
        if ~(sum {i:num | i < n} (\i. if f i then &1 else &0) < &n * theta)
        then tr_tensor_tpi k {i:num | i < n}
               (\i. if f i then (Z:idx->A) else E) x
        else ring_0 k`;
    `SOME(&n * (p - theta * g))`] RH_PRICE_HEIGHT_VAL_SUM_LE_LEMMA) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [ASM_SMT_TAC[TR_TENSOR_LAYOUT_SUPP_POW];
      ASM_SMT_TAC[TR_TENSOR_TPI_APPLY; RING_PRODUCT; RING_0];
      X_GEN_TAC `f:num->bool` THEN DISCH_TAC THEN
      ASM_CASES_TAC
       `sum {i:num | i < n} (\i. if (f:num->bool) i then &1 else &0) <
        &n * theta` THEN
      ASM_REWRITE_TAC[] THENL
       [FIRST_ASSUM(fun th -> REWRITE_TAC[MATCH_MP RH_FLEX_PRICE_VAL_ZERO th]) THEN
        REWRITE_TAC[RH_BOT_LE];
        ALL_TAC] THEN
      REWRITE_TAC[ETA_AX; tr_tensor_layout_pow] THEN
      MP_TAC(ISPECL [`k:A ring`; `rh_triv_av (k:A ring)`; `H:plane_price`;
                     `{i:num | i < n}`; `\i:num. (L:(real^2)layout)`;
                     `\i:num. if (f:num->bool) i then (Z:idx->A) else E`]
             RH_FLEX_PRICE_VAL_TPI) THEN
      ANTS_TAC THENL
       [ASM_SMT_TAC[FINITE_NUMSEG_LT];
        DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[]] THEN
      TRANS_TAC RH_BOT_LE_TRANS `rh_bot_sum {i:num | i < n} (\i. SOME(if
        (f:num->bool) i then p + --g else p))` THEN
      CONJ_TAC THENL
       [ASM_SMT_TAC[RH_SOFT_BOT_SUM_MONO; FINITE_NUMSEG_LT];
        MP_TAC(ISPECL [`{i:num | i < n}`;
                       `\i:num. SOME(if (f:num->bool) i then p + --g else p)`;
                       `\i:num. if (f:num->bool) i then p + --g else p`]
               RH_BOT_SUM_SOME) THEN
        REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
        REWRITE_TAC[RH_BOT_LE; RH_PRICE_HEIGHT_LETTERS_LEMMA] THEN
        MATCH_MP_TAC(REAL_ARITH `(n * t) * g <= c * g
                                 ==> n * p + c * --g <= n * (p - t * g)`) THEN
        MATCH_MP_TAC REAL_LE_RMUL THEN ASM_REAL_ARITH_TAC]];
    ASM_SMT_TAC[RH_BOT_ADD; rh_price_height_toll;
      REAL_OF_NUM_POW; LIB_RLOG_POW; LIB_RLOG_POS]]);;
