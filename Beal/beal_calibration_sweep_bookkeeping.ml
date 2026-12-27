(* ========================================================================= *)
(* The accounting that turns the dither inequality (a bound for a cost by    *)
(* the leaf cost, the marker cost, the entropy bill and the padding, less    *)
(* the reward) into the bound of the normalized cost by the predicted cost   *)
(* beal_cal_sweep_data_pred plus the errors: the five per-packet terms,      *)
(* their comparison with the terms of the predicted cost, and the theorem    *)
(* BEAL_CAL_SWEEP_DATA_DITHER_TEST_PRICE.                                    *)
(*                                                                           *)
(*   the five per-packet terms     beal_cal_sweep_data_leaf_term k sd a,     *)
(*                                 _band_term J sd a, _marker_term J sd a,   *)
(*                                 _pad_term J sd H a, _reward_term J sd H a *)
(*   the comparisons               BEAL_CAL_SWEEP_DATA_PRED_SPLIT,           *)
(*                                 _LEAF_COST_EQ, _BAND_BOUND, _VOL_BOUND,   *)
(*                                 _DEPTH_ID, _LEAF_BOUND, _DEPTH_MEAN,      *)
(*                                 _COST_NORM                                *)
(*                                                                           *)
(* Encoding (see Beal/beal_calibration_sweep_setup.ml).                      *)
(* - Generic in the field: k:K ring. Expectations over A are                 *)
(*   sum A f / &(CARD A); sums over the labels of a are sums over the set    *)
(*   beal_cal_sweep_data_labels J sd a; the degree of the field over the     *)
(*   rationals is extension_degree (subfield_generated k {},k) I; the powers *)
(*   of the rate g are beal_rate_r g (&n), beal_rate_r g (-- &n).            *)
(* - The hypothesis on the leaf bands (for all bands D, the leaf band of D   *)
(*   is at most 4 eta longer) quantifies over the type beal_band.            *)
(* - Hypotheses: number_field k, FINITE A, FINITE J, ~(A = {}), the typing   *)
(*   of the sweep data (beal_cal_sweep_data k q A J sd) where the proof uses *)
(*   the packet, and a IN A for the row index.                               *)
(* Inputs: Beal/beal_calibration_sweep_setup.ml.                             *)
(* Used in Beal/beal_calibration_sweep_reduction.ml                          *)
(* (BEAL_CAL_SWEEP_DATA_DITHER_TEST_PRICE, with the error term               *)
(* beal_cal_sweep_data_error of Beal/beal_calibration_sweep_instantiate.ml,  *)
(* which is the bracket on the right of the theorem).                        *)
(* Arithmetic priority: real.                                                *)
(* ========================================================================= *)

type_invention_error := false;;
needs "Beal/pbeal_prelude.ml";;
needs "Beal/beal_prelude.ml";;
needs "Beal/beal_calibration_sweep_setup.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* The five per-packet terms.                                                *)
(* ------------------------------------------------------------------------- *)

let beal_cal_sweep_data_leaf_term = new_definition
 `beal_cal_sweep_data_leaf_term (k:K ring) (sd:beal_cal_sweep_data) (a:idx) =
    beal_cal_sweep_data_base sd * beal_cal_sweep_data_vol k sd a`;;

let beal_cal_sweep_data_band_term = new_definition
 `beal_cal_sweep_data_band_term (J:idx->bool) (sd:beal_cal_sweep_data)
                                (a:idx) =
    sum (beal_cal_sweep_data_labels J sd a)
        (\j. &2 * beal_band_len (beal_cal_sweep_data_band sd j) *
             (beal_cal_sweep_data_top sd -
              beal_cal_rebate_f (beal_cal_sweep_data_reb sd j) a))`;;

let beal_cal_sweep_data_marker_term = new_definition
 `beal_cal_sweep_data_marker_term (J:idx->bool) (sd:beal_cal_sweep_data)
                                  (a:idx) =
    &2 * sum (beal_cal_sweep_data_labels J sd a)
             (\j. beal_band_len
                    (beal_angle_leaf
                       (beal_packet_angle (beal_cal_sweep_data_p sd))
                       (beal_cal_sweep_data_band sd j)) *
                  (beal_cal_sweep_data_top sd - beal_cal_sweep_data_base sd))`;;

let beal_cal_sweep_data_pad_term = new_definition
 `beal_cal_sweep_data_pad_term (J:idx->bool) (sd:beal_cal_sweep_data)
                               (H:real) (a:idx) =
    sum (beal_cal_sweep_data_labels J sd a)
        (\j. &2 * beal_band_len (beal_cal_sweep_data_band sd j) *
             (H - beal_cal_sweep_data_level sd a j))`;;

let beal_cal_sweep_data_reward_term = new_definition
 `beal_cal_sweep_data_reward_term (J:idx->bool) (sd:beal_cal_sweep_data)
                                  (H:real) (a:idx) =
    sum (beal_cal_sweep_data_labels J sd a)
        (\j. &2 * beal_band_len (beal_cal_sweep_data_band sd j) *
             (H - beal_cal_sweep_data_base sd))`;;

(* ------------------------------------------------------------------------- *)
(* The comparisons.                                                          *)
(* ------------------------------------------------------------------------- *)

let BEAL_CAL_SWEEP_DATA_PRED_SPLIT = prove
 (`!(k:K ring) A J sd.
        FINITE A
        ==> beal_cal_sweep_data_pred k A J sd =
            sum A (\a. beal_cal_sweep_data_h sd a *
                       beal_cal_sweep_data_vol k sd a) / &(CARD A) +
            sum A (\a. beal_cal_sweep_data_band_term J sd a) / &(CARD A)`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[beal_cal_sweep_data_pred; beal_cal_sweep_data_vol;
              beal_cal_sweep_data_band_term; beal_cal_sweep_data_band;
              beal_cal_sweep_data_labels; SUM_RESTRICT_SET] THEN
  ASM_SIMP_TAC[SUM_ADD] THEN REAL_ARITH_TAC);;

let BEAL_CAL_SWEEP_DATA_LEAF_COST_EQ = prove
 (`!(k:K ring) q A J sd g.
        number_field k /\ FINITE A /\
        beal_cal_sweep_data k q A J sd /\
        beal_cal_sweep_data_valid k q A J sd g
        ==> beal_cal_sweep_data_leaf_cost A sd =
            &q * beal_angle_omega (beal_packet_angle (beal_cal_sweep_data_p sd)) *
            sum A (\a. beal_cal_sweep_data_leaf_term k sd a)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP FINITE_COMPLEX_EMBEDDINGS) THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP COMPLEX_EMBEDDINGS_HAS_SIZE) THEN
  REWRITE_TAC[HAS_SIZE] THEN
  DISCH_THEN(ASSUME_TAC o CONJUNCT2) THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP NUMBER_FIELD_DEGREE_POS) THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP BEAL_CAL_SWEEP_DATA_VALID_Q_POS) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_CAL_SWEEP_DATA_VALID_TOTAL) THEN
  REPEAT DISCH_TAC THEN
  REWRITE_TAC[beal_cal_sweep_data_leaf_cost; beal_cal_sweep_data_leaf_term;
              beal_cal_sweep_data_vol; SUM_LMUL] THEN
  W(MP_TAC o PART_MATCH (lhand o rand) SUM_SWAP o rand o rand o rand o
    rand o snd) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  ASM_SIMP_TAC[SUM_CONST] THEN
  REWRITE_TAC[beal_packet_leaf_width; real_div; SUM_LMUL; SUM_RMUL] THEN
  ABBREV_TAC
   `ss = sum (A:idx->bool)
          (\a. log (&(CARD (beal_packet_leaf_alpha
                      (beal_packet_leaf (beal_cal_sweep_data_p
                         (sd:beal_cal_sweep_data)) a)))))` THEN
  SUBGOAL_THEN
   `~(&q = &0) /\
    ~(&(extension_degree (subfield_generated (k:K ring) {},k) I) = &0)`
  MP_TAC THENL
   [REWRITE_TAC[REAL_OF_NUM_EQ] THEN ASM_ARITH_TAC; ALL_TAC] THEN
  CONV_TAC REAL_FIELD);;

let BEAL_CAL_SWEEP_DATA_BAND_BOUND = prove
 (`!J (sd:beal_cal_sweep_data) H a.
        FINITE J /\
        beal_cal_sweep_data_base sd <= beal_cal_sweep_data_top sd /\
        (!D. beal_band_len
               (beal_angle_leaf
                  (beal_packet_angle (beal_cal_sweep_data_p sd)) D) <=
             beal_band_len D +
             &4 * beal_angle_eta (beal_packet_angle (beal_cal_sweep_data_p sd)))
        ==> beal_cal_sweep_data_marker_term J sd a +
            beal_cal_sweep_data_pad_term J sd H a -
            beal_cal_sweep_data_reward_term J sd H a <=
            beal_cal_sweep_data_band_term J sd a +
            &(CARD J) *
            (&8 * beal_angle_eta (beal_packet_angle (beal_cal_sweep_data_p sd)) *
             (beal_cal_sweep_data_top sd - beal_cal_sweep_data_base sd))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPEC_ALL BEAL_CAL_SWEEP_DATA_LABELS_FINITE) THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC `lb = beal_cal_sweep_data_labels J (sd:beal_cal_sweep_data) a` THEN
  STRIP_TAC THEN
  ASM_SIMP_TAC[beal_cal_sweep_data_marker_term; beal_cal_sweep_data_pad_term;
    beal_cal_sweep_data_reward_term; beal_cal_sweep_data_band_term; GSYM SUM_LMUL;
    GSYM SUM_ADD; GSYM SUM_SUB] THEN
  ABBREV_TAC
   `eta = beal_angle_eta (beal_packet_angle
            (beal_cal_sweep_data_p (sd:beal_cal_sweep_data)))` THEN
  ABBREV_TAC `top = beal_cal_sweep_data_top (sd:beal_cal_sweep_data)` THEN
  ABBREV_TAC `base = beal_cal_sweep_data_base (sd:beal_cal_sweep_data)` THEN
  TRANS_TAC REAL_LE_TRANS
   `sum (lb:idx->bool)
      (\j. &2 * beal_band_len (beal_cal_sweep_data_band
                                 (sd:beal_cal_sweep_data) j) *
           (top - beal_cal_rebate_f (beal_cal_sweep_data_reb sd j) a) +
           &8 * eta * (top - base))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC SUM_LE THEN ASM_SIMP_TAC[] THEN X_GEN_TAC `j:idx` THEN
    DISCH_TAC THEN ASM_SIMP_TAC[beal_cal_sweep_data_level] THEN
    FIRST_X_ASSUM(MP_TAC o SPEC
     `beal_cal_sweep_data_band (sd:beal_cal_sweep_data) j`) THEN
    MP_TAC(SPEC `beal_cal_sweep_data_band (sd:beal_cal_sweep_data) j`
      BEAL_BAND_LEN_POS) THEN
    SPEC_TAC(`beal_band_len
               (beal_angle_leaf
                  (beal_packet_angle (beal_cal_sweep_data_p sd))
                  (beal_cal_sweep_data_band (sd:beal_cal_sweep_data) j))`,
             `ll:real`) THEN
    SPEC_TAC(`beal_band_len (beal_cal_sweep_data_band
                (sd:beal_cal_sweep_data) j)`,`ln:real`) THEN
    SPEC_TAC(`beal_cal_rebate_f (beal_cal_sweep_data_reb
                (sd:beal_cal_sweep_data) j) a`,`f:real`) THEN
    REPEAT GEN_TAC THEN REPEAT DISCH_TAC THEN
    SUBGOAL_THEN
     `ll * (top - base) <= (ln + &4 * eta) * (top - base) /\
      ln * f <= ln * max base f`
    MP_TAC THENL
     [ASM_SMT_TAC[REAL_LE_LMUL];
      REAL_ARITH_TAC];
    ASM_SIMP_TAC[SUM_ADD; SUM_CONST] THEN
    MATCH_MP_TAC(REAL_ARITH `x <= y ==> a + x <= a + y`) THEN
    ASM_SMT_TAC[REAL_LE_RMUL; CARD_SUBSET; REAL_LE_MUL; BEAL_ANGLE_POS]]);;

let BEAL_CAL_SWEEP_DATA_VOL_BOUND = prove
 (`!(k:K ring) q A J sd g a.
        number_field k /\ beal_cal_sweep_data_valid k q A J sd g /\ a IN A
        ==> beal_cal_sweep_data_vol k sd a <=
            &(extension_degree (subfield_generated k {},k) I) *
            beal_rate_r g (&600000)`,
  ASM_SMT_TAC[COMPLEX_EMBEDDINGS_HAS_SIZE; HAS_SIZE; beal_cal_sweep_data_vol; SUM_BOUND;
    BEAL_CAL_SWEEP_DATA_VALID_LEN]);;

let BEAL_CAL_SWEEP_DATA_DEPTH_ID = prove
 (`!(sd:beal_cal_sweep_data) a.
        beal_cal_sweep_data_depth sd a =
        beal_cal_sweep_data_h sd a +
        max (beal_cal_sweep_data_base sd - beal_cal_sweep_data_h sd a) (&0)`,
  REWRITE_TAC[beal_cal_sweep_data_depth] THEN REAL_ARITH_TAC);;

let BEAL_CAL_SWEEP_DATA_LEAF_BOUND = prove
 (`!(k:K ring) q A J sd g a c.
        number_field k /\ beal_cal_sweep_data_valid k q A J sd g /\ a IN A
        ==> beal_cal_sweep_data_leaf_term k sd a +
            (beal_cal_sweep_data_depth sd a - beal_cal_sweep_data_base sd) *
            (beal_cal_sweep_data_vol k sd a + c) <=
            (beal_cal_sweep_data_h sd a * beal_cal_sweep_data_vol k sd a +
             max (beal_cal_sweep_data_base sd - beal_cal_sweep_data_h sd a)
                 (&0) *
             (&(extension_degree (subfield_generated k {},k) I) *
              beal_rate_r g (&600000))) +
            (beal_cal_sweep_data_depth sd a - beal_cal_sweep_data_base sd) * c`,
  REPEAT GEN_TAC THEN DISCH_THEN(MP_TAC o MATCH_MP BEAL_CAL_SWEEP_DATA_VOL_BOUND) THEN
  REWRITE_TAC[beal_cal_sweep_data_leaf_term; BEAL_CAL_SWEEP_DATA_DEPTH_ID] THEN
  SPEC_TAC(`&(extension_degree (subfield_generated (k:K ring) {},k) I) *
            beal_rate_r g (&600000)`,`B:real`) THEN
  GEN_TAC THEN DISCH_TAC THEN
  MP_TAC(ISPECL
   [`max (beal_cal_sweep_data_base (sd:beal_cal_sweep_data) -
          beal_cal_sweep_data_h sd a) (&0)`;
    `beal_cal_sweep_data_vol (k:K ring) sd a`; `B:real`] REAL_LE_LMUL) THEN
  ASM_SMT_TAC[]);;

let BEAL_CAL_SWEEP_DATA_DEPTH_MEAN = prove
 (`!(k:K ring) q A J sd g.
        FINITE A /\ ~(A = {}) /\ beal_cal_sweep_data_valid k q A J sd g
        ==> sum A (\a. beal_cal_sweep_data_depth sd a -
                       beal_cal_sweep_data_base sd) / &(CARD A) <=
            beal_rate_r g (&6000) + beal_rate_r g (-- &9000000)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP BEAL_CAL_SWEEP_DATA_VALID_MEAN) THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP BEAL_CAL_SWEEP_DATA_VALID_TAIL) THEN
  SUBGOAL_THEN `&0 < &(CARD (A:idx->bool))` ASSUME_TAC THENL
   [ASM_SIMP_TAC[REAL_OF_NUM_LT; CARD_EQ_0; LT_NZ]; ALL_TAC] THEN
  REWRITE_TAC[BEAL_CAL_SWEEP_DATA_DEPTH_ID; REAL_ARITH `(h + m) - b:real = (h - b) + m`] THEN
  ASM_SIMP_TAC[SUM_ADD; SUM_SUB; SUM_CONST] THEN
  SUBGOAL_THEN
   `(&(CARD (A:idx->bool)) * beal_cal_sweep_data_base (sd:beal_cal_sweep_data)) /
    &(CARD A) = beal_cal_sweep_data_base sd`
  MP_TAC THENL
   [UNDISCH_TAC `&0 < &(CARD (A:idx->bool))` THEN CONV_TAC REAL_FIELD;
    ALL_TAC] THEN
  REWRITE_TAC[real_div; REAL_ADD_RDISTRIB; REAL_SUB_RDISTRIB] THEN
  REAL_ARITH_TAC);;

let BEAL_CAL_SWEEP_DATA_COST_NORM_LEMMA_1 = prove
 (`!q w n l m cc p r e.
      &0 < q /\ &0 < w /\ &0 < n
      ==> (q * w * l + (&2 * q * w * m) + ((q * (w * cc) + q * n * e) +
           (q * w * p - q * w * r))) / (q * w * n) =
          ((l + cc) / n + (&2 * m + p - r) / n) + e / w`,
  CONV_TAC REAL_FIELD);;

let BEAL_CAL_SWEEP_DATA_COST_NORM = prove
 (`!(k:K ring) q A J sd g H c e.
        number_field k /\ FINITE A /\ ~(A = {}) /\
        beal_cal_sweep_data k q A J sd /\
        beal_cal_sweep_data_valid k q A J sd g
        ==> (beal_cal_sweep_data_leaf_cost A sd +
             beal_cal_sweep_data_marker_cost q A J sd +
             beal_cal_sweep_data_entropy k q A sd c e +
             beal_cal_sweep_data_padding q A J sd H -
             beal_cal_sweep_data_reward q A J sd H) /
            (&q * beal_angle_omega (beal_packet_angle (beal_cal_sweep_data_p sd)) *
             &(CARD A)) =
            (sum A (\a. beal_cal_sweep_data_leaf_term k sd a +
                        (beal_cal_sweep_data_depth sd a -
                         beal_cal_sweep_data_base sd) *
                        (beal_cal_sweep_data_vol k sd a + c)) / &(CARD A) +
             sum A (\a. beal_cal_sweep_data_marker_term J sd a +
                        beal_cal_sweep_data_pad_term J sd H a -
                        beal_cal_sweep_data_reward_term J sd H a) / &(CARD A)) +
            e / beal_angle_omega (beal_packet_angle (beal_cal_sweep_data_p sd))`,
  REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[BEAL_CAL_SWEEP_DATA_LEAF_COST_EQ] THEN
  REWRITE_TAC[beal_cal_sweep_data_marker_cost; beal_cal_sweep_data_entropy;
              beal_cal_sweep_data_padding; beal_cal_sweep_data_reward;
              beal_cal_sweep_data_marker_term; beal_cal_sweep_data_pad_term;
              beal_cal_sweep_data_reward_term] THEN
  ASM_SMT_TAC[SUM_ADD; SUM_SUB; SUM_LMUL; BEAL_CAL_SWEEP_DATA_COST_NORM_LEMMA_1;
    BEAL_ANGLE_OMEGA_POS; CARD_EQ_0; BEAL_CAL_SWEEP_DATA_VALID_Q_POS]);;

(* ------------------------------------------------------------------------- *)
(* Billing the dither inequality: the bound of the normalized cost.          *)
(* ------------------------------------------------------------------------- *)

let BEAL_CAL_SWEEP_DATA_DITHER_TEST_PRICE = prove
 (`!(k:K ring) q A J sd g c e H cost.
        number_field k /\ FINITE A /\ ~(A = {}) /\ FINITE J /\
        beal_cal_sweep_data k q A J sd /\
        beal_cal_sweep_data_valid k q A J sd g /\
        beal_cal_sweep_data_base sd <= beal_cal_sweep_data_top sd /\
        (!D. beal_band_len
               (beal_angle_leaf
                  (beal_packet_angle (beal_cal_sweep_data_p sd)) D) <=
             beal_band_len D +
             &4 * beal_angle_eta (beal_packet_angle (beal_cal_sweep_data_p sd))) /\
        &0 <= c /\
        cost + beal_cal_sweep_data_reward q A J sd H <=
        beal_cal_sweep_data_leaf_cost A sd +
        beal_cal_sweep_data_marker_cost q A J sd +
        beal_cal_sweep_data_entropy k q A sd c e +
        beal_cal_sweep_data_padding q A J sd H
        ==> cost /
            (&q * beal_angle_omega (beal_packet_angle (beal_cal_sweep_data_p sd)) *
             &(CARD A)) <=
            beal_cal_sweep_data_pred k A J sd +
            (beal_rate_r g (-- &9000000) *
             (&(extension_degree (subfield_generated k {},k) I) *
              beal_rate_r g (&600000)) +
             (beal_rate_r g (&6000) + beal_rate_r g (-- &9000000)) * c +
             &(CARD J) *
             (&8 * beal_angle_eta (beal_packet_angle (beal_cal_sweep_data_p sd)) *
              (beal_cal_sweep_data_top sd - beal_cal_sweep_data_base sd)) +
             e / beal_angle_omega (beal_packet_angle (beal_cal_sweep_data_p sd)))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `&0 < &(CARD (A:idx->bool))` ASSUME_TAC THENL
   [ASM_SIMP_TAC[REAL_OF_NUM_LT; CARD_EQ_0; LT_NZ]; ALL_TAC] THEN
  SUBGOAL_THEN
   `&0 < &q * beal_angle_omega (beal_packet_angle
             (beal_cal_sweep_data_p (sd:beal_cal_sweep_data))) *
          &(CARD (A:idx->bool))`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[REAL_LT_MUL; BEAL_ANGLE_OMEGA_POS; BEAL_CAL_SWEEP_DATA_VALID_Q_POS];
    ALL_TAC] THEN
  TRANS_TAC REAL_LE_TRANS
   `(beal_cal_sweep_data_leaf_cost A sd +
     beal_cal_sweep_data_marker_cost q A J sd +
     beal_cal_sweep_data_entropy (k:K ring) q A sd c e +
     beal_cal_sweep_data_padding q A J sd H -
     beal_cal_sweep_data_reward q A J sd H) /
    (&q * beal_angle_omega (beal_packet_angle (beal_cal_sweep_data_p sd)) *
     &(CARD (A:idx->bool)))` THEN
  CONJ_TAC THENL
   [ASM_SIMP_TAC[REAL_LE_DIV2_EQ] THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  ASM_SIMP_TAC[BEAL_CAL_SWEEP_DATA_COST_NORM; BEAL_CAL_SWEEP_DATA_PRED_SPLIT] THEN
  ABBREV_TAC
   `BB = &(extension_degree (subfield_generated (k:K ring) {},k) I) *
         beal_rate_r g (&600000)` THEN
  SUBGOAL_THEN
   `sum A (\a. beal_cal_sweep_data_leaf_term (k:K ring) sd a +
               (beal_cal_sweep_data_depth sd a - beal_cal_sweep_data_base sd) *
               (beal_cal_sweep_data_vol k sd a + c)) / &(CARD A) <=
    sum A (\a. beal_cal_sweep_data_h sd a * beal_cal_sweep_data_vol k sd a) /
    &(CARD A) +
    beal_rate_r g (-- &9000000) * BB +
    (beal_rate_r g (&6000) + beal_rate_r g (-- &9000000)) * c`
  ASSUME_TAC THENL
   [TRANS_TAC REAL_LE_TRANS
     `sum A (\a. (beal_cal_sweep_data_h sd a *
                  beal_cal_sweep_data_vol (k:K ring) sd a +
                  max (beal_cal_sweep_data_base sd -
                       beal_cal_sweep_data_h sd a) (&0) * BB) +
                 (beal_cal_sweep_data_depth sd a -
                  beal_cal_sweep_data_base sd) * c) / &(CARD A)` THEN
    CONJ_TAC THENL
     [ASM_SMT_TAC[REAL_LE_DIV2_EQ; SUM_LE; BEAL_CAL_SWEEP_DATA_LEAF_BOUND];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `sum A (\a. (beal_cal_sweep_data_h sd a *
                  beal_cal_sweep_data_vol (k:K ring) sd a +
                  max (beal_cal_sweep_data_base sd -
                       beal_cal_sweep_data_h sd a) (&0) * BB) +
                 (beal_cal_sweep_data_depth sd a -
                  beal_cal_sweep_data_base sd) * c) / &(CARD A) =
      sum A (\a. beal_cal_sweep_data_h sd a *
                 beal_cal_sweep_data_vol (k:K ring) sd a) / &(CARD A) +
      (sum A (\a. max (beal_cal_sweep_data_base sd -
                       beal_cal_sweep_data_h sd a) (&0)) / &(CARD A)) * BB +
      (sum A (\a. beal_cal_sweep_data_depth sd a -
                  beal_cal_sweep_data_base sd) / &(CARD A)) * c`
    SUBST1_TAC THENL
     [ASM_SIMP_TAC[SUM_ADD; SUM_RMUL; real_div] THEN
      REAL_ARITH_TAC;
      ALL_TAC] THEN
    MATCH_MP_TAC(REAL_ARITH
     `y <= y' /\ z <= z' ==> x + y + z <= x + y' + z'`) THEN
    ASM_SMT_TAC[REAL_LE_RMUL; BEAL_CAL_SWEEP_DATA_VALID_TAIL;
      BEAL_CAL_SWEEP_DATA_DEPTH_MEAN; REAL_LE_MUL; BEAL_RATE_R_POS];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `sum A (\a. beal_cal_sweep_data_marker_term J sd a +
               beal_cal_sweep_data_pad_term J sd H a -
               beal_cal_sweep_data_reward_term J sd H a) / &(CARD A) <=
    sum A (\a. beal_cal_sweep_data_band_term J sd a) / &(CARD A) +
    &(CARD J) *
    (&8 * beal_angle_eta (beal_packet_angle (beal_cal_sweep_data_p
                            (sd:beal_cal_sweep_data))) *
     (beal_cal_sweep_data_top sd - beal_cal_sweep_data_base sd))`
  ASSUME_TAC THENL
   [ABBREV_TAC
     `KK = &(CARD (J:idx->bool)) *
           (&8 * beal_angle_eta (beal_packet_angle (beal_cal_sweep_data_p
                                   (sd:beal_cal_sweep_data))) *
            (beal_cal_sweep_data_top sd - beal_cal_sweep_data_base sd))` THEN
    TRANS_TAC REAL_LE_TRANS
     `sum A (\a. beal_cal_sweep_data_band_term J
                   (sd:beal_cal_sweep_data) a + KK) / &(CARD A)` THEN
    CONJ_TAC THENL
     [ASM_SMT_TAC[REAL_LE_DIV2_EQ; SUM_LE; BEAL_CAL_SWEEP_DATA_BAND_BOUND];
      ASM_SIMP_TAC[SUM_ADD; SUM_CONST] THEN
      MATCH_MP_TAC REAL_EQ_IMP_LE THEN
      UNDISCH_TAC `&0 < &(CARD (A:idx->bool))` THEN CONV_TAC REAL_FIELD];
    ALL_TAC] THEN
  ASM_REAL_ARITH_TAC);;

type_invention_error := false;;
