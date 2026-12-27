(* ========================================================================= *)
(* The ramp of depths along the batch coordinates of a leaf, the depths      *)
(* received in the first and second output jets, the two-leaf charge, the    *)
(* two-jet rebate and the error bound of the taper account; the elementary   *)
(* inequalities of the ramp, and the accounting for one packet index, all    *)
(* slots and all batch coordinates (BEAL_CAL_TAPER_RAMP_ACCOUNT).            *)
(*                                                                           *)
(*   beal_cal_taper_ramp q H i     depth to try to reach for a leaf          *)
(*   beal_cal_taper_top1 q a H i   depth received in the first output jet    *)
(*   beal_cal_taper_top2 q a H i   depth received in the second output jet   *)
(*   beal_cal_taper_charge q a D e H M i                                     *)
(*                                 two-leaf charge at the batch coordinate i *)
(*   beal_cal_taper_rebate q a D e H d i                                     *)
(*                                 two-jet rebate at the batch coordinate i  *)
(*   beal_cal_taper_waste a D e H M q                                        *)
(*                                 error bound of the taper account          *)
(*                                                                           *)
(* Encoding.                                                                 *)
(* - No field: angles (:beal_angle, Beal/beal_angle.ml), bands (:beal_band), *)
(*   reals. a is an angle, D is a band; e, H, M, d and z, u are reals (M is  *)
(*   the marker depth: a real with an index-like name).                      *)
(* - The batch coordinate i is a number i:num with i < q (the convention of  *)
(*   Beal/beal_packet.ml); q is the first argument of beal_cal_taper_ramp,   *)
(*   _top1, _top2, _charge, _rebate and the last argument of                 *)
(*   beal_cal_taper_waste. A sum over the batch coordinates is the sum over  *)
(*   {i | i < q}.                                                            *)
(* - The leaf is beal_angle_leaf a D (Beal/beal_packet.ml).                  *)
(* - i < q is a hypothesis of every statement about a batch coordinate that  *)
(*   is not proved here without it.                                          *)
(* Inputs: Beal/beal_packet_laws.ml (BEAL_ANGLE_LEAF_LEN_LE; with it         *)
(* Beal/beal_packet.ml, Beal/beal_angle.ml, Beal/beal_band.ml).              *)
(* Lemmas of the proofs: BEAL_CAL_TAPER_SUM_DIFFS (a telescoping sum over an *)
(* initial segment), BEAL_CAL_TAPER_SUM_STEP.                                *)
(* Arithmetic priority: real.                                                *)
(* ========================================================================= *)

type_invention_error := false;;
needs "Beal/pbeal_prelude.ml";;
needs "Beal/beal_prelude.ml";;
needs "Beal/beal_packet_laws.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* The definitions.                                                          *)
(* ------------------------------------------------------------------------- *)

(* The ramp: depth to try to reach for a leaf *)
let beal_cal_taper_ramp = new_definition
 `beal_cal_taper_ramp (q:num) (H:real) (i:num) = H - H / &q * &i`;;

(* Depth received in the first output jet *)
let beal_cal_taper_top1 = new_definition
 `beal_cal_taper_top1 (q:num) (a:beal_angle) (H:real) (i:num) =
    (&1 - beal_angle_eta a) / &2 * (H + beal_cal_taper_ramp q H i)`;;

(* Depth received in the second output jet *)
let beal_cal_taper_top2 = new_definition
 `beal_cal_taper_top2 (q:num) (a:beal_angle) (H:real) (i:num) =
    (&1 - beal_angle_eta a) / &2 * beal_cal_taper_ramp q H i`;;

(* The two-leaf charge at the batch coordinate i *)
let beal_cal_taper_charge = new_definition
 `beal_cal_taper_charge (q:num) (a:beal_angle) (D:beal_band) (e:real)
                        (H:real) (M:real) (i:num) =
    e * &2 * beal_band_len (beal_angle_leaf a D) *
    max (beal_cal_taper_ramp q H i - M) (&0)`;;

(* The two-jet rebate at the batch coordinate i (conservatively: subtract    *)
(* both layer capacities through depth d, even if reporting a negative       *)
(* rebate)                                                                   *)
let beal_cal_taper_rebate = new_definition
 `beal_cal_taper_rebate (q:num) (a:beal_angle) (D:beal_band) (e:real)
                        (H:real) (d:real) (i:num) =
    e * beal_band_len D *
    (beal_cal_taper_top1 q a H i + beal_cal_taper_top2 q a H i - &2 * d)`;;

(* The error bound of the taper account *)
let beal_cal_taper_waste = new_definition
 `beal_cal_taper_waste (a:beal_angle) (D:beal_band) (e:real) (H:real)
                       (M:real) (q:num) =
    e * (beal_band_len D *
         (H / &q / &2 + M pow 2 / H + &2 * beal_angle_eta a * H) +
         &6 * beal_angle_eta a * H)`;;

let beal_cal_taper_quad = new_definition
 `beal_cal_taper_quad (H:real) (M:real) (z:real) =
    z * (H - z) / &2 + max (M - z) (&0) pow 2`;;

(* ------------------------------------------------------------------------- *)
(* The inequalities of the ramp.                                             *)
(* ------------------------------------------------------------------------- *)

let BEAL_CAL_TAPER_RAMP_NONNEG = prove
 (`!(q:num) H (i:num).
        &0 < H /\ i < q ==> &0 <= beal_cal_taper_ramp q H i`,
  ASM_SMT_TAC[beal_cal_taper_ramp; REAL_OF_NUM_LE;
    REAL_LE_LMUL; REAL_LE_DIV; REAL_DIV_RMUL]);;

let BEAL_CAL_TAPER_RAMP_LE = prove
 (`!(q:num) H (i:num).
        &0 < H /\ i < q ==> beal_cal_taper_ramp q H i <= H`,
  ASM_SMT_TAC[beal_cal_taper_ramp; REAL_LE_MUL; REAL_LE_DIV]);;

let BEAL_CAL_TAPER_TOPS = prove
 (`!(q:num) a H (i:num).
        &0 < H /\ i < q
        ==> &0 <= beal_cal_taper_top2 q a H i /\
            beal_cal_taper_top2 q a H i <= beal_cal_taper_top1 q a H i /\
            beal_cal_taper_top1 q a H i <= H`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP BEAL_CAL_TAPER_RAMP_NONNEG) THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP BEAL_CAL_TAPER_RAMP_LE) THEN
  REWRITE_TAC[beal_cal_taper_top1; beal_cal_taper_top2] THEN
  SPEC_TAC(`beal_cal_taper_ramp q H i`,`r:real`) THEN GEN_TAC THEN
  REPEAT DISCH_TAC THEN
  MP_TAC(SPEC `a:beal_angle` BEAL_ANGLE_POS) THEN
  MP_TAC(SPEC `a:beal_angle` BEAL_ANGLE_SMALL) THEN
  ABBREV_TAC `c = (&1 - beal_angle_eta a) / &2` THEN
  REPEAT DISCH_TAC THEN
  SUBGOAL_THEN `&0 <= c * r /\ &0 <= c * H /\ c * r <= c * H /\
                c * H <= &1 / &2 * H`
  MP_TAC THENL
   [ASM_SMT_TAC[REAL_LE_MUL; REAL_LE_RMUL];
    REAL_ARITH_TAC]);;

let BEAL_CAL_TAPER_TOPS_FEED = prove
 (`!(q:num) a H (i:num) (j:num) (k:num).
        &0 < H /\ i < q /\ j < q /\ k < q /\ i + j = k
        ==> beal_cal_taper_top1 q a H k <=
            (&1 - beal_angle_eta a) / &2 *
            (beal_cal_taper_ramp q H i + beal_cal_taper_ramp q H j) /\
            beal_cal_taper_top2 q a H k <=
            (&1 - beal_angle_eta a) / &2 *
            min (beal_cal_taper_ramp q H i) (beal_cal_taper_ramp q H j)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `beal_cal_taper_ramp q H i + beal_cal_taper_ramp q H j =
    H + beal_cal_taper_ramp q H k`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[beal_cal_taper_ramp];
    ALL_TAC] THEN
  ASM_SMT_TAC[beal_cal_taper_top1; beal_cal_taper_top2; REAL_LE_LMUL;
    BEAL_ANGLE_SMALL; BEAL_CAL_TAPER_RAMP_LE]);;

let BEAL_CAL_TAPER_TOPS_WRAP = prove
 (`!(q:num) a H (i:num) (j:num) (k:num).
        i < q /\ j < q /\ k < q /\ i + j = k + q
        ==> beal_cal_taper_top2 q a H k <=
            (&1 - beal_angle_eta a) / &2 *
            (beal_cal_taper_ramp q H i + beal_cal_taper_ramp q H j)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `beal_cal_taper_ramp q H i + beal_cal_taper_ramp q H j =
    beal_cal_taper_ramp q H k`
  SUBST1_TAC THENL
   [REWRITE_TAC[beal_cal_taper_ramp] THEN
    SUBGOAL_THEN `&i + &j = &k + &q` MP_TAC THENL
     [ASM_REWRITE_TAC[REAL_OF_NUM_ADD]; ALL_TAC] THEN
    SUBGOAL_THEN `~(&q = &0)` MP_TAC THENL
     [REWRITE_TAC[REAL_OF_NUM_EQ] THEN ASM_ARITH_TAC; ALL_TAC] THEN
    CONV_TAC REAL_FIELD;
    REWRITE_TAC[beal_cal_taper_top2; REAL_LE_REFL]]);;

let BEAL_CAL_TAPER_QUAD_STEP = prove
 (`!H M z u.
        &0 < u
        ==> z - H / &2 + &2 * max (M - z) (&0) <=
            u / &2 +
            (beal_cal_taper_quad H M (z - u) - beal_cal_taper_quad H M z) / u`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[beal_cal_taper_quad] THEN
  SUBGOAL_THEN
   `&2 * max (M - z) (&0) * u <=
    max (M - (z - u)) (&0) pow 2 - max (M - z) (&0) pow 2`
  MP_TAC THENL
   [REWRITE_TAC[real_max; REAL_POW_2] THEN
    ASM_SMT_TAC[REAL_LE_SQUARE];
    ALL_TAC] THEN
  SPEC_TAC(`max (M - (z - u)) (&0) pow 2`,`m1:real`) THEN
  SPEC_TAC(`max (M - z) (&0) pow 2`,`m0:real`) THEN
  SPEC_TAC(`max (M - z) (&0)`,`m:real`) THEN REPEAT GEN_TAC THEN DISCH_TAC THEN
  MATCH_MP_TAC(REAL_ARITH `x - b <= c ==> x <= b + c`) THEN
  ASM_SIMP_TAC[REAL_LE_RDIV_EQ] THEN ASM_REAL_ARITH_TAC);;

(* A telescoping sum over an initial segment *)
let BEAL_CAL_TAPER_SUM_DIFFS = prove
 (`!(f:num->real) (q:num). sum {i | i < q} (\i. f (i + 1) - f i) = f q - f 0`,
  GEN_TAC THEN INDUCT_TAC THEN
  ASM_REWRITE_TAC[SUM_CLAUSES_NUMSEG_LT; ADD1] THEN REAL_ARITH_TAC);;

(* The sum of increments bounded by a telescoping sum *)
let BEAL_CAL_TAPER_SUM_STEP = prove
 (`!(f:num->real) g (q:num) u c.
        (!i. i < q ==> g i <= c + (f (i + 1) - f i) / u)
        ==> sum {i | i < q} g <= &q * c + (f q - f 0) / u`,
  REPEAT STRIP_TAC THEN
  TRANS_TAC REAL_LE_TRANS
   `sum {i:num | i < q} (\i. c + (f (i + 1) - f i) / u)` THEN
  CONJ_TAC THENL
   [ASM_SIMP_TAC[SUM_LE; FINITE_NUMSEG_LT; IN_ELIM_THM];
    SIMP_TAC[SUM_ADD; FINITE_NUMSEG_LT; SUM_CONST; CARD_NUMSEG_LT; real_div;
      SUM_RMUL; BEAL_CAL_TAPER_SUM_DIFFS] THEN
    REAL_ARITH_TAC]);;

let BEAL_CAL_TAPER_RAMP_SUM = prove
 (`!(q:num) H M.
        &0 < H /\ 0 < q /\ &0 <= M
        ==> sum {i:num | i < q}
                (\i. beal_cal_taper_ramp q H i - H / &2 +
                     &2 * max (M - beal_cal_taper_ramp q H i) (&0)) <=
            &q * (H / &q / &2 + M pow 2 / H)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `&0 < &q` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[REAL_OF_NUM_LT]; ALL_TAC] THEN
  ABBREV_TAC `u = H / &q` THEN
  SUBGOAL_THEN `&0 < u /\ u * &q = H` STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "u" THEN
    ASM_SIMP_TAC[REAL_LT_DIV; REAL_DIV_RMUL; REAL_LT_IMP_NZ];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`\n:num. beal_cal_taper_quad H M (H - u * &n)`;
    `\i:num. beal_cal_taper_ramp q H i - H / &2 +
             &2 * max (M - beal_cal_taper_ramp q H i) (&0)`;
    `q:num`; `u:real`; `u / &2`] BEAL_CAL_TAPER_SUM_STEP) THEN
  REWRITE_TAC[] THEN ANTS_TAC THENL
   [X_GEN_TAC `i:num` THEN DISCH_TAC THEN
    MP_TAC(SPECL [`H:real`; `M:real`; `beal_cal_taper_ramp q H i`; `u:real`]
      BEAL_CAL_TAPER_QUAD_STEP) THEN
    ASM_REWRITE_TAC[beal_cal_taper_ramp; GSYM REAL_OF_NUM_ADD;
      REAL_ARITH `H - u * &i - u = H - u * (&i + &1)`];
    ALL_TAC] THEN
  MATCH_MP_TAC(REAL_ARITH `b <= c ==> a <= b ==> a <= c`) THEN
  ASM_REWRITE_TAC[REAL_MUL_RZERO; REAL_SUB_RZERO; REAL_SUB_REFL;
    beal_cal_taper_quad; REAL_MUL_LZERO; real_div; REAL_ADD_LID] THEN
  REWRITE_TAC[GSYM real_div] THEN
  SUBGOAL_THEN `max M (&0) = M` SUBST1_TAC THENL
   [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `&q * (u / &2 + M pow 2 / H) = &q * u / &2 + M pow 2 / u`
  SUBST1_TAC THENL
   [EXPAND_TAC "u" THEN UNDISCH_TAC `&0 < H` THEN UNDISCH_TAC `&0 < &q` THEN
    CONV_TAC REAL_FIELD;
    ALL_TAC] THEN
  MATCH_MP_TAC(REAL_ARITH `x <= y ==> a + x <= a + y`) THEN
  ASM_SMT_TAC[REAL_LE_DIV2_EQ; REAL_LE_POW_2]);;

let BEAL_CAL_TAPER_RAMP_ACCOUNT_LEMMA_1 = prove
 (`!e Lf Ld eta H M d r mx mn.
      &0 <= e /\ &0 < Ld /\ &0 < eta /\ &0 < H /\ &0 <= M /\ r <= H /\
      Lf <= Ld + &3 * eta /\ mx = r - M + mn /\ &0 <= mx /\ mx <= H
      ==> e * &2 * Lf * mx -
          e * Ld * ((&1 - eta) / &2 * (H + r) + (&1 - eta) / &2 * r -
                    &2 * d) <=
          e * Ld * (r - H / &2 + &2 * mn) +
          (e * (Ld * (&2 * eta * H) + &6 * eta * H) -
           &2 * e * Ld * (M - d))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `e * Lf * mx <= e * (Ld + &3 * eta) * mx /\
    e * eta * mx <= e * eta * H /\
    e * Ld * eta * r <= e * Ld * eta * H /\
    &0 <= e * Ld * eta * H`
  MP_TAC THENL
   [ASM_SMT_TAC[REAL_LE_LMUL; REAL_LE_MUL];
    ALL_TAC] THEN
  ASM_SMT_TAC[]);;

(* The accounting for one packet index, all slots and all batch coordinates  *)
let BEAL_CAL_TAPER_RAMP_ACCOUNT = prove
 (`!(q:num) a D H M e d.
        &0 < H /\ 0 < q /\ &0 <= M /\ &0 <= e
        ==> sum {i:num | i < q}
                (\i. beal_cal_taper_charge q a D e H M i -
                     beal_cal_taper_rebate q a D e H d i) <=
            &q * (beal_cal_taper_waste a D e H M q -
                  &2 * e * beal_band_len D * (M - d))`,
  REPEAT STRIP_TAC THEN
  ABBREV_TAC
   `CC = e * (beal_band_len D * (&2 * beal_angle_eta a * H) +
              &6 * beal_angle_eta a * H) -
         &2 * e * beal_band_len D * (M - d)` THEN
  TRANS_TAC REAL_LE_TRANS
   `sum {i:num | i < q}
        (\i. e * beal_band_len D *
             (beal_cal_taper_ramp q H i - H / &2 +
              &2 * max (M - beal_cal_taper_ramp q H i) (&0)) + CC)` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC SUM_LE THEN REWRITE_TAC[FINITE_NUMSEG_LT; IN_ELIM_THM] THEN
    ASM_SMT_TAC[beal_cal_taper_charge; beal_cal_taper_rebate;
      beal_cal_taper_top1; beal_cal_taper_top2;
      BEAL_CAL_TAPER_RAMP_ACCOUNT_LEMMA_1; BEAL_BAND_LEN_POS; BEAL_ANGLE_POS;
      BEAL_ANGLE_LEAF_LEN_LE; BEAL_CAL_TAPER_RAMP_LE];
    ALL_TAC] THEN
  SIMP_TAC[SUM_ADD; FINITE_NUMSEG_LT; SUM_CONST; CARD_NUMSEG_LT] THEN
  REWRITE_TAC[SUM_LMUL] THEN
  SUBGOAL_THEN
   `(e * beal_band_len D) *
    sum {i:num | i < q}
        (\i. beal_cal_taper_ramp q H i - H / &2 +
             &2 * max (M - beal_cal_taper_ramp q H i) (&0)) <=
    (e * beal_band_len D) * (&q * (H / &q / &2 + M pow 2 / H))`
  MP_TAC THENL
   [ASM_SMT_TAC[REAL_LE_LMUL; REAL_LE_MUL; BEAL_BAND_LEN_POS;
     BEAL_CAL_TAPER_RAMP_SUM];
    ALL_TAC] THEN
  ASM_SMT_TAC[beal_cal_taper_waste]);;

type_invention_error := false;;
