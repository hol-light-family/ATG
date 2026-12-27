(* ========================================================================= *)
(* Installing a schedule: given output signals and a shape template (a tent  *)
(* for each batch), extend a sensor family by one new sensor per batch per   *)
(* signal for each block of the history; and the cost normalization of one   *)
(* application of the gain theorem.                                          *)
(*                                                                           *)
(* Encoding. Sensors and tents are those of RH/rh_activation_sensor_tent.ml  *)
(* (index sets of idx), batches, blocks (lists of batches), histories        *)
(* (lists of blocks), radii and coverage those of                            *)
(* RH/rh_activation_high_batch.ml, small tents and sensor coverage those     *)
(* of RH/rh_activation_extraction_cover.ml.                                  *)
(*  - The output signals are z:num->L->R with their number n explicit        *)
(*    (z j is relevant for j < n); n is the argument before z:               *)
(*    rh_activation_high_fresh shape n z blk and                             *)
(*    rh_activation_high_install shape n z S hist.                           *)
(*  - The new sensors of a block, rh_activation_high_fresh shape n z blk,    *)
(*    have the index set ixprod (ixnums (LENGTH blk)) (ixnums n), the        *)
(*    sensor at ixpair (Ixn i) (Ixn j) having tent shape (EL i blk) and      *)
(*    signal z j (RH_ACTIVATION_HIGH_FRESH_APPLY). The batch of the index k  *)
(*    is rh_activation_high_fresh_batch blk k.                               *)
(*  - That a batch b belongs to the history hist is: MEM blk hist and        *)
(*    MEM b blk for some blk.                                                *)
(*  - The sum over the fresh sensor indices is sum over                      *)
(*    rh_activation_sensors_i (rh_activation_high_fresh shape n z blk).      *)
(*  - The exponential factor is written exp(--(gain / &2)), the form         *)
(*    exp(--(r / &2)) of RH_ACTIVATION_GAIN_LAW                              *)
(*    (RH/rh_activation_gain_global.ml).                                     *)
(*  - RH_ACTIVATION_HIGH_NORMALIZE_BOUND assumes                             *)
(*    rh_activation_high_radius r.                                           *)
(*  - RH_ACTIVATION_HIGH_FRESH and RH_ACTIVATION_HIGH_INSTALL: validity of   *)
(*    the families when S and all the shapes are valid;                      *)
(*    RH_ACTIVATION_HIGH_FRESH_APPLY and RH_ACTIVATION_HIGH_FRESH_MEM: the   *)
(*    indices of the new sensors. RH_ACTIVATION_HIGH_INSTALL_SUM_INV_LEFT    *)
(*    is internal.                                                           *)
(*                                                                           *)
(* Priority: prioritize_real.                                                *)
(* ========================================================================= *)

type_invention_error := false;;
needs "RH/rh_activation_high_batch.ml";;
needs "RH/rh_activation_extraction_cover.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* The new sensors of a block and the installed family.                      *)
(* ------------------------------------------------------------------------- *)

let rh_activation_high_fresh_batch = new_definition
 `rh_activation_high_fresh_batch (blk:rh_activation_high_batch list) (k:idx) =
        EL (@i. ixfst k = Ixn i) blk`;;

let rh_activation_high_fresh = new_definition
 `rh_activation_high_fresh
      (shape:rh_activation_high_batch->rh_activation_tent) (n:num)
      (z:num->L->R) (blk:rh_activation_high_batch list) =
        rh_activation_sensors_mk (ixprod (ixnums (LENGTH blk)) (ixnums n))
          (\k. shape (rh_activation_high_fresh_batch blk k))
          (\k. z (@j. ixsnd k = Ixn j))`;;

let rh_activation_high_install = define
 `(rh_activation_high_install
      (shape:rh_activation_high_batch->rh_activation_tent) (n:num)
      (z:num->L->R) (S:(L,R)rh_activation_sensors) [] = S) /\
  (rh_activation_high_install shape n z S (CONS blk hist) =
     rh_activation_sensors_append (rh_activation_high_install shape n z S hist)
                                  (rh_activation_high_fresh shape n z blk))`;;

let RH_ACTIVATION_HIGH_INSTALL_SELECT = prove
 (`!x:A. (@y. x = y) = x`,
  GEN_TAC THEN MATCH_MP_TAC SELECT_UNIQUE THEN MESON_TAC[]);;

let RH_ACTIVATION_HIGH_INSTALL_IXN_IN_IXNUMS = prove
 (`!i n. Ixn i IN ixnums n <=> i < n`,
  REWRITE_TAC[TR_BASIC_IN_IXNUMS; TR_BASIC_IDX_INJ] THEN MESON_TAC[]);;

let RH_ACTIVATION_HIGH_FRESH_APPLY = prove
 (`!(shape:rh_activation_high_batch->rh_activation_tent) n (z:num->L->R)
    blk i j.
        rh_activation_sensors_i (rh_activation_high_fresh shape n z blk) =
        ixprod (ixnums (LENGTH blk)) (ixnums n) /\
        rh_activation_high_fresh_batch blk (ixpair (Ixn i) (Ixn j)) =
        EL i blk /\
        rh_activation_sensors_tent (rh_activation_high_fresh shape n z blk)
                                   (ixpair (Ixn i) (Ixn j)) =
        shape (EL i blk) /\
        rh_activation_sensors_z (rh_activation_high_fresh shape n z blk)
                                (ixpair (Ixn i) (Ixn j)) =
        z j`,
  REWRITE_TAC[rh_activation_high_fresh; rh_activation_high_fresh_batch;
              rh_activation_sensors_i; rh_activation_sensors_tent;
              rh_activation_sensors_z; TR_BASIC_IXPAIR; TR_BASIC_IDX_INJ;
              RH_ACTIVATION_HIGH_INSTALL_SELECT]);;

let RH_ACTIVATION_HIGH_FRESH_MEM = prove
 (`!(shape:rh_activation_high_batch->rh_activation_tent) n (z:num->L->R)
    blk k.
        k IN rh_activation_sensors_i (rh_activation_high_fresh shape n z blk)
        ==> MEM (rh_activation_high_fresh_batch blk k) blk /\
            ?i j. i < LENGTH blk /\ j < n /\ k = ixpair (Ixn i) (Ixn j)`,
  ASM_SMT_TAC[RH_ACTIVATION_HIGH_FRESH_APPLY; TR_BASIC_IN_IXPROD;
    TR_BASIC_IN_IXNUMS; MEM_EL]);;

let RH_ACTIVATION_HIGH_FRESH = prove
 (`!(shape:rh_activation_high_batch->rh_activation_tent) n (z:num->L->R)
    blk.
        (!b. rh_activation_tent (shape b))
        ==> rh_activation_sensors (rh_activation_high_fresh shape n z blk)`,
  ASM_SMT_TAC[rh_activation_sensors; RH_ACTIVATION_HIGH_FRESH_APPLY;
    TR_BASIC_FINITE_IXPROD; TR_BASIC_FINITE_IXNUMS; rh_activation_high_fresh;
    rh_activation_sensors_tent]);;

let RH_ACTIVATION_HIGH_INSTALL = prove
 (`!(shape:rh_activation_high_batch->rh_activation_tent) n (z:num->L->R)
    S hist.
        rh_activation_sensors S /\ (!b. rh_activation_tent (shape b))
        ==> rh_activation_sensors
              (rh_activation_high_install shape n z S hist)`,
  GEN_TAC THEN GEN_TAC THEN GEN_TAC THEN GEN_TAC THEN
  LIST_INDUCT_TAC THEN ASM_SMT_TAC[rh_activation_high_install;
    RH_ACTIVATION_SENSORS_APPEND; RH_ACTIVATION_HIGH_FRESH]);;

let RH_ACTIVATION_HIGH_FRESH_HAS = prove
 (`!(shape:rh_activation_high_batch->rh_activation_tent) n (z:num->L->R)
    blk j b.
        j < n /\ MEM b blk
        ==> rh_activation_sensors_has (rh_activation_high_fresh shape n z blk)
                                      (z j) (shape b)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[MEM_EXISTS_EL] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
    (X_CHOOSE_THEN `i:num` STRIP_ASSUME_TAC)) THEN
  REWRITE_TAC[rh_activation_sensors_has] THEN
  EXISTS_TAC `ixpair (Ixn i) (Ixn j)` THEN
  ASM_REWRITE_TAC[RH_ACTIVATION_HIGH_FRESH_APPLY; TR_BASIC_IXPAIR_IN_IXPROD;
                  RH_ACTIVATION_HIGH_INSTALL_IXN_IN_IXNUMS]);;

(* ------------------------------------------------------------------------- *)
(* The installed family has the old sensors and the new ones; coverage.      *)
(* ------------------------------------------------------------------------- *)

let RH_ACTIVATION_HIGH_INSTALL_HAS_OLD = prove
 (`!(shape:rh_activation_high_batch->rh_activation_tent) n (z:num->L->R)
    S hist w t.
        rh_activation_sensors_has S w t
        ==> rh_activation_sensors_has
              (rh_activation_high_install shape n z S hist) w t`,
  GEN_TAC THEN GEN_TAC THEN GEN_TAC THEN GEN_TAC THEN
  LIST_INDUCT_TAC THEN REWRITE_TAC[rh_activation_high_install] THEN
  ASM_MESON_TAC[RH_ACTIVATION_SENSORS_HAS_INL]);;

let RH_ACTIVATION_HIGH_INSTALL_HAS = prove
 (`!(shape:rh_activation_high_batch->rh_activation_tent) n (z:num->L->R)
    S j b blk hist.
        j < n /\ MEM blk hist /\ MEM b blk
        ==> rh_activation_sensors_has
              (rh_activation_high_install shape n z S hist) (z j) (shape b)`,
  GEN_TAC THEN GEN_TAC THEN GEN_TAC THEN GEN_TAC THEN GEN_TAC THEN
  GEN_TAC THEN GEN_TAC THEN
  LIST_INDUCT_TAC THEN ASM_SMT_TAC[rh_activation_high_install; MEM;
    RH_ACTIVATION_SENSORS_HAS_INR; RH_ACTIVATION_HIGH_FRESH_HAS;
    RH_ACTIVATION_SENSORS_HAS_INL]);;

let RH_ACTIVATION_HIGH_COVERS_INSTALL_COVERS = prove
 (`!(shape:rh_activation_high_batch->rh_activation_tent) n (z:num->L->R)
    r hist ell v D S j.
        rh_activation_high_covers r hist (&ell) /\
        (!b. rh_activation_tent_small (shape b) D) /\
        (!b x. x IN rh_activation_high_batch_core b r
               ==> v * x <= rh_activation_tent_w (shape b) x) /\
        j < n
        ==> rh_activation_sensors_covers_small
              (rh_activation_high_install shape n z S hist) (z j) ell v D`,
  ASM_SMT_TAC[rh_activation_high_covers; rh_activation_sensors_covers_small;
    RH_ACTIVATION_HIGH_INSTALL_HAS]);;

(* ------------------------------------------------------------------------- *)
(* The cost normalization, with RH_ACTIVATION_HIGH_INSTALL_SUM_INV_LEFT.     *)
(* ------------------------------------------------------------------------- *)

let RH_ACTIVATION_HIGH_INSTALL_SUM_INV_LEFT = prove
 (`!(shape:rh_activation_high_batch->rh_activation_tent) n (z:num->L->R)
    blk r lo.
        rh_activation_high_radius r /\ &0 < lo /\
        (!b. MEM b blk ==> lo <= rh_activation_high_batch_scale b)
        ==> sum (rh_activation_sensors_i
                   (rh_activation_high_fresh shape n z blk))
                (\k. &1 / rh_activation_high_batch_left
                            (rh_activation_high_fresh_batch blk k) r)
            <= &n * (&(LENGTH blk) * (&2 / lo))`,
  REPEAT STRIP_TAC THEN TRANS_TAC REAL_LE_TRANS `&(CARD (rh_activation_sensors_i
    (rh_activation_high_fresh shape n (z:num->L->R) blk))) * (&2 / lo)` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC SUM_BOUND THEN CONJ_TAC THENL
     [SIMP_TAC[RH_ACTIVATION_HIGH_FRESH_APPLY; TR_BASIC_FINITE_IXPROD;
        TR_BASIC_FINITE_IXNUMS];
      ALL_TAC] THEN
    X_GEN_TAC `k:idx` THEN DISCH_TAC THEN BETA_TAC THEN
    FIRST_ASSUM(MP_TAC o CONJUNCT1 o MATCH_MP RH_ACTIVATION_HIGH_FRESH_MEM) THEN
    DISCH_THEN(fun th -> FIRST_X_ASSUM(MP_TAC o C MATCH_MP th)) THEN
    MP_TAC(SPECL [`rh_activation_high_fresh_batch blk k`; `r:real`]
      RH_ACTIVATION_HIGH_BATCH_HALF_SCALE_LE_LEFT) THEN
    ASM_REWRITE_TAC[] THEN
    MP_TAC(SPECL [`rh_activation_high_fresh_batch blk k`; `r:real`]
      RH_ACTIVATION_HIGH_BATCH_LEFT_POS) THEN
    SPEC_TAC(`rh_activation_high_batch_left
                (rh_activation_high_fresh_batch blk k) r`,`l:real`) THEN
    SPEC_TAC(`rh_activation_high_batch_scale
                (rh_activation_high_fresh_batch blk k)`,`sc:real`) THEN
    REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `&2 / lo = &1 / (lo / &2)` SUBST1_TAC THENL
     [UNDISCH_TAC `&0 < lo` THEN CONV_TAC REAL_FIELD; ALL_TAC] THEN
    ASM_SMT_TAC[real_div; REAL_MUL_LID; REAL_LE_INV2];
    SIMP_TAC[RH_ACTIVATION_HIGH_FRESH_APPLY; TR_BASIC_CARD_IXPROD;
      TR_BASIC_FINITE_IXNUMS; TR_BASIC_CARD_IXNUMS; GSYM REAL_OF_NUM_MUL] THEN
    REAL_ARITH_TAC]);;

let RH_ACTIVATION_HIGH_NORMALIZE_BOUND = prove
 (`!(shape:rh_activation_high_batch->rh_activation_tent) n (z:num->L->R)
    blk r before after U gain lo hi.
        rh_activation_high_radius r /\
        &0 <= U /\ &2 <= gain /\ 0 < n /\ &0 < lo /\ &0 < hi /\
        (!b. MEM b blk ==> lo <= rh_activation_high_batch_scale b) /\
        gain / &2 * (after - before) <=
        hi * (U + &4 * exp(--(gain / &2)) *
              sum (rh_activation_sensors_i
                     (rh_activation_high_fresh shape n z blk))
                  (\k. &1 / rh_activation_high_batch_left
                              (rh_activation_high_fresh_batch blk k) r))
        ==> after / &n <=
            before / &n + hi * (U / &n) +
            &8 * exp(--(gain / &2)) * &(LENGTH blk) * (hi / lo)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPEC_ALL RH_ACTIVATION_HIGH_INSTALL_SUM_INV_LEFT) THEN
  ASM_REWRITE_TAC[] THEN
  FIRST_X_ASSUM(MP_TAC o check (free_in `after:real` o concl)) THEN
  SPEC_TAC(`sum (rh_activation_sensors_i
                   (rh_activation_high_fresh shape n (z:num->L->R) blk))
                (\k. &1 / rh_activation_high_batch_left
                            (rh_activation_high_fresh_batch blk k) r)`,
           `sg:real`) THEN
  SUBGOAL_THEN `&0 < &n` MP_TAC THENL
   [ASM_SIMP_TAC[REAL_OF_NUM_LT]; ALL_TAC] THEN
  MP_TAC(SPEC `--(gain / &2)` REAL_EXP_POS_LT) THEN
  MP_TAC(SPEC `LENGTH(blk:rh_activation_high_batch list)` REAL_POS) THEN
  SPEC_TAC(`exp(--(gain / &2))`,`e:real`) THEN
  SPEC_TAC(`&(LENGTH(blk:rh_activation_high_batch list))`,`len:real`) THEN
  SPEC_TAC(`&n:real`,`m:real`) THEN
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `&0 <= (&8 * e * len * hi / lo) * m` ASSUME_TAC THENL
   [REPEAT(MATCH_MP_TAC REAL_LE_MUL THEN CONJ_TAC) THEN
    ASM_SIMP_TAC[REAL_LE_DIV; REAL_LT_IMP_LE; REAL_POS];
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 <= hi * U` ASSUME_TAC THENL
   [ASM_SIMP_TAC[REAL_LE_MUL; REAL_LT_IMP_LE]; ALL_TAC] THEN
  SUBGOAL_THEN `after - before - hi * U <= (&8 * e * len * hi / lo) * m`
  ASSUME_TAC THENL
   [ASM_CASES_TAC `after <= before` THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    SUBGOAL_THEN `after - before <= gain / &2 * (after - before)` ASSUME_TAC
    THENL
     [GEN_REWRITE_TAC LAND_CONV [GSYM REAL_MUL_LID] THEN
      MATCH_MP_TAC REAL_LE_RMUL THEN ASM_REAL_ARITH_TAC;
      ALL_TAC] THEN
    SUBGOAL_THEN `hi * (U + &4 * e * sg) <=
                  hi * (U + &4 * e * (m * len * &2 / lo))` ASSUME_TAC THENL
     [MATCH_MP_TAC REAL_LE_LMUL THEN CONJ_TAC THENL
       [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
      MATCH_MP_TAC(REAL_ARITH `x <= y ==> U + x <= U + y`) THEN
      ASM_SMT_TAC[REAL_LE_LMUL];
      ALL_TAC] THEN
    ASM_SMT_TAC[];
    ALL_TAC] THEN
  ASM_SMT_TAC[REAL_LE_LDIV_EQ]);;
