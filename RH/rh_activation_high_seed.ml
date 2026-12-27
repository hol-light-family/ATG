(* ========================================================================= *)
(* Seeding the high sensors (RH_ACTIVATION_HIGH_SEED). Prime excess adds     *)
(* the first-stage batches together as a single block, one center for each   *)
(* logarithmic midpoint of an interval of H shifted back by log X; this      *)
(* yields a large pool of centers at a small cost. This is the only stage    *)
(* that needs an explicit bound on the budget of the prior history.          *)
(*                                                                           *)
(* Encoding. As in RH/rh_activation_high_propagate.ml: scales s:rh_scale     *)
(* with rh_primes_scale q P s, which is a hypothesis; the prime excess is    *)
(* rh_primes_band_excess of RH/rh_primes_scale.ml, taken at                  *)
(* rh_primes_scale_b s, rh_primes_scale_m s, rh_primes_scale_h s and         *)
(* rh_primes_scale_core s; the cardinality of H is                           *)
(* rh_primes_band_card (rh_primes_scale_h s); rh_activation_high_step,       *)
(* rh_activation_high_height, rh_activation_high_pool and the radius as in   *)
(* RH/rh_activation_high_schedule.ml and RH/rh_activation_high_repeat.ml;    *)
(* the first stage is rh_activation_high_stage_first; the empty history is   *)
(* [].                                                                       *)
(* The lemmas RH_ACTIVATION_HIGH_SEED_NUM, _SEED_RADIUS, _SEED_INTERVAL,     *)
(* _SEED_COVERED and _SEED_APART are internal.                               *)
(*                                                                           *)
(* Overload priority: prioritize_real (stated in the preamble).              *)
(* ========================================================================= *)

type_invention_error := false;;
needs "RH/rh_activation_high_schedule.ml";;
needs "RH/rh_activation_high_repeat.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* Internal lemmas: the numerical bounds, the radius, the intervals of H,    *)
(* the covered windows and the separation of the logarithmic midpoints.      *)
(* ------------------------------------------------------------------------- *)

let RH_ACTIVATION_HIGH_SEED_NUM = prove
 (`!q P s.
        rh_primes_scale q P s
        ==> &2 <= &(rh_primes_scale_b s) /\ &2 <= &(rh_primes_scale_m s) /\
            &0 < rh_primes_scale_x s /\
            &0 < &(rh_primes_scale_b s) / rh_primes_scale_x s /\
            &0 < (&1 / &(rh_primes_scale_b s)) / rh_primes_scale_x s /\
            (&(rh_primes_scale_b s) / rh_primes_scale_x s) /
            ((&1 / &(rh_primes_scale_b s)) / rh_primes_scale_x s) =
            &(rh_primes_scale_b s) pow 2 /\
            (&(rh_primes_scale_b s) / rh_primes_scale_x s) *
            &(rh_primes_scale_m s) < &1 / &(rh_primes_scale_b s) /\
            (&(rh_primes_scale_b s) / rh_primes_scale_x s) *
            rh_activation_high_budget s <= &1 / &2`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RH_PRIMES_SCALE_M_GE) THEN
  REWRITE_TAC[RH_PRIMES_SCALE_X_EQ; rh_activation_high_budget] THEN
  ABBREV_TAC `B = &(rh_primes_scale_b s)` THEN
  ABBREV_TAC `M = &(rh_primes_scale_m s)` THEN
  SUBGOAL_THEN `&2 <= B /\ &2 <= M` STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[rh_primes_scale];
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 < B /\ &0 < M /\ &1 <= B` STRIP_ASSUME_TAC THENL
   [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `&0 < M pow 2 * B pow 100` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_LT_MUL THEN ASM_SIMP_TAC[REAL_POW_LT]; ALL_TAC] THEN
  SUBGOAL_THEN `B * B * M < M pow 2 * B pow 100` ASSUME_TAC THENL
   [SUBGOAL_THEN `M < M * M /\ B pow 2 <= B pow 100` STRIP_ASSUME_TAC THENL
     [CONJ_TAC THENL
       [SUBGOAL_THEN `&2 * M <= M * M` MP_TAC THENL
         [MATCH_MP_TAC REAL_LE_RMUL THEN ASM_REAL_ARITH_TAC;
          ASM_REAL_ARITH_TAC];
        MATCH_MP_TAC REAL_POW_MONO THEN ASM_REWRITE_TAC[] THEN ARITH_TAC];
      ALL_TAC] THEN
    SUBGOAL_THEN `(B * B) * M < (B * B) * (M * M) /\
                  B pow 2 * (M * M) <= B pow 100 * (M * M)`
    STRIP_ASSUME_TAC THENL
     [ASM_SMT_TAC[REAL_LT_LMUL; REAL_LT_MUL; REAL_LE_RMUL];
      ALL_TAC] THEN
    ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  ABBREV_TAC `X = M pow 2 * B pow 100` THEN
  ASM_REWRITE_TAC[] THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC REAL_LT_DIV THEN ASM_REWRITE_TAC[];
    MATCH_MP_TAC REAL_LT_DIV THEN ASM_SIMP_TAC[REAL_LT_DIV; REAL_LT_01];
    UNDISCH_TAC `&0 < X` THEN UNDISCH_TAC `&0 < B` THEN CONV_TAC REAL_FIELD;
    SUBGOAL_THEN `&1 / B - B / X * M = (X - B * B * M) / (B * X)` MP_TAC THENL
     [UNDISCH_TAC `&0 < X` THEN UNDISCH_TAC `&0 < B` THEN CONV_TAC REAL_FIELD;
      ALL_TAC] THEN
    ASM_SMT_TAC[REAL_LT_DIV; REAL_LT_MUL];
    EXPAND_TAC "X" THEN
    SUBGOAL_THEN `B / (M pow 2 * B pow 100) * (M pow 2 * B pow 60) =
                  inv(B pow 39)` SUBST1_TAC THENL
     [UNDISCH_TAC `&0 < B` THEN UNDISCH_TAC `&0 < M` THEN CONV_TAC REAL_FIELD;
      ALL_TAC] THEN
    SUBGOAL_THEN `&2 <= B pow 39` ASSUME_TAC THENL
     [TRANS_TAC REAL_LE_TRANS `B pow 1` THEN CONJ_TAC THENL
       [ASM_REWRITE_TAC[REAL_POW_1];
        MATCH_MP_TAC REAL_POW_MONO THEN ASM_REWRITE_TAC[] THEN ARITH_TAC];
      ALL_TAC] THEN
    ASM_SMT_TAC[REAL_LE_INV2]]);;

let RH_ACTIVATION_HIGH_SEED_RADIUS = prove
 (`!P. rh_primes_scale_params P
       ==> rh_activation_high_radius (rh_activation_high_scale_radius P) /\
           &0 < rh_activation_high_scale_radius P /\
           rh_activation_high_scale_radius P <=
           rh_primes_scale_params_c P / &4 /\
           &0 < rh_activation_high_radius_inner
                  (rh_activation_high_scale_radius P) /\
           rh_activation_high_radius_inner (rh_activation_high_scale_radius P)
           <= rh_activation_high_scale_radius P`,
  ASM_SMT_TAC[RH_ACTIVATION_HIGH_SCALE_RADIUS; rh_primes_scale_params;
    rh_activation_high_scale_radius; rh_activation_high_radius_inner]);;

let RH_ACTIVATION_HIGH_SEED_INTERVAL = prove
 (`!q P s i.
        rh_primes_scale q P s /\ i IN rh_primes_scale_h s
        ==> &0 < FST i /\ FST i < SND i /\
            &1 / &(rh_primes_scale_b s) <= FST i /\
            SND i <= &(rh_primes_scale_b s) /\
            rh_primes_scale_params_c P <= log(SND i) - log(FST i) /\
            (!y. FST i <= y /\ y <= SND i
                 ==> y IN rh_primes_band_carrier (rh_primes_scale_h s))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`rh_primes_scale_h s`; `i:real#real`]
    RH_PRIMES_BAND_INTERVAL_SUBSET) THEN
  ASM_SIMP_TAC[SUBSET; IN_REAL_INTERVAL] THEN ASM_SMT_TAC[rh_primes_band;
    REAL_LT_IMP_LE; IN_REAL_INTERVAL; rh_primes_scale; rh_primes_regular_h]);;

let RH_ACTIVATION_HIGH_SEED_COVERED = prove
 (`!q P s i x.
        rh_primes_scale q P s /\ i IN rh_primes_scale_h s /\ &0 < x /\
        abs(log x - ((log(FST i) + log(SND i)) / &2 -
                     log(rh_primes_scale_x s))) <=
        rh_activation_high_scale_radius P
        ==> x * rh_primes_scale_x s IN
            rh_primes_band_carrier (rh_primes_scale_h s) /\
            (&1 / &(rh_primes_scale_b s)) / rh_primes_scale_x s <= x /\
            x <= &(rh_primes_scale_b s) / rh_primes_scale_x s`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPEC_ALL RH_ACTIVATION_HIGH_SEED_INTERVAL) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `rh_primes_scale_params P` ASSUME_TAC THENL
   [ASM_MESON_TAC[rh_primes_scale]; ALL_TAC] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP RH_ACTIVATION_HIGH_SEED_RADIUS) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RH_PRIMES_SCALE_X_POS) THEN
  ABBREV_TAC `X = rh_primes_scale_x s` THEN
  SUBGOAL_THEN `FST(i:real#real) <= x * X /\ x * X <= SND i`
  STRIP_ASSUME_TAC THENL
   [SUBGOAL_THEN `&0 < x * X /\ &0 < SND(i:real#real)` STRIP_ASSUME_TAC THENL
     [ASM_SIMP_TAC[REAL_LT_MUL] THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    SUBGOAL_THEN `log(FST(i:real#real)) <= log(x * X) /\
                  log(x * X) <= log(SND i)`
    MP_TAC THENL
     [ASM_SIMP_TAC[LOG_MUL] THEN ASM_REAL_ARITH_TAC;
      ASM_SIMP_TAC[LOG_MONO_LE]];
    ALL_TAC] THEN
  ASM_SMT_TAC[REAL_LE_LDIV_EQ; REAL_LE_RDIV_EQ]);;

let RH_ACTIVATION_HIGH_SEED_APART = prove
 (`!q P s i j.
        rh_primes_scale q P s /\ i IN rh_primes_scale_h s /\
        j IN rh_primes_scale_h s /\ ~(i = j)
        ==> &2 * rh_activation_high_radius_inner
                   (rh_activation_high_scale_radius P) <=
            abs(((log(FST i) + log(SND i)) / &2 - log(rh_primes_scale_x s)) -
                ((log(FST j) + log(SND j)) / &2 - log(rh_primes_scale_x s)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPEC_ALL RH_ACTIVATION_HIGH_SEED_INTERVAL) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(SPECL [`q:num`; `P:num#real`; `s:rh_scale`; `j:real#real`]
    RH_ACTIVATION_HIGH_SEED_INTERVAL) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `rh_primes_scale_params P /\ rh_primes_band (rh_primes_scale_h s)`
  STRIP_ASSUME_TAC THENL [ASM_SMT_TAC[rh_primes_scale]; ALL_TAC] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP RH_ACTIVATION_HIGH_SEED_RADIUS) THEN
  SUBGOAL_THEN `SND(i:real#real) <= FST(j:real#real) \/ SND j <= FST i`
  MP_TAC THENL
   [ASM_SMT_TAC[rh_primes_band];
    ALL_TAC] THEN
  STRIP_TAC THENL
   [MP_TAC(SPECL [`SND(i:real#real)`; `FST(j:real#real)`] LOG_MONO_LE);
    MP_TAC(SPECL [`SND(j:real#real)`; `FST(i:real#real)`] LOG_MONO_LE)] THEN
  (ANTS_TAC THENL [ASM_REAL_ARITH_TAC; ASM_REWRITE_TAC[]]) THEN
  ASM_REAL_ARITH_TAC);;

let RH_ACTIVATION_HIGH_SEED = prove
 (`!q P s wa wb d C gain (cost:(rh_activation_high_batch list)list->real).
        rh_primes_scale q P s /\
        rh_activation_high_step P s wa wb (rh_activation_high_height q s d C)
                                cost /\
        rh_primes_band_excess (rh_primes_scale_b s) (rh_primes_scale_m s) q
          (rh_primes_scale_h s) (rh_primes_scale_core s) d wa /\
        &2 <= gain /\
        C * sqrt(log(&(rh_primes_scale_m s))) + gain <=
        &(rh_primes_scale_b s) /\
        ((&8 * exp(--(gain / &2))) *
         &(rh_primes_band_card (rh_primes_scale_h s))) *
        &(rh_primes_scale_b s) pow 2 <= &1 / &2
        ==> ?cap hist centers.
               exp cap < &1 / &(rh_primes_scale_b s) /\
               rh_activation_high_pool (rh_activation_high_scale_radius P) cap
                 rh_activation_high_stage_first hist centers /\
               rh_primes_scale_params_c P * log(&(rh_primes_scale_m s)) <=
               &(CARD centers) /\
               cost hist <= cost [] + &1`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP RH_ACTIVATION_HIGH_SEED_NUM) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RH_PRIMES_SCALE_M_GE) THEN
  SUBGOAL_THEN
   `rh_primes_scale_params P /\
    rh_primes_band (rh_primes_scale_h s) /\
    rh_primes_band_carrier (rh_primes_scale_core s) SUBSET
    rh_primes_band_carrier (rh_primes_scale_l s) /\
    rh_primes_band_carrier (rh_primes_scale_l s) SUBSET
    real_interval[&1 / &(rh_primes_scale_b s),&(rh_primes_scale_b s)] /\
    rh_primes_scale_params_c P * log(&(rh_primes_scale_m s)) <=
    &(rh_primes_band_card (rh_primes_scale_h s))`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[rh_primes_scale; rh_primes_regular_l; rh_primes_regular_h];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!t. t IN rh_primes_band_carrier (rh_primes_scale_h s)
        ==> log(&q) / &d + &(rh_primes_scale_b s) / &(rh_primes_scale_m s) <=
            rh_primes_band_weight (rh_primes_scale_core s)
              (t / rh_primes_scale_x s) wa`
  ASSUME_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [rh_primes_band_excess]) THEN
    REWRITE_TAC[rh_primes_scale_x];
    ALL_TAC] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP RH_ACTIVATION_HIGH_SEED_RADIUS) THEN
  ABBREV_TAC `r = rh_activation_high_scale_radius P` THEN
  ABBREV_TAC `X = rh_primes_scale_x s` THEN
  ABBREV_TAC `hi = &(rh_primes_scale_b s) / X` THEN
  ABBREV_TAC `lo = (&1 / &(rh_primes_scale_b s)) / X` THEN
  ABBREV_TAC `H = rh_primes_scale_h s` THEN
  SUBGOAL_THEN `FINITE (H:real#real->bool)` ASSUME_TAC THENL
   [UNDISCH_TAC `rh_primes_band H` THEN SIMP_TAC[rh_primes_band]; ALL_TAC] THEN
  ABBREV_TAC
   `centers = IMAGE (\i:real#real. (log(FST i) + log(SND i)) / &2 - log X) H` THEN
  SUBGOAL_THEN `FINITE (centers:real->bool)` ASSUME_TAC THENL
   [EXPAND_TAC "centers" THEN ASM_SIMP_TAC[FINITE_IMAGE]; ALL_TAC] THEN
  SUBGOAL_THEN `CARD(centers:real->bool) = CARD(H:real#real->bool)`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[CARD_IMAGE_INJ; RH_ACTIVATION_HIGH_SEED_APART];
    ALL_TAC] THEN
  ABBREV_TAC
   `blk = MAP (rh_activation_high_batch_mk rh_activation_high_stage_first)
              (list_of_set (centers:real->bool))` THEN
  SUBGOAL_THEN
   `!b. MEM b blk <=>
        ?z. b = rh_activation_high_batch_mk rh_activation_high_stage_first z /\
            z IN centers`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[MEM_MAP; MEM_LIST_OF_SET];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!b x. MEM b blk /\ x IN rh_activation_high_batch_window b r
          ==> &0 < x /\ x * X IN rh_primes_band_carrier H /\
              lo <= x /\ x <= hi`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[IN_IMAGE; RH_ACTIVATION_HIGH_BATCH_MEM_WINDOW;
     rh_activation_high_batch_center; RH_ACTIVATION_HIGH_SEED_COVERED];
    ALL_TAC] THEN
  MAP_EVERY EXISTS_TAC
   [`log hi`; `[blk:rh_activation_high_batch list]`; `centers:real->bool`] THEN
  ASM_SIMP_TAC[EXP_LOG] THEN
  CONJ_TAC THENL
   [SUBGOAL_THEN `hi * &1 <= hi * &(rh_primes_scale_m s)` MP_TAC THENL
     [MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REAL_ARITH_TAC; ASM_REAL_ARITH_TAC];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [ASM_REWRITE_TAC[rh_activation_high_pool] THEN
    REPEAT CONJ_TAC THENL
     [EXPAND_TAC "centers" THEN
      REWRITE_TAC[IMP_CONJ; RIGHT_FORALL_IMP_THM; FORALL_IN_IMAGE] THEN
      ASM_SMT_TAC[RH_ACTIVATION_HIGH_SEED_APART];
      EXPAND_TAC "centers" THEN REWRITE_TAC[FORALL_IN_IMAGE] THEN
      X_GEN_TAC `i:real#real` THEN DISCH_TAC THEN
      MP_TAC(SPEC_ALL RH_ACTIVATION_HIGH_SEED_INTERVAL) THEN
      ASM_REWRITE_TAC[] THEN STRIP_TAC THEN EXPAND_TAC "hi" THEN
      SUBGOAL_THEN `log(&(rh_primes_scale_b s) / X) =
                    log(&(rh_primes_scale_b s)) - log X`
      SUBST1_TAC THENL
       [MATCH_MP_TAC LOG_DIV THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
      SUBGOAL_THEN `log(SND(i:real#real)) <= log(&(rh_primes_scale_b s))`
      MP_TAC THENL
       [ASM_SMT_TAC[LOG_MONO_LE];
        ALL_TAC] THEN
      ASM_REAL_ARITH_TAC;
      X_GEN_TAC `z:real` THEN DISCH_TAC THEN
      EXISTS_TAC `blk:rh_activation_high_batch list` THEN
      ASM_SMT_TAC[MEM]];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [ASM_SMT_TAC[rh_primes_band_card];
    ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [rh_activation_high_step]) THEN
  DISCH_THEN(MP_TAC o SPEC `[]:(rh_activation_high_batch list)list`) THEN
  REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_THEN `U:real` STRIP_ASSUME_TAC) THEN
  FIRST_X_ASSUM(MP_TAC o SPECL
   [`blk:rh_activation_high_batch list`; `{}:real#real->bool`; `gain:real`;
    `lo:real`; `hi:real`]) THEN
  ANTS_TAC THENL
   [REWRITE_TAC[rh_activation_high_surplus] THEN
    SUBGOAL_THEN `rh_primes_band_carrier ({}:real#real->bool) = {}`
    ASSUME_TAC THENL
     [REWRITE_TAC[EXTENSION; RH_PRIMES_BAND_MEM_CARRIER; NOT_IN_EMPTY];
      ALL_TAC] THEN
    SUBGOAL_THEN `!x. rh_primes_band_primes ({}:real#real->bool) x = {}`
    ASSUME_TAC THENL
     [ASM_REWRITE_TAC[EXTENSION; RH_PRIMES_BAND_MEM_PRIMES; NOT_IN_EMPTY];
      ALL_TAC] THEN
    SUBGOAL_THEN `!x. rh_primes_band_weight ({}:real#real->bool) x wb = &0`
    ASSUME_TAC THENL
     [ASM_REWRITE_TAC[rh_primes_band_weight; SUM_CLAUSES]; ALL_TAC] THEN
    ASM_REWRITE_TAC[rh_primes_band; FINITE_EMPTY; NOT_IN_EMPTY;
                    DISJOINT_EMPTY; REAL_ADD_RID] THEN
    REPEAT CONJ_TAC THENL
     [X_GEN_TAC `b:rh_activation_high_batch` THEN DISCH_TAC THEN
      SUBGOAL_THEN `rh_activation_high_batch_scale b IN
                    rh_activation_high_batch_window b r`
      ASSUME_TAC THENL
       [ASM_SIMP_TAC[rh_activation_high_batch_window; IN_REAL_INTERVAL;
          REAL_LT_IMP_LE; RH_ACTIVATION_HIGH_BATCH_LEFT_LT_SCALE;
          RH_ACTIVATION_HIGH_BATCH_SCALE_LT_RIGHT];
        ALL_TAC] THEN
      ASM_SMT_TAC[IN_REAL_INTERVAL];
      REPEAT GEN_TAC THEN STRIP_TAC THEN
      UNDISCH_TAC `p IN rh_primes_band_primes (rh_primes_scale_core s) x` THEN
      REWRITE_TAC[RH_PRIMES_BAND_MEM_PRIMES] THEN STRIP_TAC THEN
      SUBGOAL_THEN `&1 / &(rh_primes_scale_b s) <= x * &p` ASSUME_TAC THENL
       [ASM_SMT_TAC[IN_REAL_INTERVAL];
        ALL_TAC] THEN
      REWRITE_TAC[GSYM NOT_LE] THEN DISCH_TAC THEN
      SUBGOAL_THEN `x * &p <= x * &(rh_primes_scale_m s) /\
                    x * &(rh_primes_scale_m s) <= hi * &(rh_primes_scale_m s)`
      STRIP_ASSUME_TAC THENL
       [ASM_SMT_TAC[REAL_LE_RMUL];
        ALL_TAC] THEN
      ASM_REAL_ARITH_TAC;
      REPEAT GEN_TAC THEN STRIP_TAC THEN
      SUBGOAL_THEN
       `log(&q) / &d + &(rh_primes_scale_b s) / &(rh_primes_scale_m s) <=
        rh_primes_band_weight (rh_primes_scale_core s) ((x * X) / X) wa`
      MP_TAC THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
      SUBGOAL_THEN `(x * X) / X = x` SUBST1_TAC THENL
       [UNDISCH_TAC `&0 < X` THEN CONV_TAC REAL_FIELD; ALL_TAC] THEN
      DISCH_TAC THEN REWRITE_TAC[rh_activation_high_height] THEN
      SUBGOAL_THEN
       `&(rh_primes_scale_m s) *
        (log(&q) / &d + &(rh_primes_scale_b s) / &(rh_primes_scale_m s)) <=
        &(rh_primes_scale_m s) *
        rh_primes_band_weight (rh_primes_scale_core s) x wa`
      MP_TAC THENL
       [MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REWRITE_TAC[REAL_POS]; ALL_TAC] THEN
      ASM_SMT_TAC[REAL_DIV_LMUL]];
    ALL_TAC] THEN
  SUBGOAL_THEN `LENGTH(blk:rh_activation_high_batch list) =
                CARD(H:real#real->bool)`
  SUBST1_TAC THENL
   [EXPAND_TAC "blk" THEN ASM_SIMP_TAC[LENGTH_MAP; LENGTH_LIST_OF_SET];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `hi * U <= hi * rh_activation_high_budget s` MP_TAC THENL
   [MATCH_MP_TAC REAL_LE_LMUL THEN ASM_SIMP_TAC[REAL_LT_IMP_LE]; ALL_TAC] THEN
  ASM_SMT_TAC[rh_primes_band_card]);;
