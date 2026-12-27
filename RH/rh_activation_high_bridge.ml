(* ========================================================================= *)
(* High sensor theorem (K = Q): given low-sensor eligibility and an          *)
(* archimedean budget, the scheduling theorem                                *)
(* (RH_ACTIVATION_HIGH_EVENTUALLY_SCHEDULES of                               *)
(* RH/rh_activation_high_schedule_proof.ml) yields coverage for output       *)
(* extraction at bounded cost per lane: the step hypothesis translates a     *)
(* numerical surplus into tag gains (eligibility certificates at tag m and   *)
(* Frobenius certificates at tag one from earlier batches), and the cost     *)
(* follows from the activation inequality.                                   *)
(*                                                                           *)
(*   RH_ACTIVATION_HIGH_LAW      (the high sensor theorem; no constant       *)
(*                               names its statement. It has no Chebotarev   *)
(*                               hypothesis: for K = Q that is the theorem   *)
(*                               RH_PRIMES_CHEBOTAREV of                     *)
(*                               RH/rh_primes_chebotarev_proof.ml, which     *)
(*                               the proof cites)                            *)
(*                                                                           *)
(* Encoding (K = Q; RH/rh_activation_high_statement.ml and                   *)
(* RH/rh_activation_gain_statement.ml). The gain law and the sensor laws     *)
(* are not hypotheses. For the first the lemma                               *)
(* RH_ACTIVATION_HIGH_BRIDGE_STEP cites the theorem RH_ACTIVATION_GAIN_LAW   *)
(* (RH/rh_activation_gain_global.ml, which this file also needs), the        *)
(* activation law at (:A) (:K). For the second it cites the fourth conjunct  *)
(* (the existence of a charge) of the theorem RH_ACTIVATION_SENSORS_LAW      *)
(* (RH/rh_activation_sensor_product_formula.ml, which this file also         *)
(* needs). The lemmas are RH_ACTIVATION_HIGH_BRIDGE_GAINS and                *)
(* RH_ACTIVATION_HIGH_BRIDGE_STEP, with the helpers                          *)
(* RH_ACTIVATION_HIGH_BRIDGE_BOSE (validity of the sensor Bose system) and   *)
(* RH_ACTIVATION_HIGH_BRIDGE_WINDOW.                                         *)
(*                                                                           *)
(* Overload priority: prioritize_real (stated in the preamble).              *)
(* ========================================================================= *)

type_invention_error := false;;
needs "RH/rh_activation_high_statement.ml";;
needs "RH/rh_activation_gain_statement.ml";;
needs "RH/rh_activation_high_install.ml";;
needs "RH/rh_activation_high_places.ml";;
needs "RH/rh_activation_high_schedule_proof.ml";;
needs "RH/rh_activation_high_tents.ml";;
needs "RH/rh_activation_low_frob.ml";;
needs "RH/rh_activation_gain_v_tag_lift.ml";;
needs "RH/rh_activation_sensor_product_formula.ml";;
needs "RH/rh_activation_gain_global.ml";;
needs "RH/rh_primes_chebotarev_proof.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

let RH_ACTIVATION_HIGH_BRIDGE_BOSE = prove
 (`!(S:rh_int_sensors) (V:(real^2)view).
        rh_activation_sensors S
        ==> rh_bose integer_ring (rh_activation_sensors_bose integer_ring S V) /\
            rh_bose_l (rh_activation_sensors_bose integer_ring S V) =
            rh_view_carrier V`,
  SIMP_TAC[RH_ACTIVATION_LOW_FINAL_BOSE; RH_ACTIVATION_LOW_EXPENSE_SENSORS_FACTS]);;

let RH_ACTIVATION_HIGH_BRIDGE_WINDOW = prove
 (`!b r x. rh_activation_high_batch_left b r <= x /\
           x <= rh_activation_high_batch_right b r
           ==> x IN rh_activation_high_batch_window b r`,
  ASM_SMT_TAC[rh_activation_high_batch_left; rh_activation_high_batch_right;
    RH_ACTIVATION_HIGH_BATCH_MEM_WINDOW; REAL_EXP_POS_LT; LOG_MONO_LE_IMP; LOG_EXP]);;

let RH_ACTIVATION_HIGH_BRIDGE_GAINS = prove
 (`!(q:num) (P:num#real) (s:rh_scale) (h:real)
    (hist:(rh_activation_high_batch list)list)
    (blk:rh_activation_high_batch list) (boost:real#real->bool)
    (gain:real) (lo:real) (hi:real) (n:num) (z:num->idx->int)
    (S:rh_int_sensors) (V:(real^2)view) (j:num)
    (b:rh_activation_high_batch).
     rh_primes_scale q P s /\ rh_activation_sensors S /\
     rh_activation_high_surplus P s rh_primes_prime_weight
       rh_primes_prime_weight h hist blk boost gain lo hi /\
     j < n /\ rh_activation_high_eligible s V S (z j) /\ MEM b blk
     ==> rh_activation_gain_gains
           (rh_activation_high_install
              (rh_activation_high_shape (rh_activation_high_scale_radius P))
              n z S hist)
           V (z j)
           (rh_activation_high_shape (rh_activation_high_scale_radius P) b)
           (rh_activation_high_batch_left b (rh_activation_high_scale_radius P))
           (rh_activation_high_batch_right b (rh_activation_high_scale_radius P))
           (h + gain)`,
  (REPEAT GEN_TAC THEN STRIP_TAC THEN
  ABBREV_TAC `r = rh_activation_high_scale_radius P` THEN
  SUBGOAL_THEN `rh_activation_high_radius r` ASSUME_TAC THENL
   [ASM_SMT_TAC[RH_ACTIVATION_HIGH_SCALE_RADIUS; rh_primes_scale];
    ALL_TAC] THEN
  ABBREV_TAC `T' = rh_activation_high_install (rh_activation_high_shape r) n z
                     (S:rh_int_sensors) hist` THEN
  SUBGOAL_THEN `rh_activation_sensors (T':rh_int_sensors)` ASSUME_TAC THENL
   [ASM_SMT_TAC[RH_ACTIVATION_HIGH_INSTALL; RH_ACTIVATION_HIGH_SHAPE];
    ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `T':rh_int_sensors` o
    GEN_REWRITE_RULE I [rh_activation_high_eligible]) THEN
  ANTS_TAC THENL
   [ASM_SMT_TAC[RH_ACTIVATION_HIGH_INSTALL_HAS_OLD];
    DISCH_THEN(X_CHOOSE_THEN `rho:real` STRIP_ASSUME_TAC)] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[rh_activation_high_surplus]) THEN
  FIRST_X_ASSUM(STRIP_ASSUME_TAC o check (is_conj o concl))) THEN
  (RULE_ASSUM_TAC(REWRITE_RULE[ASSUME `rh_activation_high_scale_radius P = r`]) THEN
  REWRITE_TAC[rh_activation_gain_gains] THEN
  EXISTS_TAC `min rho (rh_activation_high_radius_inner r / &2)` THEN
  CONJ_TAC THENL
   [ASM_SMT_TAC[RH_ACTIVATION_HIGH_RADIUS_INNER_POS];
    ALL_TAC] THEN
  EXISTS_TAC `rh_activation_high_batch_left b r / &100` THEN CONJ_TAC THENL
   [ASM_SMT_TAC[RH_ACTIVATION_HIGH_BATCH_LEFT_POS];
    ALL_TAC] THEN
  X_GEN_TAC `x:real` THEN STRIP_TAC THEN
  SUBGOAL_THEN `x IN rh_activation_high_batch_window b r` ASSUME_TAC THENL
   [MATCH_MP_TAC RH_ACTIVATION_HIGH_BRIDGE_WINDOW THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 < x` ASSUME_TAC THENL
   [ASM_SMT_TAC[RH_ACTIVATION_HIGH_BATCH_MEM_WINDOW]; ALL_TAC] THEN
  MP_TAC(SPECL [`rh_primes_scale_core s`; `boost:real#real->bool`;
                `rh_primes_scale_m s`; `x:real`]
    RH_ACTIVATION_HIGH_SELECT_PLACES) THEN
  ANTS_TAC THENL
   [ASM_SMT_TAC[rh_primes_scale]; ALL_TAC] THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `D:num->bool` THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `tag:num->num` THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  CONJ_TAC THENL [ASM_SMT_TAC[rh_primes_is_frob]; ALL_TAC] THEN
  CONJ_TAC THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
  X_GEN_TAC `v:num` THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `v:num`) THEN ASM_REWRITE_TAC[] THEN STRIP_TAC) THENL
  [(SUBGOAL_THEN `rh_primes_scale_m s < v` ASSUME_TAC THENL
   [ASM_SMT_TAC[];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  MATCH_MP_TAC RH_BOSE_VTAG_MONO THEN
  EXISTS_TAC `\f. !y:real^2. &0 < y$1 /\ abs(log(y$1) - log x) <= rho
                             ==> &3 / &4 * y$1 <= rh_pl_fun f y` THEN
  CONJ_TAC THENL
   [ASM_SMT_TAC[RH_PRIMES_BAND_MEM_PRIMES];
    ALL_TAC] THEN
  X_GEN_TAC `g:pl` THEN REWRITE_TAC[] THEN DISCH_TAC THEN
  X_GEN_TAC `Y:real^2` THEN STRIP_TAC THEN
  TRANS_TAC REAL_LE_TRANS `&3 / &4 * (Y:real^2)$1` THEN
  CONJ_TAC THENL
   [ASM_SMT_TAC[RH_ACTIVATION_HIGH_SHAPE_LOW_CORE; RH_ACTIVATION_HIGH_BRIDGE_WINDOW];
    ASM_SMT_TAC[LIB_RLOG_POS; RH_ACTIVATION_HIGH_BATCH_LEFT_POS]]);
   (ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `prime v` ASSUME_TAC THENL
   [ASM_SMT_TAC[rh_primes_is_frob]; ALL_TAC] THEN
  CONJ_TAC THENL
   [FIRST_ASSUM(MP_TAC o MATCH_MP PRIME_GE_2) THEN ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `x * &v IN rh_primes_band_carrier boost` ASSUME_TAC THENL
   [ASM_SMT_TAC[RH_PRIMES_BAND_MEM_PRIMES]; ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`b:rh_activation_high_batch`; `x * &v`] o
    check (can (find_term ((=) `rh_activation_high_backed`)) o concl)) THEN
  ASM_REWRITE_TAC[rh_activation_high_backed] THEN
  DISCH_THEN(X_CHOOSE_THEN `blk0:rh_activation_high_batch list`
    (X_CHOOSE_THEN `b0:rh_activation_high_batch` STRIP_ASSUME_TAC)) THEN
  SUBGOAL_THEN `rh_activation_sensors_has (T':rh_int_sensors)
                  ((z:num->idx->int) j) (rh_activation_high_shape r b0)`
  ASSUME_TAC THENL
   [EXPAND_TAC "T'" THEN ASM_SIMP_TAC[RH_ACTIVATION_HIGH_INSTALL_HAS];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`T':rh_int_sensors`; `V:(real^2)view`]
    RH_ACTIVATION_HIGH_BRIDGE_BOSE) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MATCH_MP_TAC RH_BOSE_VTAG_OF_TAG THEN
  EXISTS_TAC `rh_pl_rescale (rh_mask_profile (rh_activation_tent_mask
                (rh_activation_high_shape r b0))) (&v)` THEN
  ASM_REWRITE_TAC[INTEGER_RING; IN_UNIV] THEN CONJ_TAC THENL
   [MATCH_MP_TAC RH_ACTIVATION_SENSORS_HAS_FROB_TAG THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  X_GEN_TAC `Y:real^2` THEN STRIP_TAC THEN
  ASM_SIMP_TAC[RH_PL_RESCALE_APPLY; RH_ACTIVATION_TENT_MASK_PROFILE;
               RH_ACTIVATION_HIGH_SHAPE; VECTOR_MUL_COMPONENT] THEN
  MATCH_MP_TAC RH_ACTIVATION_HIGH_SHAPE_LOW_BOOST THEN
  EXISTS_TAC `x:real` THEN ASM_SIMP_TAC[REAL_OF_NUM_LT; PRIME_IMP_NZ; LE_1] THEN CONJ_TAC THENL
   [MATCH_MP_TAC RH_ACTIVATION_HIGH_BRIDGE_WINDOW THEN ASM_REWRITE_TAC[];
    ASM_SMT_TAC[LIB_RLOG_POS; RH_ACTIVATION_HIGH_BATCH_LEFT_POS]])]);;


let RH_ACTIVATION_HIGH_BRIDGE_STEP = prove
 (`!(q:num) (P:num#real) (s:rh_scale) (a:A ring)
    (H:plane_price) (k:K ring) (i:K->A)
    (V:(real^2)view) (n:num) (z:num->idx->int)
    (S:rh_int_sensors) (h:real).
     rh_primes_scale q P s /\
     FINITE (rh_view_carrier V) /\ ~(rh_view_carrier V = {}) /\ ~(n = 0) /\
     algebraically_closed_field a /\ rh_cold_price a H /\ number_field k /\
     extension_degree (subfield_generated k {},k) I = 1 /\
     ring_homomorphism (k,a) i /\ rh_cold_price_product_formula_at a H k i /\
     rh_activation_sensors S /\ &0 <= h /\
     (!j l. j < n /\ l IN rh_view_carrier V ==> rh_width_le (z j l) h) /\
     rh_activation_sensors_charged a S V (rh_cold_price_global a H k i)
       (&n * rh_activation_high_budget s) /\
     (!j. j < n ==> rh_activation_high_eligible s V S (z j))
     ==> rh_activation_high_step P s rh_primes_prime_weight
           rh_primes_prime_weight h
           (\hist. rh_activation_sensors_bar integer_ring a
                     (rh_activation_high_install
                        (rh_activation_high_shape
                           (rh_activation_high_scale_radius P)) n z S hist)
                     V (rh_cold_price_global a H k i) / &n)`,
  (REPEAT GEN_TAC THEN STRIP_TAC THEN
  ABBREV_TAC `r = rh_activation_high_scale_radius P` THEN
  SUBGOAL_THEN `rh_activation_high_radius r` ASSUME_TAC THENL
   [ASM_SMT_TAC[RH_ACTIVATION_HIGH_SCALE_RADIUS; rh_primes_scale];
    ALL_TAC] THEN
  SUBGOAL_THEN `!hist. rh_activation_sensors
                  (rh_activation_high_install (rh_activation_high_shape r) n z
                     (S:rh_int_sensors) hist)` ASSUME_TAC THENL
   [ASM_SMT_TAC[RH_ACTIVATION_HIGH_INSTALL; RH_ACTIVATION_HIGH_SHAPE];
    ALL_TAC] THEN
  SUBGOAL_THEN `rh_pricing integer_ring (a:A ring)
                  (rh_cold_price_global a
                     (H:plane_price) (k:K ring)
                     (i:K->A))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC RH_COLD_PRICE_GLOBAL THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  REWRITE_TAC[rh_activation_high_step] THEN
  X_GEN_TAC `hist:(rh_activation_high_batch list)list` THEN
  SUBGOAL_THEN
   `?U. &0 <= U /\
        rh_activation_sensors_charged (a:A ring)
          (rh_activation_high_install (rh_activation_high_shape r) n z
             (S:rh_int_sensors) hist)
          V (rh_cold_price_global a
               (H:plane_price) (k:K ring)
               (i:K->A)) U /\
        (hist = [] ==> U / &n <= rh_activation_high_budget s)`
  STRIP_ASSUME_TAC THENL
   [ASM_CASES_TAC `hist:(rh_activation_high_batch list)list = []` THENL
     [EXISTS_TAC `&n * rh_activation_high_budget s` THEN
      ASM_REWRITE_TAC[rh_activation_high_install] THEN
      SUBGOAL_THEN `&0 < &n` ASSUME_TAC THENL
       [REWRITE_TAC[REAL_OF_NUM_LT] THEN ASM_ARITH_TAC; ALL_TAC] THEN
      ASM_SIMP_TAC[REAL_FIELD `&0 < y ==> (y * x) / y = x`; REAL_LE_REFL] THEN
      ASM_SMT_TAC[REAL_LE_MUL; rh_activation_high_budget; REAL_POW_LE];
      ASM_SMT_TAC[RH_ACTIVATION_SENSORS_LAW]];
    ALL_TAC] THEN
  EXISTS_TAC `U / &n` THEN ASM_REWRITE_TAC[] THEN
  REPEAT GEN_TAC THEN DISCH_TAC THEN REWRITE_TAC[rh_activation_high_install]) THEN
  (FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [rh_activation_high_surplus]) THEN
  MATCH_MP_TAC(ISPECL [`rh_activation_high_shape r`; `n:num`;
                       `z:num->idx->int`; `blk:rh_activation_high_batch list`;
                       `r:real`] RH_ACTIVATION_HIGH_NORMALIZE_BOUND) THEN
  ASM_REWRITE_TAC[] THEN
  CONJ_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  CONJ_TAC THENL
   [ASM_SMT_TAC[IN_REAL_INTERVAL];
    ALL_TAC]) THEN
  (MATCH_MP_TAC RH_ACTIVATION_GAIN_LAW THEN
  MAP_EVERY EXISTS_TAC
   [`h:real`;
    `\k. rh_activation_high_batch_right (rh_activation_high_fresh_batch blk k) r`] THEN
  ASM_SIMP_TAC[RH_ACTIVATION_HIGH_FRESH; RH_ACTIVATION_HIGH_SHAPE] THEN
  CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  REWRITE_TAC[IMP_CONJ; RIGHT_FORALL_IMP_THM] THEN
  REPEAT CONJ_TAC THEN X_GEN_TAC `kk:idx` THEN DISCH_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP RH_ACTIVATION_HIGH_FRESH_MEM) THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
    (X_CHOOSE_THEN `i0:num` (X_CHOOSE_THEN `j0:num` STRIP_ASSUME_TAC))) THEN
  ASM_REWRITE_TAC[RH_ACTIVATION_HIGH_FRESH_APPLY]) THENL
  [(ASM_SMT_TAC[]);
   (SUBGOAL_THEN `MEM (EL i0 blk) (blk:rh_activation_high_batch list)` ASSUME_TAC THENL
   [ASM_SMT_TAC[RH_ACTIVATION_HIGH_FRESH_APPLY]; ALL_TAC] THEN
  MATCH_MP_TAC RH_ACTIVATION_HIGH_SHAPE_WINDOW THEN ASM_REWRITE_TAC[] THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `EL i0 (blk:rh_activation_high_batch list)` o
    check (can (find_term ((=) `real_interval`)) o concl)) THEN
  ASM_REWRITE_TAC[IN_REAL_INTERVAL] THEN REAL_ARITH_TAC);
   (SUBGOAL_THEN `MEM (EL i0 blk) (blk:rh_activation_high_batch list)` ASSUME_TAC THENL
   [ASM_SMT_TAC[RH_ACTIVATION_HIGH_FRESH_APPLY]; ALL_TAC] THEN
  EXPAND_TAC "r" THEN MATCH_MP_TAC RH_ACTIVATION_HIGH_BRIDGE_GAINS THEN
  MAP_EVERY EXISTS_TAC [`q:num`; `s:rh_scale`; `blk:rh_activation_high_batch list`;
                        `boost:real#real->bool`; `lo:real`; `hi:real`] THEN
  ASM_SIMP_TAC[])]);;


let RH_ACTIVATION_HIGH_LAW = prove
 (`!(q:num) (P:num#real) (C:real).
          ?D. &0 < D /\
              rh_primes_scale_large q P
                (\s. rh_primes_scale_excess q s
                     ==> !ell. 1 < ell /\
                               log(&ell) <= &2 * &(rh_primes_scale_m s) pow 2
                         ==> !(a:A ring)
                              (H:plane_price)
                              (k:K ring) (i:K->A).
                               algebraically_closed_field a /\
                               rh_cold_price a H /\ number_field k /\
                               extension_degree (subfield_generated k {},k) I =
                               1 /\
                               ring_homomorphism (k,a) i /\
                               rh_cold_price_product_formula_at a H k i
                               ==> !(V:(real^2)view) (n:num)
                                    (z:num->idx->int)
                                    (S:rh_int_sensors).
                                     FINITE (rh_view_carrier V) /\
                                     ~(rh_view_carrier V = {}) /\
                                     ~(n = 0) /\ rh_activation_sensors S /\
                                     &0 <= rh_activation_high_height q s 1 C /\
                                     (!j l. j < n /\ l IN rh_view_carrier V
                                            ==> rh_width_le (z j l)
                                                  (rh_activation_high_height
                                                     q s 1 C)) /\
                                     rh_activation_sensors_charged a S V
                                       (rh_cold_price_global a H k i)
                                       (&n * rh_activation_high_budget s) /\
                                     (!j. j < n
                                          ==> rh_activation_high_eligible s V S
                                                (z j))
                                     ==> ?T':rh_int_sensors.
                                    rh_activation_sensors T' /\
                                    (!w t. rh_activation_sensors_has S w t
                                           ==> rh_activation_sensors_has
                                                 T' w t) /\
                                    (!j. j < n
                                         ==> rh_activation_sensors_covers_small
                                               T' (z j) ell (&1 / &100) D) /\
                                    rh_activation_sensors_bar integer_ring a
                                      T' V (rh_cold_price_global a H k i) <=
                                    rh_activation_sensors_bar integer_ring a
                                      S V (rh_cold_price_global a H k i) +
                                    &3 * &n)`,
  (ASSUME_TAC RH_PRIMES_CHEBOTAREV THEN
  REPEAT GEN_TAC THEN
  ASM_CASES_TAC `rh_primes_scale_params P` THENL
   [ALL_TAC;
    EXISTS_TAC `&1` THEN ASM_SIMP_TAC[REAL_LT_01; rh_primes_scale_large; rh_primes_scale]] THEN
  ABBREV_TAC `r = rh_activation_high_scale_radius P` THEN
  SUBGOAL_THEN `rh_activation_high_radius r` ASSUME_TAC THENL
   [ASM_SMT_TAC[RH_ACTIVATION_HIGH_SCALE_RADIUS];
    ALL_TAC] THEN
  EXISTS_TAC `rh_activation_high_bound r` THEN
  ASM_SIMP_TAC[RH_ACTIVATION_HIGH_BOUND_POS] THEN
  MATCH_MP_TAC RH_PRIMES_SCALE_LARGE_MONO THEN
  EXISTS_TAC `\s. rh_activation_high_schedules q P s 1 C` THEN
  SIMP_TAC[RH_ACTIVATION_HIGH_EVENTUALLY_SCHEDULES; ARITH] THEN
  REPEAT STRIP_TAC) THEN
  (FIRST_X_ASSUM(MP_TAC o SPECL [`rh_primes_prime_weight`; `rh_primes_prime_weight`] o
    GEN_REWRITE_RULE I [rh_activation_high_schedules]) THEN
  SUBGOAL_THEN `rh_activation_high_density 1 rh_primes_prime_weight`
  (fun th -> REWRITE_TAC[th]) THENL
   [REWRITE_TAC[rh_activation_high_density] THEN
    FIRST_ASSUM(ACCEPT_TAC o CONJUNCT1 o GEN_REWRITE_RULE I [rh_primes_chebotarev]);
    ALL_TAC] THEN
  ANTS_TAC THENL
   [UNDISCH_TAC `rh_primes_scale_excess q s` THEN
    REWRITE_TAC[rh_primes_scale_excess];
    ALL_TAC] THEN
  DISCH_THEN(MP_TAC o SPEC
   `\hist. rh_activation_sensors_bar integer_ring a
             (rh_activation_high_install (rh_activation_high_shape r) n z
                (S:rh_int_sensors) hist)
             V (rh_cold_price_global a H (k:K ring) (i:K->A)) / &n`) THEN
  ANTS_TAC THENL
   [EXPAND_TAC "r" THEN ASM_SIMP_TAC[RH_ACTIVATION_HIGH_BRIDGE_STEP];
    ALL_TAC] THEN
  DISCH_THEN(MP_TAC o SPEC `&ell:real`) THEN ASM_REWRITE_TAC[REAL_OF_NUM_LT] THEN
  DISCH_THEN(X_CHOOSE_THEN `hist:(rh_activation_high_batch list)list`
    STRIP_ASSUME_TAC)) THEN
  (EXISTS_TAC `rh_activation_high_install (rh_activation_high_shape r) n
                (z:num->idx->int) (S:rh_int_sensors) hist` THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC RH_ACTIVATION_HIGH_INSTALL THEN
    ASM_SIMP_TAC[RH_ACTIVATION_HIGH_SHAPE];
    REWRITE_TAC[RH_ACTIVATION_HIGH_INSTALL_HAS_OLD];
    ASM_SMT_TAC[RH_ACTIVATION_HIGH_COVERS_INSTALL_COVERS; RH_ACTIVATION_HIGH_SHAPE_SMALL;
      RH_ACTIVATION_HIGH_SHAPE_HIGH_CORE];
    ASM_SMT_TAC[rh_activation_high_install; REAL_LE_LDIV_EQ; REAL_DIV_RMUL]]));;

