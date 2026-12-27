(* ========================================================================= *)
(* High sensor theorem (general number field K): given low-sensor            *)
(* eligibility and an archimedean budget, the scheduling theorem             *)
(* (RH_ACTIVATION_HIGH_EVENTUALLY_SCHEDULES of                               *)
(* RH/rh_activation_high_schedule_proof.ml) yields coverage for output       *)
(* extraction at bounded cost per lane; the step hypothesis translates a     *)
(* numerical surplus into tag gains (eligibility certificates at tag m for   *)
(* the core band, and Frobenius certificates at tag one, for the identity    *)
(* Frobenius, from earlier batches for the boost band), and the cost         *)
(* follows from the activation inequality.                                   *)
(*                                                                           *)
(* General version of RH/rh_activation_high_bridge.ml.                       *)
(*                                                                           *)
(*   ERH_ACTIVATION_HIGH_LAW      (the high sensor theorem; no constant      *)
(*                                names its statement)                       *)
(*                                                                           *)
(* Encoding (RH/erh_activation_high_statement.ml,                            *)
(* RH/erh_activation_gain_statement.ml, RH/erh_activation_sensor_law.ml).    *)
(* The gain law and the sensor laws are not hypotheses: the proofs cite the  *)
(* theorems ERH_ACTIVATION_GAIN_LAW (RH/erh_activation_gain_global.ml) and   *)
(* ERH_ACTIVATION_SENSORS_LAW                                                *)
(* (RH/erh_activation_sensor_product_formula.ml), whose files this file      *)
(* also needs; the second for its fourth conjunct (the existence of a        *)
(* charge), at the number field type K (the coefficient type R of its        *)
(* generic conjuncts is instantiated to K, the type of O_K). The densities   *)
(* of the proof are the first conjunct of erh_primes_chebotarev k at the     *)
(* Galois elements h inverse and I, with the degree                          *)
(* d = extension_degree (subfield_generated k {},k) I > 0. The lemmas are    *)
(* ERH_ACTIVATION_HIGH_BRIDGE_GAINS and ERH_ACTIVATION_HIGH_BRIDGE_STEP,     *)
(* with the helpers ERH_ACTIVATION_HIGH_BRIDGE_WINDOW (a copy of             *)
(* RH_ACTIVATION_HIGH_BRIDGE_WINDOW of RH/rh_activation_high_bridge.ml),     *)
(* _I_IN_GALOIS, _FRESH_OVER and _INSTALL_OVER (the installed sensors stay   *)
(* over O_K) and _BOSE (validity of the sensor Bose system).                 *)
(*                                                                           *)
(* Overload priority: prioritize_real (stated in the preamble).              *)
(* ========================================================================= *)

type_invention_error := false;;
needs "RH/erh_activation_high_statement.ml";;
needs "RH/erh_activation_gain_statement.ml";;
needs "RH/rh_activation_high_install.ml";;
needs "RH/erh_activation_high_places.ml";;
needs "RH/rh_activation_high_schedule_proof.ml";;
needs "RH/rh_activation_high_tents.ml";;
needs "RH/erh_activation_low_frob.ml";;
needs "RH/rh_activation_gain_v_tag_lift.ml";;
needs "RH/erh_activation_sensor_product_formula.ml";;
needs "RH/erh_activation_gain_global.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

let ERH_ACTIVATION_HIGH_BRIDGE_WINDOW = prove
 (`!b r x. rh_activation_high_batch_left b r <= x /\
           x <= rh_activation_high_batch_right b r
           ==> x IN rh_activation_high_batch_window b r`,
  ASM_SMT_TAC[rh_activation_high_batch_left; rh_activation_high_batch_right;
    RH_ACTIVATION_HIGH_BATCH_MEM_WINDOW; REAL_EXP_POS_LT; LOG_MONO_LE_IMP; LOG_EXP]);;

let ERH_ACTIVATION_HIGH_BRIDGE_I_IN_GALOIS = prove
 (`!(k:K ring). I IN group_carrier(galois_group(subfield_generated k {},k) I)`,
  ASM_SMT_TAC[GROUP_ID; GALOIS_GROUP]);;

let ERH_ACTIVATION_HIGH_BRIDGE_FRESH_OVER = prove
 (`!(r:A ring) (Ls:idx->bool) shape n (z:num->idx->A) blk.
        (!b. rh_activation_tent (shape b)) /\
        (!j l. j < n /\ l IN Ls ==> z j l IN ring_carrier r)
        ==> rh_activation_sensors_over r Ls
              (rh_activation_high_fresh shape n z blk)`,
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[rh_activation_sensors_over;
    RH_ACTIVATION_HIGH_FRESH] THEN
  MAP_EVERY X_GEN_TAC [`kk:idx`; `l:idx`] THEN STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP RH_ACTIVATION_HIGH_FRESH_MEM) THEN
  ASM_SMT_TAC[RH_ACTIVATION_HIGH_FRESH_APPLY]);;

let ERH_ACTIVATION_HIGH_BRIDGE_INSTALL_OVER = prove
 (`!(r:A ring) (Ls:idx->bool) shape n (z:num->idx->A)
    (S:(idx,A)rh_activation_sensors) hist.
        rh_activation_sensors_over r Ls S /\
        (!b. rh_activation_tent (shape b)) /\
        (!j l. j < n /\ l IN Ls ==> z j l IN ring_carrier r)
        ==> rh_activation_sensors_over r Ls
              (rh_activation_high_install shape n z S hist)`,
  GEN_TAC THEN GEN_TAC THEN GEN_TAC THEN GEN_TAC THEN GEN_TAC THEN GEN_TAC THEN
  LIST_INDUCT_TAC THEN ASM_SMT_TAC[rh_activation_high_install;
    RH_ACTIVATION_SENSOR_DEFS_OVER_APPEND; ERH_ACTIVATION_HIGH_BRIDGE_FRESH_OVER]);;

let ERH_ACTIVATION_HIGH_BRIDGE_BOSE = prove
 (`!(r:A ring) (S:(idx,A)rh_activation_sensors) (V:(real^2)view).
        rh_activation_sensors_over r (rh_view_carrier V) S
        ==> rh_bose r (rh_activation_sensors_bose r S V) /\
            rh_bose_l (rh_activation_sensors_bose r S V) =
            rh_view_carrier V`,
  REPEAT GEN_TAC THEN REWRITE_TAC[rh_activation_sensors_over; rh_activation_sensors] THEN
  ASM_SMT_TAC[rh_activation_sensors_masks; RH_ACTIVATION_TENT_MASK_VALID;
    rh_activation_sensors_bose; rh_view_mask_bose; RH_BOSE_MASKS;
    RH_ACTIVATION_MASK_PRICE_DEFS_EMPTY; RH_ACTIVATION_MASK_PRICE_DEFS_SIGNAL_C_IN;
    rh_bose_masks; rh_bose_add_taps; rh_bose_add_rows; rh_bose_l; rh_bose_label]);;

let ERH_ACTIVATION_HIGH_BRIDGE_GAINS = prove
 (`!(k:K ring) (q:num) (P:num#real) (s:rh_scale) (g:K->K) (h:real)
    (hist:(rh_activation_high_batch list)list)
    (blk:rh_activation_high_batch list) (boost:real#real->bool)
    (gain:real) (lo:real) (hi:real) (n:num) (z:num->idx->K)
    (S:(idx,K)rh_activation_sensors) (V:(real^2)view) (j:num)
    (b:rh_activation_high_batch).
     number_field k /\
     g IN group_carrier(galois_group(subfield_generated k {},k) I) /\
     rh_primes_scale q P s /\
     rh_activation_sensors_over (ring_of_integers k) (rh_view_carrier V) S /\
     (!j l. j < n /\ l IN rh_view_carrier V
            ==> z j l IN ring_carrier (ring_of_integers k)) /\
     rh_activation_high_surplus P s (erh_primes_prime_weight k g)
       (erh_primes_prime_weight k I) h hist blk boost gain lo hi /\
     j < n /\ erh_activation_high_eligible k s g V S (z j) /\ MEM b blk
     ==> erh_activation_gain_gains k
           (rh_activation_high_install
              (rh_activation_high_shape (rh_activation_high_scale_radius P))
              n z S hist)
           V (z j)
           (rh_activation_high_shape (rh_activation_high_scale_radius P) b)
           (rh_activation_high_batch_left b (rh_activation_high_scale_radius P))
           (rh_activation_high_batch_right b (rh_activation_high_scale_radius P))
           (h + gain)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ABBREV_TAC `r = rh_activation_high_scale_radius P` THEN
  SUBGOAL_THEN `rh_activation_high_radius r` ASSUME_TAC THENL
   [ASM_SMT_TAC[RH_ACTIVATION_HIGH_SCALE_RADIUS; rh_primes_scale];
    ALL_TAC] THEN
  ABBREV_TAC `T' = rh_activation_high_install (rh_activation_high_shape r) n z
                     (S:(idx,K)rh_activation_sensors) hist` THEN
  SUBGOAL_THEN `rh_activation_sensors_over (ring_of_integers (k:K ring))
                  (rh_view_carrier (V:(real^2)view))
                  (T':(idx,K)rh_activation_sensors)`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[ERH_ACTIVATION_HIGH_BRIDGE_INSTALL_OVER; RH_ACTIVATION_HIGH_SHAPE];
    ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `T':(idx,K)rh_activation_sensors` o
    GEN_REWRITE_RULE I [erh_activation_high_eligible]) THEN
  ANTS_TAC THENL
   [ASM_SMT_TAC[RH_ACTIVATION_HIGH_INSTALL_HAS_OLD];
    DISCH_THEN(X_CHOOSE_THEN `rho:real` STRIP_ASSUME_TAC)] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[rh_activation_high_surplus]) THEN
  FIRST_X_ASSUM(STRIP_ASSUME_TAC o check (is_conj o concl)) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[ASSUME `rh_activation_high_scale_radius P = r`]) THEN
  REWRITE_TAC[erh_activation_gain_gains] THEN
  EXISTS_TAC `min rho (rh_activation_high_radius_inner r / &2)` THEN
  CONJ_TAC THENL
   [ASM_SMT_TAC[RH_ACTIVATION_HIGH_RADIUS_INNER_POS];
    ALL_TAC] THEN
  EXISTS_TAC `rh_activation_high_batch_left b r / &100` THEN CONJ_TAC THENL
   [ASM_SMT_TAC[RH_ACTIVATION_HIGH_BATCH_LEFT_POS];
    ALL_TAC] THEN
  X_GEN_TAC `x:real` THEN STRIP_TAC THEN
  SUBGOAL_THEN `x IN rh_activation_high_batch_window b r` ASSUME_TAC THENL
   [MATCH_MP_TAC ERH_ACTIVATION_HIGH_BRIDGE_WINDOW THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 < x` ASSUME_TAC THENL
   [ASM_SMT_TAC[RH_ACTIVATION_HIGH_BATCH_MEM_WINDOW]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:K ring`; `rh_primes_scale_core s`; `boost:real#real->bool`;
                 `g:K->K`; `rh_primes_scale_m s`; `x:real`]
    ERH_ACTIVATION_HIGH_SELECT_PLACES) THEN
  ANTS_TAC THENL
   [ASM_SMT_TAC[rh_primes_scale]; ALL_TAC] THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `D:(K->bool)->bool` THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `tag:(K->bool)->num` THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  CONJ_TAC THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
  X_GEN_TAC `v:K->bool` THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `v:K->bool`) THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THENL
  [(SUBGOAL_THEN `rh_primes_scale_m s < tr_arith_fin_place_res_prime (k:K ring) v`
    ASSUME_TAC THENL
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
   [ASM_SMT_TAC[RH_ACTIVATION_HIGH_SHAPE_LOW_CORE; ERH_ACTIVATION_HIGH_BRIDGE_WINDOW];
    ASM_SMT_TAC[LIB_RLOG_POS; RH_ACTIVATION_HIGH_BATCH_LEFT_POS]]);
   (ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `prime (tr_arith_fin_place_res_prime (k:K ring) v)` ASSUME_TAC THENL
   [ASM_SMT_TAC[TR_ARITH_FIN_PLACE_RES_PRIME];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [FIRST_ASSUM(MP_TAC o MATCH_MP PRIME_GE_2) THEN ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `x * &(tr_arith_fin_place_res_prime (k:K ring) v) IN
                rh_primes_band_carrier boost` ASSUME_TAC THENL
   [ASM_SMT_TAC[RH_PRIMES_BAND_MEM_PRIMES]; ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`b:rh_activation_high_batch`;
    `x * &(tr_arith_fin_place_res_prime (k:K ring) v)`] o
    check (can (find_term ((=) `rh_activation_high_backed`)) o concl)) THEN
  ASM_REWRITE_TAC[rh_activation_high_backed] THEN
  DISCH_THEN(X_CHOOSE_THEN `blk0:rh_activation_high_batch list`
    (X_CHOOSE_THEN `b0:rh_activation_high_batch` STRIP_ASSUME_TAC)) THEN
  SUBGOAL_THEN `rh_activation_sensors_has (T':(idx,K)rh_activation_sensors)
                  (\l. I ((z:num->idx->K) j l)) (rh_activation_high_shape r b0)`
  ASSUME_TAC THENL
   [REWRITE_TAC[I_THM; ETA_AX] THEN
    EXPAND_TAC "T'" THEN ASM_SIMP_TAC[RH_ACTIVATION_HIGH_INSTALL_HAS];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!l. l IN rh_view_carrier (V:(real^2)view)
        ==> (z:num->idx->K) j l IN ring_carrier (tr_arith_fin_place_whole k v)`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[TR_ARITH_FIN_PLACE_INTEGERS_IN_WHOLE];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`tr_arith_fin_place_whole (k:K ring) v`;
                 `T':(idx,K)rh_activation_sensors`; `V:(real^2)view`]
    ERH_ACTIVATION_HIGH_BRIDGE_BOSE) THEN
  ANTS_TAC THENL
   [ASM_SMT_TAC[rh_activation_sensors_over; TR_ARITH_FIN_PLACE_INTEGERS_IN_WHOLE];
    STRIP_TAC] THEN
  MATCH_MP_TAC RH_BOSE_VTAG_OF_TAG THEN
  EXISTS_TAC `rh_pl_rescale (rh_mask_profile (rh_activation_tent_mask
                (rh_activation_high_shape r b0)))
                (&(tr_arith_fin_place_res_prime (k:K ring) v))` THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [ASM_SIMP_TAC[ERH_ACTIVATION_SENSORS_HAS_FROB_TAG;
     ERH_ACTIVATION_HIGH_BRIDGE_I_IN_GALOIS];
    ALL_TAC] THEN
  X_GEN_TAC `Y:real^2` THEN STRIP_TAC THEN
  ASM_SIMP_TAC[RH_PL_RESCALE_APPLY; RH_ACTIVATION_TENT_MASK_PROFILE;
               RH_ACTIVATION_HIGH_SHAPE; VECTOR_MUL_COMPONENT] THEN
  MATCH_MP_TAC RH_ACTIVATION_HIGH_SHAPE_LOW_BOOST THEN
  EXISTS_TAC `x:real` THEN ASM_SIMP_TAC[REAL_OF_NUM_LT; PRIME_IMP_NZ; LE_1] THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC ERH_ACTIVATION_HIGH_BRIDGE_WINDOW THEN ASM_REWRITE_TAC[];
    ASM_SMT_TAC[LIB_RLOG_POS; RH_ACTIVATION_HIGH_BATCH_LEFT_POS]])]);;

let ERH_ACTIVATION_HIGH_BRIDGE_STEP = prove
 (`!(k:K ring) (q:num) (P:num#real) (s:rh_scale) (g:K->K) (a:A ring)
    (H:plane_price) (i:K->A)
    (V:(real^2)view) (n:num) (z:num->idx->K)
    (S:(idx,K)rh_activation_sensors) (h:real).
     rh_primes_scale q P s /\
     FINITE (rh_view_carrier V) /\ ~(rh_view_carrier V = {}) /\ ~(n = 0) /\
     algebraically_closed_field a /\ rh_cold_price a H /\ number_field k /\
     g IN group_carrier(galois_group(subfield_generated k {},k) I) /\
     ring_homomorphism (k,a) i /\ rh_cold_price_product_formula_at a H k i /\
     rh_activation_sensors_over (ring_of_integers k) (rh_view_carrier V) S /\
     &0 <= h /\
     (!j l. j < n /\ l IN rh_view_carrier V
            ==> erh_width_le (ring_of_integers k) (z j l) h) /\
     erh_activation_sensors_charged k a S V (erh_cold_price_global a H i)
       (&n * rh_activation_high_budget s) /\
     (!j. j < n ==> erh_activation_high_eligible k s g V S (z j))
     ==> rh_activation_high_step P s (erh_primes_prime_weight k g)
           (erh_primes_prime_weight k I) h
           (\hist. rh_activation_sensors_bar (ring_of_integers k) a
                     (rh_activation_high_install
                        (rh_activation_high_shape
                           (rh_activation_high_scale_radius P)) n z S hist)
                     V (erh_cold_price_global a H i) / &n)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ABBREV_TAC `r = rh_activation_high_scale_radius P` THEN
  SUBGOAL_THEN `rh_activation_high_radius r` ASSUME_TAC THENL
   [ASM_SMT_TAC[RH_ACTIVATION_HIGH_SCALE_RADIUS; rh_primes_scale];
    ALL_TAC] THEN
  SUBGOAL_THEN `!j l. j < n /\ l IN rh_view_carrier (V:(real^2)view)
                      ==> (z:num->idx->K) j l IN ring_carrier (ring_of_integers k)`
  ASSUME_TAC THENL [ASM_SMT_TAC[erh_width_le]; ALL_TAC] THEN
  SUBGOAL_THEN `!hist. rh_activation_sensors_over (ring_of_integers (k:K ring))
                  (rh_view_carrier (V:(real^2)view))
                  (rh_activation_high_install (rh_activation_high_shape r) n z
                     (S:(idx,K)rh_activation_sensors) hist)`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[ERH_ACTIVATION_HIGH_BRIDGE_INSTALL_OVER; RH_ACTIVATION_HIGH_SHAPE];
    ALL_TAC] THEN
  SUBGOAL_THEN `rh_pricing (ring_of_integers (k:K ring)) (a:A ring)
                  (erh_cold_price_global a
                     (H:plane_price) (i:K->A))` ASSUME_TAC THENL
   [MATCH_MP_TAC ERH_COLD_PRICE_GLOBAL THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  REWRITE_TAC[rh_activation_high_step] THEN
  X_GEN_TAC `hist:(rh_activation_high_batch list)list` THEN
  SUBGOAL_THEN
   `?U. &0 <= U /\
        erh_activation_sensors_charged (k:K ring) (a:A ring)
          (rh_activation_high_install (rh_activation_high_shape r) n z
             (S:(idx,K)rh_activation_sensors) hist)
          V (erh_cold_price_global a
               (H:plane_price) (i:K->A)) U /\
        (hist = [] ==> U / &n <= rh_activation_high_budget s)`
  STRIP_ASSUME_TAC THENL
   [ASM_CASES_TAC `hist:(rh_activation_high_batch list)list = []` THENL
     [EXISTS_TAC `&n * rh_activation_high_budget s` THEN
      ASM_REWRITE_TAC[rh_activation_high_install] THEN
      SUBGOAL_THEN `&0 < &n` ASSUME_TAC THENL
       [REWRITE_TAC[REAL_OF_NUM_LT] THEN ASM_ARITH_TAC; ALL_TAC] THEN
      ASM_SIMP_TAC[REAL_FIELD `&0 < y ==> (y * x) / y = x`; REAL_LE_REFL] THEN
      ASM_SMT_TAC[REAL_LE_MUL; rh_activation_high_budget; REAL_POW_LE];
      ASM_SMT_TAC[ERH_ACTIVATION_SENSORS_LAW]];
    ALL_TAC] THEN
  EXISTS_TAC `U / &n` THEN ASM_REWRITE_TAC[] THEN
  REPEAT GEN_TAC THEN DISCH_TAC THEN REWRITE_TAC[rh_activation_high_install] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [rh_activation_high_surplus]) THEN
  MATCH_MP_TAC(ISPECL [`rh_activation_high_shape r`; `n:num`;
                       `z:num->idx->K`; `blk:rh_activation_high_batch list`;
                       `r:real`] RH_ACTIVATION_HIGH_NORMALIZE_BOUND) THEN
  ASM_REWRITE_TAC[] THEN
  CONJ_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  CONJ_TAC THENL
   [ASM_SMT_TAC[IN_REAL_INTERVAL];
    ALL_TAC] THEN
  MATCH_MP_TAC ERH_ACTIVATION_GAIN_LAW THEN
  MAP_EVERY EXISTS_TAC
   [`h:real`;
    `\k. rh_activation_high_batch_right (rh_activation_high_fresh_batch blk k) r`] THEN
  ASM_SIMP_TAC[ERH_ACTIVATION_HIGH_BRIDGE_FRESH_OVER; RH_ACTIVATION_HIGH_SHAPE] THEN
  CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  REWRITE_TAC[IMP_CONJ; RIGHT_FORALL_IMP_THM] THEN
  REPEAT CONJ_TAC THEN X_GEN_TAC `kk:idx` THEN DISCH_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP RH_ACTIVATION_HIGH_FRESH_MEM) THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
    (X_CHOOSE_THEN `i0:num` (X_CHOOSE_THEN `j0:num` STRIP_ASSUME_TAC))) THEN
  ASM_REWRITE_TAC[RH_ACTIVATION_HIGH_FRESH_APPLY] THENL
  [(ASM_SMT_TAC[]);
   (SUBGOAL_THEN `MEM (EL i0 blk) (blk:rh_activation_high_batch list)` ASSUME_TAC THENL
   [ASM_SMT_TAC[RH_ACTIVATION_HIGH_FRESH_APPLY]; ALL_TAC] THEN
  MATCH_MP_TAC RH_ACTIVATION_HIGH_SHAPE_WINDOW THEN ASM_REWRITE_TAC[] THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `EL i0 (blk:rh_activation_high_batch list)` o
    check (can (find_term ((=) `real_interval`)) o concl)) THEN
  ASM_REWRITE_TAC[IN_REAL_INTERVAL] THEN REAL_ARITH_TAC);
   (SUBGOAL_THEN `MEM (EL i0 blk) (blk:rh_activation_high_batch list)` ASSUME_TAC THENL
   [ASM_SMT_TAC[RH_ACTIVATION_HIGH_FRESH_APPLY]; ALL_TAC] THEN
  EXPAND_TAC "r" THEN MATCH_MP_TAC ERH_ACTIVATION_HIGH_BRIDGE_GAINS THEN
  MAP_EVERY EXISTS_TAC [`q:num`; `s:rh_scale`; `g:K->K`;
                        `blk:rh_activation_high_batch list`;
                        `boost:real#real->bool`; `lo:real`; `hi:real`] THEN
  ASM_SIMP_TAC[])]);;

let ERH_ACTIVATION_HIGH_LAW = prove
 (`!k:K ring.
      number_field k /\ erh_primes_chebotarev k
      ==> !(q:num) (P:num#real) (C:real).
            ?D. &0 < D /\
                rh_primes_scale_large q P
                  (\s. !h. h IN group_carrier
                                 (galois_group(subfield_generated k {},k) I) /\
                           erh_primes_scale_excess k q s h
                       ==> !ell. 1 < ell /\
                                 log(&ell) <= &2 * &(rh_primes_scale_m s) pow 2
                           ==> !(a:A ring)
                                (H:plane_price)
                                (i:K->A).
                                 algebraically_closed_field a /\
                                 rh_cold_price a H /\
                                 ring_homomorphism (k,a) i /\
                                 rh_cold_price_product_formula_at a H k i
                                 ==> !(V:(real^2)view) (n:num)
                                      (z:num->idx->K)
                                      (S:(idx,K)rh_activation_sensors).
                                       FINITE (rh_view_carrier V) /\
                                       ~(rh_view_carrier V = {}) /\
                                       ~(n = 0) /\
                                       rh_activation_sensors_over
                                         (ring_of_integers k)
                                         (rh_view_carrier V) S /\
                                       &0 <= rh_activation_high_height q s
                                         (extension_degree
                                            (subfield_generated k {},k) I) C /\
                                       (!j l. j < n /\ l IN rh_view_carrier V
                                              ==> erh_width_le
                                                    (ring_of_integers k)
                                                    (z j l)
                                                    (rh_activation_high_height
                                                       q s
                                                       (extension_degree
                                                          (subfield_generated
                                                             k {},k) I) C)) /\
                                       erh_activation_sensors_charged k a S V
                                         (erh_cold_price_global a H i)
                                         (&n * rh_activation_high_budget s) /\
                                       (!j. j < n
                                            ==> erh_activation_high_eligible k
                                                  s
                                                  (group_inv
                                                     (galois_group
                                                        (subfield_generated
                                                           k {},k) I) h)
                                                  V S (z j))
                                       ==> ?T':(idx,K)rh_activation_sensors.
                                    rh_activation_sensors_over
                                      (ring_of_integers k)
                                      (rh_view_carrier V) T' /\
                                    (!w t. rh_activation_sensors_has
                                             S w t
                                           ==> rh_activation_sensors_has
                                                 T' w t) /\
                                    (!j. j < n
                                         ==> rh_activation_sensors_covers_small
                                               T' (z j) ell
                                               (&1 / &100) D) /\
                                    rh_activation_sensors_bar
                                      (ring_of_integers k) a T' V
                                      (erh_cold_price_global a H i) <=
                                    rh_activation_sensors_bar
                                      (ring_of_integers k) a S V
                                      (erh_cold_price_global a H i) +
                                    &3 * &n)`,
  X_GEN_TAC `k:K ring` THEN STRIP_TAC THEN
  REPEAT GEN_TAC THEN
  ASM_CASES_TAC `rh_primes_scale_params P` THENL
   [ALL_TAC;
    EXISTS_TAC `&1` THEN REWRITE_TAC[REAL_LT_01; rh_primes_scale_large] THEN
    EXISTS_TAC `0` THEN ASM_REWRITE_TAC[rh_primes_scale]] THEN
  ABBREV_TAC `d = extension_degree (subfield_generated (k:K ring) {},k) I` THEN
  SUBGOAL_THEN `0 < d` ASSUME_TAC THENL
   [ASM_SMT_TAC[NUMBER_FIELD_DEGREE_POS];
    ALL_TAC] THEN
  ABBREV_TAC `r = rh_activation_high_scale_radius P` THEN
  SUBGOAL_THEN `rh_activation_high_radius r` ASSUME_TAC THENL
   [ASM_SMT_TAC[RH_ACTIVATION_HIGH_SCALE_RADIUS];
    ALL_TAC] THEN
  EXISTS_TAC `rh_activation_high_bound r` THEN
  ASM_SIMP_TAC[RH_ACTIVATION_HIGH_BOUND_POS] THEN
  MATCH_MP_TAC RH_PRIMES_SCALE_LARGE_MONO THEN
  EXISTS_TAC `\s. rh_activation_high_schedules q P s d C` THEN
  ASM_SIMP_TAC[RH_ACTIVATION_HIGH_EVENTUALLY_SCHEDULES] THEN
  X_GEN_TAC `s:rh_scale` THEN STRIP_TAC THEN
  X_GEN_TAC `gh:K->K` THEN REPEAT STRIP_TAC THEN
  ABBREV_TAC `g = group_inv(galois_group(subfield_generated (k:K ring) {},k) I) gh` THEN
  SUBGOAL_THEN
   `(g:K->K) IN group_carrier(galois_group(subfield_generated (k:K ring) {},k) I)`
  ASSUME_TAC THENL
   [EXPAND_TAC "g" THEN MATCH_MP_TAC GROUP_INV THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!g'. g' IN group_carrier(galois_group(subfield_generated (k:K ring) {},k) I)
         ==> rh_activation_high_density d (erh_primes_prime_weight k g')`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[rh_activation_high_density; erh_primes_chebotarev];
    ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPECL
    [`erh_primes_prime_weight (k:K ring) g`; `erh_primes_prime_weight (k:K ring) I`] o
    GEN_REWRITE_RULE I [rh_activation_high_schedules]) THEN
  ASM_SIMP_TAC[ERH_ACTIVATION_HIGH_BRIDGE_I_IN_GALOIS] THEN
  ANTS_TAC THENL
   [UNDISCH_TAC `erh_primes_scale_excess (k:K ring) q s gh` THEN
    ASM_REWRITE_TAC[erh_primes_scale_excess];
    ALL_TAC] THEN
  DISCH_THEN(MP_TAC o SPEC
   `\hist. rh_activation_sensors_bar (ring_of_integers (k:K ring)) (a:A ring)
             (rh_activation_high_install (rh_activation_high_shape r) n z
                (S:(idx,K)rh_activation_sensors) hist)
             V (erh_cold_price_global a (H:plane_price)
                  (i:K->A)) / &n`) THEN
  ANTS_TAC THENL
   [EXPAND_TAC "r" THEN ASM_SIMP_TAC[ERH_ACTIVATION_HIGH_BRIDGE_STEP];
    ALL_TAC] THEN
  DISCH_THEN(MP_TAC o SPEC `&ell:real`) THEN ASM_REWRITE_TAC[REAL_OF_NUM_LT] THEN
  DISCH_THEN(X_CHOOSE_THEN `hist:(rh_activation_high_batch list)list`
    STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `rh_activation_high_install (rh_activation_high_shape r) n
                (z:num->idx->K) (S:(idx,K)rh_activation_sensors) hist` THEN
  ASM_SMT_TAC[ERH_ACTIVATION_HIGH_BRIDGE_INSTALL_OVER; RH_ACTIVATION_HIGH_SHAPE;
    erh_width_le; RH_ACTIVATION_HIGH_INSTALL_HAS_OLD;
    RH_ACTIVATION_HIGH_COVERS_INSTALL_COVERS; RH_ACTIVATION_HIGH_SHAPE_SMALL;
    RH_ACTIVATION_HIGH_SHAPE_HIGH_CORE; rh_activation_high_install; REAL_LE_LDIV_EQ;
    REAL_DIV_RMUL]);;
