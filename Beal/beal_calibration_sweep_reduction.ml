(* ========================================================================= *)
(* The reduction of the cold sweep bound to the noise estimate and the tag   *)
(* estimate: in a scaled model at an unramified sweep prime the dither       *)
(* inequality bills the sweep test (warm bound); the product formula at one  *)
(* place carries the bound to the cold price as the temperature tends to 0   *)
(* (cold bound); hence beal_cal_sweep_upper for the cold price of a system.  *)
(*                                                                           *)
(*   beal_cal_sweep_data_tag_estimate (:B) (:I) k g  the tag estimate        *)
(*   BEAL_CAL_SWEEP_DATA_RAW_READ                    the reading of the taps *)
(*   BEAL_CAL_SWEEP_DATA_PURE                        the test is pure        *)
(*   BEAL_CAL_SWEEP_DATA_WARM_BOUND                  the warm bound          *)
(*   BEAL_CAL_SWEEP_DATA_COLD_BOUND                  the cold bound          *)
(*   BEAL_CAL_SWEEP_DATA_SWEEP_UPPER_OF_ESTIMATES    the reduction           *)
(* (The name BEAL_CAL_SWEEP_DATA_TAG_ESTIMATE is that of the theorem of      *)
(* Beal/beal_calibration_sweep_tag.ml that proves the estimate; the          *)
(* unfolding of the definition is BEAL_CAL_SWEEP_DATA_TAG_ESTIMATE_APPLY.)   *)
(*                                                                           *)
(* Encoding (that of Beal/beal_calibration_sweep_instantiate.ml and          *)
(* Beal/beal_window_price_system.ml).                                        *)
(* - Generic in the field: k:K ring. A scaled model is Z:beal_sm (type       *)
(*   variables K, B, I) with beal_sm_scaled_model k v kappa Z (v the place,  *)
(*   kappa the temperature); its series beal_sm_series Z is a series with    *)
(*   laboratories over B on the index type beal_sm_iota =                    *)
(*   I#(B)beal_lm_iota. A system is P:beal_wp_system with beal_wp_system     *)
(*   (:B) (:I) k P (which contains number_field k); its cold price is        *)
(*   beal_wp_system_c P; the test price of a scaled model is                 *)
(*   beal_sm_test_price k v kappa Z.                                         *)
(* - beal_cal_sweep_data_tag_estimate quantifies over all scaled models at   *)
(*   a place inside a definition: the predicate has the types B, I of the    *)
(*   scaled models as phantom arguments (as beal_wp_system (:B) (:I) k P).   *)
(*   The tagging scheme t carries its validity beal_cal_sweep_data_tags      *)
(*   (beal_sm_series Z) k A J sd t inside the existential; the equation for  *)
(*   beal_cal_sweep_data_tags_markers t is an equation of readings           *)
(*   (equality of normalized predicates).                                    *)
(* - beal_cal_sweep_data_noise_estimate is used at the series of the scaled  *)
(*   models: its phantom types are (:B) (:beal_sm_iota); the tag estimate    *)
(*   and the system have (:B) (:I). So                                       *)
(*   BEAL_CAL_SWEEP_DATA_SWEEP_UPPER_OF_ESTIMATES is polymorphic in B and I, *)
(*   and Beal/beal_calibration_sweep.ml, which uses it, supplies the noise   *)
(*   estimate at these types.                                                *)
(* - The standard part of an asymptotic quantity is beal_asym_st u x for a   *)
(*   representative x:I->real; 0 <= x is beal_asym_le u (\i. &0) x.          *)
(* - The quotient by q * omega * card A is written as in                     *)
(*   beal_cal_sweep_upper; for all sufficiently large g is ?g0. !g.          *)
(*   beal_rate_le g0 g ==> ..                                                *)
(* - BEAL_CAL_SWEEP_DATA_WARM_BOUND and _COLD_BOUND have ~(A = {}) and the   *)
(*   typing of the datum; BEAL_CAL_SWEEP_DATA_SWEEP_UPPER_OF_ESTIMATES is    *)
(*   proved from _COLD_BOUND, BEAL_CAL_SWEEP_DATA_PRIME_UNRAMIFIED and the   *)
(*   definition of beal_cal_sweep_upper.                                     *)
(* - BEAL_CAL_SWEEP_DATA_PURE needs number_field k, FINITE A and the datum.  *)
(* Inputs: Beal/beal_calibration_sweep_instantiate.ml                        *)
(* (BEAL_CAL_SWEEP_DATA_PRIME_UNRAMIFIED, the noise estimate,                *)
(* beal_cal_sweep_data_tile, beal_cal_sweep_data_error),                     *)
(* Beal/beal_window_price_system.ml (systems, BEAL_WP_SYSTEM_PF_SINGLE,      *)
(* _W_TRANSFER and the transfer tactic),                                     *)
(* Beal/beal_calibration_sweep_dither.ml (BEAL_CAL_SWEEP_DATA_TAGS_DITHER),  *)
(* Beal/beal_calibration_sweep_bookkeeping.ml                                *)
(* (BEAL_CAL_SWEEP_DATA_DITHER_TEST_PRICE), Beal/beal_packet_laws.ml         *)
(* (BEAL_PACKET_MARKERS_PURE, _TAPS_TAPS, BEAL_ANGLE_LEAF_LEN_LE).           *)
(* Arithmetic priority: real. Natural-number binders (q) annotated.          *)
(* ========================================================================= *)

type_invention_error := false;;
needs "Beal/pbeal_prelude.ml";;
needs "Beal/beal_prelude.ml";;
needs "Beal/beal_calibration_sweep_instantiate.ml";;
needs "Beal/beal_window_price_system.ml";;
needs "Beal/beal_calibration_sweep_dither.ml";;
needs "Beal/beal_calibration_sweep_bookkeeping.ml";;
needs "Beal/beal_packet_laws.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* The tag estimate.                                                         *)
(* ------------------------------------------------------------------------- *)

(* The tag estimate for g: the rebate part of the estimate: saturated tags   *)
(* and affordable markers supplying them. The types B, I of the scaled       *)
(* models are phantom arguments.                                             *)
let beal_cal_sweep_data_tag_estimate = new_definition
 `beal_cal_sweep_data_tag_estimate (ub:B->bool) (ui:I->bool) (k:K ring)
                                   (g:beal_rate) <=>
    !(q:num) A J sd v kappa (Z:beal_sm).
        FINITE A /\ FINITE J /\
        beal_cal_sweep_data k q A J sd /\
        beal_cal_sweep_data_valid k q A J sd g /\
        v IN tr_arith_fin_place k /\ beal_cal_sweep_prime_ok k g v /\
        tr_arith_fin_place_abv k v
          (ring_of_int k (number_field_discriminant k)) = &1 /\
        &0 < kappa /\ beal_sm_scaled_model k v kappa Z
        ==> ?t. beal_cal_sweep_data_tags (beal_sm_series Z) k A J sd t /\
                beal_cal_sweep_data_tags_valid (beal_sm_series Z) k q A J sd
                  (beal_cal_sweep_data_tile k v) t (beal_rate_r g (&12000)) /\
                beal_cal_sweep_data_tags_markers t =
                beal_wp_test_read k v kappa Z
                  (beal_packet_env A (beal_cal_sweep_data_p sd))
                  (beal_packet_markers k q A (beal_cal_sweep_data_p sd)
                     (beal_cal_sweep_data_slots sd)
                     (beal_cal_sweep_data_top sd))`;;

(* The unfolding of the tag estimate at a scaled model                       *)
let BEAL_CAL_SWEEP_DATA_TAG_ESTIMATE_APPLY = prove
 (`!(k:K ring) g (q:num) A J sd v kappa (Z:beal_sm).
        beal_cal_sweep_data_tag_estimate (:B) (:I) k g /\
        FINITE A /\ FINITE J /\
        beal_cal_sweep_data k q A J sd /\
        beal_cal_sweep_data_valid k q A J sd g /\
        v IN tr_arith_fin_place k /\ beal_cal_sweep_prime_ok k g v /\
        tr_arith_fin_place_abv k v
          (ring_of_int k (number_field_discriminant k)) = &1 /\
        &0 < kappa /\ beal_sm_scaled_model k v kappa Z
        ==> ?t. beal_cal_sweep_data_tags (beal_sm_series Z) k A J sd t /\
                beal_cal_sweep_data_tags_valid (beal_sm_series Z) k q A J sd
                  (beal_cal_sweep_data_tile k v) t (beal_rate_r g (&12000)) /\
                beal_cal_sweep_data_tags_markers t =
                beal_wp_test_read k v kappa Z
                  (beal_packet_env A (beal_cal_sweep_data_p sd))
                  (beal_packet_markers k q A (beal_cal_sweep_data_p sd)
                     (beal_cal_sweep_data_slots sd)
                     (beal_cal_sweep_data_top sd))`,
  ASM_SMT_TAC[beal_cal_sweep_data_tag_estimate]);;

(* ------------------------------------------------------------------------- *)
(* The reading of the taps and the purity of the test.                       *)
(* ------------------------------------------------------------------------- *)

let BEAL_CAL_SWEEP_DATA_RAW_READ = prove
 (`!(k:K ring) v kappa (Z:beal_sm) q A J sd.
        beal_sm_scaled_model k v kappa Z /\ FINITE A /\
        beal_cal_sweep_data k q A J sd
        ==> beal_wp_test_read k v kappa Z
              (beal_packet_env A (beal_cal_sweep_data_p sd))
              (beal_packet_taps k q A (beal_cal_sweep_data_p sd)
                 (beal_cal_sweep_data_mat_b sd) (beal_cal_sweep_data_h sd) 0) =
            beal_cal_sweep_data_raw (beal_sm_series Z) k q A sd`,
  REPEAT STRIP_TAC THEN
  MP_TAC(INST [`beal_cal_sweep_data_p (sd:beal_cal_sweep_data)`,`P:beal_packet`]
    (SPEC_ALL BEAL_PACKET_ENV_FINITE)) THEN
  ANTS_TAC THENL
   [ASM_MESON_TAC[BEAL_CAL_SWEEP_DATA_PACKET]; STRIP_TAC] THEN
  ASM_SIMP_TAC[beal_packet_taps; beal_packet_tap; beal_cal_sweep_data_raw;
    BEAL_WP_TEST_READ_SUM; BEAL_WP_TEST_SUM; FINITE_NUMSEG_LT; BEAL_WP_TEST_TAP;
    BEAL_PACKET_ROW_TAP; BEAL_WP_TEST_READ_TAP; beal_wp_tap_read;
    BEAL_PACKET_ROW_TAP_CLAUSES] THEN
  SUBGOAL_THEN
   `!a (i:num).
        a IN A
        ==> beal_pc_read_tap_mod (beal_sm_series (Z:beal_sm)) (k:K ring)
              (beal_packet_env A (beal_cal_sweep_data_p sd))
              (beal_angle_cut (beal_packet_angle (beal_cal_sweep_data_p sd)))
              (beal_cal_sweep_data_h sd a) 0
              (RESTRICTION
                 (beal_cone_env_carrier
                    (beal_packet_env A (beal_cal_sweep_data_p sd)))
                 (beal_packet_row k q A (beal_cal_sweep_data_p sd)
                    (beal_cal_sweep_data_mat_b sd a) i)) =
            beal_pc_read_tap_mod (beal_sm_series Z) k
              (beal_packet_env A (beal_cal_sweep_data_p sd))
              (beal_angle_cut (beal_packet_angle (beal_cal_sweep_data_p sd)))
              (beal_cal_sweep_data_h sd a) 0
              (\x. rmatrix_apply (ring_of_integers k) A A
                     (beal_cal_sweep_data_mat_b sd)
                     (beal_cal_sweep_data_output k q A sd i x) a)`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC BEAL_PC_READ_TAP_MOD_AGREE THEN
    ASM_SIMP_TAC[RESTRICTION; RMATRIX_APPLY_COMPONENT; beal_packet_row;
      beal_cal_sweep_data_output];
    REWRITE_TAC[beal_pc_read_fsup; FUN_EQ_THM] THEN ASM_SMT_TAC[]]);;

let BEAL_CAL_SWEEP_DATA_PURE = prove
 (`!(k:K ring) q A J sd.
        number_field k /\ FINITE A /\ beal_cal_sweep_data k q A J sd
        ==> beal_wp_test_pure k (beal_cal_sweep_data_test k q A sd)`,
  ASM_SMT_TAC[beal_cal_sweep_data_test; beal_wp_test_pure; BEAL_WP_TEST_ALL_ADD;
    BEAL_PACKET_MARKERS_PURE; BEAL_CAL_SWEEP_DATA_PACKET;
    BEAL_CAL_SWEEP_DATA_SLOTS; BEAL_WP_TEST_TAPS_PURE; BEAL_PACKET_TAPS_TAPS]);;

(* The standard part of a nonnegative asymptotic quantity that is bounded    *)
(* above                                                                     *)
let BEAL_CAL_SWEEP_DATA_ST_LE_SUB = prove
 (`!(u:(I)net) x a b.
        lib_ultrafilter u /\
        beal_asym_le u (\i. &0) x /\
        beal_asym_le u (\i. x i + a) (\i. b)
        ==> beal_asym_st u x + a <= b`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`u:(I)net`; `x:I->real`; `b - a:real`]
    BEAL_ASYM_CONST_ST_OF_NONNEG) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [BEAL_ASYM_ASM_ARITH_TAC[]; DISCH_TAC] THEN
  FIRST_ASSUM(fun th ->
    GEN_REWRITE_TAC I [GSYM(MATCH_MP BEAL_ASYM_CONST_LE th)]) THEN
  BEAL_ASYM_ASM_ARITH_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The warm and the cold bound.                                              *)
(* ------------------------------------------------------------------------- *)

let BEAL_CAL_SWEEP_DATA_WARM_BOUND = prove
 (`!(k:K ring) q A J sd g v kappa (Z:beal_sm).
        beal_cal_sweep_data_noise_estimate (:B) (:beal_sm_iota) k g /\
        beal_cal_sweep_data_tag_estimate (:B) (:I) k g /\
        FINITE A /\ ~(A = {}) /\ FINITE J /\
        beal_cal_sweep_data k q A J sd /\
        beal_cal_sweep_data_valid k q A J sd g /\
        v IN tr_arith_fin_place k /\ beal_cal_sweep_prime_ok k g v /\
        tr_arith_fin_place_abv k v
          (ring_of_int k (number_field_discriminant k)) = &1 /\
        &0 < kappa /\ beal_sm_scaled_model k v kappa Z
        ==> beal_sm_test_price k v kappa Z
              (beal_packet_env A (beal_cal_sweep_data_p sd))
              (beal_cal_sweep_data_test k q A sd) /
            (&q * beal_angle_omega (beal_packet_angle
                                      (beal_cal_sweep_data_p sd)) *
             &(CARD A)) <=
            beal_cal_sweep_data_pred k A J sd + beal_rate_r g (&7500)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_SM_NUMBER_FIELD) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_SM_SERIES) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_SM_UU) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_SM_COUNTABLY_INCOMPLETE) THEN
  MP_TAC(ISPECL
   [`k:K ring`; `g:beal_rate`; `q:num`; `A:idx->bool`; `J:idx->bool`;
    `sd:beal_cal_sweep_data`; `v:K->bool`; `beal_sm_series (Z:beal_sm)`]
   BEAL_CAL_SWEEP_DATA_NOISE_ESTIMATE_APPLY) THEN
  ASM_REWRITE_TAC[BEAL_SM_SERIES_U] THEN
  DISCH_THEN(X_CHOOSE_THEN `c:real` (X_CHOOSE_THEN `e:real`
    STRIP_ASSUME_TAC)) THEN
  MP_TAC(SPEC_ALL BEAL_CAL_SWEEP_DATA_TAG_ESTIMATE_APPLY) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CHOOSE_THEN STRIP_ASSUME_TAC) THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP (REWRITE_RULE[IMP_CONJ]
   (ISPECL [`beal_sm_series (Z:beal_sm)`; `k:K ring`; `q:num`; `A:idx->bool`;
            `J:idx->bool`; `sd:beal_cal_sweep_data`;
            `beal_cal_sweep_data_tile (k:K ring) v`]
     BEAL_CAL_SWEEP_DATA_TAGS_DITHER))) THEN
  ASM_SIMP_TAC[BEAL_CAL_SWEEP_DATA_TILE] THEN
  DISCH_THEN(fun th -> FIRST_ASSUM(MP_TAC o MATCH_MP th)) THEN
  DISCH_THEN(MP_TAC o SPECL
   [`g:beal_rate`; `c:real`; `e:real`; `beal_rate_r g (&12000)`]) THEN
  ASM_SIMP_TAC[REAL_LE_REFL; BEAL_SM_SERIES_U; GSYM BEAL_CAL_SWEEP_DATA_RAW_READ;
    GSYM BEAL_WP_TEST_READ_ADD; GSYM beal_cal_sweep_data_test] THEN
  DISCH_TAC THEN
  MP_TAC(INST [`beal_cal_sweep_data_p (sd:beal_cal_sweep_data)`,`P:beal_packet`]
    (SPEC_ALL BEAL_PACKET_ENV_FINITE)) THEN
  ANTS_TAC THENL
   [ASM_SMT_TAC[BEAL_CAL_SWEEP_DATA_PACKET]; STRIP_TAC] THEN
  MP_TAC(ISPECL
   [`beal_sm_uu (Z:beal_sm)`;
    `beal_pc_read_cost (beal_sm_series (Z:beal_sm))
       (\z. beal_packet_env A (beal_cal_sweep_data_p sd))
       (beal_wp_test_read (k:K ring) v kappa Z
          (beal_packet_env A (beal_cal_sweep_data_p sd))
          (beal_cal_sweep_data_test k q A sd))`;
    `beal_cal_sweep_data_reward q A J (sd:beal_cal_sweep_data)
       (beal_rate_r g (&12000))`;
    `beal_cal_sweep_data_leaf_cost A (sd:beal_cal_sweep_data) +
     beal_cal_sweep_data_marker_cost q A J sd +
     beal_cal_sweep_data_entropy (k:K ring) q A sd c e +
     beal_cal_sweep_data_padding q A J sd (beal_rate_r g (&12000))`]
   BEAL_CAL_SWEEP_DATA_ST_LE_SUB) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [ASM_SMT_TAC[BEAL_PC_READ_COST_NONNEG; BEAL_SM_SERIES_U; BEAL_WP_TEST_READ;
     BEAL_CAL_SWEEP_DATA_TEST];
    REWRITE_TAC[GSYM BEAL_SM_TEST_PRICE_COST] THEN DISCH_TAC] THEN
  MP_TAC(INST
   [`beal_rate_r g (&12000)`,`H:real`;
    `beal_sm_test_price (k:K ring) v kappa (Z:beal_sm)
       (beal_packet_env A (beal_cal_sweep_data_p sd))
       (beal_cal_sweep_data_test k q A sd)`,`cost:real`]
   (SPEC_ALL BEAL_CAL_SWEEP_DATA_DITHER_TEST_PRICE)) THEN
  ASM_SMT_TAC[beal_cal_sweep_data_error; BEAL_CAL_SWEEP_DATA_VALID_BASE_LE_TOP;
    BEAL_ANGLE_LEAF_LEN_LE; BEAL_ANGLE_POS]);;

(* A bound for every positive temperature holds in the limit (kappa to 0)    *)
let BEAL_CAL_SWEEP_DATA_COLD_LIMIT = prove
 (`!c x f. (!kappa. &0 < kappa ==> c <= x + kappa * f) ==> c <= x`,
  REPEAT STRIP_TAC THEN ASM_CASES_TAC `f <= &0` THENL
   [FIRST_X_ASSUM(MP_TAC o SPEC `&1`) THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  MATCH_MP_TAC(REAL_ARITH `~(&0 < c - x) ==> c <= x`) THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `(c - x) / (&2 * f)`) THEN
  SUBGOAL_THEN `&0 < &2 * f` ASSUME_TAC THENL
   [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  ASM_SIMP_TAC[REAL_LT_DIV] THEN
  SUBGOAL_THEN `(c - x) / (&2 * f) * f = (c - x) / &2` SUBST1_TAC THENL
   [UNDISCH_TAC `&0 < &2 * f` THEN CONV_TAC REAL_FIELD;
    ASM_REAL_ARITH_TAC]);;

let BEAL_CAL_SWEEP_DATA_COLD_BOUND = prove
 (`!(k:K ring) P q A J sd g v.
        beal_wp_system (:B) (:I) k P /\
        beal_cal_sweep_data_noise_estimate (:B) (:beal_sm_iota) k g /\
        beal_cal_sweep_data_tag_estimate (:B) (:I) k g /\
        FINITE A /\ ~(A = {}) /\ FINITE J /\
        beal_cal_sweep_data k q A J sd /\
        beal_cal_sweep_data_valid k q A J sd g /\
        v IN tr_arith_fin_place k /\ beal_cal_sweep_prime_ok k g v /\
        tr_arith_fin_place_abv k v
          (ring_of_int k (number_field_discriminant k)) = &1
        ==> beal_wp_system_c P
              (beal_packet_env A (beal_cal_sweep_data_p sd))
              (beal_cal_sweep_data_test k q A sd) /
            (&q * beal_angle_omega (beal_packet_angle
                                      (beal_cal_sweep_data_p sd)) *
             &(CARD A)) <=
            beal_cal_sweep_data_pred k A J sd + beal_rate_r g (&7500)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_WP_SYSTEM_NUMBER_FIELD) THEN
  MP_TAC(INST [`beal_cal_sweep_data_p (sd:beal_cal_sweep_data)`,`P:beal_packet`]
    (SPEC_ALL BEAL_PACKET_ENV_FINITE)) THEN
  ANTS_TAC THENL
   [ASM_SMT_TAC[BEAL_CAL_SWEEP_DATA_PACKET]; STRIP_TAC] THEN
  SUBGOAL_THEN
   `&0 < &q *
         beal_angle_omega
           (beal_packet_angle (beal_cal_sweep_data_p (sd:beal_cal_sweep_data))) *
         &(CARD(A:idx->bool))`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[REAL_LT_MUL; BEAL_CAL_SWEEP_DATA_VALID_Q_POS;
     BEAL_ANGLE_OMEGA_POS; CARD_EQ_0];
    ALL_TAC] THEN
  ASM_SIMP_TAC[REAL_LE_LDIV_EQ] THEN
  MATCH_MP_TAC BEAL_CAL_SWEEP_DATA_COLD_LIMIT THEN
  EXISTS_TAC
   `beal_wp_test_fee (k:K ring)
      (beal_packet_env A (beal_cal_sweep_data_p sd))
      (beal_cal_sweep_data_test k q A sd) /
    tr_arith_place_weight k (INR v)` THEN
  X_GEN_TAC `kappa:real` THEN DISCH_TAC THEN
  MP_TAC(ISPECL
   [`k:K ring`; `P:beal_wp_system`;
    `beal_packet_env A (beal_cal_sweep_data_p (sd:beal_cal_sweep_data))`;
    `v:K->bool`; `kappa:real`; `beal_cal_sweep_data_test (k:K ring) q A sd`]
   (INST_TYPE [`:B`,`:B`; `:I`,`:I`] BEAL_WP_SYSTEM_PF_SINGLE)) THEN
  ASM_SIMP_TAC[BEAL_CAL_SWEEP_DATA_TEST; BEAL_CAL_SWEEP_DATA_PURE] THEN
  MATCH_MP_TAC(REAL_ARITH `w <= x ==> c - w <= kf ==> c <= x + kf`) THEN
  ASM_SIMP_TAC[GSYM REAL_LE_LDIV_EQ] THEN
  MP_TAC(ISPECL [`k:K ring`; `P:beal_wp_system`; `v:K->bool`; `kappa:real`]
    (INST_TYPE [`:B`,`:B`; `:I`,`:I`] BEAL_WP_SYSTEM_W_TRANSFER)) THEN
  ASM_SIMP_TAC[] THEN
  DISCH_THEN(fun th ->
    BEAL_WP_TRANSFER_PRICE_TAC [beal_wp_test_price_at] th) THENL
   [ASM_SMT_TAC[BEAL_CAL_SWEEP_DATA_WARM_BOUND];
    REWRITE_TAC[BEAL_CAL_SWEEP_DATA_TEST]]);;

(* Reduction of the cold sweep bound to tag and noise estimates              *)
let BEAL_CAL_SWEEP_DATA_SWEEP_UPPER_OF_ESTIMATES = prove
 (`!(k:K ring) P.
        beal_wp_system (:B) (:I) k P /\
        (?g0. !g. beal_rate_le g0 g
                  ==> beal_cal_sweep_data_noise_estimate
                        (:B) (:beal_sm_iota) k g) /\
        (?g0. !g. beal_rate_le g0 g
                  ==> beal_cal_sweep_data_tag_estimate (:B) (:I) k g)
        ==> ?g0. !g. beal_rate_le g0 g
                     ==> beal_cal_sweep_upper k g (beal_wp_system_c P)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_WP_SYSTEM_NUMBER_FIELD) THEN
  DISCH_THEN(MP_TAC o MATCH_MP BEAL_RATE_EVENTUALLY_AND) THEN
  MP_TAC(SPEC_ALL BEAL_CAL_SWEEP_DATA_PRIME_UNRAMIFIED) THEN
  ASM_REWRITE_TAC[IMP_IMP] THEN
  DISCH_THEN(MP_TAC o MATCH_MP BEAL_RATE_EVENTUALLY_AND) THEN
  ASM_SMT_TAC[beal_cal_sweep_upper;
    BEAL_CAL_SWEEP_DATA_COLD_BOUND]);;

type_invention_error := false;;
