(* ========================================================================= *)
(* The bookkeeping of the last step: the change at a small place, the        *)
(* backlog of the old slots, the margin of the recession, the penalty; the   *)
(* error bounds beal_sb_balanced; a settled snapshot beal_sb_settled (ready, *)
(* recorded, good, balanced) and its lower bounds BEAL_SB_SETTLED_FAR_LOWER  *)
(* (large places), BEAL_SB_SETTLED_NEAR_LOWER (small places), which with the *)
(* neutral comparison of the record give BEAL_SB_SETTLED_BOUND:              *)
(*     beal_sb_target_l k s <=                                               *)
(*     beal_sb_target_r k s + beal_sb_scene_penalty k s z * e.               *)
(*                                                                           *)
(*   beal_sb_scene_change k s z v            the change at a small place     *)
(*   beal_sb_backlog s A st                  the backlog: old-slot bill      *)
(*   beal_sb_margin k s A st g               the margin: depth-proportional  *)
(*                                           slack required in recession     *)
(*   beal_sb_scene_penalty k s z             the penalty: final fixed cost   *)
(*                                           of errors, in units of e        *)
(*   beal_sb_balanced k s q A z st g e       bounds on error terms and net   *)
(*                                           ability to pay the backlog      *)
(*   beal_sb_settled k s q A z st g e m C W  a ready, recorded, good and     *)
(*                                           balanced snapshot               *)
(*   BEAL_SB_SCENE_CHARGE_EQ                 the charge by the gain, the     *)
(*                                           loss and the change             *)
(*   BEAL_SB_SETTLED_FAR_LOWER               the lower bound, large places   *)
(*   BEAL_SB_SETTLED_NEAR_LOWER              the lower bound, small places   *)
(*   BEAL_SB_SETTLED_BOUND                   the target inequality           *)
(* Lemmas: BEAL_SB_MARGIN_IDENTITY, BEAL_SB_SETTLED_RECEDE (recede from      *)
(* shallow marker depth to full depth with move taps), _MIXED_LOWER,         *)
(* _NEUTRAL_RHS.                                                             *)
(*                                                                           *)
(* Encoding (that of Beal/beal_spectral_bound_comparison.ml).                *)
(* - beal_sb_balanced and beal_sb_settled are conjunctions of four           *)
(*   conditions each, with one projection per conjunct                       *)
(*   (BEAL_SB_BALANCED_OLD_FEE, _FEE, _LOW, _SOLVENCY;                       *)
(*   BEAL_SB_SETTLED_READY, _RECORD, _GOOD, _BALANCED).                      *)
(* - In the last conjunct of beal_sb_balanced the finite set of primes is    *)
(*   P:num->bool with FINITE P and !p. p IN P ==> prime p; the places over   *)
(*   them are beal_wsum_over_primes k P (Beal/beal_weighted_sum.ml).         *)
(* - Rates: g:beal_rate; its powers here are beal_rate_r g (&40000) and      *)
(*   beal_rate_r g (&500000) (integer arguments).                            *)
(* - The six theorems BEAL_SB_SETTLED_RECEDE, _FAR_LOWER, _MIXED_LOWER,      *)
(*   _NEAR_LOWER, _NEUTRAL_RHS, _BOUND have the hypothesis                   *)
(*   beal_sb_settled k s q A z st g e m C W and with it the typing of its    *)
(*   parameters: the standard hypotheses of a state (beal_spectral_field k,  *)
(*   beal_spectral_input k emb s, FINITE A, beal_cal_state k s q A st) and   *)
(*   the scene beal_sb_scene k s z. (The proofs use number_field k, FINITE A *)
(*   and the scene only.)                                                    *)
(* - BEAL_SB_SETTLED_RECEDE: the test is tt with beal_wp_test k E tt, E the  *)
(*   environment of the packet of the state; anchor, change, l, saving are   *)
(*   real variables.                                                         *)
(* - BEAL_SB_SCENE_CHARGE_EQ holds for all arguments;                        *)
(*   BEAL_SB_MARGIN_IDENTITY has only the hypothesis                         *)
(*   &0 < beal_cal_state_top st.                                             *)
(* Inputs: Beal/beal_spectral_bound_discriminant.ml (beal_sb_charge,         *)
(* beal_sb_target_l, beal_sb_target_r, BEAL_SB_SCENE_SUM_CHARGE,             *)
(* BEAL_SB_READY_TOP_POS; through it                                         *)
(* Beal/beal_spectral_bound_comparison.ml, Beal/beal_spectral_bound_test.ml, *)
(* Beal/beal_spectral_bound_prime_errors.ml, Beal/beal_weighted_sum.ml).     *)
(* The proofs are linear combinations of the conjuncts of beal_sb_record,    *)
(* beal_sb_ready, beal_sb_scene (Beal/beal_spectral_bound_comparison.ml),    *)
(* beal_cal_state_good (Beal/beal_calibration_calibrated.ml) and             *)
(* beal_sb_balanced: the target inequality follows from them.                *)
(* Arithmetic priority: real. Natural-number binders (q, m) annotated.       *)
(* ========================================================================= *)

type_invention_error := false;;
needs "Beal/pbeal_prelude.ml";;
needs "Beal/beal_prelude.ml";;
needs "Beal/beal_spectral_bound_discriminant.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* The change at a small place, the backlog, the margin, the penalty.        *)
(* ------------------------------------------------------------------------- *)

let beal_sb_scene_change = new_definition
 `beal_sb_scene_change (k:complex ring) (s:beal_input) (z:beal_sb_scene)
                       (v:complex->bool) =
    &(extension_degree (subfield_generated k {},k) I) *
    (&2 * beal_band_len (beal_spectral_input_band s) * beal_sb_scene_t z +
     beal_spectral_flag_w (beal_spectral_input_flag s v) *
     beal_spectral_input_s k s v)`;;

(* The charge by the gain, the loss and the change (for all arguments) *)
let BEAL_SB_SCENE_CHARGE_EQ = prove
 (`!k s z v.
        beal_sb_charge k s v =
        beal_sb_scene_gain k s z v + &4 * beal_sb_scene_loss z v -
        beal_sb_scene_change k s z v`,
  ASM_SMT_TAC[beal_sb_charge; beal_sb_summand; beal_sb_scene_gain;
    beal_sb_scene_change]);;

(* The backlog: old-slot bill *)
let beal_sb_backlog = new_definition
 `beal_sb_backlog (s:beal_input) (A:idx->bool) (st:beal_cal_state) =
    &4 * beal_band_width (beal_spectral_input_band s) *
    beal_band_len (beal_spectral_input_band s) * beal_cal_state_h A st`;;

(* The margin: depth-proportional slack required in recession *)
let beal_sb_margin = new_definition
 `beal_sb_margin (k:complex ring) (s:beal_input) (A:idx->bool)
                 (st:beal_cal_state) (g:beal_rate) =
    &6 * beal_angle_eta (beal_packet_angle (beal_cal_state_p st)) *
    (&(CARD (beal_cal_letter (beal_spectral_input_m s))) *
     beal_cal_state_h A st +
     &(extension_degree (subfield_generated k {},k) I)) +
    beal_rate_r g (&40000) / beal_cal_state_top st`;;

(* The penalty: final fixed cost of errors, in units of e *)
let beal_sb_scene_penalty = new_definition
 `beal_sb_scene_penalty (k:complex ring) (s:beal_input) (z:beal_sb_scene) =
    (&2 + &4 * &(extension_degree (subfield_generated k {},k) I) *
          beal_band_width (beal_spectral_input_band s)) + &1 +
    sum (beal_sb_scene_small z)
        (\v. &3 * tr_arith_place_weight k (INR v) + &1)`;;

(* ------------------------------------------------------------------------- *)
(* beal_sb_balanced: bounds on error terms and net ability to pay the        *)
(* backlog.                                                                  *)
(* ------------------------------------------------------------------------- *)

let beal_sb_balanced = new_definition
 `beal_sb_balanced (k:complex ring) (s:beal_input) (q:num) (A:idx->bool)
                   (z:beal_sb_scene) (st:beal_cal_state) (g:beal_rate)
                   (e:real) <=>
    beal_cal_state_kappa st *
    beal_wp_test_fee k
      (beal_packet_env (beal_cal_state_ix s A) (beal_cal_state_p st))
      (beal_cal_state_old_marks k s q A st) /
    beal_cal_state_denom q A st <= e /\
    beal_cal_state_kappa st *
    beal_wp_test_fee k
      (beal_packet_env (beal_cal_state_ix s A) (beal_cal_state_p st))
      (beal_cal_state_marks k s q A st) /
    beal_cal_state_denom q A st <=
    &4 * &(extension_degree (subfield_generated k {},k) I) *
    beal_band_width (beal_spectral_input_band s) *
    (beal_cal_state_width k q A st +
     (beal_log_root_disc k / &2 +
      beal_spectral_theta (beal_spectral_input_band s) + e)) + e /\
    (!v. v IN tr_arith_fin_place k /\ v IN beal_sb_scene_small z
         ==> beal_sb_margin k s A st g * beal_sb_scene_low z -
             (beal_sb_scene_low z / beal_cal_state_top st) *
             (beal_sb_scene_change k s z v + e) <= e) /\
    (?P. FINITE P /\ (!p. p IN P ==> prime p) /\
         DISJOINT (beal_sb_scene_small z) (beal_wsum_over_primes k P) /\
         beal_sb_backlog s A st - e <=
         sum P (\p. beal_cal_state_rebate s A st p -
                    beal_sb_margin k s A st g *
                    beal_sb_echo_depth (beal_spectral_input_band s) p))`;;

let BEAL_SB_BALANCED_OLD_FEE = prove
 (`!k s (q:num) A z st g e.
        beal_sb_balanced k s q A z st g e
        ==> beal_cal_state_kappa st *
            beal_wp_test_fee k
              (beal_packet_env (beal_cal_state_ix s A) (beal_cal_state_p st))
              (beal_cal_state_old_marks k s q A st) /
            beal_cal_state_denom q A st <= e`,
  ASM_SMT_TAC[beal_sb_balanced]);;

let BEAL_SB_BALANCED_FEE = prove
 (`!k s (q:num) A z st g e.
        beal_sb_balanced k s q A z st g e
        ==> beal_cal_state_kappa st *
            beal_wp_test_fee k
              (beal_packet_env (beal_cal_state_ix s A) (beal_cal_state_p st))
              (beal_cal_state_marks k s q A st) /
            beal_cal_state_denom q A st <=
            &4 * &(extension_degree (subfield_generated k {},k) I) *
            beal_band_width (beal_spectral_input_band s) *
            (beal_cal_state_width k q A st +
             (beal_log_root_disc k / &2 +
              beal_spectral_theta (beal_spectral_input_band s) + e)) + e`,
  ASM_SMT_TAC[beal_sb_balanced]);;

let BEAL_SB_BALANCED_LOW = prove
 (`!k s (q:num) A z st g e.
        beal_sb_balanced k s q A z st g e
        ==> (!v. v IN tr_arith_fin_place k /\ v IN beal_sb_scene_small z
                 ==> beal_sb_margin k s A st g * beal_sb_scene_low z -
                     (beal_sb_scene_low z / beal_cal_state_top st) *
                     (beal_sb_scene_change k s z v + e) <= e)`,
  ASM_SMT_TAC[beal_sb_balanced]);;

let BEAL_SB_BALANCED_SOLVENCY = prove
 (`!k s (q:num) A z st g e.
        beal_sb_balanced k s q A z st g e
        ==> (?P. FINITE P /\ (!p. p IN P ==> prime p) /\
                 DISJOINT (beal_sb_scene_small z) (beal_wsum_over_primes k P) /\
                 beal_sb_backlog s A st - e <=
                 sum P (\p. beal_cal_state_rebate s A st p -
                            beal_sb_margin k s A st g *
                            beal_sb_echo_depth (beal_spectral_input_band s) p))`,
  ASM_SMT_TAC[beal_sb_balanced]);;

(* ------------------------------------------------------------------------- *)
(* beal_sb_settled: a ready, recorded, good and balanced snapshot.           *)
(* ------------------------------------------------------------------------- *)

let beal_sb_settled = new_definition
 `beal_sb_settled (k:complex ring) (s:beal_input) (q:num) (A:idx->bool)
                  (z:beal_sb_scene) (st:beal_cal_state) (g:beal_rate)
                  (e:real) (m:num)
                  (C:beal_env->((complex)beal_wp_cmd#real->num)->real)
                  (W:(complex->bool)->beal_env->
                     ((complex)beal_wp_cmd#real->num)->real) <=>
    beal_sb_ready s q A z st m (beal_rate_r g (&500000)) /\
    beal_sb_record k s q A z st m (beal_rate_r g (&500000)) C W /\
    beal_cal_state_good k s q A st C (beal_sb_scene_u z) (beal_sb_scene_t z)
                        (beal_sb_scene_small z) g e m /\
    beal_sb_balanced k s q A z st g e`;;

let BEAL_SB_SETTLED_READY = prove
 (`!k s (q:num) A z st g e (m:num) C W.
        beal_sb_settled k s q A z st g e m C W
        ==> beal_sb_ready s q A z st m (beal_rate_r g (&500000))`,
  ASM_SIMP_TAC[beal_sb_settled]);;

let BEAL_SB_SETTLED_RECORD = prove
 (`!k s (q:num) A z st g e (m:num) C W.
        beal_sb_settled k s q A z st g e m C W
        ==> beal_sb_record k s q A z st m (beal_rate_r g (&500000)) C W`,
  ASM_SIMP_TAC[beal_sb_settled]);;

let BEAL_SB_SETTLED_GOOD = prove
 (`!k s (q:num) A z st g e (m:num) C W.
        beal_sb_settled k s q A z st g e m C W
        ==> beal_cal_state_good k s q A st C (beal_sb_scene_u z) (beal_sb_scene_t z)
                                (beal_sb_scene_small z) g e m`,
  ASM_SIMP_TAC[beal_sb_settled]);;

let BEAL_SB_SETTLED_BALANCED = prove
 (`!k s (q:num) A z st g e (m:num) C W.
        beal_sb_settled k s q A z st g e m C W
        ==> beal_sb_balanced k s q A z st g e`,
  ASM_SIMP_TAC[beal_sb_settled]);;

(* ------------------------------------------------------------------------- *)
(* The lower bounds of a settled snapshot and the target inequality.         *)
(* ------------------------------------------------------------------------- *)

let BEAL_SB_MARGIN_IDENTITY = prove
 (`!k s A st g l.
        &0 < beal_cal_state_top st
        ==> beal_sb_margin k s A st g * l =
            beal_sb_cap_at k s A st l +
            l / beal_cal_state_top st *
            (beal_rate_r g (&40000) - beal_cal_state_budget k s A st)`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[beal_sb_margin; beal_sb_cap_at; beal_cal_state_budget] THEN
  CONV_TAC REAL_FIELD);;

(* Recede from shallow marker depth to full depth with move taps *)
let BEAL_SB_SETTLED_RECEDE = prove
 (`!k emb s (q:num) A z st g e (m:num) C W v tt anchor change l saving.
        beal_spectral_field k /\ beal_spectral_input k emb s /\
        FINITE A /\ beal_cal_state k s q A st /\
        beal_sb_scene k s z /\
        beal_sb_settled k s q A z st g e m C W /\
        v IN tr_arith_fin_place k /\
        beal_wp_test k
          (beal_packet_env (beal_cal_state_ix s A) (beal_cal_state_p st))
          tt /\
        beal_wp_test_taps tt /\
        beal_cal_state_cost s q A st C
          (beal_wp_test_add (beal_cal_state_marks k s q A st) tt) <=
        anchor + change /\
        beal_cal_state_cost s q A st C tt <=
        anchor - beal_cal_state_budget k s A st + beal_rate_r g (&40000) /\
        &0 <= l /\ l <= beal_cal_state_top st /\
        beal_cal_state_cost s q A st (W v) (beal_sb_shallow k s q A st l) <=
        beal_sb_cap_at k s A st l - saving
        ==> saving - change -
            (beal_sb_margin k s A st g * l -
             l / beal_cal_state_top st * change) <=
            anchor -
            beal_cal_state_cost s q A st (W v)
              (beal_wp_test_add (beal_cal_state_marks k s q A st) tt)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_SB_SETTLED_READY) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_SB_SETTLED_RECORD) THEN
  FIRST_ASSUM(MP_TAC o
    SPECL [`v:complex->bool`; `tt:(complex)beal_wp_cmd#real->num`] o
    MATCH_MP BEAL_SB_RECORD_RECESSION) THEN
  ASM_SIMP_TAC[] THEN DISCH_THEN(MP_TAC o SPEC `l:real`) THEN
  ASM_SIMP_TAC[BEAL_SB_MARGIN_IDENTITY; BEAL_SB_READY_TOP_POS] THEN
  SUBGOAL_THEN
   `&0 <= l / beal_cal_state_top st /\ &0 <= &1 - l / beal_cal_state_top st`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[REAL_LE_DIV; REAL_SUB_LE; REAL_LE_LDIV_EQ; BEAL_SB_READY_TOP_POS];
    ALL_TAC] THEN
  ASM_SMT_TAC[REAL_LE_LMUL]);;

let BEAL_SB_SETTLED_FAR_LOWER = prove
 (`!k emb s (q:num) A z st g e (m:num) C W v.
        beal_spectral_field k /\ beal_spectral_input k emb s /\
        FINITE A /\ beal_cal_state k s q A st /\
        beal_sb_scene k s z /\
        beal_sb_settled k s q A z st g e m C W /\
        v IN tr_arith_fin_place k /\ ~(v IN beal_sb_scene_small z)
        ==> beal_cal_state_rebate s A st (tr_arith_fin_place_res_prime k v) -
            beal_sb_margin k s A st g *
            beal_sb_echo_depth (beal_spectral_input_band s)
                               (tr_arith_fin_place_res_prime k v) <=
            beal_cal_state_cost s q A st C
              (beal_cal_state_pure_test k s q A st
                 (beal_sb_scene_u z) (beal_sb_scene_t z)) -
            beal_cal_state_cost s q A st (W v)
              (beal_cal_state_pure_test k s q A st
                 (beal_sb_scene_u z) (beal_sb_scene_t z))`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_SPECTRAL_FIELD_NUMBER_FIELD) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_SB_SETTLED_READY) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_SB_SETTLED_RECORD) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_SB_SETTLED_GOOD) THEN
  MP_TAC(INST
   [`beal_cal_state_taps k s q A st
       (beal_cal_act_pure k s (beal_sb_scene_u z) (beal_sb_scene_t z))`,
    `tt:(complex)beal_wp_cmd#real->num`;
    `beal_cal_state_cost s q A st C
       (beal_cal_state_pure_test k s q A st
          (beal_sb_scene_u z) (beal_sb_scene_t z))`,`anchor:real`;
    `&0`,`change:real`;
    `beal_sb_echo_depth (beal_spectral_input_band s)
       (tr_arith_fin_place_res_prime (k:complex ring) v)`,`l:real`;
    `beal_cal_state_rebate s A st
       (tr_arith_fin_place_res_prime (k:complex ring) v)`,`saving:real`]
   (SPEC_ALL BEAL_SB_SETTLED_RECEDE)) THEN
  ASM_SIMP_TAC[GSYM beal_cal_state_pure_test; BEAL_CAL_STATE_TAPS; REAL_ADD_RID;
    REAL_LE_REFL; REAL_MUL_RZERO; REAL_SUB_RZERO] THEN
  ASM_SMT_TAC[BEAL_CAL_STATE_TAPS_TAPS; BEAL_SB_ECHO_DEPTH_POS;
    BEAL_CAL_STATE_GOOD_PURE_BARE; BEAL_SB_READY_FAR_LE; BEAL_SB_ECHO_DEPTH_LE;
    BEAL_SB_RECORD_FAR; TR_ARITH_FIN_PLACE_RES_PRIME]);;

let BEAL_SB_SETTLED_MIXED_LOWER = prove
 (`!k emb s (q:num) A z st g e (m:num) C W v.
        beal_spectral_field k /\ beal_spectral_input k emb s /\
        FINITE A /\ beal_cal_state k s q A st /\
        beal_sb_scene k s z /\
        beal_sb_settled k s q A z st g e m C W /\
        v IN tr_arith_fin_place k /\ v IN beal_sb_scene_small z
        ==> &4 * beal_sb_scene_loss z v - beal_sb_scene_change k s z v -
            &2 * e <=
            beal_cal_state_cost s q A st C
              (beal_cal_state_pure_test k s q A st
                 (beal_sb_scene_u z) (beal_sb_scene_t z)) -
            beal_cal_state_cost s q A st (W v)
              (beal_cal_state_mix_test k s q A st
                 (beal_sb_scene_u z) (beal_sb_scene_t z) v)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_SB_SETTLED_READY) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_SB_SETTLED_RECORD) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_SB_SETTLED_GOOD) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_SB_SETTLED_BALANCED) THEN
  MP_TAC(INST
   [`beal_cal_state_taps k s q A st
       (beal_cal_act_mix k s (beal_sb_scene_u z) (beal_sb_scene_t z) v)`,
    `tt:(complex)beal_wp_cmd#real->num`;
    `beal_cal_state_cost s q A st C
       (beal_cal_state_pure_test k s q A st
          (beal_sb_scene_u z) (beal_sb_scene_t z))`,`anchor:real`;
    `beal_sb_scene_change k s z v + e`,`change:real`;
    `beal_sb_scene_low z`,`l:real`;
    `&4 * beal_sb_scene_loss z v`,`saving:real`]
   (SPEC_ALL BEAL_SB_SETTLED_RECEDE)) THEN
  ASM_REWRITE_TAC[GSYM beal_cal_state_mix_test; BEAL_CAL_STATE_TAPS] THEN
  ASM_SMT_TAC[BEAL_CAL_STATE_TAPS_TAPS; BEAL_CAL_STATE_GOOD_MIXED;
    beal_sb_scene_change; BEAL_CAL_STATE_GOOD_MIXED_BARE; BEAL_SB_SCENE_LOW_POS;
    BEAL_SB_READY_LOW_LE; BEAL_SB_RECORD_NEAR; BEAL_SB_BALANCED_LOW]);;

let BEAL_SB_SETTLED_NEAR_LOWER = prove
 (`!k emb s (q:num) A z st g e (m:num) C W v.
        beal_spectral_field k /\ beal_spectral_input k emb s /\
        FINITE A /\ beal_cal_state k s q A st /\
        beal_sb_scene k s z /\
        beal_sb_settled k s q A z st g e m C W /\
        v IN tr_arith_fin_place k /\ v IN beal_sb_scene_small z
        ==> tr_arith_place_weight k (INR v) * beal_sb_charge k s v -
            (&3 * tr_arith_place_weight k (INR v) + &1) * e <=
            tr_arith_place_weight k (INR v) *
            (beal_cal_state_cost s q A st C
               (beal_cal_state_pure_test k s q A st
                  (beal_sb_scene_u z) (beal_sb_scene_t z)) -
             beal_cal_state_cost s q A st (W v)
               (beal_cal_state_flag_test k s q A st
                  (beal_sb_scene_u z) (beal_sb_scene_t z) v))`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_SB_SETTLED_RECORD) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_SB_SETTLED_GOOD) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_SB_SETTLED_BALANCED) THEN
  MP_TAC(SPEC_ALL BEAL_SB_SETTLED_MIXED_LOWER) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP BEAL_CAL_STATE_GOOD_SHARP) THEN
  REWRITE_TAC[GSYM beal_cal_state_archive;
              GSYM beal_cal_state_archive_plus] THEN
  DISCH_TAC THEN
  FIRST_ASSUM(MP_TAC o SPEC `v:complex->bool` o
    MATCH_MP BEAL_SB_RECORD_ARCHIVE_PLUS) THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP BEAL_SB_BALANCED_OLD_FEE) THEN
  FIRST_ASSUM(MP_TAC o SPEC `v:complex->bool` o
    MATCH_MP BEAL_SB_RECORD_ARCHIVE) THEN
  FIRST_ASSUM(MP_TAC o SPEC `v:complex->bool` o
    MATCH_MP BEAL_SB_RECORD_EXCHANGE) THEN
  ASM_REWRITE_TAC[] THEN REPEAT DISCH_TAC THEN
  REWRITE_TAC[BEAL_SB_SCENE_CHARGE_EQ] THEN
  SUBGOAL_THEN `&0 <= tr_arith_place_weight (k:complex ring) (INR v)`
  ASSUME_TAC THENL
   [SIMP_TAC[tr_arith_place_weight; REAL_LE_DIV; REAL_POS]; ALL_TAC] THEN
  ASM_SMT_TAC[REAL_LE_LMUL]);;

let BEAL_SB_SETTLED_NEUTRAL_RHS = prove
 (`!k emb s (q:num) A z st g e (m:num) C W.
        beal_spectral_field k /\ beal_spectral_input k emb s /\
        FINITE A /\ beal_cal_state k s q A st /\
        beal_sb_scene k s z /\
        beal_sb_settled k s q A z st g e m C W
        ==> beal_cal_state_cost s q A st C
              (beal_cal_state_pure_test k s q A st (beal_sb_scene_u z)
                 (beal_sb_scene_t z -
                  beal_band_width (beal_spectral_input_band s))) -
            beal_cal_state_cost s q A st C
              (beal_cal_state_pure_test k s q A st
                 (beal_sb_scene_u z) (beal_sb_scene_t z)) +
            beal_cal_state_kappa st *
            beal_wp_test_fee k
              (beal_packet_env (beal_cal_state_ix s A) (beal_cal_state_p st))
              (beal_cal_state_marks k s q A st) /
            beal_cal_state_denom q A st <=
            beal_sb_target_r k s + beal_sb_backlog s A st +
            (&2 + &4 * &(extension_degree (subfield_generated k {},k) I) *
                  beal_band_width (beal_spectral_input_band s)) * e`,
  ASM_SMT_TAC[BEAL_SB_SETTLED_GOOD; BEAL_SB_SETTLED_BALANCED;
    BEAL_CAL_STATE_GOOD_PURE; BEAL_SB_BALANCED_FEE; beal_cal_state_b;
    beal_sb_target_r; beal_sb_backlog]);;

let BEAL_SB_SETTLED_BOUND = prove
 (`!k emb s (q:num) A z st g e (m:num) C W.
        beal_spectral_field k /\ beal_spectral_input k emb s /\
        FINITE A /\ beal_cal_state k s q A st /\
        beal_sb_scene k s z /\
        beal_sb_settled k s q A z st g e m C W
        ==> beal_sb_target_l k s <=
            beal_sb_target_r k s + beal_sb_scene_penalty k s z * e`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_SPECTRAL_FIELD_NUMBER_FIELD) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_SB_SETTLED_RECORD) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_SB_SETTLED_BALANCED) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_SB_SCENE_SMALL_FINITE) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_SB_SCENE_SMALL_SUBSET) THEN
  FIRST_ASSUM(X_CHOOSE_THEN `P:num->bool` STRIP_ASSUME_TAC o
    MATCH_MP BEAL_SB_BALANCED_SOLVENCY) THEN
  SUBGOAL_THEN
   `beal_sb_target_l k s -
    sum (beal_sb_scene_small z)
        (\v. &3 * tr_arith_place_weight k (INR v) + &1) * e <=
    sum (beal_sb_scene_small z)
        (\v. tr_arith_place_weight k (INR v) *
             (beal_cal_state_cost s q A st C
                (beal_cal_state_pure_test k s q A st
                   (beal_sb_scene_u z) (beal_sb_scene_t z)) -
              beal_cal_state_cost s q A st (W v)
                (beal_cal_state_flag_test k s q A st
                   (beal_sb_scene_u z) (beal_sb_scene_t z) v)))`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[BEAL_SB_SCENE_SUM_CHARGE; SUM_RMUL; SUM_SUB; SUM_LE;
     BEAL_SB_SETTLED_NEAR_LOWER];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `beal_sb_backlog s A st - e <=
    sum (beal_wsum_over_primes k P)
        (\v. tr_arith_place_weight k (INR v) *
             (beal_cal_state_cost s q A st C
                (beal_cal_state_pure_test k s q A st
                   (beal_sb_scene_u z) (beal_sb_scene_t z)) -
              beal_cal_state_cost s q A st (W v)
                (beal_cal_state_pure_test k s q A st
                   (beal_sb_scene_u z) (beal_sb_scene_t z))))`
  ASSUME_TAC THENL
   [FIRST_X_ASSUM(MATCH_MP_TAC o MATCH_MP (REAL_ARITH
     `(a:real) <= b ==> b <= c ==> a <= c`)) THEN
    MP_TAC(ISPECL
     [`k:complex ring`; `P:num->bool`;
      `\p. beal_cal_state_rebate s A st p -
           beal_sb_margin k s A st g *
           beal_sb_echo_depth (beal_spectral_input_band s) p`]
     BEAL_WSUM_SUM_OVER_PRIMES) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    MATCH_MP_TAC SUM_LE THEN ASM_SIMP_TAC[BEAL_WSUM_OVER_PRIMES] THEN
    X_GEN_TAC `v:complex->bool` THEN
    DISCH_TAC THEN
    FIRST_ASSUM(STRIP_ASSUME_TAC o
      GEN_REWRITE_RULE I [BEAL_WSUM_MEM_OVER_PRIMES]) THEN
    MATCH_MP_TAC REAL_LE_LMUL THEN CONJ_TAC THENL
     [SIMP_TAC[tr_arith_place_weight; REAL_LE_DIV; REAL_POS]; ALL_TAC] THEN
    MP_TAC(SPEC_ALL BEAL_SB_SETTLED_FAR_LOWER) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN ASM SET_TAC[];
    ALL_TAC] THEN
  ASM_SMT_TAC[BEAL_SB_RECORD_NEUTRAL; BEAL_WSUM_OVER_PRIMES;
    BEAL_SB_SETTLED_NEUTRAL_RHS; beal_sb_scene_penalty]);;

type_invention_error := false;;
