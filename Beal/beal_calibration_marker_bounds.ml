(* ========================================================================= *)
(* Monotonicity of the window fee function psi on (0,1)                      *)
(* (BEAL_WP_PSI_MONO_IOO; for two bands BEAL_WP_PSI_LE_OF_LEN); theta of a   *)
(* band through psi (BEAL_SPECTRAL_THETA_EQ_PSI); crude bounds for the width *)
(* of the leaf band of an angle (BEAL_ANGLE_LEAF_WIDTH_CRUDE,                *)
(* _LEAF_WIDTH_SUB); the bounds for the fees of the old and of the new       *)
(* markers of a regular state (BEAL_CAL_STATE_REGULAR_FEE_MARKER for one     *)
(* marker, _REGULAR_FEE_OLD_LE, _REGULAR_FEE_NEW_LE).                        *)
(*                                                                           *)
(* Encoding (see Beal/beal_calibration_state.ml).                            *)
(* - Monotone on (0,1) is written out: for x <= y in the open interval,      *)
(*   psi x <= psi y. psi is beal_wp_psi (defined with lib_rlog), theta is    *)
(*   beal_spectral_theta.                                                    *)
(* - The fee of a test tt on the environment of the state is                 *)
(*   beal_wp_test_fee k (beal_packet_env (beal_cal_state_ix s A)             *)
(*   (beal_cal_state_p st)) tt; the log root discriminant of the field is    *)
(*   beal_log_root_disc k (Beal/beal_lib_log_root_disc.ml); the number of    *)
(*   the letters is CARD (beal_cal_letter ..); the degree of the field is    *)
(*   extension_degree (subfield_generated k {},k) I; that it is Galois (a    *)
(*   hypothesis of BEAL_CAL_STATE_REGULAR_FEE_NEW_LE) is                     *)
(*   galois_extension (subfield_generated k {},k) I (Beal/beal_spectral.ml); *)
(*   that A is not empty is ~(A = {}).                                       *)
(* - An index i (an element of A with a letter) is a code                    *)
(*   i IN beal_cal_state_ix s A; a slot z is a pair with                     *)
(*   beal_packet_slot k z.                                                   *)
(* The five statements about psi, theta and the leaf band have no field and  *)
(* no state.                                                                 *)
(* Inputs: Beal/beal_calibration_state_bounds.ml (and through it the packet  *)
(* laws: BEAL_PACKET_FEE_MARKER_LE, BEAL_ANGLE_LEAF_LEN_GE, _LEAF_SCALE).    *)
(* Lemmas used in the proofs: BEAL_WP_PSI (the formula on (0,1)), the sign   *)
(* of the derivative for the monotonicity (the derivative is                 *)
(* --log x / (&1 - x) pow 2 / &2, nonnegative on (0,1):                      *)
(* HAS_REAL_DERIVATIVE_INCREASING_IMP of Multivariate/realanalysis.ml),      *)
(* BEAL_BAND_EXP_LEN, BEAL_BAND_POS, _LT, _HI_POS, BEAL_ANGLE_LEAF_LO, _HI,  *)
(* BEAL_ANGLE_SMALL, _POS, BEAL_PACKET_FEE_MARKER_LE,                        *)
(* BEAL_CAL_STATE_OLD_MARKS_EQ_SUM, BEAL_CAL_STATE_NEW_MARKS_EQ_SUM,         *)
(* BEAL_CAL_STATE_SUM_EQ_DENOM, BEAL_WP_TEST_FEE_SUM, _FEE_BIND, the         *)
(* cardinal of the Galois group of a Galois extension                        *)
(* (GALOIS_EXTENSION_EQ_CARD), BEAL_BAND_LEN_SCALE, BEAL_BAND_WIDTH_SCALE,   *)
(* and BEAL_CAL_MULTISET_SUM_LE of this file (the sum of a real function     *)
(* over a multiset is at most its cardinal times a bound on the support).    *)
(* Arithmetic priority: real.                                                *)
(* ========================================================================= *)

type_invention_error := false;;
needs "Beal/pbeal_prelude.ml";;
needs "Beal/beal_prelude.ml";;
needs "Beal/beal_calibration_state_bounds.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* psi, theta and the leaf band of an angle.                                 *)
(* ------------------------------------------------------------------------- *)

let BEAL_WP_PSI_MONO_IOO = prove
 (`!x y. &0 < x /\ x < &1 /\ &0 < y /\ y < &1 /\ x <= y
         ==> beal_wp_psi x <= beal_wp_psi y`,
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[BEAL_WP_PSI] THEN
  MP_TAC(ISPECL
   [`\z. (&1 - euler_mascheroni - log(&1 - z) - z * log z / (&1 - z)) / &2`;
    `\z. --log z / (&1 - z) pow 2 / &2`; `real_interval(&0,&1)`;
    `x:real`; `y:real`] HAS_REAL_DERIVATIVE_INCREASING_IMP) THEN
  REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
  ASM_REWRITE_TAC[IS_REALINTERVAL_INTERVAL; IN_REAL_INTERVAL] THEN
  CONJ_TAC THENL
   [X_GEN_TAC `z:real` THEN STRIP_TAC THEN
    MATCH_MP_TAC HAS_REAL_DERIVATIVE_ATREAL_WITHIN THEN REAL_DIFF_TAC THEN
    CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    UNDISCH_TAC `&0 < z` THEN UNDISCH_TAC `z < &1` THEN
    CONV_TAC REAL_FIELD;
    ASM_SMT_TAC[real_div; REAL_LE_MUL; REAL_NEG_GE0; LOG_MONO_LE_IMP; LOG_1;
      REAL_LE_INV_EQ; REAL_LE_POW_2]]);;

let BEAL_SPECTRAL_THETA_EQ_PSI = prove
 (`!D. beal_spectral_theta D =
       beal_wp_psi (beal_band_lo D / beal_band_hi D) -
       log (&2 * pi * exp (&1)) / &2`,
  GEN_TAC THEN
  MP_TAC(SPEC `D:beal_band` BEAL_BAND_POS) THEN
  MP_TAC(SPEC `D:beal_band` BEAL_BAND_LT) THEN
  ABBREV_TAC `lo = beal_band_lo D` THEN ABBREV_TAC `hi = beal_band_hi D` THEN
  REPEAT DISCH_TAC THEN
  SUBGOAL_THEN `&0 < hi /\ &0 < hi - lo` STRIP_ASSUME_TAC THENL
   [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `&0 < lo / hi /\ lo / hi < &1` STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[REAL_LT_DIV; REAL_LT_LDIV_EQ] THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  ASM_SIMP_TAC[BEAL_WP_PSI; beal_spectral_theta] THEN
  SUBGOAL_THEN
   `hi / lo - &1 = (hi - lo) / lo /\ &1 - lo / hi = (hi - lo) / hi`
   (CONJUNCTS_THEN SUBST1_TAC) THENL
   [UNDISCH_TAC `&0 < lo` THEN UNDISCH_TAC `&0 < hi` THEN
    CONV_TAC REAL_FIELD;
    ALL_TAC] THEN
  ASM_SIMP_TAC[LOG_DIV] THEN
  UNDISCH_TAC `&0 < lo` THEN UNDISCH_TAC `&0 < hi` THEN
  UNDISCH_TAC `&0 < hi - lo` THEN CONV_TAC REAL_FIELD);;

let BEAL_WP_PSI_LE_OF_LEN = prove
 (`!D E. beal_band_len D <= beal_band_len E
         ==> beal_wp_psi (beal_band_lo E / beal_band_hi E) <=
             beal_wp_psi (beal_band_lo D / beal_band_hi D)`,
  ASM_SMT_TAC[REAL_LT_DIV; BEAL_BAND_POS; REAL_LT_LDIV_EQ;
    BEAL_BAND_LT; BEAL_WP_PSI_MONO_IOO; REAL_EXP_MONO_LE;
    BEAL_BAND_EXP_LEN; REAL_INV_DIV; REAL_LE_INV2]);;

let BEAL_ANGLE_LEAF_WIDTH_CRUDE = prove
 (`!g D. beal_band_width (beal_angle_leaf g D) <= &3 / beal_band_lo D`,
  REPEAT GEN_TAC THEN
  MP_TAC(SPEC_ALL BEAL_ANGLE_SMALL) THEN
  MP_TAC(SPEC `D:beal_band` BEAL_BAND_POS) THEN
  MP_TAC(SPEC `beal_angle_leaf g D` BEAL_BAND_HI_POS) THEN
  REWRITE_TAC[beal_band_width; BEAL_ANGLE_LEAF_LO] THEN
  ABBREV_TAC `h = beal_band_hi (beal_angle_leaf g D)` THEN
  ABBREV_TAC `lo = beal_band_lo D` THEN
  ABBREV_TAC `eta = beal_angle_eta g` THEN REPEAT DISCH_TAC THEN
  TRANS_TAC REAL_LE_TRANS `&1 / ((&1 - eta) / &2 * lo)` THEN CONJ_TAC THENL
   [MATCH_MP_TAC(REAL_ARITH `&0 <= y ==> x - y <= x`) THEN
    ASM_SIMP_TAC[REAL_LE_DIV; REAL_POS; REAL_LT_IMP_LE];
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 < (&1 - eta) / &2 * lo` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_LT_MUL THEN ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  ASM_SIMP_TAC[REAL_LE_LDIV_EQ; REAL_ARITH `&3 / lo * (&1 - eta) / &2 * lo = (lo /
    lo) * (&3 * (&1 - eta) / &2)`; REAL_DIV_REFL; REAL_LT_IMP_NZ] THEN
  ASM_REAL_ARITH_TAC);;

let BEAL_ANGLE_LEAF_WIDTH_SUB = prove
 (`!g D. &0 <= beal_band_width (beal_angle_leaf g D) -
               &2 * beal_band_width D /\
         beal_band_width (beal_angle_leaf g D) - &2 * beal_band_width D <=
         &6 * beal_angle_eta g / beal_band_lo D`,
  REPEAT GEN_TAC THEN
  MP_TAC(SPEC_ALL BEAL_ANGLE_SMALL) THEN
  MP_TAC(SPEC_ALL BEAL_ANGLE_POS) THEN
  MP_TAC(SPEC `D:beal_band` BEAL_BAND_POS) THEN
  MP_TAC(SPEC `D:beal_band` BEAL_BAND_LT) THEN
  REWRITE_TAC[beal_band_width; BEAL_ANGLE_LEAF_LO; BEAL_ANGLE_LEAF_HI] THEN
  ABBREV_TAC `lo = beal_band_lo D` THEN
  ABBREV_TAC `hi = beal_band_hi D` THEN
  ABBREV_TAC `eta = beal_angle_eta g` THEN REPEAT DISCH_TAC THEN
  SUBGOAL_THEN `&0 < hi /\ &0 < &1 - eta /\ &0 < &1 + eta`
  STRIP_ASSUME_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN
   `&1 / ((&1 - eta) / &2 * lo) - &1 / ((&1 + eta) / &2 * hi) -
    &2 * (&1 / lo - &1 / hi) =
    &2 * eta * inv(&1 - eta) * inv lo + &2 * eta * inv(&1 + eta) * inv hi`
  SUBST1_TAC THENL
   [UNDISCH_TAC `&0 < lo` THEN UNDISCH_TAC `&0 < hi` THEN
    UNDISCH_TAC `&0 < &1 - eta` THEN UNDISCH_TAC `&0 < &1 + eta` THEN
    CONV_TAC REAL_FIELD;
    ALL_TAC] THEN
  REWRITE_TAC[real_div] THEN
  SUBGOAL_THEN
   `&0 < inv hi /\ inv hi < inv lo /\ &0 < inv(&1 - eta) /\
    inv(&1 - eta) <= &10 / &9 /\ &0 < inv(&1 + eta) /\ inv(&1 + eta) <= &1`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[REAL_LT_INV_EQ; REAL_LT_INV2] THEN CONJ_TAC THENL
     [GEN_REWRITE_TAC RAND_CONV [GSYM REAL_INV_DIV] THEN
      MATCH_MP_TAC REAL_LE_INV2 THEN ASM_REAL_ARITH_TAC;
      MATCH_MP_TAC REAL_INV_LE_1 THEN ASM_REAL_ARITH_TAC];
    ALL_TAC] THEN
  ABBREV_TAC `a = inv lo` THEN ABBREV_TAC `b = inv hi` THEN
  ABBREV_TAC `u = inv(&1 - eta)` THEN ABBREV_TAC `v = inv(&1 + eta)` THEN
  SUBGOAL_THEN
   `&0 <= eta * u * a /\ eta * u * a <= eta * &10 / &9 * a /\
    &0 <= eta * v * b /\ eta * v * b <= eta * &1 * a`
  MP_TAC THENL [ALL_TAC; REAL_ARITH_TAC] THEN
  ASM_SMT_TAC[REAL_LE_MUL; REAL_LE_MUL2]);;

let BEAL_CAL_STATE_REGULAR_FEE_MARKER_LEMMA_1 = prove
 (`!kap fee om q W psiD psiS lw lrd2 L2 e.
     &0 < kap /\ &0 < om /\ &0 <= q /\ &0 < W /\ psiD <= psiS /\
     fee <= &2 * om * q * W * (psiD + (lw + lrd2 - L2 + e))
     ==> kap * fee <=
         om * q * (&2 * (kap * W) * (lw + (lrd2 + (psiS - L2) + e)))`,
  REPEAT STRIP_TAC THEN
  TRANS_TAC REAL_LE_TRANS
   `kap * (&2 * om * q * W * (psiD + (lw + lrd2 - L2 + e)))` THEN
  ASM_SIMP_TAC[REAL_LE_LMUL; REAL_LT_IMP_LE] THEN
  SUBGOAL_THEN
   `kap * &2 * om * q * W * (psiD + (lw + lrd2 - L2 + e)) =
    (&2 * om * q * W * kap) * (psiD + (lw + lrd2 - L2 + e)) /\
    om * q * (&2 * (kap * W) * (lw + (lrd2 + (psiS - L2) + e))) =
    (&2 * om * q * W * kap) * (psiS + (lw + lrd2 - L2 + e))`
   (CONJUNCTS_THEN SUBST1_TAC) THENL [REAL_ARITH_TAC; ALL_TAC] THEN
  ASM_SMT_TAC[REAL_LE_LMUL; REAL_LE_MUL]);;

(* ------------------------------------------------------------------------- *)
(* The fees of the markers of a regular state.                               *)
(* ------------------------------------------------------------------------- *)

let BEAL_CAL_STATE_REGULAR_FEE_MARKER = prove
 (`!k emb s q A st g e i z.
        beal_spectral_field k /\ beal_spectral_input k emb s /\
        FINITE A /\ beal_cal_state k s q A st /\
        beal_cal_state_regular k s q A st g e /\
        i IN beal_cal_state_ix s A /\ beal_packet_slot k z /\
        beal_band_len (beal_packet_slot_band z) =
        beal_band_len (beal_spectral_input_band s)
        ==> beal_cal_state_kappa st *
            beal_wp_test_fee k
              (beal_packet_env (beal_cal_state_ix s A) (beal_cal_state_p st))
              (beal_packet_marker k q (beal_cal_state_ix s A)
                 (beal_cal_state_p st) i z (beal_cal_state_top st)) <=
            beal_angle_omega (beal_packet_angle (beal_cal_state_p st)) * &q *
            (&2 *
             (beal_cal_state_kappa st *
              beal_band_width
                (beal_angle_leaf (beal_packet_angle (beal_cal_state_p st))
                                 (beal_packet_slot_band z))) *
             (beal_packet_leaf_width k q
                (beal_packet_leaf (beal_cal_state_p st) i) +
              (beal_log_root_disc k / &2 +
               beal_spectral_theta (beal_spectral_input_band s) + e)))`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_SPECTRAL_FIELD_NUMBER_FIELD) THEN
  REWRITE_TAC[BEAL_SPECTRAL_THETA_EQ_PSI] THEN
  MATCH_MP_TAC BEAL_CAL_STATE_REGULAR_FEE_MARKER_LEMMA_1 THEN
  ASM_SMT_TAC[BEAL_ANGLE_OMEGA_POS; BEAL_BAND_WIDTH_POS; BEAL_CAL_STATE_KAPPA_POS;
    BEAL_WP_PSI_LE_OF_LEN; BEAL_ANGLE_LEAF_LEN_GE; BEAL_PACKET_FEE_MARKER_LE;
    BEAL_CAL_STATE_IX_FINITE; BEAL_CAL_STATE_PACKET;
    BEAL_CAL_STATE_REGULAR_SHAPED]);;

(* The sum of a real function over a multiset is at most the number of      *)
(* elements times a bound of the values on the support                       *)
let BEAL_CAL_MULTISET_SUM_LE = prove
 (`!(mm:Z->num) w b.
        beal_wp_multiset mm /\ (!z. ~(mm z = 0) ==> w z <= b)
        ==> beal_wp_multiset_sum w mm <= &(nsum (:Z) mm) * b`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[BEAL_WP_MULTISET_SUM_SUPPORT] THEN
  SUBGOAL_THEN `nsum (:Z) mm = nsum {z | ~(mm z = 0)} mm` SUBST1_TAC THENL
   [MATCH_MP_TAC NSUM_SUPERSET THEN
    REWRITE_TAC[SUBSET_UNIV; IN_UNIV; IN_ELIM_THM];
    ALL_TAC] THEN
  ASM_SMT_TAC[beal_wp_multiset; REAL_OF_NUM_SUM; SUM_RMUL; SUM_LE; REAL_LE_LMUL]);;

let BEAL_CAL_STATE_REGULAR_FEE_OLD_LE_LEMMA_1 = prove
 (`!kap W lo t lw C r51.
      &0 < kap /\ &0 < W /\ &0 < lo /\ W <= &3 / lo /\ &0 < t /\
      t <= lo / kap /\ lw <= r51
      ==> &2 * (kap * W) * (lw + C) <=
          &2 * (&3 / t) * max (&0) (r51 + C)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `kap * W <= &3 / t` ASSUME_TAC THENL
   [ASM_SIMP_TAC[REAL_LE_RDIV_EQ] THEN
    TRANS_TAC REAL_LE_TRANS `W * lo` THEN CONJ_TAC THENL
     [REWRITE_TAC[REAL_ARITH `(kap * W) * t = W * (t * kap)`] THEN
      ASM_SMT_TAC[REAL_LE_LMUL; REAL_LE_RDIV_EQ];
      ASM_SIMP_TAC[GSYM REAL_LE_RDIV_EQ]];
    ALL_TAC] THEN
  TRANS_TAC REAL_LE_TRANS `&2 * (kap * W) * max (&0) (r51 + C)` THEN
  ASM_SMT_TAC[REAL_LE_RMUL; REAL_LE_MUL]);;

let BEAL_CAL_STATE_REGULAR_FEE_OLD_LE_LEMMA2 = prove
 (`!kap m N om q c.
      &0 < kap /\ m <= N * ((om * q * c) / kap)
      ==> kap * m <= om * q * N * c`,
  REPEAT STRIP_TAC THEN
  TRANS_TAC REAL_LE_TRANS `kap * (N * ((om * q * c) / kap))` THEN
  ASM_SIMP_TAC[REAL_LE_LMUL; REAL_LT_IMP_LE] THEN
  MATCH_MP_TAC REAL_EQ_IMP_LE THEN UNDISCH_TAC `&0 < kap` THEN
  CONV_TAC REAL_FIELD);;

let BEAL_CAL_STATE_REGULAR_FEE_OLD_LE = prove
 (`!k emb s q A st g e.
        beal_spectral_field k /\ beal_spectral_input k emb s /\
        FINITE A /\ ~(A = {}) /\ beal_cal_state k s q A st /\
        beal_cal_state_regular k s q A st g e
        ==> beal_cal_state_kappa st *
            beal_wp_test_fee k
              (beal_packet_env (beal_cal_state_ix s A) (beal_cal_state_p st))
              (beal_cal_state_old_marks k s q A st) /
            beal_cal_state_denom q A st <=
            beal_cal_state_h A st *
            (&(CARD (beal_cal_letter (beal_spectral_input_m s))) *
             (&2 * (&3 / exp (beal_rate_r g (&49000))) *
              max (&0)
                  (beal_rate_r g (&510000) +
                   (beal_log_root_disc k / &2 +
                    beal_spectral_theta (beal_spectral_input_band s) + e))))`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_SPECTRAL_FIELD_NUMBER_FIELD) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_CAL_STATE_KAPPA_POS) THEN
  ASM_SIMP_TAC[BEAL_CAL_STATE_OLD_MARKS_EQ_SUM] THEN
  ABBREV_TAC `L = beal_cal_letter (beal_spectral_input_m (s:beal_input))` THEN
  ABBREV_TAC
   `c0 = &2 * (&3 / exp (beal_rate_r g (&49000))) *
         max (&0)
             (beal_rate_r g (&510000) +
              (beal_log_root_disc (k:complex ring) / &2 +
               beal_spectral_theta (beal_spectral_input_band s) + e))` THEN
  ABBREV_TAC
   `om = beal_angle_omega (beal_packet_angle (beal_cal_state_p st))` THEN
  SUBGOAL_THEN `&0 < om /\ FINITE (L:idx->bool)` STRIP_ASSUME_TAC THENL
   [MAP_EVERY EXPAND_TAC ["om"; "L"] THEN
    REWRITE_TAC[BEAL_ANGLE_OMEGA_POS; BEAL_CAL_LETTER_FINITE];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!x. x IN A ==> beal_packet_slots k (beal_cal_state_old st x) /\
                   beal_wp_multiset (beal_cal_state_old st x)`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[BEAL_CAL_STATE_OLD; BEAL_PACKET_SLOTS_MULTISET]; ALL_TAC] THEN
  ASM_SIMP_TAC[BEAL_WP_TEST_FEE_SUM; BEAL_WP_TEST_BIND; BEAL_WP_TEST_SUM; real_div;
    REAL_MUL_ASSOC] THEN REWRITE_TAC[GSYM real_div] THEN
  ASM_SIMP_TAC[REAL_LE_LDIV_EQ; BEAL_CAL_STATE_REGULAR_DENOM_POS] THEN
  TRANS_TAC REAL_LE_TRANS
   `sum (A:idx->bool)
      (\x. om * &q *
           &(nsum (:(complex->complex)#beal_band)
                  (beal_cal_state_old st x)) * (&(CARD (L:idx->bool)) * c0))` THEN
  CONJ_TAC THENL
   [ALL_TAC;
    MATCH_MP_TAC REAL_EQ_IMP_LE THEN EXPAND_TAC "om" THEN
    ASM_SIMP_TAC[BEAL_CAL_STATE_SUM_EQ_DENOM; beal_cal_state_h; SUM_RMUL] THEN
    REAL_ARITH_TAC] THEN
  REWRITE_TAC[GSYM SUM_LMUL] THEN MATCH_MP_TAC SUM_LE THEN
  ASM_REWRITE_TAC[] THEN X_GEN_TAC `x:idx` THEN DISCH_TAC THEN
  W(MP_TAC o PART_MATCH (lhand o rand) BEAL_WP_TEST_FEE_BIND o
    rand o lhand o snd) THEN
  ANTS_TAC THENL
   [ASM_MESON_TAC[BEAL_WP_TEST_MULTISET; BEAL_WP_TEST_SUM];
    DISCH_THEN SUBST1_TAC] THEN
  MATCH_MP_TAC BEAL_CAL_STATE_REGULAR_FEE_OLD_LE_LEMMA2 THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC BEAL_CAL_MULTISET_SUM_LE THEN
  ASM_SIMP_TAC[] THEN
  X_GEN_TAC `z:(complex->complex)#beal_band` THEN DISCH_TAC THEN
  ASM_SIMP_TAC[REAL_LE_RDIV_EQ; BEAL_WP_TEST_FEE_SUM; BEAL_PACKET_MARKER;
    GSYM SUM_RMUL] THEN
  TRANS_TAC REAL_LE_TRANS `sum (L:idx->bool) (\i. om * &q * c0)` THEN
  CONJ_TAC THENL
   [ALL_TAC; ASM_SIMP_TAC[SUM_CONST] THEN REAL_ARITH_TAC] THEN
  MATCH_MP_TAC SUM_LE THEN ASM_REWRITE_TAC[] THEN X_GEN_TAC `i:idx` THEN
  DISCH_TAC THEN
  MP_TAC(INST [`ixpair x i`,`i:idx`]
    (SPEC_ALL BEAL_CAL_STATE_REGULAR_FEE_MARKER)) THEN
  ASM_REWRITE_TAC[BEAL_CAL_IN_STATE_IX] THEN
  ANTS_TAC THENL
   [ASM_SMT_TAC[BEAL_PACKET_SLOTS_MEM; BEAL_CAL_STATE_REGULAR_LEN];
    ALL_TAC] THEN
  MATCH_MP_TAC(REAL_ARITH
   `a * y <= a * c ==> k * f <= a * y ==> f * k <= a * c`) THEN
  ASM_SMT_TAC[REAL_LE_LMUL; REAL_LT_IMP_LE; REAL_POS;
    BEAL_CAL_STATE_REGULAR_FEE_OLD_LE_LEMMA_1; BEAL_BAND_WIDTH_POS; BEAL_BAND_POS;
    REAL_EXP_POS_LT; BEAL_ANGLE_LEAF_WIDTH_CRUDE; BEAL_CAL_STATE_REGULAR_FREQ;
    BEAL_CAL_STATE_REGULAR_WIDTH_LE; BEAL_CAL_IN_STATE_IX]);;

let BEAL_CAL_STATE_REGULAR_FEE_NEW_LE = prove
 (`!k emb s q A st g e.
        beal_spectral_field k /\ beal_spectral_input k emb s /\
        galois_extension (subfield_generated k {},k) I /\
        FINITE A /\ ~(A = {}) /\ beal_cal_state k s q A st /\
        beal_cal_state_regular k s q A st g e
        ==> beal_cal_state_kappa st *
            beal_wp_test_fee k
              (beal_packet_env (beal_cal_state_ix s A) (beal_cal_state_p st))
              (beal_cal_state_new_marks k s q A st) /
            beal_cal_state_denom q A st <=
            &(extension_degree (subfield_generated k {},k) I) *
            (&2 *
             beal_band_width
               (beal_angle_leaf (beal_packet_angle (beal_cal_state_p st))
                                (beal_spectral_input_band s)) *
             (beal_cal_state_width k q A st +
              (beal_log_root_disc k / &2 +
               beal_spectral_theta (beal_spectral_input_band s) + e)))`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_SPECTRAL_FIELD_NUMBER_FIELD) THEN
  ASM_SIMP_TAC[BEAL_CAL_STATE_NEW_MARKS_EQ_SUM] THEN
  ABBREV_TAC
   `CC = beal_log_root_disc (k:complex ring) / &2 +
         beal_spectral_theta (beal_spectral_input_band s) + e` THEN
  ABBREV_TAC
   `G = group_carrier
         (galois_group (subfield_generated (k:complex ring) {},k) I)` THEN
  ABBREV_TAC
   `W0 = beal_band_width
          (beal_angle_leaf (beal_packet_angle (beal_cal_state_p st))
                           (beal_spectral_input_band s))` THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_CAL_STATE_KAPPA_POS) THEN
  SUBGOAL_THEN
   `FINITE (G:(complex->complex)->bool) /\
    CARD G = extension_degree (subfield_generated (k:complex ring) {},k) I`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[number_field; FINITE_GALOIS_GROUP; GALOIS_EXTENSION_EQ_CARD];
    ALL_TAC] THEN
  FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN
  ASM_SIMP_TAC[BEAL_WP_TEST_FEE_SUM; BEAL_WP_TEST_SUM; BEAL_PACKET_MARKER;
    real_div; REAL_MUL_ASSOC] THEN REWRITE_TAC[GSYM real_div] THEN
  ASM_SIMP_TAC[REAL_LE_LDIV_EQ; BEAL_CAL_STATE_REGULAR_DENOM_POS] THEN
  TRANS_TAC REAL_LE_TRANS
   `sum (A:idx->bool)
      (\x. beal_angle_omega (beal_packet_angle (beal_cal_state_p st)) * &q *
           &(CARD (G:(complex->complex)->bool)) *
           (&2 * W0 *
            (beal_packet_leaf_width (k:complex ring) q
               (beal_packet_leaf (beal_cal_state_p st)
                                 (ixpair x (ixinl (ixinr (Ixn 0))))) + CC)))` THEN
  CONJ_TAC THENL
   [ALL_TAC;
    MATCH_MP_TAC REAL_EQ_IMP_LE THEN
    ASM_SIMP_TAC[BEAL_CAL_STATE_SUM_EQ_DENOM; SUM_LMUL; SUM_ADD; SUM_CONST;
      beal_cal_state_width] THEN
    GEN_REWRITE_TAC RAND_CONV [REAL_MUL_SYM] THEN AP_TERM_TAC THEN
    SUBGOAL_THEN `~(&(CARD (A:idx->bool)) = &0)` MP_TAC THENL
     [ASM_SIMP_TAC[REAL_OF_NUM_EQ; CARD_EQ_0]; CONV_TAC REAL_FIELD]] THEN
  REWRITE_TAC[GSYM SUM_LMUL] THEN MATCH_MP_TAC SUM_LE THEN
  ASM_REWRITE_TAC[] THEN X_GEN_TAC `x:idx` THEN DISCH_TAC THEN
  TRANS_TAC REAL_LE_TRANS
   `sum (G:(complex->complex)->bool)
      (\ta. beal_angle_omega (beal_packet_angle (beal_cal_state_p st)) * &q *
            (&2 * W0 *
             (beal_packet_leaf_width (k:complex ring) q
                (beal_packet_leaf (beal_cal_state_p st)
                                  (ixpair x (ixinl (ixinr (Ixn 0))))) + CC)))` THEN
  CONJ_TAC THENL
   [ALL_TAC; ASM_SIMP_TAC[SUM_CONST] THEN REAL_ARITH_TAC] THEN
  MATCH_MP_TAC SUM_LE THEN ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `ta:complex->complex` THEN DISCH_TAC THEN
  MP_TAC(INST
   [`ixpair x (ixinl (ixinl (beal_spectral_input_slot_ix s ta)))`,`i:idx`;
    `(ta:complex->complex),beal_cal_state_band s st`,
    `z:(complex->complex)#beal_band`]
   (SPEC_ALL BEAL_CAL_STATE_REGULAR_FEE_MARKER)) THEN
  MP_TAC(SPEC_ALL BEAL_SPECTRAL_INPUT_SLOT_IX) THEN
  ASM_REWRITE_TAC[beal_spectral_input_rows] THEN
  DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  ASM_SIMP_TAC[BEAL_CAL_IN_STATE_IX; BEAL_PACKET_SLOT_CLAUSES; beal_packet_slot;
    beal_cal_state_band; BEAL_BAND_LEN_SCALE; BEAL_ANGLE_LEAF_SCALE;
    BEAL_BAND_WIDTH_SCALE] THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[beal_cal_letter; beal_cal_coord; beal_cal_x_coord;
                    TR_BASIC_IXINL_IN_IXSUM];
    ALL_TAC] THEN
  ASM_SIMP_TAC[REAL_DIV_LMUL; REAL_LT_IMP_NZ] THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP BEAL_CAL_STATE_REGULAR_WIDTH_FLAT) THEN
  DISCH_THEN(MP_TAC o SPECL
   [`x:idx`; `ixinl (beal_spectral_input_slot_ix s ta)`; `ixinr (Ixn 0)`]) THEN
  ASM_SMT_TAC[beal_cal_coord; beal_cal_x_coord; TR_BASIC_IXINL_IN_IXSUM;
    TR_BASIC_IN_IXNUMS]);;

type_invention_error := false;;
