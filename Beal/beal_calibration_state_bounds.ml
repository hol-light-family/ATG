(* ========================================================================= *)
(* For a calibration state (Beal/beal_calibration_state.ml): the old markers *)
(* as a sum over A, the old slots and the letters; purity of its marker      *)
(* tests and tap tests; the change of normalization; the elementary          *)
(* consequences of the scale conditions beal_cal_state_regular.              *)
(*                                                                           *)
(* Encoding (see Beal/beal_calibration_state.ml).                            *)
(* - The sum over the old slots z of x is the sum of the multiset:           *)
(*   beal_wp_multiset_bind (beal_cal_state_old st x) (\z. ..).               *)
(* - Expectations over A are sum A f / &(CARD A).                            *)
(* - Hypotheses: BEAL_CAL_STATE_TAPS_TAPS, _RESERVE_TAPS, _SUM_EQ_DENOM,     *)
(*   _H_NONNEG need FINITE A only; BEAL_CAL_STATE_REGULAR_Q_POS needs the    *)
(*   predicate beal_cal_state_regular only;                                  *)
(*   BEAL_CAL_STATE_REGULAR_DENOM_POS, _REGULAR_H_LE, _REGULAR_AVG_WIDTH_LE  *)
(*   need FINITE A, ~(A = {}) and beal_cal_state_regular: no validity of the *)
(*   state or of the input.                                                  *)
(* A lemma: BEAL_CAL_TEST_SUM_BIND (a finite sum of tests commutes with the  *)
(* sum of a multiset of tests).                                              *)
(* Inputs: Beal/beal_calibration_state_identities.ml,                        *)
(* Beal/beal_packet_laws.ml (BEAL_PACKET_MARKERS_PURE,                       *)
(* BEAL_PACKET_TAPS_TAPS). The proofs also use BEAL_WP_TEST_ALL_ADD,         *)
(* BEAL_WP_TEST_SUM_APPLY, BEAL_RATE_N_POS, BEAL_RATE_CAST_N.                *)
(* Arithmetic priority: real.                                                *)
(* ========================================================================= *)
(* Pruned for this repository: 13 of the 15 theorems of this file are kept.  *)

type_invention_error := false;;
needs "Beal/pbeal_prelude.ml";;
needs "Beal/beal_prelude.ml";;
needs "Beal/beal_calibration_state_identities.ml";;
needs "Beal/beal_packet_laws.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* A finite sum of tests commutes with the sum of a multiset of tests *)
let BEAL_CAL_TEST_SUM_BIND = prove
 (`!(k:K ring) E (J:I->bool) (mm:Z->num) (ff:I->Z->beal_wp_test).
        FINITE J /\ beal_wp_multiset mm /\
        (!i z. i IN J /\ ~(mm z = 0) ==> beal_wp_test k E (ff i z))
        ==> beal_wp_test_sum k E J
              (\i. beal_wp_multiset_bind mm (\z. ff i z)) =
            beal_wp_multiset_bind mm
              (\z. beal_wp_test_sum k E J (\i. ff i z))`,
  REPEAT STRIP_TAC THEN
  ABBREV_TAC `S = {z:Z | ~(mm z = 0)}` THEN
  SUBGOAL_THEN `FINITE (S:Z->bool)` ASSUME_TAC THENL
   [EXPAND_TAC "S" THEN ASM_REWRITE_TAC[GSYM beal_wp_multiset]; ALL_TAC] THEN
  W(MP_TAC o PART_MATCH (lhand o rand) BEAL_WP_TEST_SUM_APPLY o lhand o snd) THEN
  ANTS_TAC THENL
   [ASM_SMT_TAC[BEAL_WP_TEST_BIND];
    DISCH_THEN SUBST1_TAC] THEN
  REWRITE_TAC[beal_wp_multiset_bind; FUN_EQ_THM] THEN
  X_GEN_TAC `p:(K)beal_wp_cmd#real` THEN
  TRANS_TAC EQ_TRANS
   `nsum (J:I->bool)
      (\i. nsum (S:Z->bool)
             (\z. mm z * (ff:I->Z->beal_wp_test) i z p))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC NSUM_EQ THEN X_GEN_TAC `i:I` THEN DISCH_TAC THEN
    REWRITE_TAC[] THEN MATCH_MP_TAC NSUM_SUPERSET THEN EXPAND_TAC "S" THEN
    ASM_SIMP_TAC[SUBSET_UNIV; IN_ELIM_THM; MULT_CLAUSES];
    ALL_TAC] THEN
  TRANS_TAC EQ_TRANS
   `nsum (S:Z->bool)
      (\z. mm z *
           beal_wp_test_sum (k:K ring) E (J:I->bool)
             (\i. (ff:I->Z->beal_wp_test) i z) p)` THEN
  CONJ_TAC THENL
   [W(MP_TAC o PART_MATCH (lhand o rand) NSUM_SWAP o lhand o snd) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    MATCH_MP_TAC NSUM_EQ THEN ASM_SMT_TAC[BEAL_WP_TEST_SUM_APPLY; NSUM_LMUL];
    CONV_TAC SYM_CONV THEN MATCH_MP_TAC NSUM_SUPERSET THEN EXPAND_TAC "S" THEN
    ASM_SIMP_TAC[SUBSET_UNIV; IN_ELIM_THM; MULT_CLAUSES]]);;

let BEAL_CAL_STATE_OLD_MARKS_EQ_SUM = prove
 (`!k emb s q A st.
        beal_spectral_field k /\ beal_spectral_input k emb s /\
        FINITE A /\ beal_cal_state k s q A st
        ==> beal_cal_state_old_marks k s q A st =
            beal_wp_test_sum k
              (beal_packet_env (beal_cal_state_ix s A) (beal_cal_state_p st))
              A
              (\x. beal_wp_multiset_bind (beal_cal_state_old st x)
                     (\z. beal_wp_test_sum k
                            (beal_packet_env (beal_cal_state_ix s A)
                                             (beal_cal_state_p st))
                            (beal_cal_letter (beal_spectral_input_m s))
                            (\i. beal_packet_marker k q
                                   (beal_cal_state_ix s A)
                                   (beal_cal_state_p st) (ixpair x i) z
                                   (beal_cal_state_top st))))`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[beal_cal_state_old_marks; beal_packet_markers] THEN
  SUBGOAL_THEN
   `!x. x IN A ==> beal_wp_multiset (beal_cal_state_old st x)`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[BEAL_CAL_STATE_OLD; beal_packet_slots];
    ALL_TAC] THEN
  GEN_REWRITE_TAC (LAND_CONV o RATOR_CONV o RAND_CONV) [beal_cal_state_ix] THEN
  W(MP_TAC o PART_MATCH (lhand o rand) BEAL_CAL_TEST_SUM_IXPROD o
    lhand o snd) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[BEAL_CAL_LETTER_FINITE; BEAL_WP_TEST_BIND;
      beal_cal_state_old_slots; TR_BASIC_IXPAIR; BEAL_PACKET_MARKER];
    DISCH_THEN SUBST1_TAC] THEN
  MATCH_MP_TAC BEAL_WP_TEST_SUM_EQ THEN ASM_SIMP_TAC[beal_cal_state_old_slots;
    TR_BASIC_IXPAIR; BEAL_CAL_TEST_SUM_BIND; BEAL_CAL_LETTER_FINITE;
    BEAL_PACKET_MARKER]);;

let BEAL_CAL_STATE_OLD_MARKS_PURE = prove
 (`!k emb s q A st.
        beal_spectral_field k /\ beal_spectral_input k emb s /\
        FINITE A /\ beal_cal_state k s q A st
        ==> beal_wp_test_pure k (beal_cal_state_old_marks k s q A st)`,
  ASM_SMT_TAC[beal_cal_state_old_marks; BEAL_PACKET_MARKERS_PURE;
    BEAL_CAL_STATE_IX_FINITE; BEAL_SPECTRAL_FIELD_NUMBER_FIELD;
    BEAL_CAL_STATE_PACKET; BEAL_CAL_STATE_OLD_SLOTS]);;

let BEAL_CAL_STATE_NEW_MARKS_PURE = prove
 (`!k emb s q A st.
        beal_spectral_field k /\ beal_spectral_input k emb s /\
        FINITE A /\ beal_cal_state k s q A st
        ==> beal_wp_test_pure k (beal_cal_state_new_marks k s q A st)`,
  ASM_SMT_TAC[beal_cal_state_new_marks; BEAL_PACKET_MARKERS_PURE;
    BEAL_CAL_STATE_IX_FINITE; BEAL_SPECTRAL_FIELD_NUMBER_FIELD;
    BEAL_CAL_STATE_NEW_SLOTS; BEAL_CAL_STATE_PACKET]);;

let BEAL_CAL_STATE_MARKS_PURE = prove
 (`!k emb s q A st.
        beal_spectral_field k /\ beal_spectral_input k emb s /\
        FINITE A /\ beal_cal_state k s q A st
        ==> beal_wp_test_pure k (beal_cal_state_marks k s q A st)`,
  ASM_SMT_TAC[beal_cal_state_marks; beal_wp_test_pure; BEAL_WP_TEST_ALL_ADD;
    BEAL_CAL_STATE_OLD_MARKS_PURE; BEAL_CAL_STATE_NEW_MARKS_PURE]);;

let BEAL_CAL_STATE_TAPS_TAPS = prove
 (`!k s q A st a.
        FINITE A ==> beal_wp_test_taps (beal_cal_state_taps k s q A st a)`,
  ASM_SMT_TAC[beal_cal_state_taps; BEAL_PACKET_TAPS_TAPS;
    BEAL_CAL_STATE_IX_FINITE]);;

let BEAL_CAL_STATE_RESERVE_TAPS = prove
 (`!k s q A st a m H.
        FINITE A
        ==> beal_wp_test_taps (beal_cal_state_reserve k s q A st a m H)`,
  ASM_SMT_TAC[beal_cal_state_reserve; BEAL_PACKET_TAPS_TAPS;
    BEAL_CAL_STATE_IX_FINITE]);;

(* Change of normalization *)
let BEAL_CAL_STATE_SUM_EQ_DENOM = prove
 (`!(q:num) A st f.
        FINITE A
        ==> sum A (\x. beal_angle_omega
                         (beal_packet_angle (beal_cal_state_p st)) *
                       &q * f x) =
            beal_cal_state_denom q A st * (sum A f / &(CARD A))`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[beal_cal_state_denom; REAL_MUL_ASSOC; SUM_LMUL] THEN
  ASM_CASES_TAC `A:idx->bool = {}` THENL
   [ASM_REWRITE_TAC[SUM_CLAUSES; CARD_CLAUSES] THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `~(&(CARD(A:idx->bool)) = &0)` MP_TAC THENL
   [ASM_SIMP_TAC[REAL_OF_NUM_EQ; CARD_EQ_0]; CONV_TAC REAL_FIELD]);;

let BEAL_CAL_STATE_H_NONNEG = prove
 (`!A st. FINITE A ==> &0 <= beal_cal_state_h A st`,
  ASM_SMT_TAC[beal_cal_state_h; REAL_LE_DIV; SUM_POS_LE]);;

let BEAL_CAL_STATE_REGULAR_Q_POS = prove
 (`!k s q A st g e. beal_cal_state_regular k s q A st g e ==> 0 < q`,
  ASM_SMT_TAC[BEAL_CAL_STATE_REGULAR_Q_LO; BEAL_RATE_N_POS]);;

let BEAL_CAL_STATE_REGULAR_DENOM_POS = prove
 (`!k s q A st g e.
        FINITE A /\ ~(A = {}) /\ beal_cal_state_regular k s q A st g e
        ==> &0 < beal_cal_state_denom q A st`,
  ASM_SMT_TAC[BEAL_CAL_STATE_DENOM_POS; BEAL_CAL_STATE_REGULAR_Q_POS]);;

let BEAL_CAL_STATE_REGULAR_H_LE = prove
 (`!k s q A st g e.
        FINITE A /\ ~(A = {}) /\ beal_cal_state_regular k s q A st g e
        ==> beal_cal_state_h A st <= beal_rate_r g (&12000)`,
  ASM_SMT_TAC[beal_cal_state_h; CARD_EQ_0; REAL_LE_LDIV_EQ;
    BEAL_RATE_CAST_N; SUM_BOUND; BEAL_CAL_STATE_REGULAR_COUNT]);;

let BEAL_CAL_STATE_REGULAR_AVG_WIDTH_LE = prove
 (`!k s q A st g e.
        FINITE A /\ ~(A = {}) /\ beal_cal_state_regular k s q A st g e
        ==> beal_cal_state_width k q A st <= beal_rate_r g (&510000)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[beal_cal_state_width] THEN
  SUBGOAL_THEN `&0 < &(CARD(A:idx->bool))` ASSUME_TAC THENL
   [ASM_SIMP_TAC[REAL_OF_NUM_LT; CARD_EQ_0; ARITH_RULE `0 < n <=> ~(n = 0)`];
    ALL_TAC] THEN
  ASM_SIMP_TAC[REAL_LE_LDIV_EQ] THEN
  ASM_SMT_TAC[SUM_BOUND; BEAL_CAL_STATE_REGULAR_WIDTH_LE;
    BEAL_CAL_IN_STATE_IX; BEAL_CAL_IN_LETTER; BEAL_CAL_IN_COORD;
    TR_BASIC_IN_IXNUMS]);;

type_invention_error := false;;
