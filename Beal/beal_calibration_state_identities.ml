(* ========================================================================= *)
(* The sum over the letters of the current slots is a sum over the Galois    *)
(* group (BEAL_CAL_SUM_CURRENT_SLOTS); the normalization of a state is       *)
(* positive (BEAL_CAL_STATE_DENOM_POS); the new markers as a sum over A and  *)
(* the Galois group (BEAL_CAL_STATE_NEW_MARKS_EQ_SUM).                       *)
(*                                                                           *)
(* Encoding (see Beal/beal_calibration_state.ml).                            *)
(* - The Galois group is the carrier of the group                            *)
(*   galois_group (subfield_generated k {},k) I, a finite set of maps        *)
(*   complex->complex; a sum over it is a sum over that set; the slot of ta  *)
(*   with band D is the pair (ta,D); the row of ta as a letter is            *)
(*   ixinl (ixinl (beal_spectral_input_slot_ix s ta)).                       *)
(* - Sums of tests are beal_wp_test_sum k E J f                              *)
(*   (Beal/beal_window_price_test.ml); the sum of the image of a multiset mm *)
(*   of slots under a test-valued f is beal_wp_multiset_bind mm f.           *)
(* - BEAL_CAL_SUM_CURRENT_SLOTS is for a function f with values in the tests *)
(*   on an environment E (there is no multiset sum in an abstract monoid);   *)
(*   the hypothesis says that the values of f at letters and slots are tests *)
(*   on E. BEAL_CAL_STATE_NEW_MARKS_EQ_SUM uses it in this form.             *)
(* - BEAL_CAL_STATE_DENOM_POS needs FINITE A, ~(A = {}), 0 < q alone (the    *)
(*   mass of an angle is positive for every angle): no validity of the       *)
(*   state.                                                                  *)
(* Two lemmas: BEAL_CAL_NSUM_IXPROD, BEAL_CAL_TEST_SUM_IXPROD (sums of       *)
(* numbers and of tests over a product of index sets are iterated sums).     *)
(* Inputs: Beal/beal_calibration_state.ml. The proofs use                    *)
(* BEAL_SPECTRAL_INPUT_SLOT_IX, FINITE_GALOIS_GROUP, BEAL_WP_TEST_SUM_APPLY, *)
(* BEAL_WP_TEST_SUM_EQ, TR_BASIC_IXPROD_IMAGE.                               *)
(* Arithmetic priority: real.                                                *)
(* ========================================================================= *)

type_invention_error := false;;
needs "Beal/pbeal_prelude.ml";;
needs "Beal/beal_prelude.ml";;
needs "Beal/beal_calibration_state.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* A sum of natural numbers over a product of index sets is an iterated sum *)
let BEAL_CAL_NSUM_IXPROD = prove
 (`!X Y (f:idx->num).
        FINITE X /\ FINITE Y
        ==> nsum (ixprod X Y) f = nsum X (\x. nsum Y (\y. f (ixpair x y)))`,
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[NSUM_NSUM_PRODUCT; TR_BASIC_IXPROD_IMAGE;
    CROSS; NSUM_IMAGE; FORALL_PAIR_THM; TR_BASIC_IXPAIR] THEN
  MATCH_MP_TAC NSUM_EQ THEN REWRITE_TAC[FORALL_PAIR_THM; o_THM]);;

(* A sum of tests over a product of index sets is an iterated sum *)
let BEAL_CAL_TEST_SUM_IXPROD = prove
 (`!(k:K ring) E X Y (f:idx->beal_wp_test).
        FINITE X /\ FINITE Y /\
        (!x y. x IN X /\ y IN Y ==> beal_wp_test k E (f (ixpair x y)))
        ==> beal_wp_test_sum k E (ixprod X Y) f =
            beal_wp_test_sum k E X
              (\x. beal_wp_test_sum k E Y (\y. f (ixpair x y)))`,
  REPEAT STRIP_TAC THEN
  W(fun (_,w) -> MAP_EVERY (MP_TAC o PART_MATCH (lhand o rand)
    BEAL_WP_TEST_SUM_APPLY) [rand w; lhand w]) THEN
  ASM_SIMP_TAC[BEAL_WP_TEST_SUM; TR_BASIC_FINITE_IXPROD] THEN
  ANTS_TAC THENL
   [REWRITE_TAC[TR_BASIC_IN_IXPROD] THEN ASM_MESON_TAC[]; ALL_TAC] THEN
  ASM_SIMP_TAC[BEAL_CAL_NSUM_IXPROD; BEAL_WP_TEST_SUM_APPLY]);;

(* The sum over the letters of the current slots (f with values in tests) *)
let BEAL_CAL_SUM_CURRENT_SLOTS = prove
 (`!k emb s D E f.
        beal_spectral_field k /\ beal_spectral_input k emb s /\
        (!i z. i IN beal_cal_letter (beal_spectral_input_m s) /\
               beal_packet_slot k z
               ==> beal_wp_test k E (f i z))
        ==> beal_wp_test_sum k E (beal_cal_letter (beal_spectral_input_m s))
              (\i. beal_wp_multiset_bind (beal_cal_current_slots k s D i)
                                         (\z. f i z)) =
            beal_wp_test_sum k E
              (group_carrier (galois_group (subfield_generated k {},k) I))
              (\ta. f (ixinl (ixinl (beal_spectral_input_slot_ix s ta)))
                      (ta,D))`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_SPECTRAL_FIELD_NUMBER_FIELD) THEN
  SUBGOAL_THEN
   `!ta. ta IN group_carrier
                 (galois_group (subfield_generated (k:complex ring) {},k) I)
         ==> ixinl (ixinl (beal_spectral_input_slot_ix s ta)) IN
             beal_cal_letter (beal_spectral_input_m s)`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[beal_cal_letter; beal_cal_coord; beal_cal_x_coord;
     TR_BASIC_IXINL_IN_IXSUM; BEAL_SPECTRAL_INPUT_SLOT_IX;
     beal_spectral_input_rows];
    ALL_TAC] THEN
  ABBREV_TAC
   `G = group_carrier
         (galois_group (subfield_generated (k:complex ring) {},k) I)` THEN
  ABBREV_TAC `L = beal_cal_letter (beal_spectral_input_m (s:beal_input))` THEN
  SUBGOAL_THEN `FINITE (G:(complex->complex)->bool)` ASSUME_TAC THENL
   [ASM_SMT_TAC[FINITE_GALOIS_GROUP; number_field];
    ALL_TAC] THEN
  SUBGOAL_THEN `FINITE (L:idx->bool)` ASSUME_TAC THENL
   [EXPAND_TAC "L" THEN REWRITE_TAC[BEAL_CAL_LETTER_FINITE]; ALL_TAC] THEN
  W(MP_TAC o PART_MATCH (lhand o rand) BEAL_WP_TEST_SUM_APPLY o lhand o snd) THEN
  ANTS_TAC THENL
   [ASM_SMT_TAC[BEAL_WP_TEST_BIND; BEAL_CAL_CURRENT_SLOTS; beal_packet_slots];
    DISCH_THEN SUBST1_TAC] THEN
  W(MP_TAC o PART_MATCH (lhand o rand) BEAL_WP_TEST_SUM_APPLY o rand o snd) THEN
  ANTS_TAC THENL
   [ASM_SMT_TAC[beal_packet_slot; beal_packet_slot_sigma];
    DISCH_THEN SUBST1_TAC] THEN
  REWRITE_TAC[FUN_EQ_THM; beal_wp_multiset_bind] THEN
  X_GEN_TAC `p:(complex)beal_wp_cmd#real` THEN
  TRANS_TAC EQ_TRANS
   `nsum (L:idx->bool)
      (\i. nsum (G:(complex->complex)->bool)
             (\ta. if i = ixinl (ixinl (beal_spectral_input_slot_ix s ta))
                   then (f:idx->(complex->complex)#beal_band->
                           (complex)beal_wp_cmd#real->num)
                        (ixinl (ixinl (beal_spectral_input_slot_ix s ta)))
                        (ta,D) p
                   else 0))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC NSUM_EQ THEN X_GEN_TAC `i:idx` THEN DISCH_TAC THEN
    REWRITE_TAC[] THEN
    TRANS_TAC EQ_TRANS
     `nsum (IMAGE (\ta:complex->complex. (ta,D:beal_band)) G)
           (\z. beal_cal_current_slots k s D i z *
                (f:idx->(complex->complex)#beal_band->
                   (complex)beal_wp_cmd#real->num) i z p)` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC NSUM_SUPERSET THEN
      REWRITE_TAC[SUBSET_UNIV; IN_UNIV; IN_IMAGE; MULT_EQ_0] THEN
      ASM_SMT_TAC[beal_cal_current_slots;
        beal_packet_slot_sigma; beal_packet_slot_band];
      ALL_TAC] THEN
    ASM_SIMP_TAC[NSUM_IMAGE; PAIR_EQ] THEN
    MATCH_MP_TAC NSUM_EQ THEN X_GEN_TAC `ta:complex->complex` THEN
    DISCH_TAC THEN
    ASM_REWRITE_TAC[o_THM; beal_cal_current_slots; beal_packet_slot_sigma;
                    beal_packet_slot_band] THEN
    COND_CASES_TAC THEN ASM_REWRITE_TAC[MULT_CLAUSES];
    ALL_TAC] THEN
  W(MP_TAC o PART_MATCH (lhand o rand) NSUM_SWAP o lhand o snd) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  MATCH_MP_TAC NSUM_EQ THEN ASM_SIMP_TAC[NSUM_DELTA]);;

let BEAL_CAL_STATE_DENOM_POS = prove
 (`!(q:num) A st.
        FINITE A /\ ~(A = {}) /\ 0 < q ==> &0 < beal_cal_state_denom q A st`,
  ASM_SMT_TAC[beal_cal_state_denom; REAL_LT_MUL; BEAL_ANGLE_OMEGA_POS;
    CARD_EQ_0]);;

let BEAL_CAL_STATE_NEW_MARKS_EQ_SUM = prove
 (`!k emb s q A st.
        beal_spectral_field k /\ beal_spectral_input k emb s /\
        FINITE A /\ beal_cal_state k s q A st
        ==> beal_cal_state_new_marks k s q A st =
            beal_wp_test_sum k
              (beal_packet_env (beal_cal_state_ix s A) (beal_cal_state_p st))
              A
              (\x. beal_wp_test_sum k
                     (beal_packet_env (beal_cal_state_ix s A)
                                      (beal_cal_state_p st))
                     (group_carrier
                        (galois_group (subfield_generated k {},k) I))
                     (\ta. beal_packet_marker k q (beal_cal_state_ix s A)
                             (beal_cal_state_p st)
                             (ixpair x
                                (ixinl (ixinl
                                   (beal_spectral_input_slot_ix s ta))))
                             (ta,beal_cal_state_band s st)
                             (beal_cal_state_top st)))`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_SPECTRAL_FIELD_NUMBER_FIELD) THEN
  REWRITE_TAC[beal_cal_state_new_marks; beal_packet_markers] THEN
  GEN_REWRITE_TAC (LAND_CONV o RATOR_CONV o RAND_CONV) [beal_cal_state_ix] THEN
  W(MP_TAC o PART_MATCH (lhand o rand) BEAL_CAL_TEST_SUM_IXPROD o
    lhand o snd) THEN
  ANTS_TAC THENL
   [ASM_SMT_TAC[BEAL_CAL_LETTER_FINITE; BEAL_WP_TEST_BIND;
     BEAL_CAL_STATE_NEW_SLOTS; beal_packet_slots; BEAL_PACKET_MARKER];
    DISCH_THEN SUBST1_TAC] THEN
  ASM_SIMP_TAC[beal_cal_state_new_slots; TR_BASIC_IXPAIR;
    BEAL_CAL_SUM_CURRENT_SLOTS; BEAL_PACKET_MARKER]);;

type_invention_error := false;;
