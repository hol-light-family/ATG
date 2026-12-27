(* ========================================================================= *)
(* The system-normalized cost of a test on a state, the pure and mixed       *)
(* tests, the good snapshots, and the predicate beal_cal_calibrated k s C    *)
(* (entropy calibration at the input s for the test price C): all that the   *)
(* last step of the spectral synthesis needs about the packet construction.  *)
(*                                                                           *)
(*   beal_cal_state_cost s q A st C tt        the system-normalized cost     *)
(*   beal_cal_state_pure_test k s q A st U t  the pure test                  *)
(*   beal_cal_state_mix_test k s q A st U t v the mixed test                 *)
(*   beal_cal_state_good k s q A st C U t small g e m                        *)
(*                                            a good snapshot                *)
(*   beal_cal_calibrated k s C                entropy calibration            *)
(*   BEAL_CAL_STATE_MIX_TEST                  the typing of the mixed test   *)
(*   BEAL_CAL_STATE_GOOD_REGULAR, _GOOD_PURE, _GOOD_MIXED, _GOOD_PURE_BARE,  *)
(*   _GOOD_MIXED_BARE, _GOOD_SHARP            the six conjuncts of           *)
(*                                            beal_cal_state_good            *)
(*                                                                           *)
(* Encoding (see Beal/beal_calibration_state.ml).                            *)
(* - A test price is a function C:beal_env->test->real                       *)
(*   (Beal/beal_window_price_test_price.ml), here at the field type complex; *)
(*   the cost of a test tt on the environment of the state is                *)
(*   C (beal_packet_env (beal_cal_state_ix s A) (beal_cal_state_p st)) tt.   *)
(*   The abbreviation beal_wp_test_price contains the type variable K: at    *)
(*   the type complex C is left unannotated (its type is inferred) or the    *)
(*   type is written out. The variable of a test is tt.                      *)
(* - beal_cal_state_good is the conjunction of beal_cal_state_regular and    *)
(*   five conditions, with one projection per conjunct. small is a set of    *)
(*   places; the conjuncts of BEAL_CAL_STATE_GOOD_MIXED and _GOOD_MIXED_BARE *)
(*   quantify over v IN tr_arith_fin_place k /\ v IN small.                  *)
(* - beal_cal_calibrated k s C asks for a finite nonempty set A of indices:  *)
(*   ?q A st m with FINITE A, ~(A = {}), beal_cal_state k s q A st. For all  *)
(*   sufficiently large rates r is ?r0. !r. beal_rate_le r0 r ==> .. (and    *)
(*   inside it the same for g, so g0 may depend on r); small is a finite     *)
(*   subset of tr_arith_fin_place k; the quantifiers over v are over the     *)
(*   finite places. The accuracy is beal_rate_r r (-- &500).                 *)
(* Inputs: Beal/beal_calibration_state_identities.ml,                        *)
(* Beal/beal_window_price_test_price.ml.                                     *)
(* Arithmetic priority: real.                                                *)
(* ========================================================================= *)
(* Pruned for this repository: 12 of the 14 theorems of this file are kept.  *)

type_invention_error := false;;
needs "Beal/pbeal_prelude.ml";;
needs "Beal/beal_prelude.ml";;
needs "Beal/beal_calibration_state_identities.ml";;
needs "Beal/beal_window_price_test_price.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* The normalized cost and the two tests.                                    *)
(* ------------------------------------------------------------------------- *)

(* The system-normalized cost *)
let beal_cal_state_cost = new_definition
 `beal_cal_state_cost (s:beal_input) (q:num) (A:idx->bool)
                      (st:beal_cal_state)
                      (C:beal_env->((complex)beal_wp_cmd#real->num)->real)
                      (tt:(complex)beal_wp_cmd#real->num) =
    C (beal_packet_env (beal_cal_state_ix s A) (beal_cal_state_p st)) tt /
    beal_cal_state_denom q A st`;;

(* The pure test: pure move on X only, with both sets of markers *)
let beal_cal_state_pure_test = new_definition
 `beal_cal_state_pure_test (k:complex ring) (s:beal_input) (q:num)
                           (A:idx->bool) (st:beal_cal_state) (U:real)
                           (t:real) =
    beal_wp_test_add (beal_cal_state_marks k s q A st)
      (beal_cal_state_taps k s q A st (beal_cal_act_pure k s U t))`;;

(* The mixed test: mixed move with both sets of markers *)
let beal_cal_state_mix_test = new_definition
 `beal_cal_state_mix_test (k:complex ring) (s:beal_input) (q:num)
                          (A:idx->bool) (st:beal_cal_state) (U:real)
                          (t:real) (v:complex->bool) =
    beal_wp_test_add (beal_cal_state_marks k s q A st)
      (beal_cal_state_taps k s q A st (beal_cal_act_mix k s U t v))`;;

(* The typing of the mixed test *)
let BEAL_CAL_STATE_MIX_TEST = prove
 (`!k s q A st U t v.
        beal_wp_test k (beal_packet_env (beal_cal_state_ix s A)
                                        (beal_cal_state_p st))
                     (beal_cal_state_mix_test k s q A st U t v)`,
  REPEAT GEN_TAC THEN ASM_SMT_TAC[beal_cal_state_mix_test; BEAL_WP_TEST_ADD;
    BEAL_CAL_STATE_MARKS; BEAL_CAL_STATE_TAPS]);;

(* ------------------------------------------------------------------------- *)
(* A good snapshot for the common cipher depth increment U and the flag      *)
(* depth increment t, with accuracy e. Two comparisons use the pure move as  *)
(* an anchor, the other two crudely show that the markers contribute close   *)
(* to their nominal price (used for recession); finally the basal state is   *)
(* supplied a sharp reserve.                                                 *)
(* ------------------------------------------------------------------------- *)

let beal_cal_state_good = new_definition
 `beal_cal_state_good (k:complex ring) (s:beal_input) (q:num)
                      (A:idx->bool) (st:beal_cal_state)
                      (C:beal_env->((complex)beal_wp_cmd#real->num)->real)
                      (U:real) (t:real) (small:(complex->bool)->bool)
                      (g:beal_rate) (e:real) (m:num) <=>
    beal_cal_state_regular k s q A st g e /\
    beal_cal_state_cost s q A st C
      (beal_cal_state_pure_test k s q A st U
         (t - beal_band_width (beal_spectral_input_band s))) <=
    beal_cal_state_cost s q A st C (beal_cal_state_pure_test k s q A st U t) -
    beal_band_width (beal_spectral_input_band s) *
    (&2 * beal_cal_state_b k s q A st -
     &(extension_degree (subfield_generated k {},k) I) *
     (beal_spectral_input_j k s + &2 * beal_band_len (beal_spectral_input_band s))) + e /\
    (!v. v IN tr_arith_fin_place k /\ v IN small
         ==> beal_cal_state_cost s q A st C
               (beal_cal_state_mix_test k s q A st U t v) <=
             beal_cal_state_cost s q A st C (beal_cal_state_pure_test k s q A st U t) +
             &(extension_degree (subfield_generated k {},k) I) *
             (&2 * beal_band_len (beal_spectral_input_band s) * t +
              beal_spectral_flag_w (beal_spectral_input_flag s v) *
              beal_spectral_input_s k s v) + e) /\
    beal_cal_state_cost s q A st C
      (beal_cal_state_taps k s q A st (beal_cal_act_pure k s U t)) <=
    beal_cal_state_cost s q A st C (beal_cal_state_pure_test k s q A st U t) -
    beal_cal_state_budget k s A st + beal_rate_r g (&40000) /\
    (!v. v IN tr_arith_fin_place k /\ v IN small
         ==> beal_cal_state_cost s q A st C
               (beal_cal_state_taps k s q A st
                  (beal_cal_act_mix k s U t v)) <=
             beal_cal_state_cost s q A st C (beal_cal_state_pure_test k s q A st U t) -
             beal_cal_state_budget k s A st + beal_rate_r g (&40000)) /\
    beal_cal_state_cost s q A st C
      (beal_wp_test_add (beal_cal_state_old_marks k s q A st)
         (beal_cal_state_taps k s q A st (beal_cal_act_idle k))) +
    beal_cal_state_res_cost k s A st (beal_cal_act_idle k) m
      (beal_rate_r g (&500000)) <=
    beal_cal_state_cost s q A st C
      (beal_wp_test_add
         (beal_wp_test_add (beal_cal_state_old_marks k s q A st)
            (beal_cal_state_taps k s q A st (beal_cal_act_idle k)))
         (beal_cal_state_reserve k s q A st (beal_cal_act_idle k) m
            (beal_rate_r g (&500000)))) + e`;;

let BEAL_CAL_STATE_GOOD_REGULAR = prove
 (`!k s q A st C U t small g e m.
        beal_cal_state_good k s q A st C U t small g e m
        ==> beal_cal_state_regular k s q A st g e`,
  ASM_SMT_TAC[beal_cal_state_good]);;

let BEAL_CAL_STATE_GOOD_PURE = prove
 (`!k s q A st C U t small g e m.
        beal_cal_state_good k s q A st C U t small g e m
        ==> beal_cal_state_cost s q A st C
              (beal_cal_state_pure_test k s q A st U
                 (t - beal_band_width (beal_spectral_input_band s))) <=
            beal_cal_state_cost s q A st C (beal_cal_state_pure_test k s q A st U t) -
            beal_band_width (beal_spectral_input_band s) *
            (&2 * beal_cal_state_b k s q A st -
             &(extension_degree (subfield_generated k {},k) I) *
             (beal_spectral_input_j k s + &2 * beal_band_len (beal_spectral_input_band s))) + e`,
  ASM_SMT_TAC[beal_cal_state_good]);;

let BEAL_CAL_STATE_GOOD_MIXED = prove
 (`!k s q A st C U t small g e m.
        beal_cal_state_good k s q A st C U t small g e m
        ==> (!v. v IN tr_arith_fin_place k /\ v IN small
                 ==> beal_cal_state_cost s q A st C
                       (beal_cal_state_mix_test k s q A st U t v) <=
                     beal_cal_state_cost s q A st C (beal_cal_state_pure_test k s q A st U t) +
                     &(extension_degree (subfield_generated k {},k) I) *
                     (&2 * beal_band_len (beal_spectral_input_band s) * t +
                      beal_spectral_flag_w (beal_spectral_input_flag s v) *
                      beal_spectral_input_s k s v) + e)`,
  ASM_SMT_TAC[beal_cal_state_good]);;

let BEAL_CAL_STATE_GOOD_PURE_BARE = prove
 (`!k s q A st C U t small g e m.
        beal_cal_state_good k s q A st C U t small g e m
        ==> beal_cal_state_cost s q A st C
              (beal_cal_state_taps k s q A st (beal_cal_act_pure k s U t)) <=
            beal_cal_state_cost s q A st C (beal_cal_state_pure_test k s q A st U t) -
            beal_cal_state_budget k s A st + beal_rate_r g (&40000)`,
  ASM_SMT_TAC[beal_cal_state_good]);;

let BEAL_CAL_STATE_GOOD_MIXED_BARE = prove
 (`!k s q A st C U t small g e m.
        beal_cal_state_good k s q A st C U t small g e m
        ==> (!v. v IN tr_arith_fin_place k /\ v IN small
                 ==> beal_cal_state_cost s q A st C
                       (beal_cal_state_taps k s q A st
                          (beal_cal_act_mix k s U t v)) <=
                     beal_cal_state_cost s q A st C (beal_cal_state_pure_test k s q A st U t) -
                     beal_cal_state_budget k s A st + beal_rate_r g (&40000))`,
  ASM_SMT_TAC[beal_cal_state_good]);;

let BEAL_CAL_STATE_GOOD_SHARP = prove
 (`!k s q A st C U t small g e m.
        beal_cal_state_good k s q A st C U t small g e m
        ==> beal_cal_state_cost s q A st C
              (beal_wp_test_add (beal_cal_state_old_marks k s q A st)
                 (beal_cal_state_taps k s q A st (beal_cal_act_idle k))) +
            beal_cal_state_res_cost k s A st (beal_cal_act_idle k) m
              (beal_rate_r g (&500000)) <=
            beal_cal_state_cost s q A st C
              (beal_wp_test_add
                 (beal_wp_test_add (beal_cal_state_old_marks k s q A st)
                    (beal_cal_state_taps k s q A st (beal_cal_act_idle k)))
                 (beal_cal_state_reserve k s q A st (beal_cal_act_idle k) m
                    (beal_rate_r g (&500000)))) + e`,
  ASM_SMT_TAC[beal_cal_state_good]);;

(* ------------------------------------------------------------------------- *)
(* Entropy calibration at the input s: beal_cal_calibrated k s C.            *)
(* ------------------------------------------------------------------------- *)

let beal_cal_calibrated = new_definition
 `beal_cal_calibrated (k:complex ring) (s:beal_input)
                      (C:beal_env->((complex)beal_wp_cmd#real->num)->real) <=>
    !U t. beal_band_width (beal_spectral_input_band s) < t /\ t < U /\
          (!v. v IN tr_arith_fin_place k
               ==> beal_spectral_flag_w (beal_spectral_input_flag s v) / &2 <
                   t) /\
          (!v. v IN tr_arith_fin_place k
               ==> t + beal_spectral_flag_w (beal_spectral_input_flag s v) /
                       &2 < U)
          ==> !small (M:num).
                FINITE small /\ small SUBSET tr_arith_fin_place k /\ 0 < M
                ==> ?r0. !r. beal_rate_le r0 r
                      ==> ?g0. !g. beal_rate_le g0 g
                            ==> ?(q:num) A st (m:num).
                                  FINITE A /\ ~(A = {}) /\
                                  beal_cal_state k s q A st /\
                                  0 < m /\ M divides m /\
                                  beal_cal_state_good k s q A st C U t small
                                    g (beal_rate_r r (-- &500)) m`;;

type_invention_error := false;;
