(* ========================================================================= *)
(* The marker-attachment inequality beal_cal_taper k s C: the unmarked test  *)
(* with reserve and the marked test both keep the old markers; only the      *)
(* markers of the current level are toggled.                                 *)
(*                                                                           *)
(* Encoding (see Beal/beal_calibration_state.ml).                            *)
(* - The cost C is a function C:beal_env->test->real at the field type       *)
(*   complex, the type of a test price                                       *)
(*   (Beal/beal_window_price_test_price.ml); the cost of a test T on the     *)
(*   environment of the packet of the state st is                            *)
(*   C (beal_packet_env (beal_cal_state_ix s A) (beal_cal_state_p st)) T.    *)
(* - The proposition quantifies over the finite nonempty index sets A:       *)
(*   !q A st .. with FINITE A, ~(A = {}), beal_cal_state k s q A st. That    *)
(*   it holds for all sufficiently large rates g is                          *)
(*   ?g0. !g. beal_rate_le g0 g ==> ..                                       *)
(* - That D divides a power of the delta of the stage of the packet is       *)
(*   ring_divides O (ring_of_num O D) (ring_pow O delta n),                  *)
(*   O = ring_of_integers k (the form of Beal/beal_width_laws.ml); the       *)
(*   expectation of the depths is sum A d / &(CARD A).                       *)
(* Inputs: Beal/beal_calibration_state.ml.                                   *)
(* Arithmetic priority: real.                                                *)
(* ========================================================================= *)

type_invention_error := false;;
needs "Beal/pbeal_prelude.ml";;
needs "Beal/beal_prelude.ml";;
needs "Beal/beal_calibration_state.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* The marker-attachment inequality *)
let beal_cal_taper = new_definition
 `beal_cal_taper (k:complex ring) (s:beal_input)
                 (C:beal_env->((complex)beal_wp_cmd#real->num)->real) <=>
    ?m:num.
      ~(m = 0) /\
      ?g0. !g. beal_rate_le g0 g
        ==> !D:num. ~(D = 0) /\ m divides D
          ==> !(q:num) A st e U t.
                FINITE A /\ ~(A = {}) /\ beal_cal_state k s q A st /\
                e <= &1 /\ beal_cal_state_regular k s q A st g e /\
                (?n:num. ring_divides (ring_of_integers k)
                           (ring_of_num (ring_of_integers k) D)
                           (ring_pow (ring_of_integers k)
                              (beal_packet_stage_delta
                                 (beal_packet_stage (beal_cal_state_p st)))
                              n)) /\
                &0 <= t /\ t <= U /\ U <= beal_rate_r g (&12000)
                ==> C (beal_packet_env (beal_cal_state_ix s A)
                                       (beal_cal_state_p st))
                      (beal_wp_test_add
                         (beal_wp_test_add
                            (beal_cal_state_old_marks k s q A st)
                            (beal_cal_state_taps k s q A st
                               (beal_cal_act_pure k s U t)))
                         (beal_cal_state_reserve k s q A st
                            (beal_cal_act_pure k s U t) (D EXP 2)
                            (beal_rate_r g (&500000)))) /
                    beal_cal_state_denom q A st -
                    beal_cal_state_res_cost k s A st
                      (beal_cal_act_pure k s U t) (D EXP 2)
                      (beal_rate_r g (&500000)) +
                    &2 * &(extension_degree (subfield_generated k {},k) I) *
                    beal_band_len (beal_spectral_input_band s) *
                    (beal_cal_state_top st -
                     sum A (\x. beal_cal_state_d st x) / &(CARD A) - t) -
                    beal_rate_r g (-- &10000) <=
                    C (beal_packet_env (beal_cal_state_ix s A)
                                       (beal_cal_state_p st))
                      (beal_wp_test_add
                         (beal_cal_state_marks k s q A st)
                         (beal_cal_state_taps k s q A st
                            (beal_cal_act_pure k s U t))) /
                    beal_cal_state_denom q A st`;;

type_invention_error := false;;
