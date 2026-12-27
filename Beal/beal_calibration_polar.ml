(* ========================================================================= *)
(* The price of an unmarked move (retaining older marks) including a         *)
(* reserve, minus the capacity budget for that reserve; and the predicate    *)
(* beal_cal_polar k s C: the polar lower bound that compares twice the idle  *)
(* move with the pure move and its opposite.                                 *)
(*                                                                           *)
(*   beal_cal_state_res_net k s q A st C a m H                               *)
(*                                 the price minus the budget                *)
(*   beal_cal_polar k s C          the polar lower bound                     *)
(*                                                                           *)
(* Encoding (see Beal/beal_calibration_state.ml, _calibrated.ml).            *)
(* - Everything is at the type complex (k:complex ring, s:beal_input); a     *)
(*   test price is C:beal_env->test->real, written out at the field type     *)
(*   complex (the abbreviation beal_wp_test_price contains the type          *)
(*   variable K); an action a has the type (idx->idx->complex)#(idx->real),  *)
(*   written out likewise.                                                   *)
(* - beal_cal_polar k s C is a PREDICATE on the input s and the price C that *)
(*   quantifies over all finite index sets A, with !q A st U t tt m M H. and *)
(*   the hypotheses ~(q = 0), FINITE A, ~(A = {}), beal_cal_state k s q A st *)
(*   and beal_cal_trans k s tt. It is proved for the cold price of a system  *)
(*   in Beal/beal_calibration_polar_proof.ml (BEAL_CAL_POLAR) and is a       *)
(*   hypothesis in Beal/beal_calibration_tree_close.ml and                   *)
(*   Beal/beal_calibration_tree_select.ml, as beal_cal_moves_api,            *)
(*   beal_cal_taper, beal_cal_sweep_upper.                                   *)
(* - The logarithm of N is log (&(beal_cal_trans_n tt)): the validity of tt  *)
(*   has 0 < N (the form of BEAL_CAL_MOVES_API_NEG in                        *)
(*   Beal/beal_calibration_move_bounds.ml, with which the bound is combined  *)
(*   in Beal/beal_calibration_tree_close.ml). The degree of the field is     *)
(*   extension_degree (subfield_generated k {},k) I; divisibility is         *)
(*   (m * N) divides M on num.                                               *)
(* - The sum of the three tests (the old marks, the taps of a, the reserve   *)
(*   of a, m, H) is beal_wp_test_add (beal_wp_test_add old taps) reserve     *)
(*   (the term of BEAL_CAL_STATE_GOOD_SHARP in                               *)
(*   Beal/beal_calibration_calibrated.ml).                                   *)
(* The file has the two definitions and no theorem.                          *)
(* Inputs: Beal/beal_calibration_move_bounds.ml (beal_cal_trans,             *)
(* beal_cal_act_neg), Beal/beal_calibration_calibrated.ml                    *)
(* (beal_cal_state_cost).                                                    *)
(* Arithmetic priority: real.                                                *)
(* ========================================================================= *)

type_invention_error := false;;
needs "Beal/pbeal_prelude.ml";;
needs "Beal/beal_prelude.ml";;
needs "Beal/beal_calibration_move_bounds.ml";;
needs "Beal/beal_calibration_calibrated.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* The price of an unmarked move (retaining older marks) including a         *)
(* reserve, minus the capacity budget for that reserve                       *)
let beal_cal_state_res_net = new_definition
 `beal_cal_state_res_net (k:complex ring) (s:beal_input) (q:num)
                         (A:idx->bool) (st:beal_cal_state)
                         (C:beal_env->((complex)beal_wp_cmd#real->num)->real)
                         (a:(idx->idx->complex)#(idx->real)) (m:num)
                         (H:real) =
    beal_cal_state_cost s q A st C
      (beal_wp_test_add
         (beal_wp_test_add (beal_cal_state_old_marks k s q A st)
                           (beal_cal_state_taps k s q A st a))
         (beal_cal_state_reserve k s q A st a m H)) -
    beal_cal_state_res_cost k s A st a m H`;;

(* The polar lower bound *)
let beal_cal_polar = new_definition
 `beal_cal_polar (k:complex ring) (s:beal_input)
                 (C:beal_env->((complex)beal_wp_cmd#real->num)->real) <=>
    !(q:num) A st U t tt (m:num) (M:num) H.
        ~(q = 0) /\ FINITE A /\ ~(A = {}) /\
        beal_cal_state k s q A st /\ beal_cal_trans k s tt /\
        &0 <= t /\ t <= U /\
        (!x. x IN A ==> beal_cal_state_d st x + U <= H) /\
        ~(M = 0) /\ (m * beal_cal_trans_n tt) divides M
        ==> &2 * beal_cal_state_res_net k s q A st C (beal_cal_act_idle k) M H +
            (U - t) * &2 *
            &(extension_degree (subfield_generated k {},k) I) *
            log (&(beal_cal_trans_n tt)) <=
            beal_cal_state_res_net k s q A st C (beal_cal_act_pure k s U t) m H +
            beal_cal_state_cost s q A st C
              (beal_wp_test_add (beal_cal_state_old_marks k s q A st)
                 (beal_cal_state_taps k s q A st
                    (beal_cal_act_neg k U t tt)))`;;

type_invention_error := false;;
