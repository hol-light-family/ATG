(* ========================================================================= *)
(* Extraction: sensor coverage hypotheses, an eventual version of the        *)
(* multiplicative fundamental-domain covering condition in the Frobenius     *)
(* read lemma; small tents (all slopes on a bounded segment).                *)
(*                                                                           *)
(* Encoding. Tents and sensors are those of                                  *)
(* RH/rh_activation_sensor_tent.ml. A small tent is                          *)
(* rh_activation_tent_small t C (the head and side slopes for indices in     *)
(* the index sets of t). Coverage is rh_activation_sensors_covers S z q v    *)
(* and coverage by small tents is                                            *)
(* rh_activation_sensors_covers_small S z q v C; eventually (on the reals)   *)
(* is explicit: for all s at least some s0. The tents of the two             *)
(* definitions are tents of the family (rh_activation_sensors_has), valid    *)
(* when the family is.                                                       *)
(*                                                                           *)
(* Priority: prioritize_real.                                                *)
(* ========================================================================= *)

type_invention_error := false;;
needs "RH/rh_activation_sensor_tent.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

let rh_activation_tent_small = new_definition
 `rh_activation_tent_small (t:rh_activation_tent) (C:real) <=>
        abs(FST(rh_activation_tent_row t)) <= C /\
        (!i. i IN rh_activation_tent_i t
             ==> abs(FST(rh_activation_tent_head t i)) <= C) /\
        (!j. j IN rh_activation_tent_j t
             ==> abs(FST(rh_activation_tent_side t j)) <= C)`;;

let rh_activation_sensors_covers = new_definition
 `rh_activation_sensors_covers (S:(L,R)rh_activation_sensors) (z:L->R) (q:num)
                               (v:real) <=>
        ?s0. !s. s0 <= s
                 ==> ?n t. rh_activation_sensors_has S z t /\
                           v * (s / &q pow n) <=
                           rh_activation_tent_w t (s / &q pow n)`;;

let rh_activation_sensors_covers_small = new_definition
 `rh_activation_sensors_covers_small (S:(L,R)rh_activation_sensors) (z:L->R)
                                     (q:num) (v:real) (C:real) <=>
        ?s0. !s. s0 <= s
                 ==> ?n t. rh_activation_sensors_has S z t /\
                           rh_activation_tent_small t C /\
                           v * (s / &q pow n) <=
                           rh_activation_tent_w t (s / &q pow n)`;;

let RH_ACTIVATION_SENSORS_COVERS_MONO = prove
 (`!(S:(L,R)rh_activation_sensors) S' z q v.
        rh_activation_sensors_covers S z q v /\
        (!z t. rh_activation_sensors_has S z t
               ==> rh_activation_sensors_has S' z t)
        ==> rh_activation_sensors_covers S' z q v`,
  ASM_SMT_TAC[rh_activation_sensors_covers]);;
