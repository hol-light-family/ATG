(* ========================================================================= *)
(* A window containing the peak region of a sensor: conditions making the    *)
(* tent profile strictly negative outside a window and strictly below a      *)
(* peak bound, with room at the left endpoint to use it as a cutoff.         *)
(*                                                                           *)
(* Encoding. Tents are those of RH/rh_activation_sensor_tent.ml. The         *)
(* window conditions are the predicate rh_activation_tent_window t d u peak, *)
(* a conjunction of six conditions.                                          *)
(*                                                                           *)
(* Priority: prioritize_real.                                                *)
(* ========================================================================= *)

type_invention_error := false;;
needs "RH/rh_activation_sensor_tent.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

let rh_activation_tent_window = new_definition
 `rh_activation_tent_window (t:rh_activation_tent) (d:real) (u:real)
                            (peak:real) <=>
        &0 < d /\ d < u /\
        rh_activation_tent_f t d < &0 /\
        rh_activation_tent_f t d < rh_activation_tent_g t d /\
        rh_activation_tent_g t u < &0 /\
        (!s. rh_activation_tent_w t s < peak)`;;
