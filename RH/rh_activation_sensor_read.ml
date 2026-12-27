(* ========================================================================= *)
(* The read of a sensor. If the family S has the tent t on the signal z, the *)
(* sensor system of S reads the genuine signal z with the mask profile of t  *)
(* (RH_ACTIVATION_SENSORS_HAS_READ).                                         *)
(*                                                                           *)
(* Encoding (RH/rh_activation_sensor_defs.ml,                                *)
(* RH/rh_activation_mask_price_read.ml). That S has the tent t on the        *)
(* signal z is rh_activation_sensors_has S z t; the read is rh_bose_read r   *)
(* (rh_activation_sensors_bose r S V) (rh_signal_c r (rh_view_carrier V) z)  *)
(* (rh_mask_profile (rh_activation_tent_mask t)); the typing of S is         *)
(* rh_activation_sensors_over r (rh_view_carrier V) S.                       *)
(*                                                                           *)
(* Overload priority: prioritize_real (stated in the preamble).              *)
(* ========================================================================= *)

type_invention_error := false;;
needs "RH/rh_activation_sensor_defs.ml";;
needs "RH/rh_activation_mask_price_read.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

let RH_ACTIVATION_SENSORS_HAS_READ = prove
 (`!(r:A ring) (S:(idx,A)rh_activation_sensors) (z:idx->A)
    (t:rh_activation_tent) (V:(real^2)view).
        rh_activation_sensors_over r (rh_view_carrier V) S /\
        rh_activation_sensors_has S z t
        ==> rh_bose_read r (rh_activation_sensors_bose r S V)
              (rh_signal_c r (rh_view_carrier V) z)
              (rh_mask_profile (rh_activation_tent_mask t))`,
  ASM_SMT_TAC[rh_activation_sensors_over; rh_activation_sensors_has;
    rh_activation_sensors; rh_activation_sensors_bose;
    rh_activation_sensors_masks; RH_VIEW_READ_MASK_BOSE;
    RH_ACTIVATION_TENT_MASK_VALID]);;
