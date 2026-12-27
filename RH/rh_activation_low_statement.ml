(* ========================================================================= *)
(* Low sensors: interface. Eventually along the scales, every admissible     *)
(* configuration has low sensors with low total installation cost, bounded   *)
(* archimedean expenses, coverage for extracting the low residues, and tag m *)
(* certificates on the outputs under the eligibility conditions.             *)
(*                                                                           *)
(* This file binds no name: the statement is that of the theorem             *)
(* RH_ACTIVATION_LOW_SENSORS_LAW (RH/rh_activation_low_final.ml), and the    *)
(* notes below are about that statement.                                     *)
(*                                                                           *)
(* Encoding (K = Q; RH/rh_activation_sensor_law.ml,                          *)
(* RH/rh_activation_high_eligible.ml,                                        *)
(* RH/rh_activation_extraction_cover.ml, RH/rh_comparison_gain.ml).          *)
(*  - K = Q: no number field data is needed (O_K = Z); a pricing is pr with  *)
(*    rh_pricing integer_ring a pr, over integer_ring and a field a:A ring;  *)
(*    there is no Galois element (the outputs are the y j themselves); a     *)
(*    digit prime is q with rh_digit_prime q, and eventually along the       *)
(*    scales is rh_primes_scale_large q sa.                                  *)
(*  - The statement has the type variable A, the type of the field of the    *)
(*    pricing; the field and carrier types of the spectral algebras of       *)
(*    rh_admissible (RH/rh_comparison_gain.ml) are the two at which the      *)
(*    proof holds (see RH/rh_activation_low_final.ml).                       *)
(*  - The index types are fixed as in rh_unbounded_gain                      *)
(*    (RH/rh_comparison_gain.ml): the labels are the FINITE nonempty         *)
(*    carrier of V, the low signals are indexed by a FINITE set              *)
(*    J:idx->bool, with lows:idx->rh_low (typed: rh_low q                    *)
(*    (rh_view_carrier V) on J); the outputs are y:num->idx->int on lanes    *)
(*    j < n.                                                                 *)
(*  - The low sensors are a valid S:(idx,int)rh_activation_sensors; the      *)
(*    central price of V, the total charge, coverage, the archimedean        *)
(*    expenses and the tag m certificates under the eligibility conditions   *)
(*    are rh_price_center a (rh_pricing_price pr) V, rh_charge q J lows,     *)
(*    rh_activation_sensors_covers, rh_activation_sensors_charged and        *)
(*    rh_activation_high_eligible.                                           *)
(*                                                                           *)
(* Overload priority: prioritize_real (stated in the preamble).              *)
(* ========================================================================= *)

type_invention_error := false;;
needs "RH/rh_activation_sensor_law.ml";;
needs "RH/rh_activation_extraction_cover.ml";;
needs "RH/rh_activation_high_eligible.ml";;
needs "RH/rh_comparison_gain.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;
