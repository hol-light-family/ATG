(* ========================================================================= *)
(* The extraction interface, the statement for K = Q. Sensors covering the   *)
(* low signals at the digit prime and the outputs (small tents) at an        *)
(* auxiliary prime p with m^2 <= log p recover the low residues and the      *)
(* exact outputs: the digit-characteristic price of the tensor with all      *)
(* copies is at most the barred sensor pressure plus n eps, for all large    *)
(* m, uniformly in lanes, labels, lows and the auxiliary prime, both primes  *)
(* coming with residue prices (rh_activation_extraction_is_reduction).       *)
(*                                                                           *)
(*   (no name is bound here: the statement is the theorem                    *)
(*   RH_ACTIVATION_EXTRACTION_LAW of RH/rh_activation_extraction_final.ml;   *)
(*   this file has the notes on its encoding and loads the files of its      *)
(*   notions)                                                                *)
(*                                                                           *)
(* Encoding (K = Q; RH/rh_activation_extraction_reduction.ml,                *)
(* RH/rh_activation_sample.ml, RH/rh_activation_sensor_defs.ml,              *)
(* RH/rh_activation_extraction_cover.ml, RH/rh_comparison_gain.ml).          *)
(*  - The theorem is polymorphic in the types A of the field a:A ring of     *)
(*    the cold price H and K of the number field k:K ring (with              *)
(*    number_field k; the map from K to A is i:K->A with                     *)
(*    ring_homomorphism (k,a) i). K = Q: the integers are integer_ring, the  *)
(*    global price is rh_cold_price_global a H k i (a pricing over           *)
(*    integer_ring), the residue map of the digit prime q is                 *)
(*    rh_digit_prime_res q, a reduction modulo the auxiliary prime p is      *)
(*    rho:int->int with ring_homomorphism (integer_ring,integer_mod_ring p)  *)
(*    rho, with the hypothesis prime p; cold prices over the integers modulo *)
(*    q are value functions with rh_cold_price (integer_mod_ring q).         *)
(*  - For all large m is: for all m at least some N. The logarithm of p is   *)
(*    log(&p) (p prime).                                                     *)
(*  - The index types are fixed as in rh_unbounded_gain                      *)
(*    (RH/rh_comparison_gain.ml): the labels are the FINITE nonempty         *)
(*    carrier of V, the lows are indexed by a FINITE set J:idx->bool, with   *)
(*    lows:idx->rh_low (typed on J), the outputs are z:num->idx->int on      *)
(*    lanes j < n; the sensors S are valid (idx,int)rh_activation_sensors.   *)
(*    The price on the left is rh_price_center (integer_mod_ring q) Jq       *)
(*    (rh_view_with_final q V J lows n z); covering, covering by small tents *)
(*    and the width bound are rh_activation_sensors_covers,                  *)
(*    rh_activation_sensors_covers_small and rh_width_le.                    *)
(*                                                                           *)
(* Overload priority: prioritize_real (stated in the preamble).              *)
(* ========================================================================= *)

type_invention_error := false;;
needs "RH/rh_activation_extraction_cover.ml";;
needs "RH/rh_activation_extraction_reduction.ml";;
needs "RH/rh_activation_sensor_defs.ml";;
needs "RH/rh_activation_sample.ml";;
needs "RH/rh_comparison_gain.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;
