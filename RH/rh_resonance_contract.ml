(* ========================================================================= *)
(* The statement of the pulse theorem (a variant of the pulse theorem of     *)
(* the ERH paper): for every digit prime q >= 10^6, scale parameters and     *)
(* cold prices H, J, full digit circuits at the low digits                   *)
(* (rh_resonance_can_low_digit, the low half of rh_has_digit_circuits) and   *)
(* seeds for upgrading at the high digits (rh_resonance_can_seed of          *)
(* RH/rh_resonance_seed_defs.ml).                                            *)
(*                                                                           *)
(*   rh_resonance_can_low_digit q sa kh H Jq (:K) (:B)                       *)
(*                                full digit circuits at the low digits      *)
(*                                                                           *)
(* Encoding (K = Q; conventions of RH/rh_comparison_digit_circuit.ml and     *)
(* RH/rh_comparison_gain.ml, and of RH/rh_resonance_seed_defs.ml).           *)
(*  - rh_resonance_can_low_digit is rh_has_digit_circuits restricted to the  *)
(*    low digits (rh_digit_low s j): the same existential (the labels are    *)
(*    the FINITE nonempty carrier of V, the index set is a FINITE set        *)
(*    J:idx->bool with lows:idx->rh_low valid on J), the same explicit form  *)
(*    of for all large lane counts (?N. !n. N <= n ==> ...), the same        *)
(*    phantom arguments (:K) (:B) of rh_full_digit (types of the fields and  *)
(*    spectral algebras of the tag tests).                                   *)
(*  - The pulse theorem is no proposition of its own: it is the statement of *)
(*    the theorem RH_RESONANCE_PULSE of RH/rh_resonance_pulse.ml, under the  *)
(*    binders (kh:A ring) (kty:K->bool) (bty:B->bool). Its antecedent says   *)
(*    that kh is a model of Q (number_field kh and extension degree 1 over   *)
(*    its prime field); the conditions on q, sa, H and Jq are explicit       *)
(*    (rh_digit_prime q, 1000000 <= q, rh_primes_scale_params sa,            *)
(*    rh_cold_price kh H, rh_cold_price (integer_mod_ring q) Jq); the        *)
(*    conclusion is rh_resonance_can_low_digit and rh_resonance_can_seed     *)
(*    (RH/rh_resonance_seed_defs.ml) at q, sa, kh, H, Jq and the phantom     *)
(*    sets kty, bty. The theorem holds for all kh, K and B.                  *)
(* Arithmetic priority: real.                                                *)
(* ========================================================================= *)

type_invention_error := false;;
needs "ANT/numfield.ml";;
needs "RH/rh_comparison_digit_circuit.ml";;
needs "RH/rh_resonance_seed_defs.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

let rh_resonance_can_low_digit = new_definition
 `rh_resonance_can_low_digit (q:num) (sa:num#real) (kh:A ring)
      (H:plane_price)
      (Jq:plane_price_int)
      (kty:K->bool) (bty:B->bool) <=>
    ?C:num.
      rh_primes_scale_large q sa
        (\s. !j Fp. j IN rh_digit s /\ rh_digit_low s j /\
                    rh_aperture_profile (rh_profile_fun Fp)
                    ==> ?N:num. !n. N <= n
                          ==> ?(V:(real^2)view) (J:idx->bool)
                               (lows:idx->rh_low) (ob:num->idx->int)
                               (z:num->idx->int).
                                FINITE (rh_view_carrier V) /\
                                ~(rh_view_carrier V = {}) /\
                                FINITE J /\
                                (!i. i IN J
                                     ==> rh_low q (rh_view_carrier V)
                                                (lows i)) /\
                                rh_full_digit q kh H Jq C s j Fp V J lows n
                                              ob z kty bty)`;;
