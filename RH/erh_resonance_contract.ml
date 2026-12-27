(* ========================================================================= *)
(* The statement of the pulse theorem (a variant of the pulse theorem of     *)
(* the ERH paper), for a general number field K. General version of          *)
(* RH/rh_resonance_contract.ml. For every number field K and digit prime Q   *)
(* of K with rational prime q >= 10^6, scale parameters and cold prices H,   *)
(* J: full digit circuits at the low digits (erh_resonance_can_low_digit,    *)
(* the low half of erh_has_digit_circuits) and seeds for upgrading at the    *)
(* high digits (erh_resonance_can_seed of RH/erh_resonance_seed_defs.ml).    *)
(*                                                                           *)
(*   erh_resonance_can_low_digit kh Q sa H Jq (:K) (:B)                      *)
(*                                full digit circuits at the low digits      *)
(*                                                                           *)
(* Encoding (RH/erh_comparison_digit_circuit.ml and                          *)
(* RH/erh_comparison_low_signal.ml; RH/erh_primes_digit_defs.ml;             *)
(* RH/erh_resonance_seed_defs.ml).                                           *)
(*  - The number field is kh:A ring, a digit prime Q:(A)erh_digit_prime_data *)
(*    with erh_digit_prime kh Q (it includes number_field kh); its rational  *)
(*    prime q is erh_digit_prime_q Q.                                        *)
(*  - erh_resonance_can_low_digit is erh_has_digit_circuits restricted to    *)
(*    the low digits (rh_digit_low s j): the same existential (the labels    *)
(*    are the FINITE nonempty carrier of V, the index set is a FINITE set    *)
(*    J:idx->bool with lows:idx->(A)erh_low valid on J, the observable ob    *)
(*    and the tagged signal z are of type num->idx->A, typed inside          *)
(*    erh_full_digit), the same explicit form of for all large lane counts   *)
(*    (?N. !n. N <= n ==> ...), the same phantom arguments (:K) (:B) of      *)
(*    erh_full_digit (types of the fields and spectral algebras of the tag   *)
(*    tests).                                                                *)
(*  - The pulse theorem is no proposition of its own: it is the statement    *)
(*    of the theorem ERH_RESONANCE_PULSE of RH/erh_resonance_pulse.ml. It    *)
(*    quantifies over number fields: the statement has a binder              *)
(*    (aty:A->bool) that it does not name and quantifies over all kh:A ring  *)
(*    and digit primes Q of kh. The conditions on Q, sa, H and Jq are        *)
(*    explicit (erh_digit_prime kh Q, 1000000 <= erh_digit_prime_q Q,        *)
(*    rh_primes_scale_params sa, rh_cold_price kh H,                         *)
(*    rh_cold_price (integer_mod_ring (erh_digit_prime_q Q)) Jq). The        *)
(*    theorem holds for all A, K and B.                                      *)
(* Arithmetic priority: real.                                                *)
(* ========================================================================= *)

type_invention_error := false;;
needs "ANT/numfield.ml";;
needs "RH/erh_comparison_digit_circuit.ml";;
needs "RH/erh_resonance_seed_defs.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

let erh_resonance_can_low_digit = new_definition
 `erh_resonance_can_low_digit (kh:A ring) (Q:(A)erh_digit_prime_data)
      (sa:num#real) (H:plane_price)
      (Jq:plane_price_int)
      (kty:K->bool) (bty:B->bool) <=>
    ?C:num.
      rh_primes_scale_large (erh_digit_prime_q Q) sa
        (\s. !j Fp. j IN rh_digit s /\ rh_digit_low s j /\
                    rh_aperture_profile (rh_profile_fun Fp)
                    ==> ?N:num. !n. N <= n
                          ==> ?(V:(real^2)view) (J:idx->bool)
                               (lows:idx->(A)erh_low) (ob:num->idx->A)
                               (z:num->idx->A).
                                FINITE (rh_view_carrier V) /\
                                ~(rh_view_carrier V = {}) /\
                                FINITE J /\
                                (!i. i IN J
                                     ==> erh_low kh Q (rh_view_carrier V)
                                                 (lows i)) /\
                                erh_full_digit kh Q H Jq C s j Fp V J lows n
                                               ob z kty bty)`;;
