(* ========================================================================= *)
(* The geometric side of the finite comparison, for a general number field   *)
(* K. The digit theorem (ERH_CLOCK_DIGIT, from the splitting theorem         *)
(* ERH_FAN_SPLITTING and the pulse theorem ERH_RESONANCE_PULSE) gives full   *)
(* digit circuits for arbitrary cold prices; the assembly theorem            *)
(* ERH_DIGIT_SUM_UNBOUNDED_GAIN_OF_DIGIT_CIRCUITS gives the gain lower       *)
(* bound. General version of RH/rh_comparison_unbounded_gain.ml.             *)
(*                                                                           *)
(*   ERH_HAS_DIGIT_CIRCUITS   full digit circuits for arbitrary cold prices  *)
(*   ERH_GAIN_LOWER_BOUND     the gain lower bound                           *)
(*                                                                           *)
(* Encoding (RH/erh_comparison_gain.ml and                                   *)
(* RH/erh_comparison_digit_circuit.ml): the number field is kh:A ring, the   *)
(* digit prime Q with erh_digit_prime kh Q, the cold price H is over kh, Jq  *)
(* over integer_mod_ring q; the phantom types K, B of the spectral algebras  *)
(* are arbitrary (the theorems are polymorphic in A, K, B). The splitting    *)
(* theorem, the pulse theorem and the digit theorem are ERH_FAN_SPLITTING    *)
(* of RH/erh_reflection_fan_theorem.ml (at the types (:A) (:A) (:int)),      *)
(* ERH_RESONANCE_PULSE of RH/erh_resonance_pulse.ml and ERH_CLOCK_DIGIT of   *)
(* RH/erh_clock_digit.ml.                                                    *)
(* The gain lower bound has no constant of its own: ERH_GAIN_LOWER_BOUND     *)
(* states it (erh_unbounded_gain kh Q sa H Jq (:K) (:B) for all valid sa     *)
(* and all cold prices H, Jq).                                               *)
(* ERH_HAS_DIGIT_CIRCUITS also assumes valid scale parameters                *)
(* (rh_primes_scale_params sa), which ERH_CLOCK_DIGIT does not need.         *)
(*                                                                           *)
(* Overload priority: prioritize_real (stated in the preamble).              *)
(* ========================================================================= *)

type_invention_error := false;;
needs "RH/erh_comparison_digit_circuit.ml";;
needs "RH/erh_comparison_gain.ml";;
needs "RH/erh_digit_sum_unbounded_gain.ml";;
needs "RH/rh_read_free_cost.ml";;
needs "RH/erh_clock_digit.ml";;
needs "RH/erh_resonance_pulse.ml";;
needs "RH/erh_reflection_fan_theorem.ml";;
needs "RH/rh_read_cost_bounds.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

let ERH_HAS_DIGIT_CIRCUITS = prove
 (`!(kh:A ring) (Q:(A)erh_digit_prime_data) sa H Jq.
        erh_digit_prime kh Q /\ 1000000 <= erh_digit_prime_q Q /\
        rh_primes_scale_params sa /\
        rh_cold_price kh H /\
        rh_cold_price (integer_mod_ring (erh_digit_prime_q Q)) Jq
        ==> erh_has_digit_circuits kh Q sa H Jq (:K) (:B)`,
  ASM_SMT_TAC[ERH_CLOCK_DIGIT]);;

let ERH_GAIN_LOWER_BOUND = prove
 (`!(kh:A ring) (Q:(A)erh_digit_prime_data).
        erh_digit_prime kh Q /\ 1000000 <= erh_digit_prime_q Q
        ==> !sa (H:plane_price)
               (Jq:plane_price_int).
              rh_primes_scale_params sa /\
              rh_cold_price kh H /\
              rh_cold_price (integer_mod_ring (erh_digit_prime_q Q)) Jq
              ==> erh_unbounded_gain kh Q sa H Jq (:K) (:B)`,
  ASM_SMT_TAC[ERH_DIGIT_SUM_UNBOUNDED_GAIN_OF_DIGIT_CIRCUITS;
    ERH_HAS_DIGIT_CIRCUITS]);;
