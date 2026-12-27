(* ========================================================================= *)
(* The geometric side of the finite comparison. The digit theorem            *)
(* (RH_CLOCK_DIGIT, from the splitting theorem RH_FAN_SPLITTING and the      *)
(* pulse theorem RH_RESONANCE_PULSE) gives full digit circuits for arbitrary *)
(* cold prices; the assembly theorem                                         *)
(* RH_DIGIT_SUM_UNBOUNDED_GAIN_OF_DIGIT_CIRCUITS gives the gain lower bound. *)
(*                                                                           *)
(*   RH_HAS_DIGIT_CIRCUITS   full digit circuits for arbitrary cold prices   *)
(*   RH_GAIN_LOWER_BOUND     the gain lower bound                            *)
(*                                                                           *)
(* Encoding (K = Q; RH/rh_comparison_gain.ml and                             *)
(* RH/rh_comparison_digit_circuit.ml): the cold price H is over a model      *)
(* kh:A ring of Q (number_field kh /\                                        *)
(* extension_degree (subfield_generated kh {},kh) I = 1), Jq over            *)
(* integer_mod_ring q; the phantom types K, B of the spectral algebras are   *)
(* arbitrary (the theorems are polymorphic in A, K, B). The pulse theorem    *)
(* is RH_RESONANCE_PULSE; the digit theorem is RH_CLOCK_DIGIT, which needs   *)
(* no splitting hypothesis (the splitting theorem RH_FAN_SPLITTING is cited  *)
(* where it is used, in RH_CLOCK_REALIZATION).                               *)
(* The gain lower bound has no constant of its own: RH_GAIN_LOWER_BOUND      *)
(* states it, under the binder kh:A ring: if kh is a model of Q, then        *)
(* rh_unbounded_gain q sa kh H Jq (:K) (:B) holds for every digit prime q    *)
(* with 1000000 <= q, valid scale parameters sa and cold prices H over kh    *)
(* and Jq over the integers mod q.                                           *)
(* RH_HAS_DIGIT_CIRCUITS also assumes valid scale parameters                 *)
(* (rh_primes_scale_params sa), which RH_CLOCK_DIGIT does not need.          *)
(*                                                                           *)
(* Overload priority: prioritize_real (stated in the preamble).              *)
(* ========================================================================= *)

type_invention_error := false;;
needs "RH/rh_clock_digit.ml";;
needs "RH/rh_comparison_digit_circuit.ml";;
needs "RH/rh_comparison_gain.ml";;
needs "RH/rh_digit_sum_unbounded_gain.ml";;
needs "RH/rh_read_free_cost.ml";;
needs "RH/rh_reflection_fan_theorem.ml";;
needs "RH/rh_resonance_pulse.ml";;
needs "RH/rh_read_cost_bounds.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

let RH_HAS_DIGIT_CIRCUITS = prove
 (`!q sa (kh:A ring) H Jq.
        number_field kh /\ extension_degree (subfield_generated kh {},kh) I = 1 /\
        rh_digit_prime q /\ 1000000 <= q /\ rh_primes_scale_params sa /\
        rh_cold_price kh H /\ rh_cold_price (integer_mod_ring q) Jq
        ==> rh_has_digit_circuits q sa kh H Jq (:K) (:B)`,
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[RH_CLOCK_DIGIT]);;

let RH_GAIN_LOWER_BOUND = prove
 (`!kh:A ring.
    number_field kh /\ extension_degree (subfield_generated kh {},kh) I = 1
    ==> !q. rh_digit_prime q /\ 1000000 <= q
        ==> !sa (H:plane_price)
               (Jq:plane_price_int).
              rh_primes_scale_params sa /\
              rh_cold_price kh H /\
              rh_cold_price (integer_mod_ring q) Jq
              ==> rh_unbounded_gain q sa kh H Jq (:K) (:B)`,
  ASM_SMT_TAC[RH_DIGIT_SUM_UNBOUNDED_GAIN_OF_DIGIT_CIRCUITS;
              RH_HAS_DIGIT_CIRCUITS]);;
