(* ========================================================================= *)
(* Full digits. All the pieces of the clock upgrade together: with the fan   *)
(* splitting theorem, the pulse theorem and the finite read law, full digit  *)
(* circuits exist at all digit indices (RH_CLOCK_DIGIT).                     *)
(*                                                                           *)
(* Encoding (K = Q). The conclusion of RH_CLOCK_DIGIT is                     *)
(* rh_has_digit_circuits q sa kh H Jq (:K) (:B)                              *)
(* (RH/rh_comparison_digit_circuit.ml) for every model kh:A ring of Q        *)
(* (number_field kh and extension degree 1 over its prime field) and all     *)
(* phantom types K, B of the spectral algebras. Hypotheses:                  *)
(*  - the fan splitting theorem is no hypothesis: RH_FAN_SPLITTING           *)
(*    (RH/rh_reflection_fan_theorem.ml) is cited where it is used, in        *)
(*    RH_CLOCK_REALIZATION (RH/rh_clock_integer_realization.ml);             *)
(*  - the pulse theorem is no hypothesis: the proof cites the theorem        *)
(*    RH_RESONANCE_PULSE (RH/rh_resonance_pulse.ml, which this file also     *)
(*    needs) at kh and the phantom sets kty, bty;                            *)
(*  - the typing of q, kh, H, Jq: rh_digit_prime q, the model conditions on  *)
(*    kh, rh_cold_price kh H, rh_cold_price (integer_mod_ring q) Jq; and     *)
(*    1000000 <= q.                                                          *)
(* The scale parameters sa need no hypothesis: for invalid parameters there  *)
(* are no scales and the conclusion holds vacuously.                         *)
(* Proof: RH_CLOCK_UPGRADE_DIGIT (which cites RH_CLOCK_BITS_THM and          *)
(* RH_CLOCK_JOB_THM, RH/rh_clock_job_theorem.ml, itself) with the pulse      *)
(* theorem.                                                                  *)
(*                                                                           *)
(* Priority: prioritize_real (stated in the preamble).                       *)
(* ========================================================================= *)

type_invention_error := false;;
needs "ANT/numfield.ml";;
needs "RH/rh_comparison_digit_circuit.ml";;
needs "RH/rh_read_finite_read.ml";;
needs "RH/rh_reflection_fan_splitting.ml";;
needs "RH/rh_resonance_contract.ml";;
needs "RH/rh_clock_upgrade_finish.ml";;
needs "RH/rh_clock_job_theorem.ml";;
needs "RH/rh_clock_bits_result.ml";;
needs "RH/rh_resonance_pulse.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

let RH_CLOCK_DIGIT = prove
 (`!q sa (kh:A ring) H Jq (kty:K->bool) (bty:B->bool).
        number_field kh /\ extension_degree (subfield_generated kh {},kh) I = 1 /\
        rh_digit_prime q /\ 1000000 <= q /\
        rh_cold_price kh H /\ rh_cold_price (integer_mod_ring q) Jq
        ==> rh_has_digit_circuits q sa kh H Jq kty bty`,
  REPEAT STRIP_TAC THEN
  ASM_CASES_TAC `rh_primes_scale_params sa` THENL
   [ASM_SIMP_TAC[RH_CLOCK_UPGRADE_DIGIT; RH_RESONANCE_PULSE];
    REWRITE_TAC[rh_has_digit_circuits; rh_primes_scale_large] THEN
    EXISTS_TAC `0` THEN EXISTS_TAC `0` THEN ASM_REWRITE_TAC[rh_primes_scale]]);;
