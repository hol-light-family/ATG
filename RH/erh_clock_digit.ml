(* ========================================================================= *)
(* Full digits for a general number field K. All the pieces of the clock     *)
(* upgrade together: with the fan splitting theorem, the pulse theorem and   *)
(* the finite read law, full digit circuits exist at all digit indices       *)
(* (ERH_CLOCK_DIGIT). General version of RH/rh_clock_digit.ml (K = Q).       *)
(*                                                                           *)
(* Encoding. The number field K is kh:A ring (any type A); the conclusion of *)
(* ERH_CLOCK_DIGIT is erh_has_digit_circuits kh Q sa H Jq (:K) (:B)          *)
(* (RH/erh_comparison_digit_circuit.ml) for all phantom types K, B of the    *)
(* spectral algebras. Hypotheses:                                            *)
(*  - the fan splitting theorem is no hypothesis: ERH_CLOCK_JOB_THM holds    *)
(*    without it (the splitting theorem is cited inside the realization),    *)
(*    for the number fields on the type A of kh and the cold price types of  *)
(*    H and Jq;                                                              *)
(*  - the pulse theorem is no hypothesis: the proof cites the theorem        *)
(*    ERH_RESONANCE_PULSE (RH/erh_resonance_pulse.ml, which this file also   *)
(*    needs) at the type A of kh and the phantom types kty, bty;             *)
(*  - the typing of Q, H, Jq: erh_digit_prime kh Q (which includes           *)
(*    number_field kh), rh_cold_price kh H, rh_cold_price (integer_mod_ring  *)
(*    q) Jq for q = erh_digit_prime_q Q; and 1000000 <= q.                   *)
(* The scale parameters sa need no hypothesis: for invalid parameters there  *)
(* are no scales and the conclusion holds vacuously.                         *)
(* Proof: ERH_CLOCK_UPGRADE_DIGIT (which cites ERH_CLOCK_BITS_THM and        *)
(* ERH_CLOCK_JOB_THM, RH/erh_clock_job_theorem.ml, itself) with the pulse    *)
(* theorem.                                                                  *)
(*                                                                           *)
(* Priority: prioritize_real (stated in the preamble).                       *)
(* ========================================================================= *)

type_invention_error := false;;
needs "ANT/numfield.ml";;
needs "RH/erh_comparison_digit_circuit.ml";;
needs "RH/rh_read_finite_read.ml";;
needs "RH/erh_reflection_fan_splitting.ml";;
needs "RH/erh_resonance_contract.ml";;
needs "RH/erh_clock_upgrade_finish.ml";;
needs "RH/erh_clock_job_theorem.ml";;
needs "RH/erh_clock_bits_result.ml";;
needs "RH/erh_resonance_pulse.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

let ERH_CLOCK_DIGIT = prove
 (`!(kh:A ring) Q sa H Jq (kty:K->bool) (bty:B->bool).
        erh_digit_prime kh Q /\ 1000000 <= erh_digit_prime_q Q /\
        rh_cold_price kh H /\
        rh_cold_price (integer_mod_ring (erh_digit_prime_q Q)) Jq
        ==> erh_has_digit_circuits kh Q sa H Jq kty bty`,
  REPEAT STRIP_TAC THEN
  ASM_CASES_TAC `rh_primes_scale_params sa` THENL
   [ASM_SMT_TAC[ERH_CLOCK_UPGRADE_DIGIT; ERH_RESONANCE_PULSE];
    REWRITE_TAC[erh_has_digit_circuits; rh_primes_scale_large] THEN
    EXISTS_TAC `0` THEN EXISTS_TAC `0` THEN ASM_REWRITE_TAC[rh_primes_scale]]);;
