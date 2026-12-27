(* ========================================================================= *)
(* The output and accumulator log widths of a digit prime, for a general     *)
(* number field K, the fitting conditions and their eventual validity at     *)
(* large scales. General version of RH/rh_digit_sum_estimates.ml.            *)
(*                                                                           *)
(*   erh_digit_sum_output_width kh Q m     the output log width              *)
(*   erh_digit_sum_acc_width kh Q s j      the accumulator log width         *)
(*   erh_digit_sum_fits kh Q D s           the fitting conditions            *)
(*   ERH_DIGIT_SUM_EVENTUALLY_FITS, ERH_DIGIT_SUM_EVENTUALLY_OUTPUT_WIDTH_LE *)
(*                                                                           *)
(* Of the K = Q version (RH/rh_digit_sum_estimates.ml) the following         *)
(* serve here as well, since they do not mention K or the digit prime:       *)
(* rh_digit_sum_extra, rh_digit_sum_slack, rh_digit_sum_credit, and the      *)
(* theorems RH_DIGIT_SUM_SLACK_NONNEG, RH_DIGIT_SUM_CREDIT_NONNEG,           *)
(* RH_DIGIT_SUM_CREDIT_END, RH_DIGIT_SUM_CREDIT_STEP_TAU (for the scales     *)
(* of erh_digit_prime_q Q) and RH_DIGIT_SUM_EVENTUALLY_EXTRA_DOMINATES.      *)
(*                                                                           *)
(* Encoding. The number field K is kh:A ring and a digit prime is            *)
(* Q:(A)erh_digit_prime_data with erh_digit_prime kh Q                       *)
(* (RH/erh_primes_digit_defs.ml); its rational prime q and its constants     *)
(* c and C are erh_digit_prime_q Q, erh_digit_prime_c kh Q                   *)
(* (log q / [K:Q]) and erh_digit_prime_cc Q. Scales and digits are those     *)
(* of RH/rh_primes_scale.ml and RH/rh_comparison_digit_index.ml for the      *)
(* rational prime q. erh_digit_sum_fits kh Q D s is the conjunction of       *)
(* the initial condition and the step condition (for every digit j).         *)
(* Eventually for natural numbers is written out (?M. !m. M <= m ==> ..).    *)
(* The theorems assume the validity erh_digit_prime kh Q (it includes        *)
(* number_field kh).                                                         *)
(* The proofs use the auxiliary lemmas of RH/rh_digit_sum_estimates.ml       *)
(* that do not depend on K (RH_DIGIT_SUM_LOW_BOUND,                          *)
(* RH_DIGIT_SUM_HIGH_BOUND, RH_DIGIT_SUM_ADD_EXP_LE, RH_DIGIT_SUM_EXTRA,     *)
(* RH_DIGIT_SUM_SCALE_FACTS and the eventual log bounds                      *)
(* RH_DIGIT_SUM_EVENTUALLY_LOG, RH_DIGIT_SUM_EVENTUALLY_SQRT_LOG).           *)
(*                                                                           *)
(* Priority: prioritize_real; naturals are typed.                            *)
(* ========================================================================= *)

type_invention_error := false;;
needs "ANT/numfield.ml";;
needs "RH/rh_comparison_digit_index.ml";;
needs "RH/erh_primes_digit_defs.ml";;
needs "RH/erh_primes_digit_basic.ml";;
needs "RH/rh_digit_sum_estimates.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* Log widths and the fitting conditions.                                    *)
(* ------------------------------------------------------------------------- *)

let erh_digit_sum_output_width = new_definition
 `erh_digit_sum_output_width (kh:A ring) (Q:(A)erh_digit_prime_data) (m:num) =
        (&m + &(rh_digit_sum_extra m)) * erh_digit_prime_c kh Q +
        &2 * erh_digit_prime_cc Q + log(&2)`;;

let erh_digit_sum_acc_width = new_definition
 `erh_digit_sum_acc_width (kh:A ring) (Q:(A)erh_digit_prime_data)
                          (s:rh_scale) (j:num) =
        &(rh_primes_scale_n s) * erh_digit_prime_c kh Q +
        rh_digit_sum_slack (rh_primes_scale_m s) +
        rh_digit_sum_credit (rh_primes_scale_n s) j`;;

let erh_digit_sum_fits = new_definition
 `erh_digit_sum_fits (kh:A ring) (Q:(A)erh_digit_prime_data) (D:num)
                     (s:rh_scale) <=>
        erh_digit_sum_output_width kh Q (rh_primes_scale_m s) <=
        erh_digit_sum_acc_width kh Q s (rh_primes_scale_m s) /\
        (!j. j IN rh_digit s
             ==> exp(erh_digit_sum_acc_width kh Q s j) +
                 exp(&j * erh_digit_prime_c kh Q +
                     (if rh_digit_low s j then &(rh_primes_scale_m s)
                      else &1) *
                     log(rh_digit_big_r s j) pow D) <=
                 exp(erh_digit_sum_acc_width kh Q s (j + 1)))`;;

(* ------------------------------------------------------------------------- *)
(* Eventual estimates.                                                       *)
(* ------------------------------------------------------------------------- *)

let ERH_DIGIT_SUM_EVENTUALLY_OUTPUT_WIDTH_LE = prove
 (`!(kh:A ring) (Q:(A)erh_digit_prime_data) C.
        erh_digit_prime kh Q /\ erh_digit_prime_c kh Q < C
        ==> ?M. !m. M <= m
                    ==> erh_digit_sum_output_width kh Q m <=
                        &m * erh_digit_prime_c kh Q + C * sqrt(log(&m))`,
  ASM_SIMP_TAC[erh_digit_sum_output_width; RH_DIGIT_SUM_OUTPUT_WIDTH_BOUND;
    ERH_DIGIT_PRIME_C_POS]);;

let ERH_DIGIT_SUM_EVENTUALLY_FITS = prove
 (`!(kh:A ring) (Q:(A)erh_digit_prime_data) sa D.
        erh_digit_prime kh Q
        ==> rh_primes_scale_large (erh_digit_prime_q Q) sa
              (\s. erh_digit_sum_fits kh Q D s)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP ERH_DIGIT_PRIME_C_POS) THEN
  REWRITE_TAC[erh_digit_sum_fits; erh_digit_sum_acc_width] THEN
  MATCH_MP_TAC RH_DIGIT_SUM_FITS_OF_OUTPUT_WIDTH THEN
  ASM_SMT_TAC[ERH_DIGIT_SUM_EVENTUALLY_OUTPUT_WIDTH_LE]);;
