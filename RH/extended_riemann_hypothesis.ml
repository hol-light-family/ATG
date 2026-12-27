(* ========================================================================= *)
(* The extended Riemann hypothesis: the Dedekind zeta function of every      *)
(* number field.                                                             *)
(*                                                                           *)
(*   ERH_MAIN_CRITICAL_LINE:  |- erh_critical_line                           *)
(*      (every number field inside C, RH/erh_rational.ml)                    *)
(*   ERH_MAIN_DEDEKIND_ZETA_CRITICAL_LINE: for every number field k:A ring   *)
(*      there is an entire g with g(1) <> 0, g s = (s - 1) dedekind_zeta k s *)
(*      for Re s > 1, and every zero of g in 0 < Re s < 1 has Re s = 1/2.    *)
(*   ERH_MAIN_RIEMANN_HYPOTHESIS:  |- rh_riemann_hypothesis                  *)
(*      (the Riemann hypothesis once more, as the case K = Q)                *)
(*                                                                           *)
(* The proof follows the formal proof in Lean 4 published at                 *)
(* github.com/openai/math.                                                   *)
(*                                                                           *)
(* The assembly:                                                             *)
(*  - ERH_CRITICAL_LINE_OF_COMPARISON (RH/erh_comparison_critical_line.ml),  *)
(*    which states erh_critical_line outright: the four inputs are cited     *)
(*    inside its proof, not here:                                            *)
(*  - ERH_PRIMES_PRIME_TARGET (RH/erh_primes_theorem.ml);                    *)
(*  - ERH_HAS_DIGIT_PRIMES (RH/erh_primes_digit_exists.ml);                  *)
(*  - ERH_ARITHMETIC_BOUND (RH/erh_activation_theorem.ml), at the types of   *)
(*    the residue fields and spectral algebras that its proof fixes;         *)
(*  - ERH_GAIN_LOWER_BOUND (RH/erh_comparison_unbounded_gain.ml), which      *)
(*    holds at all types;                                                    *)
(* then the transfer from the number fields inside C to an abstract number   *)
(* field, ERH_CRITICAL_LINE_TRANSFER (RH/erh_transfer.ml).                   *)
(*                                                                           *)
(* ERH_MAIN_RIEMANN_HYPOTHESIS is a second proof of the theorem              *)
(* RH_MAIN_RIEMANN_HYPOTHESIS of RH/riemann_hypothesis.ml (the direct proof  *)
(* for K = Q, which this file does not load): erh_critical_line at the       *)
(* rationals inside C, subfield_generated complex_ring {} (ERH_RATIONAL_Q of *)
(* RH/erh_rational.ml), whose Dedekind zeta function is the Riemann zeta     *)
(* function (ERH_DEDEKIND_ZETA_RAT, same file), and then                     *)
(* RH_CRITICAL_LINE_RIEMANN_HYPOTHESIS (RH/rh_rational.ml).                  *)
(*                                                                           *)
(* Overload priority: complex (stated in the preamble).                      *)
(* ========================================================================= *)

type_invention_error := false;;
needs "Tensor/lib_prelude.ml";;
needs "RH/erh_comparison_critical_line.ml";;
needs "RH/erh_comparison_unbounded_gain.ml";;
needs "RH/erh_activation_theorem.ml";;
needs "RH/erh_primes_digit_exists.ml";;
needs "RH/erh_primes_theorem.ml";;
needs "RH/erh_transfer.ml";;
prioritize_num();;
prioritize_complex();;
type_invention_error := true;;

let ERH_MAIN_CRITICAL_LINE = prove
 (`erh_critical_line`,
  ACCEPT_TAC ERH_CRITICAL_LINE_OF_COMPARISON);;

let ERH_MAIN_DEDEKIND_ZETA_CRITICAL_LINE = prove
 (`!k:A ring.
        number_field k
        ==> ?g. g holomorphic_on (:complex) /\
                ~(g(Cx(&1)) = Cx(&0)) /\
                (!s. &1 < Re s ==> g s = (s - Cx(&1)) * dedekind_zeta k s) /\
                (!s. &0 < Re s /\ Re s < &1 /\ g s = Cx(&0)
                     ==> Re s = &1 / &2)`,
  ASM_SMT_TAC[ERH_CRITICAL_LINE_TRANSFER; erh_is_continuation]);;

let ERH_MAIN_RIEMANN_HYPOTHESIS = prove
 (`rh_riemann_hypothesis`,
  ASM_SMT_TAC[ERH_MAIN_CRITICAL_LINE; erh_critical_line; ERH_RATIONAL_Q;
    RH_CRITICAL_LINE_RIEMANN_HYPOTHESIS; rh_critical_line;
    ERH_DEDEKIND_ZETA_RAT]);;
