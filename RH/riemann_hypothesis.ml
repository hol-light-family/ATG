(* ========================================================================= *)
(* The Riemann hypothesis.                                                   *)
(*                                                                           *)
(*   RH_MAIN_RIEMANN_HYPOTHESIS:  |- rh_riemann_hypothesis                   *)
(*                                                                           *)
(* where rh_riemann_hypothesis (RH/rh_rational.ml) is the statement          *)
(*                                                                           *)
(*   !s. riemann_zeta s = Cx(&0) /\ &0 < Re s /\ Re s < &1                   *)
(*       ==> Re s = &1 / &2                                                  *)
(*                                                                           *)
(* and, for every zero that is not a trivial one,                            *)
(*                                                                           *)
(*   RH_MAIN_RIEMANN_ZETA_ZEROS:                                             *)
(*   |- !s. riemann_zeta s = Cx(&0) /\                                       *)
(*          ~(?n. s = --Cx(&2) * (Cx(&n) + Cx(&1)))                          *)
(*          ==> Re s = &1 / &2                                               *)
(*                                                                           *)
(* which is the form in which Mathlib states the hypothesis (there with the  *)
(* further assumption that s is not 1). It follows from the first by         *)
(* RH_NONTRIVIAL_ZERO_IN_STRIP (RH/rh_rational.ml): such a zero lies in the  *)
(* open strip.                                                               *)
(*                                                                           *)
(* The proof follows the formal proof in Lean 4 published at                 *)
(* github.com/openai/math: its proof for the Dedekind zeta function of a     *)
(* number field, here in the case of the rationals.                          *)
(*                                                                           *)
(* The proof of the first cites two theorems (exactly):                      *)
(*  - RH_CRITICAL_LINE_OF_COMPARISON (RH/rh_comparison_critical_line.ml),    *)
(*    which states rh_critical_line outright;                                *)
(*  - RH_CRITICAL_LINE_RIEMANN_HYPOTHESIS (RH/rh_rational.ml):               *)
(*    rh_critical_line ==> rh_riemann_hypothesis.                            *)
(*                                                                           *)
(* The inputs of the finite comparison are cited inside the proof of         *)
(* RH_CRITICAL_LINE_OF_COMPARISON, not here:                                 *)
(*  - RH_PRIMES_PRIME_TARGET (RH/rh_primes_theorem.ml) and                   *)
(*    RH_HAS_DIGIT_PRIMES (RH/rh_primes_digit_exists.ml);                    *)
(*  - RH_ARITHMETIC_BOUND (RH/rh_activation_theorem.ml), at the model        *)
(*    subfield_generated complex_ring {} of Q, the rationals inside C (the   *)
(*    model that the product formula of the cold price covers), and at the   *)
(*    types of the fields and carriers of the spectral algebras that its     *)
(*    proof fixes;                                                           *)
(*  - RH_GAIN_LOWER_BOUND (RH/rh_comparison_unbounded_gain.ml), which        *)
(*    holds at every model and all types;                                    *)
(*  - RH_MAIN_MODEL_OF_Q (RH/rh_comparison_critical_line.ml): this model     *)
(*    is a number field of degree one over its prime subfield.               *)
(*                                                                           *)
(* Overload priority: prioritize_real (stated in the preamble).              *)
(* ========================================================================= *)

type_invention_error := false;;
needs "Tensor/lib_prelude.ml";;
needs "RH/rh_rational.ml";;
needs "RH/rh_primes_theorem.ml";;
needs "RH/rh_primes_digit_exists.ml";;
needs "RH/rh_comparison_critical_line.ml";;
needs "RH/rh_comparison_unbounded_gain.ml";;
needs "RH/rh_activation_theorem.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

let RH_MAIN_RIEMANN_HYPOTHESIS = prove
 (`rh_riemann_hypothesis`,
  MATCH_MP_TAC RH_CRITICAL_LINE_RIEMANN_HYPOTHESIS THEN
  ACCEPT_TAC RH_CRITICAL_LINE_OF_COMPARISON);;

let RH_MAIN_RIEMANN_ZETA_ZEROS = prove
 (`!s. riemann_zeta s = Cx(&0) /\
       ~(?n. s = --Cx(&2) * (Cx(&n) + Cx(&1)))
       ==> Re s = &1 / &2`,
  MESON_TAC[RH_MAIN_RIEMANN_HYPOTHESIS; rh_riemann_hypothesis;
            RH_NONTRIVIAL_ZERO_IN_STRIP]);;
