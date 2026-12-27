(* ========================================================================= *)
(* Selection sublemma for the weighted excess (dominance and phase part),    *)
(* for a finite family of coefficient functions C g (g IN G): if one point   *)
(* of the finite pole set S has a score above B, there is a member g whose   *)
(* finite sum of terms C g z exp(phase c T u z), z in S, has real part at    *)
(* least exp(B T) on regularly spaced windows of u in [a T, b T]. At a real  *)
(* leading point the coefficients sum to zero over the family, so some       *)
(* member has a positive real coefficient there                              *)
(* (ERH_PRIMES_SELECTION_CHOOSE_COEFFICIENT).                                *)
(*                                                                           *)
(* The three theorems, ERH_PRIMES_SELECTION_PHASE_WINDOWS,                   *)
(* ERH_PRIMES_SELECTION_CHOOSE_COEFFICIENT and                               *)
(* ERH_PRIMES_SELECTION_DOMINANT_WINDOWS, stand in                           *)
(* RH/rh_primes_select_dominance.ml, after the K-independent definitions     *)
(* and lemmas that they use and above the case of one coefficient function,  *)
(* which is their instance at a one-point family: this file loads that file  *)
(* and adds nothing to it.                                                   *)
(*                                                                           *)
(* Overload priority: prioritize_real (stated in the preamble).              *)
(* ========================================================================= *)

type_invention_error := false;;
needs "RH/rh_primes_select_dominance.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;
