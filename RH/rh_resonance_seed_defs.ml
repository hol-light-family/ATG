(* ========================================================================= *)
(* The common interface of the two stages of producing a high seed (K = Q;   *)
(* the general version is RH/erh_resonance_seed_defs.ml). A seed at wall     *)
(* height Z (rh_resonance_is_seed_at) is an observable ob on a view V with   *)
(* the birth inequality of the centers, standalone saturation, the polylog   *)
(* height bound on ob and a seed bank valid for ob at the wall height        *)
(* Z m M; raw seeds (after the filtered pulse) use the wall height           *)
(* rh_resonance_seed_bank_raw_z, seeds for upgrading the wall height         *)
(* rh_resonance_seed_bank_split_z. rh_resonance_can_seed_at is the ability   *)
(* to produce seeds at all high digits, for all aperture profiles and all    *)
(* large lane counts, uniformly in a constant C.                             *)
(*                                                                           *)
(*   rh_resonance_is_seed_at Z q kh H Jq C s j Fp V n ob (:K) (:B)           *)
(*                                ob is a seed at the wall height Z          *)
(*   rh_resonance_is_raw_seed q kh H Jq C s j Fp V n ob (:K) (:B)            *)
(*                                ob is a raw seed                           *)
(*   rh_resonance_can_seed_at Z q sa kh H Jq (:K) (:B)                       *)
(*                                the ability to produce seeds at Z          *)
(*   rh_resonance_can_raw_seed q sa kh H Jq (:K) (:B)                        *)
(*                                the ability to produce raw seeds           *)
(*   rh_resonance_can_seed q sa kh H Jq (:K) (:B)                            *)
(*                                the ability to produce seeds for upgrading *)
(*                                                                           *)
(* Encoding (K = Q; conventions of RH/rh_comparison_digit_circuit.ml and     *)
(* RH/rh_comparison_saturation.ml, and of RH/rh_resonance_seed_bank.ml).     *)
(*  - The digit prime is q, the scale is s:rh_scale, a digit is a natural j  *)
(*    (j IN rh_digit s where it matters); its R is rh_digit_big_r s j, that  *)
(*    it is low is rh_digit_low s j, and m is rh_primes_scale_m s. The cold  *)
(*    price H over K = Q is a value function over the model kh:A ring of Q   *)
(*    chosen by the user (its center on V is rh_price_center kh H V), the    *)
(*    cold price over the integers modulo q is Jq (its center is             *)
(*    rh_price_center (integer_mod_ring q) Jq V). The profile and the        *)
(*    observable are Fp and ob (F, o are HOL constants); ob:num->idx->int    *)
(*    is used on the lanes i < n and the labels of V.                        *)
(*  - The wall height is Z:num->real->real; rh_resonance_is_raw_seed is      *)
(*    rh_resonance_is_seed_at at rh_resonance_seed_bank_raw_z, and           *)
(*    rh_resonance_can_seed is rh_resonance_can_seed_at at                   *)
(*    rh_resonance_seed_bank_split_z.                                        *)
(*  - The height bound is rh_width_le with the bound                         *)
(*    log(rh_digit_big_r s j) pow C, as in rh_full_digit (R >= 1 for         *)
(*    digits).                                                               *)
(*  - The bank: rh_resonance_seed_bank_valid_at quantifies over fields and   *)
(*    spectral algebras on the types of its phantom arguments                *)
(*    (kty:K->bool) (bty:B->bool) (pass (:K) and (:B)), which                *)
(*    rh_resonance_is_seed_at and rh_resonance_can_seed_at pass on (as       *)
(*    rh_full_digit does for its conjunct on the tag tests).                 *)
(*  - rh_resonance_can_seed_at, as rh_has_digit_circuits: for all large      *)
(*    scales is rh_primes_scale_large q sa; the labels are the carrier of V  *)
(*    (FINITE, nonempty); for all large lane counts is explicit              *)
(*    (?N. !n. N <= n ==> ...); an aperture profile is                       *)
(*    rh_aperture_profile (rh_profile_fun Fp). The conditions on the digit   *)
(*    and the profile are the hypotheses of one universal implication.       *)
(* Arithmetic priority: real.                                                *)
(* ========================================================================= *)
(* Pruned for this repository: 5 of the 6 theorems of this file are kept.    *)

type_invention_error := false;;
needs "RH/rh_resonance_seed_bank.ml";;
needs "RH/rh_comparison_saturation.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* Seeds at a wall height.                                                   *)
(* ------------------------------------------------------------------------- *)

let rh_resonance_is_seed_at = new_definition
 `rh_resonance_is_seed_at (Z:num->real->real) (q:num) (kh:A ring)
      (H:plane_price)
      (Jq:plane_price_int) (C:num) (s:rh_scale)
      (j:num) (Fp:rh_profile) (V:(real^2)view) (n:num) (ob:num->idx->int)
      (kty:K->bool) (bty:B->bool) <=>
    rh_price_center kh H V <=
    rh_price_center (integer_mod_ring q) Jq V +
    &n * (&C / rh_digit_big_r s j) /\
    rh_saturation q Jq C s j Fp V n ob /\
    (!i e. i < n /\ e IN rh_view_carrier V
           ==> rh_width_le (ob i e) (log(rh_digit_big_r s j) pow C)) /\
    (?S:rh_resonance_seed_bank.
        rh_resonance_seed_bank_valid_at n S q (rh_primes_scale_m s) C
          (Z (rh_primes_scale_m s) (rh_resonance_seed_bank_big_m S))
          V ob kty bty)`;;

let rh_resonance_is_raw_seed = new_definition
 `rh_resonance_is_raw_seed (q:num) (kh:A ring)
      (H:plane_price)
      (Jq:plane_price_int) (C:num) (s:rh_scale)
      (j:num) (Fp:rh_profile) (V:(real^2)view) (n:num) (ob:num->idx->int)
      (kty:K->bool) (bty:B->bool) <=>
    rh_resonance_is_seed_at rh_resonance_seed_bank_raw_z q kh H Jq C s j Fp
                            V n ob kty bty`;;

(* ------------------------------------------------------------------------- *)
(* Ability to produce seeds at all high digits.                              *)
(* ------------------------------------------------------------------------- *)

let rh_resonance_can_seed_at = new_definition
 `rh_resonance_can_seed_at (Z:num->real->real) (q:num) (sa:num#real)
      (kh:A ring) (H:plane_price)
      (Jq:plane_price_int)
      (kty:K->bool) (bty:B->bool) <=>
    ?C:num.
      rh_primes_scale_large q sa
        (\s. !j Fp. j IN rh_digit s /\ ~rh_digit_low s j /\
                    rh_aperture_profile (rh_profile_fun Fp)
                    ==> ?N:num. !n. N <= n
                          ==> ?(V:(real^2)view) (ob:num->idx->int).
                                FINITE (rh_view_carrier V) /\
                                ~(rh_view_carrier V = {}) /\
                                rh_resonance_is_seed_at Z q kh H Jq C s j Fp
                                                        V n ob kty bty)`;;

let rh_resonance_can_raw_seed = new_definition
 `rh_resonance_can_raw_seed (q:num) (sa:num#real) (kh:A ring)
      (H:plane_price)
      (Jq:plane_price_int)
      (kty:K->bool) (bty:B->bool) <=>
    rh_resonance_can_seed_at rh_resonance_seed_bank_raw_z q sa kh H Jq
                             kty bty`;;

let rh_resonance_can_seed = new_definition
 `rh_resonance_can_seed (q:num) (sa:num#real) (kh:A ring)
      (H:plane_price)
      (Jq:plane_price_int)
      (kty:K->bool) (bty:B->bool) <=>
    rh_resonance_can_seed_at rh_resonance_seed_bank_split_z q sa kh H Jq
                             kty bty`;;
