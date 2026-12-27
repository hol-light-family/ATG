(* ========================================================================= *)
(* The common interface of the two stages of producing a high seed, for a    *)
(* general number field K. General version of                                *)
(* RH/rh_resonance_seed_defs.ml (K = Q). A seed at wall height Z             *)
(* (erh_resonance_is_seed_at) is an observable ob of algebraic integers on   *)
(* a view V with the birth inequality of the centers, standalone             *)
(* saturation, the polylog height bound on ob and a seed bank valid for ob   *)
(* at the wall height Z m M; raw seeds (after the filtered pulse) use the    *)
(* wall height rh_resonance_seed_bank_raw_z, seeds for upgrading the wall    *)
(* height rh_resonance_seed_bank_split_z. erh_resonance_can_seed_at is the   *)
(* ability to produce seeds at all high digits, for all aperture profiles    *)
(* and all large lane counts, uniformly in a constant C.                     *)
(*                                                                           *)
(*   erh_resonance_is_seed_at kh Z Q H Jq C s j Fp V n ob (:K) (:B)          *)
(*                                ob is a seed at the wall height Z          *)
(*   erh_resonance_is_raw_seed kh Q H Jq C s j Fp V n ob (:K) (:B)           *)
(*                                ob is a raw seed                           *)
(*   erh_resonance_can_seed_at kh Z Q sa H Jq (:K) (:B)                      *)
(*                                the ability to produce seeds at Z          *)
(*   erh_resonance_can_raw_seed kh Q sa H Jq (:K) (:B)                       *)
(*                                the ability to produce raw seeds           *)
(*   erh_resonance_can_seed kh Q sa H Jq (:K) (:B)                           *)
(*                                the ability to produce seeds for upgrading *)
(*                                                                           *)
(* Encoding (RH/erh_comparison_saturation.ml,                                *)
(* RH/erh_primes_digit_defs.ml, RH/erh_resonance_seed_bank.ml).              *)
(*  - The number field K is kh:A ring (the first argument); the digit prime  *)
(*    is Q:(A)erh_digit_prime_data (its typing erh_digit_prime kh Q is a     *)
(*    hypothesis of the theorems that need it), with its rational prime      *)
(*    q = erh_digit_prime_q Q. The scale is s:rh_scale, a digit is a         *)
(*    natural j (j IN rh_digit s where it matters); its R is                 *)
(*    rh_digit_big_r s j, that it is low is rh_digit_low s j, and m is       *)
(*    rh_primes_scale_m s. The cold price H over K is a value function over  *)
(*    kh (its center on V is rh_price_center kh H V), the cold price over    *)
(*    the integers modulo q is Jq (its center is rh_price_center             *)
(*    (integer_mod_ring (erh_digit_prime_q Q)) Jq V). The profile and the    *)
(*    observable are Fp and ob (F, o are HOL constants); ob:num->idx->A is   *)
(*    used on the lanes i < n and the labels of V.                           *)
(*  - The wall height is Z:num->real->real; erh_resonance_is_raw_seed is     *)
(*    erh_resonance_is_seed_at at rh_resonance_seed_bank_raw_z, and          *)
(*    erh_resonance_can_seed is erh_resonance_can_seed_at at                 *)
(*    rh_resonance_seed_bank_split_z                                         *)
(*    (no K: constants of RH/rh_resonance_seed_bank.ml).                     *)
(*  - The height bound is erh_width_le (ring_of_integers kh) (it includes    *)
(*    that ob has values in the integers of kh), with the bound              *)
(*    log(rh_digit_big_r s j) pow C (R >= 1 for digits).                     *)
(*  - The bank: erh_resonance_seed_bank_valid_at quantifies over fields and  *)
(*    spectral algebras on the types of its phantom arguments                *)
(*    (kty:K->bool) (bty:B->bool) (pass (:K) and (:B)), which                *)
(*    erh_resonance_is_seed_at and erh_resonance_can_seed_at pass on.        *)
(*  - erh_resonance_can_seed_at, as in RH/rh_resonance_seed_defs.ml: for     *)
(*    all large scales is rh_primes_scale_large (erh_digit_prime_q Q) sa;    *)
(*    the labels are the carrier of V (FINITE, nonempty); for all large      *)
(*    lane counts is explicit (?N. !n. N <= n ==> ...); an aperture profile  *)
(*    is rh_aperture_profile (rh_profile_fun Fp). The conditions on the      *)
(*    digit and the profile are the hypotheses of one universal              *)
(*    implication.                                                           *)
(* Arithmetic priority: real.                                                *)
(* ========================================================================= *)
(* Pruned for this repository: 5 of the 6 theorems of this file are kept.    *)

type_invention_error := false;;
needs "RH/erh_resonance_seed_bank.ml";;
needs "RH/erh_comparison_saturation.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* Seeds at a wall height.                                                   *)
(* ------------------------------------------------------------------------- *)

let erh_resonance_is_seed_at = new_definition
 `erh_resonance_is_seed_at (kh:A ring) (Z:num->real->real)
      (Q:(A)erh_digit_prime_data) (H:plane_price)
      (Jq:plane_price_int) (C:num) (s:rh_scale)
      (j:num) (Fp:rh_profile) (V:(real^2)view) (n:num) (ob:num->idx->A)
      (kty:K->bool) (bty:B->bool) <=>
    rh_price_center kh H V <=
    rh_price_center (integer_mod_ring (erh_digit_prime_q Q)) Jq V +
    &n * (&C / rh_digit_big_r s j) /\
    erh_saturation Q Jq C s j Fp V n ob /\
    (!i e. i < n /\ e IN rh_view_carrier V
           ==> erh_width_le (ring_of_integers kh) (ob i e)
                 (log(rh_digit_big_r s j) pow C)) /\
    (?S:(A)erh_resonance_seed_bank.
        erh_resonance_seed_bank_valid_at kh n S (erh_digit_prime_q Q)
          (rh_primes_scale_m s) C
          (Z (rh_primes_scale_m s) (erh_resonance_seed_bank_big_m S))
          V ob kty bty)`;;

let erh_resonance_is_raw_seed = new_definition
 `erh_resonance_is_raw_seed (kh:A ring) (Q:(A)erh_digit_prime_data)
      (H:plane_price)
      (Jq:plane_price_int) (C:num) (s:rh_scale)
      (j:num) (Fp:rh_profile) (V:(real^2)view) (n:num) (ob:num->idx->A)
      (kty:K->bool) (bty:B->bool) <=>
    erh_resonance_is_seed_at kh rh_resonance_seed_bank_raw_z Q H Jq C s j Fp
                             V n ob kty bty`;;

(* ------------------------------------------------------------------------- *)
(* Ability to produce seeds at all high digits.                              *)
(* ------------------------------------------------------------------------- *)

let erh_resonance_can_seed_at = new_definition
 `erh_resonance_can_seed_at (kh:A ring) (Z:num->real->real)
      (Q:(A)erh_digit_prime_data) (sa:num#real)
      (H:plane_price)
      (Jq:plane_price_int)
      (kty:K->bool) (bty:B->bool) <=>
    ?C:num.
      rh_primes_scale_large (erh_digit_prime_q Q) sa
        (\s. !j Fp. j IN rh_digit s /\ ~rh_digit_low s j /\
                    rh_aperture_profile (rh_profile_fun Fp)
                    ==> ?N:num. !n. N <= n
                          ==> ?(V:(real^2)view) (ob:num->idx->A).
                                FINITE (rh_view_carrier V) /\
                                ~(rh_view_carrier V = {}) /\
                                erh_resonance_is_seed_at kh Z Q H Jq C s j Fp
                                                         V n ob kty bty)`;;

let erh_resonance_can_raw_seed = new_definition
 `erh_resonance_can_raw_seed (kh:A ring) (Q:(A)erh_digit_prime_data)
      (sa:num#real) (H:plane_price)
      (Jq:plane_price_int)
      (kty:K->bool) (bty:B->bool) <=>
    erh_resonance_can_seed_at kh rh_resonance_seed_bank_raw_z Q sa H Jq
                              kty bty`;;

let erh_resonance_can_seed = new_definition
 `erh_resonance_can_seed (kh:A ring) (Q:(A)erh_digit_prime_data)
      (sa:num#real) (H:plane_price)
      (Jq:plane_price_int)
      (kty:K->bool) (bty:B->bool) <=>
    erh_resonance_can_seed_at kh rh_resonance_seed_bank_split_z Q sa H Jq
                              kty bty`;;
