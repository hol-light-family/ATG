(* ========================================================================= *)
(* Standalone saturation, for a general number field K, of the read of an    *)
(* observable ob (lanes of integers of K) reduced modulo the digit prime:    *)
(* the joint read cost of all lanes, at the profile scaled by the test       *)
(* depth tau of the digit, is at least n (tau Delta log q - C / R).          *)
(* General version of RH/rh_comparison_saturation.ml.                        *)
(*                                                                           *)
(*   erh_saturation Q Jq C s j Fp V n ob  the saturation bound               *)
(*   ERH_SATURATION_MONO                  it is monotone in C                *)
(*                                                                           *)
(* Encoding (as for K = Q, RH/rh_comparison_saturation.ml).                  *)
(*  - The digit prime is Q (RH/erh_primes_digit_defs.ml), with its rational  *)
(*    prime q = erh_digit_prime_q Q and its residue map                      *)
(*    erh_digit_prime_res Q; the scale is s:rh_scale, a digit is a natural j *)
(*    (j IN rh_digit s in the lemmas); tau and R are rh_digit_tau s j and    *)
(*    rh_digit_big_r s j, and Delta is rh_aperture_mass. The cold price over *)
(*    integer_mod_ring q is Jq (signals with values int); the scaled profile *)
(*    is rh_profile_scale.                                                   *)
(*  - The read is a single read in the group of the n lanes of residues      *)
(*    modulo q, coded as for K = Q: rh_resonance_lane_group q n and the      *)
(*    signal \e. rh_resonance_lane_code n (\i. erh_digit_prime_res Q         *)
(*    (ob i e)), for ob:num->idx->A (lanes i < n, labels of V; o and F are   *)
(*    HOL constants, hence the names ob and Fp). That ob has values in the   *)
(*    integers of K is not needed by the definition: the residue map is      *)
(*    applied to the values as they are.                                     *)
(*  - The predicate does not mention the number field kh itself (only        *)
(*    through the type A of the values of ob and Q).                         *)
(*                                                                           *)
(* Overload priority: prioritize_real (stated in the preamble).              *)
(* ========================================================================= *)

type_invention_error := false;;
needs "RH/erh_primes_digit_defs.ml";;
needs "RH/rh_read_cost.ml";;
needs "RH/rh_comparison_aperture.ml";;
needs "RH/rh_comparison_digit_index.ml";;
needs "RH/rh_resonance_secant_spec.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

let erh_saturation = new_definition
 `erh_saturation (Q:(A)erh_digit_prime_data)
                 (Jq:plane_price_int)
                 (C:num) (s:rh_scale) (j:num) (Fp:rh_profile)
                 (V:(real^2)view) (n:num) (ob:num->idx->A) <=>
    &n * (rh_digit_tau s j * rh_aperture_mass * log(&(erh_digit_prime_q Q)) -
          &C / rh_digit_big_r s j) <=
    rh_cold_price_read_cost (integer_mod_ring (erh_digit_prime_q Q)) Jq
      (rh_resonance_lane_group (erh_digit_prime_q Q) n) V
      (\e. rh_resonance_lane_code n (\i. erh_digit_prime_res Q (ob i e)))
      (rh_profile_scale (rh_digit_tau s j) Fp)`;;

let ERH_SATURATION_MONO = prove
 (`!(Q:(A)erh_digit_prime_data) sa Jq C C' s j Fp V n (ob:num->idx->A).
        rh_primes_scale (erh_digit_prime_q Q) sa s /\ j IN rh_digit s /\
        erh_saturation Q Jq C s j Fp V n ob /\ C <= C'
        ==> erh_saturation Q Jq C' s j Fp V n ob`,
  REPEAT GEN_TAC THEN REWRITE_TAC[erh_saturation] THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MATCH_MP_TAC o MATCH_MP (REAL_ARITH
   `a <= b ==> c <= a ==> c <= b`)) THEN
  MATCH_MP_TAC REAL_LE_LMUL THEN REWRITE_TAC[REAL_POS] THEN
  MATCH_MP_TAC(REAL_ARITH `a <= b ==> x - b <= x - a`) THEN
  ASM_SMT_TAC[RH_DIGIT_BIG_R_POS; REAL_LE_DIV2_EQ]);;
