(* ========================================================================= *)
(* Standalone saturation of the read of an observable ob reduced modulo the  *)
(* digit prime: the joint read cost of all lanes, at the profile scaled by   *)
(* the test depth tau of the digit, is at least n (tau Delta log q - C / R). *)
(*                                                                           *)
(*   rh_saturation q Jq C s j Fp V n ob   the saturation bound               *)
(*   RH_SATURATION_MONO                   it is monotone in C                *)
(*                                                                           *)
(* Encoding (K = Q; RH/rh_read_cost.ml, RH/rh_comparison_digit_index.ml,     *)
(* RH/rh_resonance_secant_spec.ml).                                          *)
(*  - The digit prime is q, with its residue map rh_digit_prime_res q; the   *)
(*    scale is s:rh_scale, a digit is a natural j (j IN rh_digit s in the    *)
(*    lemmas); tau and R are rh_digit_tau s j and rh_digit_big_r s j, and    *)
(*    Delta is rh_aperture_mass. The cold price over integer_mod_ring q is   *)
(*    Jq (a value function on signals with values int;                       *)
(*    rh_cold_price (integer_mod_ring q) Jq in the lemmas where needed); the *)
(*    scaled profile is rh_profile_scale.                                    *)
(*  - The read is a single read in the group of the n lanes of residues      *)
(*    modulo q: the group is rh_resonance_lane_group q n and the signal is   *)
(*    \e. rh_resonance_lane_code n (\i. rh_digit_prime_res q (ob i e)), for  *)
(*    ob:num->idx->int (lanes i < n, labels of V; o and F are HOL constants, *)
(*    hence the names ob and Fp).                                            *)
(*                                                                           *)
(* Overload priority: prioritize_real (stated in the preamble).              *)
(* ========================================================================= *)

type_invention_error := false;;
needs "RH/rh_comparison_aperture.ml";;
needs "RH/rh_comparison_digit_index.ml";;
needs "RH/rh_primes_digit_defs.ml";;
needs "RH/rh_read_cost.ml";;
needs "RH/rh_resonance_secant_spec.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

let rh_saturation = new_definition
 `rh_saturation (q:num) (Jq:plane_price_int) (C:num)
                (s:rh_scale) (j:num) (Fp:rh_profile) (V:(real^2)view)
                (n:num) (ob:num->idx->int) <=>
    &n * (rh_digit_tau s j * rh_aperture_mass * log(&q) -
          &C / rh_digit_big_r s j) <=
    rh_cold_price_read_cost (integer_mod_ring q) Jq
      (rh_resonance_lane_group q n) V
      (\e. rh_resonance_lane_code n (\i. rh_digit_prime_res q (ob i e)))
      (rh_profile_scale (rh_digit_tau s j) Fp)`;;

let RH_SATURATION_MONO = prove
 (`!q sa Jq C C' s j Fp V n ob.
        rh_primes_scale q sa s /\ j IN rh_digit s /\
        rh_saturation q Jq C s j Fp V n ob /\ C <= C'
        ==> rh_saturation q Jq C' s j Fp V n ob`,
  REPEAT GEN_TAC THEN REWRITE_TAC[rh_saturation] THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MATCH_MP_TAC o MATCH_MP (REAL_ARITH
   `a <= b ==> c <= a ==> c <= b`)) THEN
  MATCH_MP_TAC REAL_LE_LMUL THEN REWRITE_TAC[REAL_POS] THEN
  MATCH_MP_TAC(REAL_ARITH `a <= b ==> x - b <= x - a`) THEN
  ASM_SIMP_TAC[REAL_LE_DIV2_EQ; RH_DIGIT_BIG_R_POS; REAL_OF_NUM_LE]);;
