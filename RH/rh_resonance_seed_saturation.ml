(* ========================================================================= *)
(* Preservation of standalone saturation along extensions (used for seed     *)
(* localization and the clock upgrade): RH_SATURATION_PULL. Along a birth    *)
(* of error eps the read cost drops by at most eps, which the constant C'    *)
(* absorbs.                                                                  *)
(*                                                                           *)
(* Encoding (RH/rh_comparison_saturation.ml and                              *)
(* RH/rh_resonance_birth_read.ml).                                           *)
(* - The states and the map between them are views S, Tv with the            *)
(*   projection f:idx->idx; the birth is rh_birth_born S Tv f eps with the   *)
(*   phantom types (kty:K->bool) and (:int): the second phantom type is the  *)
(*   coefficient type int of the cold price Jq over Z/q (use                 *)
(*   RH_BIRTH_READ_BORN_SYM for a birth with int as first type).             *)
(* - The typing of q (a digit prime) and of Jq (a cold price over Z/q) is    *)
(*   explicit: rh_digit_prime q, rh_cold_price (integer_mod_ring q) Jq. The  *)
(*   digit j need not be a digit of s. The observable on Tv is               *)
(*   \i e. ob i (f e).                                                       *)
(* Arithmetic priority: real.                                                *)
(* ========================================================================= *)

type_invention_error := false;;
needs "RH/rh_comparison_saturation.ml";;
needs "RH/rh_read_finite_read.ml";;
needs "RH/rh_resonance_birth_defs.ml";;
needs "RH/rh_resonance_birth_read.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

let RH_SATURATION_PULL = prove
 (`!q (Jq:plane_price_int) C C' s j Fp n
    (S:(real^2)view) (Tv:(real^2)view) (f:idx->idx) (eps:real)
    (ob:num->idx->int) (kty:K->bool).
        rh_digit_prime q /\
        rh_cold_price (integer_mod_ring q) Jq /\
        rh_birth_born S Tv f eps kty (:int) /\
        rh_saturation q Jq C s j Fp S n ob /\
        eps + &n * (&C / rh_digit_big_r s j) <= &n * (&C' / rh_digit_big_r s j)
        ==> rh_saturation q Jq C' s j Fp Tv n (\i e. ob i (f e))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[rh_saturation] THEN STRIP_TAC THEN
  SUBGOAL_THEN `~(q = 0)` ASSUME_TAC THENL
   [ASM_SMT_TAC[rh_digit_prime; PRIME_IMP_NZ]; ALL_TAC] THEN
  MP_TAC(ISPECL
   [`S:(real^2)view`; `Tv:(real^2)view`; `f:idx->idx`; `eps:real`;
    `(:int)`; `kty:K->bool`; `integer_mod_ring q`; `Jq:plane_price_int`;
    `rh_resonance_lane_group q n`;
    `\e:idx. rh_resonance_lane_code n (\i. rh_digit_prime_res q (ob i e))`;
    `rh_profile_scale (rh_digit_tau s j) Fp`] RH_BIRTH_BORN_READ) THEN
  ASM_SIMP_TAC[RH_RESONANCE_LANE_GROUP; RH_RESONANCE_LANE_GROUP_FINITE] THEN
  ANTS_TAC THENL
   [ASM_SMT_TAC[RH_BIRTH_READ_BORN_SYM; RH_RESONANCE_LANE_CODE_IN;
     rh_digit_prime_res];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(\e:idx. rh_resonance_lane_code n
              (\i. rh_digit_prime_res q ((ob:num->idx->int) i e))) o
    (f:idx->idx) =
    (\e. rh_resonance_lane_code n (\i. rh_digit_prime_res q (ob i (f e))))`
  SUBST1_TAC THENL [REWRITE_TAC[FUN_EQ_THM; o_THM]; ALL_TAC] THEN
  ASM_SMT_TAC[]);;
