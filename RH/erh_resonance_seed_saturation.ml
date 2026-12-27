(* ========================================================================= *)
(* Preservation of standalone saturation along extensions (used for seed     *)
(* localization and the clock upgrade), for a general number field K:        *)
(* ERH_SATURATION_PULL. General version of                                   *)
(* RH/rh_resonance_seed_saturation.ml. Along a birth of error eps the read   *)
(* cost drops by at most eps, which the constant C' absorbs.                 *)
(*                                                                           *)
(* Encoding (RH/erh_comparison_saturation.ml, RH/erh_primes_digit_defs.ml,   *)
(* RH/rh_resonance_birth_read.ml).                                           *)
(* - The number field is kh:A ring and the digit prime                       *)
(*   Q:(A)erh_digit_prime_data with erh_digit_prime kh Q (it includes        *)
(*   number_field kh); its prime q is erh_digit_prime_q Q. The cold price    *)
(*   over the integers modulo q is Jq with                                   *)
(*   rh_cold_price (integer_mod_ring (erh_digit_prime_q Q)) Jq. The          *)
(*   observable is ob:num->idx->A, with values in                            *)
(*   ring_carrier (ring_of_integers kh) on the lanes and the labels of S     *)
(*   (then the residues lie in the integers modulo q, so the lane codes      *)
(*   are in the group).                                                      *)
(* - The states and the map between them are views S, Tv with the            *)
(*   projection f:idx->idx; the birth is rh_birth_born S Tv f eps with the   *)
(*   phantom types (kty:K->bool) and (:int): the second phantom type is the  *)
(*   coefficient type int of the cold price Jq (use RH_BIRTH_READ_BORN_SYM   *)
(*   for a birth with int as first type).                                    *)
(* - The digit j need not be a digit of s. The observable on Tv is           *)
(*   \i e. ob i (f e).                                                       *)
(* Arithmetic priority: real.                                                *)
(* ========================================================================= *)

type_invention_error := false;;
needs "RH/erh_comparison_saturation.ml";;
needs "RH/rh_read_finite_read.ml";;
needs "RH/rh_resonance_birth_defs.ml";;
needs "RH/rh_resonance_birth_read.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

let ERH_SATURATION_PULL = prove
 (`!(kh:A ring) Q (Jq:plane_price_int) C C' s j Fp n
    (S:(real^2)view) (Tv:(real^2)view) (f:idx->idx) (eps:real)
    (ob:num->idx->A) (kty:K->bool).
        erh_digit_prime kh Q /\
        rh_cold_price (integer_mod_ring (erh_digit_prime_q Q)) Jq /\
        rh_birth_born S Tv f eps kty (:int) /\
        (!i e. i < n /\ e IN rh_view_carrier S
               ==> ob i e IN ring_carrier(ring_of_integers kh)) /\
        erh_saturation Q Jq C s j Fp S n ob /\
        eps + &n * (&C / rh_digit_big_r s j) <= &n * (&C' / rh_digit_big_r s j)
        ==> erh_saturation Q Jq C' s j Fp Tv n (\i e. ob i (f e))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[erh_saturation] THEN STRIP_TAC THEN
  SUBGOAL_THEN `0 < erh_digit_prime_q (Q:(A)erh_digit_prime_data)` ASSUME_TAC THENL
   [ASM_SMT_TAC[ERH_DIGIT_PRIME_PRIME_Q; PRIME_IMP_NZ]; ALL_TAC] THEN
  MP_TAC(ISPECL
   [`S:(real^2)view`; `Tv:(real^2)view`; `f:idx->idx`; `eps:real`;
    `(:int)`; `kty:K->bool`;
    `integer_mod_ring (erh_digit_prime_q (Q:(A)erh_digit_prime_data))`;
    `Jq:plane_price_int`;
    `rh_resonance_lane_group (erh_digit_prime_q (Q:(A)erh_digit_prime_data)) n`;
    `\e:idx. rh_resonance_lane_code n
               (\i. erh_digit_prime_res Q ((ob:num->idx->A) i e))`;
    `rh_profile_scale (rh_digit_tau s j) Fp`] RH_BIRTH_BORN_READ) THEN
  ASM_SIMP_TAC[RH_RESONANCE_LANE_GROUP; RH_RESONANCE_LANE_GROUP_FINITE;
               LE_1] THEN
  ANTS_TAC THENL
   [CONJ_TAC THENL [ASM_SMT_TAC[RH_BIRTH_READ_BORN_SYM]; ALL_TAC] THEN
    X_GEN_TAC `y:idx` THEN DISCH_TAC THEN
    MATCH_MP_TAC RH_RESONANCE_LANE_CODE_IN THEN
    X_GEN_TAC `i:num` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`kh:A ring`; `Q:(A)erh_digit_prime_data`]
      ERH_DIGIT_PRIME_RES_HOM) THEN
    ASM_SIMP_TAC[ring_homomorphism; SUBSET; FORALL_IN_IMAGE;
      INTEGER_MOD_RING_CLAUSES; IN_ELIM_THM];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(\e:idx. rh_resonance_lane_code n
              (\i. erh_digit_prime_res Q ((ob:num->idx->A) i e))) o
    (f:idx->idx) =
    (\e. rh_resonance_lane_code n
           (\i. erh_digit_prime_res Q (ob i (f e))))`
  SUBST1_TAC THENL [REWRITE_TAC[FUN_EQ_THM; o_THM]; ALL_TAC] THEN
  ASM_SMT_TAC[]);;
