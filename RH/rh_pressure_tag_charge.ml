(* ========================================================================= *)
(* Consequences of admissibility: integrality of the coefficient map, the    *)
(* hot absolute values of s, p and of the exponential coefficients, the      *)
(* cold logarithms, and a sublinear bound on the inverse coefficient costs.  *)
(*                                                                           *)
(* Encoding (RH/rh_pressure_tag_local.ml,                                    *)
(* RH/rh_pressure_tag_valuation.ml).                                         *)
(*  - The hypotheses on p and k are explicit: prime p, ring_char k = 0 and   *)
(*    field k (the last is also implied by the pricings).                    *)
(*  - The logarithm of an absolute value that may vanish (cold) is lib_rlog  *)
(*    (Tensor/lib_real_log.ml, 0 at 0); elsewhere the arguments are positive *)
(*    (nonzero elements: the root s, the coefficients) and log is used, as   *)
(*    in RH/rh_pressure_tag_valuation.ml.                                    *)
(*                                                                           *)
(* Overload priority: prioritize_real (stated in the preamble).              *)
(* ========================================================================= *)

type_invention_error := false;;
needs "Tensor/lib_real_log.ml";;
needs "RH/rh_pressure_tag_local.ml";;
needs "RH/rh_pressure_tag_valuation.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

let RH_LOCAL_DATA_ADMISSIBLE_INTEGRAL = prove
 (`!(r:A ring) (k:B ring) p D t P H x.
        rh_local_data_admissible r k p D t P H /\ x IN ring_carrier r
        ==> rh_pricing_v P (rh_local_data_phi D x) <= &1`,
  REWRITE_TAC[rh_local_data_admissible; rh_pricing] THEN MESON_TAC[]);;

let RH_LOCAL_DATA_ADMISSIBLE_ABS = prove
 (`!(r:A ring) (k:B ring) p D t P H.
        rh_local_data_admissible r k p D t P H
        ==> nonarchimedean_absolute_value k (rh_pricing_v P) /\
            absolute_value k (rh_pricing_v P)`,
  ASM_SMT_TAC[rh_local_data_admissible; rh_pricing; rh_plane_price; rh_price; RH_FLEX_PRICE_ULTRA;
    NONARCHIMEDEAN_IMP_ABSOLUTE_VALUE]);;

let RH_LOCAL_DATA_ADMISSIBLE_HOT_S = prove
 (`!(r:A ring) (k:B ring) p D t P H.
        field k /\ ring_char k = 0 /\ prime p /\
        rh_local_data_admissible r k p D t P H
        ==> log (rh_pricing_v P (rh_local_data_s D)) =
            rh_local_data_beta p D / t`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `k:B ring`; `p:num`; `D:(A,B)rh_local_data`;
                 `rh_pricing_v (P:pricing)`] RH_LOCAL_DATA_LOG_S) THEN
  ANTS_TAC THENL
   [ASM_SMT_TAC[rh_local_data_admissible; RH_LOCAL_DATA_ADMISSIBLE_ABS];
    DISCH_THEN SUBST1_TAC] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [rh_local_data_admissible]) THEN
  ASM_REWRITE_TAC[rh_local_data_beta] THEN
  UNDISCH_TAC `&0 < t` THEN CONV_TAC REAL_FIELD);;

let RH_LOCAL_DATA_ADMISSIBLE_LT_ONE = prove
 (`!(r:A ring) (k:B ring) p D t P H.
        prime p /\ rh_local_data_admissible r k p D t P H
        ==> rh_pricing_v P (ring_of_num k p) < &1`,
  REPEAT GEN_TAC THEN REWRITE_TAC[rh_local_data_admissible; rh_local_data_valid] THEN
  STRIP_TAC THEN REWRITE_TAC[GSYM REAL_NOT_LE] THEN DISCH_TAC THEN
  SUBGOAL_THEN `&0 <= log (rh_pricing_v (P:pricing) (ring_of_num (k:B ring) p))`
  MP_TAC THENL [MATCH_MP_TAC LOG_POS THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  ASM_REWRITE_TAC[REAL_NOT_LE; real_div; REAL_MUL_LNEG; REAL_NEG_LT0] THEN
  MATCH_MP_TAC REAL_LT_MUL THEN ASM_SIMP_TAC[REAL_LT_INV] THEN
  MATCH_MP_TAC REAL_LT_MUL THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC LOG_POS_LT THEN REWRITE_TAC[REAL_OF_NUM_LT] THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP PRIME_GE_2) THEN ARITH_TAC);;

let RH_LOCAL_DATA_ADMISSIBLE_COEFF_LE_ONE = prove
 (`!(r:A ring) (k:B ring) p D t P H j.
        field k /\ ring_char k = 0 /\ prime p /\
        rh_local_data_admissible r k p D t P H
        ==> rh_pricing_v P (rh_local_data_coeff k D j) <= &1`,
  ASM_SMT_TAC[RH_LOCAL_DATA_AV_COEFF; rh_local_data_admissible; RH_LOCAL_DATA_ADMISSIBLE_ABS;
    RH_LOCAL_DATA_ADMISSIBLE_LT_ONE]);;

let RH_LOCAL_DATA_ADMISSIBLE_COLD = prove
 (`!(r:A ring) (k:B ring) p D t P H x.
        rh_local_data_admissible r k p D t P H /\ x IN ring_carrier k
        ==> lib_rlog (rh_pricing_v H x) = &0`,
  ASM_SMT_TAC[rh_local_data_admissible; RH_TRIV_AV_APPLY; LIB_RLOG_0; LIB_RLOG_1]);;

let RH_LOCAL_DATA_LOG_COEFF_BOUND = prove
 (`!(r:A ring) (k:B ring) p D e.
        field k /\ ring_char k = 0 /\ prime p /\
        rh_local_data_valid r k p D /\ &0 < e
        ==> ?C. &0 < C /\
                !t P H. rh_local_data_admissible r k p D t P H
                        ==> !j. --(log (rh_pricing_v P
                                         (rh_local_data_coeff k D j))) <=
                                (e * &j + C) / t`,
  REPEAT STRIP_TAC THEN
  ABBREV_TAC `K = rh_local_data_c (D:(A,B)rh_local_data) * log (&p)` THEN
  SUBGOAL_THEN `&0 < K` ASSUME_TAC THENL
   [ASM_SMT_TAC[REAL_LT_MUL; rh_local_data_valid; LOG_POS_LT; PRIME_GE_2];
    ALL_TAC] THEN
  EXISTS_TAC `&2 * K * K / e` THEN CONJ_TAC THENL
   [ASM_SMT_TAC[REAL_LT_MUL; REAL_LT_DIV];
    ALL_TAC] THEN
  REPEAT GEN_TAC THEN DISCH_TAC THEN X_GEN_TAC `j:num` THEN
  MP_TAC(ISPECL [`r:A ring`; `k:B ring`; `p:num`; `D:(A,B)rh_local_data`;
                 `rh_pricing_v (P:pricing)`; `j:num`] RH_LOCAL_DATA_LOG_COEFF) THEN
  ANTS_TAC THENL
   [ASM_SMT_TAC[RH_LOCAL_DATA_ADMISSIBLE_ABS; RH_LOCAL_DATA_ADMISSIBLE_LT_ONE];
    DISCH_THEN SUBST1_TAC] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o REWRITE_RULE[rh_local_data_admissible]) THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `--(rh_local_data_defect p j * --K / t) = (rh_local_data_defect p j * K) / t`
  SUBST1_TAC THENL
   [REWRITE_TAC[real_div] THEN REAL_ARITH_TAC; ALL_TAC] THEN
  ASM_SIMP_TAC[REAL_LE_DIV2_EQ] THEN
  TRANS_TAC REAL_LE_TRANS `(e / K * &j + &2 / (e / K)) * K` THEN CONJ_TAC THENL
   [ASM_SIMP_TAC[REAL_LE_RMUL; REAL_LT_IMP_LE; RH_LOCAL_DATA_DEFECT_LE; REAL_LT_DIV];
    MATCH_MP_TAC REAL_EQ_IMP_LE THEN
    UNDISCH_TAC `&0 < K` THEN UNDISCH_TAC `&0 < e` THEN CONV_TAC REAL_FIELD]);;
