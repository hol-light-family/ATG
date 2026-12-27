(* ========================================================================= *)
(* The laboratories of a scaled model satisfy the rate condition of the      *)
(* degree bounds: the scale b tends to infinity and b times the valuation of *)
(* the residue prime stays bounded (BEAL_SM_RATE).                           *)
(*                                                                           *)
(* Encoding.                                                                 *)
(* - The scaled model is Z:beal_sm with beal_sm_scaled_model k v kappa Z     *)
(*   (Beal/beal_scaled_model.ml); its ultrafilter, its laboratories and its  *)
(*   scale are beal_sm_u Z, beal_sm_lab Z, beal_sm_b Z.                      *)
(* - The rate condition is beal_deg_rate p u L b                             *)
(*   (Beal/beal_degree_degree_bound.ml) with the prime p of the local models *)
(*   as an argument: here p = tr_arith_fin_place_res_prime k v, and the      *)
(*   index type W of the rate is the outer index type I of the scaled model. *)
(* Proof: the first conjunct is BEAL_SM_TENDSTO_B. For the second, the       *)
(* absolute value of p in the laboratory i is (inv (&p)) rpow (t i)          *)
(* (BEAL_SM_LAB_RING, RING_HOMOMORPHISM_RING_OF_NUM with BEAL_SM_EMB,        *)
(* BEAL_SM_AV_EMB at ring_of_num k p, TR_ARITH_FIN_PLACE_ABV_RES_PRIME), so  *)
(* b i * --lib_rlog(..) is (b i * t i) * log (&p) (LIB_RLOG_POS, LOG_RPOW,   *)
(* LOG_INV), which is eventually below any C above kappa * log (&p) by       *)
(* BEAL_SM_TENDSTO_BT.                                                       *)
(* Inputs: Beal/beal_scaled_model.ml, Beal/beal_degree_degree_bound.ml;      *)
(* Tensor/tr_arith_place_value.ml through the prelude.                       *)
(* Arithmetic priority: real.                                                *)
(* ========================================================================= *)

type_invention_error := false;;
needs "Beal/pbeal_prelude.ml";;
needs "Beal/beal_prelude.ml";;
needs "Beal/beal_scaled_model.ml";;
needs "Beal/beal_degree_degree_bound.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

let BEAL_SM_RATE = prove
 (`!(k:K ring) v kappa (Z:beal_sm).
        beal_sm_scaled_model k v kappa Z
        ==> beal_deg_rate (tr_arith_fin_place_res_prime k v)
                          (beal_sm_u Z) (beal_sm_lab Z) (beal_sm_b Z)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[beal_deg_rate] THEN CONJ_TAC THENL
   [ASM_MESON_TAC[BEAL_SM_TENDSTO_B]; ALL_TAC] THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_SM_NUMBER_FIELD) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_SM_FIN_PLACE) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_SM_RES_PRIME) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_SM_EMB) THEN
  ABBREV_TAC `p = tr_arith_fin_place_res_prime (k:K ring) v` THEN
  SUBGOAL_THEN `&2 <= &p` ASSUME_TAC THENL
   [ASM_SIMP_TAC[REAL_OF_NUM_LE; PRIME_GE_2]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!i:I. beal_cone_pm_av (beal_lm_pm (beal_sm_lab (Z:beal_sm) i))
            (ring_of_num (beal_cone_pm_ring (beal_lm_pm (beal_sm_lab Z i))) p) =
          inv(&p) rpow (beal_sm_t Z i)`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[BEAL_SM_LAB_RING; RING_HOMOMORPHISM_RING_OF_NUM; BEAL_SM_AV_EMB;
     RING_OF_NUM; TR_ARITH_FIN_PLACE_ABV_RES_PRIME];
    ALL_TAC] THEN
  ASM_SIMP_TAC[LIB_RLOG_POS; RPOW_POS_LT; LOG_RPOW; LOG_INV;
    REAL_ARITH `&2 <= x ==> &0 < x`; REAL_LT_INV_EQ] THEN
  EXISTS_TAC `(kappa + &1) * log(&p)` THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP BEAL_SM_TENDSTO_BT) THEN
  REWRITE_TAC[tendsto_real] THEN DISCH_THEN(MP_TAC o SPEC `&1`) THEN
  REWRITE_TAC[REAL_LT_01] THEN
  MATCH_MP_TAC(REWRITE_RULE[IMP_CONJ] EVENTUALLY_MONO) THEN
  X_GEN_TAC `i:I` THEN REWRITE_TAC[] THEN DISCH_TAC THEN
  REWRITE_TAC[REAL_ARITH `b * --(t * --l) = (b * t) * l`] THEN
  MATCH_MP_TAC REAL_LE_RMUL THEN CONJ_TAC THENL
   [ASM_REAL_ARITH_TAC; MATCH_MP_TAC LOG_POS THEN ASM_REAL_ARITH_TAC]);;

type_invention_error := false;;
