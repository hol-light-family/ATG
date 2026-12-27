(* ========================================================================= *)
(* Choosing the finite-list parameters: a spaced list has strictly           *)
(* increasing heights (ABC_RATIONAL_PARAM_SPACED_STRICT_MONO), and for a     *)
(* radical defect 0 < eta <= 1 there are parameters in scale with            *)
(* 100 eps = eta, s = ceil(exp(10^9 / eta)) and k <= 2 exp(s^225)            *)
(* (ABC_RATIONAL_PARAM_CHOOSE).                                              *)
(*                                                                           *)
(* Encoding.                                                                 *)
(* - As in ABC/abc_rational_list_bound.ml. That the heights of the list      *)
(*   t:num->num#num#num are strictly increasing is stated for i < j < n,     *)
(*   with abc_rational_param P and abc_rational_triple (t i) for i < n as    *)
(*   hypotheses.                                                             *)
(* - The ceiling is abc_nat_ceil (ABC/abc_basic.ml). eta is the variable et. *)
(* Priority: real.                                                           *)
(* ========================================================================= *)

type_invention_error := false;;
needs "ABC/abc_rational_list_bound.ml";;
needs "ABC/abc_scale_bounds.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

let ABC_RATIONAL_PARAM_SPACED_STRICT_MONO = prove
 (`!P n (t:num->num#num#num).
        abc_rational_param P /\
        (!i. i < n ==> abc_rational_triple (t i)) /\
        abc_rational_param_spaced P n t
        ==> !i j. i < j /\ j < n
                  ==> abc_rational_triple_h (t i) < abc_rational_triple_h (t j)`,
  ASM_SMT_TAC[abc_rational_param_spaced; REAL_LT_RMUL;
    ABC_SCALE_SEPARATION_GT_ONE; ABC_RATIONAL_PARAM_SCALE;
    ABC_RATIONAL_TRIPLE_H_POS]);;

let ABC_RATIONAL_LIST_AUX_EXP_GE_1 = prove
 (`!x. &0 <= x ==> &1 <= exp x`,
  MESON_TAC[REAL_EXP_LE_X; REAL_ARITH `&0 <= x /\ &1 + x <= y ==> &1 <= y`]);;

let ABC_RATIONAL_PARAM_CHOOSE = prove
 (`!et:real.
        &0 < et /\ et <= &1
        ==> ?P. abc_rational_param P /\ abc_rational_param_in_scale P /\
                &100 * abc_rational_param_eps P = et /\
                abc_rational_param_s P = abc_nat_ceil(exp(&10 pow 9 / et)) /\
                &(abc_rational_param_k P) <=
                &2 * exp(&(abc_rational_param_s P) pow 225)`,
  REPEAT STRIP_TAC THEN
  ABBREV_TAC `s = abc_nat_ceil(exp(&10 pow 9 / et))` THEN
  SUBGOAL_THEN `exp(&10 pow 9 / et) <= &s` ASSUME_TAC THENL
   [EXPAND_TAC "s" THEN REWRITE_TAC[ABC_NAT_LE_CEIL]; ALL_TAC] THEN
  SUBGOAL_THEN `&1 <= exp(&10 pow 9 / et)` ASSUME_TAC THENL
   [ASM_SMT_TAC[ABC_RATIONAL_LIST_AUX_EXP_GE_1; REAL_LE_DIV];
    ALL_TAC] THEN
  SUBGOAL_THEN `&1 <= &s:real` ASSUME_TAC THENL
   [ASM_MESON_TAC[REAL_LE_TRANS]; ALL_TAC] THEN
  MP_TAC(ISPEC `\n. exp(&s pow 225) < &2 pow n` num_WOP) THEN
  REWRITE_TAC[REAL_ARCH_POW2] THEN
  DISCH_THEN(X_CHOOSE_THEN `n:num` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `&1 <= exp(&s pow 225)` ASSUME_TAC THENL
   [ASM_SMT_TAC[ABC_RATIONAL_LIST_AUX_EXP_GE_1; REAL_POW_LE];
    ALL_TAC] THEN
  SUBGOAL_THEN `~(n = 0)` ASSUME_TAC THENL
   [DISCH_TAC THEN UNDISCH_TAC `exp(&s pow 225) < &2 pow n` THEN
    ASM_REWRITE_TAC[real_pow] THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `&2 pow n <= &2 * exp(&s pow 225)` ASSUME_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o SPEC `n - 1`) THEN
    ASM_SIMP_TAC[ARITH_RULE `~(n = 0) ==> n - 1 < n`; REAL_NOT_LT] THEN
    SUBGOAL_THEN `n = SUC(n - 1)` (fun th -> GEN_REWRITE_TAC
      (RAND_CONV o LAND_CONV o RAND_CONV) [th]) THENL
     [ASM_ARITH_TAC; REWRITE_TAC[real_pow] THEN REAL_ARITH_TAC];
    ALL_TAC] THEN
  EXISTS_TAC `(et / &100,s:num,2 EXP n)` THEN
  ASM_SIMP_TAC[abc_rational_param; abc_rational_param_in_scale;
    ABC_RATIONAL_PARAM_EPS_S_K; GSYM REAL_OF_NUM_POW; REAL_LT_IMP_LE] THEN
  REPEAT CONJ_TAC THENL
   [ASM_SIMP_TAC[REAL_LT_DIV; REAL_ARITH `&0 < &100`];
    ASM_SIMP_TAC[REAL_LE_DIV2_EQ; REAL_ARITH `&0 < &100`];
    SUBGOAL_THEN `&0 < &s:real` ASSUME_TAC THENL
     [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    ASM_SIMP_TAC[LIB_RLOG_POS] THEN
    TRANS_TAC REAL_LE_TRANS `et / &100 * &10 pow 9 / et` THEN CONJ_TAC THENL
     [SUBGOAL_THEN `et / &100 * &10 pow 9 / et = &10 pow 7` SUBST1_TAC THENL
       [UNDISCH_TAC `&0 < et` THEN CONV_TAC REAL_FIELD;
        CONV_TAC REAL_RAT_REDUCE_CONV];
      ALL_TAC] THEN
    ASM_SMT_TAC[REAL_LE_LMUL; LOG_EXP;
      LOG_MONO_LE_IMP];
    TRANS_TAC REAL_LE_TRANS `exp(&s pow 225)` THEN
    ASM_SIMP_TAC[REAL_LT_IMP_LE] THEN
    TRANS_TAC REAL_LE_TRANS `&s pow 225` THEN CONJ_TAC THENL
     [MATCH_MP_TAC REAL_POW_MONO THEN ASM_REWRITE_TAC[] THEN ARITH_TAC;
      MP_TAC(SPEC `&s pow 225` REAL_EXP_LE_X) THEN REAL_ARITH_TAC];
    MESON_TAC[];
    REAL_ARITH_TAC]);;
