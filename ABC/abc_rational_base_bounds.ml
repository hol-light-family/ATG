(* ========================================================================= *)
(* Bounds for the base parameters: s >= 10^10, eps s >= 10^6, s <= k,        *)
(* E <= s, and the jet radius rho is positive with s rho <= eps / 1000.      *)
(*                                                                           *)
(* Encoding: parameters as in ABC/abc_rational_base.ml (P:real#num#num with  *)
(* abc_rational_param P as hypothesis). ABC_RATIONAL_PARAM_LARGE             *)
(* (10^10 <= eps s) is an auxiliary lemma.                                   *)
(* Priority: real.                                                           *)
(* ========================================================================= *)

type_invention_error := false;;
needs "ABC/abc_rational_base.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

let ABC_RATIONAL_PARAM_S_POS = prove
 (`!P. abc_rational_param P ==> &0 < &(abc_rational_param_s P)`,
  ASM_SMT_TAC[abc_rational_param; LIB_RLOG_0]);;

let ABC_RATIONAL_PARAM_LARGE = prove
 (`!P. abc_rational_param P
       ==> &10 pow 10 <= abc_rational_param_eps P * &(abc_rational_param_s P)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP ABC_RATIONAL_PARAM_S_POS) THEN
  FIRST_X_ASSUM(MP_TAC o REWRITE_RULE[abc_rational_param]) THEN
  SPEC_TAC(`&(abc_rational_param_s P):real`,`x:real`) THEN
  SPEC_TAC(`abc_rational_param_eps P`,`e:real`) THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN DISCH_TAC THEN
  UNDISCH_TAC `&40 <= e * lib_rlog x` THEN ASM_SIMP_TAC[LIB_RLOG_POS] THEN
  DISCH_TAC THEN
  SUBGOAL_THEN `log x <= &100 + x / &10 pow 10` ASSUME_TAC THENL
   [MP_TAC(SPEC `x / &10 pow 10` LOG_LT_X) THEN
    MP_TAC(SPEC `&10` LOG_LT_X) THEN
    ASM_SIMP_TAC[LOG_DIV; REAL_LT_DIV; REAL_POW_LT; LOG_POW;
                 REAL_ARITH `&0 < &10`] THEN
    REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `e * log x <= e * (&100 + x / &10 pow 10)` MP_TAC THENL
   [MATCH_MP_TAC REAL_LE_LMUL THEN ASM_SIMP_TAC[REAL_LT_IMP_LE]; ALL_TAC] THEN
  ASM_SMT_TAC[]);;

let ABC_RATIONAL_PARAM_S_MUL = prove
 (`!P. abc_rational_param P
       ==> &10 pow 6 <= abc_rational_param_eps P * &(abc_rational_param_s P)`,
  ASM_SMT_TAC[ABC_RATIONAL_PARAM_LARGE]);;

let ABC_RATIONAL_PARAM_S_LOWER = prove
 (`!P. abc_rational_param P ==> &10 pow 10 <= &(abc_rational_param_s P)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP ABC_RATIONAL_PARAM_LARGE) THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP ABC_RATIONAL_PARAM_S_POS) THEN
  FIRST_X_ASSUM(MP_TAC o REWRITE_RULE[abc_rational_param]) THEN
  SPEC_TAC(`&(abc_rational_param_s P):real`,`x:real`) THEN
  SPEC_TAC(`abc_rational_param_eps P`,`e:real`) THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN REPEAT DISCH_TAC THEN
  TRANS_TAC REAL_LE_TRANS `e * x` THEN ASM_REWRITE_TAC[] THEN
  GEN_REWRITE_TAC RAND_CONV [GSYM REAL_MUL_LID] THEN
  ASM_SMT_TAC[REAL_LE_RMUL]);;

let ABC_RATIONAL_PARAM_ONE_LE_S = prove
 (`!P. abc_rational_param P ==> &1 <= &(abc_rational_param_s P)`,
  ASM_SMT_TAC[ABC_RATIONAL_PARAM_S_LOWER]);;

let ABC_RATIONAL_PARAM_K_LOWER = prove
 (`!P. abc_rational_param P
       ==> &(abc_rational_param_s P) <= &(abc_rational_param_k P)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP ABC_RATIONAL_PARAM_ONE_LE_S) THEN
  FIRST_X_ASSUM(MP_TAC o CONJUNCT2 o CONJUNCT2 o CONJUNCT2 o
                REWRITE_RULE[abc_rational_param]) THEN
  ASM_SMT_TAC[REAL_POW_MONO]);;

let ABC_RATIONAL_PARAM_ONE_LE_K = prove
 (`!P. abc_rational_param P ==> &1 <= &(abc_rational_param_k P)`,
  MESON_TAC[ABC_RATIONAL_PARAM_ONE_LE_S; ABC_RATIONAL_PARAM_K_LOWER;
            REAL_LE_TRANS]);;

let ABC_RATIONAL_PARAM_E_LE = prove
 (`!P. abc_rational_param P
       ==> abc_rational_param_e P <= abc_rational_param_s P`,
  ASM_SMT_TAC[abc_rational_param_e; ABC_NAT_CEIL_LE; ABC_RATIONAL_PARAM_S_MUL;
    abc_rational_param; REAL_LE_LDIV_EQ]);;

let ABC_RATIONAL_PARAM_RHO_POS = prove
 (`!P. abc_rational_param P ==> &0 < abc_rational_param_rho P`,
  SIMP_TAC[abc_rational_param_rho; REAL_LT_DIV; REAL_POW_LT;
           ABC_RATIONAL_PARAM_S_POS; REAL_LT_01]);;

let ABC_RATIONAL_PARAM_RHO_SMALL = prove
 (`!P. abc_rational_param P
       ==> &(abc_rational_param_s P) * abc_rational_param_rho P <=
           abc_rational_param_eps P / &1000`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[abc_rational_param_rho] THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP ABC_RATIONAL_PARAM_S_MUL) THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP ABC_RATIONAL_PARAM_ONE_LE_S) THEN
  FIRST_ASSUM(MP_TAC o CONJUNCT1 o REWRITE_RULE[abc_rational_param]) THEN
  SPEC_TAC(`&(abc_rational_param_s P):real`,`x:real`) THEN
  SPEC_TAC(`abc_rational_param_eps P`,`e:real`) THEN
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `&0 < x` ASSUME_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `x * &1 / x pow 3 = &1000 / x pow 2 * inv(&1000)`
  SUBST1_TAC THENL
   [UNDISCH_TAC `&0 < x` THEN CONV_TAC REAL_FIELD; ALL_TAC] THEN
  REWRITE_TAC[GSYM real_div] THEN
  MATCH_MP_TAC(REAL_ARITH `x <= y ==> x / &1000 <= y / &1000`) THEN
  ASM_SIMP_TAC[REAL_LE_LDIV_EQ; REAL_POW_LT] THEN
  TRANS_TAC REAL_LE_TRANS `e * x` THEN CONJ_TAC THENL
   [ASM_SMT_TAC[];
    REWRITE_TAC[REAL_POW_2; REAL_MUL_ASSOC] THEN
    GEN_REWRITE_TAC LAND_CONV [GSYM REAL_MUL_RID] THEN
    ASM_SMT_TAC[REAL_LE_LMUL]]);;

let ABC_RATIONAL_PARAM_RHO_LE = prove
 (`!P. abc_rational_param P
       ==> abc_rational_param_rho P <= abc_rational_param_eps P / &1000`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP ABC_RATIONAL_PARAM_RHO_SMALL) THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP ABC_RATIONAL_PARAM_ONE_LE_S) THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP ABC_RATIONAL_PARAM_RHO_POS) THEN
  SPEC_TAC(`&(abc_rational_param_s P):real`,`x:real`) THEN
  SPEC_TAC(`abc_rational_param_rho P`,`r:real`) THEN
  REPEAT STRIP_TAC THEN
  TRANS_TAC REAL_LE_TRANS `x * r` THEN ASM_REWRITE_TAC[] THEN
  GEN_REWRITE_TAC LAND_CONV [GSYM REAL_MUL_LID] THEN
  MATCH_MP_TAC REAL_LE_RMUL THEN ASM_SIMP_TAC[REAL_LT_IMP_LE]);;
