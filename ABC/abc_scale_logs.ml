(* ========================================================================= *)
(* Logarithmic bounds for the scale parameters: 1 <= S, 1 <= B, 1 <= n B,    *)
(* mstar <= 2 exp(100 n B), 100 n B <= log mstar <= 101 n B and              *)
(* log N <= 1001 n B.                                                        *)
(*                                                                           *)
(* Encoding.                                                                 *)
(* - Scales as in ABC/abc_scale.ml; N is abc_scale_big_n, so the last bound  *)
(*   is ABC_SCALE_LOG_BIG_N_LE. The casts of mstar and N to the reals are &; *)
(*   their logarithms are plain log (both are >= 1).                         *)
(* - ABC_SCALE_CEIL_EXP_LE and ABC_SCALE_LOG_CEIL_EXP_LE are internal        *)
(*   lemmas.                                                                 *)
(* Priority: real.                                                           *)
(* ========================================================================= *)

type_invention_error := false;;
needs "ABC/abc_scale_bounds.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

let ABC_SCALE_CEIL_EXP_LE = prove
 (`!x. &0 <= x ==> &(abc_nat_ceil(exp x)) <= &2 * exp x`,
  ASM_SMT_TAC[ABC_NAT_CEIL_LT_ADD_ONE; REAL_EXP_LE_X]);;

let ABC_SCALE_LOG_CEIL_EXP_LE = prove
 (`!x. &0 <= x ==> log(&(abc_nat_ceil(exp x))) <= &1 + x`,
  ASM_SMT_TAC[LOG_EXP; LOG_MONO_LE_IMP; ABC_NAT_CEIL_POS;
    REAL_LE_TRANS; ABC_SCALE_CEIL_EXP_LE; REAL_EXP_ADD;
    REAL_LE_RMUL; REAL_EXP_LE_X]);;

let ABC_SCALE_ONE_LE_S = prove
 (`!s:real#num. abc_scale s ==> &1 <= abc_scale_s s`,
  SIMP_TAC[ABC_SCALE_S_GT_ONE; REAL_LT_IMP_LE]);;

let ABC_SCALE_ONE_LE_B = prove
 (`!s:real#num. abc_scale s ==> &1 <= abc_scale_b s`,
  SIMP_TAC[abc_scale_b; REAL_POW_LE_1; ABC_SCALE_ONE_LE_S]);;

let ABC_SCALE_ONE_LE_N_B = prove
 (`!s:real#num. abc_scale s ==> &1 <= &(abc_scale_n s) * abc_scale_b s`,
  REPEAT STRIP_TAC THEN
  GEN_REWRITE_TAC LAND_CONV [GSYM REAL_MUL_LID] THEN
  MATCH_MP_TAC REAL_LE_MUL2 THEN
  ASM_SMT_TAC[ABC_SCALE_ONE_LE_B; abc_scale]);;

let ABC_SCALE_EXP_ARG_NONNEG = prove
 (`!s:real#num c. abc_scale s /\ &0 <= c
                  ==> &0 <= c * &(abc_scale_n s) * abc_scale_b s`,
  ASM_SMT_TAC[REAL_LE_MUL; ABC_SCALE_B_POS]);;

let ABC_SCALE_MSTAR_LE = prove
 (`!s:real#num.
        abc_scale s
        ==> &(abc_scale_mstar s) <=
            &2 * exp(&100 * &(abc_scale_n s) * abc_scale_b s)`,
  ASM_SMT_TAC[abc_scale_mstar; ABC_SCALE_CEIL_EXP_LE;
      ABC_SCALE_EXP_ARG_NONNEG]);;

let ABC_SCALE_LE_LOG_MSTAR = prove
 (`!s:real#num.
        abc_scale s
        ==> &100 * &(abc_scale_n s) * abc_scale_b s <=
            log(&(abc_scale_mstar s))`,
  ASM_SMT_TAC[LOG_EXP; LOG_MONO_LE_IMP; REAL_EXP_POS_LT; abc_scale_mstar;
    ABC_NAT_LE_CEIL]);;

let ABC_SCALE_LOG_MSTAR_LE = prove
 (`!s:real#num.
        abc_scale s
        ==> log(&(abc_scale_mstar s)) <=
            &101 * &(abc_scale_n s) * abc_scale_b s`,
  ASM_SMT_TAC[abc_scale_mstar; ABC_SCALE_LOG_CEIL_EXP_LE;
    ABC_SCALE_ONE_LE_N_B]);;

let ABC_SCALE_LOG_BIG_N_LE = prove
 (`!s:real#num.
        abc_scale s
        ==> log(&(abc_scale_big_n s)) <=
            &1001 * &(abc_scale_n s) * abc_scale_b s`,
  ASM_SMT_TAC[abc_scale_big_n; ABC_SCALE_LOG_CEIL_EXP_LE;
    ABC_SCALE_ONE_LE_N_B]);;
