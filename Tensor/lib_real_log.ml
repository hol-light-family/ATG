(* ========================================================================= *)
(* The logarithm as a total function on the reals.                           *)
(*                                                                           *)
(*   lib_rlog x     the logarithm of the absolute value of x, 0 at 0         *)
(*                                                                           *)
(* The log of HOL Light is only specified on positive arguments. Statements  *)
(* that apply a logarithm to arguments which may be zero or negative         *)
(* (cardinals of possibly empty sets, absolute values that may vanish) are   *)
(* written with lib_rlog and need no positivity hypotheses. On positive      *)
(* arguments lib_rlog is log (LIB_RLOG_POS). The algebraic laws:             *)
(* LIB_RLOG_MUL and LIB_RLOG_DIV need nonzero arguments, LIB_RLOG_INV,       *)
(* LIB_RLOG_POW and LIB_RLOG_ABS hold for all reals.                         *)
(* Arithmetic priority: real.                                                *)
(* ========================================================================= *)
(* Pruned for this repository: 14 of the 16 theorems of this file are kept.  *)

type_invention_error := false;;
needs "Tensor/lib_prelude.ml";;
needs "Multivariate/transcendentals.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

let lib_rlog = new_definition
 `lib_rlog (x:real) = if x = &0 then &0 else log(abs x)`;;

let LIB_RLOG_0 = prove
 (`lib_rlog(&0) = &0`,
  REWRITE_TAC[lib_rlog]);;

let LIB_RLOG_POS = prove
 (`!x. &0 < x ==> lib_rlog x = log x`,
  REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[lib_rlog; REAL_LT_IMP_NZ; REAL_ARITH `&0 < x ==> abs x = x`]);;

let LIB_RLOG_1 = prove
 (`lib_rlog(&1) = &0`,
  SIMP_TAC[LIB_RLOG_POS; REAL_LT_01; LOG_1]);;

let LIB_RLOG_ABS = prove
 (`!x. lib_rlog(abs x) = lib_rlog x`,
  REWRITE_TAC[lib_rlog; REAL_ABS_ZERO; REAL_ABS_ABS]);;

let LIB_RLOG_EXP = prove
 (`!x. lib_rlog(exp x) = x`,
  SIMP_TAC[LIB_RLOG_POS; REAL_EXP_POS_LT; LOG_EXP]);;

let LIB_RLOG_MUL = prove
 (`!x y. ~(x = &0) /\ ~(y = &0) ==> lib_rlog(x * y) = lib_rlog x + lib_rlog y`,
  SIMP_TAC[lib_rlog; REAL_ENTIRE; REAL_ABS_MUL] THEN
  SIMP_TAC[LOG_MUL; GSYM REAL_ABS_NZ]);;

let LIB_RLOG_INV = prove
 (`!x. lib_rlog(inv x) = --(lib_rlog x)`,
  GEN_TAC THEN ASM_CASES_TAC `x = &0` THEN
  ASM_REWRITE_TAC[lib_rlog; REAL_INV_0; REAL_NEG_0; REAL_INV_EQ_0] THEN
  ASM_SIMP_TAC[REAL_ABS_INV; LOG_INV; GSYM REAL_ABS_NZ]);;

let LIB_RLOG_DIV = prove
 (`!x y. ~(x = &0) /\ ~(y = &0) ==> lib_rlog(x / y) = lib_rlog x - lib_rlog y`,
  SIMP_TAC[real_div; LIB_RLOG_MUL; REAL_INV_EQ_0; LIB_RLOG_INV] THEN
  REAL_ARITH_TAC);;

let LIB_RLOG_POW = prove
 (`!x n. lib_rlog(x pow n) = &n * lib_rlog x`,
  REPEAT GEN_TAC THEN ASM_CASES_TAC `x = &0` THENL
   [ASM_REWRITE_TAC[REAL_POW_ZERO; LIB_RLOG_0; REAL_MUL_RZERO] THEN
    COND_CASES_TAC THEN REWRITE_TAC[LIB_RLOG_0; LIB_RLOG_1];
    ASM_SIMP_TAC[lib_rlog; REAL_POW_EQ_0; REAL_ABS_POW] THEN
    ASM_SIMP_TAC[LOG_POW; GSYM REAL_ABS_NZ]]);;

let LIB_RLOG_NUM = prove
 (`!n. lib_rlog(&n) = if n = 0 then &0 else log(&n)`,
  GEN_TAC THEN COND_CASES_TAC THEN ASM_REWRITE_TAC[LIB_RLOG_0] THEN
  MATCH_MP_TAC LIB_RLOG_POS THEN ASM_REWRITE_TAC[REAL_OF_NUM_LT; LT_NZ]);;

let LIB_RLOG_MONO_LE = prove
 (`!x y. &0 < x /\ x <= y ==> lib_rlog x <= lib_rlog y`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `&0 < y` ASSUME_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  ASM_SIMP_TAC[LIB_RLOG_POS; LOG_MONO_LE]);;

let LIB_RLOG_MONO_LT = prove
 (`!x y. &0 < x /\ x < y ==> lib_rlog x < lib_rlog y`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `&0 < y` ASSUME_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  ASM_SIMP_TAC[LIB_RLOG_POS; LOG_MONO_LT]);;

let LIB_RLOG_NONNEG = prove
 (`!x. &1 <= abs x ==> &0 <= lib_rlog x`,
  REPEAT STRIP_TAC THEN ONCE_REWRITE_TAC[GSYM LIB_RLOG_ABS] THEN
  SUBGOAL_THEN `&0 < abs x` ASSUME_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  ASM_SIMP_TAC[LIB_RLOG_POS; LOG_POS]);;
