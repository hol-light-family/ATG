(* ------------------------------------------------------------------------- *)
(* The scale book for the modular tensor-network diagonal: one centralized   *)
(* hierarchy of natural number parameters, B i = 2 pow (i T).                *)
(*                                                                           *)
(* Encoding:                                                                 *)
(* - A scale is a record of the two free parameters T and far                *)
(*   (tr_tensor_diagonal_mk_scale t f); B is defined from T                  *)
(*   (TR_TENSOR_DIAGONAL_SCALE_B_EQ), and tr_tensor_diagonal_scale s is the  *)
(*   validity predicate (TR_TENSOR_DIAGONAL_SCALE_FAR_LARGE, _T_LARGE,       *)
(*   _T_SMALL).                                                              *)
(* - Names: T, B, L, N, D keep their capital letter                          *)
(*   (tr_tensor_diagonal_scale_T, tr_tensor_diagonal_scale_B,                *)
(*   tr_tensor_diagonal_scale_L, tr_tensor_diagonal_scale_N,                 *)
(*   tr_tensor_diagonal_scale_D), since the slots per cable                  *)
(*   (tr_tensor_diagonal_scale_n) and the processors                         *)
(*   (tr_tensor_diagonal_scale_N) would otherwise get the same name. That    *)
(*   the number of slots is positive is                                      *)
(*   TR_TENSOR_DIAGONAL_SCALE_LOWER_N_POS.                                   *)
(* - The pids are the set tr_tensor_diagonal_scale_pid s of functions        *)
(*   num->bool EXTENSIONAL on the numbers below L; the inputs are the set    *)
(*   tr_tensor_diagonal_scale_input s of functions EXTENSIONAL on the pids.  *)
(* - The constants tr_tensor_diagonal_peak, tr_tensor_diagonal_gap,          *)
(*   tr_tensor_diagonal_horizon are huge: never evaluate them.               *)
(* Arithmetic priority: prioritize_num.                                      *)
(* ------------------------------------------------------------------------- *)
(* Pruned for this repository: 32 of the 33 theorems of this file are kept.  *)

type_invention_error := false;;
needs "Tensor/lib_prelude.ml";;
prioritize_real();;
prioritize_complex();;
prioritize_num();;
type_invention_error := true;;

let tr_tensor_diagonal_peak = new_definition
 `tr_tensor_diagonal_peak = 10 EXP 1000`;;

let tr_tensor_diagonal_gap = new_definition
 `tr_tensor_diagonal_gap = 10 EXP 900`;;

let tr_tensor_diagonal_horizon = new_definition
 `tr_tensor_diagonal_horizon = 10 EXP 5000`;;

let tr_tensor_diagonal_scale_INDUCT,tr_tensor_diagonal_scale_RECURSION = define_type
 "tr_tensor_diagonal_scale = tr_tensor_diagonal_mk_scale num num";;

let tr_tensor_diagonal_scale_T = define
 `tr_tensor_diagonal_scale_T (tr_tensor_diagonal_mk_scale t f) = t`;;

let tr_tensor_diagonal_scale_far = define
 `tr_tensor_diagonal_scale_far (tr_tensor_diagonal_mk_scale t f) = f`;;

let tr_tensor_diagonal_scale_B = new_definition
 `tr_tensor_diagonal_scale_B s i = 2 EXP (i * tr_tensor_diagonal_scale_T s)`;;

let tr_tensor_diagonal_scale = new_definition
 `tr_tensor_diagonal_scale s <=>
    tr_tensor_diagonal_horizon <= tr_tensor_diagonal_scale_far s /\ tr_tensor_diagonal_scale_far s < tr_tensor_diagonal_scale_T s /\
    tr_tensor_diagonal_scale_T s EXP tr_tensor_diagonal_scale_far s < tr_tensor_diagonal_scale_B s 1`;;

let tr_tensor_diagonal_scale_n = new_definition
 `tr_tensor_diagonal_scale_n s = tr_tensor_diagonal_scale_B s tr_tensor_diagonal_peak`;;

let tr_tensor_diagonal_scale_L = new_definition
 `tr_tensor_diagonal_scale_L s = tr_tensor_diagonal_scale_B s 1000000`;;

let tr_tensor_diagonal_scale_N = new_definition
 `tr_tensor_diagonal_scale_N s = 2 EXP tr_tensor_diagonal_scale_L s`;;

let tr_tensor_diagonal_scale_pid = new_definition
 `tr_tensor_diagonal_scale_pid s = {p:num->bool | EXTENSIONAL {i | i < tr_tensor_diagonal_scale_L s} p}`;;

let tr_tensor_diagonal_scale_input = new_definition
 `tr_tensor_diagonal_scale_input s = {x:(num->bool)->bool | EXTENSIONAL (tr_tensor_diagonal_scale_pid s) x}`;;

let tr_tensor_diagonal_scale_D = new_definition
 `tr_tensor_diagonal_scale_D s = tr_tensor_diagonal_scale_N s EXP 2`;;

let TR_TENSOR_DIAGONAL_SCALE_B_EQ = prove
 (`!s i. tr_tensor_diagonal_scale_B s i = 2 EXP (i * tr_tensor_diagonal_scale_T s)`,
  REWRITE_TAC[tr_tensor_diagonal_scale_B]);;

let TR_TENSOR_DIAGONAL_SCALE_FAR_LARGE = prove
 (`!s. tr_tensor_diagonal_scale s ==> tr_tensor_diagonal_horizon <= tr_tensor_diagonal_scale_far s`,
  SIMP_TAC[tr_tensor_diagonal_scale]);;

let TR_TENSOR_DIAGONAL_SCALE_T_LARGE = prove
 (`!s. tr_tensor_diagonal_scale s ==> tr_tensor_diagonal_scale_far s < tr_tensor_diagonal_scale_T s`,
  SIMP_TAC[tr_tensor_diagonal_scale]);;

let TR_TENSOR_DIAGONAL_SCALE_T_SMALL = prove
 (`!s. tr_tensor_diagonal_scale s ==> tr_tensor_diagonal_scale_T s EXP tr_tensor_diagonal_scale_far s < tr_tensor_diagonal_scale_B s 1`,
  SIMP_TAC[tr_tensor_diagonal_scale]);;

let TR_TENSOR_DIAGONAL_SCALE_EXISTS_LARGE = prove
 (`!t. ?s. tr_tensor_diagonal_scale s /\ t <= tr_tensor_diagonal_scale_T s`,
  GEN_TAC THEN
  ABBREV_TAC `f = tr_tensor_diagonal_horizon` THEN
  ABBREV_TAC `u = t + 2 * f` THEN
  EXISTS_TAC `tr_tensor_diagonal_mk_scale (2 EXP (u * 2)) f` THEN
  ASM_REWRITE_TAC[tr_tensor_diagonal_scale; tr_tensor_diagonal_scale_T; tr_tensor_diagonal_scale_far;
                  tr_tensor_diagonal_scale_B; MULT_CLAUSES; LE_REFL] THEN
  SUBGOAL_THEN `u < 2 EXP u /\ 2 EXP u <= 2 EXP (u * 2)` STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[LT_POW2_REFL; LE_EXP] THEN ARITH_TAC; ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [MAP_EVERY UNDISCH_TAC [`t + 2 * f = u`; `u < 2 EXP u`; `2 EXP u <= 2 EXP (u * 2)`] THEN
    ARITH_TAC;
    REWRITE_TAC[EXP_EXP; LT_EXP] THEN DISJ1_TAC THEN CONJ_TAC THENL [ARITH_TAC; ALL_TAC] THEN
    TRANS_TAC LET_TRANS `u * u` THEN CONJ_TAC THENL
     [ASM_SMT_TAC[];
      REWRITE_TAC[ARITH_RULE `u * 2 = u + u`; EXP_ADD] THEN
      MATCH_MP_TAC LT_MULT2 THEN ASM_REWRITE_TAC[]];
    MAP_EVERY UNDISCH_TAC [`t + 2 * f = u`; `u < 2 EXP u`; `2 EXP u <= 2 EXP (u * 2)`] THEN
    ARITH_TAC]);;

let TR_TENSOR_DIAGONAL_SCALE_HORIZON_LT_T = prove
 (`!s. tr_tensor_diagonal_scale s ==> tr_tensor_diagonal_horizon < tr_tensor_diagonal_scale_T s`,
  MESON_TAC[tr_tensor_diagonal_scale; LET_TRANS]);;

let TR_TENSOR_DIAGONAL_SCALE_T_POS = prove
 (`!s. tr_tensor_diagonal_scale s ==> 0 < tr_tensor_diagonal_scale_T s`,
  REWRITE_TAC[tr_tensor_diagonal_scale] THEN ARITH_TAC);;

let TR_TENSOR_DIAGONAL_SCALE_B_ZERO = prove
 (`!s. tr_tensor_diagonal_scale_B s 0 = 1`,
  REWRITE_TAC[tr_tensor_diagonal_scale_B; MULT_CLAUSES; EXP]);;

let TR_TENSOR_DIAGONAL_SCALE_B_ONE = prove
 (`!s. tr_tensor_diagonal_scale_B s 1 = 2 EXP tr_tensor_diagonal_scale_T s`,
  REWRITE_TAC[tr_tensor_diagonal_scale_B; MULT_CLAUSES]);;

let TR_TENSOR_DIAGONAL_SCALE_B_POS = prove
 (`!s i. 0 < tr_tensor_diagonal_scale_B s i`,
  REWRITE_TAC[tr_tensor_diagonal_scale_B; LT_NZ; EXP_EQ_0; ARITH_EQ]);;

let TR_TENSOR_DIAGONAL_SCALE_B_ADD = prove
 (`!s i j. tr_tensor_diagonal_scale_B s (i + j) = tr_tensor_diagonal_scale_B s i * tr_tensor_diagonal_scale_B s j`,
  REWRITE_TAC[tr_tensor_diagonal_scale_B; RIGHT_ADD_DISTRIB; EXP_ADD]);;

let TR_TENSOR_DIAGONAL_SCALE_B_MUL = prove
 (`!s i j. tr_tensor_diagonal_scale_B s (i * j) = tr_tensor_diagonal_scale_B s i EXP j`,
  ASM_SMT_TAC[tr_tensor_diagonal_scale_B; EXP_EXP]);;

let TR_TENSOR_DIAGONAL_SCALE_B_MONO = prove
 (`!s i j. i <= j ==> tr_tensor_diagonal_scale_B s i <= tr_tensor_diagonal_scale_B s j`,
  ASM_SMT_TAC[tr_tensor_diagonal_scale_B; LE_EXP; LE_MULT_RCANCEL]);;

let TR_TENSOR_DIAGONAL_SCALE_L_POS = prove
 (`!s. 0 < tr_tensor_diagonal_scale_L s`,
  REWRITE_TAC[tr_tensor_diagonal_scale_L; TR_TENSOR_DIAGONAL_SCALE_B_POS]);;

let TR_TENSOR_DIAGONAL_SCALE_LOWER_N_POS = prove
 (`!s. 0 < tr_tensor_diagonal_scale_n s`,
  REWRITE_TAC[tr_tensor_diagonal_scale_n; TR_TENSOR_DIAGONAL_SCALE_B_POS]);;

let TR_TENSOR_DIAGONAL_SCALE_N_POS = prove
 (`!s. 0 < tr_tensor_diagonal_scale_N s`,
  REWRITE_TAC[tr_tensor_diagonal_scale_N; LT_NZ; EXP_EQ_0; ARITH_EQ]);;

let TR_TENSOR_DIAGONAL_SCALE_B_FAR_LT_N = prove
 (`!s. tr_tensor_diagonal_scale s ==> tr_tensor_diagonal_scale_B s (tr_tensor_diagonal_scale_far s) < tr_tensor_diagonal_scale_N s`,
  GEN_TAC THEN DISCH_TAC THEN
  REWRITE_TAC[tr_tensor_diagonal_scale_N; tr_tensor_diagonal_scale_L] THEN
  GEN_REWRITE_TAC (LAND_CONV) [tr_tensor_diagonal_scale_B] THEN
  REWRITE_TAC[LT_EXP] THEN DISJ1_TAC THEN REWRITE_TAC[ARITH_RULE `2 <= 2`] THEN
  ABBREV_TAC `T0 = tr_tensor_diagonal_scale_T s` THEN
  TRANS_TAC LTE_TRANS `tr_tensor_diagonal_scale_B s 1 * tr_tensor_diagonal_scale_B s 1` THEN
  ASM_SMT_TAC[TR_TENSOR_DIAGONAL_SCALE_B_ONE; LT_MULT2; LT_POW2_REFL;
    TR_TENSOR_DIAGONAL_SCALE_B_ADD; TR_TENSOR_DIAGONAL_SCALE_B_MONO;
      TR_TENSOR_DIAGONAL_SCALE_T_LARGE]);;
