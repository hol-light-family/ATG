(* ========================================================================= *)
(* The absolute first moment of the standard Gaussian, unnormalized: the     *)
(* integral of abs x times exp(-x^2/2) over the line is 2 (with the density  *)
(* exp(-x^2/2) / sqrt(2 pi), sqrt(2 pi) times the mean of abs x is 2).       *)
(*                                                                           *)
(* Main result: TR_HAS_REAL_INTEGRAL_ABS_GAUSSIAN (the unnormalized integral *)
(* 2).                                                                       *)
(*                                                                           *)
(* Encoding:                                                                 *)
(*  - The integrand is abs x * exp(--(x pow 2 / &2)): the density of the     *)
(*    standard Gaussian without its factor 1 / sqrt(&2 times pi).            *)
(*  - The integrability of the integrand is stated with the value (HOL       *)
(*    integrals of non-integrable functions are unspecified).                *)
(*                                                                           *)
(* Arithmetic: real. The file sets prioritize_real() in its preamble and     *)
(* annotates the types of its numeric variables anyway.                      *)
(* ========================================================================= *)
(* Pruned for this repository: 3 of the 4 theorems of this file are kept.    *)

type_invention_error := false;;
needs "Tensor/lib_prelude.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* The half-line moment, by the fundamental theorem of calculus on [0,a]    *)
(* and monotone convergence.                                                *)
(* ------------------------------------------------------------------------- *)

let TR_SHARED_GAUSSIAN_ABSOLUTE_FTC = prove
 (`!a. &0 <= a
       ==> ((\x. x * exp(--(x pow 2 / &2))) has_real_integral
            (&1 - exp(--(a pow 2 / &2)))) (real_interval[&0,a])`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`\x:real. --exp(--(x pow 2 / &2))`;
                 `\x:real. x * exp(--(x pow 2 / &2))`; `&0`; `a:real`]
         REAL_FUNDAMENTAL_THEOREM_OF_CALCULUS) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [X_GEN_TAC `x:real` THEN DISCH_TAC THEN
    MATCH_MP_TAC HAS_REAL_DERIVATIVE_ATREAL_WITHIN THEN
    REAL_DIFF_TAC THEN ASM_SMT_TAC[];
    ASM_SMT_TAC[REAL_EXP_0]]);;

let TR_SHARED_GAUSSIAN_ABSOLUTE_HALFLINE = prove
 (`((\x. x * exp(--(x pow 2 / &2))) has_real_integral &1) {x | &0 <= x}`,
  MP_TAC(ISPECL
   [`\k:num x:real. if x IN real_interval[&0,&k]
                    then x * exp(--(x pow 2 / &2)) else &0`;
    `\x:real. x * exp(--(x pow 2 / &2))`; `{x:real | &0 <= x}`]
   REAL_MONOTONE_CONVERGENCE_INCREASING) THEN
  SUBGOAL_THEN
   `!k. ((\x:real. if x IN real_interval[&0,&k]
                   then x * exp(--(x pow 2 / &2)) else &0) has_real_integral
         (&1 - exp(--(&k pow 2 / &2)))) {x:real | &0 <= x}`
  ASSUME_TAC THENL
   [GEN_TAC THEN REWRITE_TAC[HAS_REAL_INTEGRAL_RESTRICT_INTER] THEN
    SUBGOAL_THEN `real_interval[&0,&k] INTER {x:real | &0 <= x} =
                  real_interval[&0,&k]` SUBST1_TAC THENL
     [REWRITE_TAC[EXTENSION; IN_INTER; IN_REAL_INTERVAL; IN_ELIM_THM] THEN
      REAL_ARITH_TAC;
      MATCH_MP_TAC TR_SHARED_GAUSSIAN_ABSOLUTE_FTC THEN REWRITE_TAC[REAL_POS]];
    ALL_TAC] THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [ASM_MESON_TAC[real_integrable_on];
      ASM_SMT_TAC[IN_REAL_INTERVAL; REAL_LE_MUL;
        REAL_EXP_POS_LE];
      X_GEN_TAC `x:real` THEN REWRITE_TAC[IN_ELIM_THM] THEN DISCH_TAC THEN
      MATCH_MP_TAC REALLIM_EVENTUALLY THEN
      REWRITE_TAC[EVENTUALLY_SEQUENTIALLY] THEN
      MP_TAC(SPEC `x:real` REAL_ARCH_SIMPLE) THEN
      DISCH_THEN(X_CHOOSE_TAC `n:num`) THEN EXISTS_TAC `n:num` THEN
      ASM_SMT_TAC[IN_REAL_INTERVAL];
      REWRITE_TAC[real_bounded; FORALL_IN_GSPEC; IN_UNIV] THEN
      EXISTS_TAC `&1` THEN X_GEN_TAC `k:num` THEN
      FIRST_X_ASSUM(SUBST1_TAC o MATCH_MP REAL_INTEGRAL_UNIQUE o
                    SPEC `k:num`) THEN
      MP_TAC(SPEC `--(&k pow 2 / &2)` REAL_EXP_POS_LT) THEN
      SUBGOAL_THEN `exp(--(&k pow 2 / &2)) <= &1` MP_TAC THENL
       [ASM_SMT_TAC[REAL_EXP_0; REAL_EXP_MONO_LE; REAL_LE_POW_2];
        REAL_ARITH_TAC]];
    ALL_TAC] THEN
  ASM_SIMP_TAC[REAL_INTEGRAL_UNIQUE] THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[HAS_REAL_INTEGRAL_INTEGRABLE_INTEGRAL] THEN
  MATCH_MP_TAC(ISPEC `sequentially` REALLIM_UNIQUE) THEN
  EXISTS_TAC `\k. &1 - exp(--(&k pow 2 / &2))` THEN
  ASM_REWRITE_TAC[TRIVIAL_LIMIT_SEQUENTIALLY] THEN
  SUBGOAL_THEN `((\k. &1 - exp(--(&k pow 2 / &2))) ---> &1 - &0) sequentially`
  MP_TAC THENL [ALL_TAC; REWRITE_TAC[REAL_SUB_RZERO]] THEN
  MATCH_MP_TAC REALLIM_SUB THEN REWRITE_TAC[REALLIM_CONST] THEN
  MATCH_MP_TAC REALLIM_NULL_COMPARISON THEN
  EXISTS_TAC `\n. inv(&n)` THEN REWRITE_TAC[REALLIM_1_OVER_N] THEN
  REWRITE_TAC[EVENTUALLY_SEQUENTIALLY] THEN EXISTS_TAC `1` THEN
  X_GEN_TAC `n:num` THEN DISCH_TAC THEN
  REWRITE_TAC[REAL_ABS_EXP] THEN
  SUBGOAL_THEN `&0 < &n` ASSUME_TAC THENL
   [REWRITE_TAC[REAL_OF_NUM_LT] THEN ASM_ARITH_TAC; ALL_TAC] THEN
  REWRITE_TAC[REAL_EXP_NEG] THEN MATCH_MP_TAC REAL_LE_INV2 THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(SPEC `&n pow 2 / &2` REAL_EXP_LE_X) THEN
  MP_TAC(SPEC `&n - &1` REAL_LE_POW_2) THEN REAL_ARITH_TAC);;


let TR_HAS_REAL_INTEGRAL_ABS_GAUSSIAN = prove
 (`((\x:real. abs x * exp(--(x pow 2 / &2))) has_real_integral &2) (:real)`,
  SUBGOAL_THEN `(:real) = {x | &0 <= x} UNION IMAGE (--) {x | &0 <= x}`
  SUBST1_TAC THENL
   [REWRITE_TAC[EXTENSION; IN_UNION; IN_IMAGE; IN_UNIV; IN_ELIM_THM] THEN
    REWRITE_TAC[REAL_ARITH `x:real = --y <=> --x = y`; UNWIND_THM1] THEN
    REAL_ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(ISPECL [`\x:real. abs x * exp(--(x pow 2 / &2))`; `&1`; `&1`;
                 `{x:real | &0 <= x}`; `IMAGE (--) {x:real | &0 <= x}`]
         HAS_REAL_INTEGRAL_UNION) THEN
  REWRITE_TAC[REAL_ARITH `&1 + &1 = &2`] THEN DISCH_THEN MATCH_MP_TAC THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC HAS_REAL_INTEGRAL_EQ THEN
    EXISTS_TAC `\x. x * exp(--(x pow 2 / &2))` THEN
    REWRITE_TAC[TR_SHARED_GAUSSIAN_ABSOLUTE_HALFLINE; IN_ELIM_THM] THEN
    SIMP_TAC[real_abs];
    REWRITE_TAC[GSYM HAS_REAL_INTEGRAL_REFLECT_GEN] THEN
    MATCH_MP_TAC HAS_REAL_INTEGRAL_EQ THEN
    EXISTS_TAC `\x. x * exp(--(x pow 2 / &2))` THEN
    REWRITE_TAC[TR_SHARED_GAUSSIAN_ABSOLUTE_HALFLINE; IN_ELIM_THM] THEN
    SIMP_TAC[REAL_ABS_NEG; REAL_POW_NEG; ARITH; real_abs];
    MATCH_MP_TAC REAL_NEGLIGIBLE_SUBSET THEN EXISTS_TAC `{&0}` THEN
    ASM_SMT_TAC[REAL_NEGLIGIBLE_SING; IN_IMAGE]]);;
