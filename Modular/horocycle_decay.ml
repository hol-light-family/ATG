(* ========================================================================= *)
(* The two-sided geometric series.                                           *)
(*                                                                           *)
(*   FAMILY_SUMMABLE_EXP_NEG_ABS_INT: the family exp(-d |m|), m an integer,  *)
(*     is summable for d > 0 (family_summable of                             *)
(*     Multivariate/family_sums.ml).                                         *)
(* ========================================================================= *)
(* Pruned for this repository: 1 of the 35 theorems of this file is kept.    *)

needs "Modular/horocycle_coefficients.ml";;
needs "Algebra/matrix_modules.ml";;

prioritize_num();;
prioritize_real();;
prioritize_complex();;

(* ------------------------------------------------------------------------- *)
(* The two-sided geometric series.                                           *)
(* ------------------------------------------------------------------------- *)

let FAMILY_SUMMABLE_EXP_NEG_ABS_INT = prove
 (`!d. &0 < d
       ==> family_summable (:int)
             (\m. lift(exp(--(d * abs(real_of_int m)))))`,
  REPEAT STRIP_TAC THEN
  ONCE_REWRITE_TAC[ISPECL
   [`\m:int. lift(exp(--(d * abs(real_of_int m))))`; `0`; `0`]
   FAMILY_SUMMABLE_INT] THEN
  REWRITE_TAC[NORM_LIFT; REAL_ABS_EXP; int_neg_th; int_of_num_th;
              REAL_ABS_NEG; REAL_ABS_NUM] THEN
  REWRITE_TAC[REAL_ARITH `--(d * &k) = &k * --d`; REAL_EXP_N] THEN
  ASM_SMT_TAC[REAL_SUMMABLE_GP; REAL_ABS_EXP; REAL_SUMMABLE; o_DEF; REAL_EXP_0;
    REAL_EXP_MONO_LT]);;
