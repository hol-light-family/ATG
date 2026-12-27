(* ========================================================================= *)
(* Generator and representative estimates for a digit prime q over Q, exact  *)
(* division by generator powers, and the integral quotients                  *)
(* beta_j / beta_i^t (for i t <= j) with their log-width bounds.             *)
(*                                                                           *)
(* Encoding (K = Q):                                                         *)
(*  - A digit prime is a q with rh_digit_prime q (equivalently prime q); its *)
(*    beta, alpha, the digit cost c and the width constant C are             *)
(*    rh_digit_prime_beta q, _alpha q, _c q, _cc q (see                      *)
(*    RH/rh_primes_digit_defs.ml).                                           *)
(*  - The exact quotient of x by beta_i^t is rh_digit_prime_div_pow q i t x, *)
(*    the integer division (exact when the divisibility holds) and 0 when    *)
(*    not divisible; rh_digit_prime_div and rh_digit_prime_quot_pow are      *)
(*    defined from it.                                                       *)
(*                                                                           *)
(* Overload priority: prioritize_int (stated in the preamble).               *)
(* ========================================================================= *)
(* Pruned for this repository: 20 of the 30 theorems of this file are kept.  *)

type_invention_error := false;;
needs "RH/rh_primes_digit_width.ml";;
prioritize_real();;
prioritize_complex();;
prioritize_num();;
prioritize_int();;
type_invention_error := true;;

let RH_DIGIT_PRIME_Q_POS = prove
 (`!q. rh_digit_prime q ==> 0 < q`,
  MESON_TAC[RH_DIGIT_PRIME; PRIME_IMP_NZ; ARITH_RULE `0 < q <=> ~(q = 0)`]);;

let RH_DIGIT_PRIME_Q_ONE_LT = prove
 (`!q. rh_digit_prime q ==> 1 < q`,
  MESON_TAC[RH_DIGIT_PRIME; PRIME_GE_2; ARITH_RULE `2 <= q ==> 1 < q`]);;

let RH_DIGIT_PRIME_C_POS = prove
 (`!q. rh_digit_prime q ==> &0 < rh_digit_prime_c q`,
  ASM_SMT_TAC[rh_digit_prime_c; rh_digit_cost; LOG_POS_LT; RH_DIGIT_PRIME_Q_ONE_LT]);;

let RH_DIGIT_PRIME_WIDTH_REP = prove
 (`!q j x. rh_digit_prime q
           ==> rh_width_le (rh_digit_prime_rep q j x)
                           (&j * rh_digit_prime_c q + rh_digit_prime_cc q)`,
  SIMP_TAC[rh_digit_prime; rh_digit_prime_c]);;

let RH_DIGIT_PRIME_WIDTH_REP_ONE = prove
 (`!q x. rh_digit_prime q
         ==> rh_width_le (rh_digit_prime_rep_one q x)
                         (rh_digit_prime_c q + rh_digit_prime_cc q)`,
  ASM_SMT_TAC[rh_digit_prime_rep_one; RH_DIGIT_PRIME_WIDTH_REP]);;

let RH_DIGIT_PRIME_WIDTH_BETA = prove
 (`!q j. rh_digit_prime q
         ==> rh_width_le (rh_digit_prime_beta q j)
                         (&j * rh_digit_prime_c q + rh_digit_prime_cc q)`,
  SIMP_TAC[rh_digit_prime; rh_digit_prime_c]);;

let RH_DIGIT_PRIME_WIDTH_ALPHA = prove
 (`!q. rh_digit_prime q
       ==> rh_width_le (rh_digit_prime_alpha q)
                       (rh_digit_prime_c q + rh_digit_prime_cc q)`,
  ASM_SMT_TAC[rh_digit_prime_alpha; RH_DIGIT_PRIME_WIDTH_BETA]);;

let RH_DIGIT_PRIME_BETA_LOWER = prove
 (`!q j. rh_digit_prime q
         ==> exp(&j * rh_digit_prime_c q - rh_digit_prime_cc q) <=
             abs(real_of_int(rh_digit_prime_beta q j))`,
  SIMP_TAC[rh_digit_prime; rh_digit_prime_c]);;

let RH_DIGIT_PRIME_BETA_NE_ZERO = prove
 (`!q j. rh_digit_prime q ==> ~(rh_digit_prime_beta q j = &0)`,
  SIMP_TAC[rh_digit_prime_beta; INT_POW_EQ_0; INT_OF_NUM_EQ] THEN
  MESON_TAC[RH_DIGIT_PRIME_Q_POS; LT_REFL]);;

let RH_DIGIT_PRIME_BETA_POW_DVD_BETA = prove
 (`!q i j t. rh_digit_prime q /\ i * t <= j
             ==> (rh_digit_prime_beta q i) pow t divides rh_digit_prime_beta q j`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[rh_digit_prime_beta; INT_POW_POW] THEN
  FIRST_X_ASSUM(X_CHOOSE_THEN `d:num` SUBST1_TAC o
    REWRITE_RULE[LE_EXISTS]) THEN
  REWRITE_TAC[INT_POW_ADD] THEN CONV_TAC INTEGER_RULE);;

(* ------------------------------------------------------------------------- *)
(* Exact division by generator powers.                                       *)
(* ------------------------------------------------------------------------- *)

let rh_digit_prime_div_pow = new_definition
 `rh_digit_prime_div_pow (q:num) (i:num) (t:num) (x:int) =
        if (rh_digit_prime_beta q i) pow t divides x
        then x div (rh_digit_prime_beta q i) pow t else &0`;;

let RH_DIGIT_PRIME_MUL_DIV_POW = prove
 (`!q i t x. rh_digit_prime q /\ (rh_digit_prime_beta q i) pow t divides x
             ==> (rh_digit_prime_beta q i) pow t *
                 rh_digit_prime_div_pow q i t x = x`,
  ASM_SMT_TAC[rh_digit_prime_div_pow; int_divides; INT_DIV_MUL]);;

let RH_DIGIT_PRIME_WIDTH_DIV_POW = prove
 (`!q i t x h. rh_digit_prime q /\ rh_width_le x h
               ==> rh_width_le (rh_digit_prime_div_pow q i t x)
                     (h - &t * (&i * rh_digit_prime_c q - rh_digit_prime_cc q))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[rh_digit_prime_div_pow] THEN
  COND_CASES_TAC THEN REWRITE_TAC[RH_WIDTH_LE_ZERO] THEN
  FIRST_X_ASSUM(X_CHOOSE_THEN `k:int` SUBST_ALL_TAC o REWRITE_RULE[int_divides]) THEN
  ASM_SIMP_TAC[INT_DIV_MUL; INT_POW_EQ_0; RH_DIGIT_PRIME_BETA_NE_ZERO] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[rh_width_le; int_mul_th; REAL_ABS_MUL]) THEN
  REWRITE_TAC[rh_width_le] THEN
  SUBGOAL_THEN `exp(&t * (&i * rh_digit_prime_c q - rh_digit_prime_cc q)) <=
                abs(real_of_int(rh_digit_prime_beta q i pow t))`
  ASSUME_TAC THENL
   [REWRITE_TAC[int_pow_th; REAL_ABS_POW; REAL_EXP_N] THEN
    ASM_SMT_TAC[REAL_POW_LE2; REAL_EXP_POS_LE; RH_DIGIT_PRIME_BETA_LOWER];
    ALL_TAC] THEN
  ASM_SMT_TAC[REAL_EXP_SUB; REAL_LE_RDIV_EQ; REAL_EXP_POS_LT]);;

let rh_digit_prime_div = new_definition
 `rh_digit_prime_div (q:num) (j:num) (x:int) = rh_digit_prime_div_pow q j 1 x`;;

let RH_DIGIT_PRIME_MUL_DIV = prove
 (`!q j x. rh_digit_prime q /\ rh_digit_prime_beta q j divides x
           ==> rh_digit_prime_beta q j * rh_digit_prime_div q j x = x`,
  ASM_SMT_TAC[rh_digit_prime_div; RH_DIGIT_PRIME_MUL_DIV_POW]);;

let RH_DIGIT_PRIME_WIDTH_DIV = prove
 (`!q j x h. rh_digit_prime q /\ rh_width_le x h
             ==> rh_width_le (rh_digit_prime_div q j x)
                   (h - &j * rh_digit_prime_c q + rh_digit_prime_cc q)`,
  ASM_SMT_TAC[rh_digit_prime_div; RH_DIGIT_PRIME_WIDTH_DIV_POW]);;

(* ------------------------------------------------------------------------- *)
(* Integral quotients beta_j / beta_i^t (for i t <= j).                      *)
(* ------------------------------------------------------------------------- *)

let rh_digit_prime_quot_pow = new_definition
 `rh_digit_prime_quot_pow (q:num) (j:num) (i:num) (t:num) =
        rh_digit_prime_div_pow q i t (rh_digit_prime_beta q j)`;;

let RH_DIGIT_PRIME_MUL_QUOT_POW = prove
 (`!q i j t. rh_digit_prime q /\ i * t <= j
             ==> (rh_digit_prime_beta q i) pow t *
                 rh_digit_prime_quot_pow q j i t = rh_digit_prime_beta q j`,
  ASM_SMT_TAC[rh_digit_prime_quot_pow; RH_DIGIT_PRIME_MUL_DIV_POW;
    RH_DIGIT_PRIME_BETA_POW_DVD_BETA]);;

let RH_DIGIT_PRIME_QUOT_POW_MUL = prove
 (`!q i j t. rh_digit_prime q /\ i * t <= j
             ==> rh_digit_prime_quot_pow q j i t *
                 (rh_digit_prime_beta q i) pow t = rh_digit_prime_beta q j`,
  MESON_TAC[RH_DIGIT_PRIME_MUL_QUOT_POW; INT_MUL_SYM]);;

let RH_DIGIT_PRIME_WIDTH_QUOT_POW = prove
 (`!q j i t. rh_digit_prime q
             ==> rh_width_le (rh_digit_prime_quot_pow q j i t)
                   (&j * rh_digit_prime_c q - &t * (&i * rh_digit_prime_c q) +
                    (&t + &1) * rh_digit_prime_cc q)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[rh_digit_prime_quot_pow] THEN
  ASM_SMT_TAC[RH_DIGIT_PRIME_WIDTH_DIV_POW; RH_DIGIT_PRIME_WIDTH_BETA]);;
