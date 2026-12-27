(* ========================================================================= *)
(* The exponential ladder L s i = exp (f s i) of a rate s, indexed by the    *)
(* integers: on the central range |i| <= cap the rungs are the powers        *)
(* (beal_rate_r s (&1))^(i/res), beyond it each rung is the exponential of   *)
(* the rung cap steps below (iterated exponentials), and                     *)
(* L s (-i) = 1 / L s i; with the rounding functions on indices that bound   *)
(* products and square roots of rungs by rungs.                              *)
(*                                                                           *)
(*   beal_rate_ladder_cap              10^20, an integer: the half-width of  *)
(*                                     the central range                     *)
(*   beal_rate_ladder_res              10^6, an integer: the number of steps *)
(*                                     per unit exponent                     *)
(*   beal_rate_ladder_step s           log (beal_rate_r s (&1)) / res        *)
(*   beal_rate_ladder_f s i            the log coordinates on the ladder     *)
(*   beal_rate_ladder_plus_core i j    upper product rounding in the         *)
(*                                     core-core case                        *)
(*   beal_rate_ladder_plus_tail i j    upper product rounding when the first *)
(*                                     index is furthest out                 *)
(*   beal_rate_ladder_plus i j         the product, rounded up               *)
(*   beal_rate_ladder_half i           the square root, rounded up           *)
(*   beal_rate_ladder_l s i            the ladder, indexed by the integers   *)
(*                                                                           *)
(* Encoding.                                                                 *)
(* - beal_rate_ladder_f is introduced by new_specification from the          *)
(*   existence of a function with the defining equation                      *)
(*   (BEAL_RATE_LADDER_F_EXISTS, by recursion on num_of_int(abs i)); the     *)
(*   theorem beal_rate_ladder_f is that equation, and                        *)
(*   BEAL_RATE_LADDER_F_CORE, _F_TAIL, _F_LOW follow at once.                *)
(* - The division by 2 in beal_rate_ladder_half is the Euclidean (floor)     *)
(*   division: div of int.ml.                                                *)
(* - sqrt and log are applied to rungs only, which are positive.             *)
(* Lemmas: BEAL_RATE_LADDER_F_EXISTS (the existence behind the definition    *)
(* of beal_rate_ladder_f), BEAL_RATE_LADDER_F_MONOTONE (the monotone form of *)
(* BEAL_RATE_LADDER_F_STRICT_MONO) and BEAL_RATE_LADDER_L_MONOTONE (the      *)
(* ladder is monotone in the index),                                         *)
(* BEAL_RATE_LADDER_EXP_QUAD (x * x <= &4 * exp x for &0 <= x, from          *)
(* REAL_EXP_LE_X at x / 2; for BEAL_RATE_LADDER_SEAM).                       *)
(* BEAL_RATE_LADDER_GAP_AUX is proved by well-founded induction on abs i     *)
(* (WF_INT_MEASURE).                                                         *)
(* Inputs: Beal/beal_rate.ml (the type of rates, beal_rate_r).               *)
(* Arithmetic priority: real.                                                *)
(* ========================================================================= *)
(* Pruned for this repository: 48 of the 49 theorems of this file are kept.  *)

type_invention_error := false;;
needs "Beal/pbeal_prelude.ml";;
needs "Beal/beal_prelude.ml";;
needs "Beal/beal_rate.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* The constants of the ladder and the log coordinates f.                    *)
(* ------------------------------------------------------------------------- *)

(* The half-width of the central range *)
let beal_rate_ladder_cap = new_definition
 `beal_rate_ladder_cap:int = &100000000000000000000`;;

(* The number of steps per unit exponent *)
let beal_rate_ladder_res = new_definition
 `beal_rate_ladder_res:int = &1000000`;;

let BEAL_RATE_LADDER_CAP_POS = prove
 (`&0 < beal_rate_ladder_cap`,
  REWRITE_TAC[beal_rate_ladder_cap] THEN CONV_TAC INT_REDUCE_CONV);;

let beal_rate_ladder_step = new_definition
 `beal_rate_ladder_step (s:beal_rate) =
    log(beal_rate_r s (&1)) / real_of_int beal_rate_ladder_res`;;

let BEAL_RATE_LADDER_STEP_BIG = prove
 (`!s. &10 pow 24 <= beal_rate_ladder_step s`,
  ASM_SMT_TAC[BEAL_RATE_LOG_BIG_P; beal_rate_ladder_step; beal_rate_ladder_res]);;

let BEAL_RATE_LADDER_ONE_LE_STEP = prove
 (`!s. &1 <= beal_rate_ladder_step s`,
  ASM_SMT_TAC[BEAL_RATE_LADDER_STEP_BIG]);;

(* exp x >= (1 + x / 2)^2 >= x^2 / 4 *)
let BEAL_RATE_LADDER_EXP_QUAD = prove
 (`!x. &0 <= x ==> x * x <= &4 * exp x`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `exp x = exp(x / &2) * exp(x / &2)` SUBST1_TAC THENL
   [REWRITE_TAC[GSYM REAL_EXP_ADD] THEN AP_TERM_TAC THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(SPEC `x / &2` REAL_EXP_LE_X) THEN
  SUBGOAL_THEN `&0 <= x / &2` MP_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SPEC_TAC(`exp(x / &2)`,`e:real`) THEN GEN_TAC THEN REPEAT DISCH_TAC THEN
  TRANS_TAC REAL_LE_TRANS `&4 * ((&1 + x / &2) * (&1 + x / &2))` THEN
  ASM_SMT_TAC[REAL_LE_MUL2]);;

let BEAL_RATE_LADDER_SEAM = prove
 (`!s. &2 * (real_of_int beal_rate_ladder_cap * beal_rate_ladder_step s) <=
       exp(beal_rate_ladder_step s)`,
  GEN_TAC THEN
  MP_TAC(SPEC_ALL BEAL_RATE_LADDER_STEP_BIG) THEN
  REWRITE_TAC[beal_rate_ladder_cap; int_of_num_th] THEN
  SPEC_TAC(`beal_rate_ladder_step s`,`x:real`) THEN GEN_TAC THEN DISCH_TAC THEN
  MP_TAC(SPEC `x:real` BEAL_RATE_LADDER_EXP_QUAD) THEN
  ANTS_TAC THENL [POP_ASSUM MP_TAC THEN REAL_ARITH_TAC; ALL_TAC] THEN
  MP_TAC(SPECL [`&800000000000000000000`; `x:real`; `x:real`] REAL_LE_RMUL) THEN
  ANTS_TAC THENL [POP_ASSUM MP_TAC THEN REAL_ARITH_TAC; ALL_TAC] THEN
  REAL_ARITH_TAC);;

(* the existence behind beal_rate_ladder_f (well-founded recursion on |i|) *)
let BEAL_RATE_LADDER_F_EXISTS = prove
 (`?f:beal_rate->int->real. !s i. f s i =
     if beal_rate_ladder_cap < i then exp(f s (i - beal_rate_ladder_cap))
     else if i < --beal_rate_ladder_cap
     then --exp(f s (--i - beal_rate_ladder_cap))
     else real_of_int i * beal_rate_ladder_step s`,
  REWRITE_TAC[GSYM SKOLEM_THM] THEN GEN_TAC THEN
  MATCH_MP_TAC(DISCH_ALL(prove_general_recursive_function_exists
   `?f:int->real. !i. f i =
       if beal_rate_ladder_cap < i then exp(f (i - beal_rate_ladder_cap))
       else if i < --beal_rate_ladder_cap
       then --exp(f (--i - beal_rate_ladder_cap))
       else real_of_int i * beal_rate_ladder_step s`)) THEN
  EXISTS_TAC `MEASURE (\i:int. num_of_int(abs i))` THEN
  REWRITE_TAC[WF_MEASURE; MEASURE; GSYM INT_OF_NUM_LT] THEN
  ASM_SMT_TAC[BEAL_RATE_LADDER_CAP_POS]);;

(* The log coordinates on the ladder (the defining equation) *)
let beal_rate_ladder_f = new_specification ["beal_rate_ladder_f"]
  BEAL_RATE_LADDER_F_EXISTS;;

let BEAL_RATE_LADDER_F_CORE = prove
 (`!s i. --beal_rate_ladder_cap <= i /\ i <= beal_rate_ladder_cap
         ==> beal_rate_ladder_f s i = real_of_int i * beal_rate_ladder_step s`,
  ASM_SMT_TAC[beal_rate_ladder_f]);;

let BEAL_RATE_LADDER_F_TAIL = prove
 (`!s i. beal_rate_ladder_cap < i
         ==> beal_rate_ladder_f s i =
             exp(beal_rate_ladder_f s (i - beal_rate_ladder_cap))`,
  ASM_SMT_TAC[beal_rate_ladder_f]);;

let BEAL_RATE_LADDER_F_LOW = prove
 (`!s i. i < --beal_rate_ladder_cap
         ==> beal_rate_ladder_f s i =
             --exp(beal_rate_ladder_f s (--i - beal_rate_ladder_cap))`,
  ASM_SMT_TAC[beal_rate_ladder_f; BEAL_RATE_LADDER_CAP_POS]);;

let BEAL_RATE_LADDER_F_ZERO = prove
 (`!s. beal_rate_ladder_f s (&0) = &0`,
  ASM_SMT_TAC[BEAL_RATE_LADDER_F_CORE; BEAL_RATE_LADDER_CAP_POS]);;

let BEAL_RATE_LADDER_F_ONE = prove
 (`!s. beal_rate_ladder_f s (&1) = beal_rate_ladder_step s`,
  ASM_SMT_TAC[BEAL_RATE_LADDER_F_CORE; beal_rate_ladder_cap]);;

let BEAL_RATE_LADDER_F_NEG = prove
 (`!s i. beal_rate_ladder_f s (--i) = --(beal_rate_ladder_f s i)`,
  ASM_SMT_TAC[BEAL_RATE_LADDER_F_TAIL; BEAL_RATE_LADDER_F_LOW;
    BEAL_RATE_LADDER_F_CORE]);;

let BEAL_RATE_LADDER_F_ADD_CAP = prove
 (`!s i. &0 < i
         ==> beal_rate_ladder_f s (i + beal_rate_ladder_cap) =
             exp(beal_rate_ladder_f s i)`,
  ASM_SMT_TAC[BEAL_RATE_LADDER_F_TAIL]);;

let BEAL_RATE_LADDER_F_NONNEG = prove
 (`!s i. &0 <= i ==> &0 <= beal_rate_ladder_f s i`,
  ASM_SMT_TAC[BEAL_RATE_LADDER_F_TAIL; REAL_EXP_POS_LE; BEAL_RATE_LADDER_F_CORE;
    REAL_LE_MUL; BEAL_RATE_LADDER_ONE_LE_STEP]);;

let BEAL_RATE_LADDER_ONE_LE_F = prove
 (`!s i. &0 < i ==> &1 <= beal_rate_ladder_f s i`,
  REPEAT STRIP_TAC THEN
  ASM_CASES_TAC `beal_rate_ladder_cap < i` THENL
   [ASM_SMT_TAC[BEAL_RATE_LADDER_F_TAIL; BEAL_RATE_LADDER_F_NONNEG; REAL_EXP_LE_X];
    ALL_TAC] THEN
  MP_TAC(SPEC_ALL BEAL_RATE_LADDER_F_CORE) THEN
  ANTS_TAC THENL
   [MP_TAC BEAL_RATE_LADDER_CAP_POS THEN ASM_INT_ARITH_TAC; ALL_TAC] THEN
  DISCH_THEN SUBST1_TAC THEN
  GEN_REWRITE_TAC LAND_CONV [GSYM REAL_MUL_LID] THEN
  MATCH_MP_TAC REAL_LE_MUL2 THEN
  ASM_SMT_TAC[BEAL_RATE_LADDER_ONE_LE_STEP]);;

let BEAL_RATE_LADDER_GAP_AUX = prove
 (`!s i. &0 <= i
         ==> &1 + beal_rate_ladder_f s i <= beal_rate_ladder_f s (i + &1) /\
             (beal_rate_ladder_cap <= i
              ==> &2 * beal_rate_ladder_f s i <=
                  beal_rate_ladder_f s (i + &1))`,
  GEN_TAC THEN MATCH_MP_TAC WF_INT_MEASURE THEN
  EXISTS_TAC `\i:int. abs i` THEN REWRITE_TAC[INT_ABS_POS] THEN
  X_GEN_TAC `i:int` THEN DISCH_TAC THEN DISCH_TAC THEN
  ASM_CASES_TAC `i < beal_rate_ladder_cap` THENL
   [ASM_SMT_TAC[BEAL_RATE_LADDER_F_CORE; BEAL_RATE_LADDER_ONE_LE_STEP];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `&2 * beal_rate_ladder_f s i <= beal_rate_ladder_f s (i + &1)`
  ASSUME_TAC THENL
   [ALL_TAC;
    ASM_SMT_TAC[BEAL_RATE_LADDER_ONE_LE_F; BEAL_RATE_LADDER_CAP_POS]] THEN
  ASM_CASES_TAC `i = beal_rate_ladder_cap` THENL
   [ASM_SMT_TAC[BEAL_RATE_LADDER_F_ADD_CAP; BEAL_RATE_LADDER_F_CORE;
     BEAL_RATE_LADDER_CAP_POS; BEAL_RATE_LADDER_SEAM];
    ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `i - beal_rate_ladder_cap`) THEN
  ANTS_TAC THENL
   [MP_TAC BEAL_RATE_LADDER_CAP_POS THEN ASM_INT_ARITH_TAC; ALL_TAC] THEN
  ANTS_TAC THENL [ASM_INT_ARITH_TAC; ALL_TAC] THEN
  DISCH_THEN(MP_TAC o CONJUNCT1) THEN
  MP_TAC(SPEC_ALL BEAL_RATE_LADDER_F_TAIL) THEN
  ANTS_TAC THENL [ASM_INT_ARITH_TAC; ALL_TAC] THEN DISCH_THEN SUBST1_TAC THEN
  MP_TAC(SPECL [`s:beal_rate`; `i + &1:int`] BEAL_RATE_LADDER_F_TAIL) THEN
  ANTS_TAC THENL [ASM_INT_ARITH_TAC; ALL_TAC] THEN DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[INT_ARITH `(i + &1) - c:int = (i - c) + &1`] THEN
  SPEC_TAC(`beal_rate_ladder_f s ((i - beal_rate_ladder_cap) + &1)`,
           `b:real`) THEN
  SPEC_TAC(`beal_rate_ladder_f s (i - beal_rate_ladder_cap)`,`a:real`) THEN
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  TRANS_TAC REAL_LE_TRANS `exp(&1 + a)` THEN
  ASM_SMT_TAC[REAL_EXP_ADD; REAL_LE_RMUL; REAL_EXP_POS_LE; REAL_EXP_LE_X;
    REAL_EXP_MONO_LE]);;

let BEAL_RATE_LADDER_GAP = prove
 (`!s i. &1 + beal_rate_ladder_f s i <= beal_rate_ladder_f s (i + &1)`,
  ASM_SMT_TAC[BEAL_RATE_LADDER_GAP_AUX; BEAL_RATE_LADDER_F_NEG]);;

let BEAL_RATE_LADDER_F_STRICT_MONO = prove
 (`!s i j. i < j ==> beal_rate_ladder_f s i < beal_rate_ladder_f s j`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `!n. beal_rate_ladder_f s i < beal_rate_ladder_f s ((i + &n) + &1)`
  ASSUME_TAC THENL
   [INDUCT_TAC THEN ASM_SMT_TAC[BEAL_RATE_LADDER_GAP];
    ALL_TAC] THEN
  MP_TAC(SPEC `j - i - &1:int` (GSYM INT_OF_NUM_EXISTS)) THEN
  ASM_SMT_TAC[]);;

(* the monotone form of BEAL_RATE_LADDER_F_STRICT_MONO *)
let BEAL_RATE_LADDER_F_MONOTONE = prove
 (`!s i j. i <= j ==> beal_rate_ladder_f s i <= beal_rate_ladder_f s j`,
  REWRITE_TAC[INT_LE_LT] THEN REPEAT STRIP_TAC THEN
   ASM_SIMP_TAC[BEAL_RATE_LADDER_F_STRICT_MONO; REAL_LT_IMP_LE; REAL_LE_REFL]);;

(* ------------------------------------------------------------------------- *)
(* Rounding of indices: products and square roots.                           *)
(* ------------------------------------------------------------------------- *)

(* Upper product rounding in the core-core case *)
let beal_rate_ladder_plus_core = new_definition
 `beal_rate_ladder_plus_core (i:int) (j:int) =
    if beal_rate_ladder_cap < i + j then beal_rate_ladder_cap + &1
    else if i + j < --beal_rate_ladder_cap then --beal_rate_ladder_cap
    else i + j`;;

(* Upper product rounding when the first index is furthest out *)
let beal_rate_ladder_plus_tail = new_definition
 `beal_rate_ladder_plus_tail (i:int) (j:int) =
    if i = --j then &0 else if &0 < j then i + &1 else i`;;

(* The product, rounded up *)
let beal_rate_ladder_plus = new_definition
 `beal_rate_ladder_plus (i:int) (j:int) =
    if abs i <= beal_rate_ladder_cap /\ abs j <= beal_rate_ladder_cap
    then beal_rate_ladder_plus_core i j
    else if abs i < abs j then beal_rate_ladder_plus_tail j i
    else beal_rate_ladder_plus_tail i j`;;

(* The square root, rounded up *)
let beal_rate_ladder_half = new_definition
 `beal_rate_ladder_half (i:int) =
    if beal_rate_ladder_cap < i then i
    else if i < --beal_rate_ladder_cap then i + &1
    else (i + &1) div &2`;;

let BEAL_RATE_LADDER_PLUS_CORE_BOUND = prove
 (`!s i j. abs i <= beal_rate_ladder_cap /\ abs j <= beal_rate_ladder_cap
           ==> beal_rate_ladder_f s i + beal_rate_ladder_f s j <=
               beal_rate_ladder_f s (beal_rate_ladder_plus_core i j)`,
  ASM_SMT_TAC[beal_rate_ladder_plus_core; BEAL_RATE_LADDER_GAP_AUX;
    BEAL_RATE_LADDER_F_MONOTONE;
    BEAL_RATE_LADDER_F_CORE; REAL_ADD_RDISTRIB; REAL_LE_RMUL; int_le;
    BEAL_RATE_LADDER_ONE_LE_STEP]);;

let BEAL_RATE_LADDER_PLUS_TAIL_BOUND = prove
 (`!s i j. beal_rate_ladder_cap < abs i /\ abs j <= abs i
           ==> beal_rate_ladder_f s i + beal_rate_ladder_f s j <=
               beal_rate_ladder_f s (beal_rate_ladder_plus_tail i j)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[beal_rate_ladder_plus_tail] THEN
  ASSUME_TAC BEAL_RATE_LADDER_CAP_POS THEN
  COND_CASES_TAC THENL
   [ASM_REWRITE_TAC[BEAL_RATE_LADDER_F_NEG; BEAL_RATE_LADDER_F_ZERO] THEN
    REAL_ARITH_TAC;
    ALL_TAC] THEN
  COND_CASES_TAC THENL
   [ASM_CASES_TAC `i:int < &0` THENL
     [MP_TAC(SPECL [`s:beal_rate`; `j:int`; `--(i + &1):int`]
        BEAL_RATE_LADDER_F_MONOTONE) THEN
      ASM_SMT_TAC[BEAL_RATE_LADDER_GAP_AUX; BEAL_RATE_LADDER_F_NEG];
      ASM_SMT_TAC[BEAL_RATE_LADDER_F_MONOTONE; BEAL_RATE_LADDER_GAP_AUX]];
    MP_TAC(SPECL [`s:beal_rate`; `j:int`; `&0:int`]
      BEAL_RATE_LADDER_F_MONOTONE) THEN
    ASM_SMT_TAC[BEAL_RATE_LADDER_F_ZERO]]);;

let BEAL_RATE_LADDER_PLUS_BOUND = prove
 (`!s i j. beal_rate_ladder_f s i + beal_rate_ladder_f s j <=
           beal_rate_ladder_f s (beal_rate_ladder_plus i j)`,
  ASM_SMT_TAC[beal_rate_ladder_plus; BEAL_RATE_LADDER_PLUS_CORE_BOUND;
    BEAL_RATE_LADDER_PLUS_TAIL_BOUND]);;

let BEAL_RATE_LADDER_HALF_BOUND = prove
 (`!s i. beal_rate_ladder_f s i <=
         &2 * beal_rate_ladder_f s (beal_rate_ladder_half i)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[beal_rate_ladder_half] THEN
  ASSUME_TAC BEAL_RATE_LADDER_CAP_POS THEN
  COND_CASES_TAC THENL
   [MP_TAC(SPEC_ALL BEAL_RATE_LADDER_F_NONNEG) THEN
    ANTS_TAC THENL [ASM_INT_ARITH_TAC; REAL_ARITH_TAC];
    ALL_TAC] THEN
  COND_CASES_TAC THENL
   [ASM_SMT_TAC[BEAL_RATE_LADDER_GAP_AUX; BEAL_RATE_LADDER_F_NEG];
    ALL_TAC] THEN
  ASM_SMT_TAC[BEAL_RATE_LADDER_F_CORE; REAL_MUL_ASSOC; REAL_LE_RMUL;
    int_mul_th; BEAL_RATE_LADDER_ONE_LE_STEP]);;

(* ------------------------------------------------------------------------- *)
(* The ladder.                                                               *)
(* ------------------------------------------------------------------------- *)

(* The ladder, indexed by the integers *)
let beal_rate_ladder_l = new_definition
 `beal_rate_ladder_l (s:beal_rate) (i:int) = exp(beal_rate_ladder_f s i)`;;

let BEAL_RATE_LADDER_L_POS = prove
 (`!s i. &0 < beal_rate_ladder_l s i`,
  REWRITE_TAC[beal_rate_ladder_l; REAL_EXP_POS_LT]);;

(* the ladder is monotone in the index *)
let BEAL_RATE_LADDER_L_MONOTONE = prove
 (`!s i j. i <= j ==> beal_rate_ladder_l s i <= beal_rate_ladder_l s j`,
  SIMP_TAC[beal_rate_ladder_l; REAL_EXP_MONO_LE; BEAL_RATE_LADDER_F_MONOTONE]);;

let BEAL_RATE_LADDER_L_ZERO = prove
 (`!s. beal_rate_ladder_l s (&0) = &1`,
  REWRITE_TAC[beal_rate_ladder_l; BEAL_RATE_LADDER_F_ZERO; REAL_EXP_0]);;

let BEAL_RATE_LADDER_L_NEG = prove
 (`!s i. beal_rate_ladder_l s (--i) = inv(beal_rate_ladder_l s i)`,
  REWRITE_TAC[beal_rate_ladder_l; BEAL_RATE_LADDER_F_NEG; REAL_EXP_NEG]);;

let BEAL_RATE_LADDER_L_GAP = prove
 (`!s i j. i < j ==> &2 * beal_rate_ladder_l s i <= beal_rate_ladder_l s j`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[beal_rate_ladder_l] THEN
  TRANS_TAC REAL_LE_TRANS `exp(&1 + beal_rate_ladder_f s i)` THEN
  ASM_SMT_TAC[REAL_EXP_ADD; REAL_LE_RMUL; REAL_EXP_POS_LE; REAL_EXP_LE_X;
    REAL_EXP_MONO_LE; REAL_LE_TRANS; BEAL_RATE_LADDER_GAP;
    BEAL_RATE_LADDER_F_MONOTONE]);;

let BEAL_RATE_LADDER_L_MUL = prove
 (`!s i j. beal_rate_ladder_l s i * beal_rate_ladder_l s j <=
           beal_rate_ladder_l s (beal_rate_ladder_plus i j)`,
  REWRITE_TAC[beal_rate_ladder_l; GSYM REAL_EXP_ADD; REAL_EXP_MONO_LE;
               BEAL_RATE_LADDER_PLUS_BOUND]);;

let BEAL_RATE_LADDER_L_MUL_LOWER = prove
 (`!s i j. beal_rate_ladder_l s (--(beal_rate_ladder_plus (--i) (--j))) <=
           beal_rate_ladder_l s i * beal_rate_ladder_l s j`,
  ASM_SMT_TAC[beal_rate_ladder_l; REAL_EXP_ADD; REAL_EXP_MONO_LE;
    BEAL_RATE_LADDER_F_NEG; BEAL_RATE_LADDER_PLUS_BOUND]);;

let BEAL_RATE_LADDER_L_SQRT = prove
 (`!s i. sqrt(beal_rate_ladder_l s i) <=
         beal_rate_ladder_l s (beal_rate_ladder_half i)`,
  ASM_SMT_TAC[beal_rate_ladder_l; REAL_LE_LSQRT; REAL_EXP_POS_LE; REAL_EXP_N;
    REAL_EXP_MONO_LE; BEAL_RATE_LADDER_HALF_BOUND]);;

let BEAL_RATE_LADDER_L_SQRT_LOWER = prove
 (`!s i. beal_rate_ladder_l s (--(beal_rate_ladder_half (--i))) <=
         sqrt(beal_rate_ladder_l s i)`,
  ASM_SMT_TAC[beal_rate_ladder_l; REAL_LE_RSQRT; REAL_EXP_N; REAL_EXP_MONO_LE;
    BEAL_RATE_LADDER_F_NEG; BEAL_RATE_LADDER_HALF_BOUND]);;

let BEAL_RATE_LADDER_L_ONE_BIG = prove
 (`!s. &10 pow 30 <= beal_rate_ladder_l s (&1)`,
  ASM_SMT_TAC[beal_rate_ladder_l; BEAL_RATE_LADDER_F_ONE; BEAL_RATE_LADDER_SEAM;
    BEAL_RATE_LADDER_STEP_BIG; beal_rate_ladder_cap]);;

(* The powers of the rate in the central range are rungs *)
let BEAL_RATE_LADDER_L_RATE = prove
 (`!s k. abs(k * beal_rate_ladder_res) <= beal_rate_ladder_cap
         ==> beal_rate_r s k = beal_rate_ladder_l s (k * beal_rate_ladder_res)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[beal_rate_ladder_l] THEN
  ASM_SMT_TAC[BEAL_RATE_LADDER_F_CORE; beal_rate_ladder_step; BEAL_RATE_LOG_R;
    beal_rate_ladder_res; int_of_num_th; EXP_LOG;
    BEAL_RATE_R_POS]);;

let BEAL_RATE_LADDER_L_EXP = prove
 (`!s i. &0 < i
         ==> exp(beal_rate_ladder_l s i) =
             beal_rate_ladder_l s (i + beal_rate_ladder_cap)`,
  SIMP_TAC[beal_rate_ladder_l; BEAL_RATE_LADDER_F_ADD_CAP]);;

let BEAL_RATE_LADDER_L_LOG = prove
 (`!s i. beal_rate_ladder_cap < i
         ==> log(beal_rate_ladder_l s i) =
             beal_rate_ladder_l s (i - beal_rate_ladder_cap)`,
  SIMP_TAC[beal_rate_ladder_l; LOG_EXP; BEAL_RATE_LADDER_F_TAIL]);;

let BEAL_RATE_LADDER_L_LOG_NEG = prove
 (`!s i. log(beal_rate_ladder_l s (--i)) = --log(beal_rate_ladder_l s i)`,
  SIMP_TAC[BEAL_RATE_LADDER_L_NEG; LOG_INV; BEAL_RATE_LADDER_L_POS]);;

let BEAL_RATE_LADDER_L_LOG_BIG = prove
 (`!s i. &0 < i ==> &1 <= log(beal_rate_ladder_l s i)`,
  SIMP_TAC[beal_rate_ladder_l; LOG_EXP; BEAL_RATE_LADDER_ONE_LE_F]);;

let BEAL_RATE_LADDER_L_LOG_CORE = prove
 (`!s i. i <= beal_rate_ladder_cap
         ==> log(beal_rate_ladder_l s i) <= beal_rate_ladder_l s (&1)`,
  ASM_SMT_TAC[beal_rate_ladder_l; LOG_EXP; BEAL_RATE_LADDER_F_MONOTONE;
    BEAL_RATE_LADDER_F_CORE; BEAL_RATE_LADDER_SEAM; beal_rate_ladder_cap;
    int_of_num_th;
    REAL_POS; BEAL_RATE_LADDER_ONE_LE_STEP]);;

type_invention_error := false;;
