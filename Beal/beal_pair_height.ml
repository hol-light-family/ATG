(* ========================================================================= *)
(* Beal's conjecture: the height bounds of the Pair cases with a cube:       *)
(* signatures (3,5,k), k >= 7, (3,j,k), j, k >= 7, and (3,5,5).              *)
(*                                                                           *)
(* Needs: Beal/beal_primitive_sum.ml (beal_primitive_sum, beal_full,         *)
(* beal_log_ht and the lemmas BEAL_PRIMITIVE_SUM_..., BEAL_LOG_HT_PERM,      *)
(* BEAL_FULL_MONO), Beal/beal_cyclic_bounds.ml (beal_short_weight,           *)
(* beal_long_weight), Beal/beal_cyclic_degree_twelve_estimate.ml             *)
(* (BEAL_CYCLIC_DEGREE_TWELVE_OF_GLOBAL),                                    *)
(* Beal/beal_cyclic_degree_six_bound.ml (BEAL_CYCLIC_DEGREE_SIX_OF_GLOBAL),  *)
(* Beal/beal_cyclic_rational.ml (BEAL_CYCLIC_RATIONAL_BOUNDS),               *)
(* LOG2_APPROX_32 (Multivariate/cauchy.ml).                                  *)
(*                                                                           *)
(* Statements (X, Y, Z are the three terms of a primitive sum, X the cube;   *)
(* H stands for beal_log_ht X Y Z):                                          *)
(*   BEAL_PAIR_BITS        x < 2^n <=> log x < n log 2, for x > 0            *)
(*   BEAL_PAIR_GAP_ADD     log x <= H and log y <= H - n log 2 give          *)
(*                         log(x + y) <= H + 1/2^n (real x, y > 0)           *)
(*   BEAL_PAIR_HALF        Z <= Y gives H <= log 2 + log Y                   *)
(*   BEAL_PAIR_CLOSE       log Z <= H - 15 log 2 gives                       *)
(*                         H - 1/1000 <= log X and H - 1/1000 <= log Y       *)
(*   BEAL_PAIR_ROOT_BOUND  log Z <= H - 3 n log 2 gives                      *)
(*                         log(Y^(1/3) + Z^(1/3)) <= H/3 + 1/2^n             *)
(*   BEAL_PAIR_COMBO       the bound of degree six (the theorem              *)
(*                         BEAL_CYCLIC_DEGREE_SIX_OF_GLOBAL) for the sum     *)
(*                         Y, Z, X when 30 <= H:                             *)
(*                         a log Y + b log Z <= H/3 + 2.333                  *)
(*   BEAL_PAIR_BOUND357    X 3-full, Y 5-full, Z 7-full, Z <= Y:             *)
(*                         Y < 2^129 and Z < 2^99                            *)
(*   BEAL_PAIR_BOUND375    X 3-full, Y 7-full, Z 5-full, Z <= Y:             *)
(*                         Y < 2^99, or Y < 2^102 and Z < 2^75               *)
(*   BEAL_PAIR_BOUND355    X 3-full, Y 5-full, Z 5-full, Z <= Y:             *)
(*                         Y < 2^191 and Z < 2^165                           *)
(* The first two bounds cite the theorem BEAL_CYCLIC_RATIONAL_BOUNDS (its    *)
(* second clause) and BEAL_PAIR_COMBO; the third uses BEAL_PAIR_COMBO and    *)
(* the theorem BEAL_CYCLIC_DEGREE_TWELVE_OF_GLOBAL (its second clause).      *)
(*                                                                           *)
(* Proofs. Each bound is linear arithmetic (REAL_ARITH) over the six helper  *)
(* facts, the two clauses of the bound theorems and a lower bound for        *)
(* log 2: BEAL_CYCLIC_RATIONAL_LOG2_GT of Beal/beal_cyclic_rational.ml       *)
(* (0.693147 < log 2, from LOG2_APPROX_32, which gives nine digits less one  *)
(* unit); the tightest step, the contradiction with H >= 129 log 2 in        *)
(* BEAL_PAIR_BOUND357, needs 0.69306 < log 2.                                *)
(* BEAL_PAIR_CLOSE_AUX is the lemma of the proof of BEAL_PAIR_CLOSE.         *)
(*                                                                           *)
(* Encoding. Decimal constants are fractions (0.001 = 1/1000, 2.333 =        *)
(* 2333/1000); the real power Y^(1/3) is rpow, as in                         *)
(* BEAL_CYCLIC_RATIONAL_BOUNDS; casts of natural numbers into the reals are  *)
(* written with &.                                                           *)
(*                                                                           *)
(* Used in Beal/beal_pair.ml (BEAL_PAIR_TWO_FIFTH_SORTED,                    *)
(* BEAL_PAIR_ONE_FIFTH, BEAL_PAIR_TWO_SEVEN).                                *)
(* Priority: num (real quantities are annotated or forced by log).           *)
(* ========================================================================= *)
(* Pruned for this repository: 10 of the 11 theorems of this file are kept.  *)

needs "Beal/pbeal_prelude.ml";;
needs "Beal/beal_primitive_sum.ml";;
needs "Beal/beal_cyclic_bounds.ml";;
needs "Beal/beal_cyclic_rational.ml";;
needs "Beal/beal_cyclic_degree_six_bound.ml";;
needs "Beal/beal_cyclic_degree_twelve_estimate.ml";;

prioritize_real();;
prioritize_num();;

(* ------------------------------------------------------------------------- *)
(* Bits and logarithms.                                                      *)
(* ------------------------------------------------------------------------- *)

let BEAL_PAIR_BITS = prove
 (`!x n. 0 < x ==> (x < 2 EXP n <=> log(&x) < &n * log(&2))`,
  ASM_SMT_TAC[LOG_POW; LOG_MONO_LT; REAL_POW_LT;
    REAL_OF_NUM_POW]);;

let BEAL_PAIR_GAP_ADD = prove
 (`!(x:real) (y:real) (H:real) (n:num).
        &0 < x /\ &0 < y /\ log x <= H /\ log y <= H - &n * log(&2)
        ==> log(x + y) <= H + &1 / &2 pow n`,
  REPEAT STRIP_TAC THEN
  GEN_REWRITE_TAC RAND_CONV [GSYM LOG_EXP] THEN
  MATCH_MP_TAC LOG_MONO_LE_IMP THEN
  CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `x <= exp H /\ y <= exp H / &2 pow n` STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[EXP_LOG; REAL_EXP_MONO_LE; REAL_EXP_SUB; REAL_EXP_N];
    ALL_TAC] THEN
  REWRITE_TAC[REAL_EXP_ADD] THEN
  TRANS_TAC REAL_LE_TRANS `exp H * (&1 + &1 / &2 pow n)` THEN
  ASM_SMT_TAC[REAL_LE_LMUL; REAL_EXP_LE_X]);;

(* ------------------------------------------------------------------------- *)
(* A primitive sum whose third term is small.                                *)
(* ------------------------------------------------------------------------- *)

let BEAL_PAIR_HALF = prove
 (`!X Y Z. beal_primitive_sum X Y Z /\ Z <= Y
           ==> beal_log_ht X Y Z <= log(&2) + log(&Y)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[beal_primitive_sum; beal_log_ht] THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  ASM_SIMP_TAC[GSYM LOG_MUL; REAL_OF_NUM_LT; ARITH] THEN
  ASM_SMT_TAC[LOG_MONO_LE_IMP]);;

let BEAL_PAIR_CLOSE_AUX = prove
 (`!m t z. 0 < t /\ 0 < z /\ 0 < m /\ m <= t + z /\
           log(&z) <= log(&m) - &15 * log(&2)
           ==> log(&m) - &1 / &1000 <= log(&t)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[GSYM REAL_NOT_LT] THEN DISCH_TAC THEN
  MP_TAC(SPECL [`&t:real`; `&z:real`; `log(&m) - &1 / &1000`; `14`]
    BEAL_PAIR_GAP_ADD) THEN
  ASM_REWRITE_TAC[REAL_OF_NUM_LT; NOT_IMP] THEN
  REPEAT CONJ_TAC THENL
   [ASM_REAL_ARITH_TAC;
    MP_TAC BEAL_CYCLIC_RATIONAL_LOG2_GT THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `log(&m) <= log(&t + &z)` MP_TAC THENL
   [MATCH_MP_TAC LOG_MONO_LE_IMP THEN
    ASM_REWRITE_TAC[REAL_OF_NUM_ADD; REAL_OF_NUM_LT; REAL_OF_NUM_LE];
    CONV_TAC REAL_RAT_REDUCE_CONV THEN REAL_ARITH_TAC]);;

let BEAL_PAIR_CLOSE = prove
 (`!X Y Z. beal_primitive_sum X Y Z /\
           log(&Z) <= beal_log_ht X Y Z - &15 * log(&2)
           ==> beal_log_ht X Y Z - &1 / &1000 <= log(&X) /\
               beal_log_ht X Y Z - &1 / &1000 <= log(&Y)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[beal_primitive_sum; beal_log_ht] THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  CONJ_TAC THEN MATCH_MP_TAC BEAL_PAIR_CLOSE_AUX THEN
  EXISTS_TAC `Z:num` THEN ASM_SMT_TAC[]);;

let BEAL_PAIR_ROOT_BOUND = prove
 (`!X Y Z n. beal_primitive_sum X Y Z /\
             log(&Z) <= beal_log_ht X Y Z - &3 * &n * log(&2)
             ==> log(&Y rpow (&1 / &3) + &Z rpow (&1 / &3))
                 <= beal_log_ht X Y Z / &3 + &1 / &2 pow n`,
  ASM_SMT_TAC[BEAL_PAIR_GAP_ADD; BEAL_PRIMITIVE_SUM_LOGB_LE;
    beal_primitive_sum; RPOW_POS_LT; LOG_RPOW]);;

(* ------------------------------------------------------------------------- *)
(* The degree six bound for the sum Y, Z, X.                                 *)
(* ------------------------------------------------------------------------- *)

let BEAL_PAIR_COMBO = prove
 (`!X Y Z j k (a:real) (b:real).
          beal_primitive_sum X Y Z /\
          beal_full 3 X /\ beal_full j Y /\ beal_full k Z /\
          beal_short_weight j a /\ beal_long_weight k b /\
          &30 <= beal_log_ht X Y Z
          ==> a * log(&Y) + b * log(&Z)
              <= beal_log_ht X Y Z / &3 + &2333 / &1000`,
  MP_TAC BEAL_CYCLIC_DEGREE_SIX_OF_GLOBAL THEN
  DISCH_TAC THEN REPEAT GEN_TAC THEN
  STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPECL
   [`Y:num`; `Z:num`; `X:num`; `j:num`; `k:num`; `a:real`; `b:real`]) THEN
  ASM_SIMP_TAC[BEAL_PRIMITIVE_SUM_BCA; BEAL_LOG_HT_PERM] THEN
  ASM_REAL_ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* The three height bounds.                                                  *)
(* ------------------------------------------------------------------------- *)

let BEAL_PAIR_BOUND357 = prove
 (`!X Y Z. beal_primitive_sum X Y Z /\
               beal_full 3 X /\ beal_full 5 Y /\ beal_full 7 Z /\ Z <= Y
               ==> Y < 2 EXP 129 /\ Z < 2 EXP 99`,
  LABEL_TAC "c6" (CONJUNCT1(CONJUNCT2 BEAL_CYCLIC_RATIONAL_BOUNDS)) THEN
  LABEL_TAC "combo" BEAL_PAIR_COMBO THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `0 < Y /\ 0 < Z` STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `beal_primitive_sum X Y Z` THEN
    SIMP_TAC[beal_primitive_sum];
    ALL_TAC] THEN
  ASM_SIMP_TAC[BEAL_PAIR_BITS] THEN
  FIRST_ASSUM(LABEL_TAC "ly" o MATCH_MP BEAL_PRIMITIVE_SUM_LOGB_LE) THEN
  FIRST_ASSUM(LABEL_TAC "lz" o MATCH_MP BEAL_PRIMITIVE_SUM_LOGC_LE) THEN
  LABEL_TAC "ln" BEAL_CYCLIC_RATIONAL_LOG2_GT THEN
  ASM_CASES_TAC `beal_log_ht X Y Z < &99 * log(&2)` THENL
   [ASM_SMT_TAC[];
    POP_ASSUM(LABEL_TAC "big" o REWRITE_RULE[REAL_NOT_LT])] THEN
  REMOVE_THEN "combo" (MP_TAC o SPECL
   [`X:num`; `Y:num`; `Z:num`; `5`; `7`;
    `&25609 / &100000`; `&13496 / &100000`]) THEN
  ASM_REWRITE_TAC[beal_short_weight; beal_long_weight] THEN
  ANTS_TAC THENL
   [MAP_EVERY (fun l -> USE_THEN l MP_TAC) ["big"; "ln"] THEN
    REAL_ARITH_TAC;
    DISCH_THEN(LABEL_TAC "d")] THEN
  MP_TAC(SPEC_ALL BEAL_PAIR_HALF) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(LABEL_TAC "half") THEN
  MP_TAC(SPEC_ALL BEAL_PAIR_CLOSE) THEN
  ASM_REWRITE_TAC[] THEN
  ANTS_TAC THENL
   [MAP_EVERY (fun l -> USE_THEN l MP_TAC) ["big"; "d"; "half"; "ln"] THEN
    REAL_ARITH_TAC;
    DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "cx") (LABEL_TAC "cy"))] THEN
  SUBGOAL_THEN `beal_log_ht X Y Z < &129 * log(&2)` (LABEL_TAC "lim") THENL
   [REWRITE_TAC[GSYM REAL_NOT_LE] THEN DISCH_THEN(LABEL_TAC "ge") THEN
    MP_TAC(SPECL [`X:num`; `Y:num`; `Z:num`; `10`] BEAL_PAIR_ROOT_BOUND) THEN
    ANTS_TAC THENL
     [ASM_SMT_TAC[];
      DISCH_THEN(LABEL_TAC "arch")] THEN
    REMOVE_THEN "c6" (MP_TAC o SPECL [`X:num`; `Y:num`; `Z:num`]) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN MATCH_MP_TAC BEAL_FULL_MONO THEN
      EXISTS_TAC `7` THEN ASM_REWRITE_TAC[] THEN ARITH_TAC;
      ALL_TAC] THEN
    ASM_SMT_TAC[];
    ALL_TAC] THEN
  MAP_EVERY (fun l -> USE_THEN l MP_TAC) ["lim"; "cy"; "d"; "ln"; "ly"] THEN
  REAL_ARITH_TAC);;

let BEAL_PAIR_BOUND375 = prove
 (`!X Y Z. beal_primitive_sum X Y Z /\
               beal_full 3 X /\ beal_full 7 Y /\ beal_full 5 Z /\ Z <= Y
               ==> Y < 2 EXP 99 \/ Y < 2 EXP 102 /\ Z < 2 EXP 75`,
  LABEL_TAC "c6" (CONJUNCT1(CONJUNCT2 BEAL_CYCLIC_RATIONAL_BOUNDS)) THEN
  LABEL_TAC "combo" BEAL_PAIR_COMBO THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `0 < Y /\ 0 < Z` STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `beal_primitive_sum X Y Z` THEN
    SIMP_TAC[beal_primitive_sum];
    ALL_TAC] THEN
  ASM_SIMP_TAC[BEAL_PAIR_BITS] THEN
  FIRST_ASSUM(LABEL_TAC "ly" o MATCH_MP BEAL_PRIMITIVE_SUM_LOGB_LE) THEN
  FIRST_ASSUM(LABEL_TAC "lz" o MATCH_MP BEAL_PRIMITIVE_SUM_LOGC_LE) THEN
  LABEL_TAC "ln" BEAL_CYCLIC_RATIONAL_LOG2_GT THEN
  ASM_CASES_TAC `beal_log_ht X Y Z < &99 * log(&2)` THENL
   [ASM_SMT_TAC[];
    POP_ASSUM(LABEL_TAC "big" o REWRITE_RULE[REAL_NOT_LT])] THEN
  DISJ2_TAC THEN
  REMOVE_THEN "combo" (MP_TAC o SPECL
   [`X:num`; `Y:num`; `Z:num`; `7`; `5`;
    `&28297 / &100000`; `&11453 / &100000`]) THEN
  ASM_REWRITE_TAC[beal_short_weight; beal_long_weight] THEN
  ANTS_TAC THENL
   [MAP_EVERY (fun l -> USE_THEN l MP_TAC) ["big"; "ln"] THEN
    REAL_ARITH_TAC;
    DISCH_THEN(LABEL_TAC "d")] THEN
  MP_TAC(SPEC_ALL BEAL_PAIR_HALF) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(LABEL_TAC "half") THEN
  SUBGOAL_THEN `log(&Z) <= beal_log_ht X Y Z - &21 * log(&2)`
   (LABEL_TAC "gap")
  THENL
   [MAP_EVERY (fun l -> USE_THEN l MP_TAC) ["big"; "d"; "half"; "ln"] THEN
    REAL_ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(SPEC_ALL BEAL_PAIR_CLOSE) THEN
  ANTS_TAC THENL
   [ASM_SMT_TAC[];
    DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "cx") (LABEL_TAC "cy"))] THEN
  SUBGOAL_THEN `beal_log_ht X Y Z < &102 * log(&2)` (LABEL_TAC "lim") THENL
   [MP_TAC(SPECL [`X:num`; `Y:num`; `Z:num`; `7`] BEAL_PAIR_ROOT_BOUND) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN USE_THEN "gap" MP_TAC THEN REAL_ARITH_TAC;
      DISCH_THEN(LABEL_TAC "arch")] THEN
    REMOVE_THEN "c6" (MP_TAC o SPECL [`X:num`; `Z:num`; `Y:num`]) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[BEAL_PRIMITIVE_SUM_ACB] THEN
      MATCH_MP_TAC BEAL_FULL_MONO THEN
      EXISTS_TAC `7` THEN ASM_REWRITE_TAC[] THEN ARITH_TAC;
      ALL_TAC] THEN
    ASM_SMT_TAC[];
    ALL_TAC] THEN
  MAP_EVERY (fun l -> USE_THEN l MP_TAC) ["lim"; "cy"; "d"; "ln"; "ly"] THEN
  REAL_ARITH_TAC);;

let BEAL_PAIR_BOUND355 = prove
 (`!X Y Z. beal_primitive_sum X Y Z /\
               beal_full 3 X /\ beal_full 5 Y /\ beal_full 5 Z /\ Z <= Y
               ==> Y < 2 EXP 191 /\ Z < 2 EXP 165`,
  LABEL_TAC "combo" BEAL_PAIR_COMBO THEN
  LABEL_TAC "sharp" (CONJUNCT2 BEAL_CYCLIC_DEGREE_TWELVE_OF_GLOBAL) THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `0 < X /\ 0 < Y /\ 0 < Z` STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `beal_primitive_sum X Y Z` THEN
    SIMP_TAC[beal_primitive_sum];
    ALL_TAC] THEN
  ASM_SIMP_TAC[BEAL_PAIR_BITS] THEN
  FIRST_ASSUM(LABEL_TAC "ly" o MATCH_MP BEAL_PRIMITIVE_SUM_LOGB_LE) THEN
  FIRST_ASSUM(LABEL_TAC "lz" o MATCH_MP BEAL_PRIMITIVE_SUM_LOGC_LE) THEN
  LABEL_TAC "ln" BEAL_CYCLIC_RATIONAL_LOG2_GT THEN
  ASM_CASES_TAC `beal_log_ht X Y Z < &165 * log(&2)` THENL
   [ASM_SMT_TAC[];
    POP_ASSUM(LABEL_TAC "big" o REWRITE_RULE[REAL_NOT_LT])] THEN
  REMOVE_THEN "combo" (MP_TAC o SPECL
   [`X:num`; `Y:num`; `Z:num`; `5`; `5`;
    `&25609 / &100000`; `&11453 / &100000`]) THEN
  ASM_REWRITE_TAC[beal_short_weight; beal_long_weight] THEN
  ANTS_TAC THENL
   [MAP_EVERY (fun l -> USE_THEN l MP_TAC) ["big"; "ln"] THEN
    REAL_ARITH_TAC;
    DISCH_THEN(LABEL_TAC "d")] THEN
  MP_TAC(SPEC_ALL BEAL_PAIR_HALF) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(LABEL_TAC "half") THEN
  SUBGOAL_THEN `256 * Z <= Y` ASSUME_TAC THENL
   [ASM_SIMP_TAC[GSYM REAL_OF_NUM_LE; GSYM REAL_OF_NUM_MUL; GSYM LOG_MONO_LE;
      REAL_OF_NUM_LT; REAL_LT_MUL; ARITH; LOG_MUL] THEN
    SUBGOAL_THEN `log(&256) = &8 * log(&2)` SUBST1_TAC THENL
     [ASM_SMT_TAC[LOG_POW];
      ALL_TAC] THEN
    MAP_EVERY (fun l -> USE_THEN l MP_TAC) ["big"; "d"; "half"; "ln"] THEN
    REAL_ARITH_TAC;
    ALL_TAC] THEN
  ASM_SMT_TAC[BEAL_PRIMITIVE_SUM_ACB; BEAL_FULL_MONO; BEAL_PAIR_BITS]);;
