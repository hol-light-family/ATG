(* ========================================================================= *)
(* Beal's conjecture: signature (3,4,k) for every prime k >= 7,              *)
(*     BEAL_MORDELL_EXCLUDE34 :                                              *)
(*       |- !k. prime k /\ 7 <= k ==> beal_exclude 3 4 k                     *)
(*                                                                           *)
(* The argument. For a primitive sum of a^3, b^4, c^k:                       *)
(* BEAL_MORDELL_BOUNDS (with C = a^3, A = b^4, J = c^k) gives the height     *)
(* bound 2^191 on the three terms, and c^k <= 2^167 when k >= 11;            *)
(* BEAL_MORDELL_SIGNS writes the sum as b^4 + v^3 = z^k with |v| = a,        *)
(* |z| = c. If k = 7 or c = 1 (then z^k = z^7) the Klein exclusion applies   *)
(* (BEAL_KLEIN_FINITE347 of Beal/beal_klein_signature347.ml):                *)
(* 2^191 <= 2^240. Otherwise k = 2 m + 1 >= 11, a < 2^64 (from               *)
(* a^3 <= 2^191 < (2^64)^3), and BEAL_MORDELL_FINITE                         *)
(* (Beal/beal_mordell_descent.ml) applies to x = -v, y = b^2, z.             *)
(*                                                                           *)
(* The proof of BEAL_MORDELL_BOUNDS has three case splits (max C A <= 2 J;   *)
(* the height log M of M = max A (max J C) below 30; 256 J <= A) and the     *)
(* labelled facts large, joint, mid, coarse. It uses:                        *)
(* - the third of the rational bounds (third conjunct of                     *)
(*   BEAL_CYCLIC_RATIONAL_BOUNDS, Beal/beal_cyclic_rational.ml) when         *)
(*   max C A <= 2 J;                                                         *)
(* - the bound of degree six for the sum A, J, C (the fact joint) with the   *)
(*   weights (4, 22362/100000) and (7, 13496/100000) or (11, 14718/100000),  *)
(*   taken from BEAL_PAIR_COMBO of Beal/beal_pair_height.ml, which cites     *)
(*   BEAL_CYCLIC_DEGREE_SIX_OF_GLOBAL (under 30 <= log M; the height of      *)
(*   C, A, J is that of A, J, C by BEAL_LOG_HT_PERM);                        *)
(* - the second of the bounds of degree twelve (second conjunct of           *)
(*   BEAL_CYCLIC_DEGREE_TWELVE_OF_GLOBAL,                                    *)
(*   Beal/beal_cyclic_degree_twelve_estimate.ml) when 256 J <= A;            *)
(* - BEAL_CYCLIC_RATIONAL_LOG2_GT of Beal/beal_cyclic_rational.ml            *)
(*   (0.693147 < log 2, from LOG2_APPROX_32); the two                        *)
(*   linear steps need 0.68946 < log 2 (for 2^191) and 0.68614 < log 2 (for  *)
(*   2^167).                                                                 *)
(* The linear steps are REAL_ARITH on the labelled facts; the steps on       *)
(* natural numbers are ARITH_TAC after MAX is unfolded and the powers of two *)
(* are generalized; the conclusions are proved for the logarithms and        *)
(* brought back to natural numbers by BEAL_MORDELL_SIGNATURE34_BITS.         *)
(*                                                                           *)
(* Lemmas: BEAL_MORDELL_SIGNATURE34_BITS (for x > 0: x <= 2^n if and only    *)
(* if log x <= n log 2), BEAL_MORDELL_SIGNATURE34_FROM_RATIO (for x > 0 and  *)
(* x <= 2^n y: log x <= n log 2 + log y).                                    *)
(*                                                                           *)
(* Needs: Beal/beal_primitive_sum.ml (BEAL_PRIMITIVE_SUM_CAB, _ACB, _A_LE,   *)
(* BEAL_FULL_MONO, BEAL_LOG_HT_PERM), Beal/beal_cyclic_bounds.ml,            *)
(* Beal/beal_pair_height.ml (BEAL_PAIR_COMBO; through it                     *)
(* Beal/beal_cyclic_rational.ml: BEAL_CYCLIC_RATIONAL_LOG2_GT),              *)
(* Beal/beal_klein_height_exclusion.ml, Beal/beal_mordell_equations.ml,      *)
(* Beal/beal_mordell_descent.ml, Beal/beal_mordell_certificate.ml,           *)
(* Beal/beal_klein_signature347.ml (BEAL_KLEIN_FINITE347),                   *)
(* Beal/beal_cyclic_rational.ml (BEAL_CYCLIC_RATIONAL_BOUNDS),               *)
(* Beal/beal_cyclic_degree_twelve_estimate.ml                                *)
(* (BEAL_CYCLIC_DEGREE_TWELVE_OF_GLOBAL).                                    *)
(* Used in Beal/beal_main.ml, the assembly of the main theorem               *)
(* (BEAL_MORDELL_EXCLUDE34).                                                 *)
(* Priority: num; integer and real quantities annotated.                     *)
(* ========================================================================= *)

needs "Beal/pbeal_prelude.ml";;
needs "Beal/beal_primitive_sum.ml";;
needs "Beal/beal_cyclic_bounds.ml";;
needs "Beal/beal_pair_height.ml";;
needs "Beal/beal_klein_height_exclusion.ml";;
needs "Beal/beal_mordell_equations.ml";;
needs "Beal/beal_mordell_descent.ml";;
needs "Beal/beal_mordell_certificate.ml";;
needs "Beal/beal_klein_signature347.ml";;
needs "Beal/beal_cyclic_rational.ml";;
needs "Beal/beal_cyclic_degree_twelve_estimate.ml";;

prioritize_real();;
prioritize_num();;

(* Bounds by powers of two, as bounds on the logarithms *)

let BEAL_MORDELL_SIGNATURE34_BITS = prove
 (`!x n. 0 < x ==> (x <= 2 EXP n <=> log(&x) <= &n * log(&2))`,
  ASM_SMT_TAC[LOG_POW; LOG_MONO_LE; REAL_POW_LT;
    REAL_OF_NUM_POW]);;

let BEAL_MORDELL_SIGNATURE34_FROM_RATIO = prove
 (`!x y n. 0 < x /\ x <= 2 EXP n * y
           ==> log(&x) <= &n * log(&2) + log(&y)`,
  ASM_SMT_TAC[LT_NZ; LOG_POW; LOG_MUL; REAL_OF_NUM_LT;
    LOG_MONO_LE_IMP; REAL_OF_NUM_POW; REAL_OF_NUM_MUL]);;

(* The height bounds for a primitive sum of a cube C, a fourth power A and a *)
(* seventh power J.                                                          *)

let BEAL_MORDELL_BOUNDS = prove
 (`!C A J. beal_primitive_sum C A J /\
               beal_full 3 C /\ beal_full 4 A /\ beal_full 7 J
               ==> MAX A (MAX J C) <= 2 EXP 191 /\
                   (beal_full 11 J ==> J <= 2 EXP 167)`,
  LABEL_TAC "c3" (CONJUNCT2(CONJUNCT2 BEAL_CYCLIC_RATIONAL_BOUNDS)) THEN
  LABEL_TAC "combo" BEAL_PAIR_COMBO THEN
  LABEL_TAC "sharp" (CONJUNCT2 BEAL_CYCLIC_DEGREE_TWELVE_OF_GLOBAL) THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `0 < C /\ 0 < A /\ 0 < J` STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `beal_primitive_sum C A J` THEN
    SIMP_TAC[beal_primitive_sum];
    ALL_TAC] THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_PRIMITIVE_SUM_A_LE) THEN
  ASM_CASES_TAC `MAX C A <= 2 * J` THENL
   [(* the third of the rational bounds *)
    ASM_SMT_TAC[BEAL_PRIMITIVE_SUM_CAB; BEAL_FULL_MONO];
    ALL_TAC] THEN
  ABBREV_TAC `M = MAX A (MAX J C)` THEN
  SUBGOAL_THEN `0 < M /\ J <= M /\ M <= 2 EXP 1 * A` STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `beal_log_ht C A J = log(&M)` ASSUME_TAC THENL
   [EXPAND_TAC "M" THEN REWRITE_TAC[GSYM beal_log_ht; BEAL_LOG_HT_PERM];
    ALL_TAC] THEN
  MP_TAC(SPECL [`M:num`; `A:num`; `1`]
    BEAL_MORDELL_SIGNATURE34_FROM_RATIO) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(LABEL_TAC "large") THEN
  LABEL_TAC "ln" BEAL_CYCLIC_RATIONAL_LOG2_GT THEN
  SUBGOAL_THEN `log(&J) <= log(&M)` (LABEL_TAC "jm") THENL
   [ASM_SIMP_TAC[LOG_MONO_LE_IMP; REAL_OF_NUM_LT; REAL_OF_NUM_LE];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `log(&M) <= &191 * log(&2) /\
    (beal_full 11 J ==> log(&J) <= &167 * log(&2))`
  MP_TAC THENL
   [ALL_TAC; ASM_SIMP_TAC[GSYM BEAL_MORDELL_SIGNATURE34_BITS]] THEN
  ASM_CASES_TAC `&30 <= log(&M)` THENL
   [ALL_TAC;
    ASM_SMT_TAC[]] THEN
  (* joint: the degree six bound for the sum A, J, C *)
  SUBGOAL_THEN
   `!n (r:real).
        beal_full n J /\ beal_long_weight n r
        ==> &22362 / &100000 * log(&A) + r * log(&J)
            <= log(&M) / &3 + &2333 / &1000`
   (LABEL_TAC "joint")
  THENL
   [REPEAT STRIP_TAC THEN
    REMOVE_THEN "combo" (MP_TAC o SPECL
     [`C:num`; `A:num`; `J:num`; `4`; `n:num`;
      `&22362 / &100000`; `r:real`]) THEN
    ASM_REWRITE_TAC[beal_short_weight];
    ALL_TAC] THEN
  SUBGOAL_THEN `log(&M) <= &191 * log(&2)` (LABEL_TAC "coarse") THENL
   [ASM_CASES_TAC `256 * J <= A` THENL
     [(* the second of the degree twelve bounds *)
      ASM_SMT_TAC[BEAL_PRIMITIVE_SUM_ACB; BEAL_FULL_MONO;
        BEAL_MORDELL_SIGNATURE34_BITS];
      ALL_TAC] THEN
    MP_TAC(SPECL [`M:num`; `J:num`; `9`]
      BEAL_MORDELL_SIGNATURE34_FROM_RATIO) THEN
    ANTS_TAC THENL
     [ASM_SMT_TAC[];
      DISCH_THEN(LABEL_TAC "mid")] THEN
    USE_THEN "joint" (MP_TAC o SPECL [`7`; `&13496 / &100000`]) THEN
    ASM_SMT_TAC[beal_long_weight];
    ALL_TAC] THEN
  (* the bound for an eleventh power *)
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  USE_THEN "joint" (MP_TAC o SPECL [`11`; `&14718 / &100000`]) THEN
  ASM_SMT_TAC[beal_long_weight]);;

let BEAL_MORDELL_SIGNS = prove
 (`!a b c k.
        beal_primitive_sum (a EXP 3) (b EXP 4) (c EXP k) /\ ODD k
        ==> ?v z:int. abs v = &a /\ abs z = &c /\
                      &b pow 4 + v pow 3 = z pow k`,
  REPEAT GEN_TAC THEN REWRITE_TAC[beal_primitive_sum] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (MP_TAC o last o CONJUNCTS) ASSUME_TAC) THEN
  STRIP_TAC THENL
   [MAP_EVERY EXISTS_TAC [`-- &a:int`; `-- &c:int`];
    MAP_EVERY EXISTS_TAC [`-- &a:int`; `&c:int`];
    MAP_EVERY EXISTS_TAC [`&a:int`; `&c:int`]] THEN
  REWRITE_TAC[INT_ABS_NEG; INT_ABS_NUM; INT_POW_NEG; INT_OF_NUM_POW] THEN
  ASM_SMT_TAC[]);;

(* beal_full j (a EXP k) for j <= k, in the form used below *)

let BEAL_MORDELL_EXCLUDE34 = prove
 (`!k. prime k /\ 7 <= k ==> beal_exclude 3 4 k`,
  X_GEN_TAC `k:num` THEN STRIP_TAC THEN
  REWRITE_TAC[beal_exclude] THEN
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN `~(k = 0) /\ ODD k` STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[PRIME_ODD];
    ALL_TAC] THEN
  FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [beal_primitive_sum]) THEN
  REWRITE_TAC[EXP_LT_0; COPRIME_LEXP; COPRIME_REXP] THEN
  CONV_TAC NUM_REDUCE_CONV THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  (* the height bounds *)
  SUBGOAL_THEN
   `MAX (b EXP 4) (MAX (c EXP k) (a EXP 3)) <= 2 EXP 191 /\
    (beal_full 11 (c EXP k) ==> c EXP k <= 2 EXP 167)`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[BEAL_MORDELL_BOUNDS; BEAL_FULL_POW_LE];
    ALL_TAC] THEN
  (* the signed equation *)
  SUBGOAL_THEN
   `?v z:int. abs v = &a /\ abs z = &c /\ &b pow 4 + v pow 3 = z pow k`
  STRIP_ASSUME_TAC THENL
   [MATCH_MP_TAC BEAL_MORDELL_SIGNS THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `~(v:int = &0) /\ ~(z:int = &0) /\ coprime(&b:int,v) /\ coprime(v:int,z)`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THENL
     [ASM_SMT_TAC[];
      ASM_SMT_TAC[];
      ONCE_REWRITE_TAC[INT_COPRIME_SYM] THEN
      ONCE_REWRITE_TAC[GSYM(CONJUNCT1 INT_COPRIME_ABS)] THEN
      ASM_REWRITE_TAC[GSYM num_coprime];
      ONCE_REWRITE_TAC[GSYM(CONJUNCT1 INT_COPRIME_ABS)] THEN
      ONCE_REWRITE_TAC[GSYM(CONJUNCT2 INT_COPRIME_ABS)] THEN
      ASM_REWRITE_TAC[GSYM num_coprime]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `a EXP 3 <= 2 EXP 191 /\ b EXP 4 <= 2 EXP 191 /\ c EXP k <= 2 EXP 191`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[];
    ALL_TAC] THEN
  ASM_CASES_TAC `k = 7 \/ c = 1` THENL
   [(* the exponent 7, or z = +-1: the Klein exclusion *)
    SUBGOAL_THEN `z pow k = (z:int) pow 7 /\ abs(z pow 7) <= &2 pow 240`
    STRIP_ASSUME_TAC THENL
     [FIRST_X_ASSUM(DISJ_CASES_THEN SUBST_ALL_TAC) THENL
       [REWRITE_TAC[INT_ABS_POW] THEN
        ASM_SMT_TAC[INT_OF_NUM_POW; INT_OF_NUM_LE];
        ASM_REWRITE_TAC[INT_ABS_POW; INT_POW_ONE] THEN
        CONJ_TAC THENL [ALL_TAC; CONV_TAC INT_REDUCE_CONV] THEN
        SUBGOAL_THEN `z:int = &1 \/ z = -- &1` STRIP_ASSUME_TAC THENL
         [UNDISCH_TAC `abs(z:int) = &1` THEN INT_ARITH_TAC;
          ASM_REWRITE_TAC[INT_POW_ONE];
          ASM_REWRITE_TAC[INT_POW_NEG; INT_POW_ONE; GSYM NOT_ODD] THEN
          CONV_TAC NUM_REDUCE_CONV]];
      ALL_TAC] THEN
    MP_TAC(SPECL [`&b:int`; `v:int`; `z:int`] BEAL_KLEIN_FINITE347) THEN
    ASM_REWRITE_TAC[INT_OF_NUM_EQ] THEN
    REWRITE_TAC[INT_ABS_POW; INT_ABS_NUM] THEN
    ASM_SMT_TAC[INT_OF_NUM_POW; INT_OF_NUM_LE];
    ALL_TAC] THEN
  (* k = 2 m + 1 >= 11 and |z| >= 2: the Mordell exclusion *)
  FIRST_X_ASSUM(STRIP_ASSUME_TAC o REWRITE_RULE[DE_MORGAN_THM]) THEN
  UNDISCH_TAC `ODD k` THEN REWRITE_TAC[ODD_EXISTS; ADD1] THEN
  DISCH_THEN(X_CHOOSE_THEN `m:num` SUBST_ALL_TAC) THEN
  SUBGOAL_THEN `5 <= m` ASSUME_TAC THENL
   [ASM_CASES_TAC `m = 4` THENL
     [UNDISCH_TAC `prime(2 * m + 1)` THEN ASM_REWRITE_TAC[] THEN
      CONV_TAC NUM_REDUCE_CONV THEN CONV_TAC(RAND_CONV PRIME_CONV) THEN
      REWRITE_TAC[];
      ASM_ARITH_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN `a < 2 EXP 64` ASSUME_TAC THENL
   [REWRITE_TAC[GSYM NOT_LE] THEN
    DISCH_THEN(MP_TAC o SPEC `3` o MATCH_MP EXP_MONO_LE_IMP) THEN
    ASM_SMT_TAC[];
    ALL_TAC] THEN
  MP_TAC(SPECL [`--v:int`; `(&b:int) pow 2`; `z:int`; `m:num`]
    (REWRITE_RULE[beal_mordell_problem] BEAL_MORDELL_FINITE)) THEN
  ASM_SMT_TAC[INT_COPRIME_NEG; INT_OF_NUM_POW; BEAL_FULL_POW_LE]);;
