(* ========================================================================= *)
(* Beal's conjecture: the Pair cases, that is, all sorted triples of reduced *)
(* exponents with smallest exponent at least four or middle exponent at      *)
(* least five.                                                               *)
(*                                                                           *)
(* Needs: Beal/beal_primitive_sum.ml, Beal/beal_cyclic_bounds.ml (the        *)
(* weight tables; the line is idle here), Beal/beal_pair_height.ml           *)
(* (BEAL_PAIR_BOUND357, BEAL_PAIR_BOUND375, BEAL_PAIR_BOUND355),             *)
(* Beal/beal_pair_rectangles.ml (beal_pair_rect and the search               *)
(* propositions), FLT4 (Library/pythagorean.ml),                             *)
(* Beal/beal_pair_search_five_large.ml (BEAL_PAIR_SEARCH_FIVE_LARGE),        *)
(* Beal/beal_pair_search_five_small.ml (BEAL_PAIR_SEARCH_FIVE_SMALL),        *)
(* Beal/beal_pair_search_four.ml (BEAL_PAIR_SEARCH_FOUR),                    *)
(* Beal/beal_pair_search_seven.ml (BEAL_PAIR_SEARCH_SEVEN),                  *)
(* Beal/beal_pair_fifth.ml (BEAL_PAIR_FIFTH_LOWER),                          *)
(* Beal/beal_cyclic_rational.ml (BEAL_CYCLIC_RATIONAL_BOUNDS).               *)
(* BEAL_PAIR_MEM_EXPS of Beal/beal_pair_rectangles.ml is not needed here,    *)
(* since the searches are stated with conditions on the exponents and not    *)
(* with lists.                                                               *)
(*                                                                           *)
(* The lower bound for two fifth powers (for nonzero integers x, y, z with   *)
(* x, y coprime and x^5 + y^5 = z^3, 6954^3 <= abs x + abs y) is the theorem *)
(* BEAL_PAIR_FIFTH_LOWER of Beal/beal_pair_fifth.ml;                         *)
(* BEAL_PAIR_TWO_FIFTH_SORTED cites it.                                      *)
(*                                                                           *)
(* Main statement, BEAL_PAIR_EXCLUDE:                                        *)
(*   |-  !i j k. beal_reduced_exponent i /\ beal_reduced_exponent j /\       *)
(*               beal_reduced_exponent k /\ i <= j /\ j <= k /\              *)
(*               (4 <= i \/ 5 <= j)                                          *)
(*               ==> beal_exclude i j k                                      *)
(* This is the first hypothesis of BEAL_CONJECTURE_OF_SIGNATURE_FAMILIES     *)
(* (Beal/beal_signatures.ml). It has no further hypothesis: the proofs cite  *)
(* the two rectangles of (3,5,k) (BEAL_PAIR_SEARCH_FIVE_LARGE,               *)
(* BEAL_PAIR_SEARCH_FIVE_SMALL, in BEAL_PAIR_ONE_FIFTH), the search of the   *)
(* exponents from four (BEAL_PAIR_SEARCH_FOUR, in BEAL_PAIR_ALL_FOUR) and    *)
(* the search of (3,j,k) from seven (BEAL_PAIR_SEARCH_SEVEN, in              *)
(* BEAL_PAIR_TWO_SEVEN): all four searches; and the lower bound              *)
(* BEAL_PAIR_FIFTH_LOWER (in BEAL_PAIR_TWO_FIFTH_SORTED).                    *)
(*                                                                           *)
(* The height bounds are theorems as well. The three rational bounds are     *)
(* BEAL_CYCLIC_RATIONAL_BOUNDS, cited in BEAL_PAIR_ALL_FOUR and in           *)
(* BEAL_PAIR_BOUND357, BEAL_PAIR_BOUND375 (Beal/beal_pair_height.ml).        *)
(* The bound of degree six is BEAL_CYCLIC_DEGREE_SIX_OF_GLOBAL, cited in     *)
(* BEAL_PAIR_COMBO (Beal/beal_pair_height.ml), through which the height      *)
(* bounds use it.                                                            *)
(* The two bounds of degree twelve are BEAL_CYCLIC_DEGREE_TWELVE_OF_GLOBAL,  *)
(* cited in BEAL_PAIR_BOUND355 (Beal/beal_pair_height.ml).                   *)
(*                                                                           *)
(* The cases (each a theorem below):                                         *)
(*   BEAL_PAIR_ALL_FOUR   4 <= i <= j <= k: (4,4,4) is BEAL_PAIR_FOUR        *)
(*     (FLT4); otherwise the bound 2^74 of BEAL_CYCLIC_RATIONAL_BOUNDS,      *)
(*     exponents capped at 73, and BEAL_PAIR_SEARCH_FOUR through             *)
(*     BEAL_PAIR_LIFT_FOUR.                                                  *)
(*   BEAL_PAIR_TWO_FIFTH  (3,5,5): BEAL_PAIR_BOUND355 gives y^5 < 2^191 and  *)
(*     z^5 < 2^165 for z <= y, hence y + z < 6954^3, against                 *)
(*     BEAL_PAIR_FIFTH_LOWER.                                                *)
(*   BEAL_PAIR_ONE_FIFTH  (3,5,k), k >= 7: BEAL_PAIR_BOUND357 or             *)
(*     BEAL_PAIR_BOUND375 gives y^5 < 2^129 and z^k < 2^99, or y^5 < 2^75    *)
(*     and z^k < 2^102; k capped at 103; BEAL_PAIR_SEARCH_FIVE_LARGE, resp.  *)
(*     BEAL_PAIR_SEARCH_FIVE_SMALL, through BEAL_PAIR_LIFT_POINT.            *)
(*   BEAL_PAIR_TWO_SEVEN  (3,j,k), 7 <= j <= k: BEAL_PAIR_BOUND375 gives     *)
(*     y^j, z^k < 2^102; j, k capped at 103; BEAL_PAIR_SEARCH_SEVEN.         *)
(*                                                                           *)
(* Encoding: BEAL_PAIR_LIFT_POINT and BEAL_PAIR_LIFT_FOUR take               *)
(* beal_pair_rect, which has natural y and one equation for each sign (see   *)
(* Beal/beal_pair_rectangles.ml), so no signed integer appears;              *)
(* BEAL_PAIR_CAP is stated with MIN i m. Helpers: BEAL_PAIR_SUM_POS,         *)
(* BEAL_PAIR_MAX3_LT, BEAL_PAIR_RED5, BEAL_PAIR_RED73.                       *)
(*                                                                           *)
(* Used in Beal/beal_main.ml (the final assembly).                           *)
(* Priority: num (integer quantities are annotated).                         *)
(* ========================================================================= *)
(* Pruned for this repository: 18 of the 19 theorems of this file are kept.  *)

needs "Beal/pbeal_prelude.ml";;
needs "Beal/beal_primitive_sum.ml";;
needs "Beal/beal_cyclic_bounds.ml";;
needs "Beal/beal_pair_height.ml";;
needs "Beal/beal_pair_rectangles.ml";;
needs "Beal/beal_pair_search_five_large.ml";;
needs "Beal/beal_pair_search_five_small.ml";;
needs "Beal/beal_pair_search_four.ml";;
needs "Beal/beal_pair_search_seven.ml";;
needs "Beal/beal_cyclic_rational.ml";;
needs "Beal/beal_pair_fifth.ml";;

prioritize_real();;
prioritize_num();;

(* ------------------------------------------------------------------------- *)
(* Positivity of bases and arithmetic of capped exponents.                   *)
(* ------------------------------------------------------------------------- *)

let BEAL_PAIR_POS = prove
 (`!x i. 0 < x EXP i /\ 0 < i ==> 0 < x`,
  REWRITE_TAC[EXP_LT_0] THEN ARITH_TAC);;

let BEAL_PAIR_SUM_POS = prove
 (`!i j k x y z.
        beal_primitive_sum (x EXP i) (y EXP j) (z EXP k) /\
        0 < i /\ 0 < j /\ 0 < k
        ==> 0 < x /\ 0 < y /\ 0 < z`,
  SMT_TAC[beal_primitive_sum; BEAL_PAIR_POS]);;

let BEAL_PAIR_MAX3_LT = prove
 (`!a b c n. MAX a (MAX b c) < n <=> a < n /\ b < n /\ c < n`,
  REWRITE_TAC[MAX] THEN ARITH_TAC);;

let BEAL_PAIR_CAP = prove
 (`!x i m. 0 < x /\ x EXP i < 2 EXP (m + 1) ==> x EXP i = x EXP (MIN i m)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[MIN] THEN
  COND_CASES_TAC THEN REWRITE_TAC[] THEN
  SUBGOAL_THEN `x = 1` (fun th -> REWRITE_TAC[th; EXP_ONE]) THEN
  MATCH_MP_TAC(ARITH_RULE `0 < x /\ ~(2 <= x) ==> x = 1`) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN `2 EXP (m + 1) <= x EXP i` MP_TAC THENL
   [TRANS_TAC LE_TRANS `2 EXP i` THEN
    ASM_SMT_TAC[EXP_MONO_LE_IMP; LE_EXP];
    ASM_ARITH_TAC]);;

let BEAL_PAIR_CAP_REDUCED = prove
 (`!i m. beal_reduced_exponent i /\ beal_reduced_exponent m
         ==> beal_reduced_exponent (MIN i m)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[MIN] THEN COND_CASES_TAC THEN SIMP_TAC[]);;

let BEAL_PAIR_RED5 = prove
 (`beal_reduced_exponent 5`,
  REWRITE_TAC[beal_reduced_exponent] THEN
  CONV_TAC(ONCE_DEPTH_CONV PRIME_CONV) THEN CONV_TAC NUM_REDUCE_CONV);;

let BEAL_PAIR_RED73 = prove
 (`beal_reduced_exponent 73`,
  REWRITE_TAC[beal_reduced_exponent] THEN
  CONV_TAC(ONCE_DEPTH_CONV PRIME_CONV) THEN CONV_TAC NUM_REDUCE_CONV);;

let BEAL_PAIR_RED103 = prove
 (`beal_reduced_exponent 103`,
  REWRITE_TAC[beal_reduced_exponent] THEN
  CONV_TAC(ONCE_DEPTH_CONV PRIME_CONV) THEN CONV_TAC NUM_REDUCE_CONV);;

let BEAL_PAIR_FIVE_OR_MORE = prove
 (`!j. beal_reduced_exponent j /\ 5 <= j ==> j = 5 \/ 7 <= j`,
  GEN_TAC THEN ASM_CASES_TAC `j = 6` THENL
   [ASM_REWRITE_TAC[beal_reduced_exponent] THEN
    CONV_TAC(ONCE_DEPTH_CONV PRIME_CONV) THEN CONV_TAC NUM_REDUCE_CONV;
    DISCH_THEN(MP_TAC o CONJUNCT2) THEN POP_ASSUM MP_TAC THEN ARITH_TAC]);;

(* ------------------------------------------------------------------------- *)
(* From a rectangle to all orders of a primitive sum.                        *)
(* ------------------------------------------------------------------------- *)

let BEAL_PAIR_LIFT_POINT = prove
 (`!i j k x y z Y Z.
        beal_pair_rect i j k Y Z /\
        0 < i /\ beal_reduced_exponent j /\ 0 < k /\
        beal_primitive_sum (x EXP i) (y EXP j) (z EXP k) /\
        (x EXP i = y EXP j + z EXP k ==> ~(j = 4)) /\
        y EXP j < Y /\ z EXP k < Z
        ==> F`,
  ASM_SMT_TAC[BEAL_PAIR_RECT_ALT; beal_primitive_sum; beal_reduced_exponent;
    BEAL_PAIR_POS; PRIME_ODD; COPRIME_LEXP]);;

let BEAL_PAIR_LIFT_FOUR = prove
 (`!i j k x y z B.
        beal_pair_rect i j k B B /\
        4 <= i /\ i <= j /\ beal_reduced_exponent j /\ 0 < k /\
        beal_primitive_sum (x EXP i) (y EXP j) (z EXP k) /\
        x EXP i < B /\ y EXP j < B /\ z EXP k < B
        ==> F`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ASM_CASES_TAC `x EXP i = y EXP j + z EXP k /\ j = 4` THENL
   [FIRST_X_ASSUM(CONJUNCTS_THEN2 ASSUME_TAC SUBST_ALL_TAC) THEN
    SUBGOAL_THEN `i = 4` SUBST_ALL_TAC THENL
     [MAP_EVERY UNDISCH_TAC [`4 <= i`; `i <= 4`] THEN ARITH_TAC; ALL_TAC] THEN
    ASM_SMT_TAC[BEAL_PAIR_LIFT_POINT; BEAL_PRIMITIVE_SUM_BAC;
      beal_primitive_sum];
    ASM_SMT_TAC[BEAL_PAIR_LIFT_POINT]]);;

(* ------------------------------------------------------------------------- *)
(* Four or higher.                                                           *)
(* ------------------------------------------------------------------------- *)

let BEAL_PAIR_FOUR = prove
 (`beal_exclude 4 4 4`,
  ASM_SMT_TAC[beal_exclude; beal_primitive_sum; EXP_LT_0; FLT4]);;

let BEAL_PAIR_ALL_FOUR = prove
 (`!i j k. beal_reduced_exponent i /\ beal_reduced_exponent j /\
               beal_reduced_exponent k /\ 4 <= i /\ i <= j /\ j <= k
               ==> beal_exclude i j k`,
  MP_TAC BEAL_CYCLIC_RATIONAL_BOUNDS THEN
  DISCH_THEN(MP_TAC o C CONJ BEAL_PAIR_SEARCH_FOUR) THEN
  DISCH_THEN(CONJUNCTS_THEN2 (ASSUME_TAC o CONJUNCT1) ASSUME_TAC) THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ASM_CASES_TAC `k = 4` THENL
   [ASM_SMT_TAC[BEAL_PAIR_FOUR];
    ALL_TAC] THEN
  REWRITE_TAC[beal_exclude] THEN
  MAP_EVERY X_GEN_TAC [`x:num`; `y:num`; `z:num`] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `4 <= j /\ 4 <= k /\ 0 < i /\ 0 < j /\ 0 < k /\
    4 <= MIN i 73 /\ MIN i 73 <= MIN j 73 /\ MIN j 73 <= MIN k 73 /\
    5 <= MIN k 73 /\ MIN k 73 <= 73 /\ 0 < MIN k 73`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[];
    ALL_TAC] THEN
  MP_TAC(SPEC_ALL BEAL_PAIR_SUM_POS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`x EXP i`; `y EXP j`; `z EXP k`] o
    check (fun th -> is_forall(concl th) &&
                     not(free_in `beal_pair_rect` (concl th)))) THEN
  ASM_SIMP_TAC[BEAL_FULL_POW_LE; BEAL_PAIR_MAX3_LT] THEN STRIP_TAC THEN
  MP_TAC(SPECL [`x:num`; `i:num`; `73`] BEAL_PAIR_CAP) THEN
  MP_TAC(SPECL [`y:num`; `j:num`; `73`] BEAL_PAIR_CAP) THEN
  MP_TAC(SPECL [`z:num`; `k:num`; `73`] BEAL_PAIR_CAP) THEN
  ASM_REWRITE_TAC[ARITH_RULE `73 + 1 = 74`] THEN
  REPEAT(DISCH_THEN SUBST_ALL_TAC) THEN
  MATCH_MP_TAC BEAL_PAIR_LIFT_FOUR THEN MAP_EVERY EXISTS_TAC [`MIN i 73`;
    `MIN j 73`; `MIN k 73`; `x:num`; `y:num`; `z:num`; `2 EXP 74`] THEN
  ASM_SIMP_TAC[BEAL_PAIR_CAP_REDUCED; BEAL_PAIR_RED73]);;

(* ------------------------------------------------------------------------- *)
(* Two fifth powers.                                                         *)
(* ------------------------------------------------------------------------- *)

let BEAL_PAIR_TWO_FIFTH_SORTED = prove
 (`!x y z. beal_primitive_sum (x EXP 3) (y EXP 5) (z EXP 5) /\
               z EXP 5 <= y EXP 5
               ==> F`,
  ASSUME_TAC BEAL_PAIR_FIFTH_LOWER THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`3`; `5`; `5`; `x:num`; `y:num`; `z:num`]
    BEAL_PAIR_SUM_POS) THEN
  ASM_REWRITE_TAC[ARITH_RULE `0 < 3 /\ 0 < 5`] THEN STRIP_TAC THEN
  MP_TAC BEAL_PAIR_BOUND355 THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SPECL [`x EXP 3`; `y EXP 5`; `z EXP 5`]) THEN
  ASM_SIMP_TAC[BEAL_FULL_POW] THEN STRIP_TAC THEN
  SUBGOAL_THEN `y < 316000000000 /\ z < 2 EXP 33` STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN REWRITE_TAC[GSYM NOT_LE] THEN DISCH_TAC THENL
     [MP_TAC(SPECL [`316000000000`; `y:num`; `5`] EXP_MONO_LE_IMP) THEN
      ASM_SMT_TAC[];
      MP_TAC(SPECL [`2 EXP 33`; `z:num`; `5`] EXP_MONO_LE_IMP) THEN
      ASM_SMT_TAC[]];
    ALL_TAC] THEN
  FIRST_X_ASSUM(STRIP_ASSUME_TAC o
    GEN_REWRITE_RULE I [beal_primitive_sum]) THEN
  (SUBGOAL_THEN `coprime(y:num,z) /\ coprime(z:num,y)` STRIP_ASSUME_TAC THENL
    [ASM_SMT_TAC[COPRIME_REXP; COPRIME_SYM];
     ALL_TAC])
  THENL
   [FIRST_X_ASSUM(MP_TAC o SPECL [`&y:int`; `&z:int`; `&x:int`]);
    FIRST_X_ASSUM(MP_TAC o SPECL [`&y:int`; `--(&z):int`; `&x:int`]);
    FIRST_X_ASSUM(MP_TAC o SPECL [`&z:int`; `--(&y):int`; `&x:int`])] THEN
  REWRITE_TAC[INT_POW_NEG; INT_NEG_EQ_0; INT_ABS_NEG; INT_ABS_NUM;
              INTEGER_RULE `!x y:int. coprime(x,--y) <=> coprime(x,y)`] THEN
  ASM_SMT_TAC[INT_OF_NUM_POW; num_coprime]);;

let BEAL_PAIR_TWO_FIFTH = prove
 (`beal_exclude 3 5 5`,
  ASM_SMT_TAC[BEAL_PAIR_TWO_FIFTH_SORTED; beal_exclude;
    BEAL_PRIMITIVE_SUM_ACB]);;

(* ------------------------------------------------------------------------- *)
(* Cube, fifth or higher, seventh or higher.                                 *)
(* ------------------------------------------------------------------------- *)

let BEAL_PAIR_ONE_FIFTH = prove
 (`!k. beal_reduced_exponent k /\ 7 <= k ==> beal_exclude 3 5 k`,
  X_GEN_TAC `k:num` THEN STRIP_TAC THEN
  REWRITE_TAC[beal_exclude] THEN
  MAP_EVERY X_GEN_TAC [`x:num`; `y:num`; `z:num`] THEN DISCH_TAC THEN
  MP_TAC(SPECL [`z:num`; `k:num`; `103`] BEAL_PAIR_CAP) THEN
  ASM_SMT_TAC[BEAL_PAIR_LIFT_POINT; BEAL_PAIR_RED5;
    BEAL_PAIR_SEARCH_FIVE_LARGE; BEAL_PAIR_SEARCH_FIVE_SMALL;
    BEAL_PAIR_RED103; BEAL_PAIR_BOUND357; BEAL_FULL_POW_LE; BEAL_PAIR_BOUND375;
      BEAL_PRIMITIVE_SUM_ACB;
        BEAL_PAIR_SUM_POS]);;

let BEAL_PAIR_TWO_SEVEN = prove
 (`!j k. beal_reduced_exponent j /\ beal_reduced_exponent k /\
             7 <= j /\ j <= k
             ==> beal_exclude 3 j k`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[beal_exclude] THEN
  MAP_EVERY X_GEN_TAC [`x:num`; `y:num`; `z:num`] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `7 <= k /\ 5 <= j /\ 5 <= k /\ 0 < j /\ 0 < k /\
    7 <= MIN j 103 /\ MIN j 103 <= MIN k 103 /\ MIN k 103 <= 103 /\
    0 < MIN k 103 /\ ~(MIN j 103 = 4)`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[];
    ALL_TAC] THEN
  MP_TAC(SPECL [`3`; `j:num`; `k:num`; `x:num`; `y:num`; `z:num`]
    BEAL_PAIR_SUM_POS) THEN
  ASM_REWRITE_TAC[ARITH_RULE `0 < 3`] THEN STRIP_TAC THEN
  SUBGOAL_THEN `y EXP j < 2 EXP 102 /\ z EXP k < 2 EXP 102`
  STRIP_ASSUME_TAC THENL
   [DISJ_CASES_TAC(SPECL [`z EXP k`; `y EXP j`] LE_CASES) THENL
     [MP_TAC BEAL_PAIR_BOUND375 THEN
      DISCH_THEN(MP_TAC o SPECL [`x EXP 3`; `y EXP j`; `z EXP k`]) THEN
      ASM_SIMP_TAC[BEAL_FULL_POW; BEAL_FULL_POW_LE] THEN
      UNDISCH_TAC `z EXP k <= y EXP j`;
      MP_TAC BEAL_PAIR_BOUND375 THEN
      DISCH_THEN(MP_TAC o SPECL [`x EXP 3`; `z EXP k`; `y EXP j`]) THEN
      ASM_SIMP_TAC[BEAL_FULL_POW; BEAL_FULL_POW_LE;
                   BEAL_PRIMITIVE_SUM_ACB] THEN
      UNDISCH_TAC `y EXP j <= z EXP k`] THEN
    ASM_SMT_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `y EXP j < 2 EXP (103 + 1) /\ z EXP k < 2 EXP (103 + 1)`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[];
    ALL_TAC] THEN
  MP_TAC(SPECL [`y:num`; `j:num`; `103`] BEAL_PAIR_CAP) THEN
  MP_TAC(SPECL [`z:num`; `k:num`; `103`] BEAL_PAIR_CAP) THEN
  ASM_REWRITE_TAC[] THEN REPEAT(DISCH_THEN SUBST_ALL_TAC) THEN
  MATCH_MP_TAC(SPECL
   [`3`; `MIN j 103`; `MIN k 103`; `x:num`; `y:num`; `z:num`;
    `2 EXP 102`; `2 EXP 102`] BEAL_PAIR_LIFT_POINT) THEN
  ASM_SMT_TAC[BEAL_PAIR_CAP_REDUCED; BEAL_PAIR_RED103;
    BEAL_PAIR_SEARCH_SEVEN]);;

(* ------------------------------------------------------------------------- *)
(* All reduced signatures with smallest exponent at least four or middle     *)
(* exponent at least five.                                                   *)
(* ------------------------------------------------------------------------- *)

let BEAL_PAIR_EXCLUDE = prove
 (`!i j k. beal_reduced_exponent i /\ beal_reduced_exponent j /\
               beal_reduced_exponent k /\ i <= j /\ j <= k /\
               (4 <= i \/ 5 <= j)
               ==> beal_exclude i j k`,
  ASM_SMT_TAC[BEAL_PAIR_ALL_FOUR; beal_reduced_exponent;
    BEAL_PAIR_FIVE_OR_MORE; BEAL_PAIR_TWO_FIFTH; BEAL_PAIR_ONE_FIFTH;
    BEAL_PAIR_TWO_SEVEN]);;
