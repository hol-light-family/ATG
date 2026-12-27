(* ========================================================================= *)
(* Beal's conjecture: the reduction of the conjecture to exclusions of       *)
(* signatures.                                                               *)
(*                                                                           *)
(* Needs: Beal/pbeal_defs.ml (pbeal_conjecture, pbeal_redexp),               *)
(* Beal/beal_primitive_sum.ml, Beal/beal_small_signatures.ml                 *)
(* (BEAL_EXCLUDE333, BEAL_EXCLUDE334, BEAL_EXCLUDE344), and from             *)
(* Beal/pbeal_main.ml: PBEAL_REDEXP_DIVISOR (every n >= 3 has a              *)
(* reduced divisor) and PBEAL_PAIRWISE_COPRIME (a solution without common    *)
(* prime has pairwise coprime bases). These two are used, not restated.      *)
(* (Beal/pbeal_main.ml loads the search of the files Beal/pbeal_*.ml; the    *)
(* two lemmas do not depend on it.)                                          *)
(*                                                                           *)
(* Theorems:                                                                 *)
(*   BEAL_REDUCED_EXPONENT_REDEXP : beal_reduced_exponent i <=> pbeal_redexp *)
(*     i (beal_reduced_exponent of Beal/beal_primitive_sum.ml and            *)
(*     pbeal_redexp of Beal/pbeal_defs.ml are the same set: 3, 4 and the     *)
(*     primes >= 5).                                                         *)
(*   BEAL_SHRINK: for x >= 3, a^x = b^i with i reduced.                      *)
(*   BEAL_EXCLUDE_PERM: beal_exclude i j k implies beal_exclude for the five *)
(*     other orders of i, j, k (by BEAL_PRIMITIVE_SUM_BAC, _ACB, _CAB, _BCA, *)
(*     _CBA).                                                                *)
(*   BEAL_EXCLUDE_OF_SORTED: exclusion for all sorted triples of reduced     *)
(*     exponents gives exclusion for all triples of reduced exponents.       *)
(*   BEAL_CONJECTURE_OF_SORTED_EXCLUSIONS: pbeal_conjecture from the         *)
(*     exclusion of the sorted triples of reduced exponents.                 *)
(*   BEAL_CONJECTURE_OF_SIGNATURE_FAMILIES: pbeal_conjecture from            *)
(*       the bulk: reduced i <= j <= k with 4 <= i or 5 <= j                 *)
(*                 (BEAL_PAIR_EXCLUDE of Beal/beal_pair.ml),                 *)
(*       (3,3,k) for primes k >= 5 (BEAL_TWOCUBES_EXCLUDE33K),               *)
(*       (3,4,5) (BEAL_EDWARDS_EXCLUDE345),                                  *)
(*       (3,4,k) for primes k >= 7 (BEAL_MORDELL_EXCLUDE34).                 *)
(*                                                                           *)
(* The conclusion is the constant pbeal_conjecture of Beal/pbeal_defs.ml     *)
(* (Beal's conjecture, with the hypotheses as one conjunction); i >= 4 is    *)
(* written 4 <= i.                                                           *)
(*                                                                           *)
(* Used in Beal/beal_main.ml (the final assembly).                           *)
(* Priority: num.                                                            *)
(* ========================================================================= *)

needs "Beal/pbeal_prelude.ml";;
needs "Beal/pbeal_defs.ml";;
needs "Beal/pbeal_main.ml";;
needs "Beal/beal_primitive_sum.ml";;
needs "Beal/beal_small_signatures.ml";;

prioritize_real();;
prioritize_num();;

(* ------------------------------------------------------------------------- *)
(* Reduced exponents.                                                        *)
(* ------------------------------------------------------------------------- *)

let BEAL_REDUCED_EXPONENT_REDEXP = prove
 (`!i. beal_reduced_exponent i <=> pbeal_redexp i`,
  GEN_TAC THEN REWRITE_TAC[beal_reduced_exponent; pbeal_redexp] THEN
  ASM_CASES_TAC `i = 3` THENL
   [ASM_REWRITE_TAC[] THEN CONV_TAC(ONCE_DEPTH_CONV PRIME_CONV) THEN
    CONV_TAC NUM_REDUCE_CONV;
    ALL_TAC] THEN
  ASM_SMT_TAC[]);;

let BEAL_SHRINK = prove
 (`!a x. 3 <= x ==> ?i b. beal_reduced_exponent i /\ a EXP x = b EXP i`,
  ASM_SMT_TAC[PBEAL_REDEXP_DIVISOR; divides; BEAL_REDUCED_EXPONENT_REDEXP;
    EXP_EXP]);;

(* ------------------------------------------------------------------------- *)
(* Exclusion does not depend on the order of the exponents.                  *)
(* ------------------------------------------------------------------------- *)

let BEAL_EXCLUDE_PERM = prove
 (`!i j k. beal_exclude i j k
           ==> beal_exclude j i k /\ beal_exclude i k j /\
               beal_exclude j k i /\ beal_exclude k i j /\
               beal_exclude k j i`,
  ASM_SMT_TAC[beal_exclude; BEAL_PRIMITIVE_SUM_BCA; BEAL_PRIMITIVE_SUM_CBA]);;

let BEAL_EXCLUDE_OF_SORTED = prove
 (`(!i j k. beal_reduced_exponent i /\ beal_reduced_exponent j /\
            beal_reduced_exponent k /\ i <= j /\ j <= k
            ==> beal_exclude i j k)
   ==> !i j k. beal_reduced_exponent i /\ beal_reduced_exponent j /\
               beal_reduced_exponent k
               ==> beal_exclude i j k`,
  ASM_SMT_TAC[BEAL_EXCLUDE_PERM]);;

(* ------------------------------------------------------------------------- *)
(* Beal's conjecture from the exclusion of the sorted triples of reduced     *)
(* exponents.                                                                *)
(* ------------------------------------------------------------------------- *)

let BEAL_CONJECTURE_OF_SORTED_EXCLUSIONS = prove
 (`(!i j k. beal_reduced_exponent i /\ beal_reduced_exponent j /\
            beal_reduced_exponent k /\ i <= j /\ j <= k
            ==> beal_exclude i j k)
   ==> pbeal_conjecture`,
  DISCH_THEN(ASSUME_TAC o MATCH_MP BEAL_EXCLUDE_OF_SORTED) THEN
  REWRITE_TAC[pbeal_conjecture] THEN
  REPEAT GEN_TAC THEN
  STRIP_TAC THEN
  MATCH_MP_TAC(TAUT `(~p ==> F) ==> p`) THEN DISCH_TAC THEN
  SUBGOAL_THEN `beal_primitive_sum (a EXP x) (b EXP y) (c EXP z)` MP_TAC THENL
   [ASM_SMT_TAC[beal_primitive_sum; EXP_LT_0; COPRIME_LEXP; COPRIME_REXP;
      PBEAL_PAIRWISE_COPRIME];
    ALL_TAC] THEN
  MP_TAC(SPECL [`c:num`; `z:num`] BEAL_SHRINK) THEN
  MP_TAC(SPECL [`b:num`; `y:num`] BEAL_SHRINK) THEN
  MP_TAC(SPEC_ALL BEAL_SHRINK) THEN
  ASM_SIMP_TAC[LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC [`i:num`; `a':num`] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC) THEN
  MAP_EVERY X_GEN_TAC [`j:num`; `b':num`] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC) THEN
  MAP_EVERY X_GEN_TAC [`k:num`; `c':num`] THEN
  ASM_SMT_TAC[beal_exclude]);;

(* ------------------------------------------------------------------------- *)
(* Beal's conjecture from four families of signatures.                       *)
(* ------------------------------------------------------------------------- *)

let BEAL_CONJECTURE_OF_SIGNATURE_FAMILIES = prove
 (`(!i j k. beal_reduced_exponent i /\ beal_reduced_exponent j /\
            beal_reduced_exponent k /\ i <= j /\ j <= k /\
            (4 <= i \/ 5 <= j)
            ==> beal_exclude i j k) /\
   (!k. prime k /\ 5 <= k ==> beal_exclude 3 3 k) /\
   beal_exclude 3 4 5 /\
   (!k. prime k /\ 7 <= k ==> beal_exclude 3 4 k)
   ==> pbeal_conjecture`,
  STRIP_TAC THEN MATCH_MP_TAC BEAL_CONJECTURE_OF_SORTED_EXCLUSIONS THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ASM_CASES_TAC `4 <= i \/ 5 <= j` THENL
   [FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `i = 3 /\ (j = 3 \/ j = 4)` MP_TAC THENL
   [ASM_SMT_TAC[beal_reduced_exponent];
    ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 SUBST_ALL_TAC
   (DISJ_CASES_THEN SUBST_ALL_TAC)) THEN
  UNDISCH_TAC `beal_reduced_exponent k` THEN
  REWRITE_TAC[beal_reduced_exponent] THEN STRIP_TAC THENL
   [ASM_CASES_TAC `k = 3` THENL
     [ASM_REWRITE_TAC[BEAL_EXCLUDE333]; ALL_TAC] THEN
    UNDISCH_TAC `!k. prime k /\ 5 <= k ==> beal_exclude 3 3 k` THEN
    DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `~(k = 4)` MP_TAC THENL
     [DISCH_THEN SUBST_ALL_TAC THEN UNDISCH_TAC `prime 4` THEN
      CONV_TAC(ONCE_DEPTH_CONV PRIME_CONV) THEN REWRITE_TAC[];
      MAP_EVERY UNDISCH_TAC [`~(k = 3)`; `3 <= k`] THEN ARITH_TAC];
    ASM_REWRITE_TAC[BEAL_EXCLUDE334];
    ASM_CASES_TAC `k = 5` THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    UNDISCH_TAC `!k. prime k /\ 7 <= k ==> beal_exclude 3 4 k` THEN
    DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `~(k = 4) /\ ~(k = 6)` MP_TAC THENL
     [CONJ_TAC THEN DISCH_THEN SUBST_ALL_TAC THENL
       [UNDISCH_TAC `prime 4`; UNDISCH_TAC `prime 6`] THEN
      CONV_TAC(ONCE_DEPTH_CONV PRIME_CONV) THEN REWRITE_TAC[];
      MAP_EVERY UNDISCH_TAC [`~(k = 5)`; `4 <= k`] THEN ARITH_TAC];
    ASM_REWRITE_TAC[BEAL_EXCLUDE344]]);;
