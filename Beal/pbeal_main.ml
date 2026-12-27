(* ========================================================================= *)
(* Two steps of the reduction of Beal's conjecture to reduced exponents: a   *)
(* reduced divisor of every exponent and the pairwise coprimality of the     *)
(* bases.                                                                    *)
(*                                                                           *)
(* Source: "Beal's conjecture and primes of order three", Section 2.5        *)
(* (Conclusion).                                                             *)
(*                                                                           *)
(* - PBEAL_PAIRWISE_COPRIME: if a^x + b^y = c^z with nonzero exponents and   *)
(*   no prime divides all of a, b, c, then a, b, c are pairwise coprime.     *)
(* - PBEAL_REDEXP_DIVISOR: every n >= 3 has a divisor m with pbeal_redexp m  *)
(*   (an odd prime factor of n, or 4 when n is a power of 2).                *)
(*                                                                           *)
(* Used in Beal/beal_signatures.ml.                                          *)
(* Priority: num.                                                            *)
(* ========================================================================= *)
(* Pruned for this repository: 2 of the 10 theorems of this file are kept.   *)

needs "Beal/pbeal_prelude.ml";;
needs "Beal/pbeal_defs.ml";;
needs "Beal/pbeal_cubes_fourth.ml";;
needs "Beal/pbeal_eisenstein.ml";;
needs "Beal/pbeal_twocube.ml";;
needs "Beal/pbeal_trace_check.ml";;
needs "Beal/pbeal_fourth_plus_cube.ml";;
needs "Beal/pbeal_fourth_minus_cube.ml";;
needs "Beal/pbeal_gaussian.ml";;
needs "Beal/pbeal_search.ml";;

prioritize_real();;
prioritize_num();;

(* ------------------------------------------------------------------------- *)
(* Reduced exponents.                                                        *)
(* ------------------------------------------------------------------------- *)

let PBEAL_REDEXP_DIVISOR = prove
 (`!(n:num). 3 <= n ==> ?(m:num). pbeal_redexp m /\ m divides n`,
  GEN_TAC THEN DISCH_TAC THEN
  MP_TAC(SPEC `n:num` EVEN_ODD_DECOMPOSITION) THEN
  ASM_SIMP_TAC[ARITH_RULE `3 <= n ==> ~(n = 0)`; LEFT_IMP_EXISTS_THM] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ASM_CASES_TAC `m = 1` THENL
   [EXISTS_TAC `4` THEN REWRITE_TAC[pbeal_redexp] THEN
    UNDISCH_TAC `3 <= n` THEN ASM_REWRITE_TAC[MULT_CLAUSES] THEN
    DISCH_TAC THEN
    SUBGOAL_THEN `2 <= k` MP_TAC THENL
     [REWRITE_TAC[ARITH_RULE `2 <= k <=> ~(k = 0) /\ ~(k = 1)`] THEN
      CONJ_TAC THEN DISCH_THEN SUBST_ALL_TAC THEN
      FIRST_X_ASSUM(MP_TAC o check (is_binary "<=" o concl)) THEN
      CONV_TAC NUM_REDUCE_CONV;
      ALL_TAC] THEN
    REWRITE_TAC[LE_EXISTS; LEFT_IMP_EXISTS_THM] THEN
    X_GEN_TAC `e:num` THEN DISCH_THEN SUBST1_TAC THEN
    REWRITE_TAC[EXP_ADD] THEN CONV_TAC NUM_REDUCE_CONV THEN
    CONV_TAC NUMBER_RULE;
    ALL_TAC] THEN
  ASM_SMT_TAC[PRIME_FACTOR; DIVIDES_LMUL; pbeal_redexp; PRIME_0; PRIME_1;
    DIVIDES_2]);;

(* ------------------------------------------------------------------------- *)
(* Pairwise coprimality of the bases.                                        *)
(* ------------------------------------------------------------------------- *)

let PBEAL_PAIRWISE_COPRIME = prove
 (`!(a:num) (b:num) (c:num) (x:num) (y:num) (z:num).
        ~(x = 0) /\ ~(y = 0) /\ ~(z = 0) /\
        a EXP x + b EXP y = c EXP z /\
        ~(?(p:num). prime p /\ p divides a /\ p divides b /\ p divides c)
        ==> coprime(a,b) /\ coprime(b,c) /\ coprime(a,c)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[COPRIME_PRIME_EQ] THEN
  REPEAT CONJ_TAC THEN X_GEN_TAC `p:num` THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `p:num` o
    GEN_REWRITE_RULE I [NOT_EXISTS_THM]) THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC PRIME_DIVEXP THENL
   [EXISTS_TAC `z:num` THEN ASM_SMT_TAC[DIVIDES_ADD; DIVIDES_REXP];
    EXISTS_TAC `x:num` THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC DIVIDES_ADD_REVL THEN EXISTS_TAC `b EXP y` THEN
    ASM_SIMP_TAC[DIVIDES_REXP];
    EXISTS_TAC `y:num` THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC DIVIDES_ADD_REVR THEN EXISTS_TAC `a EXP x` THEN
    ASM_SIMP_TAC[DIVIDES_REXP]]);;
