(* ========================================================================= *)
(* Fermat's Last Theorem from Beal's conjecture.                             *)
(*                                                                           *)
(*   BEAL_FERMAT                                                             *)
(*     |- !n x y z. 3 <= n /\ ~(x = 0) /\ ~(y = 0) /\ ~(z = 0)               *)
(*                  ==> ~(x EXP n + y EXP n = z EXP n)                       *)
(*                                                                           *)
(* Beal's conjecture is not a hypothesis: the proof cites the theorem        *)
(* BEAL_MAIN_OF_SPECTRAL of Beal/beal_main.ml, |- pbeal_conjecture (this     *)
(* file loads it through Beal/beal_main_spectral.ml).                        *)
(*                                                                           *)
(* A solution in positive integers has, by Beal's conjecture, a prime p      *)
(* dividing x, y and z; dividing all three by p gives a solution with a      *)
(* smaller z. The statement is Fermat's Last Theorem for natural numbers.    *)
(* ========================================================================= *)

needs "Beal/pbeal_prelude.ml";;
needs "Beal/pbeal_defs.ml";;
needs "Beal/beal_main_spectral.ml";;

prioritize_num();;

let BEAL_FERMAT = prove
 (`!n x y z. 3 <= n /\ ~(x = 0) /\ ~(y = 0) /\ ~(z = 0)
             ==> ~(x EXP n + y EXP n = z EXP n)`,
  MP_TAC BEAL_MAIN_OF_SPECTRAL THEN
  REWRITE_TAC[pbeal_conjecture] THEN DISCH_TAC THEN
  ONCE_REWRITE_TAC[MESON[]
   `(!(n:num) (x:num) (y:num) (z:num). P n x y z) <=>
    (!z n x y. P n x y z)`] THEN
  MATCH_MP_TAC num_WF THEN X_GEN_TAC `z:num` THEN DISCH_TAC THEN
  MAP_EVERY X_GEN_TAC [`n:num`; `x:num`; `y:num`] THEN STRIP_TAC THEN
  DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPECL
   [`x:num`; `y:num`; `z:num`; `n:num`; `n:num`; `n:num`]) THEN
  ASM_REWRITE_TAC[LT_NZ] THEN
  DISCH_THEN(X_CHOOSE_THEN `p:num` STRIP_ASSUME_TAC) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP PRIME_GE_2) THEN
  UNDISCH_TAC `p divides z` THEN UNDISCH_TAC `p divides y` THEN
  UNDISCH_TAC `p divides x` THEN REWRITE_TAC[divides] THEN
  DISCH_THEN(X_CHOOSE_THEN `x':num` SUBST_ALL_TAC) THEN
  DISCH_THEN(X_CHOOSE_THEN `y':num` SUBST_ALL_TAC) THEN
  DISCH_THEN(X_CHOOSE_THEN `z':num` SUBST_ALL_TAC) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[MULT_EQ_0; DE_MORGAN_THM]) THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `z':num`) THEN ANTS_TAC THENL
   [GEN_REWRITE_TAC LAND_CONV [ARITH_RULE `z' = 1 * z'`] THEN
    ASM_REWRITE_TAC[LT_MULT_RCANCEL] THEN ASM_ARITH_TAC;
    ALL_TAC] THEN
  DISCH_THEN(MP_TAC o SPECL [`n:num`; `x':num`; `y':num`]) THEN
  ASM_REWRITE_TAC[] THEN
  UNDISCH_TAC `(p * x') EXP n + (p * y') EXP n = (p * z') EXP n` THEN
  REWRITE_TAC[MULT_EXP; GSYM LEFT_ADD_DISTRIB; EQ_MULT_LCANCEL] THEN
  ASM_REWRITE_TAC[EXP_EQ_0] THEN ASM_ARITH_TAC);;
