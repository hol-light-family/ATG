(* ========================================================================= *)
(* Library for the applications of the abc conjecture.                       *)
(*                                                                           *)
(* Radical lemmas and the abc conjecture in the forms used by the classical  *)
(* applications (with a strict inequality, for signed integers).             *)
(* Literature: J. H. Silverman, J. Number Theory 30 (1988); A. Dabrowski,  *)
(* Nieuw Arch. Wisk. 14 (1996); M. Langevin, C. R. Acad. Sci. Paris 317    *)
(* (1993); A. Granville and T. J. Tucker, Notices AMS 49 (2002).           *)
(*                                                                           *)
(* Conventions.                                                              *)
(* - The radical is abc_radical of ABC/abc_basic.ml (abc_radical 0 = 1).    *)
(* - The abc conjecture is a theorem: this file loads its proof and cites    *)
(*   ABC_RATIONAL_REDUCTION of ABC/abc_rational_deduction.ml (it does not    *)
(*   need ABC/abc_conjecture.ml). ABC_APP_COPRIME and ABC_APP_INT are        *)
(*   stated without the antecedent abc_conjecture.                           *)
(* - ABC_APP_COPRIME is abc_conjecture with a strict inequality and a      *)
(*   positive constant (coprime positive a, b and c = a + b).              *)
(* - ABC_APP_INT is the form for nonzero coprime integers a + b = c.         *)
(* - Helpers: ABC_APP_PRIMES_NPRODUCT_DIVIDES (a prime divides a product  *)
(*   of distinct primes iff it is one of them),                            *)
(*   ABC_APP_NPRODUCT_PRIMES_EXP_DIVIDES (the k-th power of a product of   *)
(*   distinct primes divides x when each p EXP k does),                     *)
(*   ABC_APP_INT_COPRIME_ABS (coprimality of integers ignores signs).      *)
(* Priority: real (the statements compare real numbers).                     *)
(* ========================================================================= *)
(* Pruned for this repository: 9 of the 25 theorems of this file are kept.   *)

type_invention_error := false;;
needs "Tensor/lib_prelude.ml";;
needs "ABC/abc_basic.ml";;
needs "ABC/abc_rational_deduction.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* Radical lemmas.                                                           *)
(* ------------------------------------------------------------------------- *)

let ABC_APP_PRIMES_NPRODUCT_DIVIDES = prove
 (`!s p:num. FINITE s /\ (!q. q IN s ==> prime q) /\ prime p
             ==> (p divides nproduct s (\q. q) <=> p IN s)`,
  ASM_SMT_TAC[FINITE_INDUCT_STRONG; NPRODUCT_CLAUSES; DIVIDES_ONE;
    PRIME_1; PRIME_DIVPROD_EQ; DIVIDES_PRIME_PRIME]);;

let ABC_APP_NPRODUCT_PRIMES_EXP_DIVIDES = prove
 (`!s k x:num. FINITE s /\ (!p. p IN s ==> prime p /\ p EXP k divides x)
               ==> nproduct s (\p. p) EXP k divides x`,
  GEN_TAC THEN GEN_TAC THEN GEN_TAC THEN REWRITE_TAC[IMP_CONJ] THEN
  SPEC_TAC(`s:num->bool`,`s:num->bool`) THEN
  MATCH_MP_TAC FINITE_INDUCT_STRONG THEN
  REWRITE_TAC[NPRODUCT_CLAUSES; EXP_ONE; DIVIDES_1] THEN
  MAP_EVERY X_GEN_TAC [`q:num`; `s:num->bool`] THEN
  REWRITE_TAC[FORALL_IN_INSERT] THEN ASM_SMT_TAC[NPRODUCT_CLAUSES; MULT_EXP;
    DIVIDES_MUL; COPRIME_EXP2; COPRIME_NPRODUCT;
    DISTINCT_PRIME_COPRIME]);;

let ABC_APP_PRIME_DIVIDES_RADICAL = prove
 (`!n p:num. prime p ==> (p divides abc_radical n <=> ~(n = 0) /\ p divides n)`,
  ASM_SMT_TAC[abc_radical;
    ABC_APP_PRIMES_NPRODUCT_DIVIDES; FINITE_ABC_PRIME_FACTORS;
    IN_ABC_PRIME_FACTORS]);;

let ABC_APP_RADICAL_DIVIDES_DIVISOR = prove
 (`!m d:num. (!p. prime p /\ p divides m ==> p divides d)
             ==> abc_radical m divides d`,
  ASM_SMT_TAC[abc_radical; NPRODUCT_PRIMES_DIVIDES;
    FINITE_ABC_PRIME_FACTORS; IN_ABC_PRIME_FACTORS]);;

let ABC_APP_RADICAL_LE_DIVISOR = prove
 (`!m d:num. ~(d = 0) /\ (!p. prime p /\ p divides m ==> p divides d)
             ==> abc_radical m <= d`,
  MESON_TAC[ABC_APP_RADICAL_DIVIDES_DIVISOR; DIVIDES_LE]);;

let ABC_APP_RADICAL_MONO = prove
 (`!m n:num. m divides n /\ ~(n = 0)
             ==> abc_radical m divides abc_radical n`,
  ASM_SMT_TAC[ABC_APP_RADICAL_DIVIDES_DIVISOR; ABC_APP_PRIME_DIVIDES_RADICAL;
    DIVIDES_TRANS]);;

(* ------------------------------------------------------------------------- *)
(* Forms of the abc conjecture.                                              *)
(* ------------------------------------------------------------------------- *)

let ABC_APP_COPRIME = prove
 (`!e. &0 < e
       ==> ?C. &0 < C /\
               !a b c:num. 0 < a /\ 0 < b /\ a + b = c /\ coprime(a,b)
                           ==> &c < C * &(abc_radical(a * b * c)) rpow
                                        (&1 + e)`,
  MP_TAC ABC_RATIONAL_REDUCTION THEN
  REWRITE_TAC[abc_conjecture] THEN DISCH_TAC THEN
  X_GEN_TAC `e:real` THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `e:real`) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `K:real` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `K + &1` THEN ASM_SMT_TAC[RPOW_POS_LT; ABC_RADICAL_REAL_POS]);;

let ABC_APP_INT_COPRIME_ABS = prove
 (`!a b:int. coprime(abs a,abs b) <=> coprime(a,b)`,
  REPEAT GEN_TAC THEN
  DISJ_CASES_THEN SUBST1_TAC (INT_ARITH `abs(a:int) = a \/ abs a = --a`) THEN
  DISJ_CASES_THEN SUBST1_TAC (INT_ARITH `abs(b:int) = b \/ abs b = --b`) THEN
  CONV_TAC INTEGER_RULE);;

let ABC_APP_INT = prove
 (`!e. &0 < e
       ==> ?C. !a b c:int.
               ~(a = &0) /\ ~(b = &0) /\ ~(c = &0) /\ a + b = c /\
               coprime(a,b)
               ==> real_of_int(abs c) <
                   C * &(abc_radical(num_of_int(abs(a * b * c)))) rpow
                       (&1 + e)`,
  X_GEN_TAC `e:real` THEN DISCH_TAC THEN
  MP_TAC(SPEC `e:real` ABC_APP_COPRIME) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `C:real` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `C:real` THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `?x y z:num. abs(a:int) = &x /\ abs(b:int) = &y /\ abs(c:int) = &z`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[INT_OF_NUM_OF_INT];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(0 < x /\ 0 < y /\ 0 < z) /\ (x + y:num = z \/ y + z = x \/ x + z = y)`
  (CONJUNCTS_THEN2 STRIP_ASSUME_TAC MP_TAC) THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `coprime(x:num,y) /\ coprime(y:num,z) /\ coprime(x:num,z)`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[num_coprime; SYM(ASSUME `abs a:int = &x`);
      SYM(ASSUME `abs b:int = &y`); SYM(ASSUME `abs c:int = &z`);
      ABC_APP_INT_COPRIME_ABS] THEN
    UNDISCH_TAC `coprime(a:int,b)` THEN UNDISCH_TAC `a + b:int = c` THEN
    CONV_TAC INTEGER_RULE;
    ALL_TAC] THEN
  ASM_REWRITE_TAC[INT_ABS_MUL; INT_OF_NUM_MUL; NUM_OF_INT_OF_NUM;
                  int_of_num_th] THEN
  ASM_SMT_TAC[]);;
