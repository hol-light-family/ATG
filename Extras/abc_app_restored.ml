(* ========================================================================= *)
(* Lemmas of the proof of the abc conjecture and of its library for the      *)
(* applications, for the consequences of abc in this directory.              *)
(*                                                                           *)
(* They belong to two files of ABC/ that are cut down in this repository     *)
(* (the notice at their heads says so): the headline theorems of             *)
(* the repository do not need them. The consequences of the abc conjecture   *)
(* (Extras/abc_app_*.ml and Extras/abc_consequences.ml) do, so they stand    *)
(* here, with the statements and proofs that they have in the full files,    *)
(* in the order of those files.                                              *)
(*                                                                           *)
(* - Of ABC/abc_basic.ml (the radical): ABC_PRIME_FACTORS_0 and              *)
(*   ABC_RADICAL_0 (abc_radical 0 = 1).                                      *)
(* - Of ABC/abc_app_lib.ml (library for the applications of the abc          *)
(*   conjecture), all the others:                                            *)
(*   radical lemmas: ABC_APP_RADICAL_DIVIDES (the radical of n divides n),   *)
(*   ABC_APP_RADICAL_LE, ABC_APP_RADICAL_EQ (numbers with the same prime     *)
(*   divisors have the same radical), ABC_APP_RADICAL_MUL_LE (rad(m n) <=    *)
(*   rad m rad n), ABC_APP_RADICAL_POW, ABC_APP_RADICAL_FACT and             *)
(*   ABC_APP_RADICAL_FACT_LE (rad(n!) is the product of the primes up to n,  *)
(*   at most 4^n), ABC_APP_RADICAL_POWERFUL (rad(n)^2 <= n for a powerful    *)
(*   n);                                                                     *)
(*   ABC_APP_FINITE_BOX2, 4, 6: a set of tuples of natural numbers with all  *)
(*   coordinates bounded by N is finite;                                     *)
(*   ABC_APP_BOUND: the bound extraction X <= K X^t ==> X <= K^(1/(1-t)) for *)
(*   t < 1;                                                                  *)
(*   ABC_APP_GCD: the abc conjecture without coprimality, at the price of a  *)
(*   factor gcd(a,b). Like ABC_APP_COPRIME of ABC/abc_app_lib.ml, from which *)
(*   it follows, it is stated without the antecedent abc_conjecture.         *)
(* Literature: J. H. Silverman, J. Number Theory 30 (1988); A. Dabrowski,    *)
(* Nieuw Arch. Wisk. 14 (1996); M. Langevin, C. R. Acad. Sci. Paris 317      *)
(* (1993); A. Granville and T. J. Tucker, Notices AMS 49 (2002).             *)
(* Priority: real (the statements compare real numbers).                     *)
(* ========================================================================= *)

type_invention_error := false;;
needs "Tensor/lib_prelude.ml";;
needs "ABC/abc_basic.ml";;
needs "ABC/abc_app_lib.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* Of ABC/abc_basic.ml: the radical at 0.                                    *)
(* ------------------------------------------------------------------------- *)

let ABC_PRIME_FACTORS_0 = prove
 (`abc_prime_factors 0 = {}`,
  REWRITE_TAC[EXTENSION; IN_ABC_PRIME_FACTORS; NOT_IN_EMPTY]);;

let ABC_RADICAL_0 = prove
 (`abc_radical 0 = 1`,
  REWRITE_TAC[abc_radical; ABC_PRIME_FACTORS_0; NPRODUCT_CLAUSES]);;

(* ------------------------------------------------------------------------- *)
(* Of ABC/abc_app_lib.ml: radical lemmas.                                    *)
(* ------------------------------------------------------------------------- *)

let ABC_APP_RADICAL_DIVIDES = prove
 (`!n:num. abc_radical n divides n`,
  GEN_TAC THEN ASM_CASES_TAC `n = 0` THEN ASM_REWRITE_TAC[DIVIDES_0] THEN
  REWRITE_TAC[abc_radical] THEN MATCH_MP_TAC NPRODUCT_PRIMES_DIVIDES THEN
  SIMP_TAC[FINITE_ABC_PRIME_FACTORS; IN_ABC_PRIME_FACTORS]);;

let ABC_APP_RADICAL_LE = prove
 (`!n:num. ~(n = 0) ==> abc_radical n <= n`,
  MESON_TAC[ABC_APP_RADICAL_DIVIDES; DIVIDES_LE]);;

let ABC_APP_RADICAL_EQ = prove
 (`!m n:num. (!p. prime p ==> (p divides m <=> p divides n))
             ==> abc_radical m = abc_radical n`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `!k:num. (!p. prime p ==> p divides k) ==> k = 0`
  ASSUME_TAC THENL
   [GEN_TAC THEN DISCH_TAC THEN ASM_CASES_TAC `k = 0` THEN
    ASM_REWRITE_TAC[] THEN MP_TAC(SPEC `k + 1` PRIME_FACTOR) THEN
    ASM_REWRITE_TAC[ARITH_RULE `k + 1 = 1 <=> k = 0`] THEN
    ASM_MESON_TAC[DIVIDES_ADD_REVR; DIVIDES_ONE; PRIME_1];
    ALL_TAC] THEN
  SUBGOAL_THEN `(m:num = 0) <=> (n = 0)` ASSUME_TAC THENL
   [ASM_MESON_TAC[DIVIDES_0]; ALL_TAC] THEN
  REWRITE_TAC[abc_radical] THEN AP_THM_TAC THEN AP_TERM_TAC THEN
  REWRITE_TAC[EXTENSION; IN_ABC_PRIME_FACTORS] THEN ASM_MESON_TAC[]);;

let ABC_APP_RADICAL_MUL_LE = prove
 (`!m n:num. abc_radical(m * n) <= abc_radical m * abc_radical n`,
  REPEAT GEN_TAC THEN ASM_CASES_TAC `m * n = 0` THENL
   [ASM_REWRITE_TAC[ABC_RADICAL_0] THEN
    MATCH_MP_TAC(ARITH_RULE `0 < x ==> 1 <= x`) THEN
    REWRITE_TAC[LT_MULT; ABC_RADICAL_POS];
    ALL_TAC] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[MULT_EQ_0; DE_MORGAN_THM]) THEN
  FIRST_X_ASSUM(CONJUNCTS_THEN ASSUME_TAC) THEN
  MP_TAC(SPECL [`m * n:num`; `abc_radical m * abc_radical n`]
    ABC_APP_RADICAL_DIVIDES_DIVISOR) THEN
  ANTS_TAC THENL
   [X_GEN_TAC `p:num` THEN STRIP_TAC THEN
    ASM_SIMP_TAC[PRIME_DIVPROD_EQ; ABC_APP_PRIME_DIVIDES_RADICAL] THEN
    ASM_MESON_TAC[PRIME_DIVPROD_EQ];
    ALL_TAC] THEN
  DISCH_THEN(MP_TAC o MATCH_MP DIVIDES_LE) THEN
  MP_TAC(SPEC `m:num` ABC_RADICAL_POS) THEN
  MP_TAC(SPEC `n:num` ABC_RADICAL_POS) THEN
  REWRITE_TAC[MULT_EQ_0] THEN ARITH_TAC);;

let ABC_APP_RADICAL_POW = prove
 (`!n k:num. ~(k = 0) ==> abc_radical(n EXP k) = abc_radical n`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC ABC_APP_RADICAL_EQ THEN
  ASM_SIMP_TAC[PRIME_DIVEXP_EQ]);;

let ABC_APP_RADICAL_FACT = prove
 (`!n. abc_radical(FACT n) = nproduct {p | prime p /\ p <= n} (\p. p)`,
  GEN_TAC THEN SIMP_TAC[ABC_RADICAL_ALT; FACT_NZ] THEN
  AP_THM_TAC THEN AP_TERM_TAC THEN REWRITE_TAC[EXTENSION; IN_ELIM_THM] THEN
  MESON_TAC[DIVIDES_FACT_PRIME]);;

let ABC_APP_RADICAL_FACT_LE = prove
 (`!n:num. abc_radical(FACT n) <= 4 EXP n`,
  REWRITE_TAC[ABC_APP_RADICAL_FACT; PRIMORIAL_LE_4_EXP]);;

let ABC_APP_RADICAL_POWERFUL = prove
 (`!n. ~(n = 0) /\ (!p. prime p /\ p divides n ==> p EXP 2 divides n)
       ==> abc_radical n EXP 2 <= n`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `abc_radical n EXP 2 divides n` MP_TAC THENL
   [REWRITE_TAC[abc_radical] THEN
    MATCH_MP_TAC ABC_APP_NPRODUCT_PRIMES_EXP_DIVIDES THEN
    REWRITE_TAC[FINITE_ABC_PRIME_FACTORS; IN_ABC_PRIME_FACTORS] THEN
    ASM_MESON_TAC[];
    ASM_MESON_TAC[DIVIDES_LE]]);;

(* ------------------------------------------------------------------------- *)
(* Of ABC/abc_app_lib.ml: finite boxes of tuples of natural numbers.         *)
(* ------------------------------------------------------------------------- *)

let ABC_APP_FINITE_BOX2 = prove
 (`!(s:num#num->bool) N.
        (!x y. (x,y) IN s ==> x <= N /\ y <= N) ==> FINITE s`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC FINITE_SUBSET THEN
  EXISTS_TAC `(0..N) CROSS (0..N)` THEN
  CONJ_TAC THENL
   [REPEAT(MATCH_MP_TAC FINITE_CROSS THEN REWRITE_TAC[FINITE_NUMSEG]);
    REWRITE_TAC[SUBSET; FORALL_PAIR_THM; IN_CROSS; IN_NUMSEG; LE_0] THEN
    ASM_MESON_TAC[]]);;

let ABC_APP_FINITE_BOX4 = prove
 (`!(s:num#num#num#num->bool) N.
        (!x y z w. (x,y,z,w) IN s ==> x <= N /\ y <= N /\ z <= N /\ w <= N)
        ==> FINITE s`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC FINITE_SUBSET THEN
  EXISTS_TAC `(0..N) CROSS (0..N) CROSS (0..N) CROSS (0..N)` THEN
  CONJ_TAC THENL
   [REPEAT(MATCH_MP_TAC FINITE_CROSS THEN REWRITE_TAC[FINITE_NUMSEG]);
    REWRITE_TAC[SUBSET; FORALL_PAIR_THM; IN_CROSS; IN_NUMSEG; LE_0] THEN
    ASM_MESON_TAC[]]);;

let ABC_APP_FINITE_BOX6 = prove
 (`!(s:num#num#num#num#num#num->bool) N.
        (!x y z u v w. (x,y,z,u,v,w) IN s
                       ==> x <= N /\ y <= N /\ z <= N /\
                           u <= N /\ v <= N /\ w <= N)
        ==> FINITE s`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC FINITE_SUBSET THEN
  EXISTS_TAC `(0..N) CROSS (0..N) CROSS (0..N) CROSS
              (0..N) CROSS (0..N) CROSS (0..N)` THEN
  CONJ_TAC THENL
   [REPEAT(MATCH_MP_TAC FINITE_CROSS THEN REWRITE_TAC[FINITE_NUMSEG]);
    REWRITE_TAC[SUBSET; FORALL_PAIR_THM; IN_CROSS; IN_NUMSEG; LE_0] THEN
    ASM_MESON_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* Of ABC/abc_app_lib.ml: bound extraction.                                  *)
(* ------------------------------------------------------------------------- *)

let ABC_APP_BOUND = prove
 (`!X K t. &0 < X /\ &0 < K /\ t < &1 /\ X <= K * X rpow t
           ==> X <= K rpow inv(&1 - t)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `X rpow (&1 - t) <= K` ASSUME_TAC THENL
   [SUBGOAL_THEN `&0 < X rpow t` ASSUME_TAC THENL
     [ASM_SIMP_TAC[RPOW_POS_LT]; ALL_TAC] THEN
    MATCH_MP_TAC REAL_LE_RCANCEL_IMP THEN EXISTS_TAC `X rpow t` THEN
    ASM_SIMP_TAC[GSYM RPOW_ADD; REAL_ARITH `(&1 - t) + t = &1`] THEN
    ASM_REWRITE_TAC[RPOW_POW; REAL_POW_1];
    ALL_TAC] THEN
  SUBGOAL_THEN `X = (X rpow (&1 - t)) rpow inv(&1 - t)` SUBST1_TAC THENL
   [ASM_SIMP_TAC[RPOW_RPOW; REAL_LT_IMP_LE] THEN
    SUBGOAL_THEN `(&1 - t) * inv(&1 - t) = &1` SUBST1_TAC THENL
     [MATCH_MP_TAC REAL_MUL_RINV THEN ASM_REAL_ARITH_TAC;
      REWRITE_TAC[RPOW_POW; REAL_POW_1]];
    MATCH_MP_TAC RPOW_LE2 THEN
    ASM_SIMP_TAC[RPOW_POS_LT; REAL_LT_IMP_LE; REAL_LE_INV_EQ] THEN
    ASM_REAL_ARITH_TAC]);;

(* ------------------------------------------------------------------------- *)
(* Of ABC/abc_app_lib.ml: the abc conjecture with a gcd factor.              *)
(* ------------------------------------------------------------------------- *)

let ABC_APP_GCD = prove
 (`!e. &0 < e
       ==> ?C. !a b c:num. 0 < a /\ 0 < b /\ a + b = c
               ==> &c < C * &(gcd(a,b)) * &(abc_radical(a * b * c)) rpow
                                          (&1 + e)`,
  X_GEN_TAC `e:real` THEN DISCH_TAC THEN
  MP_TAC(SPEC `e:real` ABC_APP_COPRIME) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `C:real` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `C:real` THEN
  MAP_EVERY X_GEN_TAC [`a:num`; `b:num`; `c:num`] THEN STRIP_TAC THEN
  MP_TAC(SPECL [`a:num`; `b:num`] GCD_COPRIME_EXISTS) THEN
  REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC [`u:num`; `v:num`] THEN
  SPEC_TAC(`gcd(a:num,b)`,`g:num`) THEN GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `0 < u /\ 0 < v /\ 0 < g` STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `0 < a` THEN UNDISCH_TAC `0 < b` THEN
    ASM_REWRITE_TAC[LT_MULT] THEN MESON_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `c:num = (u + v) * g` ASSUME_TAC THENL
   [UNDISCH_TAC `a + b:num = c` THEN ASM_REWRITE_TAC[RIGHT_ADD_DISTRIB] THEN
    ARITH_TAC;
    ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`u:num`; `v:num`; `u + v:num`]) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
  SUBGOAL_THEN `abc_radical(u * v * (u + v)) <= abc_radical(a * b * c)`
  ASSUME_TAC THENL
   [SUBGOAL_THEN `~(a * b * c = 0)` ASSUME_TAC THENL
     [REWRITE_TAC[MULT_EQ_0] THEN ASM_ARITH_TAC; ALL_TAC] THEN
    MP_TAC(SPECL [`u * v * (u + v):num`; `a * b * c:num`]
      ABC_APP_RADICAL_MONO) THEN
    ANTS_TAC THENL
     [CONJ_TAC THENL [ALL_TAC; FIRST_ASSUM ACCEPT_TAC] THEN
      ASM_REWRITE_TAC[] THEN CONV_TAC NUMBER_RULE;
      ALL_TAC] THEN
    DISCH_THEN(MP_TAC o MATCH_MP DIVIDES_LE) THEN
    MP_TAC(SPEC `a * b * c:num` ABC_RADICAL_POS) THEN ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `&(abc_radical(u * v * (u + v))) rpow (&1 + e) <=
    &(abc_radical(a * b * c)) rpow (&1 + e)` ASSUME_TAC THENL
   [MATCH_MP_TAC RPOW_LE2 THEN ASM_REWRITE_TAC[REAL_POS; REAL_OF_NUM_LE] THEN
    ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `&c:real = &(u + v) * &g` SUBST1_TAC THENL
   [ASM_REWRITE_TAC[REAL_OF_NUM_MUL]; ALL_TAC] THEN
  TRANS_TAC REAL_LTE_TRANS
   `(C * &(abc_radical(u * v * (u + v))) rpow (&1 + e)) * &g` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC REAL_LT_RMUL THEN ASM_REWRITE_TAC[REAL_OF_NUM_LT];
    ALL_TAC] THEN
  MATCH_MP_TAC(REAL_ARITH
   `&0 <= (C * g) * (r - r') ==> (C * r') * g <= C * g * r`) THEN
  MATCH_MP_TAC REAL_LE_MUL THEN
  ASM_SIMP_TAC[REAL_LE_MUL; REAL_POS; REAL_LT_IMP_LE; REAL_SUB_LE]);;

prioritize_real();;
prioritize_num();;
