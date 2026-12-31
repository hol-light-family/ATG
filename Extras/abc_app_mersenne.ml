(* ========================================================================= *)
(* The prime factors of 2^n - 1, from the abc conjecture.                    *)
(*                                                                           *)
(*   ABC_APP_MERSENNE_PRIME_FACTOR                                           *)
(*     |- !e. &0 < e                                                         *)
(*            ==> ?N. !n. N <= n                                             *)
(*                        ==> ?p. prime p /\ p divides (2 EXP n - 1) /\      *)
(*                                &n rpow (&2 - e) <= &p                     *)
(*                                                                           *)
(* In words: for every e > 0 and all large n, the number 2^n - 1 has a prime *)
(* factor p >= n^(2 - e). The statement has no hypothesis: the abc           *)
(* conjecture is a theorem of this repository (ABC_RATIONAL_REDUCTION of     *)
(* ABC/abc_rational_deduction.ml), cited here in the form ABC_APP_COPRIME of *)
(* ABC/abc_app_lib.ml. The number N of the statement is not explicit: it     *)
(* comes from the constant of the abc theorem. The theorem is about large n  *)
(* only: the largest prime factor of 2^12 - 1 = 3^2 5 7 13 is 13, far below  *)
(* 12^2.                                                                     *)
(*                                                                           *)
(* That the abc conjecture gives a prime factor above n^(2 - e) of a^n - b^n *)
(* for all large n is a theorem of M. Ram Murty and S. Wong ("The ABC        *)
(* conjecture and prime divisors of the Lucas and Lehmer sequences", 2002).  *)
(* In particular the largest prime factor of 2^n - 1, divided by n, tends to *)
(* infinity: a conjecture of P. Erdos (1965), which C. L. Stewart proved     *)
(* without any hypothesis (Acta Mathematica 211 (2013)), with a much smaller *)
(* bound than n^(2 - e). The proof in this file is for 2^n - 1; it rests on  *)
(* the abc conjecture, on the order of 2 modulo a prime, and on the bound    *)
(* tau(n) <= C n^e for the number tau(n) of the divisors of n. Two lemmas on *)
(* the way use neither abc nor any other hypothesis: they bound the sum of   *)
(* log p over the primes p <= y modulo which 2 has a given order d, and over *)
(* all the prime factors p <= y of 2^n - 1,                                  *)
(*                                                                           *)
(*   MERSENNE_ORDER_CLASS                                                    *)
(*     |- !d y. 1 <= d /\ &2 <= y                                            *)
(*              ==> sum {p | prime p /\ order p 2 = d /\ &p <= y}            *)
(*                      (\p. log(&p))                                        *)
(*                  <= min (&d * log(&2)) (y / &d * log y)                   *)
(*   MERSENNE_SMALL_PRIMES                                                   *)
(*     |- !n y. 1 <= n /\ &2 <= y                                            *)
(*              ==> sum {p | prime p /\ p divides (2 EXP n - 1) /\ &p <= y}  *)
(*                      (\p. log(&p))                                        *)
(*                  <= &(CARD {d | d divides n}) * sqrt y * log y            *)
(*                                                                           *)
(* In the statements:                                                        *)
(*                                                                           *)
(* - n, N, p and d are natural numbers, & embeds them in the real numbers,   *)
(*   e and y are real numbers, 2 EXP n is the power 2^n of natural numbers   *)
(*   and x rpow t the power of a real number x > 0 with a real exponent t.   *)
(*   The subtraction of natural numbers is cut off at 0; for n >= 1 the      *)
(*   term 2 EXP n - 1 is the number 2^n - 1 >= 1.                            *)
(* - order p 2 (Library/pocklington.ml of HOL Light) is the order of 2       *)
(*   modulo p: the number d with 2^k = 1 (mod p) exactly for the multiples k *)
(*   of d. For an odd prime p it is the least d >= 1 with p | 2^d - 1; and   *)
(*   order 2 2 = 0.                                                          *)
(* - abc_radical m (ABC/abc_basic.ml) is the radical of m, the product of    *)
(*   the primes that divide m, written rad(m) below.                         *)
(* - log is the natural logarithm, and CARD {d | d divides n} is tau(n).     *)
(*                                                                           *)
(* The route.                                                                *)
(* - The order (MERSENNE_DIVIDES_ORDER, MERSENNE_ORDER). A number p divides  *)
(*   2^n - 1 exactly if the order of 2 modulo p divides n. For a prime p and *)
(*   n >= 1 this order d also divides p - 1 (Fermat's little theorem) and is *)
(*   at least 2, as no prime divides 2^1 - 1.                                *)
(* - The primes of one order (MERSENNE_ORDER_CLASS). For d >= 1 and y >= 2   *)
(*   the primes p <= y with order d are distinct divisors of 2^d - 1, so the *)
(*   sum of their logarithms is at most log(2^d - 1) <= d log 2              *)
(*   (LOG_SUM_PRIME_DIVISORS of Sieve/sw_theta.ml of HOL Light); and they    *)
(*   are among the numbers 1 + j d <= y with j >= 1, at most y / d numbers,  *)
(*   each with log p <= log y. So                                            *)
(*     the sum of log p over these primes <= min(d log 2, (y / d) log y).    *)
(* - All the prime factors up to y (MERSENNE_SMALL_PRIMES). The minimum is   *)
(*   at most sqrt y log y: take d log 2 for d <= sqrt y and (y / d) log y    *)
(*   for d > sqrt y. The prime factors p <= y of 2^n - 1, n >= 1, are        *)
(*   sorted by the order of 2 modulo p, which is a divisor of n (SUM_GROUP): *)
(*     the sum of log p over them <= tau(n) sqrt y log y.                    *)
(* - The divisor bound (MERSENNE_DIVISORS_RPOW). tau(n) <= C n^(e/8)         *)
(*   (DIVISOR_BOUND of Sieve/waring_major.ml of HOL Light), and              *)
(*   log n <= C' n^(e/8) (LOG_POW_RPOW_BOUND of Sieve/dseries.ml). So at     *)
(*   y = n^(2 - e), where sqrt y = n^(1 - e/2) and log y <= 2 log n,         *)
(*     tau(n) sqrt y log y <= K n^(1 - e/4)    for all n >= 1.               *)
(* - The radical is large (ABC_APP_MERSENNE_RADICAL). The abc conjecture     *)
(*   with the exponent 3/2, for 1 + (2^n - 1) = 2^n, gives                   *)
(*   2^n < C (2 rad(2^n - 1))^(3/2), as rad(2^n) = rad(2) <= 2               *)
(*   (ABC_APP_RADICAL_MUL_LE, ABC_APP_RADICAL_POW, ABC_APP_RADICAL_LE of     *)
(*   Extras/abc_app_restored.ml). In logarithms:                             *)
(*     n log 2 <= C'' + (3/2) log rad(2^n - 1)    for all n >= 1.            *)
(* - The end (ABC_APP_MERSENNE_PRIME_FACTOR). Let e <= 1: a smaller e gives  *)
(*   a larger bound n^(2 - e). Let n >= 2, so that y = n^(2 - e) >= 2, and   *)
(*   suppose that every prime factor of 2^n - 1 is below y. The logarithm of *)
(*   rad(2^n - 1) is the sum of log p over the prime factors p of 2^n - 1    *)
(*   (ABC_APP_MERSENNE_LOG_RADICAL), which are all <= y. Hence               *)
(*     n log 2 <= C'' + (3/2) K n^(1 - e/4) <= B n^(1 - e/4) log 2,          *)
(*   and n <= B^(4/e) (ABC_APP_BOUND of Extras/abc_app_restored.ml). So      *)
(*   beyond B^(4/e) some prime factor of 2^n - 1 is at least n^(2 - e).      *)
(* The exponent 2 rests on the divisor bound: with tau(n) <= 2 sqrt n in its *)
(* place the same argument gives the exponent 1 - e only.                    *)
(*                                                                           *)
(* The lemmas MERSENNE_DIVIDES_ORDER, MERSENNE_ORDER, MERSENNE_ORDER_CLASS,  *)
(* MERSENNE_SMALL_PRIMES and MERSENNE_DIVISORS_RPOW use HOL Light's library  *)
(* alone; ABC_APP_MERSENNE_LOG_RADICAL uses the definition of the radical,   *)
(* and ABC_APP_MERSENNE_RADICAL and the theorem use the abc conjecture.      *)
(*                                                                           *)
(* The file needs the proof of the abc conjecture with the library for its   *)
(* applications (ABC/abc_basic.ml: ABC_RADICAL_ALT, ABC_RADICAL_POS;         *)
(* ABC/abc_app_lib.ml: ABC_APP_COPRIME; Extras/abc_app_restored.ml: the      *)
(* three radical lemmas above and ABC_APP_BOUND), and of HOL Light           *)
(* Library/prime.ml (DIVIDES_SUB_1, FINITE_PRIME_FACTORS),                   *)
(* Library/pocklington.ml (the order with ORDER_DIVIDES, ORDER_EQ_0 and      *)
(* ORDER_EQ_1; FERMAT_LITTLE_PRIME, CONG_TO_1), Library/floor.ml,            *)
(* Multivariate/transcendentals.ml (log and rpow), and Sieve/dseries.ml,     *)
(* Sieve/sw_theta.ml and Sieve/waring_major.ml for the three theorems named  *)
(* in the route. Priority: real (the statements compare real numbers).       *)
(* ========================================================================= *)

type_invention_error := false;;
needs "ABC/abc_basic.ml";;
type_invention_error := false;;
needs "ABC/abc_app_lib.ml";;
type_invention_error := false;;
needs "Extras/abc_app_restored.ml";;
type_invention_error := false;;
needs "Library/floor.ml";;
needs "Library/prime.ml";;
needs "Library/pocklington.ml";;
needs "Multivariate/transcendentals.ml";;
needs "Sieve/dseries.ml";;
needs "Sieve/sw_theta.ml";;
needs "Sieve/waring_major.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* The order of 2 modulo a divisor of 2^n - 1.                               *)
(* ------------------------------------------------------------------------- *)

(* p divides 2^n - 1 exactly if the order of 2 modulo p divides n.           *)

let MERSENNE_DIVIDES_ORDER = prove
 (`!p n. p divides (2 EXP n - 1) <=> order p 2 divides n`,
  REWRITE_TAC[DIVIDES_SUB_1; EXP_EQ_0; ARITH_EQ; ORDER_DIVIDES]);;

(* For a prime factor p of 2^n - 1, n >= 1, the order d of 2 modulo p        *)
(* divides n and p - 1, is at least 2, and p divides 2^d - 1.                *)

let MERSENNE_ORDER = prove
 (`!p n. prime p /\ p divides (2 EXP n - 1) /\ 1 <= n
         ==> order p 2 divides n /\ order p 2 divides (p - 1) /\
             2 <= order p 2 /\ p divides (2 EXP (order p 2) - 1)`,
  REWRITE_TAC[MERSENNE_DIVIDES_ORDER; DIVIDES_REFL] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `~(order p 2 = 0) /\ ~(order p 2 = 1)` STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [DISCH_THEN SUBST_ALL_TAC THEN
      RULE_ASSUM_TAC(REWRITE_RULE[DIVIDES_ZERO]) THEN ASM_ARITH_TAC;
      REWRITE_TAC[ORDER_EQ_1] THEN
      DISCH_THEN(MP_TAC o MATCH_MP (NUMBER_RULE
       `(2 == 1) (mod p) ==> p divides 1`)) THEN
      REWRITE_TAC[DIVIDES_ONE] THEN ASM_MESON_TAC[PRIME_1]];
    ALL_TAC] THEN
  CONJ_TAC THENL [ALL_TAC; ASM_ARITH_TAC] THEN
  REWRITE_TAC[GSYM ORDER_DIVIDES] THEN MATCH_MP_TAC FERMAT_LITTLE_PRIME THEN
  ASM_MESON_TAC[ORDER_EQ_0; COPRIME_SYM]);;

(* ------------------------------------------------------------------------- *)
(* The primes p <= y for which 2 has a given order d >= 1: the sum of their  *)
(* logarithms is at most d log 2, because they are distinct divisors of      *)
(* 2^d - 1, and at most (y / d) log y, because they are numbers 1 + j d <= y *)
(* with j >= 1.                                                              *)
(* ------------------------------------------------------------------------- *)

let MERSENNE_ORDER_CLASS = prove
 (`!d y. 1 <= d /\ &2 <= y
         ==> sum {p | prime p /\ order p 2 = d /\ &p <= y} (\p. log(&p))
             <= min (&d * log(&2)) (y / &d * log y)`,
  REPEAT STRIP_TAC THEN
  ABBREV_TAC `s = {p | prime p /\ order p 2 = d /\ &p <= y}` THEN
  SUBGOAL_THEN `~(2 EXP d - 1 = 0)` ASSUME_TAC THENL
   [MP_TAC(SPECL [`2`; `1`; `d:num`] LE_EXP) THEN ASM_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN
   `!p. p IN s
        ==> prime p /\ &p <= y /\ p divides (2 EXP d - 1) /\
            d divides (p - 1)`
  ASSUME_TAC THENL
   [EXPAND_TAC "s" THEN REWRITE_TAC[IN_ELIM_THM] THEN GEN_TAC THEN
    STRIP_TAC THEN MP_TAC(SPECL [`p:num`; `d:num`] MERSENNE_ORDER) THEN
    ASM_REWRITE_TAC[MERSENNE_DIVIDES_ORDER; DIVIDES_REFL] THEN SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `FINITE(s:num->bool)` ASSUME_TAC THENL
   [MATCH_MP_TAC FINITE_SUBSET THEN
    EXISTS_TAC `{p | p divides (2 EXP d - 1)}` THEN
    ASM_SIMP_TAC[FINITE_DIVISORS; SUBSET; IN_ELIM_THM];
    ALL_TAC] THEN
  REWRITE_TAC[REAL_LE_MIN] THEN CONJ_TAC THENL
   [TRANS_TAC REAL_LE_TRANS `log(&(2 EXP d - 1))` THEN CONJ_TAC THENL
     [TRANS_TAC REAL_LE_TRANS
       `sum {p | prime p /\ p divides (2 EXP d - 1)} (\p. log(&p))` THEN
      CONJ_TAC THENL
       [MATCH_MP_TAC SUM_SUBSET_SIMPLE THEN
        ASM_SIMP_TAC[FINITE_PRIME_FACTORS; SUBSET; IN_ELIM_THM; IN_DIFF] THEN
        REPEAT STRIP_TAC THEN MATCH_MP_TAC LOG_POS THEN
        REWRITE_TAC[REAL_OF_NUM_LE] THEN
        ASM_MESON_TAC[PRIME_GE_2; ARITH_RULE `2 <= p ==> 1 <= p`];
        MATCH_MP_TAC LOG_SUM_PRIME_DIVISORS THEN ASM_ARITH_TAC];
      SIMP_TAC[GSYM LOG_POW; REAL_ARITH `&0 < &2`] THEN
      MATCH_MP_TAC LOG_MONO_LE_IMP THEN
      REWRITE_TAC[REAL_OF_NUM_POW; REAL_OF_NUM_LE; REAL_OF_NUM_LT] THEN
      ASM_ARITH_TAC];
    ALL_TAC] THEN
  TRANS_TAC REAL_LE_TRANS `&(CARD(s:num->bool)) * log y` THEN CONJ_TAC THENL
   [MATCH_MP_TAC SUM_BOUND THEN ASM_REWRITE_TAC[] THEN
    X_GEN_TAC `p:num` THEN DISCH_TAC THEN MATCH_MP_TAC LOG_MONO_LE_IMP THEN
    ASM_SIMP_TAC[REAL_OF_NUM_LT; LT_NZ; PRIME_IMP_NZ];
    ALL_TAC] THEN
  MATCH_MP_TAC REAL_LE_RMUL THEN
  CONJ_TAC THENL [ALL_TAC; MATCH_MP_TAC LOG_POS THEN ASM_REAL_ARITH_TAC] THEN
  SUBGOAL_THEN `&0 < &d` ASSUME_TAC THENL
   [REWRITE_TAC[REAL_OF_NUM_LT] THEN ASM_ARITH_TAC; ALL_TAC] THEN
  MP_TAC(SPEC `y / &d` FLOOR_POS) THEN ANTS_TAC THENL
   [MATCH_MP_TAC REAL_LE_DIV THEN ASM_REAL_ARITH_TAC;
    DISCH_THEN(X_CHOOSE_TAC `k:num`)] THEN
  TRANS_TAC REAL_LE_TRANS `&k` THEN CONJ_TAC THENL
   [ALL_TAC; FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN REWRITE_TAC[FLOOR]] THEN
  REWRITE_TAC[REAL_OF_NUM_LE] THEN
  TRANS_TAC LE_TRANS `CARD(IMAGE (\j. 1 + j * d) (1..k))` THEN CONJ_TAC THENL
   [ALL_TAC;
    GEN_REWRITE_TAC RAND_CONV [GSYM CARD_NUMSEG_1] THEN
    MATCH_MP_TAC CARD_IMAGE_LE THEN REWRITE_TAC[FINITE_NUMSEG]] THEN
  MATCH_MP_TAC CARD_SUBSET THEN SIMP_TAC[FINITE_IMAGE; FINITE_NUMSEG] THEN
  REWRITE_TAC[SUBSET; IN_IMAGE; IN_NUMSEG] THEN X_GEN_TAC `p:num` THEN
  DISCH_THEN(ANTE_RES_THEN STRIP_ASSUME_TAC) THEN
  UNDISCH_TAC `d divides p - 1` THEN
  ASM_SIMP_TAC[DIVIDES_SUB_1; CONG_TO_1; PRIME_IMP_NZ] THEN
  DISCH_THEN(X_CHOOSE_THEN `j:num` SUBST_ALL_TAC) THEN
  EXISTS_TAC `j:num` THEN REWRITE_TAC[] THEN CONJ_TAC THENL
   [REWRITE_TAC[ARITH_RULE `1 <= j <=> ~(j = 0)`] THEN
    DISCH_THEN SUBST_ALL_TAC THEN UNDISCH_TAC `prime(1 + 0 * d)` THEN
    REWRITE_TAC[MULT_CLAUSES; ADD_CLAUSES; PRIME_1];
    ALL_TAC] THEN
  REWRITE_TAC[GSYM REAL_OF_NUM_LE] THEN
  UNDISCH_THEN `floor(y / &d) = &k` (SUBST1_TAC o SYM) THEN
  SIMP_TAC[REAL_LE_FLOOR; INTEGER_CLOSED] THEN
  ASM_SIMP_TAC[REAL_LE_RDIV_EQ] THEN
  TRANS_TAC REAL_LE_TRANS `&(1 + j * d)` THEN ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[REAL_OF_NUM_MUL; REAL_OF_NUM_LE] THEN ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* The prime factors p <= y of 2^n - 1, sorted by the order of 2 modulo p,   *)
(* which is a divisor d of n: each class has the sum of logarithms at most   *)
(* min(d log 2, (y / d) log y) <= sqrt y log y.                              *)
(* ------------------------------------------------------------------------- *)

let MERSENNE_SMALL_PRIMES = prove
 (`!n y. 1 <= n /\ &2 <= y
         ==> sum {p | prime p /\ p divides (2 EXP n - 1) /\ &p <= y}
                 (\p. log(&p))
             <= &(CARD {d | d divides n}) * sqrt y * log y`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `~(n = 0) /\ ~(2 EXP n - 1 = 0)` STRIP_ASSUME_TAC THENL
   [MP_TAC(SPECL [`2`; `1`; `n:num`] LE_EXP) THEN ASM_ARITH_TAC; ALL_TAC] THEN
  MP_TAC(ISPECL
   [`\p:num. order p 2`; `\p:num. log(&p)`;
    `{p | prime p /\ p divides (2 EXP n - 1) /\ &p <= y}`;
    `{d:num | d divides n}`] SUM_GROUP) THEN
  ANTS_TAC THENL
   [CONJ_TAC THENL
     [MATCH_MP_TAC FINITE_SUBSET THEN
      EXISTS_TAC `{p | p divides (2 EXP n - 1)}` THEN
      ASM_SIMP_TAC[FINITE_DIVISORS; SUBSET; IN_ELIM_THM];
      REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; IN_ELIM_THM] THEN
      SIMP_TAC[MERSENNE_DIVIDES_ORDER]];
    DISCH_THEN(SUBST1_TAC o SYM)] THEN
  MATCH_MP_TAC SUM_BOUND THEN ASM_SIMP_TAC[FINITE_DIVISORS] THEN
  X_GEN_TAC `d:num` THEN REWRITE_TAC[IN_ELIM_THM] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `{p | (prime p /\ p divides (2 EXP n - 1) /\ &p <= y) /\ order p 2 = d} =
    {p | prime p /\ order p 2 = d /\ &p <= y}`
  SUBST1_TAC THENL
   [REWRITE_TAC[EXTENSION; IN_ELIM_THM; MERSENNE_DIVIDES_ORDER] THEN
    ASM_MESON_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `1 <= d /\ &0 < &d` STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[REAL_OF_NUM_LT] THEN
    ASM_MESON_TAC[DIVIDES_ZERO; ARITH_RULE `1 <= d <=> ~(d = 0)`; LT_NZ];
    ALL_TAC] THEN
  MP_TAC(SPECL [`d:num`; `y:real`] MERSENNE_ORDER_CLASS) THEN
  ASM_REWRITE_TAC[REAL_LE_MIN] THEN
  SUBGOAL_THEN `&0 <= log(&2) /\ log(&2) <= log y /\ &0 <= sqrt y /\
                sqrt y * sqrt y = y`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[LOG_POS; LOG_MONO_LE_IMP; REAL_ARITH `&0 < &2 /\ &1 <= &2`;
                 SQRT_POS_LE; GSYM REAL_POW_2; SQRT_POW_2;
                 REAL_ARITH `&2 <= y ==> &0 <= y`];
    ALL_TAC] THEN
  DISJ_CASES_TAC(REAL_ARITH `&d <= sqrt y \/ sqrt y <= &d`) THENL
   [DISCH_THEN(MP_TAC o CONJUNCT1) THEN
    MATCH_MP_TAC(REAL_ARITH `a <= b ==> x <= a ==> x <= b`) THEN
    MATCH_MP_TAC REAL_LE_MUL2 THEN ASM_REWRITE_TAC[REAL_POS];
    DISCH_THEN(MP_TAC o CONJUNCT2) THEN
    MATCH_MP_TAC(REAL_ARITH `a <= b ==> x <= a ==> x <= b`) THEN
    MATCH_MP_TAC REAL_LE_RMUL THEN
    CONJ_TAC THENL [ALL_TAC; ASM_REAL_ARITH_TAC] THEN
    ASM_SIMP_TAC[REAL_LE_LDIV_EQ] THEN
    FIRST_X_ASSUM(fun th -> GEN_REWRITE_TAC LAND_CONV [SYM th]) THEN
    MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* The bound of MERSENNE_SMALL_PRIMES at y = n^(2 - e), by the divisor bound *)
(* tau(n) <= C n^(e/8) and by log n <= C' n^(e/8).                           *)
(* ------------------------------------------------------------------------- *)

let MERSENNE_DIVISORS_RPOW = prove
 (`!e. &0 < e
       ==> ?K. &0 < K /\
               !n. 1 <= n
                   ==> &(CARD {d | d divides n}) *
                       sqrt(&n rpow (&2 - e)) * log(&n rpow (&2 - e))
                       <= K * &n rpow (&1 - e / &4)`,
  X_GEN_TAC `e:real` THEN DISCH_TAC THEN
  MP_TAC(SPEC `e / &8` DIVISOR_BOUND) THEN
  ASM_REWRITE_TAC[REAL_ARITH `&0 < e / &8 <=> &0 < e`] THEN
  DISCH_THEN(X_CHOOSE_THEN `c:real` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `&0 < &2 * &1 / (e / &8) * exp(e / &8)` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_LT_MUL THEN CONJ_TAC THENL [REAL_ARITH_TAC; ALL_TAC] THEN
    MATCH_MP_TAC REAL_LT_MUL THEN REWRITE_TAC[REAL_EXP_POS_LT] THEN
    MATCH_MP_TAC REAL_LT_DIV THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  ABBREV_TAC `l = &2 * &1 / (e / &8) * exp(e / &8)` THEN
  EXISTS_TAC `c * l` THEN CONJ_TAC THENL
   [MATCH_MP_TAC REAL_LT_MUL THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  X_GEN_TAC `n:num` THEN DISCH_TAC THEN
  SUBGOAL_THEN `&0 < &n /\ &1 <= &n` STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[REAL_OF_NUM_LT; REAL_OF_NUM_LE] THEN ASM_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `(&2 - e) * log(&n) <= l * &n rpow (e / &8)` ASSUME_TAC THENL
   [MP_TAC(SPECL [`n:num`; `1`; `e / &8`] LOG_POW_RPOW_BOUND) THEN
    ASM_REWRITE_TAC[REAL_ARITH `&0 < e / &8 <=> &0 < e`; REAL_POW_1] THEN
    EXPAND_TAC "l" THEN REWRITE_TAC[GSYM REAL_MUL_ASSOC] THEN
    MP_TAC(SPECL [`e:real`; `log(&n)`] REAL_LE_MUL) THEN
    ASM_SIMP_TAC[REAL_LT_IMP_LE; LOG_POS] THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  ASM_SIMP_TAC[GSYM RPOW_SQRT; RPOW_POS_LE; REAL_POS; RPOW_RPOW; LOG_RPOW] THEN
  SUBGOAL_THEN
   `&n rpow (&1 - e / &4) =
    &n rpow (e / &8) * &n rpow ((&2 - e) * &1 / &2) * &n rpow (e / &8)`
  SUBST1_TAC THENL
   [ASM_SIMP_TAC[GSYM RPOW_ADD] THEN AP_TERM_TAC THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  TRANS_TAC REAL_LE_TRANS
   `&(CARD {d | d divides n}) * &n rpow ((&2 - e) * &1 / &2) *
    l * &n rpow (e / &8)` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC REAL_LE_LMUL THEN REWRITE_TAC[REAL_POS] THEN
    MATCH_MP_TAC REAL_LE_LMUL THEN ASM_SIMP_TAC[RPOW_POS_LE; REAL_POS];
    GEN_REWRITE_TAC RAND_CONV [REAL_ARITH
     `(c * l) * a * s * a':real = (c * a) * s * l * a'`] THEN
    MATCH_MP_TAC REAL_LE_RMUL THEN ASM_SIMP_TAC[] THEN
    REPEAT(MATCH_MP_TAC REAL_LE_MUL THEN CONJ_TAC) THEN
    ASM_SIMP_TAC[RPOW_POS_LE; REAL_POS; REAL_LT_IMP_LE]]);;

(* ------------------------------------------------------------------------- *)
(* The radical of 2^n - 1 from the abc conjecture.                           *)
(* ------------------------------------------------------------------------- *)

(* The logarithm of the radical of m is the sum of log p over the primes p   *)
(* that divide m.                                                            *)

let ABC_APP_MERSENNE_LOG_RADICAL = prove
 (`!m. ~(m = 0)
       ==> log(&(abc_radical m)) =
           sum {p | prime p /\ p divides m} (\p. log(&p))`,
  SIMP_TAC[ABC_RADICAL_ALT; REAL_OF_NUM_NPRODUCT; FINITE_PRIME_FACTORS] THEN
  REPEAT STRIP_TAC THEN MATCH_MP_TAC LOG_PRODUCT THEN
  ASM_SIMP_TAC[FINITE_PRIME_FACTORS; IN_ELIM_THM; REAL_OF_NUM_LT; LT_NZ;
               PRIME_IMP_NZ]);;

(* abc with the exponent 3/2 for 1 + (2^n - 1) = 2^n, in logarithms.         *)

let ABC_APP_MERSENNE_RADICAL = prove
 (`?C. !n. 1 <= n
           ==> &n * log(&2)
               <= C + &3 / &2 * log(&(abc_radical(2 EXP n - 1)))`,
  X_CHOOSE_THEN `c:real` STRIP_ASSUME_TAC
   (MATCH_MP ABC_APP_COPRIME (REAL_ARITH `&0 < &1 / &2`)) THEN
  EXISTS_TAC `log c + &3 / &2 * log(&2)` THEN
  X_GEN_TAC `n:num` THEN DISCH_TAC THEN
  SUBGOAL_THEN `~(n = 0) /\ 0 < 2 EXP n - 1 /\ 1 + (2 EXP n - 1) = 2 EXP n`
  STRIP_ASSUME_TAC THENL
   [MP_TAC(SPECL [`2`; `1`; `n:num`] LE_EXP) THEN ASM_ARITH_TAC; ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`1`; `2 EXP n - 1`; `2 EXP n`]) THEN
  ASM_REWRITE_TAC[COPRIME_1; ARITH; MULT_CLAUSES] THEN
  ABBREV_TAC `r = abc_radical(2 EXP n - 1)` THEN
  SUBGOAL_THEN `&0 < &r` ASSUME_TAC THENL
   [EXPAND_TAC "r" THEN REWRITE_TAC[REAL_OF_NUM_LT; ABC_RADICAL_POS];
    ALL_TAC] THEN
  SUBGOAL_THEN `abc_radical((2 EXP n - 1) * 2 EXP n) <= r * 2` ASSUME_TAC THENL
   [TRANS_TAC LE_TRANS
     `abc_radical(2 EXP n - 1) * abc_radical(2 EXP n)` THEN
    REWRITE_TAC[ABC_APP_RADICAL_MUL_LE] THEN
    ASM_SIMP_TAC[ABC_APP_RADICAL_POW; LE_MULT_LCANCEL; ABC_APP_RADICAL_LE;
                 ARITH_EQ];
    ALL_TAC] THEN
  DISCH_TAC THEN
  SUBGOAL_THEN `&2 pow n < c * (&r * &2) rpow (&1 + &1 / &2)` MP_TAC THENL
   [REWRITE_TAC[REAL_OF_NUM_POW] THEN
    FIRST_X_ASSUM(MATCH_MP_TAC o MATCH_MP (REAL_ARITH
     `x < a ==> a <= b ==> x < b`)) THEN
    MATCH_MP_TAC REAL_LE_LMUL THEN ASM_SIMP_TAC[REAL_LT_IMP_LE] THEN
    MATCH_MP_TAC RPOW_LE2 THEN
    ASM_REWRITE_TAC[REAL_POS; REAL_OF_NUM_MUL; REAL_OF_NUM_LE] THEN
    CONV_TAC REAL_RAT_REDUCE_CONV;
    ALL_TAC] THEN
  DISCH_THEN(MP_TAC o MATCH_MP (REWRITE_RULE[IMP_CONJ_ALT]
    LOG_MONO_LT_IMP)) THEN
  ASM_SIMP_TAC[REAL_POW_LT; REAL_ARITH `&0 < &2`; LOG_POW; LOG_MUL; LOG_RPOW;
               RPOW_POS_LT; REAL_LT_MUL] THEN
  REAL_ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* For every e > 0 and all large n, a prime factor p >= n^(2 - e) of         *)
(* 2^n - 1. In the proof d = min(e,1); if every prime factor of 2^n - 1 were *)
(* below n^(2 - d), then n <= b n^(1 - d/4) by the lemmas above.             *)
(* ------------------------------------------------------------------------- *)

let ABC_APP_MERSENNE_PRIME_FACTOR = prove
 (`!e. &0 < e
       ==> ?N. !n. N <= n
                   ==> ?p. prime p /\ p divides (2 EXP n - 1) /\
                           &n rpow (&2 - e) <= &p`,
  X_GEN_TAC `e:real` THEN DISCH_TAC THEN
  SUBGOAL_THEN `?d. &0 < d /\ d <= &1 /\ d <= e` STRIP_ASSUME_TAC THENL
   [EXISTS_TAC `min e (&1)` THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  X_CHOOSE_TAC `c:real` ABC_APP_MERSENNE_RADICAL THEN
  MP_TAC(SPEC `d:real` MERSENNE_DIVISORS_RPOW) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `k:real` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `&0 < log(&2)` ASSUME_TAC THENL
   [SIMP_TAC[LOG_POS_LT; REAL_ARITH `&1 < &2`]; ALL_TAC] THEN
  ABBREV_TAC `b = (abs c + &3 / &2 * k) / log(&2)` THEN
  SUBGOAL_THEN `&0 < b` ASSUME_TAC THENL
   [EXPAND_TAC "b" THEN MATCH_MP_TAC REAL_LT_DIV THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  X_CHOOSE_TAC `N:num`
   (SPEC `b rpow inv(&1 - (&1 - d / &4))` REAL_ARCH_LT) THEN
  EXISTS_TAC `N + 2` THEN X_GEN_TAC `n:num` THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `1 <= n /\ ~(2 EXP n - 1 = 0) /\ &2 <= &n /\ &N <= &n`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[REAL_OF_NUM_LE] THEN
    MP_TAC(SPECL [`2`; `1`; `n:num`] LE_EXP) THEN ASM_ARITH_TAC;
    ALL_TAC] THEN
  REPEAT(FIRST_X_ASSUM(MP_TAC o SPEC `n:num`)) THEN ASM_REWRITE_TAC[] THEN
  REPEAT DISCH_TAC THEN
  REFUTE_THEN(ASSUME_TAC o REWRITE_RULE
   [NOT_EXISTS_THM; TAUT `~(a /\ b /\ c) <=> a /\ b ==> ~c`; REAL_NOT_LE]) THEN
  SUBGOAL_THEN
   `&2 <= &n rpow (&2 - d) /\ &n rpow (&2 - e) <= &n rpow (&2 - d) /\
    &1 <= &n rpow (&1 - d / &4)`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THENL
     [TRANS_TAC REAL_LE_TRANS `&n rpow &1` THEN CONJ_TAC THENL
       [ASM_REWRITE_TAC[RPOW_POW; REAL_POW_1]; ALL_TAC];
      ALL_TAC;
      GEN_REWRITE_TAC LAND_CONV [GSYM(SPEC `&n` RPOW_0)]] THEN
    MATCH_MP_TAC RPOW_MONO_LE THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(SPECL [`n:num`; `&n rpow (&2 - d)`] MERSENNE_SMALL_PRIMES) THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `{p | prime p /\ p divides (2 EXP n - 1) /\ &p <= &n rpow (&2 - d)} =
    {p | prime p /\ p divides (2 EXP n - 1)}`
  SUBST1_TAC THENL
   [REWRITE_TAC[EXTENSION; IN_ELIM_THM] THEN
    ASM_MESON_TAC[REAL_LT_IMP_LE; REAL_LE_TRANS];
    ALL_TAC] THEN
  ASM_SIMP_TAC[GSYM ABC_APP_MERSENNE_LOG_RADICAL] THEN DISCH_TAC THEN
  SUBGOAL_THEN `&n <= b * &n rpow (&1 - d / &4)` ASSUME_TAC THENL
   [EXPAND_TAC "b" THEN
    REWRITE_TAC[REAL_ARITH `(a / l) * x:real = (a * x) / l`] THEN
    ASM_SIMP_TAC[REAL_LE_RDIV_EQ] THEN
    MP_TAC(SPECL [`abs c`; `&1`; `&n rpow (&1 - d / &4)`] REAL_LE_LMUL) THEN
    ASM_REWRITE_TAC[REAL_ABS_POS; REAL_MUL_RID] THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(SPECL [`&n`; `b:real`; `&1 - d / &4`] ABC_APP_BOUND) THEN
  ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC);;

prioritize_real();;
prioritize_num();;
